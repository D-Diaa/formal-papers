module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution

import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.MildConvolutionFactorization
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildBdg
import PaperLib.Probability.SPDE.MildMomentGronwall
import PaperLib.Probability.StochasticPartialDifferentialEquation.ConvolutionCompactness
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Pathwise Uniqueness, Stopping-Time Localization, and Universe Transport for Lipschitz SPDEs

Unconditional proofs under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) of
pathwise uniqueness and stopping-time localization for globally state-Lipschitz Burgers/feedback
mild SPDEs, together with universe-lifting (`ULift`) transport of weak mild solutions and their
finite-horizon path laws.

## Main results

- `PaperLib.ProbabilityTheory.ae_eq_on_stoppingTime_of_lipschitz`: any two feedback Burgers mild
  solutions starting from the same initial condition `x₀` with globally state-Lipschitz
  `(bDrift, FDrift, σ)`, basis-symmetric `σ`, and Lipschitz-comparable feedback drifts on `[0, τ]`
  agree `P`-almost surely on `[0, τ]`.
- `PaperLib.ProbabilityTheory.isBurgersWeakMildSolution_ulift`: universe-lifting (`ULift`)
  transport of `IsBurgersWeakMildSolution` preserving finite-horizon path laws (`pathLawOn`).

##
- `\label{thm:lipschitz-stopping-uniqueness}`: `ae_eq_on_stoppingTime_of_lipschitz`.
- `\label{lem:burgers-ulift}`: `isBurgersWeakMildSolution_ulift`.
-/

public section

noncomputable section

universe u v w

open Filter Topology MeasureTheory ProbabilityTheory Set
open scoped BigOperators InnerProductSpace NNReal ENNReal

namespace PaperLib.ProbabilityTheory

/-! ### 1. Simultaneous Mild Equation and Homogeneous Stopped Grönwall -/

section StoppedLipschitzUniqueness

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-- Pointwise a.e. simultaneous mild equation for a feedback Burgers mild solution on `[0, T]`. -/
private lemma feedbackBurgersMildSolution_ae_forall_Icc {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g T : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g)
    (hT : 0 < T) {bDrift FDrift : ℝ → H → H} {h : ℝ≥0 → Ω → H} {x₀ : H}
    {Y I : ℝ≥0 → Ω → H} [BorelSpace H]
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω))
    (hI_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ I t ω))
    (hh_int : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω)
      (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume)
    (hmild : ∀ t : ℝ≥0, ∀ᵐ ω ∂P,
      Y t ω = b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t : ℝ) x₀ +
        (∫ s in Ioo (0 : ℝ) (t : ℝ),
          b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ((t : ℝ) - s)
            (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) +
        burgersConvOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ϑ 0
          (fun s ↦ FDrift s (Y s.toNNReal ω)) (t : ℝ) + I t ω) :
    ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T,
      Y t.toNNReal ω = b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at t x₀ +
        (∫ s in Ioo (0 : ℝ) t,
          b.spectralSemigroupOp ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at (t - s)
            (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) +
        burgersConvOp b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at ϑ 0
          (fun s ↦ FDrift s (Y s.toNNReal ω)) t + I t.toNNReal ω := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hgap := (isSpectralEmbedding_iff.mp hemb).1
  have hev := hgap.nonneg_at
  have hQ : ∀ᵐ ω ∂P, ∀ q : ℚ,
      Y (q : ℝ).toNNReal ω = b.spectralSemigroupOp ev hev ((q : ℝ).toNNReal : ℝ) x₀ +
        (∫ s in Ioo (0 : ℝ) ((q : ℝ).toNNReal : ℝ),
          b.spectralSemigroupOp ev hev (((q : ℝ).toNNReal : ℝ) - s)
            (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) +
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y s.toNNReal ω))
          ((q : ℝ).toNNReal : ℝ) + I (q : ℝ).toNNReal ω :=
    ae_all_iff.mpr fun q ↦ hmild (q : ℝ).toNNReal
  filter_upwards [hQ, hmild T.toNNReal] with ω hω hωT t ht
  have h_sup : ∃ R : ℝ, 0 ≤ R ∧ ∀ s ∈ Ioo (0 : ℝ) T, ‖Y s.toNNReal ω‖ ≤ R := by
    let K := (fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic T.toNNReal
    have hK_bdd : BddAbove K := ((isCompact_Iic_nnreal T.toNNReal).image (hY_cont ω).norm).bddAbove
    refine ⟨sSup K, (norm_nonneg (Y 0 ω)).trans (le_csSup hK_bdd ⟨0, mem_Iic.mpr bot_le, rfl⟩),
      fun s hs ↦ le_csSup hK_bdd ⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.mpr
        (hs.2.le.trans (Real.le_coe_toNNReal T)), rfl⟩⟩
  obtain ⟨R, _, hR_bd⟩ := h_sup
  have hY_meas_s : Measurable (fun s : ℝ ↦ Y s.toNNReal ω) :=
    (hY_cont ω).measurable.comp continuous_real_toNNReal.measurable
  have hbY_meas : AEStronglyMeasurable (fun s : ℝ ↦ bDrift s (Y s.toNNReal ω))
      (volume.restrict (Ioo 0 T)) :=
    (hb_meas.comp (measurable_id.prodMk hY_meas_s)).aestronglyMeasurable
  have hFY_meas : AEStronglyMeasurable (fun s : ℝ ↦ FDrift s (Y s.toNNReal ω))
      (volume.restrict (Ioo 0 T)) :=
    (hF_meas.comp (measurable_id.prodMk hY_meas_s)).aestronglyMeasurable
  have hb_int2 : IntegrableOn (fun s : ℝ ↦ ‖bDrift s (Y s.toNNReal ω) + h s.toNNReal ω‖ ^ (2 : ℝ))
      (Ioo 0 T) volume := by
    have hb2 : IntegrableOn (fun s : ℝ ↦ ‖bDrift s (Y s.toNNReal ω)‖ ^ (2 : ℝ))
        (Ioo 0 T) volume :=
      (integrableOn_const (C := (M_g * (1 + R)) ^ (2 : ℝ)) (by simp)).mono'
        (rpow_aestronglyMeasurable hbY_meas.norm 2)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
          exact Real.rpow_le_rpow (norm_nonneg _)
            (((hasLinearGrowth_iff.mp hb).2 s hs.1 _).trans
              (mul_le_mul_of_nonneg_left (add_le_add_right (hR_bd s hs) 1) hM.le)) (by norm_num))
    refine ((hb2.add (hh_int ω).2).const_mul ((2 : ℝ) ^ (2 : ℝ))).mono'
      (rpow_aestronglyMeasurable (hbY_meas.add (hh_int ω).1).norm 2)
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    calc ‖bDrift s (Y s.toNNReal ω) + h s.toNNReal ω‖ ^ (2 : ℝ)
        ≤ (‖bDrift s (Y s.toNNReal ω)‖ + ‖h s.toNNReal ω‖) ^ (2 : ℝ) :=
          Real.rpow_le_rpow (norm_nonneg _) (norm_add_le _ _) (by norm_num)
      _ ≤ (2 : ℝ) ^ (2 : ℝ) *
            (‖bDrift s (Y s.toNNReal ω)‖ ^ (2 : ℝ) + ‖h s.toNNReal ω‖ ^ (2 : ℝ)) :=
          rpow_add_two_le (by norm_num) (norm_nonneg _) (norm_nonneg _)
  let p_F : ℝ := max 2 (1 / (1 - ϑ) + 1)
  have hp_F_gt : 1 / (1 - ϑ) < p_F := lt_of_lt_of_le (by linarith) (le_max_right _ _)
  have hp_F_pos : 0 < p_F := by linarith [le_max_left (2 : ℝ) (1 / (1 - ϑ) + 1)]
  have hF_lp : IntegrableOn (fun s : ℝ ↦ ‖FDrift s (Y s.toNNReal ω)‖ ^ p_F) (Ioo 0 T) volume :=
    (integrableOn_const (C := (M_g * (1 + R)) ^ p_F) (by simp)).mono'
      (rpow_aestronglyMeasurable hFY_meas.norm p_F)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
        exact Real.rpow_le_rpow (norm_nonneg _)
          (((hasLinearGrowth_iff.mp hF).2 s hs.1 _).trans
            (mul_le_mul_of_nonneg_left (add_le_add_right (hR_bd s hs) 1) hM.le)) hp_F_pos.le)
  have hRHS_cont : ContinuousOn (fun r : ℝ ↦
      b.spectralSemigroupOp ev hev r x₀ +
        (∫ s in Ioo (0 : ℝ) r, b.spectralSemigroupOp ev hev (r - s)
          (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) +
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y s.toNNReal ω)) r +
        I r.toNNReal ω) (Icc 0 T) := by
    have h1 : ContinuousOn (fun r : ℝ ↦ b.spectralSemigroupOp ev hev r x₀) (Icc 0 T) :=
      (b.continuous_spectralSemigroupOp_real_apply ev hev x₀).continuousOn
    have h2 : ContinuousOn (fun r : ℝ ↦ ∫ s in Ioo (0 : ℝ) r,
        b.spectralSemigroupOp ev hev (r - s)
          (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) (Icc 0 T) := by
      have hfac := continuousOn_factorizationOp b hev hgap.tendsto_atTop (p := 2) (η := 1)
        (T := T) (lam := 0) (by norm_num) (by norm_num) le_rfl hT le_rfl
        (f := fun s ↦ bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)
        (hbY_meas.add (hh_int ω).1) hb_int2
      refine hfac.congr fun r _ ↦ ?_
      rw [factorizationOp_apply]; exact setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp
    have h3 : ContinuousOn (fun r : ℝ ↦
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y s.toNNReal ω)) r) (Icc 0 T) :=
      continuousOn_burgersConvOp b hev hgap.tendsto_atTop hϑ hp_F_gt hT le_rfl hFY_meas hF_lp
    have h4 : ContinuousOn (fun r : ℝ ↦ I r.toNNReal ω) (Icc 0 T) :=
      ((hI_cont ω).comp continuous_real_toNNReal).continuousOn
    exact ((h1.add h2).add h3).add h4
  have hLHS_cont : ContinuousOn (fun r : ℝ ↦ Y r.toNNReal ω) (Icc 0 T) :=
    ((hY_cont ω).comp continuous_real_toNNReal).continuousOn
  rcases eq_or_lt_of_le ht.2 with htT | ht_lt
  · rw [htT]; simpa [Real.coe_toNNReal T hT.le] using hωT
  · have hex : ∀ n : ℕ, ∃ q : ℚ,
        t < (q : ℝ) ∧ (q : ℝ) < min T (t + 1 / ((n : ℝ) + 1)) := fun n ↦
      exists_rat_btwn (lt_min ht_lt (lt_add_of_pos_right t (by positivity)))
    choose q hq1 hq2 using hex
    have hq_nn : ∀ n, 0 ≤ (q n : ℝ) := fun n ↦ ht.1.trans (hq1 n).le
    have hq_mem : ∀ n, (q n : ℝ) ∈ Icc 0 T := fun n ↦
      ⟨hq_nn n, (hq2 n).le.trans (min_le_left _ _)⟩
    have hq_lim : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝 t) := by
      have hhi : Tendsto (fun n : ℕ ↦ t + 1 / ((n : ℝ) + 1)) atTop (𝓝 t) := by
        simpa only [add_zero, one_div] using
          tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hhi
        (fun n ↦ (hq1 n).le) (fun n ↦ (hq2 n).le.trans (min_le_right _ _))
    have hq_within : Tendsto (fun n : ℕ ↦ (q n : ℝ)) atTop (𝓝[Icc 0 T] t) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hq_lim
        (Eventually.of_forall hq_mem)
    exact tendsto_nhds_unique ((hLHS_cont t ht).tendsto.comp hq_within)
      (((hRHS_cont t ht).tendsto.comp hq_within).congr fun n ↦ by
        have hcoe : ((q n : ℝ).toNNReal : ℝ) = (q n : ℝ) := Real.coe_toNNReal _ (hq_nn n)
        simpa [hcoe] using (hω (q n)).symm)

omit [CompleteSpace H] in
/-- Pointwise homogeneous difference bound for two stopped feedback Burgers mild solutions. -/
private lemma stopped_diff_pointwise_bound {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {hev : ∀ k, 0 ≤ ev k} {ϑ M_g L L_g T p η : ℝ}
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L) (hLg : 0 ≤ L_g) (hT : 0 < T)
    (hp_1ϑ : 1 / (1 - ϑ) < p) (hp_ge2 : 2 ≤ p) (hη_mem : η ∈ Ioo (1 / p) (η₀ / 2))
    {bDrift FDrift : ℝ → H → H} {h₁ h₂ : ℝ≥0 → Ω → H}
    {Y₁ Y₂ I₁ I₂ I_τ Z_τ : ℝ≥0 → Ω → H} {τ_R : Ω → ℝ≥0} {M_n : ℝ → Ω → ℝ}
    [BorelSpace H]
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hY₁_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y₁ t ω))
    (hY₂_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y₂ t ω))
    (hh₁_int : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h₁ s.toNNReal ω)
      (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s : ℝ ↦ ‖h₁ s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume)
    (hh₂_int : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h₂ s.toNNReal ω)
      (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s : ℝ ↦ ‖h₂ s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume)
    (hM_n_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ ω,
      M_n t ω = sSup ((fun u : ℝ≥0 ↦ ‖Y₁ u ω - Y₂ u ω‖) '' Iic (min t.toNNReal (τ_R ω))))
    (hM_n_nn : ∀ t ω, 0 ≤ M_n t ω) (hM_n_prod_meas : Measurable (fun q : ℝ × Ω ↦ M_n q.1 q.2))
    (hZ_s_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z_τ s.toNNReal ω)
      (volume.restrict (Ioo 0 T)))
    {ω : Ω} {x₀ : H}
    (hmild₁ : ∀ t ∈ Icc (0 : ℝ) T,
      Y₁ t.toNNReal ω = b.spectralSemigroupOp ev hev t x₀ +
        (∫ s in Ioo (0 : ℝ) t, b.spectralSemigroupOp ev hev (t - s)
          (bDrift s (Y₁ s.toNNReal ω) + h₁ s.toNNReal ω)) +
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y₁ s.toNNReal ω)) t + I₁ t.toNNReal ω)
    (hmild₂ : ∀ t ∈ Icc (0 : ℝ) T,
      Y₂ t.toNNReal ω = b.spectralSemigroupOp ev hev t x₀ +
        (∫ s in Ioo (0 : ℝ) t, b.spectralSemigroupOp ev hev (t - s)
          (bDrift s (Y₂ s.toNNReal ω) + h₂ s.toNNReal ω)) +
        burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y₂ s.toNNReal ω)) t + I₂ t.toNNReal ω)
    (hh_lip : ∀ s ∈ Ioo (0 : ℝ) T, s.toNNReal ≤ τ_R ω →
      ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ≤ L_g * ‖Y₁ s.toNNReal ω - Y₂ s.toNNReal ω‖)
    (hI_eq : ∀ u : ℝ≥0, u ≤ τ_R ω → I₁ u ω - I₂ u ω = I_τ u ω)
    (hI_fac : ∀ t ∈ Icc (0 : ℝ) T,
      I_τ t.toNNReal ω = (Real.sin (η * Real.pi) / Real.pi) •
        factorizationOp b ev hev η 0 (fun s ↦ Z_τ s.toNNReal ω) t)
    (hZ_lp : IntegrableOn (fun s : ℝ ↦ ‖Z_τ s.toNNReal ω‖ ^ p) (Ioo 0 T) volume)
    (hM_bd : ∀ t ∈ Icc (0 : ℝ) T, M_n t ω ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    M_n t ω ^ p ≤
      4 ^ p * (T ^ (p * 1 - 1) / (((1 - 1) * (p / (p - 1)) + 1) ^ (p - 1)) * (L + L_g) ^ p +
        ((ϑ / Real.exp 1) ^ ϑ) ^ p *
          (T ^ (p * (1 - ϑ) - 1) / (((-ϑ) * (p / (p - 1)) + 1) ^ (p - 1))) * L ^ p) *
        (∫ s in Ioo 0 t, M_n s ω ^ p) +
      4 ^ p * (|Real.sin (η * Real.pi) / Real.pi| ^ p *
        (T ^ (p * η - 1) / (((η - 1) * (p / (p - 1)) + 1) ^ (p - 1)))) *
        (∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p) := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hp_gt1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  let C_drift : ℝ := T ^ (p * 1 - 1) / (((1 - 1) * (p / (p - 1)) + 1) ^ (p - 1))
  let C_burg : ℝ := ((ϑ / Real.exp 1) ^ ϑ) ^ p *
    (T ^ (p * (1 - ϑ) - 1) / (((-ϑ) * (p / (p - 1)) + 1) ^ (p - 1)))
  let C_fac : ℝ := |Real.sin (η * Real.pi) / Real.pi| ^ p *
    (T ^ (p * η - 1) / (((η - 1) * (p / (p - 1)) + 1) ^ (p - 1)))
  have hY₁_meas_s : Measurable (fun s : ℝ ↦ Y₁ s.toNNReal ω) :=
    (hY₁_cont ω).measurable.comp continuous_real_toNNReal.measurable
  have hY₂_meas_s : Measurable (fun s : ℝ ↦ Y₂ s.toNNReal ω) :=
    (hY₂_cont ω).measurable.comp continuous_real_toNNReal.measurable
  have hM_int_t : IntegrableOn (fun s ↦ M_n s ω ^ p) (Ioo 0 t) volume :=
    (integrableOn_const (C := (1 : ℝ)) (by simp)).mono'
      (((hM_n_prod_meas.comp (measurable_id.prodMk measurable_const)).pow_const p)
        |>.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn s ω) p)]
        exact (Real.rpow_le_rpow (hM_n_nn s ω) (hM_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
          hp_pos.le).trans_eq (Real.one_rpow p))
  have hY_bd_all : ∀ (Y : ℝ≥0 → Ω → H), Continuous (fun u : ℝ≥0 ↦ Y u ω) →
      ∃ R : ℝ, 0 ≤ R ∧ ∀ s ∈ Ioo (0 : ℝ) T, ‖Y s.toNNReal ω‖ ≤ R := fun Y hYc ↦ by
    let K := (fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic T.toNNReal
    have hKb : BddAbove K := ((isCompact_Iic_nnreal T.toNNReal).image hYc.norm).bddAbove
    exact ⟨sSup K, (norm_nonneg (Y 0 ω)).trans (le_csSup hKb ⟨0, mem_Iic.mpr bot_le, rfl⟩),
      fun s hs ↦ le_csSup hKb ⟨s.toNNReal, Real.toNNReal_le_iff_le_coe.mpr
        (hs.2.le.trans_eq hT_coe.symm), rfl⟩⟩
  obtain ⟨R₁, _, hR₁⟩ := hY_bd_all Y₁ (hY₁_cont ω)
  obtain ⟨R₂, _, hR₂⟩ := hY_bd_all Y₂ (hY₂_cont ω)
  have hsg_int : ∀ (Y : ℝ≥0 → Ω → H) (h : ℝ≥0 → Ω → H) (R : ℝ)
      (_ : Measurable (fun s : ℝ ↦ Y s.toNNReal ω))
      (_ : ∀ s ∈ Ioo (0 : ℝ) T, ‖Y s.toNNReal ω‖ ≤ R)
      (_ : AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω) (volume.restrict (Ioo 0 T)) ∧
        IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume)
      {r : ℝ}, r ∈ Icc (0 : ℝ) T →
      IntegrableOn (fun s : ℝ ↦ b.spectralSemigroupOp ev hev (r - s)
        (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) (Ioo 0 r) volume := by
    intro Y h R hYm hYR hh r hr
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦ b.spectralSemigroupOp ev hev (r - s)
        (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)) (volume.restrict (Ioo 0 r)) := by
      have hf := ((hb_meas.comp (measurable_id.prodMk hYm)).aestronglyMeasurable.add hh.1).mono_set
        (Ioo_subset_Ioo_right hr.2)
      exact (continuous_spectralSemigroupOp_joint b ev hev).comp_aestronglyMeasurable
        ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hf)
    have hh1 : IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖) (Ioo 0 r) volume := by
      refine ((integrableOn_const (C := (1 : ℝ)) (by simp)).add
        (hh.2.mono_set (Ioo_subset_Ioo_right hr.2))).mono'
        (hh.1.norm.mono_set (Ioo_subset_Ioo_right hr.2)) (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
      have hsq : ‖h s.toNNReal ω‖ ^ (2 : ℝ) = ‖h s.toNNReal ω‖ ^ (2 : ℕ) := by simp
      rw [hsq]; nlinarith [sq_nonneg (‖h s.toNNReal ω‖ - 1)]
    refine ((integrableOn_const (C := M_g * (1 + R)) (by simp)).add hh1).mono' hsm
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    have h1 := ((b.spectralSemigroupOp ev hev (r - s)).le_opNorm
      (bDrift s (Y s.toNNReal ω) + h s.toNNReal ω)).trans
      (mul_le_of_le_one_left (norm_nonneg _) (b.norm_spectralSemigroupOp_le_one ev hev _))
    have h2 : ‖bDrift s (Y s.toNNReal ω)‖ ≤ M_g * (1 + R) :=
      ((hasLinearGrowth_iff.mp hb).2 s hs.1 _).trans
        (mul_le_mul_of_nonneg_left (add_le_add_right (hYR s ⟨hs.1, hs.2.trans_le hr.2⟩) 1) hM.le)
    exact h1.trans ((norm_add_le _ _).trans (add_le_add_left h2 _))
  have hF_int : ∀ (Y : ℝ≥0 → Ω → H) (R : ℝ)
      (_ : Measurable (fun s : ℝ ↦ Y s.toNNReal ω))
      (_ : ∀ s ∈ Ioo (0 : ℝ) T, ‖Y s.toNNReal ω‖ ≤ R)
      {r : ℝ}, r ∈ Icc (0 : ℝ) T →
      IntegrableOn (fun s : ℝ ↦ if hs : s < r then
        Real.exp (-0 * (r - s)) •
          b.spectralWeightedSemigroup ev hev ϑ (r - s) (sub_pos.mpr hs)
            (FDrift s (Y s.toNNReal ω)) else 0) (Ioo 0 r) volume := by
    intro Y R hYm hYR r hr
    have hsm : AEStronglyMeasurable (fun s : ℝ ↦ if hs : s < r then
        Real.exp (-0 * (r - s)) •
          b.spectralWeightedSemigroup ev hev ϑ (r - s) (sub_pos.mpr hs)
            (FDrift s (Y s.toNNReal ω)) else 0) (volume.restrict (Ioo 0 r)) := by
      have hf : AEStronglyMeasurable (fun s : ℝ ↦ FDrift s (Y s.toNNReal ω))
          (volume.restrict (Ioo 0 r)) :=
        (hF_meas.comp (measurable_id.prodMk hYm)).aestronglyMeasurable
      have hsm0 : AEStronglyMeasurable (fun s : ℝ ↦
          if hs : s < r then b.spectralWeightedSemigroup ev hev ϑ (r - s) (sub_pos.mpr hs)
            (FDrift s (Y s.toNNReal ω)) else 0) (volume.restrict (Ioo 0 r)) := by
        let g_n : ℕ → ℝ → H := fun n s ↦ ∑ k ∈ Finset.range n,
          (ev k ^ ϑ * Real.exp (-ev k * (r - s)) * ⟪b k, FDrift s (Y s.toNNReal ω)⟫_ℝ) • b k
        have hgn_sm : ∀ n, AEStronglyMeasurable (g_n n) (volume.restrict (Ioo 0 r)) := fun n ↦
          Finset.aestronglyMeasurable_fun_sum (Finset.range n) fun k _ ↦ by
            have hsc : AEStronglyMeasurable (fun s : ℝ ↦
                ev k ^ ϑ * Real.exp (-ev k * (r - s))) (volume.restrict (Ioo 0 r)) :=
              (continuous_const.mul (Real.continuous_exp.comp
                (continuous_const.mul (continuous_const.sub continuous_id)))).aestronglyMeasurable
            have hin : AEStronglyMeasurable (fun s : ℝ ↦
                ⟪b k, FDrift s (Y s.toNNReal ω)⟫_ℝ) (volume.restrict (Ioo 0 r)) :=
              (innerSL ℝ (b k)).continuous.comp_aestronglyMeasurable hf
            exact (hsc.mul hin).smul
              (aestronglyMeasurable_const :
                AEStronglyMeasurable (fun _ : ℝ ↦ b k) (volume.restrict (Ioo 0 r)))
        refine aestronglyMeasurable_of_tendsto_ae atTop hgn_sm
          ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
        simp only [hs.2, ↓reduceDIte]
        have hsum := b.hasSum_repr
          (b.spectralWeightedSemigroup ev hev ϑ (r - s) (sub_pos.mpr hs.2)
            (FDrift s (Y s.toNNReal ω)))
        refine hsum.tendsto_sum_nat.congr fun n ↦ Finset.sum_congr rfl fun k _ ↦ ?_
        rw [b.repr_spectralWeightedSemigroup_of_nonneg ev hev hϑ.1.le (r - s)
          (sub_pos.mpr hs.2) _ k, b.repr_apply_apply]
      exact hsm0.congr ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by simp [hs.2])
    have hint_pow : IntegrableOn (fun s : ℝ ↦ ((ϑ / Real.exp 1) ^ ϑ * (M_g * (1 + R))) *
        (r - s) ^ (-ϑ)) (Ioo 0 r) volume :=
      (integrableOn_rpow_sub_Ioo hϑ.2 hr.1).1.const_mul _
    refine hint_pow.mono' hsm ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
    simp only [hs.2, ↓reduceDIte, neg_zero, zero_mul, Real.exp_zero, one_smul]
    have hts : 0 < r - s := sub_pos.mpr hs.2
    calc ‖b.spectralWeightedSemigroup ev hev ϑ (r - s) hts (FDrift s (Y s.toNNReal ω))‖
        ≤ ((ϑ / Real.exp 1) ^ ϑ * (r - s) ^ (-ϑ)) * ‖FDrift s (Y s.toNNReal ω)‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right
              (norm_spectralWeightedSemigroup_le_exact b hev hϑ hts) (norm_nonneg _))
      _ ≤ ((ϑ / Real.exp 1) ^ ϑ * (r - s) ^ (-ϑ)) * (M_g * (1 + R)) :=
          mul_le_mul_of_nonneg_left
            (((hasLinearGrowth_iff.mp hF).2 s hs.1 _).trans
              (mul_le_mul_of_nonneg_left (add_le_add_right (hYR s ⟨hs.1, hs.2.trans_le hr.2⟩) 1)
                hM.le))
            (mul_nonneg (Real.rpow_nonneg (div_nonneg hϑ.1.le (Real.exp_nonneg 1)) _)
              (Real.rpow_nonneg hts.le _))
      _ = ((ϑ / Real.exp 1) ^ ϑ * (M_g * (1 + R))) * (r - s) ^ (-ϑ) := by ring
  have hu_bound : ∀ u : ℝ≥0, u ≤ min t.toNNReal (τ_R ω) →
      ‖Y₁ u ω - Y₂ u ω‖ ^ p ≤
        4 ^ p * (C_drift * (L + L_g) ^ p + C_burg * L ^ p) * (∫ s in Ioo 0 t, M_n s ω ^ p) +
        4 ^ p * C_fac * (∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p) := fun u hu ↦ by
    have hu_le_t : (u : ℝ) ≤ t := by
      have h1 : u ≤ t.toNNReal := hu.trans (min_le_left _ _)
      simpa [Real.coe_toNNReal t ht.1] using NNReal.coe_le_coe.mpr h1
    have hu_mem : (u : ℝ) ∈ Icc 0 T := ⟨u.coe_nonneg, hu_le_t.trans ht.2⟩
    have hu_τ : u ≤ τ_R ω := hu.trans (min_le_right _ _)
    have hm₁ := hmild₁ (u : ℝ) hu_mem; have hm₂ := hmild₂ (u : ℝ) hu_mem
    rw [Real.toNNReal_coe] at hm₁ hm₂
    have hdiff_eq : Y₁ u ω - Y₂ u ω =
        factorizationOp b ev hev 1 0
          (fun s ↦ (bDrift s (Y₁ s.toNNReal ω) - bDrift s (Y₂ s.toNNReal ω)) +
            (h₁ s.toNNReal ω - h₂ s.toNNReal ω)) (u : ℝ) +
        burgersConvOp b ev hev ϑ 0
          (fun s ↦ FDrift s (Y₁ s.toNNReal ω) - FDrift s (Y₂ s.toNNReal ω)) (u : ℝ) +
        (Real.sin (η * Real.pi) / Real.pi) •
          factorizationOp b ev hev η 0 (fun s ↦ Z_τ s.toNNReal ω) (u : ℝ) := by
      have hb_sub :
          (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s)
            (bDrift s (Y₁ s.toNNReal ω) + h₁ s.toNNReal ω)) -
          (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s)
            (bDrift s (Y₂ s.toNNReal ω) + h₂ s.toNNReal ω)) =
          factorizationOp b ev hev 1 0
            (fun s ↦ (bDrift s (Y₁ s.toNNReal ω) - bDrift s (Y₂ s.toNNReal ω)) +
              (h₁ s.toNNReal ω - h₂ s.toNNReal ω)) (u : ℝ) := by
        rw [← integral_sub (hsg_int Y₁ h₁ R₁ hY₁_meas_s hR₁ (hh₁_int ω) hu_mem)
          (hsg_int Y₂ h₂ R₂ hY₂_meas_s hR₂ (hh₂_int ω) hu_mem), factorizationOp_apply]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        simp only [sub_self, Real.rpow_zero, one_smul, neg_zero, zero_mul, Real.exp_zero,
          ← map_sub]
        congr 1; abel
      have hF_sub :
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y₁ s.toNNReal ω)) (u : ℝ) -
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y₂ s.toNNReal ω)) (u : ℝ) =
          burgersConvOp b ev hev ϑ 0
            (fun s ↦ FDrift s (Y₁ s.toNNReal ω) - FDrift s (Y₂ s.toNNReal ω)) (u : ℝ) := by
        rw [burgersConvOp_apply, burgersConvOp_apply, burgersConvOp_apply,
          ← integral_sub (hF_int Y₁ R₁ hY₁_meas_s hR₁ hu_mem) (hF_int Y₂ R₂ hY₂_meas_s hR₂ hu_mem)]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        simp only [hs.2, ↓reduceDIte, ← smul_sub, ← map_sub]
      have hI_eq' := hI_fac (u : ℝ) hu_mem
      rw [Real.toNNReal_coe] at hI_eq'
      rw [hm₁, hm₂]
      calc (b.spectralSemigroupOp ev hev (u : ℝ) x₀ +
              (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s)
                (bDrift s (Y₁ s.toNNReal ω) + h₁ s.toNNReal ω)) +
              burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y₁ s.toNNReal ω)) (u : ℝ) + I₁ u ω) -
            (b.spectralSemigroupOp ev hev (u : ℝ) x₀ +
              (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s)
                (bDrift s (Y₂ s.toNNReal ω) + h₂ s.toNNReal ω)) +
              burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y₂ s.toNNReal ω)) (u : ℝ) + I₂ u ω)
          = ((∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s)
                (bDrift s (Y₁ s.toNNReal ω) + h₁ s.toNNReal ω)) -
              (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s)
                (bDrift s (Y₂ s.toNNReal ω) + h₂ s.toNNReal ω))) +
            (burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y₁ s.toNNReal ω)) (u : ℝ) -
              burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y₂ s.toNNReal ω)) (u : ℝ)) +
            (I₁ u ω - I₂ u ω) := by abel
        _ = _ := by rw [hb_sub, hF_sub, hI_eq u hu_τ, hI_eq']
    have hnorm_diff : ∀ s ∈ Ioo (0 : ℝ) (u : ℝ), ‖Y₁ s.toNNReal ω - Y₂ s.toNNReal ω‖ ≤ M_n s ω :=
      fun s hs ↦ by
        have hs_mem : s ∈ Icc (0 : ℝ) T := ⟨hs.1.le, hs.2.le.trans (hu_le_t.trans ht.2)⟩
        rw [hM_n_eq s hs_mem ω]
        have hcomp : BddAbove ((fun v : ℝ≥0 ↦ ‖Y₁ v ω - Y₂ v ω‖) ''
            Iic (min s.toNNReal (τ_R ω))) :=
          ((isCompact_Iic_nnreal _).image ((hY₁_cont ω).sub (hY₂_cont ω)).norm).bddAbove
        have hs_τ : s.toNNReal ≤ τ_R ω :=
          (Real.toNNReal_le_iff_le_coe.mpr hs.2.le).trans hu_τ
        exact le_csSup hcomp ⟨s.toNNReal, mem_Iic.mpr (le_min le_rfl hs_τ), rfl⟩
    let Δb : ℝ → H := fun s ↦ (bDrift s (Y₁ s.toNNReal ω) - bDrift s (Y₂ s.toNNReal ω)) +
      (h₁ s.toNNReal ω - h₂ s.toNNReal ω)
    let ΔF : ℝ → H := fun s ↦ FDrift s (Y₁ s.toNNReal ω) - FDrift s (Y₂ s.toNNReal ω)
    have hΔb_meas : AEStronglyMeasurable Δb (volume.restrict (Ioo 0 (u : ℝ))) :=
      (((hb_meas.comp (measurable_id.prodMk hY₁_meas_s)).sub
        (hb_meas.comp (measurable_id.prodMk hY₂_meas_s))).aestronglyMeasurable.add
          ((hh₁_int ω).1.sub (hh₂_int ω).1)).mono_set (Ioo_subset_Ioo_right (hu_le_t.trans ht.2))
    have hΔF_meas : AEStronglyMeasurable ΔF (volume.restrict (Ioo 0 (u : ℝ))) :=
      ((hF_meas.comp (measurable_id.prodMk hY₁_meas_s)).sub
        (hF_meas.comp (measurable_id.prodMk hY₂_meas_s))).aestronglyMeasurable.mono_set
          (Ioo_subset_Ioo_right (hu_le_t.trans ht.2))
    have hΔb_pt : ∀ s ∈ Ioo (0 : ℝ) (u : ℝ), ‖Δb s‖ ^ p ≤ (L + L_g) ^ p * M_n s ω ^ p :=
      fun s hs ↦ by
        have hs_τ : s.toNNReal ≤ τ_R ω := (Real.toNNReal_le_iff_le_coe.mpr hs.2.le).trans hu_τ
        have hsT : s ∈ Ioo (0 : ℝ) T := ⟨hs.1, hs.2.trans_le (hu_le_t.trans ht.2)⟩
        have h1 : ‖Δb s‖ ≤ (L + L_g) * M_n s ω := calc
          ‖Δb s‖ ≤ ‖bDrift s (Y₁ s.toNNReal ω) - bDrift s (Y₂ s.toNNReal ω)‖ +
              ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ := norm_add_le _ _
          _ ≤ L * ‖Y₁ s.toNNReal ω - Y₂ s.toNNReal ω‖ +
              L_g * ‖Y₁ s.toNNReal ω - Y₂ s.toNNReal ω‖ :=
            add_le_add ((isGloballyLipschitzInState_iff.mp hbL).2 s hs.1 _ _)
              (hh_lip s hsT hs_τ)
          _ = (L + L_g) * ‖Y₁ s.toNNReal ω - Y₂ s.toNNReal ω‖ := by ring
          _ ≤ (L + L_g) * M_n s ω :=
            mul_le_mul_of_nonneg_left (hnorm_diff s hs) (add_nonneg hL hLg)
        exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le).trans_eq
          (Real.mul_rpow (add_nonneg hL hLg) (hM_n_nn s ω))
    have hΔF_pt : ∀ s ∈ Ioo (0 : ℝ) (u : ℝ), ‖ΔF s‖ ^ p ≤ L ^ p * M_n s ω ^ p := fun s hs ↦ by
      have h1 : ‖ΔF s‖ ≤ L * M_n s ω :=
        ((isGloballyLipschitzInState_iff.mp hFL).2 s hs.1 _ _).trans
          (mul_le_mul_of_nonneg_left (hnorm_diff s hs) hL)
      exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le).trans_eq
        (Real.mul_rpow hL (hM_n_nn s ω))
    have hΔb_lp : IntegrableOn (fun s ↦ ‖Δb s‖ ^ p) (Ioo 0 (u : ℝ)) volume :=
      ((hM_int_t.mono_set (Ioo_subset_Ioo_right hu_le_t)).const_mul ((L + L_g) ^ p)).mono'
        (rpow_aestronglyMeasurable hΔb_meas.norm p)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hΔb_pt s hs)
    have hΔF_lp : IntegrableOn (fun s ↦ ‖ΔF s‖ ^ p) (Ioo 0 (u : ℝ)) volume :=
      ((hM_int_t.mono_set (Ioo_subset_Ioo_right hu_le_t)).const_mul (L ^ p)).mono'
        (rpow_aestronglyMeasurable hΔF_meas.norm p)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hΔF_pt s hs)
    have hterm1 : ‖factorizationOp b ev hev 1 0 Δb (u : ℝ)‖ ^ p ≤
        C_drift * (L + L_g) ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p := by
      have h1 := norm_factorizationOp_rpow_le b hev (α := 1) (lam := 0) (p := p) (T := (u : ℝ))
        (t := (u : ℝ)) hp_gt1 ((div_lt_one hp_pos).mpr hp_gt1) le_rfl u.coe_nonneg le_rfl
        hΔb_meas hΔb_lp
      have hu_pow : (u : ℝ) ^ (p * 1 - 1) ≤ T ^ (p * 1 - 1) :=
        Real.rpow_le_rpow u.coe_nonneg (hu_le_t.trans ht.2) (by linarith)
      have hint_le : ∫ s in Ioo 0 (u : ℝ), ‖Δb s‖ ^ p ≤
          (L + L_g) ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p := by
        calc ∫ s in Ioo 0 (u : ℝ), ‖Δb s‖ ^ p
            ≤ ∫ s in Ioo 0 (u : ℝ), (L + L_g) ^ p * M_n s ω ^ p :=
              setIntegral_mono_on hΔb_lp
                ((hM_int_t.mono_set (Ioo_subset_Ioo_right hu_le_t)).const_mul _)
                measurableSet_Ioo hΔb_pt
          _ = (L + L_g) ^ p * ∫ s in Ioo 0 (u : ℝ), M_n s ω ^ p := integral_const_mul _ _
          _ ≤ (L + L_g) ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_set hM_int_t
                (Eventually.of_forall fun s ↦ Real.rpow_nonneg (hM_n_nn s ω) p)
                (ae_subset.mpr (by
                  rw [show Ioo (0 : ℝ) (u : ℝ) \ Ioo 0 t = ∅ from
                    Set.sdiff_eq_empty.mpr (Ioo_subset_Ioo_right hu_le_t)]
                  simp)))
                (Real.rpow_nonneg (add_nonneg hL hLg) p)
      have hC_nn : 0 ≤ C_drift := by dsimp [C_drift]; positivity
      have hden_pos : (0 : ℝ) < ((1 - 1) * (p / (p - 1)) + 1) ^ (p - 1) := by positivity
      calc ‖factorizationOp b ev hev 1 0 Δb (u : ℝ)‖ ^ p
          ≤ C_drift * ∫ s in Ioo 0 (u : ℝ), ‖Δb s‖ ^ p :=
            h1.trans (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hu_pow hden_pos.le)
              (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
        _ ≤ C_drift * ((L + L_g) ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p) :=
            mul_le_mul_of_nonneg_left hint_le hC_nn
        _ = C_drift * (L + L_g) ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p := by ring
    have hterm2 : ‖burgersConvOp b ev hev ϑ 0 ΔF (u : ℝ)‖ ^ p ≤
        C_burg * L ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p := by
      have h1 := norm_burgersConvOp_rpow_le b hev hϑ hp_1ϑ le_rfl u.coe_nonneg le_rfl
        hΔF_meas hΔF_lp
      have h1ϑ_p : 0 < p * (1 - ϑ) - 1 := by
        have := (div_lt_iff₀ (sub_pos.mpr hϑ.2)).mp hp_1ϑ; linarith
      have hu_pow : (u : ℝ) ^ (p * (1 - ϑ) - 1) ≤ T ^ (p * (1 - ϑ) - 1) :=
        Real.rpow_le_rpow u.coe_nonneg (hu_le_t.trans ht.2) h1ϑ_p.le
      have hden_pos : 0 < ((-ϑ) * (p / (p - 1)) + 1) ^ (p - 1) := by
        have hden : 0 < (-ϑ) * (p / (p - 1)) + 1 := by
          rw [show (-ϑ) * (p / (p - 1)) + 1 = (p * (1 - ϑ) - 1) / (p - 1) by
            field_simp [sub_ne_zero.mpr hp_gt1.ne']; ring]
          exact div_pos h1ϑ_p (sub_pos.mpr hp_gt1)
        exact Real.rpow_pos_of_pos hden _
      have hint_le : ∫ s in Ioo 0 (u : ℝ), ‖ΔF s‖ ^ p ≤
          L ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p := by
        calc ∫ s in Ioo 0 (u : ℝ), ‖ΔF s‖ ^ p
            ≤ ∫ s in Ioo 0 (u : ℝ), L ^ p * M_n s ω ^ p :=
              setIntegral_mono_on hΔF_lp
                ((hM_int_t.mono_set (Ioo_subset_Ioo_right hu_le_t)).const_mul _)
                measurableSet_Ioo hΔF_pt
          _ = L ^ p * ∫ s in Ioo 0 (u : ℝ), M_n s ω ^ p := integral_const_mul _ _
          _ ≤ L ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_set hM_int_t
                (Eventually.of_forall fun s ↦ Real.rpow_nonneg (hM_n_nn s ω) p)
                (ae_subset.mpr (by
                  rw [show Ioo (0 : ℝ) (u : ℝ) \ Ioo 0 t = ∅ from
                    Set.sdiff_eq_empty.mpr (Ioo_subset_Ioo_right hu_le_t)]
                  simp))) (Real.rpow_nonneg hL p)
      have hC_nn : 0 ≤ C_burg :=
        mul_nonneg (Real.rpow_nonneg (Real.rpow_nonneg
          (div_nonneg hϑ.1.le (Real.exp_nonneg 1)) _) _)
          (div_nonneg (Real.rpow_nonneg hT.le _) hden_pos.le)
      calc ‖burgersConvOp b ev hev ϑ 0 ΔF (u : ℝ)‖ ^ p
          ≤ C_burg * ∫ s in Ioo 0 (u : ℝ), ‖ΔF s‖ ^ p :=
            h1.trans (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hu_pow hden_pos.le)
                (Real.rpow_nonneg (Real.rpow_nonneg
                  (div_nonneg hϑ.1.le (Real.exp_nonneg 1)) _) _))
              (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
        _ ≤ C_burg * (L ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p) :=
            mul_le_mul_of_nonneg_left hint_le hC_nn
        _ = C_burg * L ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p := by ring
    have hterm3 : ‖(Real.sin (η * Real.pi) / Real.pi) •
        factorizationOp b ev hev η 0 (fun s ↦ Z_τ s.toNNReal ω) (u : ℝ)‖ ^ p ≤
        C_fac * ∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p := by
      rw [norm_smul, Real.norm_eq_abs, Real.mul_rpow (abs_nonneg _) (norm_nonneg _)]
      have hfac_le := norm_factorizationOp_rpow_le b hev (α := η) (lam := 0) (p := p) (T := t)
        (t := (u : ℝ)) hp_gt1 hη_mem.1 le_rfl u.coe_nonneg hu_le_t
        ((hZ_s_meas ω).mono_set (Ioo_subset_Ioo_right ht.2))
        (hZ_lp.mono_set (Ioo_subset_Ioo_right ht.2))
      have hηp : 0 < p * η - 1 := by
        have := (div_lt_iff₀ hp_pos).mp hη_mem.1; linarith
      have ht_pow : t ^ (p * η - 1) ≤ T ^ (p * η - 1) :=
        Real.rpow_le_rpow ht.1 ht.2 hηp.le
      have hden_pos : 0 < ((η - 1) * (p / (p - 1)) + 1) ^ (p - 1) := by
        have hden : 0 < (η - 1) * (p / (p - 1)) + 1 := by
          rw [show (η - 1) * (p / (p - 1)) + 1 = (p * η - 1) / (p - 1) by
            field_simp [sub_ne_zero.mpr hp_gt1.ne']; ring]
          exact div_pos hηp (sub_pos.mpr hp_gt1)
        exact Real.rpow_pos_of_pos hden _
      calc |Real.sin (η * Real.pi) / Real.pi| ^ p *
            ‖factorizationOp b ev hev η 0 (fun s ↦ Z_τ s.toNNReal ω) (u : ℝ)‖ ^ p
          ≤ |Real.sin (η * Real.pi) / Real.pi| ^ p *
            ((T ^ (p * η - 1) / (((η - 1) * (p / (p - 1)) + 1) ^ (p - 1))) *
              ∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p) :=
            mul_le_mul_of_nonneg_left (hfac_le.trans (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right ht_pow hden_pos.le)
              (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _)))
              (Real.rpow_nonneg (abs_nonneg _) p)
        _ = C_fac * ∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p := by dsimp [C_fac]; ring
    have h4 : ‖Y₁ u ω - Y₂ u ω‖ ^ p ≤
        4 ^ p * (0 ^ p + ‖factorizationOp b ev hev 1 0 Δb (u : ℝ)‖ ^ p +
          ‖burgersConvOp b ev hev ϑ 0 ΔF (u : ℝ)‖ ^ p +
          ‖(Real.sin (η * Real.pi) / Real.pi) •
            factorizationOp b ev hev η 0 (fun s ↦ Z_τ s.toNNReal ω) (u : ℝ)‖ ^ p) := by
      have h0 : ‖Y₁ u ω - Y₂ u ω‖ ≤
          0 + ‖factorizationOp b ev hev 1 0 Δb (u : ℝ)‖ +
            ‖burgersConvOp b ev hev ϑ 0 ΔF (u : ℝ)‖ +
            ‖(Real.sin (η * Real.pi) / Real.pi) •
              factorizationOp b ev hev η 0 (fun s ↦ Z_τ s.toNNReal ω) (u : ℝ)‖ := by
        rw [hdiff_eq, zero_add]
        exact (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      exact (Real.rpow_le_rpow (norm_nonneg _) h0 hp_pos.le).trans
        (rpow_add_four_le hp_gt1.le le_rfl (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))
    rw [Real.zero_rpow hp_pos.ne', zero_add] at h4
    have h4_nn : 0 ≤ (4 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
    calc ‖Y₁ u ω - Y₂ u ω‖ ^ p
        ≤ 4 ^ p * (C_drift * (L + L_g) ^ p * (∫ s in Ioo 0 t, M_n s ω ^ p) +
            C_burg * L ^ p * (∫ s in Ioo 0 t, M_n s ω ^ p) +
            C_fac * (∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p)) :=
          h4.trans (mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add hterm1 hterm2) hterm3) h4_nn)
      _ = _ := by ring
  let B : ℝ := 4 ^ p * (C_drift * (L + L_g) ^ p + C_burg * L ^ p) * (∫ s in Ioo 0 t, M_n s ω ^ p) +
    4 ^ p * C_fac * (∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p)
  have hB_nn : 0 ≤ B := by
    have hden_b : 0 < (-ϑ) * (p / (p - 1)) + 1 := by
      have h1 := (div_lt_iff₀ (sub_pos.mpr hϑ.2)).mp hp_1ϑ
      rw [show (-ϑ) * (p / (p - 1)) + 1 = (p * (1 - ϑ) - 1) / (p - 1) by
        field_simp [sub_ne_zero.mpr hp_gt1.ne']; ring]
      exact div_pos (by linarith) (sub_pos.mpr hp_gt1)
    have hden_f : 0 < (η - 1) * (p / (p - 1)) + 1 := by
      have h1 := (div_lt_iff₀ hp_pos).mp hη_mem.1
      rw [show (η - 1) * (p / (p - 1)) + 1 = (p * η - 1) / (p - 1) by
        field_simp [sub_ne_zero.mpr hp_gt1.ne']; ring]
      exact div_pos (by linarith) (sub_pos.mpr hp_gt1)
    have hC1 : 0 ≤ C_drift := by dsimp [C_drift]; positivity
    have hC2 : 0 ≤ C_burg := mul_nonneg
      (Real.rpow_nonneg (Real.rpow_nonneg (div_nonneg hϑ.1.le (Real.exp_nonneg 1)) _) _)
      (div_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hden_b.le _))
    have hC3 : 0 ≤ C_fac := mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (div_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hden_f.le _))
    refine add_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (add_nonneg (mul_nonneg hC1 (Real.rpow_nonneg (add_nonneg hL hLg) _))
        (mul_nonneg hC2 (Real.rpow_nonneg hL _))))
      (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ Real.rpow_nonneg (hM_n_nn s ω) _))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC3)
        (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
  have hM_le : M_n t ω ≤ B ^ (1 / p) := by
    rw [hM_n_eq t ht ω]
    refine csSup_le ⟨‖Y₁ 0 ω - Y₂ 0 ω‖, 0, mem_Iic.mpr bot_le, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    calc ‖Y₁ u ω - Y₂ u ω‖ = (‖Y₁ u ω - Y₂ u ω‖ ^ p) ^ (1 / p) := by
          rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp_pos.ne', Real.rpow_one]
      _ ≤ B ^ (1 / p) := Real.rpow_le_rpow (Real.rpow_nonneg (norm_nonneg _) _) (hu_bound u hu)
          (by positivity)
  calc M_n t ω ^ p ≤ (B ^ (1 / p)) ^ p := Real.rpow_le_rpow (hM_n_nn t ω) hM_le hp_pos.le
    _ = B := by rw [← Real.rpow_mul hB_nn, one_div_mul_cancel hp_pos.ne', Real.rpow_one]

omit [CompleteSpace H] [MeasurableSpace H] in
/-- Integrated BDG bound for the homogeneous stopped diffusion difference `Z_τ`. -/
private lemma stopped_diff_bdg_integral_bound {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hev : ∀ k, 0 ≤ ev k} {L T p η C_bdg r_exp γ C_hs : ℝ}
    (hL : 0 ≤ L) (hT : 0 < T) (hp_gt2 : 2 < p) (hC_bdg : 0 < C_bdg)
    (hγ_pos : 0 < γ) (hγ_eq : γ = 1 - 2 * η - r_exp) (hC_hs : 0 < C_hs)
    (he₀_bd : ∀ k, ‖e₀ k‖ ≤ M₀)
    (hexp_bound : ∀ {u : ℝ}, 0 < u →
      Summable (fun k ↦ Real.exp (-2 * (ev k + 0) * u)) ∧
      M₀ ^ 2 * (∑' k, Real.exp (-2 * (ev k + 0) * u)) ≤ C_hs * u ^ (-r_exp))
    {Φ_τ : ℝ≥0 → Ω → (H₀ →L[ℝ] H)} {Z_τ : ℝ≥0 → Ω → H} {M_n : ℝ → Ω → ℝ}
    (hΦ_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T → IsSymmetricOnBasis b e₀ (Φ_τ s ω))
    (hZ_prod_int : Integrable (fun q : ℝ × Ω ↦ ‖Z_τ q.1.toNNReal q.2‖ ^ p)
      ((volume.restrict (Ioo 0 T)).prod P))
    (hZ_bdg : ∀ s ∈ Icc (0 : ℝ) T,
      Integrable (fun ω ↦ (∫ r in Ioo 0 s, (s - r) ^ (-2 * η) *
        ∑' j, ‖Real.exp (-0 * (s - r)) •
          b.spectralSemigroupOp ev hev (s - r) (Φ_τ r.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2)) P ∧
      ∫ ω, ‖Z_τ s.toNNReal ω‖ ^ p ∂P ≤ C_bdg *
        ∫ ω, (∫ r in Ioo 0 s, (s - r) ^ (-2 * η) *
          ∑' j, ‖Real.exp (-0 * (s - r)) •
            b.spectralSemigroupOp ev hev (s - r) (Φ_τ r.toNNReal ω (e₀ j))‖ ^ 2) ^ (p / 2) ∂P)
    (hΦ_lip : ∀ᵐ ω ∂P, ∀ r ∈ Ioo (0 : ℝ) T, ‖Φ_τ r.toNNReal ω‖ ≤ L * M_n r ω)
    (hM_n_nn : ∀ t ω, 0 ≤ M_n t ω) (hM_n_prod_meas : Measurable (fun q : ℝ × Ω ↦ M_n q.1 q.2))
    (hM_bd : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T, M_n t ω ≤ 1)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    ∫ ω, (∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p) ∂P ≤
      C_bdg * (C_hs * (T ^ γ / γ)) ^ (p / 2) * L ^ p *
        ∫ r in Ioo 0 t, (∫ ω, M_n r ω ^ p ∂P) := by
  have hp_pos : 0 < p := by linarith
  have hZ_sub : Integrable (fun q : ℝ × Ω ↦ ‖Z_τ q.1.toNNReal q.2‖ ^ p)
      ((volume.restrict (Ioo 0 t)).prod P) :=
    hZ_prod_int.mono_measure (Measure.prod_mono
      (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
  rw [← integral_prod_symm _ hZ_sub, integral_prod _ hZ_sub]
  have hM_prod : Integrable (fun q : ℝ × Ω ↦ M_n q.1 q.2 ^ p)
      ((volume.restrict (Ioo 0 t)).prod P) :=
    (integrable_const (1 : ℝ)).mono' (hM_n_prod_meas.pow_const p).aestronglyMeasurable
      ((ae_prod_fst_mem_Ioo.and (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        hM_bd)).mono fun q ⟨hq1, hq2⟩ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn q.1 q.2) p)]
        exact (Real.rpow_le_rpow (hM_n_nn q.1 q.2)
          (hq2 q.1 ⟨hq1.1.le, hq1.2.le.trans ht.2⟩) hp_pos.le).trans_eq (Real.one_rpow p))
  let H_n : ℝ × Ω → ℝ := fun q ↦
    (∫ s in Ioo 0 q.1, (q.1 - s) ^ (γ - 1) * (L * M_n s q.2) ^ 2) ^ (p / 2)
  have hkern_slice : ∀ {r : ℝ} {ω : Ω}, r ∈ Icc 0 T → (∀ s ∈ Icc 0 T, M_n s ω ≤ 1) →
      IntegrableOn (fun s ↦ (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2) (Ioo 0 r) volume ∧
      ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2 ≤ (T ^ γ / γ) * L ^ 2 := by
    intro r ω hr hω
    have hsm : AEStronglyMeasurable (fun s ↦ (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2)
        (volume.restrict (Ioo 0 r)) :=
      (((measurable_const.sub measurable_id).pow_const (γ - 1)).mul
        ((measurable_const.mul (hM_n_prod_meas.comp
          (measurable_id.prodMk measurable_const))).pow_const 2)).aestronglyMeasurable
    have hint_pow : IntegrableOn (fun s ↦ (r - s) ^ (γ - 1)) (Ioo 0 r) volume := by
      simpa only [show -(1 - γ) = γ - 1 by ring] using
        (integrableOn_rpow_sub_Ioo (α := 1 - γ) (by linarith) hr.1).1
    have hdom := hint_pow.mul_const (L ^ 2)
    have hpt : ∀ s ∈ Ioo 0 r, (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2 ≤ (r - s) ^ (γ - 1) * L ^ 2 :=
      fun s hs ↦ mul_le_mul_of_nonneg_left
        (by
          have h1 : L * M_n s ω ≤ L := by
            simpa using mul_le_mul_of_nonneg_left (hω s ⟨hs.1.le, hs.2.le.trans hr.2⟩) hL
          exact pow_le_pow_left₀ (mul_nonneg hL (hM_n_nn s ω)) h1 2)
        (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
    have hint : IntegrableOn (fun s ↦ (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2) (Ioo 0 r) volume :=
      hdom.mono' hsm ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
          (sq_nonneg _))]
        exact hpt s hs)
    refine ⟨hint, (setIntegral_mono_on hint hdom measurableSet_Ioo hpt).trans ?_⟩
    rw [integral_mul_const]
    have hval : ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) = r ^ γ / γ := by
      rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hr.1]
      have hsub := intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (γ - 1)) r
        (a := 0) (b := r)
      rw [sub_self, sub_zero] at hsub
      rw [hsub, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < γ - 1))]
      simp [sub_add_cancel, Real.zero_rpow hγ_pos.ne']
    rw [hval]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Real.rpow_le_rpow hr.1 hr.2 hγ_pos.le) hγ_pos.le) (sq_nonneg _)
  have hH_n_prod_int : Integrable H_n ((volume.restrict (Ioo 0 t)).prod P) := by
    let G2 : (ℝ × Ω) × ℝ → ℝ := fun q ↦
      if q.2 < q.1.1 then (q.1.1 - q.2) ^ (γ - 1) * (L * M_n q.2 q.1.2) ^ 2 else 0
    have hG2_meas : Measurable G2 :=
      Measurable.ite (measurableSet_lt measurable_snd (measurable_fst.comp measurable_fst))
        ((by fun_prop : Measurable fun q : (ℝ × Ω) × ℝ ↦ (q.1.1 - q.2) ^ (γ - 1)).mul
          ((measurable_const.mul (hM_n_prod_meas.comp (measurable_snd.prodMk
            (measurable_snd.comp measurable_fst)))).pow_const 2)) measurable_const
    refine (integrable_const (((T ^ γ / γ) * L ^ 2) ^ (p / 2))).mono'
      ((rpow_aestronglyMeasurable (hG2_meas.stronglyMeasurable.integral_prod_right'
        (ν := volume.restrict (Ioo 0 t)) |>.aestronglyMeasurable) (p / 2)).congr
        (ae_prod_fst_mem_Ioo.mono fun ⟨r, ω⟩ hr ↦ by
          have hsub : Ioo 0 t ∩ Iio r = Ioo 0 r := by
            ext s; simp only [mem_inter_iff, mem_Ioo, mem_Iio]
            exact ⟨fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨h1, h3⟩, fun ⟨h1, h2⟩ ↦ ⟨⟨h1, h2.trans hr.2⟩, h2⟩⟩
          have hind : (fun s ↦ G2 ((r, ω), s)) =
              (Iio r).indicator (fun s ↦ (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2) := by
            ext s; dsimp [G2]; by_cases h : s < r <;> simp [h]
          change (∫ s in Ioo 0 t, G2 ((r, ω), s)) ^ (p / 2) = H_n (r, ω)
          dsimp [H_n]; rw [hind, setIntegral_indicator measurableSet_Iio, hsub]))
      ((ae_prod_fst_mem_Ioo.and (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        hM_bd)).mono fun ⟨r, ω⟩ ⟨hr, hω⟩ ↦ by
        have hint_nn : 0 ≤ ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2 :=
          setIntegral_nonneg measurableSet_Ioo fun s hs ↦
            mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (sq_nonneg _)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg hint_nn _)]
        exact Real.rpow_le_rpow hint_nn (hkern_slice ⟨hr.1.le, hr.2.le.trans ht.2⟩ hω).2
          (by positivity))
  have hslice_bd : ∀ r ∈ Ioo (0 : ℝ) t,
      ∫ ω, ‖Z_τ r.toNNReal ω‖ ^ p ∂P ≤
        (C_bdg * C_hs ^ (p / 2)) * ∫ ω, H_n (r, ω) ∂P := fun r hr ↦ by
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le.trans ht.2⟩
    have hbdg := hZ_bdg r hrT
    refine hbdg.2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC_bdg.le
    rw [← integral_const_mul]
    have hHr_int : Integrable (fun ω ↦ H_n (r, ω)) P :=
      (integrable_const (((T ^ γ / γ) * L ^ 2) ^ (p / 2))).mono'
        (by
          have hG2r : Measurable (fun q : Ω × ℝ ↦
              if q.2 < r then (r - q.2) ^ (γ - 1) * (L * M_n q.2 q.1) ^ 2 else 0) :=
            Measurable.ite (measurableSet_lt measurable_snd measurable_const)
              ((by fun_prop : Measurable fun q : Ω × ℝ ↦ (r - q.2) ^ (γ - 1)).mul
                ((measurable_const.mul (hM_n_prod_meas.comp
                  (measurable_snd.prodMk measurable_fst))).pow_const 2)) measurable_const
          refine (rpow_aestronglyMeasurable (hG2r.stronglyMeasurable.integral_prod_right'
            (ν := volume.restrict (Ioo 0 r)) |>.aestronglyMeasurable) (p / 2)).congr
            (Eventually.of_forall fun ω ↦ ?_)
          dsimp [H_n]; congr 1
          exact setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by simp [hs.2])
        (hM_bd.mono fun ω hω ↦ by
          have hnn : 0 ≤ ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2 :=
            setIntegral_nonneg measurableSet_Ioo fun s hs ↦
              mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (sq_nonneg _)
          rw [Real.norm_of_nonneg (Real.rpow_nonneg hnn _)]
          exact Real.rpow_le_rpow hnn (hkern_slice hrT hω).2 (by positivity))
    refine integral_mono_ae hbdg.1 (hHr_int.const_mul (C_hs ^ (p / 2))) ?_
    filter_upwards [hΦ_lip, hM_bd] with ω hω_lip hω_bd
    have hdom_nn : 0 ≤ ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2 :=
      setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (sq_nonneg _)
    rw [← Real.mul_rpow hC_hs.le hdom_nn]
    refine Real.rpow_le_rpow
      (setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (tsum_nonneg fun _ ↦ sq_nonneg _))
      ?_ (by positivity)
    rw [← integral_const_mul]
    by_cases hint_lhs : IntegrableOn (fun s ↦ (r - s) ^ (-2 * η) *
        ∑' j, ‖Real.exp (-0 * (r - s)) •
          b.spectralSemigroupOp ev hev (r - s) (Φ_τ s.toNNReal ω (e₀ j))‖ ^ 2) (Ioo 0 r) volume
    · refine setIntegral_mono_on hint_lhs ((hkern_slice hrT hω_bd).1.const_mul C_hs)
        measurableSet_Ioo fun s hs ↦ ?_
      have hs_pos : 0 < (s.toNNReal : ℝ) := by rw [Real.coe_toNNReal s hs.1.le]; exact hs.1
      have hs_leT : (s.toNNReal : ℝ) ≤ T := by
        rw [Real.coe_toNNReal s hs.1.le]; exact hs.2.le.trans hrT.2
      exact singular_hs_pointwise_le (hev := hev) (r_exp := r_exp) (C_hs := C_hs)
        he₀_bd hγ_eq hC_hs hexp_bound (hΦ_symm s.toNNReal ω hs_pos hs_leT) hs.2
        (hω_lip s ⟨hs.1, hs.2.trans_le hrT.2⟩)
    · rw [integral_undef hint_lhs]
      exact setIntegral_nonneg measurableSet_Ioo fun s hs ↦
        mul_nonneg hC_hs.le (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (sq_nonneg _))
  have hH_n_step : ∫ r in Ioo 0 t, (∫ ω, H_n (r, ω) ∂P) ≤
      (T ^ γ / γ) ^ (p / 2) * L ^ p * ∫ s in Ioo 0 t, (∫ ω, M_n s ω ^ p ∂P) := by
    rw [integral_integral_swap (f := fun r ω ↦ H_n (r, ω)) hH_n_prod_int,
      integral_integral_swap (f := fun s ω ↦ M_n s ω ^ p) hM_prod, ← integral_const_mul]
    refine integral_mono_ae hH_n_prod_int.swap.integral_prod_left
      (hM_prod.swap.integral_prod_left.const_mul _) (hM_bd.mono fun ω hω ↦ ?_)
    have hhf := integral_rpow_kernel_holder_fubini (q := p / 2) (γ := γ) (T := T) (t := t)
      (R := L ^ 2) (f := fun s ↦ (L * M_n s ω) ^ 2)
      (by linarith : 1 < p / 2) hγ_pos hT ht.2 (sq_nonneg L)
      ((measurable_const.mul (hM_n_prod_meas.comp
        (measurable_id.prodMk measurable_const))).pow_const (2 : ℕ))
      (fun _ ↦ sq_nonneg _) (fun s hs ↦ by
        have h1 : L * M_n s ω ≤ L := by
          simpa using mul_le_mul_of_nonneg_left (hω s ⟨hs.1.le, hs.2.le⟩) hL
        exact pow_le_pow_left₀ (mul_nonneg hL (hM_n_nn s ω)) h1 2)
    refine hhf.trans_eq ?_
    dsimp only
    rw [mul_assoc]
    congr 1
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
    rw [← Real.rpow_natCast (L * M_n s ω) 2,
      ← Real.rpow_mul (mul_nonneg hL (hM_n_nn s ω)),
      show (2 : ℕ) * (p / 2) = p by push_cast; ring,
      Real.mul_rpow hL (hM_n_nn s ω)]
  exact (((setIntegral_mono_on hZ_sub.integral_prod_left
    (hH_n_prod_int.integral_prod_left.const_mul _) measurableSet_Ioo hslice_bd).trans_eq
    (integral_const_mul _ _)).trans (mul_le_mul_of_nonneg_left hH_n_step
    (mul_nonneg hC_bdg.le (Real.rpow_nonneg hC_hs.le _)))).trans_eq (by
      rw [Real.mul_rpow hC_hs.le (div_nonneg (Real.rpow_nonneg hT.le γ) hγ_pos.le)]; ring)

/-- **Unconditional pathwise uniqueness and stopping-time localization** for globally Lipschitz
feedback Burgers mild SPDEs: if `Y₁` and `Y₂` solve the feedback Burgers mild SPDE with the same
initial condition `x₀`, globally state-Lipschitz linear-growth `(bDrift, FDrift, σ)`,
basis-symmetric `σ`, and feedback drifts `h₁, h₂` satisfying
`‖h₁ s ω - h₂ s ω‖ ≤ L_g * ‖Y₁ s ω - Y₂ s ω‖` for `s ≤ τ ω` (with `τ ≤ T` a bounded stopping
time), then `Y₁ t ω = Y₂ t ω` for all `t ≤ τ ω`, `P`-almost surely. -/
theorem ae_eq_on_stoppingTime_of_lipschitz [BorelSpace H]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L L_g T : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L) (hLg : 0 ≤ L_g)
    (hT : 0 < T) {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ t x))
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {h₁ h₂ : ℝ≥0 → Ω → H} {x₀ : H} {Y₁ Y₂ : ℝ≥0 → Ω → H}
    {τ : Ω → ℝ≥0}
    (hY₁ : IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ h₁ x₀ Y₁)
    (hY₂ : IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ h₂ x₀ Y₂)
    (hh₁_int : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h₁ s.toNNReal ω)
      (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s : ℝ ↦ ‖h₁ s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume)
    (hh₂_int : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h₂ s.toNNReal ω)
      (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s : ℝ ↦ ‖h₂ s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume)
    (hτ_le : ∀ ω, τ ω ≤ T.toNNReal)
    (hτ_stop : ∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ ω ≤ t})
    (hh_lip : ∀ᵐ ω ∂P, ∀ s ∈ Ioo (0 : ℝ) T, s.toNNReal ≤ τ ω →
      ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ≤ L_g * ‖Y₁ s.toNNReal ω - Y₂ s.toNNReal ω‖) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ τ ω → Y₁ t ω = Y₂ t ω := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hemb' := isSpectralEmbedding_iff.mp hemb
  have hgap := hemb'.1
  have hev := hgap.nonneg_at
  have hη₀_pos : 0 < η₀ := (hasSpectralSummabilityGap_iff ev c η₀).mp hgap |>.2.1
  have hη₀_lt1 : η₀ < 1 := (hasSpectralSummabilityGap_iff ev c η₀).mp hgap |>.2.2.1
  have he₀_bd : ∀ k, ‖e₀ k‖ ≤ M₀ := hemb'.2.2.2.2
  rcases isFeedbackBurgersMildSolution_iff.mp hY₁ with
    ⟨hβ, hY₁_adapt, hY₁_cont, I₁, hI₁_conv, hmild₁⟩
  rcases isFeedbackBurgersMildSolution_iff.mp hY₂ with
    ⟨_, hY₂_adapt, hY₂_cont, I₂, hI₂_conv, hmild₂⟩
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  let p : ℝ := max (2 / η₀) (1 / (1 - ϑ)) + 1
  have hp_2η : 2 / η₀ < p := lt_of_le_of_lt (le_max_left _ _) (lt_add_one _)
  have hp_1ϑ : 1 / (1 - ϑ) < p := lt_of_le_of_lt (le_max_right _ _) (lt_add_one _)
  have hp_gt2 : 2 < p := by
    have h2 : (2 : ℝ) < 2 / η₀ := (lt_div_iff₀ hη₀_pos).mpr (by nlinarith)
    exact h2.trans hp_2η
  have hp_gt1 : 1 < p := by linarith
  have hp_pos : 0 < p := by linarith
  have h1p_lt : 1 / p < η₀ / 2 := by
    rw [div_lt_div_iff₀ hp_pos zero_lt_two, one_mul]
    have := (div_lt_iff₀ hη₀_pos).mp hp_2η; linarith
  let η : ℝ := (1 / p + η₀ / 2) / 2
  have hη_mem : η ∈ Ioo (1 / p) (η₀ / 2) := ⟨by dsimp [η]; linarith, by dsimp [η]; linarith⟩
  have hη_pos : 0 < η := lt_trans (by positivity) hη_mem.1
  let r_exp : ℝ := 1 - (η + η₀ / 2)
  have hr_pos : 0 < r_exp := by dsimp [r_exp]; linarith [hη_mem.2, hη₀_lt1]
  let γ : ℝ := 1 - 2 * η - r_exp
  have hγ_pos : 0 < γ := by dsimp [γ, r_exp]; linarith [hη_mem.2]
  have hsum_ev : Summable (fun k ↦ (ev k) ^ (-r_exp)) :=
    hgap.2.2.2.2 (η + η₀ / 2) ⟨by linarith, by linarith [hη_mem.2]⟩
  let Kr : ℝ := (r_exp / (2 * Real.exp 1)) ^ r_exp
  let C_hs : ℝ := M₀ ^ 2 * Kr * ∑' k, (ev k) ^ (-r_exp)
  have hC_hs_pos : 0 < C_hs := mul_pos (mul_pos (sq_pos_of_pos hemb'.2.2.1)
    (Real.rpow_pos_of_pos (div_pos hr_pos (by positivity)) r_exp))
    (hsum_ev.tsum_pos (fun k ↦ Real.rpow_nonneg (hev k) _) 0
      (Real.rpow_pos_of_pos (hgap.pos_at 0) _))
  have hexp_bound : ∀ {u : ℝ}, 0 < u →
      Summable (fun k ↦ Real.exp (-2 * (ev k + 0) * u)) ∧
      M₀ ^ 2 * (∑' k, Real.exp (-2 * (ev k + 0) * u)) ≤ C_hs * u ^ (-r_exp) := fun {u} hu ↦ by
    have hpt : ∀ k, Real.exp (-2 * (ev k + 0) * u) ≤ (Kr * u ^ (-r_exp)) * (ev k) ^ (-r_exp) :=
      fun k ↦ by
        have hevk := hgap.pos_at k
        have hrp := exp_neg_two_mul_le_rpow hr_pos (mul_pos hevk hu)
        rw [Real.mul_rpow hevk.le hu.le] at hrp
        simpa only [add_zero, mul_assoc] using hrp.trans_eq (by dsimp [Kr]; ring)
    have hsumm := Summable.of_nonneg_of_le (fun _ ↦ Real.exp_nonneg _) hpt (hsum_ev.mul_left _)
    refine ⟨hsumm, ?_⟩
    have hle := mul_le_mul_of_nonneg_left
      (hsumm.tsum_le_tsum hpt (hsum_ev.mul_left _)) (sq_nonneg M₀)
    rw [tsum_mul_left] at hle; exact hle.trans_eq (by dsimp [C_hs]; ring)
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  let D : ℝ≥0 → Ω → H := fun t ω ↦ Y₁ t ω - Y₂ t ω
  have hD_adapt : StronglyAdapted ℱ D := fun t ↦ (hY₁_adapt t).sub (hY₂_adapt t)
  have hD_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ D t ω) := fun ω ↦ (hY₁_cont ω).sub (hY₂_cont ω)
  let τ_hit : Ω → ℝ≥0 := firstHitTime T.toNNReal 1 D
  let τ_R : Ω → ℝ≥0 := fun ω ↦ min (τ ω) (τ_hit ω)
  have hτ_R_le : ∀ ω, τ_R ω ≤ T.toNNReal := fun ω ↦ (min_le_left _ _).trans (hτ_le ω)
  have hτ_hit_stop : ∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ_hit ω ≤ t} := fun t ht ↦
    measurableSet_firstHitTime_le ht 1 (fun s _ ↦ hD_adapt s) (fun ω ↦ (hD_cont ω).continuousOn)
  have hτ_R_stop : ∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | τ_R ω ≤ t} := fun t ht ↦
    measurableSet_min_stop_le ht hτ_stop hτ_hit_stop
  have hτ_meas : Measurable τ := by
    refine measurable_of_Iic fun r ↦ ?_
    by_cases hr : r ≤ T.toNNReal
    · exact ℱ.le r _ (hτ_stop r hr)
    · have huniv : τ ⁻¹' Iic r = Set.univ :=
        Set.eq_univ_of_forall fun ω ↦ (hτ_le ω).trans (le_of_not_ge hr)
      rw [huniv]; exact MeasurableSet.univ
  have hτ_R_meas : Measurable τ_R := hτ_meas.min (measurable_firstHitTime 1 hD_adapt hD_cont)
  have hmild₁_ae := feedbackBurgersMildSolution_ae_forall_Icc hemb hϑ hM hT hb_meas hF_meas hb hF
    hY₁_cont (isMildStochasticConv_iff.mp hI₁_conv).2.1 hh₁_int hmild₁
  have hmild₂_ae := feedbackBurgersMildSolution_ae_forall_Icc hemb hϑ hM hT hb_meas hF_meas hb hF
    hY₂_cont (isMildStochasticConv_iff.mp hI₂_conv).2.1 hh₂_int hmild₂
  have hD0_ae : ∀ᵐ ω ∂P, D 0 ω = 0 := by
    filter_upwards [hmild₁_ae, hmild₂_ae] with ω h1 h2
    have h10 := h1 0 ⟨le_rfl, hT.le⟩; have h20 := h2 0 ⟨le_rfl, hT.le⟩
    simp only [Real.toNNReal_zero, (isMildStochasticConv_iff.mp hI₁_conv).2.2.1 ω,
      (isMildStochasticConv_iff.mp hI₂_conv).2.2.1 ω, Ioo_self, Measure.restrict_empty,
      integral_zero_measure, burgersConvOp_zero, add_zero] at h10 h20
    simp [D, h10, h20]
  have hD_le1_ae : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ τ_hit ω → ‖D u ω‖ ≤ 1 :=
    norm_le_of_le_firstHitTime_ae hT (by simp : ‖(0 : H)‖ < 1) hD_cont hD0_ae
  let D_τ : ℝ≥0 → Ω → H := fun u ω ↦ D (min u (τ_R ω)) ω
  have hD_τ_cont : ∀ ω, Continuous (fun u : ℝ≥0 ↦ D_τ u ω) := fun ω ↦
    (hD_cont ω).comp (continuous_id.min continuous_const)
  have hD_prog : IsStronglyProgressiveOn ℱ T.toNNReal D :=
    isStronglyProgressiveOn_of_continuousOn (fun t _ ↦ hD_adapt t)
      (fun ω ↦ (hD_cont ω).continuousOn)
  have hD_τ_meas : ∀ u : ℝ≥0, Measurable (fun ω ↦ ‖D_τ u ω‖) :=
    measurable_stopped_process_norm hD_prog hτ_R_le hτ_R_meas
  let M_n : ℝ → Ω → ℝ := fun t ω ↦
    sSup ((fun u : ℝ≥0 ↦ ‖D_τ u ω‖) '' Iic (min t.toNNReal T.toNNReal))
  have hM_n_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ ω,
      M_n t ω = sSup ((fun u : ℝ≥0 ↦ ‖D u ω‖) '' Iic (min t.toNNReal (τ_R ω))) := fun t ht ω ↦ by
    have htT : t.toNNReal ≤ T.toNNReal :=
      Real.toNNReal_le_iff_le_coe.mpr (by rw [hT_coe]; exact ht.2)
    dsimp [M_n, D_τ]; rw [min_eq_left htT]; congr 1; ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨min u (τ_R ω), min_le_min_right (τ_R ω) hu, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have hvR : v ≤ τ_R ω := le_trans hv (min_le_right t.toNNReal (τ_R ω))
      exact ⟨v, le_trans hv (min_le_left t.toNNReal (τ_R ω)), by dsimp only; rw [min_eq_left hvR]⟩
  have hM_n_nn : ∀ t ω, 0 ≤ M_n t ω := fun t ω ↦
    (norm_nonneg (D_τ 0 ω)).trans (le_csSup
      (((isCompact_Iic_nnreal _).image (hD_τ_cont ω).norm).bddAbove) ⟨0, mem_Iic.mpr bot_le, rfl⟩)
  have hM_n_prod_meas : Measurable (fun q : ℝ × Ω ↦ M_n q.1 q.2) :=
    @measurable_runningSup_prod Ω H mΩ _ T hT D_τ hD_τ_meas hD_τ_cont
  have hM_n_bd_ae : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T, M_n t ω ≤ 1 :=
    hD_le1_ae.mono fun ω hω t ht ↦ by
      rw [hM_n_eq t ht ω]
      refine csSup_le ⟨‖D 0 ω‖, 0, mem_Iic.mpr bot_le, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hω u ((hu.trans (min_le_right _ _)).trans (min_le_right _ _))
  let Φ_τ : ℝ≥0 → Ω → (H₀ →L[ℝ] H) := fun s ω ↦
    if s ≤ τ_R ω then σ (s : ℝ) (Y₁ s ω) - σ (s : ℝ) (Y₂ s ω) else 0
  have hσ_prog : ∀ (Y : ℝ≥0 → Ω → H), StronglyAdapted ℱ Y → (∀ ω, Continuous (fun t ↦ Y t ω)) →
      ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ σ (s : ℝ) (Y s ω) (e₀ j)) :=
    fun Y hYa hYc j u hu ↦ by
      let mU : MeasurableSpace (Iic u × Ω) := Subtype.instMeasurableSpace.prod (ℱ u)
      have hYp : StronglyMeasurable[mU] (fun q : Iic u × Ω ↦ Y q.1.1 q.2) :=
        isStronglyProgressiveOn_of_continuousOn (fun s _ ↦ hYa s) (fun ω ↦ (hYc ω).continuousOn)
          u hu
      have ht_m : @Measurable (Iic u × Ω) ℝ mU inferInstance (fun q : Iic u × Ω ↦ (q.1.1 : ℝ)) :=
        (NNReal.continuous_coe.measurable.comp continuous_subtype_val.measurable).comp
          (@measurable_fst _ _ Subtype.instMeasurableSpace (ℱ u))
      exact ((hσ_meas j).comp (ht_m.prodMk hYp.measurable)).stronglyMeasurable
  have hΦ_τ_prog : ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ Φ_τ s ω (e₀ j)) :=
    fun j ↦ by
      have heq : (fun s ω ↦ Φ_τ s ω (e₀ j)) =
          fun s ω ↦ if s ≤ τ_R ω then
            σ (s : ℝ) (Y₁ s ω) (e₀ j) - σ (s : ℝ) (Y₂ s ω) (e₀ j) else 0 := by
        ext s ω; dsimp [Φ_τ]; split_ifs <;> simp
      rw [heq]
      exact isStronglyProgressiveOn_indicator_le_stop
        (fun u hu ↦ (hσ_prog Y₁ hY₁_adapt hY₁_cont j u hu).sub
          (hσ_prog Y₂ hY₂_adapt hY₂_cont j u hu)) hτ_R_stop
  have hΦ_τ_symm : ∀ (s : ℝ≥0) ω, 0 < (s : ℝ) → (s : ℝ) ≤ T →
      IsSymmetricOnBasis b e₀ (Φ_τ s ω) := fun s ω hs0 _ ↦ by
    dsimp [Φ_τ]; split_ifs
    · rw [isSymmetricOnBasis_iff]; intro j k
      simp only [sub_apply, inner_sub_left, inner_sub_right]
      rw [(isSymmetricOnBasis_iff.mp (hsymm (s : ℝ) hs0 (Y₁ s ω))) j k,
        (isSymmetricOnBasis_iff.mp (hsymm (s : ℝ) hs0 (Y₂ s ω))) j k]
    · rw [isSymmetricOnBasis_iff]; intro j k; simp
  have hΦ_lip : ∀ᵐ ω ∂P, ∀ r ∈ Ioo (0 : ℝ) T, ‖Φ_τ r.toNNReal ω‖ ≤ L * M_n r ω :=
    Eventually.of_forall fun ω r hr ↦ by
      dsimp [Φ_τ]; split_ifs with hle
      · rw [max_eq_left hr.1.le]
        have h1 := (isGloballyLipschitzInState_iff.mp hσL).2 r hr.1
          (Y₁ r.toNNReal ω) (Y₂ r.toNNReal ω)
        refine h1.trans (mul_le_mul_of_nonneg_left ?_ hL)
        rw [hM_n_eq r ⟨hr.1.le, hr.2.le⟩ ω]
        have hcomp : BddAbove ((fun v : ℝ≥0 ↦ ‖D v ω‖) '' Iic (min r.toNNReal (τ_R ω))) :=
          ((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove
        exact le_csSup hcomp ⟨r.toNNReal, mem_Iic.mpr (le_min le_rfl hle), rfl⟩
      · rw [norm_zero]; exact mul_nonneg hL (hM_n_nn r ω)
  have hΦ_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ_τ s.toNNReal ω‖ ≤ L :=
    hD_le1_ae.mono fun ω hω s hs ↦ by
      dsimp [Φ_τ]; split_ifs with hle
      · rw [max_eq_left hs.1.le]
        exact ((isGloballyLipschitzInState_iff.mp hσL).2 s hs.1 _ _).trans
          (mul_le_of_le_one_right hL (hω s.toNNReal (hle.trans (min_le_right _ _))))
      · simpa using hL
  obtain ⟨Z_τ, hZ_prog, hZ_conv, hZ_s_meas, hZ_ae_int, hZ_prod_int, hZ_bdg⟩ :=
    exists_stronglyProgressive_singularMildStochasticConv_bdg hemb hp_gt2.le hβ
      ⟨hη_pos, hη_mem.2⟩ le_rfl hT hΦ_τ_prog hΦ_τ_symm (fun _ ↦ hL) (integrable_const _) hΦ_bd
  obtain ⟨I_τ, hI_τ_conv, hI_τ_fac⟩ :=
    mildConvFactorization_of_isStronglyProgressiveOn hemb hp_gt2.le hβ hη_mem le_rfl hT
      hΦ_τ_prog hΦ_τ_symm (fun _ ↦ hL) (integrable_const _) hΦ_bd hZ_prog hZ_conv
  have hI_sub_conv : IsMildStochasticConv ℱ P β b ev e₀ 0
      (fun s ω ↦ σ (s : ℝ) (Y₁ s ω) - σ (s : ℝ) (Y₂ s ω)) (fun t ω ↦ I₁ t ω - I₂ t ω) :=
    isMildStochasticConv_sub hβ hI₁_conv hI₂_conv
  have hI_eq_I_τ : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ τ_R ω → I₁ u ω - I₂ u ω = I_τ u ω :=
    isMildStochasticConv_ae_eq_stopped hβ hT hτ_R_le hτ_R_stop hI_sub_conv hI_τ_conv
  let C_drift : ℝ := T ^ (p * 1 - 1) / (((1 - 1) * (p / (p - 1)) + 1) ^ (p - 1))
  let C_burg : ℝ := ((ϑ / Real.exp 1) ^ ϑ) ^ p *
    (T ^ (p * (1 - ϑ) - 1) / (((-ϑ) * (p / (p - 1)) + 1) ^ (p - 1)))
  let C_fac : ℝ := |Real.sin (η * Real.pi) / Real.pi| ^ p *
    (T ^ (p * η - 1) / (((η - 1) * (p / (p - 1)) + 1) ^ (p - 1)))
  let C_bdg : ℝ := hilbertBdgConst p
  have hC_bdg_pos : 0 < C_bdg := hilbertBdgConst_pos p
  let C_stoch : ℝ := C_bdg * (C_hs * (T ^ γ / γ)) ^ (p / 2) * L ^ p
  let K_gr : ℝ := 4 ^ p * (C_drift * (L + L_g) ^ p + C_burg * L ^ p) + 4 ^ p * C_fac * C_stoch
  have hC_fac_nn : 0 ≤ C_fac := by
    have hηp : 0 < p * η - 1 := by have := (div_lt_iff₀ hp_pos).mp hη_mem.1; linarith
    have hden : 0 < (η - 1) * (p / (p - 1)) + 1 := by
      rw [show (η - 1) * (p / (p - 1)) + 1 = (p * η - 1) / (p - 1) by
        field_simp [sub_ne_zero.mpr hp_gt1.ne']; ring]
      exact div_pos hηp (sub_pos.mpr hp_gt1)
    exact mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
      (div_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hden.le _))
  have hK_gr_nn : 0 ≤ K_gr := by
    have h1ϑp : 0 < p * (1 - ϑ) - 1 := by
      have := (div_lt_iff₀ (sub_pos.mpr hϑ.2)).mp hp_1ϑ; linarith
    have hden_b : 0 < (-ϑ) * (p / (p - 1)) + 1 := by
      rw [show (-ϑ) * (p / (p - 1)) + 1 = (p * (1 - ϑ) - 1) / (p - 1) by
        field_simp [sub_ne_zero.mpr hp_gt1.ne']; ring]
      exact div_pos h1ϑp (sub_pos.mpr hp_gt1)
    have hC1 : 0 ≤ C_drift := by dsimp [C_drift]; positivity
    have hC2 : 0 ≤ C_burg := mul_nonneg
      (Real.rpow_nonneg (Real.rpow_nonneg (div_nonneg hϑ.1.le (Real.exp_nonneg 1)) _) _)
      (div_nonneg (Real.rpow_nonneg hT.le _) (Real.rpow_nonneg hden_b.le _))
    have hCs : 0 ≤ C_stoch := mul_nonneg (mul_nonneg hC_bdg_pos.le
      (Real.rpow_nonneg (mul_nonneg hC_hs_pos.le (div_nonneg (Real.rpow_nonneg hT.le γ)
        hγ_pos.le)) _)) (Real.rpow_nonneg hL p)
    exact add_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
      (add_nonneg (mul_nonneg hC1 (Real.rpow_nonneg (add_nonneg hL hLg) _))
        (mul_nonneg hC2 (Real.rpow_nonneg hL _))))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC_fac_nn) hCs)
  let g_n : ℝ → ℝ := fun t ↦ ∫ ω, M_n t ω ^ p ∂P
  have hM_t_int : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ M_n t ω ^ p) P := fun t ht ↦
    (integrable_const (1 : ℝ)).mono'
      ((hM_n_prod_meas.comp
        (measurable_const.prodMk measurable_id)).pow_const p).aestronglyMeasurable
      (hM_n_bd_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn t ω) p)]
        exact (Real.rpow_le_rpow (hM_n_nn t ω) (hω t ht) hp_pos.le).trans_eq (Real.one_rpow p))
  have hM_prod_all : Integrable (fun q : ℝ × Ω ↦ M_n q.1 q.2 ^ p)
      ((volume.restrict (Ioo 0 T)).prod P) :=
    (integrable_const (1 : ℝ)).mono' (hM_n_prod_meas.pow_const p).aestronglyMeasurable
      ((ae_prod_fst_mem_Ioo.and (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        hM_n_bd_ae)).mono fun q ⟨hq1, hq2⟩ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn q.1 q.2) p)]
        exact (Real.rpow_le_rpow (hM_n_nn q.1 q.2) (hq2 q.1 ⟨hq1.1.le, hq1.2.le⟩)
          hp_pos.le).trans_eq (Real.one_rpow p))
  have hgr_ineq : ∀ t ∈ Icc (0 : ℝ) T, g_n t ≤ 0 + K_gr * ∫ s in Ioo 0 t, g_n s := fun t ht ↦ by
    have hM_sub : Integrable (fun q : ℝ × Ω ↦ M_n q.1 q.2 ^ p)
        ((volume.restrict (Ioo 0 t)).prod P) :=
      hM_prod_all.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
    have hZ_sub : Integrable (fun q : ℝ × Ω ↦ ‖Z_τ q.1.toNNReal q.2‖ ^ p)
        ((volume.restrict (Ioo 0 t)).prod P) :=
      hZ_prod_int.mono_measure (Measure.prod_mono
        (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
    have hpt_ae : ∀ᵐ ω ∂P, M_n t ω ^ p ≤
        4 ^ p * (C_drift * (L + L_g) ^ p + C_burg * L ^ p) * (∫ s in Ioo 0 t, M_n s ω ^ p) +
        4 ^ p * C_fac * (∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p) := by
      filter_upwards [hmild₁_ae, hmild₂_ae, hh_lip, hI_eq_I_τ, hI_τ_fac, hZ_ae_int, hM_n_bd_ae]
        with ω h1 h2 hlip hIe hIf hZl hMb
      exact stopped_diff_pointwise_bound hϑ hM hL hLg hT hp_1ϑ hp_gt2.le hη_mem
        hb_meas hF_meas hb hF hbL hFL hY₁_cont hY₂_cont hh₁_int hh₂_int hM_n_eq hM_n_nn
        hM_n_prod_meas hZ_s_meas h1 h2 (fun s hs hsr ↦ hlip s hs (hsr.trans (min_le_left _ _)))
        hIe hIf hZl hMb ht
    have hstep1 := integral_mono_ae (hM_t_int t ht)
      ((hM_sub.swap.integral_prod_left.const_mul _).add
        (hZ_sub.swap.integral_prod_left.const_mul _))
      hpt_ae
    have hM_swap : ∫ ω, (∫ s in Ioo 0 t, M_n s ω ^ p) ∂P = ∫ s in Ioo 0 t, g_n s := by
      rw [← integral_prod_symm _ hM_sub, integral_prod _ hM_sub]
    dsimp only [Pi.add_apply] at hstep1
    rw [integral_add (hM_sub.swap.integral_prod_left.const_mul _)
      (hZ_sub.swap.integral_prod_left.const_mul _),
      integral_const_mul, integral_const_mul] at hstep1
    dsimp only [Function.comp_apply, Prod.swap_prod_mk] at hstep1
    rw [hM_swap] at hstep1
    have hZ_bd := stopped_diff_bdg_integral_bound hL hT hp_gt2 hC_bdg_pos hγ_pos rfl hC_hs_pos
      he₀_bd hexp_bound hΦ_τ_symm hZ_prod_int (fun s hs ↦ ⟨(hZ_bdg s hs).2.1, (hZ_bdg s hs).2.2⟩)
      hΦ_lip hM_n_nn hM_n_prod_meas hM_n_bd_ae ht
    refine hstep1.trans ?_
    have h4C_nn : 0 ≤ 4 ^ p * C_fac := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC_fac_nn
    calc 4 ^ p * (C_drift * (L + L_g) ^ p + C_burg * L ^ p) * (∫ s in Ioo 0 t, g_n s) +
          4 ^ p * C_fac * ∫ ω, (∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p) ∂P
        ≤ 4 ^ p * (C_drift * (L + L_g) ^ p + C_burg * L ^ p) * (∫ s in Ioo 0 t, g_n s) +
          4 ^ p * C_fac * (C_stoch * ∫ s in Ioo 0 t, g_n s) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hZ_bd h4C_nn) _
      _ = 0 + K_gr * ∫ s in Ioo 0 t, g_n s := by dsimp [K_gr, C_stoch]; ring
  have hg_T_le : g_n T ≤ 0 := by
    have hg_gr := gronwall_integrable_Ioo hT hK_gr_nn hM_prod_all.integral_prod_left hgr_ineq
      T ⟨hT.le, le_rfl⟩
    simpa using hg_gr
  have hM_T_eq0 : (fun ω ↦ M_n T ω ^ p) =ᵐ[P] 0 := by
    have hnn : 0 ≤ᵐ[P] fun ω ↦ M_n T ω ^ p :=
      Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hM_n_nn T ω) p
    have hint_eq0 : ∫ ω, M_n T ω ^ p ∂P = 0 :=
      le_antisymm hg_T_le (integral_nonneg fun ω ↦ Real.rpow_nonneg (hM_n_nn T ω) p)
    exact (integral_eq_zero_iff_of_nonneg_ae hnn (hM_t_int T ⟨hT.le, le_rfl⟩)).mp hint_eq0
  filter_upwards [hM_T_eq0] with ω hω
  have hM_zero : M_n T ω = 0 := by
    have h0 : M_n T ω ^ p = 0 := hω
    by_contra hne
    have hpos : 0 < M_n T ω := lt_of_le_of_ne (hM_n_nn T ω) (Ne.symm hne)
    exact (Real.rpow_pos_of_pos hpos p).ne' h0
  have hD_zero_on_τR : ∀ u : ℝ≥0, u ≤ τ_R ω → D u ω = 0 := fun u hu ↦ by
    have h1 : ‖D u ω‖ ≤ M_n T ω := by
      rw [hM_n_eq T ⟨hT.le, le_rfl⟩ ω, min_eq_right (hτ_R_le ω)]
      exact le_csSup (((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove) ⟨u, hu, rfl⟩
    exact norm_le_zero_iff.mp (h1.trans_eq hM_zero)
  have hτ_le_hit : τ ω ≤ τ_hit ω := by
    by_contra hlt
    push Not at hlt
    have hhit_lt_T : τ_hit ω < T.toNNReal := hlt.trans_le (hτ_le ω)
    rcases firstHitTime_mem_of_continuousOn (T := T.toNNReal) (M := 1)
        (hD_cont ω).continuousOn with ⟨_, hge1⟩ | hEq
    · have hτR_eq : τ_R ω = τ_hit ω := min_eq_right hlt.le
      have h0 : D (τ_hit ω) ω = 0 := hD_zero_on_τR (τ_hit ω) (le_of_eq hτR_eq.symm)
      rw [h0, norm_zero] at hge1; linarith
    · exact absurd hEq hhit_lt_T.ne
  intro t ht
  exact sub_eq_zero.mp (hD_zero_on_τR t (le_min ht (ht.trans hτ_le_hit)))

end StoppedLipschitzUniqueness

/-! ### 2. Universe-Lifting (`ULift`) Transport for Weak Mild Solutions -/

section ULiftTransport

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {hev : ∀ k, 0 ≤ ev k} {e₀ : ℕ → H₀}

/-- Measurable-space pushforward of a filtration along `ULift.up`
(matching `ULift.instMeasurableSpace`). -/
private def uliftFiltration {Ω : Type v} {mΩ : MeasurableSpace Ω}
    (ℱ : Filtration ℝ≥0 mΩ) : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ULift.{w} Ω)) where
  seq t := (ℱ t).map ULift.up
  mono' _ _ h := MeasurableSpace.map_mono (ℱ.mono h)
  le' t := MeasurableSpace.map_mono (ℱ.le t)

/-- Transport `IsNormalCylindricalBrownian` across `ULift.{w}`. -/
private lemma isNormalCylindricalBrownian_ulift {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) :
    IsNormalCylindricalBrownian (uliftFiltration.{v, w} ℱ)
      (fun k t (ω' : ULift.{w} Ω) ↦ β k t ω'.down) (P.map ULift.up) := by
  let ℱ' : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ULift.{w} Ω)) :=
    uliftFiltration.{v, w} ℱ
  let P' : Measure (ULift.{w} Ω) := P.map ULift.up
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hmp_down : MeasurePreserving (ULift.down : ULift.{w} Ω → Ω) P' P := ⟨measurable_down, by
    dsimp [P']; rw [Measure.map_map measurable_down measurable_up]; exact Measure.map_id⟩
  have hprob' : IsProbabilityMeasure P' := ⟨by
    rw [Measure.map_apply measurable_up MeasurableSet.univ]; simp⟩
  have hβ_exp := (isNormalCylindricalBrownian_def ℱ β P).mp hβ
  have hpre : IsCylindricalPreBrownian ℱ' (fun k t (ω' : ULift.{w} Ω) ↦ β k t ω'.down) P' := by
    refine ⟨fun k ↦ ⟨fun I ↦ (hβ_exp.2.1.1 k |>.hasLaw I).comp hmp_down.hasLaw⟩,
      fun k t ↦ (hβ_exp.2.1.2.1 k t).comp (@measurable_down Ω (ℱ t)),
      fun s t hst ↦ ?_, fun k l hkl s t hst ↦ ?_⟩
    · rw [Indep_iff]
      intro s₁ s₂ hs₁ hs₂
      rcases hs₁ with ⟨t₁, ht₁, rfl⟩
      have hs₂' : MeasurableSet[ℱ s] (ULift.up ⁻¹' s₂) := hs₂
      have h1 : MeasurableSet[MeasurableSpace.comap (fun ω (k : ℕ) ↦ β k t ω - β k s ω)
          inferInstance] ((fun ω (k : ℕ) ↦ β k t ω - β k s ω) ⁻¹' t₁) := ⟨t₁, ht₁, rfl⟩
      have hind := (Indep_iff _ _ _).mp (hβ_exp.2.1.2.2.1 hst) _ _ h1 hs₂'
      have hm1 : MeasurableSet ((fun ω' : ULift.{w} Ω ↦ fun k : ℕ ↦
          β k t ω'.down - β k s ω'.down) ⁻¹' t₁) :=
        measurable_down ((Measurable.comap_le (Measurable.of_eval fun k ↦
          ((hβ_exp.2.1.2.1 k t).mono (ℱ.le t) le_rfl).sub
            ((hβ_exp.2.1.2.1 k s).mono (ℱ.le s) le_rfl))) _ h1)
      have hm2 : MeasurableSet s₂ := ℱ'.le s _ hs₂
      dsimp [P']
      rw [Measure.map_apply measurable_up (hm1.inter hm2),
        Measure.map_apply measurable_up hm1,
        Measure.map_apply measurable_up hm2]
      exact hind
    · rw [indepFun_iff_measure_inter_preimage_eq_mul]
      intro s₁ s₂ hs₁ hs₂
      have horig := indepFun_iff_measure_inter_preimage_eq_mul.mp
        (hβ_exp.2.1.2.2.2 hkl hst) s₁ s₂ hs₁ hs₂
      have hm1 : MeasurableSet ((fun ω' : ULift.{w} Ω ↦ β k t ω'.down - β k s ω'.down) ⁻¹' s₁) :=
        measurable_down ((((hβ_exp.2.1.2.1 k t).mono (ℱ.le t) le_rfl).sub
          ((hβ_exp.2.1.2.1 k s).mono (ℱ.le s) le_rfl)) hs₁)
      have hm2 : MeasurableSet ((fun ω' : ULift.{w} Ω ↦ β l t ω'.down - β l s ω'.down) ⁻¹' s₂) :=
        measurable_down ((((hβ_exp.2.1.2.1 l t).mono (ℱ.le t) le_rfl).sub
          ((hβ_exp.2.1.2.1 l s).mono (ℱ.le s) le_rfl)) hs₂)
      change P' (((fun ω' : ULift.{w} Ω ↦ β k t ω'.down - β k s ω'.down) ⁻¹' s₁) ∩
          ((fun ω' : ULift.{w} Ω ↦ β l t ω'.down - β l s ω'.down) ⁻¹' s₂)) =
        P' ((fun ω' : ULift.{w} Ω ↦ β k t ω'.down - β k s ω'.down) ⁻¹' s₁) *
        P' ((fun ω' : ULift.{w} Ω ↦ β l t ω'.down - β l s ω'.down) ⁻¹' s₂)
      dsimp [P']
      rw [Measure.map_apply measurable_up (hm1.inter hm2), Measure.map_apply measurable_up hm1,
        Measure.map_apply measurable_up hm2]
      exact horig
  have hiind : iIndepFun (fun k (ω' : ULift.{w} Ω) t ↦ β k t ω'.down) P' := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    have horig := iIndepFun_iff_measure_inter_preimage_eq_mul.mp hβ_exp.2.2.2.1 S hsets
    have hm_set : ∀ i ∈ S, MeasurableSet
        ((fun ω' : ULift.{w} Ω ↦ fun t ↦ β i t ω'.down) ⁻¹' sets i) := fun i hi ↦
      measurable_down ((Measurable.of_eval fun t ↦
        (hβ_exp.2.1.2.1 i t).mono (ℱ.le t) le_rfl) (hsets i hi))
    have hm_inter : MeasurableSet
        (⋂ i ∈ S, (fun ω' : ULift.{w} Ω ↦ fun t ↦ β i t ω'.down) ⁻¹' sets i) :=
      Finset.measurableSet_biInter S hm_set
    dsimp [P']
    rw [Measure.map_apply measurable_up hm_inter]
    have hlhs : ULift.up ⁻¹' (⋂ i ∈ S, (fun ω' : ULift.{w} Ω ↦ fun t ↦ β i t ω'.down) ⁻¹' sets i) =
        ⋂ i ∈ S, (fun ω : Ω ↦ fun t ↦ β i t ω) ⁻¹' sets i := by
      ext ω; simp
    rw [hlhs, horig]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    rw [Measure.map_apply measurable_up (hm_set i hi)]
    rfl
  have hnull : ∀ ⦃N : Set (ULift.{w} Ω)⦄, MeasurableSet N → P' N = 0 →
      MeasurableSet[ℱ' 0] N := fun N hN hPN ↦ by
    have hN0 : MeasurableSet[mΩ] (ULift.up ⁻¹' N) := hN
    have hP0 : P (ULift.up ⁻¹' N) = 0 := by
      dsimp [P'] at hPN; rwa [Measure.map_apply measurable_up hN] at hPN
    exact hβ_exp.2.2.2.2.1 hN0 hP0
  have hrc : Filtration.IsRightContinuous ℱ' := ⟨fun t s hs ↦ by
    rw [Filtration.rightCont_eq] at hs
    have hall : ∀ r > t, MeasurableSet[ℱ r] (ULift.up ⁻¹' s) := fun r hr ↦ by
      have h1 := MeasurableSpace.measurableSet_iInf.mp hs r
      exact MeasurableSpace.measurableSet_iInf.mp h1 hr
    have hrc_orig : MeasurableSet[ℱ.rightCont t] (ULift.up ⁻¹' s) := by
      rw [Filtration.rightCont_eq, MeasurableSpace.measurableSet_iInf]
      intro r; rw [MeasurableSpace.measurableSet_iInf]; intro hr
      exact hall r hr
    exact hβ_exp.2.2.2.2.2.RC t _ hrc_orig⟩
  exact (isNormalCylindricalBrownian_def ℱ' _ P').mpr
    ⟨hprob', hpre, fun k ω' ↦ hβ_exp.2.2.1 k ω'.down, hiind, hnull, hrc⟩

/-- Transport `IsCylindricalHSWienerIntegral` across `ULift.{w}`. -/
private lemma isCylindricalHSWienerIntegral_ulift {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    {t : ℝ≥0} {Ψ : ℝ≥0 → Ω → (H →L[ℝ] ℝ)} {J : ℝ≥0 → Ω → ℝ}
    (hJ : IsCylindricalHSWienerIntegral ℱ P β b t Ψ J) :
    IsCylindricalHSWienerIntegral (uliftFiltration.{v, w} ℱ) (P.map ULift.up)
      (fun k s (ω' : ULift.{w} Ω) ↦ β k s ω'.down) b t
      (fun s ω' ↦ Ψ s ω'.down) (fun s ω' ↦ J s ω'.down) := by
  let ℱ' : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ULift.{w} Ω)) :=
    uliftFiltration.{v, w} ℱ
  let P' : Measure (ULift.{w} Ω) := P.map ULift.up
  have hmp_down : MeasurePreserving (ULift.down : ULift.{w} Ω → Ω) P' P := ⟨measurable_down, by
    dsimp [P']; rw [Measure.map_map measurable_down measurable_up]; exact Measure.map_id⟩
  have hmp_up : MeasurePreserving (ULift.up : Ω → ULift.{w} Ω) P P' := ⟨measurable_up, rfl⟩
  have hemb_down : MeasurableEmbedding (ULift.down : ULift.{w} Ω → Ω) :=
    MeasurableEquiv.ulift.measurableEmbedding
  have hemb_up : MeasurableEmbedding (ULift.up : Ω → ULift.{w} Ω) :=
    MeasurableEquiv.ulift.symm.measurableEmbedding
  rcases hJ with ⟨hprog, hhs, hae_int, hint, ⟨hc_ad, hc_ct, hc_lp⟩, h0, hmean, hiso, hstep⟩
  have hint' : Integrable (fun ω ↦ ∫ r in Icc (0 : ℝ) (t : ℝ),
      (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2) P := ⟨hint.1, hint.2⟩
  refine ⟨fun u hu ↦ ?_, fun s hs ω' ↦ hhs s hs ω'.down,
    hmp_down.quasiMeasurePreserving.ae hae_int,
    hmp_down.integrable_comp_of_integrable hint',
    ⟨fun s hs ↦ StronglyMeasurable.comp_measurable (hc_ad s hs) (@measurable_down Ω (ℱ s)),
     fun ω' ↦ hc_ct ω'.down, hc_lp.comp_measurePreserving hmp_down⟩,
    fun ω' ↦ h0 ω'.down, fun s hs ↦ ?_, fun s hs ↦ ?_, fun s hs n F τ Ψ' hτ hΨ'm hΨ'lp hlim ↦ ?_⟩
  · have hm : @Measurable (Iic u × ULift.{w} Ω) (Iic u × Ω)
        (Subtype.instMeasurableSpace.prod (ℱ' u)) (Subtype.instMeasurableSpace.prod (ℱ u))
        (fun q ↦ (q.1, q.2.down)) :=
      @Measurable.prodMk (Iic u × ULift.{w} Ω) (Subtype.instMeasurableSpace.prod (ℱ' u))
        (Iic u) Ω Subtype.instMeasurableSpace (ℱ u) _ _
        (@measurable_fst (Iic u) (ULift.{w} Ω) Subtype.instMeasurableSpace (ℱ' u))
        ((@measurable_down Ω (ℱ u)).comp
          (@measurable_snd (Iic u) (ULift.{w} Ω) Subtype.instMeasurableSpace (ℱ' u)))
    exact (hprog u hu).comp_measurable hm
  · rw [hmp_down.integral_comp hemb_down (fun ω ↦ J s ω)]; exact hmean s hs
  · rw [hmp_down.integral_comp hemb_down (fun ω ↦ ‖J s ω‖ ^ 2),
      hmp_down.integral_comp hemb_down (fun ω ↦ ∫ r in Icc (0 : ℝ) (s : ℝ),
        (Ψ r.toNNReal ω).hilbertSchmidtNorm ^ 2)]
    exact hiso s hs
  · let Ψ₀ : ℕ → ℕ → Ω → (H →L[ℝ] ℝ) := fun m i ω ↦ Ψ' m i (ULift.up ω)
    have hΨ₀m : ∀ m, ∀ i < n m, ∀ k ∈ F m,
        StronglyMeasurable[ℱ (τ m i)] (fun ω ↦ Ψ₀ m i ω (b k)) := fun m i hi k hk ↦
      (hΨ'm m i hi k hk).comp_measurable (@measurable_up Ω (ℱ (τ m i)))
    have hΨ₀lp : ∀ m, ∀ i < n m, ∀ k ∈ F m, MemLp (fun ω ↦ Ψ₀ m i ω (b k)) 2 P :=
      fun m i hi k hk ↦ (hΨ'lp m i hi k hk).comp_measurePreserving hmp_up
    have hlim₀ : Tendsto (fun m ↦ ∫ ω, (∫ r in Icc (0 : ℝ) (s : ℝ),
        (Ψ r.toNNReal ω - hsStepApprox b (F m) (τ m) (Ψ₀ m) (n m) r ω).hilbertSchmidtNorm ^ 2) ∂P)
        atTop (𝓝 0) := by
      refine hlim.congr fun m ↦ ?_
      exact (hmp_up.integral_comp hemb_up (fun ω' ↦ ∫ r in Icc (0 : ℝ) (s : ℝ),
        (Ψ r.toNNReal ω'.down -
          hsStepApprox b (F m) (τ m) (Ψ' m) (n m) r ω').hilbertSchmidtNorm ^ 2)).symm
    refine (hstep s hs n F τ Ψ₀ hτ hΨ₀m hΨ₀lp hlim₀).congr fun m ↦ ?_
    exact hmp_up.integral_comp hemb_up (fun ω' ↦
      ‖cylindricalElemIntegral b (fun k r ω' ↦ β k r ω'.down) (fun i ↦ min (τ m i) s)
        (Ψ' m) (F m) (n m) ω' - J s ω'.down‖ ^ 2)

/-- **Universe-lifting (`ULift`) transport of `IsBurgersWeakMildSolution`** preserving
finite-horizon continuous path laws (`pathLawOn`). -/
theorem isBurgersWeakMildSolution_ulift {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    {ϑ : ℝ} {bDrift FDrift : ℝ → H → H} {σ : ℝ → H → (H₀ →L[ℝ] H)} {x₀ : H}
    {X : ℝ≥0 → Ω → H}
    (hX : IsBurgersWeakMildSolution ℱ P β b ev hev e₀ ϑ bDrift FDrift σ x₀ X) :
    ∃ (ℱ' : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ULift.{w} Ω)))
      (P' : Measure (ULift.{w} Ω))
      (hX' : IsBurgersWeakMildSolution ℱ' P' (fun k t (ω' : ULift.{w} Ω) ↦ β k t ω'.down)
        b ev hev e₀ ϑ bDrift FDrift σ x₀ (fun t ω' ↦ X t ω'.down)),
      ∀ T : ℝ,
        pathLawOn T P' (fun t ω' ↦ X t ω'.down) (isBurgersWeakMildSolution_iff.mp hX').2.2.1 =
        pathLawOn T P X (isBurgersWeakMildSolution_iff.mp hX).2.2.1 := by
  let ℱ' : Filtration ℝ≥0 (inferInstance : MeasurableSpace (ULift.{w} Ω)) :=
    uliftFiltration.{v, w} ℱ
  let P' : Measure (ULift.{w} Ω) := P.map ULift.up
  have hmp_down : MeasurePreserving (ULift.down : ULift.{w} Ω → Ω) P' P := ⟨measurable_down, by
    dsimp [P']; rw [Measure.map_map measurable_down measurable_up]; exact Measure.map_id⟩
  rcases isBurgersWeakMildSolution_iff.mp hX with ⟨hβ, hX_ad, hX_ct, I, hI_conv, hmild⟩
  have hβ' := isNormalCylindricalBrownian_ulift.{v, w} hβ
  have hI_conv' : IsMildStochasticConv ℱ' P' (fun k t (ω' : ULift.{w} Ω) ↦ β k t ω'.down)
      b ev e₀ 0 (fun s ω' ↦ σ (s : ℝ) (X s ω'.down)) (fun t ω' ↦ I t ω'.down) := by
    rw [isMildStochasticConv_iff]
    rcases isMildStochasticConv_iff.mp hI_conv with ⟨hIa, hIc, hI0, hIcoord⟩
    refine ⟨fun t ↦ StronglyMeasurable.comp_measurable (hIa t) (@measurable_down Ω (ℱ t)),
      fun ω' ↦ hIc ω'.down, fun ω' ↦ hI0 ω'.down, fun t k ↦ ?_⟩
    obtain ⟨J, hJ, hae⟩ := hIcoord t k
    exact ⟨fun s ω' ↦ J s ω'.down, isCylindricalHSWienerIntegral_ulift.{u, v, w} hJ,
      hmp_down.quasiMeasurePreserving.ae hae⟩
  have hX' : IsBurgersWeakMildSolution ℱ' P' (fun k t (ω' : ULift.{w} Ω) ↦ β k t ω'.down)
      b ev hev e₀ ϑ bDrift FDrift σ x₀ (fun t ω' ↦ X t ω'.down) := by
    rw [isBurgersWeakMildSolution_iff]
    exact ⟨hβ',
      fun t ↦ StronglyMeasurable.comp_measurable (hX_ad t) (@measurable_down Ω (ℱ t)),
      fun ω' ↦ hX_ct ω'.down, fun t ω' ↦ I t ω'.down, hI_conv',
      fun t ↦ hmp_down.quasiMeasurePreserving.ae (hmild t)⟩
  refine ⟨ℱ', P', hX', fun T ↦ ?_⟩
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
  let mH : MeasurableSpace H := borel H
  have : BorelSpace H := ⟨rfl⟩
  have hmeas_path : @Measurable Ω C(ℝ≥0, H) mΩ _
      (fun ω ↦ ⟨fun t ↦ X t ω, hX_ct ω⟩) := by
    rw [ContinuousMap.measurable_iff_eval]
    intro t
    exact ((hX_ad t).mono (ℱ.le t)).measurable
  rw [pathLawOn_def, pathLawOn_def]
  congr 1
  rw [pathLaw_def, pathLaw_def]
  dsimp [P']
  let gPath : ULift.{w} Ω → C(ℝ≥0, H) := fun ω' ↦ ⟨fun t ↦ X t ω'.down, hX_ct ω'.down⟩
  rw [Measure.map_map (g := gPath) (f := ULift.up) (hmeas_path.comp measurable_down) measurable_up]
  rfl

end ULiftTransport

end PaperLib.ProbabilityTheory
