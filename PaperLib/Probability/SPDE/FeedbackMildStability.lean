/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.SPDE.FeedbackMildBounds
public import PaperLib.Probability.SPDE.MildMomentFactorization

import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.MetricSpace.Polish
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildBdg
import PaperLib.Probability.SPDE.MildMomentGronwall
import PaperLib.Probability.VariationalSPDE.CylindricalStop

/-!
# Moment Bounds and Truncated-Feedback Weak Convergence for Spectral SPDEs

Establishes unconditional standard-axiom moment and weak-convergence consequences of the stopped
$L^p$ difference Grönwall bound in `PaperLib.Probability.SPDE.FeedbackMildBounds`:

1. `PaperLib.ProbabilityTheory.integrable_sup_rpow_of_bounded_feedback`: finite $L^p$ supremum
   moments on `[0, T]` for bounded-feedback solutions (by monotone passage `R → ∞` against an
   unperturbed solution).
2. `PaperLib.ProbabilityTheory.tendsto_inProb_hilbertTruncFeedback` and
   `PaperLib.ProbabilityTheory.tendsto_integral_bcf_pathLawOn_hilbertTruncFeedback`: convergence
   in probability and weak convergence on `C(Set.Icc (0 : ℝ) T, H)` of truncated-feedback mild
   approximations `Y_N` to the feedback mild solution `Y`.

## References

- G. Da Prato and J. Zabczyk, *Stochastic Equations in Infinite Dimensions*, 2nd ed., Cambridge
  University Press, 2014, Chapter 7 and Chapter 10, ISBN `978-1-107-05584-1`,
  DOI `10.1017/CBO9781107295513`.
- P. Billingsley, *Convergence of Probability Measures*, 2nd ed., Wiley, 1999,
  ISBN `978-0-471-19745-4`, DOI `10.1002/9780470316962`.
-/

public section

noncomputable section

universe u v

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped BigOperators ENNReal InnerProductSpace NNReal Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Finite $L^p$ Supremum Moments for Bounded-Feedback Solutions -/

section BoundedFeedbackMoments

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

/-- **Finite $L^p$ supremum moment for bounded-feedback mild solutions**: given an unperturbed
solution `X` and a feedback solution `Y` with uniformly bounded progressive feedback `h` on
`[0, T]`, `ω ↦ (sSup_{u ≤ T} ‖Y u ω‖) ^ p` is `P`-integrable for every
`p > max (2 / η₀) (1 / (1 - ϑ))`. -/
theorem integrable_sup_rpow_of_bounded_feedback [BorelSpace H]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L T p N : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L) (hT : 0 < T)
    (hp : max (2 / η₀) (1 / (1 - ϑ)) < p) (hN : 0 ≤ N)
    {bDrift FDrift : ℝ → H → H} {σ_op : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ_op q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hσ : HasLinearGrowth M_g σ_op)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ_op)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ_op t x))
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {h : ℝ≥0 → Ω → H} {x₀ : H} {X Y : ℝ≥0 → Ω → H}
    (hX : IsBurgersWeakMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ_op x₀ X)
    (hY : IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ_op h x₀ Y)
    (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h)
    (hh_bd : ∀ s ≤ T.toNNReal, ∀ ω, ‖h s ω‖ ≤ N) :
    Integrable (fun ω ↦ (sSup ((fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic T.toNNReal)) ^ p) P := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hη₀_pos : 0 < η₀ := (hasSpectralSummabilityGap_iff ev c η₀).mp
    (isSpectralEmbedding_iff.mp hemb).1 |>.2.1
  have hη₀_lt1 : η₀ < 1 := (hasSpectralSummabilityGap_iff ev c η₀).mp
    (isSpectralEmbedding_iff.mp hemb).1 |>.2.2.1
  have hp_gt2 : 2 < p := ((lt_div_iff₀ hη₀_pos).mpr (by nlinarith)).trans
    (lt_of_le_of_lt (le_max_left _ _) hp)
  have hp_pos : 0 < p := by linarith
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  rcases isBurgersWeakMildSolution_iff.mp hX with
    ⟨hβ, hX_adapt, hX_cont, I_X, hIX_conv, hmildX⟩
  rcases isFeedbackBurgersMildSolution_iff.mp hY with
    ⟨_, hY_adapt, hY_cont, I_Y, hIY_conv, hmildY⟩
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hX_fb : IsFeedbackBurgersMildSolution ℱ P β b ev
      (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ_op 0 x₀ X := by
    rw [isFeedbackBurgersMildSolution_iff]
    exact ⟨hβ, hX_adapt, hX_cont, I_X, hIX_conv, fun t ↦ (hmildX t).mono fun ω hω ↦ by
      simpa only [Pi.zero_apply, add_zero] using hω⟩
  obtain ⟨_, _, _, _, hX_mom⟩ := mildSolution_moment_factorization_of_isSpectralEmbedding hemb
    hϑ hM hT hp
  have hX_int : Integrable (fun ω ↦ (sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic T.toNNReal)) ^ p) P :=
    (hX_mom hb_meas hF_meas hσ_meas hb hF hσ hsymm hX).1.1
  obtain ⟨C_gr, hC_gr_pos, hstep⟩ := stopped_diff_lpow_bound_of_feedback hemb hϑ hM hL hT hp
    hb_meas hF_meas hσ_meas hb hF hbL hFL hσL hsymm
  let D : ℝ≥0 → Ω → H := fun t ω ↦ Y t ω - X t ω
  have hD_adapt : StronglyAdapted ℱ D := fun t ↦ (hY_adapt t).sub (hX_adapt t)
  have hD_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ D t ω) := fun ω ↦ (hY_cont ω).sub (hX_cont ω)
  have hh_int : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω)
      (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume :=
    Eventually.of_forall fun ω ↦ by
      have hsm := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hh_prog).2 ω
      refine ⟨hsm, (integrableOn_const (C := N ^ (2 : ℝ)) (by simp)).mono'
        (rpow_aestronglyMeasurable hsm.norm 2)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)⟩
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
      exact Real.rpow_le_rpow (norm_nonneg _)
        (hh_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr (by rw [hT_coe]; exact hs.2.le)) ω)
        (by norm_num)
  have h0_int : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun _ : ℝ ↦ (0 : H))
      (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun _ : ℝ ↦ ‖(0 : H)‖ ^ (2 : ℝ)) (Ioo 0 T) volume :=
    Eventually.of_forall fun _ ↦ ⟨aestronglyMeasurable_const, by simp⟩
  have hD0_ae : ∀ᵐ ω ∂P, D 0 ω = 0 := by
    filter_upwards [hmildY 0, hmildX 0] with ω h1 h2
    simp only [NNReal.coe_zero, Ioo_self, Measure.restrict_empty, integral_zero_measure,
      burgersConvOp_zero, (isMildStochasticConv_iff.mp hIY_conv).2.2.1 ω,
      (isMildStochasticConv_iff.mp hIX_conv).2.2.1 ω, add_zero] at h1 h2
    simp [D, h1, h2]
  let δ : ℝ := (N + 1) * Real.sqrt T
  have hδ_pos : 0 < δ := mul_pos (by linarith) (Real.sqrt_pos.mpr hT)
  let σ : ℕ → Ω → ℝ≥0 := fun n ↦ firstHitTime T.toNNReal ((n : ℝ) + 1) D
  let M_seq : ℕ → Ω → ℝ := fun n ω ↦ sSup ((fun u : ℝ≥0 ↦ ‖D u ω‖) '' Iic (min T.toNNReal (σ n ω)))
  let M_inf : Ω → ℝ := fun ω ↦ sSup ((fun u : ℝ≥0 ↦ ‖D u ω‖) '' Iic T.toNNReal)
  have hM_seq_bd : ∀ n : ℕ, Integrable (fun ω ↦ M_seq n ω ^ p) P ∧
      ∫ ω, M_seq n ω ^ p ∂P ≤ C_gr * δ ^ p := fun n ↦ by
    have hR_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    refine hstep hR_pos hδ_pos hY hX_fb hh_int h0_int (fun ω ↦ firstHitTime_le _ _ _ _)
      (fun t ht ↦ measurableSet_firstHitTime_le ht ((n : ℝ) + 1) (fun s _ ↦ hD_adapt s)
        (fun ω ↦ (hD_cont ω).continuousOn))
      (norm_le_of_le_firstHitTime_ae hT (by simpa using hR_pos) hD_cont hD0_ae)
      (Eventually.of_forall fun ω u hu ↦ ?_)
    have huT : (u : ℝ) ≤ T := (NNReal.coe_le_coe.mpr (hu.trans (firstHitTime_le _ _ _ _))).trans_eq
      hT_coe
    have hsm := (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hh_prog).2 ω
    have hint_u : IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω - 0‖ ^ 2) (Ioo 0 (u : ℝ)) volume :=
      (integrableOn_const (C := N ^ 2) (by simp)).mono'
        ((hsm.mono_set (Ioo_subset_Ioo_right huT)).sub aestronglyMeasurable_const |>.norm.pow 2)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _), sub_zero]
          exact pow_le_pow_left₀ (norm_nonneg _)
            (hh_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
              (by rw [hT_coe]; exact hs.2.le.trans huT)) ω) 2)
    calc ∫ s in Ioo (0 : ℝ) (u : ℝ), ‖h s.toNNReal ω - 0‖ ^ 2
        ≤ ∫ _ in Ioo (0 : ℝ) (u : ℝ), N ^ 2 :=
          setIntegral_mono_on hint_u (integrableOn_const (by simp)) measurableSet_Ioo fun s hs ↦ by
            rw [sub_zero]
            exact pow_le_pow_left₀ (norm_nonneg _)
              (hh_bd s.toNNReal (Real.toNNReal_le_iff_le_coe.mpr
                (by rw [hT_coe]; exact hs.2.le.trans huT)) ω) 2
      _ = (u : ℝ) * N ^ 2 := by
          rw [setIntegral_const, smul_eq_mul, Measure.real_def, Real.volume_Ioo, sub_zero,
            ENNReal.toReal_ofReal u.coe_nonneg]
      _ ≤ T * (N + 1) ^ 2 := mul_le_mul huT (by nlinarith) (sq_nonneg N) hT.le
      _ = δ ^ 2 := by dsimp [δ]; rw [mul_pow, Real.sq_sqrt hT.le]; ring
  have hM_inf_nn : ∀ ω, 0 ≤ M_inf ω := fun ω ↦
    (norm_nonneg (D 0 ω)).trans (le_csSup
      (((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove) ⟨0, mem_Iic.mpr bot_le, rfl⟩)
  have hM_seq_nn : ∀ n ω, 0 ≤ M_seq n ω := fun n ω ↦
    (norm_nonneg (D 0 ω)).trans (le_csSup
      (((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove) ⟨0, mem_Iic.mpr bot_le, rfl⟩)
  have hM_lim : ∀ ω, Tendsto (fun n : ℕ ↦ M_seq n ω ^ p) atTop (𝓝 (M_inf ω ^ p)) := fun ω ↦ by
    obtain ⟨K, hK⟩ := exists_nat_gt (M_inf ω)
    refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨K, fun n hn ↦ ?_⟩)
    have hlt : M_inf ω < (n : ℝ) + 1 := hK.trans_le (by exact_mod_cast (hn.trans (Nat.le_succ n)))
    have hσ_eq : σ n ω = T.toNNReal :=
      firstHitTime_eq_of_sSup_lt (hD_cont ω).continuousOn hlt
    dsimp only [M_seq, M_inf]; rw [hσ_eq, min_self]
  have hM_inf_meas : AEStronglyMeasurable (fun ω ↦ M_inf ω ^ p) P :=
    aestronglyMeasurable_of_tendsto_ae atTop
      (fun n ↦ (hM_seq_bd n).1.aestronglyMeasurable) (Eventually.of_forall hM_lim)
  have hM_inf_int : Integrable (fun ω ↦ M_inf ω ^ p) P := by
    refine ⟨hM_inf_meas, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal
      (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hM_inf_nn ω) p)]
    have hfat := lintegral_liminf_le' (μ := P) (u := atTop)
      (f := fun n ω ↦ ENNReal.ofReal (M_seq n ω ^ p))
      (fun n ↦ ENNReal.measurable_ofReal.comp_aemeasurable
        (hM_seq_bd n).1.aestronglyMeasurable.aemeasurable)
    have hlim_eq : (fun ω ↦ liminf (fun n ↦ ENNReal.ofReal (M_seq n ω ^ p)) atTop) =
        fun ω ↦ ENNReal.ofReal (M_inf ω ^ p) :=
      funext fun ω ↦ ((ENNReal.continuous_ofReal.tendsto _).comp (hM_lim ω)).liminf_eq
    rw [hlim_eq] at hfat
    have hle_const : ∀ n, ∫⁻ ω, ENNReal.ofReal (M_seq n ω ^ p) ∂P ≤ ENNReal.ofReal (C_gr * δ ^ p) :=
      fun n ↦ by
        rw [← ofReal_integral_eq_lintegral_ofReal (hM_seq_bd n).1
          (Eventually.of_forall fun ω ↦ Real.rpow_nonneg (hM_seq_nn n ω) p)]
        exact ENNReal.ofReal_le_ofReal (hM_seq_bd n).2
    exact (hfat.trans
      (liminf_le_of_frequently_le' (Eventually.of_forall hle_const).frequently)).trans_lt
      ENNReal.ofReal_lt_top
  have hY_meas_sup : Measurable (fun ω ↦ sSup ((fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic T.toNNReal)) := by
    have hY_m : ∀ u : ℝ≥0, Measurable (fun ω ↦ ‖Y u ω‖) := fun u ↦
      ((hY_adapt u).mono (ℱ.le u)).norm.measurable
    have hprod := @measurable_runningSup_prod Ω H mΩ _ T hT Y hY_m hY_cont
    have heq : (fun ω ↦ sSup ((fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic T.toNNReal)) =
        fun ω ↦ sSup ((fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic (min T.toNNReal T.toNNReal)) := by
      ext ω; rw [min_self]
    rw [heq]; exact hprod.comp (measurable_const.prodMk measurable_id)
  refine ((hM_inf_int.add hX_int).const_mul (2 ^ p)).mono'
    (hY_meas_sup.pow_const p).aestronglyMeasurable (Eventually.of_forall fun ω ↦ ?_)
  have hY_nn : 0 ≤ sSup ((fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic T.toNNReal) :=
    (norm_nonneg (Y 0 ω)).trans (le_csSup
      (((isCompact_Iic_nnreal _).image (hY_cont ω).norm).bddAbove) ⟨0, mem_Iic.mpr bot_le, rfl⟩)
  have hX_nn : 0 ≤ sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic T.toNNReal) :=
    (norm_nonneg (X 0 ω)).trans (le_csSup
      (((isCompact_Iic_nnreal _).image (hX_cont ω).norm).bddAbove) ⟨0, mem_Iic.mpr bot_le, rfl⟩)
  have htri : sSup ((fun u : ℝ≥0 ↦ ‖Y u ω‖) '' Iic T.toNNReal) ≤
      M_inf ω + sSup ((fun u : ℝ≥0 ↦ ‖X u ω‖) '' Iic T.toNNReal) := by
    refine csSup_le ⟨‖Y 0 ω‖, 0, mem_Iic.mpr bot_le, rfl⟩ ?_
    rintro _ ⟨u, hu, rfl⟩
    have h1 : ‖Y u ω‖ ≤ ‖D u ω‖ + ‖X u ω‖ := by
      simpa only [D, sub_add_cancel] using norm_add_le (Y u ω - X u ω) (X u ω)
    exact h1.trans (add_le_add
      (le_csSup (((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove) ⟨u, hu, rfl⟩)
      (le_csSup (((isCompact_Iic_nnreal _).image (hX_cont ω).norm).bddAbove) ⟨u, hu, rfl⟩))
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hY_nn p)]
  exact (Real.rpow_le_rpow hY_nn htri hp_pos.le).trans
    (rpow_add_two_le (by linarith) (hM_inf_nn ω) hX_nn)

end BoundedFeedbackMoments

/-! ### 3. Weak Convergence on `C([0, T], H)` for Truncated-Feedback Approximations -/

section TruncatedFeedbackConvergence

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

omit [CompleteSpace H] in
private lemma measurable_path_of_stronglyAdapted_hilbert [BorelSpace H]
    (b : HilbertBasis ℕ ℝ H) {Ω : Type*} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ}
    {Y : ℝ≥0 → Ω → H} (hY_ad : StronglyAdapted ℱ Y)
    (hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω)) :
    Measurable (fun ω ↦ (⟨fun t ↦ Y t ω, hY_cont ω⟩ : C(ℝ≥0, H))) := by
  have : SecondCountableTopology H := secondCountableTopology_of_hilbertBasis b
  rw [ContinuousMap.measurable_iff_eval]
  exact fun t ↦ ((hY_ad t).mono (ℱ.le t)).measurable

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] in
private lemma integrableOn_hilbertTruncDiff_sq {Ω : Type*} {T : ℝ} (N : ℕ)
    {h : ℝ≥0 → Ω → H} {ω : Ω}
    (hh_int : IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    (hh_m : AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω) (volume.restrict (Ioo 0 T)))
    (hN_m : AEStronglyMeasurable (fun s : ℝ ↦ hilbertTruncFeedback T N h s.toNNReal ω)
      (volume.restrict (Ioo 0 T))) :
    IntegrableOn (fun s : ℝ ↦ ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2)
      (Ioo 0 T) volume := by
  refine (hh_int.const_mul 4).mono' ((hN_m.sub hh_m).norm.pow 2) (Eventually.of_forall fun s ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h2 : ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ≤ 2 * ‖h s.toNNReal ω‖ :=
    (norm_sub_le _ _).trans
      ((add_le_add (norm_hilbertTruncFeedback_le_norm T N h _ _) le_rfl).trans_eq (by ring))
  calc ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2
      ≤ (2 * ‖h s.toNNReal ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
    _ = 4 * ‖h s.toNNReal ω‖ ^ 2 := by ring

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] in
private lemma stronglyMeasurable_hilbertTruncEnergy_at {Ω : Type*} [mU : MeasurableSpace Ω]
    {T : ℝ} (N : ℕ) {u : ℝ≥0} {h : ℝ≥0 → Ω → H}
    (hh_u : StronglyMeasurable (fun p : Iic u × Ω ↦ h p.1.1 p.2))
    (hN_u : StronglyMeasurable (fun p : Iic u × Ω ↦ hilbertTruncFeedback T N h p.1.1 p.2)) :
    StronglyMeasurable (fun ω ↦ ∫ s in Ioo (0 : ℝ) (u : ℝ),
      ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2) := by
  let g : Iic u × Ω → ℝ := fun p ↦ ‖hilbertTruncFeedback T N h p.1.1 p.2 - h p.1.1 p.2‖ ^ 2
  have hdiff_u : StronglyMeasurable g := ((hN_u.sub hh_u).norm).pow 2
  let f : ℝ × Ω → ℝ := fun q ↦
    if q.1 ∈ Ioo (0 : ℝ) (u : ℝ) then
      ‖hilbertTruncFeedback T N h q.1.toNNReal q.2 - h q.1.toNNReal q.2‖ ^ 2
    else 0
  have hm_map : Measurable (fun q : ℝ × Ω ↦
      ((⟨min q.1.toNNReal u, min_le_right _ _⟩ : Iic u), q.2)) :=
    ((continuous_real_toNNReal.measurable.comp measurable_fst).min
      measurable_const).subtype_mk.prodMk measurable_snd
  have hf_sm : StronglyMeasurable f := by
    have heq : f = fun q ↦ if q.1 ∈ Ioo (0 : ℝ) (u : ℝ) then
        g (⟨min q.1.toNNReal u, min_le_right _ _⟩, q.2) else 0 := by
      ext q; dsimp only [f, g]; split_ifs with hq
      · rw [min_eq_left (Real.toNNReal_le_iff_le_coe.mpr hq.2.le)]
      · rfl
    rw [heq]
    exact StronglyMeasurable.ite (measurable_fst measurableSet_Ioo)
      (hdiff_u.comp_measurable hm_map) stronglyMeasurable_const
  have heq_int : (fun ω ↦ ∫ s in Ioo (0 : ℝ) (u : ℝ),
      ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2) =
      fun ω ↦ ∫ s, f (s, ω) ∂(volume.restrict (Ioo (0 : ℝ) (u : ℝ))) :=
    funext fun ω ↦ (setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      dsimp only [f]; simp [hs]).symm
  rw [heq_int]
  exact hf_sm.integral_prod_left'

private lemma measurable_hilbertTruncLIntegral {Ω : Type*} [MeasurableSpace Ω]
    {T : ℝ} {u : ℝ≥0} (hu : (u : ℝ) = T) {g : ℝ≥0 → Ω → ℝ}
    (hg : StronglyMeasurable (fun p : Iic u × Ω ↦ g p.1.1 p.2)) :
    Measurable (fun ω ↦ ∫⁻ s in Ioo 0 T, ENNReal.ofReal (g s.toNNReal ω)) := by
  let f : ℝ × Ω → ℝ≥0∞ := fun q ↦
    if q.1 ∈ Ioo 0 T then ENNReal.ofReal (g (min q.1.toNNReal u) q.2) else 0
  have hm_map : Measurable (fun q : ℝ × Ω ↦
      ((⟨min q.1.toNNReal u, min_le_right _ _⟩ : Iic u), q.2)) :=
    ((continuous_real_toNNReal.measurable.comp measurable_fst).min
      measurable_const).subtype_mk.prodMk measurable_snd
  have hf_m : Measurable f := Measurable.ite (measurable_fst measurableSet_Ioo)
    (ENNReal.measurable_ofReal.comp (hg.measurable.comp hm_map)) measurable_const
  have heq : (fun ω ↦ ∫⁻ s in Ioo 0 T, ENNReal.ofReal (g s.toNNReal ω)) =
      fun ω ↦ ∫⁻ s, f (s, ω) ∂(volume.restrict (Ioo 0 T)) := funext fun ω ↦
    setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ by
      dsimp only [f]
      rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hs hnot,
        min_eq_left (Real.toNNReal_le_iff_le_coe.mpr (hs.2.le.trans_eq hu.symm))]
  rw [heq]; exact hf_m.lintegral_prod_left'

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] in
private lemma measurableSet_hilbertTruncGood {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} {β : ℕ → ℝ≥0 → Ω → ℝ}
    (hβ : IsNormalCylindricalBrownian ℱ β P) {T : ℝ} (hT : 0 < T) {h : ℝ≥0 → Ω → H}
    (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h)
    (hh_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω)
      (volume.restrict (Ioo 0 T)))
    (hh_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume) :
    MeasurableSet[ℱ 0] {ω | IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume} := by
  let G : Set Ω := {ω | IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume}
  have hlint_m := @measurable_hilbertTruncLIntegral Ω (ℱ T.toNNReal) T T.toNNReal
    (Real.coe_toNNReal T hT.le) (fun s ω ↦ ‖h s ω‖ ^ 2) ((hh_prog T.toNNReal le_rfl).norm.pow 2)
  have hG_eq : G = (fun ω ↦ ∫⁻ s in Ioo 0 T, ENNReal.ofReal (‖h s.toNNReal ω‖ ^ 2)) ⁻¹' Iio ⊤ := by
    ext ω; dsimp only [G, mem_ofPred_eq, mem_preimage, mem_Iio]
    exact ⟨fun hint ↦ (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
        sq_nonneg _)).mp hint.hasFiniteIntegral,
      fun hlt ↦ ⟨(hh_meas ω).norm.pow 2, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦
        sq_nonneg _)).mpr hlt⟩⟩
  have hG_mΩ : MeasurableSet[mΩ] G := by
    rw [hG_eq]; exact ℱ.le T.toNNReal _ (hlint_m measurableSet_Iio)
  have hGc_0 : MeasurableSet[ℱ 0] Gᶜ := hβ.2.2.2.2.1 hG_mΩ.compl (ae_iff.mp hh_ae)
  change MeasurableSet[ℱ 0] G
  rw [← compl_compl G]; exact hGc_0.compl

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] in
private lemma continuous_hilbertTruncEnergy {Ω : Type*} {T : ℝ} (hT : 0 < T) (N : ℕ)
    {h : ℝ≥0 → Ω → H} {G : Set Ω} [DecidablePred (· ∈ G)]
    (hh_int : ∀ ω ∈ G, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    (hh_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω)
      (volume.restrict (Ioo 0 T)))
    (hN_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ hilbertTruncFeedback T N h s.toNNReal ω)
      (volume.restrict (Ioo 0 T))) (ω : Ω) :
    Continuous (fun t : ℝ≥0 ↦
      if ω ∈ G then ∫ s in Ioo (0 : ℝ) (min (t : ℝ) T),
        ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2 else 0) := by
  by_cases hω : ω ∈ G
  · simp only [hω, ↓reduceIte]
    have hint_iv : IntervalIntegrable
        (fun s : ℝ ↦ ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2)
        volume 0 T :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
        (integrableOn_hilbertTruncDiff_sq N (hh_int ω hω) (hh_meas ω) (hN_meas ω))
    have hcont_iv : ContinuousOn (fun u : ℝ ↦ ∫ s in (0 : ℝ)..u,
        ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2) (Icc 0 T) :=
      (intervalIntegral.continuousOn_primitive_interval' hint_iv left_mem_uIcc).mono
        (by rw [Set.uIcc_of_le hT.le])
    have heq : (fun t : ℝ≥0 ↦ ∫ s in Ioo (0 : ℝ) (min (t : ℝ) T),
          ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2) =
        fun t : ℝ≥0 ↦ ∫ s in (0 : ℝ)..(min (t : ℝ) T),
          ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2 := by
      ext t; rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le
        (le_min t.coe_nonneg hT.le)]
    rw [heq]
    exact hcont_iv.comp_continuous (NNReal.continuous_coe.min continuous_const)
      fun t ↦ ⟨le_min t.coe_nonneg hT.le, min_le_right _ _⟩
  · simp only [hω, ↓reduceIte]; exact continuous_const

omit [InnerProductSpace ℝ H] [CompleteSpace H] [MeasurableSpace H] in
private lemma hilbertTruncEnergy_tendsto_zero {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℝ} (hT : 0 < T) {h : ℝ≥0 → Ω → H} (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h)
    (hh_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω)
      (volume.restrict (Ioo 0 T)))
    (hh_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    {G : Set Ω} [DecidablePred (· ∈ G)]
    (hG_eq : G = {ω | IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume})
    (hG_meas : MeasurableSet[ℱ 0] G) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun N : ℕ ↦ P {ω | c ≤ if ω ∈ G then
      ∫ s in Ioo (0 : ℝ) T, ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2 else 0})
      atTop (𝓝 0) := by
  let E : ℕ → Ω → ℝ := fun N ω ↦ if ω ∈ G then
    ∫ s in Ioo (0 : ℝ) T, ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2 else 0
  have hE_nn : ∀ N ω, 0 ≤ E N ω := fun N ω ↦ by
    dsimp [E]; split_ifs
    · exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
    · exact le_rfl
  have hE_meas : ∀ N, AEStronglyMeasurable (E N) P := fun N ↦ by
    have hsm_T := @stronglyMeasurable_hilbertTruncEnergy_at H _ Ω (ℱ T.toNNReal) T N T.toNNReal h
      (hh_prog T.toNNReal le_rfl)
      (isStronglyProgressiveOn_hilbertTruncFeedback hT N hh_prog T.toNNReal T.toNNReal le_rfl)
    rw [Real.coe_toNNReal T hT.le] at hsm_T
    exact (StronglyMeasurable.ite (ℱ.le 0 G hG_meas) (hsm_T.mono (ℱ.le T.toNNReal))
      stronglyMeasurable_const).aestronglyMeasurable
  have hae_lim : ∀ᵐ ω ∂P, Tendsto (fun N : ℕ ↦ E N ω) atTop (𝓝 0) := by
    filter_upwards [hh_ae] with ω hω
    have hωG : ω ∈ G := by rw [hG_eq]; exact hω
    have hE_eq : (fun N ↦ E N ω) = fun N ↦
        ∫ s in Ioo (0 : ℝ) T, ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2 :=
      funext fun N ↦ by dsimp [E]; simp [hωG]
    rw [hE_eq]
    have hlim_zero : Tendsto (fun N : ℕ ↦
        ∫ s in Ioo (0 : ℝ) T, ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2)
        atTop (𝓝 (∫ _ in Ioo (0 : ℝ) T, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun s : ℝ ↦ 4 * ‖h s.toNNReal ω‖ ^ 2)
        (fun N ↦ (((isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P)
          (isStronglyProgressiveOn_hilbertTruncFeedback hT N hh_prog T.toNNReal)).2 ω).sub
          (hh_meas ω)).norm.pow 2)
        (hω.const_mul 4)
        (fun N ↦ Eventually.of_forall fun s ↦ by
          rw [Real.norm_of_nonneg (sq_nonneg _)]
          have h1 : ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ≤
              2 * ‖h s.toNNReal ω‖ :=
            (norm_sub_le _ _).trans
              ((add_le_add (norm_hilbertTruncFeedback_le_norm T N h _ _) le_rfl).trans_eq (by ring))
          calc ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2
              ≤ (2 * ‖h s.toNNReal ω‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
            _ = 4 * ‖h s.toNNReal ω‖ ^ 2 := by ring)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
      obtain ⟨N₀, hN₀⟩ := exists_nat_ge ‖h s.toNNReal ω‖
      refine tendsto_const_nhds.congr' (eventually_atTop.mpr ⟨N₀, fun N hN ↦ ?_⟩)
      have hle : ‖h s.toNNReal ω‖ ≤ (N : ℝ) := hN₀.trans (by exact_mod_cast hN)
      simp [hilbertTruncFeedback_apply, hs.2.le, hT.le, hle]
    simpa only [integral_zero] using hlim_zero
  have htm : Tendsto (fun N : ℕ ↦ P {ω | ENNReal.ofReal c ≤ edist (E N ω) 0}) atTop (𝓝 0) :=
    (tendstoInMeasure_of_tendsto_ae hE_meas hae_lim) (ENNReal.ofReal c) (ENNReal.ofReal_pos.mpr hc)
  refine htm.congr fun N ↦ congr_arg P (Set.ext fun ω ↦ ?_)
  change ENNReal.ofReal c ≤ edist (E N ω) 0 ↔ c ≤ E N ω
  rw [edist_dist, Real.dist_eq, sub_zero, abs_of_nonneg (hE_nn N ω),
    ENNReal.ofReal_le_ofReal_iff (hE_nn N ω)]

/-- **Convergence in probability on `C([0, T], H)`** for truncated-feedback approximations `Y_N`
to a feedback Burgers mild solution `Y`. -/
theorem tendsto_inProb_hilbertTruncFeedback [BorelSpace H]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L T : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L) (hT : 0 < T)
    {bDrift FDrift : ℝ → H → H} {σ_op : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ_op q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ_op)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ_op t x))
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {h : ℝ≥0 → Ω → H} {x₀ : H} {Y : ℝ≥0 → Ω → H}
    (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h)
    (hh_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    (hY : IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ_op h x₀ Y)
    {Y_N : ℕ → ℝ≥0 → Ω → H}
    (hY_N : ∀ N : ℕ, IsFeedbackBurgersMildSolution ℱ P β b ev
      (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ_op
      (hilbertTruncFeedback T N h) x₀ (Y_N N))
    {ρ : ℝ} (hρ : 0 < ρ) :
    let hYN_cont : ∀ N ω, Continuous (fun t : ℝ≥0 ↦ Y_N N t ω) :=
      fun N ↦ (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.2.1
    let hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω) :=
      (isFeedbackBurgersMildSolution_iff.mp hY).2.2.1
    Tendsto (fun N : ℕ ↦ P {ω | ρ ≤ dist
      (pathRestrict T ⟨fun t ↦ Y_N N t ω, hYN_cont N ω⟩)
      (pathRestrict T ⟨fun t ↦ Y t ω, hY_cont ω⟩)}) atTop (𝓝 0) := by
  intro hYN_cont hY_cont
  have hY' := isFeedbackBurgersMildSolution_iff.mp hY
  have hβ := hY'.1
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hη₀_pos : 0 < η₀ := (hasSpectralSummabilityGap_iff ev c η₀).mp
    (isSpectralEmbedding_iff.mp hemb).1 |>.2.1
  have hη₀_lt1 : η₀ < 1 := (hasSpectralSummabilityGap_iff ev c η₀).mp
    (isSpectralEmbedding_iff.mp hemb).1 |>.2.2.1
  let p : ℝ := max (2 / η₀) (1 / (1 - ϑ)) + 1
  have hp : max (2 / η₀) (1 / (1 - ϑ)) < p := lt_add_one _
  have hp_pos : 0 < p := by
    have : 2 < p := ((lt_div_iff₀ hη₀_pos).mpr (by nlinarith)).trans
      (lt_of_le_of_lt (le_max_left _ _) hp)
    linarith
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  let G : Set Ω := {ω | IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume}
  let _ : DecidablePred (· ∈ G) := Classical.decPred _
  have hh_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω)
      (volume.restrict (Ioo 0 T)) := fun ω ↦
    (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hh_prog).2 ω
  have hG_meas : MeasurableSet[ℱ 0] G := measurableSet_hilbertTruncGood hβ hT hh_prog hh_meas hh_ae
  obtain ⟨C_gr, hC_gr_pos, hstep⟩ := stopped_diff_lpow_bound_of_feedback hemb hϑ hM hL hT hp
    hb_meas hF_meas hσ_meas hb hF hbL hFL hσL hsymm
  have hh_int : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω)
      (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume :=
    hh_ae.mono fun ω hω ↦ ⟨hh_meas ω, hω.congr_fun (fun s _ ↦ by simp) measurableSet_Ioo⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  rcases eq_or_lt_of_le (le_top : ε ≤ ⊤) with rfl | hε_lt
  · exact ⟨0, fun _ _ ↦ le_top⟩
  let ε₀ : ℝ := min (ε.toReal) 1
  have hε₀_pos : 0 < ε₀ := lt_min (ENNReal.toReal_pos hε.ne' hε_lt.ne) zero_lt_one
  let ρ₁ : ℝ := min ρ 1
  have hρ₁_pos : 0 < ρ₁ := lt_min hρ zero_lt_one
  let δ : ℝ := (ε₀ * ρ₁ ^ p / (4 * C_gr)) ^ (1 / p)
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos (div_pos
    (mul_pos hε₀_pos (Real.rpow_pos_of_pos hρ₁_pos p)) (by positivity)) _
  have hδ_pow : C_gr * δ ^ p = ε₀ * ρ₁ ^ p / 4 := by
    dsimp only [δ]
    rw [← Real.rpow_mul (div_nonneg (mul_nonneg hε₀_pos.le (Real.rpow_nonneg hρ₁_pos.le p))
      (by positivity)), one_div_mul_cancel hp_pos.ne', Real.rpow_one]
    field_simp
  have hE_lim := hilbertTruncEnergy_tendsto_zero hT hh_prog hh_meas hh_ae rfl hG_meas
    (show 0 < δ ^ 2 / 2 by positivity)
  rw [ENNReal.tendsto_atTop_zero] at hE_lim
  obtain ⟨N₀, hN₀⟩ := hE_lim (ENNReal.ofReal (ε₀ / 2)) (ENNReal.ofReal_pos.mpr (by positivity))
  refine ⟨N₀, fun N hN ↦ ?_⟩
  let E_N : ℝ≥0 → Ω → ℝ := fun t ω ↦ if ω ∈ G then
    ∫ s in Ioo (0 : ℝ) (min (t : ℝ) T),
      ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2
    else 0
  let D : ℝ≥0 → Ω → H := fun t ω ↦ Y_N N t ω - Y t ω
  let τ_hit : Ω → ℝ≥0 := firstHitTime T.toNNReal 1 D
  let τ_E : Ω → ℝ≥0 := firstHitTime T.toNNReal (δ ^ 2) E_N
  let σ : Ω → ℝ≥0 := fun ω ↦ min (τ_hit ω) (τ_E ω)
  let M_N : Ω → ℝ := fun ω ↦ sSup ((fun u : ℝ≥0 ↦ ‖D u ω‖) '' Iic (min T.toNNReal (σ ω)))
  have hN_prog := isStronglyProgressiveOn_hilbertTruncFeedback hT N hh_prog T.toNNReal
  have hN_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ hilbertTruncFeedback T N h s.toNNReal ω)
      (volume.restrict (Ioo 0 T)) := fun ω ↦
    (isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hN_prog).2 ω
  have hE_adapt : StronglyAdapted ℱ E_N := fun t ↦ by
    let u : ℝ≥0 := min t T.toNNReal
    have hu_coe : (u : ℝ) = min (t : ℝ) T := by
      dsimp [u]; rw [NNReal.coe_min, hT_coe]
    have hint_u := @stronglyMeasurable_hilbertTruncEnergy_at H _ Ω (ℱ u) T N u h
      (hh_prog u (min_le_right _ _))
      (isStronglyProgressiveOn_hilbertTruncFeedback hT N hh_prog u u le_rfl)
    have hint_t : StronglyMeasurable[ℱ t] (fun ω ↦ ∫ s in Ioo (0 : ℝ) (min (t : ℝ) T),
        ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2) := by
      rw [← hu_coe]; exact hint_u.mono (ℱ.mono (min_le_left _ _))
    exact StronglyMeasurable.ite (ℱ.mono bot_le G hG_meas) hint_t stronglyMeasurable_const
  have hE_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ E_N t ω) :=
    continuous_hilbertTruncEnergy hT N (fun _ hω ↦ hω) hh_meas hN_meas
  have hD_adapt : StronglyAdapted ℱ D := fun t ↦
    ((isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.1 t).sub (hY'.2.1 t)
  have hD_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ D t ω) := fun ω ↦
    (hYN_cont N ω).sub (hY_cont ω)
  have hsub_set : {ω | ρ ≤ dist (pathRestrict T ⟨fun t ↦ Y_N N t ω, hYN_cont N ω⟩)
      (pathRestrict T ⟨fun t ↦ Y t ω, hY_cont ω⟩)} ⊆
      ({ω | δ ^ 2 / 2 ≤ if ω ∈ G then ∫ s in Ioo (0 : ℝ) T,
        ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2 else 0} ∪
      {ω | ω ∉ G}) ∪ {ω | ρ₁ ≤ M_N ω} := by
    intro ω hω
    by_cases hωG : ω ∈ G
    · by_cases hE_le : δ ^ 2 / 2 ≤ ∫ s in Ioo (0 : ℝ) T,
          ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2
      · exact Or.inl (Or.inl (by simp [hωG, hE_le]))
      · refine Or.inr ?_; push Not at hE_le
        have hτE_eq : τ_E ω = T.toNNReal := by
          refine firstHitTime_eq_of_sSup_lt (T := T.toNNReal) (M := δ ^ 2)
            (hE_cont ω).continuousOn ?_
          have h_bd : ∀ t ∈ Iic T.toNNReal, ‖E_N t ω‖ ≤
              ∫ s in Ioo (0 : ℝ) T,
                ‖hilbertTruncFeedback T N h s.toNNReal ω - h s.toNNReal ω‖ ^ 2 := fun t _ ↦ by
            dsimp only [E_N]; rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hωG hnot,
              Real.norm_of_nonneg (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _)]
            exact setIntegral_mono_set
              (integrableOn_hilbertTruncDiff_sq N hωG (hh_meas ω) (hN_meas ω))
              (Eventually.of_forall fun _ ↦ sq_nonneg _)
              (ae_subset.mpr (by rw [Set.sdiff_eq_empty.mpr (Ioo_subset_Ioo_right
                (min_le_right _ _))]; simp))
          have hδ2 : 0 < δ ^ 2 := sq_pos_of_pos hδ_pos
          exact (csSup_le (Set.Nonempty.image (fun t ↦ ‖E_N t ω‖) ⟨0, mem_Iic.mpr bot_le⟩)
            (by rintro _ ⟨t, ht, rfl⟩; exact h_bd t ht)).trans_lt (by linarith)
        by_contra hlt_not
        have hlt : M_N ω < ρ₁ := not_le.mp hlt_not
        have hlt1 : M_N ω < 1 := hlt.trans_le (min_le_right _ _)
        have hτ_hit_eq : τ_hit ω = T.toNNReal := by
          by_contra hne
          have hltT : τ_hit ω < T.toNNReal := lt_of_le_of_ne (firstHitTime_le _ _ _ _) hne
          rcases firstHitTime_mem_of_continuousOn (T := T.toNNReal) (M := 1) (X := D)
              (hD_cont ω).continuousOn with ⟨_, hge1⟩ | hEq
          · have hσ_hit : τ_hit ω ≤ min T.toNNReal (σ ω) :=
              le_min (firstHitTime_le _ _ _ _) (le_min le_rfl (hltT.le.trans_eq hτE_eq.symm))
            have hle_M : 1 ≤ M_N ω := hge1.trans (le_csSup
              ((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove
              ⟨τ_hit ω, mem_Iic.mpr hσ_hit, rfl⟩)
            linarith
          · exact absurd hEq hltT.ne
        have hσ_eq : σ ω = T.toNNReal := by simp [σ, hτ_hit_eq, hτE_eq]
        have hM_nn : 0 ≤ M_N ω := (norm_nonneg _).trans (le_csSup
          ((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove ⟨0, mem_Iic.mpr bot_le, rfl⟩)
        have hdist_le : dist (pathRestrict T ⟨fun t ↦ Y_N N t ω, hYN_cont N ω⟩)
            (pathRestrict T ⟨fun t ↦ Y t ω, hY_cont ω⟩) ≤ M_N ω := by
          rw [ContinuousMap.dist_le hM_nn]; intro t
          simp only [pathRestrict_apply, ContinuousMap.coe_mk, dist_eq_norm]
          have ht_le : (t : ℝ).toNNReal ≤ T.toNNReal :=
            Real.toNNReal_le_iff_le_coe.mpr (t.2.2.trans (Real.le_coe_toNNReal T))
          refine le_csSup ((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove
            ⟨(t : ℝ).toNNReal, mem_Iic.mpr (le_min ht_le (by rw [hσ_eq]; exact ht_le)), rfl⟩
        exact absurd ((hω : ρ ≤ _).trans hdist_le) (not_le.mpr (hlt.trans_le (min_le_left _ _)))
    · exact Or.inl (Or.inr hωG)
  have hmarkov : P {ω | ρ₁ ≤ M_N ω} ≤ ENNReal.ofReal (ε₀ / 4) := by
    have hD0_ae : ∀ᵐ ω ∂P, D 0 ω = 0 := by
      rcases isFeedbackBurgersMildSolution_iff.mp (hY_N N) with ⟨_, _, _, I_N, hIN, hmN⟩
      rcases hY' with ⟨_, _, _, I_Y, hIY, hmY⟩
      filter_upwards [hmN 0, hmY 0] with ω h1 h2
      simp only [NNReal.coe_zero, Ioo_self, Measure.restrict_empty, integral_zero_measure,
        burgersConvOp_zero, (isMildStochasticConv_iff.mp hIN).2.2.1 ω,
        (isMildStochasticConv_iff.mp hIY).2.2.1 ω, add_zero] at h1 h2
      simp [D, h1, h2]
    have hE0_ae : ∀ᵐ ω ∂P, E_N 0 ω = 0 := Eventually.of_forall fun ω ↦ by
      dsimp [E_N]; split_ifs <;> simp [min_eq_left hT.le]
    have hN_int : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun s : ℝ ↦
        hilbertTruncFeedback T N h s.toNNReal ω) (volume.restrict (Ioo 0 T)) ∧
        IntegrableOn (fun s : ℝ ↦ ‖hilbertTruncFeedback T N h s.toNNReal ω‖ ^ (2 : ℝ))
          (Ioo 0 T) volume :=
      Eventually.of_forall fun ω ↦ ⟨hN_meas ω,
        (integrableOn_const (C := (N : ℝ) ^ (2 : ℝ)) (by simp)).mono'
          (rpow_aestronglyMeasurable (hN_meas ω).norm 2) (Eventually.of_forall fun s ↦ by
            rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
            exact Real.rpow_le_rpow (norm_nonneg _) (norm_hilbertTruncFeedback_le T N h _ _)
              (by norm_num))⟩
    obtain ⟨hM_int, hM_bd⟩ := hstep zero_lt_one hδ_pos (hY_N N) hY hN_int hh_int
      (fun ω ↦ (min_le_left _ _).trans (firstHitTime_le _ _ _ _))
      (fun t ht ↦ measurableSet_min_stop_le ht
        (fun s hs ↦ measurableSet_firstHitTime_le hs 1 (fun u _ ↦ hD_adapt u)
          (fun ω ↦ (hD_cont ω).continuousOn))
        (fun s hs ↦ measurableSet_firstHitTime_le hs (δ ^ 2) (fun u _ ↦ hE_adapt u)
          (fun ω ↦ (hE_cont ω).continuousOn)))
      ((norm_le_of_le_firstHitTime_ae hT (by simp : ‖(0 : H)‖ < 1) hD_cont hD0_ae).mono
        fun ω hω u hu ↦ hω u (hu.trans (min_le_left _ _)))
      (((norm_le_of_le_firstHitTime_ae hT (by simpa using sq_pos_of_pos hδ_pos : ‖(0 : ℝ)‖ < δ ^ 2)
          hE_cont hE0_ae).and
        hh_ae).mono fun ω ⟨hE_le, hωG⟩ u hu ↦ by
          have hEu := hE_le u (hu.trans (min_le_right _ _))
          have hnn : 0 ≤ E_N u ω := by
            dsimp [E_N]; split_ifs
            · exact setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _
            · exact le_rfl
          rw [Real.norm_of_nonneg hnn] at hEu
          have huT : (u : ℝ) ≤ T := (NNReal.coe_le_coe.mpr ((hu.trans (min_le_right _ _)).trans
            (firstHitTime_le _ _ _ _))).trans_eq hT_coe
          have hωG' : ω ∈ G := hωG
          dsimp [E_N] at hEu
          rw [ite_eq_left_iff.mpr fun hnot ↦ absurd hωG' hnot, min_eq_left huT] at hEu
          exact hEu)
    have hM_nn : ∀ ω, 0 ≤ M_N ω := fun ω ↦ (norm_nonneg _).trans (le_csSup
      ((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove ⟨0, mem_Iic.mpr bot_le, rfl⟩)
    have hmk := mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun ω ↦
      Real.rpow_nonneg (hM_nn ω) p) hM_int (ρ₁ ^ p)
    have hset_eq : {ω | ρ₁ ≤ M_N ω} = {ω | ρ₁ ^ p ≤ M_N ω ^ p} := by
      ext ω; simp only [mem_ofPred_eq]
      exact ⟨fun hle ↦ Real.rpow_le_rpow hρ₁_pos.le hle hp_pos.le,
        fun hpow ↦ by
          have h := Real.rpow_le_rpow (Real.rpow_nonneg hρ₁_pos.le p) hpow
            (by positivity : 0 ≤ 1 / p)
          rwa [← Real.rpow_mul hρ₁_pos.le, ← Real.rpow_mul (hM_nn ω),
            mul_one_div_cancel hp_pos.ne', Real.rpow_one, Real.rpow_one] at h⟩
    have hreal_le : P.real {ω | ρ₁ ≤ M_N ω} ≤ ε₀ / 4 := by
      rw [hset_eq]
      have h1 := hmk.trans hM_bd; rw [hδ_pow] at h1
      exact (le_div_iff₀' (Real.rpow_pos_of_pos hρ₁_pos p)).mpr h1 |>.trans_eq (by field_simp)
    rw [measureReal_def] at hreal_le
    exact (ENNReal.ofReal_toReal (measure_ne_top P _)).symm.le.trans
      (ENNReal.ofReal_le_ofReal hreal_le)
  have hGc_zero : P {ω | ω ∉ G} = 0 := ae_iff.mp hh_ae
  refine (le_trans (measure_mono hsub_set) ((measure_union_le _ _).trans (add_le_add
    ((measure_union_le _ _).trans (add_le_add (hN₀ N hN) (by rw [hGc_zero]))) hmarkov))).trans ?_
  calc ENNReal.ofReal (ε₀ / 2) + 0 + ENNReal.ofReal (ε₀ / 4)
      = ENNReal.ofReal (3 * ε₀ / 4) := by
        rw [add_zero, ← ENNReal.ofReal_add (by positivity) (by positivity)]; congr 1; ring
    _ ≤ ENNReal.ofReal ε₀ := ENNReal.ofReal_le_ofReal (by linarith)
    _ ≤ ε := ENNReal.ofReal_le_of_le_toReal (min_le_left _ _)

/-- **Weak convergence of finite-horizon path laws** on `C([0, T], H)` for truncated-feedback
approximations `Y_N` of a feedback Burgers mild solution `Y`. -/
theorem tendsto_integral_bcf_pathLawOn_hilbertTruncFeedback [BorelSpace H]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L T : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L) (hT : 0 < T)
    {bDrift FDrift : ℝ → H → H} {σ_op : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ_op q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ_op)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ_op t x))
    {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
    {β : ℕ → ℝ≥0 → Ω → ℝ} {h : ℝ≥0 → Ω → H} {x₀ : H} {Y : ℝ≥0 → Ω → H}
    (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h)
    (hh_ae : ∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖h s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume)
    (hY : IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
      e₀ ϑ bDrift FDrift σ_op h x₀ Y)
    {Y_N : ℕ → ℝ≥0 → Ω → H}
    (hY_N : ∀ N : ℕ, IsFeedbackBurgersMildSolution ℱ P β b ev
      (isSpectralEmbedding_iff.mp hemb).1.nonneg_at e₀ ϑ bDrift FDrift σ_op
      (hilbertTruncFeedback T N h) x₀ (Y_N N))
    (F : BoundedContinuousFunction (C(Icc (0 : ℝ) T, H)) ℝ) :
    Tendsto (fun N : ℕ ↦ ∫ γ, F γ ∂(pathLawOn T P (Y_N N)
      (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.2.1)) atTop
      (𝓝 (∫ γ, F γ ∂(pathLawOn T P Y (isFeedbackBurgersMildSolution_iff.mp hY).2.2.1))) := by
  have hY' := isFeedbackBurgersMildSolution_iff.mp hY
  have : IsProbabilityMeasure P := hY'.1.isProbabilityMeasure
  let γ_N : ℕ → Ω → C(Icc (0 : ℝ) T, H) := fun N ω ↦
    pathRestrict T ⟨fun t ↦ Y_N N t ω, (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.2.1 ω⟩
  let γ_lim : Ω → C(Icc (0 : ℝ) T, H) := fun ω ↦
    pathRestrict T ⟨fun t ↦ Y t ω, hY'.2.2.1 ω⟩
  have hγ_N_m : ∀ N, Measurable (γ_N N) := fun N ↦ (measurable_pathRestrict T).comp
    (measurable_path_of_stronglyAdapted_hilbert b
      (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.1
      (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.2.1)
  have hγ_lim_m : Measurable γ_lim := (measurable_pathRestrict T).comp
    (measurable_path_of_stronglyAdapted_hilbert b hY'.2.1 hY'.2.2.1)
  have heq_N : ∀ N, ∫ γ, F γ ∂(pathLawOn T P (Y_N N)
      (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.2.1) = ∫ ω, F (γ_N N ω) ∂P := fun N ↦ by
    rw [pathLawOn_def, pathLaw_def, Measure.map_map (measurable_pathRestrict T)
      (measurable_path_of_stronglyAdapted_hilbert b
        (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.1
        (isFeedbackBurgersMildSolution_iff.mp (hY_N N)).2.2.1)]
    exact integral_map (hγ_N_m N).aemeasurable F.continuous.aestronglyMeasurable
  have heq_lim : ∫ γ, F γ ∂(pathLawOn T P Y hY'.2.2.1) = ∫ ω, F (γ_lim ω) ∂P := by
    rw [pathLawOn_def, pathLaw_def, Measure.map_map (measurable_pathRestrict T)
      (measurable_path_of_stronglyAdapted_hilbert b hY'.2.1 hY'.2.2.1)]
    exact integral_map hγ_lim_m.aemeasurable F.continuous.aestronglyMeasurable
  simp_rw [heq_N, heq_lim]
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  have h_inm : TendstoInMeasure P (fun k ↦ γ_N (ns k)) atTop γ_lim := by
    intro ε hε
    rcases eq_or_lt_of_le (le_top : ε ≤ ⊤) with rfl | hε_lt
    · rw [show (fun k ↦ P {x | ⊤ ≤ edist (γ_N (ns k) x) (γ_lim x)}) = fun _ ↦ 0 from
        funext fun k ↦ by rw [show {x | ⊤ ≤ edist (γ_N (ns k) x) (γ_lim x)} = ∅ from
          Set.eq_empty_of_forall_notMem fun x hx ↦ absurd hx (not_le.mpr (edist_lt_top _ _)),
          measure_empty]]
      exact tendsto_const_nhds
    have hε0 : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hε_lt.ne
    refine ((tendsto_inProb_hilbertTruncFeedback hemb hϑ hM hL hT hb_meas hF_meas hσ_meas
      hb hF hbL hFL hσL hsymm hh_prog hh_ae hY hY_N hε0).comp hns).congr fun k ↦
        congr_arg P (Set.ext fun ω ↦ ?_)
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq]; dsimp only [γ_N, γ_lim]
    rw [edist_dist, ENNReal.le_ofReal_iff_toReal_le hε_lt.ne dist_nonneg]
  obtain ⟨ms, _, h_ae⟩ := h_inm.exists_seq_tendsto_ae
  exact ⟨ms, tendsto_integral_of_dominated_convergence (fun _ ↦ ‖F‖)
    (fun m ↦ F.continuous.measurable.comp (hγ_N_m (ns (ms m))) |>.aestronglyMeasurable)
    (integrable_const _) (fun m ↦ Eventually.of_forall fun ω ↦ F.norm_coe_le_norm _)
    (h_ae.mono fun ω hω ↦ (F.continuous.tendsto _).comp hω)⟩

end TruncatedFeedbackConvergence

end PaperLib.ProbabilityTheory

end
