/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.StochasticPartialDifferentialEquation.MildSolution

import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Prod
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.MildConvolutionFactorization
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildBdg
import PaperLib.Probability.MarkovProcess.DirichletSPDEFoundation.SingularMildKernel
import PaperLib.Probability.SPDE.MildMomentGronwall
import PaperLib.Probability.StochasticPartialDifferentialEquation.ConvolutionCompactness
import PaperLib.Probability.VariationalSPDE.CylindricalStop
import PaperLib.Probability.VariationalSPDE.CylindricalWiener

/-!
# Truncation and Stopped $L^p$ Difference Bounds for Feedback Spectral SPDEs

Establishes unconditional standard-axiom truncation and stopped $L^p$ stability estimates for
globally state-Lipschitz feedback Burgers mild SPDEs in an arbitrary separable Hilbert space `H`
with a spectral embedding:

1. `PaperLib.ProbabilityTheory.hilbertTruncFeedback`: bounded `[0, T]`-supported truncation of a
   progressive feedback drift `h`.
2. `PaperLib.ProbabilityTheory.stopped_diff_lpow_bound_of_feedback`: unified stopped $L^p$
   difference Grönwall bound for two globally Lipschitz feedback mild solutions, with Grönwall
   constant independent of the state-exit threshold `R`.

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

/-! ### 1. Bounded `[0, T]`-Supported Truncation of Hilbert-Space Feedback Drifts -/

section HilbertTruncFeedback

/-- Truncation of a Hilbert-space feedback drift `h` to horizon `[0, T]` and norm ball `N`. -/
def hilbertTruncFeedback {H Ω : Type*} [NormedAddCommGroup H] (T : ℝ) (N : ℕ)
    (h : ℝ≥0 → Ω → H) : ℝ≥0 → Ω → H :=
  fun s ω ↦ if (s : ℝ) ≤ T ∧ ‖h s ω‖ ≤ (N : ℝ) then h s ω else 0

theorem hilbertTruncFeedback_apply {H Ω : Type*} [NormedAddCommGroup H] (T : ℝ) (N : ℕ)
    (h : ℝ≥0 → Ω → H) (s : ℝ≥0) (ω : Ω) :
    hilbertTruncFeedback T N h s ω =
      if (s : ℝ) ≤ T ∧ ‖h s ω‖ ≤ (N : ℝ) then h s ω else 0 := by
  rfl

theorem norm_hilbertTruncFeedback_le {H Ω : Type*} [NormedAddCommGroup H] (T : ℝ) (N : ℕ)
    (h : ℝ≥0 → Ω → H) (s : ℝ≥0) (ω : Ω) :
    ‖hilbertTruncFeedback T N h s ω‖ ≤ (N : ℝ) := by
  dsimp only [hilbertTruncFeedback]
  split_ifs with hcond
  · exact hcond.2
  · simp

theorem norm_hilbertTruncFeedback_le_norm {H Ω : Type*} [NormedAddCommGroup H] (T : ℝ) (N : ℕ)
    (h : ℝ≥0 → Ω → H) (s : ℝ≥0) (ω : Ω) :
    ‖hilbertTruncFeedback T N h s ω‖ ≤ ‖h s ω‖ := by
  dsimp only [hilbertTruncFeedback]
  split_ifs
  · exact le_rfl
  · simp

theorem hilbertTruncFeedback_eq_zero_of_gt {H Ω : Type*} [NormedAddCommGroup H] (T : ℝ) (N : ℕ)
    (h : ℝ≥0 → Ω → H) {s : ℝ≥0} (hs : T < (s : ℝ)) (ω : Ω) :
    hilbertTruncFeedback T N h s ω = 0 := by
  dsimp only [hilbertTruncFeedback]
  exact ite_eq_right_iff.mpr fun hcond ↦ (not_le_of_gt hs hcond.1).elim

/-- `hilbertTruncFeedback T N h` is strongly progressive on every horizon `[0, R]` whenever `h`
is strongly progressive on `[0, T]`. -/
theorem isStronglyProgressiveOn_hilbertTruncFeedback {H Ω : Type*} [NormedAddCommGroup H]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {T : ℝ} (hT : 0 < T) (N : ℕ)
    {h : ℝ≥0 → Ω → H} (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h) (R : ℝ≥0) :
    IsStronglyProgressiveOn ℱ R (hilbertTruncFeedback T N h) := by
  intro t _
  let mU : MeasurableSpace (Iic t × Ω) := Subtype.instMeasurableSpace.prod (ℱ t)
  let u : ℝ≥0 := min t T.toNNReal
  have hu_le_T : u ≤ T.toNNReal := min_le_right _ _
  have hu_le_t : u ≤ t := min_le_left _ _
  have hmap_m : @Measurable (Iic t × Ω) (Iic u × Ω) mU (Subtype.instMeasurableSpace.prod (ℱ u))
      (fun p ↦ (⟨min p.1.1 u, min_le_right _ _⟩, p.2)) := by
    refine Measurable.prodMk ?_ ?_
    · exact ((continuous_subtype_val.measurable.comp
        (@measurable_fst (Iic t) Ω Subtype.instMeasurableSpace (ℱ t))).min
        measurable_const).subtype_mk
    · exact (measurable_id.mono (ℱ.mono hu_le_t) le_rfl).comp
        (@measurable_snd (Iic t) Ω Subtype.instMeasurableSpace (ℱ t))
  have hh_clamped : StronglyMeasurable[mU] (fun p : Iic t × Ω ↦ h (min p.1.1 u) p.2) :=
    (hh_prog u hu_le_T).comp_measurable hmap_m
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  have ht_m : @Measurable (Iic t × Ω) ℝ mU _ (fun p ↦ (p.1.1 : ℝ)) :=
    (NNReal.continuous_coe.measurable.comp continuous_subtype_val.measurable).comp
      (@measurable_fst (Iic t) Ω Subtype.instMeasurableSpace (ℱ t))
  have hset1 : @MeasurableSet (Iic t × Ω) mU {p | (p.1.1 : ℝ) ≤ T} :=
    measurableSet_le ht_m measurable_const
  have hset2 : @MeasurableSet (Iic t × Ω) mU {p | ‖h (min p.1.1 u) p.2‖ ≤ (N : ℝ)} :=
    measurableSet_le hh_clamped.norm.measurable measurable_const
  have heq : (fun p : Iic t × Ω ↦ hilbertTruncFeedback T N h p.1.1 p.2) =
      fun p ↦ if (p.1.1 : ℝ) ≤ T ∧ ‖h (min p.1.1 u) p.2‖ ≤ (N : ℝ) then
        h (min p.1.1 u) p.2 else 0 := by
    funext p
    dsimp only [hilbertTruncFeedback]
    by_cases hle : (p.1.1 : ℝ) ≤ T
    · have hp_u : p.1.1 ≤ u := le_min p.1.2 (NNReal.coe_le_coe.mp (by
        rw [hT_coe]; exact hle))
      rw [min_eq_left hp_u]
    · simp [hle]
  rw [heq]
  exact StronglyMeasurable.ite (hset1.inter hset2) hh_clamped stronglyMeasurable_const

/-- Square-integrability of `hilbertTruncFeedback T N h` on `(0, T)` and under `P`. -/
theorem integrable_hilbertTruncFeedback_sq {H Ω : Type*} [NormedAddCommGroup H]
    [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω} [IsFiniteMeasure P]
    {T : ℝ} (hT : 0 < T) (N : ℕ) {h : ℝ≥0 → Ω → H}
    (hh_prog : IsStronglyProgressiveOn ℱ T.toNNReal h) :
    (∀ᵐ ω ∂P, IntegrableOn (fun s : ℝ ↦ ‖hilbertTruncFeedback T N h s.toNNReal ω‖ ^ 2)
      (Ioo 0 T) volume) ∧
    Integrable (fun ω ↦ ∫ s in Ioo 0 T, ‖hilbertTruncFeedback T N h s.toNNReal ω‖ ^ 2) P := by
  have hN_prog := isStronglyProgressiveOn_hilbertTruncFeedback hT N hh_prog T.toNNReal
  have hprod : Integrable (fun q : ℝ × Ω ↦ ‖hilbertTruncFeedback T N h q.1.toNNReal q.2‖ ^ 2)
      ((volume.restrict (Ioo 0 T)).prod P) :=
    (integrable_const ((N : ℝ) ^ 2)).mono'
      ((isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hN_prog).1.norm.pow 2)
      (Eventually.of_forall fun q ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_hilbertTruncFeedback_le T N h _ _) 2)
  refine ⟨Eventually.of_forall fun ω ↦ (integrableOn_const (C := (N : ℝ) ^ 2)
      (hs := by simp)).mono'
    (((isStronglyProgressiveOn_aestronglyMeasurable_prod (P := P) hN_prog).2 ω).norm.pow 2)
    (Eventually.of_forall fun s ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_hilbertTruncFeedback_le T N h _ _) 2),
    ?_⟩
  simpa only [Function.comp_apply, Prod.swap_prod_mk] using hprod.swap.integral_prod_left

end HilbertTruncFeedback

/-! ### 2. Stopped $L^p$ Difference Grönwall Bound for Feedback Mild Solutions -/

section StoppedFeedbackStability

variable {H H₀ : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
  [MeasurableSpace H] [NormedAddCommGroup H₀] [NormedSpace ℝ H₀]
  {b : HilbertBasis ℕ ℝ H} {ev : ℕ → ℝ} {c η₀ M₀ : ℝ} {ι : H₀ →L[ℝ] H} {e₀ : ℕ → H₀}

private lemma cs_integral_Ioo_sq_le_hilbert {a : ℝ} (ha : 0 ≤ a) {g : ℝ → ℝ}
    (hg_nn : ∀ s, 0 ≤ g s) (hg_m : AEStronglyMeasurable g (volume.restrict (Ioo 0 a)))
    (hg_sq : IntegrableOn (fun s ↦ g s ^ 2) (Ioo 0 a) volume) :
    (∫ s in Ioo 0 a, g s) ^ 2 ≤ a * ∫ s in Ioo 0 a, g s ^ 2 := by
  have hmem2 : MemLp g (ENNReal.ofReal 2) (volume.restrict (Ioo 0 a)) := by
    rw [← integrable_norm_rpow_iff hg_m (by simp) (by simp), ENNReal.toReal_ofReal (by norm_num)]
    exact hg_sq.congr_fun (fun s _ ↦ by
      rw [Real.norm_of_nonneg (hg_nn s), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_natCast]) measurableSet_Ioo
  have hmul := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ ↦ zero_le_one) (Eventually.of_forall hg_nn) (memLp_const 1) hmem2
  have h1_int : ∫ _ in Ioo 0 a, (1 : ℝ) ^ (2 : ℝ) = a := by simp [ha]
  have h2_eq : ∫ s in Ioo 0 a, g s ^ (2 : ℝ) = ∫ s in Ioo 0 a, g s ^ 2 :=
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by
      rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have h2_nn : 0 ≤ ∫ s in Ioo 0 a, g s ^ 2 :=
    setIntegral_nonneg measurableSet_Ioo fun s _ ↦ sq_nonneg (g s)
  rw [h1_int, h2_eq] at hmul
  have hpow := pow_le_pow_left₀ (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ hg_nn s)
    (by simpa only [one_mul] using hmul) 2
  have hsq : ∀ {x : ℝ}, 0 ≤ x → (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun hx ↦ by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx]; norm_num
  rw [mul_pow, hsq ha, hsq h2_nn] at hpow; exact hpow

private lemma feedbackBurgersMild_ae_forall_Icc {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g T : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hT : 0 < T)
    {bDrift FDrift : ℝ → H → H} {h : ℝ≥0 → Ω → H} {x₀ : H} {Y I : ℝ≥0 → Ω → H} [BorelSpace H]
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hY_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y t ω))
    (hI_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ I t ω))
    (hh_int : ∀ᵐ ω ∂P, AEStronglyMeasurable (fun s : ℝ ↦ h s.toNNReal ω)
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
  filter_upwards [hQ, hmild T.toNNReal, hh_int] with ω hω hωT hωh t ht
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
    refine ((hb2.add hωh.2).const_mul ((2 : ℝ) ^ (2 : ℝ))).mono'
      (rpow_aestronglyMeasurable (hbY_meas.add hωh.1).norm 2)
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
        (hbY_meas.add hωh.1) hb_int2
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
private lemma stopped_feedback_pointwise_bound {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {hev : ∀ k, 0 ≤ ev k} {ϑ M_g L T p η R_bd δ : ℝ}
    (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L) (hT : 0 < T)
    (hp_1ϑ : 1 / (1 - ϑ) < p) (hp_ge2 : 2 ≤ p) (hη_mem : η ∈ Ioo (1 / p) (η₀ / 2))
    (hδ : 0 < δ)
    {bDrift FDrift : ℝ → H → H} {h₁ h₂ : ℝ≥0 → Ω → H}
    {Y₁ Y₂ I₁ I₂ I_τ Z_τ : ℝ≥0 → Ω → H} {σ : Ω → ℝ≥0} {M_n : ℝ → Ω → ℝ}
    [BorelSpace H]
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hY₁_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y₁ t ω))
    (hY₂_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ Y₂ t ω))
    (hM_n_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ ω,
      M_n t ω = sSup ((fun u : ℝ≥0 ↦ ‖Y₁ u ω - Y₂ u ω‖) '' Iic (min t.toNNReal (σ ω))))
    (hM_n_nn : ∀ t ω, 0 ≤ M_n t ω) (hM_n_prod_meas : Measurable (fun q : ℝ × Ω ↦ M_n q.1 q.2))
    (hZ_s_meas : ∀ ω, AEStronglyMeasurable (fun s : ℝ ↦ Z_τ s.toNNReal ω)
      (volume.restrict (Ioo 0 T)))
    {ω : Ω} {x₀ : H}
    (hh₁_int : AEStronglyMeasurable (fun s : ℝ ↦ h₁ s.toNNReal ω) (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s : ℝ ↦ ‖h₁ s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume)
    (hh₂_int : AEStronglyMeasurable (fun s : ℝ ↦ h₂ s.toNNReal ω) (volume.restrict (Ioo 0 T)) ∧
      IntegrableOn (fun s : ℝ ↦ ‖h₂ s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume)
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
    (hE_bd : ∀ u : ℝ≥0, u ≤ σ ω →
      ∫ s in Ioo (0 : ℝ) (u : ℝ), ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2 ≤ δ ^ 2)
    (hI_eq : ∀ u : ℝ≥0, u ≤ σ ω → I₁ u ω - I₂ u ω = I_τ u ω)
    (hI_fac : ∀ t ∈ Icc (0 : ℝ) T,
      I_τ t.toNNReal ω = (Real.sin (η * Real.pi) / Real.pi) •
        factorizationOp b ev hev η 0 (fun s ↦ Z_τ s.toNNReal ω) t)
    (hZ_lp : IntegrableOn (fun s : ℝ ↦ ‖Z_τ s.toNNReal ω‖ ^ p) (Ioo 0 T) volume)
    (hM_bd : ∀ t ∈ Icc (0 : ℝ) T, M_n t ω ≤ R_bd)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    M_n t ω ^ p ≤
      4 ^ p * (Real.sqrt T * δ) ^ p +
      4 ^ p * (T ^ (p * 1 - 1) / (((1 - 1) * (p / (p - 1)) + 1) ^ (p - 1)) * L ^ p +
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
    (integrableOn_const (C := R_bd ^ p) (by simp)).mono'
      (((hM_n_prod_meas.comp (measurable_id.prodMk measurable_const)).pow_const p)
        |>.aestronglyMeasurable)
      ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn s ω) p)]
        exact Real.rpow_le_rpow (hM_n_nn s ω) (hM_bd s ⟨hs.1.le, hs.2.le.trans ht.2⟩) hp_pos.le)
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
  have hΔh_sq_int : IntegrableOn (fun s : ℝ ↦ ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2)
      (Ioo 0 T) volume := by
    have h1 : IntegrableOn (fun s : ℝ ↦ ‖h₁ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume :=
      hh₁_int.2.congr_fun (fun s _ ↦ by simp) measurableSet_Ioo
    have h2 : IntegrableOn (fun s : ℝ ↦ ‖h₂ s.toNNReal ω‖ ^ 2) (Ioo 0 T) volume :=
      hh₂_int.2.congr_fun (fun s _ ↦ by simp) measurableSet_Ioo
    refine ((h1.add h2).const_mul 2).mono' ((hh₁_int.1.sub hh₂_int.1).norm.pow 2)
      (Eventually.of_forall fun s ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hsub := norm_sub_le (h₁ s.toNNReal ω) (h₂ s.toNNReal ω)
    dsimp only [Pi.add_apply]
    nlinarith [sq_nonneg (‖h₁ s.toNNReal ω‖ - ‖h₂ s.toNNReal ω‖),
      norm_nonneg (h₁ s.toNNReal ω - h₂ s.toNNReal ω),
      norm_nonneg (h₁ s.toNNReal ω), norm_nonneg (h₂ s.toNNReal ω)]
  have hu_bound : ∀ u : ℝ≥0, u ≤ min t.toNNReal (σ ω) →
      ‖Y₁ u ω - Y₂ u ω‖ ^ p ≤
        4 ^ p * (Real.sqrt T * δ) ^ p +
        4 ^ p * (C_drift * L ^ p + C_burg * L ^ p) * (∫ s in Ioo 0 t, M_n s ω ^ p) +
        4 ^ p * C_fac * (∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p) := fun u hu ↦ by
    have hu_le_t : (u : ℝ) ≤ t := by
      have h1 : u ≤ t.toNNReal := hu.trans (min_le_left _ _)
      simpa [Real.coe_toNNReal t ht.1] using NNReal.coe_le_coe.mpr h1
    have hu_mem : (u : ℝ) ∈ Icc 0 T := ⟨u.coe_nonneg, hu_le_t.trans ht.2⟩
    have hu_τ : u ≤ σ ω := hu.trans (min_le_right _ _)
    have hm₁ := hmild₁ (u : ℝ) hu_mem; have hm₂ := hmild₂ (u : ℝ) hu_mem
    rw [Real.toNNReal_coe] at hm₁ hm₂
    let Δb : ℝ → H := fun s ↦ bDrift s (Y₁ s.toNNReal ω) - bDrift s (Y₂ s.toNNReal ω)
    let Δh : ℝ → H := fun s ↦ h₁ s.toNNReal ω - h₂ s.toNNReal ω
    let ΔF : ℝ → H := fun s ↦ FDrift s (Y₁ s.toNNReal ω) - FDrift s (Y₂ s.toNNReal ω)
    have hΔb_meas : AEStronglyMeasurable Δb (volume.restrict (Ioo 0 (u : ℝ))) :=
      ((hb_meas.comp (measurable_id.prodMk hY₁_meas_s)).sub
        (hb_meas.comp (measurable_id.prodMk hY₂_meas_s))).aestronglyMeasurable.mono_set
        (Ioo_subset_Ioo_right (hu_le_t.trans ht.2))
    have hΔh_meas : AEStronglyMeasurable Δh (volume.restrict (Ioo 0 (u : ℝ))) :=
      (hh₁_int.1.sub hh₂_int.1).mono_set (Ioo_subset_Ioo_right (hu_le_t.trans ht.2))
    have hΔF_meas : AEStronglyMeasurable ΔF (volume.restrict (Ioo 0 (u : ℝ))) :=
      ((hF_meas.comp (measurable_id.prodMk hY₁_meas_s)).sub
        (hF_meas.comp (measurable_id.prodMk hY₂_meas_s))).aestronglyMeasurable.mono_set
        (Ioo_subset_Ioo_right (hu_le_t.trans ht.2))
    have hsg_Δb_int : IntegrableOn (fun s ↦ b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δb s))
        (Ioo 0 (u : ℝ)) volume := by
      refine (integrableOn_const (C := M_g * (1 + R₁) + M_g * (1 + R₂)) (by simp)).mono'
        ((continuous_spectralSemigroupOp_joint b ev hev).comp_aestronglyMeasurable
          ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hΔb_meas))
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ ?_)
      have hsT : s ∈ Ioo (0 : ℝ) T := ⟨hs.1, hs.2.trans_le (hu_le_t.trans ht.2)⟩
      have h1 := ((b.spectralSemigroupOp ev hev ((u : ℝ) - s)).le_opNorm (Δb s)).trans
        (mul_le_of_le_one_left (norm_nonneg _) (b.norm_spectralSemigroupOp_le_one ev hev _))
      have hb1 : ‖bDrift s (Y₁ s.toNNReal ω)‖ ≤ M_g * (1 + R₁) :=
        ((hasLinearGrowth_iff.mp hb).2 s hs.1 _).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right (hR₁ s hsT) 1) hM.le)
      have hb2 : ‖bDrift s (Y₂ s.toNNReal ω)‖ ≤ M_g * (1 + R₂) :=
        ((hasLinearGrowth_iff.mp hb).2 s hs.1 _).trans
          (mul_le_mul_of_nonneg_left (add_le_add_right (hR₂ s hsT) 1) hM.le)
      exact h1.trans ((norm_sub_le _ _).trans (add_le_add hb1 hb2))
    have hΔh_norm_int : IntegrableOn (fun s ↦ ‖Δh s‖) (Ioo 0 (u : ℝ)) volume := by
      refine ((integrableOn_const (C := (1 : ℝ)) (by simp)).add
        (hΔh_sq_int.mono_set (Ioo_subset_Ioo_right (hu_le_t.trans ht.2)))).mono'
        hΔh_meas.norm (Eventually.of_forall fun s ↦ ?_)
      rw [Real.norm_of_nonneg (norm_nonneg _), Pi.add_apply]
      nlinarith [sq_nonneg (‖Δh s‖ - 1)]
    have hsg_Δh_int : IntegrableOn (fun s ↦ b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δh s))
        (Ioo 0 (u : ℝ)) volume :=
      hΔh_norm_int.mono'
        ((continuous_spectralSemigroupOp_joint b ev hev).comp_aestronglyMeasurable
          ((continuous_const.sub continuous_id).aestronglyMeasurable.prodMk hΔh_meas))
        (Eventually.of_forall fun s ↦
          ((b.spectralSemigroupOp ev hev ((u : ℝ) - s)).le_opNorm (Δh s)).trans
            (mul_le_of_le_one_left (norm_nonneg _) (b.norm_spectralSemigroupOp_le_one ev hev _)))
    have hdiff_eq : Y₁ u ω - Y₂ u ω =
        (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δh s)) +
        factorizationOp b ev hev 1 0 Δb (u : ℝ) +
        burgersConvOp b ev hev ϑ 0 ΔF (u : ℝ) +
        (Real.sin (η * Real.pi) / Real.pi) •
          factorizationOp b ev hev η 0 (fun s ↦ Z_τ s.toNNReal ω) (u : ℝ) := by
      have hb_sub :
          (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s)
            (bDrift s (Y₁ s.toNNReal ω) + h₁ s.toNNReal ω)) -
          (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s)
            (bDrift s (Y₂ s.toNNReal ω) + h₂ s.toNNReal ω)) =
          (∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δh s)) +
          factorizationOp b ev hev 1 0 Δb (u : ℝ) := by
        rw [← integral_sub (hsg_int Y₁ h₁ R₁ hY₁_meas_s hR₁ hh₁_int hu_mem)
          (hsg_int Y₂ h₂ R₂ hY₂_meas_s hR₂ hh₂_int hu_mem), factorizationOp_apply]
        have hfac_eq : ∫ s in Ioo 0 (u : ℝ),
            ((u : ℝ) - s) ^ ((1 : ℝ) - 1) • Real.exp (-0 * ((u : ℝ) - s)) •
              b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δb s) =
            ∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δb s) :=
          setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ by simp
        rw [hfac_eq, ← integral_add hsg_Δh_int hsg_Δb_int]
        refine setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ ?_
        rw [← map_sub, ← map_add]; congr 1; dsimp [Δb, Δh]; abel
      have hF_sub :
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y₁ s.toNNReal ω)) (u : ℝ) -
          burgersConvOp b ev hev ϑ 0 (fun s ↦ FDrift s (Y₂ s.toNNReal ω)) (u : ℝ) =
          burgersConvOp b ev hev ϑ 0 ΔF (u : ℝ) := by
        rw [burgersConvOp_apply, burgersConvOp_apply, burgersConvOp_apply,
          ← integral_sub (hF_int Y₁ R₁ hY₁_meas_s hR₁ hu_mem) (hF_int Y₂ R₂ hY₂_meas_s hR₂ hu_mem)]
        refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
        simp only [hs.2, ↓reduceDIte, ← smul_sub, ← map_sub, ΔF]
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
            Iic (min s.toNNReal (σ ω))) :=
          ((isCompact_Iic_nnreal _).image ((hY₁_cont ω).sub (hY₂_cont ω)).norm).bddAbove
        have hs_τ : s.toNNReal ≤ σ ω :=
          (Real.toNNReal_le_iff_le_coe.mpr hs.2.le).trans hu_τ
        exact le_csSup hcomp ⟨s.toNNReal, mem_Iic.mpr (le_min le_rfl hs_τ), rfl⟩
    have hterm0 : ‖∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δh s)‖ ^ p ≤
        (Real.sqrt T * δ) ^ p := by
      have h1 : ‖∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δh s)‖ ≤
          ∫ s in Ioo 0 (u : ℝ), ‖Δh s‖ :=
        (norm_integral_le_integral_norm _).trans
          (setIntegral_mono_on hsg_Δh_int.norm hΔh_norm_int measurableSet_Ioo fun s _ ↦
            ((b.spectralSemigroupOp ev hev ((u : ℝ) - s)).le_opNorm (Δh s)).trans
              (mul_le_of_le_one_left (norm_nonneg _) (b.norm_spectralSemigroupOp_le_one ev hev _)))
      have hcs := cs_integral_Ioo_sq_le_hilbert u.coe_nonneg (fun s ↦ norm_nonneg (Δh s))
        hΔh_meas.norm (hΔh_sq_int.mono_set (Ioo_subset_Ioo_right (hu_le_t.trans ht.2)))
      have h2 : (∫ s in Ioo 0 (u : ℝ), ‖Δh s‖) ^ 2 ≤ (Real.sqrt T * δ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt hT.le]
        exact hcs.trans (mul_le_mul (hu_le_t.trans ht.2) (hE_bd u hu_τ)
          (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ sq_nonneg _) hT.le)
      have h3 : ∫ s in Ioo 0 (u : ℝ), ‖Δh s‖ ≤ Real.sqrt T * δ := by
        nlinarith [setIntegral_nonneg (μ := volume) (s := Ioo 0 (u : ℝ)) measurableSet_Ioo
          (fun s _ ↦ norm_nonneg (Δh s)), mul_nonneg (Real.sqrt_nonneg T) hδ.le]
      exact Real.rpow_le_rpow (norm_nonneg _) (h1.trans h3) hp_pos.le
    have hΔb_pt : ∀ s ∈ Ioo (0 : ℝ) (u : ℝ), ‖Δb s‖ ^ p ≤ L ^ p * M_n s ω ^ p := fun s hs ↦ by
      have h1 : ‖Δb s‖ ≤ L * M_n s ω :=
        ((isGloballyLipschitzInState_iff.mp hbL).2 s hs.1 _ _).trans
          (mul_le_mul_of_nonneg_left (hnorm_diff s hs) hL)
      exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le).trans_eq
        (Real.mul_rpow hL (hM_n_nn s ω))
    have hΔF_pt : ∀ s ∈ Ioo (0 : ℝ) (u : ℝ), ‖ΔF s‖ ^ p ≤ L ^ p * M_n s ω ^ p := fun s hs ↦ by
      have h1 : ‖ΔF s‖ ≤ L * M_n s ω :=
        ((isGloballyLipschitzInState_iff.mp hFL).2 s hs.1 _ _).trans
          (mul_le_mul_of_nonneg_left (hnorm_diff s hs) hL)
      exact (Real.rpow_le_rpow (norm_nonneg _) h1 hp_pos.le).trans_eq
        (Real.mul_rpow hL (hM_n_nn s ω))
    have hΔb_lp : IntegrableOn (fun s ↦ ‖Δb s‖ ^ p) (Ioo 0 (u : ℝ)) volume :=
      ((hM_int_t.mono_set (Ioo_subset_Ioo_right hu_le_t)).const_mul (L ^ p)).mono'
        (rpow_aestronglyMeasurable hΔb_meas.norm p)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hΔb_pt s hs)
    have hΔF_lp : IntegrableOn (fun s ↦ ‖ΔF s‖ ^ p) (Ioo 0 (u : ℝ)) volume :=
      ((hM_int_t.mono_set (Ioo_subset_Ioo_right hu_le_t)).const_mul (L ^ p)).mono'
        (rpow_aestronglyMeasurable hΔF_meas.norm p)
        ((ae_restrict_mem measurableSet_Ioo).mono fun s hs ↦ by
          rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; exact hΔF_pt s hs)
    have hterm1 : ‖factorizationOp b ev hev 1 0 Δb (u : ℝ)‖ ^ p ≤
        C_drift * L ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p := by
      have h1 := norm_factorizationOp_rpow_le b hev (α := 1) (lam := 0) (p := p) (T := (u : ℝ))
        (t := (u : ℝ)) hp_gt1 ((div_lt_one hp_pos).mpr hp_gt1) le_rfl u.coe_nonneg le_rfl
        hΔb_meas hΔb_lp
      have hu_pow : (u : ℝ) ^ (p * 1 - 1) ≤ T ^ (p * 1 - 1) :=
        Real.rpow_le_rpow u.coe_nonneg (hu_le_t.trans ht.2) (by linarith)
      have hint_le : ∫ s in Ioo 0 (u : ℝ), ‖Δb s‖ ^ p ≤ L ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p := by
        calc ∫ s in Ioo 0 (u : ℝ), ‖Δb s‖ ^ p
            ≤ ∫ s in Ioo 0 (u : ℝ), L ^ p * M_n s ω ^ p :=
              setIntegral_mono_on hΔb_lp
                ((hM_int_t.mono_set (Ioo_subset_Ioo_right hu_le_t)).const_mul _)
                measurableSet_Ioo hΔb_pt
          _ = L ^ p * ∫ s in Ioo 0 (u : ℝ), M_n s ω ^ p := integral_const_mul _ _
          _ ≤ L ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p :=
              mul_le_mul_of_nonneg_left (setIntegral_mono_set hM_int_t
                (Eventually.of_forall fun s ↦ Real.rpow_nonneg (hM_n_nn s ω) p)
                (ae_subset.mpr (by
                  rw [show Ioo (0 : ℝ) (u : ℝ) \ Ioo 0 t = ∅ from
                    Set.sdiff_eq_empty.mpr (Ioo_subset_Ioo_right hu_le_t)]
                  simp))) (Real.rpow_nonneg hL p)
      have hC_nn : 0 ≤ C_drift := by dsimp [C_drift]; positivity
      have hden_pos : (0 : ℝ) < ((1 - 1) * (p / (p - 1)) + 1) ^ (p - 1) := by positivity
      calc ‖factorizationOp b ev hev 1 0 Δb (u : ℝ)‖ ^ p
          ≤ C_drift * ∫ s in Ioo 0 (u : ℝ), ‖Δb s‖ ^ p :=
            h1.trans (mul_le_mul_of_nonneg_right
              (div_le_div_of_nonneg_right hu_pow hden_pos.le)
              (setIntegral_nonneg measurableSet_Ioo fun _ _ ↦ Real.rpow_nonneg (norm_nonneg _) _))
        _ ≤ C_drift * (L ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p) :=
            mul_le_mul_of_nonneg_left hint_le hC_nn
        _ = C_drift * L ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p := by ring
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
      have hint_le : ∫ s in Ioo 0 (u : ℝ), ‖ΔF s‖ ^ p ≤ L ^ p * ∫ s in Ioo 0 t, M_n s ω ^ p := by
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
      have ht_pow : t ^ (p * η - 1) ≤ T ^ (p * η - 1) := Real.rpow_le_rpow ht.1 ht.2 hηp.le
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
        4 ^ p * (‖∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δh s)‖ ^ p +
          ‖factorizationOp b ev hev 1 0 Δb (u : ℝ)‖ ^ p +
          ‖burgersConvOp b ev hev ϑ 0 ΔF (u : ℝ)‖ ^ p +
          ‖(Real.sin (η * Real.pi) / Real.pi) •
            factorizationOp b ev hev η 0 (fun s ↦ Z_τ s.toNNReal ω) (u : ℝ)‖ ^ p) := by
      have h0 : ‖Y₁ u ω - Y₂ u ω‖ ≤
          ‖∫ s in Ioo 0 (u : ℝ), b.spectralSemigroupOp ev hev ((u : ℝ) - s) (Δh s)‖ +
          ‖factorizationOp b ev hev 1 0 Δb (u : ℝ)‖ +
          ‖burgersConvOp b ev hev ϑ 0 ΔF (u : ℝ)‖ +
          ‖(Real.sin (η * Real.pi) / Real.pi) •
            factorizationOp b ev hev η 0 (fun s ↦ Z_τ s.toNNReal ω) (u : ℝ)‖ := by
        rw [hdiff_eq]
        exact (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
          (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
      exact (Real.rpow_le_rpow (norm_nonneg _) h0 hp_pos.le).trans
        (rpow_add_four_le hp_gt1.le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _))
    have h4_nn : 0 ≤ (4 : ℝ) ^ p := Real.rpow_nonneg (by norm_num) p
    calc ‖Y₁ u ω - Y₂ u ω‖ ^ p
        ≤ 4 ^ p * ((Real.sqrt T * δ) ^ p + C_drift * L ^ p * (∫ s in Ioo 0 t, M_n s ω ^ p) +
            C_burg * L ^ p * (∫ s in Ioo 0 t, M_n s ω ^ p) +
            C_fac * (∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p)) :=
          h4.trans (mul_le_mul_of_nonneg_left
            (add_le_add (add_le_add (add_le_add hterm0 hterm1) hterm2) hterm3) h4_nn)
      _ = _ := by ring
  let B : ℝ := 4 ^ p * (Real.sqrt T * δ) ^ p +
    4 ^ p * (C_drift * L ^ p + C_burg * L ^ p) * (∫ s in Ioo 0 t, M_n s ω ^ p) +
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
    refine add_nonneg (add_nonneg
      (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (Real.rpow_nonneg (mul_nonneg (Real.sqrt_nonneg T) hδ.le) _))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _)
        (add_nonneg (mul_nonneg hC1 (Real.rpow_nonneg hL _))
          (mul_nonneg hC2 (Real.rpow_nonneg hL _))))
        (setIntegral_nonneg measurableSet_Ioo fun s _ ↦ Real.rpow_nonneg (hM_n_nn s ω) _)))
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
private lemma stopped_feedback_bdg_integral_bound {Ω : Type v} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {hev : ∀ k, 0 ≤ ev k} {L T p η C_bdg r_exp γ C_hs R_bd : ℝ}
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
    (hM_bd : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T, M_n t ω ≤ R_bd)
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
    (integrable_const (R_bd ^ p)).mono' (hM_n_prod_meas.pow_const p).aestronglyMeasurable
      ((ae_prod_fst_mem_Ioo.and (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        hM_bd)).mono fun q ⟨hq1, hq2⟩ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn q.1 q.2) p)]
        exact Real.rpow_le_rpow (hM_n_nn q.1 q.2)
          (hq2 q.1 ⟨hq1.1.le, hq1.2.le.trans ht.2⟩) hp_pos.le)
  let H_n : ℝ × Ω → ℝ := fun q ↦
    (∫ s in Ioo 0 q.1, (q.1 - s) ^ (γ - 1) * (L * M_n s q.2) ^ 2) ^ (p / 2)
  have hkern_slice : ∀ {r : ℝ} {ω : Ω}, r ∈ Icc 0 T → (∀ s ∈ Icc 0 T, M_n s ω ≤ R_bd) →
      IntegrableOn (fun s ↦ (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2) (Ioo 0 r) volume ∧
      ∫ s in Ioo 0 r, (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2 ≤ (T ^ γ / γ) * (L * R_bd) ^ 2 := by
    intro r ω hr hω
    have hsm : AEStronglyMeasurable (fun s ↦ (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2)
        (volume.restrict (Ioo 0 r)) :=
      (((measurable_const.sub measurable_id).pow_const (γ - 1)).mul
        ((measurable_const.mul (hM_n_prod_meas.comp
          (measurable_id.prodMk measurable_const))).pow_const 2)).aestronglyMeasurable
    have hint_pow : IntegrableOn (fun s ↦ (r - s) ^ (γ - 1)) (Ioo 0 r) volume := by
      simpa only [show -(1 - γ) = γ - 1 by ring] using
        (integrableOn_rpow_sub_Ioo (α := 1 - γ) (by linarith) hr.1).1
    have hdom := hint_pow.mul_const ((L * R_bd) ^ 2)
    have hpt : ∀ s ∈ Ioo 0 r,
        (r - s) ^ (γ - 1) * (L * M_n s ω) ^ 2 ≤ (r - s) ^ (γ - 1) * (L * R_bd) ^ 2 :=
      fun s hs ↦ mul_le_mul_of_nonneg_left
        (by
          have h1 : L * M_n s ω ≤ L * R_bd :=
            mul_le_mul_of_nonneg_left (hω s ⟨hs.1.le, hs.2.le.trans hr.2⟩) hL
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
    refine (integrable_const (((T ^ γ / γ) * (L * R_bd) ^ 2) ^ (p / 2))).mono'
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
      ∫ ω, ‖Z_τ r.toNNReal ω‖ ^ p ∂P ≤ (C_bdg * C_hs ^ (p / 2)) * ∫ ω, H_n (r, ω) ∂P :=
    fun r hr ↦ by
    have hrT : r ∈ Icc (0 : ℝ) T := ⟨hr.1.le, hr.2.le.trans ht.2⟩
    have hbdg := hZ_bdg r hrT
    refine hbdg.2.trans ?_
    rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ hC_bdg.le
    rw [← integral_const_mul]
    have hHr_int : Integrable (fun ω ↦ H_n (r, ω)) P :=
      (integrable_const (((T ^ γ / γ) * (L * R_bd) ^ 2) ^ (p / 2))).mono'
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
        mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _)
          (tsum_nonneg fun _ ↦ sq_nonneg _))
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
        mul_nonneg hC_hs.le
          (mul_nonneg (Real.rpow_nonneg (sub_nonneg.mpr hs.2.le) _) (sq_nonneg _))
  have hH_n_step : ∫ r in Ioo 0 t, (∫ ω, H_n (r, ω) ∂P) ≤
      (T ^ γ / γ) ^ (p / 2) * L ^ p * ∫ s in Ioo 0 t, (∫ ω, M_n s ω ^ p ∂P) := by
    rw [integral_integral_swap (f := fun r ω ↦ H_n (r, ω)) hH_n_prod_int,
      integral_integral_swap (f := fun s ω ↦ M_n s ω ^ p) hM_prod, ← integral_const_mul]
    refine integral_mono_ae hH_n_prod_int.swap.integral_prod_left
      (hM_prod.swap.integral_prod_left.const_mul _) (hM_bd.mono fun ω hω ↦ ?_)
    have hhf := integral_rpow_kernel_holder_fubini (q := p / 2) (γ := γ) (T := T) (t := t)
      (R := (L * R_bd) ^ 2) (f := fun s ↦ (L * M_n s ω) ^ 2)
      (by linarith : 1 < p / 2) hγ_pos hT ht.2 (sq_nonneg _)
      ((measurable_const.mul (hM_n_prod_meas.comp
        (measurable_id.prodMk measurable_const))).pow_const (2 : ℕ))
      (fun _ ↦ sq_nonneg _) (fun s hs ↦ by
        have h1 : L * M_n s ω ≤ L * R_bd :=
          mul_le_mul_of_nonneg_left (hω s ⟨hs.1.le, hs.2.le⟩) hL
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

/-- **Unified stopped $L^p$ difference Grönwall bound** for globally state-Lipschitz feedback
Burgers mild SPDEs. Crucially, the constant `C_gr > 0` depends only on the spectral embedding,
`ϑ`, `L`, `T`, `p` and is **independent** of the state-exit threshold `R_bd > 0`, the feedback
energy threshold `δ > 0`, and the stopping time `σ ≤ T`. -/
theorem stopped_diff_lpow_bound_of_feedback [BorelSpace H]
    (hemb : IsSpectralEmbedding b ev c η₀ ι e₀ M₀)
    {ϑ M_g L T p : ℝ} (hϑ : ϑ ∈ Ioo (0 : ℝ) 1) (hM : 0 < M_g) (hL : 0 ≤ L) (hT : 0 < T)
    (hp : max (2 / η₀) (1 / (1 - ϑ)) < p)
    {bDrift FDrift : ℝ → H → H} {σ_op : ℝ → H → (H₀ →L[ℝ] H)}
    (hb_meas : Measurable (Function.uncurry bDrift))
    (hF_meas : Measurable (Function.uncurry FDrift))
    (hσ_meas : ∀ j : ℕ, Measurable (fun q : ℝ × H ↦ σ_op q.1 q.2 (e₀ j)))
    (hb : HasLinearGrowth M_g bDrift) (hF : HasLinearGrowth M_g FDrift)
    (hbL : IsGloballyLipschitzInState L bDrift) (hFL : IsGloballyLipschitzInState L FDrift)
    (hσL : IsGloballyLipschitzInState L σ_op)
    (hsymm : ∀ t > 0, ∀ x, IsSymmetricOnBasis b e₀ (σ_op t x)) :
    ∃ C_gr : ℝ, 0 < C_gr ∧
      ∀ {Ω : Type v} [mΩ : MeasurableSpace Ω] {ℱ : Filtration ℝ≥0 mΩ} {P : Measure Ω}
        {β : ℕ → ℝ≥0 → Ω → ℝ} {h₁ h₂ : ℝ≥0 → Ω → H} {x₀ : H} {Y₁ Y₂ : ℝ≥0 → Ω → H}
        {σ : Ω → ℝ≥0} {R_bd δ : ℝ}, 0 < R_bd → 0 < δ →
        IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
          e₀ ϑ bDrift FDrift σ_op h₁ x₀ Y₁ →
        IsFeedbackBurgersMildSolution ℱ P β b ev (isSpectralEmbedding_iff.mp hemb).1.nonneg_at
          e₀ ϑ bDrift FDrift σ_op h₂ x₀ Y₂ →
        (∀ᵐ ω ∂P, AEStronglyMeasurable (fun s : ℝ ↦ h₁ s.toNNReal ω)
          (volume.restrict (Ioo 0 T)) ∧
          IntegrableOn (fun s : ℝ ↦ ‖h₁ s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume) →
        (∀ᵐ ω ∂P, AEStronglyMeasurable (fun s : ℝ ↦ h₂ s.toNNReal ω)
          (volume.restrict (Ioo 0 T)) ∧
          IntegrableOn (fun s : ℝ ↦ ‖h₂ s.toNNReal ω‖ ^ (2 : ℝ)) (Ioo 0 T) volume) →
        (∀ ω, σ ω ≤ T.toNNReal) →
        (∀ t ≤ T.toNNReal, MeasurableSet[ℱ t] {ω | σ ω ≤ t}) →
        (∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ σ ω → ‖Y₁ u ω - Y₂ u ω‖ ≤ R_bd) →
        (∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ σ ω →
          ∫ s in Ioo (0 : ℝ) (u : ℝ), ‖h₁ s.toNNReal ω - h₂ s.toNNReal ω‖ ^ 2 ≤ δ ^ 2) →
        let M : Ω → ℝ := fun ω ↦ sSup ((fun u : ℝ≥0 ↦ ‖Y₁ u ω - Y₂ u ω‖) ''
          Iic (min T.toNNReal (σ ω)))
        Integrable (fun ω ↦ M ω ^ p) P ∧ ∫ ω, M ω ^ p ∂P ≤ C_gr * δ ^ p := by
  have : TopologicalSpace.SeparableSpace H := separableSpace_of_hilbertBasis b
  have hemb' := isSpectralEmbedding_iff.mp hemb
  have hgap := hemb'.1
  have hev := hgap.nonneg_at
  have hη₀_pos : 0 < η₀ := (hasSpectralSummabilityGap_iff ev c η₀).mp hgap |>.2.1
  have hη₀_lt1 : η₀ < 1 := (hasSpectralSummabilityGap_iff ev c η₀).mp hgap |>.2.2.1
  have he₀_bd : ∀ k, ‖e₀ k‖ ≤ M₀ := hemb'.2.2.2.2
  have hp_2η : 2 / η₀ < p := lt_of_le_of_lt (le_max_left _ _) hp
  have hp_1ϑ : 1 / (1 - ϑ) < p := lt_of_le_of_lt (le_max_right _ _) hp
  have hp_gt2 : 2 < p := ((lt_div_iff₀ hη₀_pos).mpr (by nlinarith)).trans hp_2η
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
  let C_drift : ℝ := T ^ (p * 1 - 1) / (((1 - 1) * (p / (p - 1)) + 1) ^ (p - 1))
  let C_burg : ℝ := ((ϑ / Real.exp 1) ^ ϑ) ^ p *
    (T ^ (p * (1 - ϑ) - 1) / (((-ϑ) * (p / (p - 1)) + 1) ^ (p - 1)))
  let C_fac : ℝ := |Real.sin (η * Real.pi) / Real.pi| ^ p *
    (T ^ (p * η - 1) / (((η - 1) * (p / (p - 1)) + 1) ^ (p - 1)))
  let C_bdg : ℝ := hilbertBdgConst p
  have hC_bdg_pos : 0 < C_bdg := hilbertBdgConst_pos p
  let C_stoch : ℝ := C_bdg * (C_hs * (T ^ γ / γ)) ^ (p / 2) * L ^ p
  let K_gr : ℝ := 4 ^ p * (C_drift * L ^ p + C_burg * L ^ p) + 4 ^ p * C_fac * C_stoch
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
      (add_nonneg (mul_nonneg hC1 (Real.rpow_nonneg hL _))
        (mul_nonneg hC2 (Real.rpow_nonneg hL _))))
      (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC_fac_nn) hCs)
  refine ⟨4 ^ p * (Real.sqrt T) ^ p * Real.exp (K_gr * T), by positivity, ?_⟩
  intro Ω mΩ ℱ P β h₁ h₂ x₀ Y₁ Y₂ σ R_bd δ hR_pos hδ hY₁ hY₂ hh₁_int hh₂_int
    hσ_le hσ_stop hD_bd hE_bd M
  rcases isFeedbackBurgersMildSolution_iff.mp hY₁ with
    ⟨hβ, hY₁_adapt, hY₁_cont, I₁, hI₁_conv, hmild₁⟩
  rcases isFeedbackBurgersMildSolution_iff.mp hY₂ with
    ⟨_, hY₂_adapt, hY₂_cont, I₂, hI₂_conv, hmild₂⟩
  have : IsProbabilityMeasure P := hβ.isProbabilityMeasure
  have hT_coe : (T.toNNReal : ℝ) = T := Real.coe_toNNReal T hT.le
  let D : ℝ≥0 → Ω → H := fun t ω ↦ Y₁ t ω - Y₂ t ω
  have hD_adapt : StronglyAdapted ℱ D := fun t ↦ (hY₁_adapt t).sub (hY₂_adapt t)
  have hD_cont : ∀ ω, Continuous (fun t : ℝ≥0 ↦ D t ω) := fun ω ↦ (hY₁_cont ω).sub (hY₂_cont ω)
  have hσ_meas_fn : Measurable σ := by
    refine measurable_of_Iic fun r ↦ ?_
    by_cases hr : r ≤ T.toNNReal
    · exact ℱ.le r _ (hσ_stop r hr)
    · have huniv : σ ⁻¹' Iic r = Set.univ :=
        Set.eq_univ_of_forall fun ω ↦ (hσ_le ω).trans (le_of_not_ge hr)
      rw [huniv]; exact MeasurableSet.univ
  have hmild₁_ae := feedbackBurgersMild_ae_forall_Icc hemb hϑ hM hT hb_meas hF_meas hb hF
    hY₁_cont (isMildStochasticConv_iff.mp hI₁_conv).2.1 hh₁_int hmild₁
  have hmild₂_ae := feedbackBurgersMild_ae_forall_Icc hemb hϑ hM hT hb_meas hF_meas hb hF
    hY₂_cont (isMildStochasticConv_iff.mp hI₂_conv).2.1 hh₂_int hmild₂
  let D_τ : ℝ≥0 → Ω → H := fun u ω ↦ D (min u (σ ω)) ω
  have hD_τ_cont : ∀ ω, Continuous (fun u : ℝ≥0 ↦ D_τ u ω) := fun ω ↦
    (hD_cont ω).comp (continuous_id.min continuous_const)
  have hD_prog : IsStronglyProgressiveOn ℱ T.toNNReal D :=
    isStronglyProgressiveOn_of_continuousOn (fun t _ ↦ hD_adapt t)
      (fun ω ↦ (hD_cont ω).continuousOn)
  have hD_τ_meas : ∀ u : ℝ≥0, Measurable (fun ω ↦ ‖D_τ u ω‖) :=
    measurable_stopped_process_norm hD_prog hσ_le hσ_meas_fn
  let M_n : ℝ → Ω → ℝ := fun t ω ↦
    sSup ((fun u : ℝ≥0 ↦ ‖D_τ u ω‖) '' Iic (min t.toNNReal T.toNNReal))
  have hM_n_eq : ∀ t ∈ Icc (0 : ℝ) T, ∀ ω,
      M_n t ω = sSup ((fun u : ℝ≥0 ↦ ‖D u ω‖) '' Iic (min t.toNNReal (σ ω))) := fun t ht ω ↦ by
    have htT : t.toNNReal ≤ T.toNNReal :=
      Real.toNNReal_le_iff_le_coe.mpr (by rw [hT_coe]; exact ht.2)
    dsimp [M_n, D_τ]; rw [min_eq_left htT]; congr 1; ext y; constructor
    · rintro ⟨u, hu, rfl⟩; exact ⟨min u (σ ω), min_le_min_right (σ ω) hu, rfl⟩
    · rintro ⟨v, hv, rfl⟩
      have hvR : v ≤ σ ω := le_trans hv (min_le_right t.toNNReal (σ ω))
      exact ⟨v, le_trans hv (min_le_left t.toNNReal (σ ω)), by dsimp only; rw [min_eq_left hvR]⟩
  have hM_n_nn : ∀ t ω, 0 ≤ M_n t ω := fun t ω ↦
    (norm_nonneg (D_τ 0 ω)).trans (le_csSup
      (((isCompact_Iic_nnreal _).image (hD_τ_cont ω).norm).bddAbove) ⟨0, mem_Iic.mpr bot_le, rfl⟩)
  have hM_n_prod_meas : Measurable (fun q : ℝ × Ω ↦ M_n q.1 q.2) :=
    @measurable_runningSup_prod Ω H mΩ _ T hT D_τ hD_τ_meas hD_τ_cont
  have hM_n_bd_ae : ∀ᵐ ω ∂P, ∀ t ∈ Icc (0 : ℝ) T, M_n t ω ≤ R_bd :=
    hD_bd.mono fun ω hω t ht ↦ by
      rw [hM_n_eq t ht ω]
      refine csSup_le ⟨‖D 0 ω‖, 0, mem_Iic.mpr bot_le, rfl⟩ ?_
      rintro _ ⟨u, hu, rfl⟩
      exact hω u (hu.trans (min_le_right _ _))
  let Φ_τ : ℝ≥0 → Ω → (H₀ →L[ℝ] H) := fun s ω ↦
    if s ≤ σ ω then σ_op (s : ℝ) (Y₁ s ω) - σ_op (s : ℝ) (Y₂ s ω) else 0
  have hσ_prog : ∀ (Y : ℝ≥0 → Ω → H), StronglyAdapted ℱ Y → (∀ ω, Continuous (fun t ↦ Y t ω)) →
      ∀ j : ℕ, IsStronglyProgressiveOn ℱ T.toNNReal (fun s ω ↦ σ_op (s : ℝ) (Y s ω) (e₀ j)) :=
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
          fun s ω ↦ if s ≤ σ ω then
            σ_op (s : ℝ) (Y₁ s ω) (e₀ j) - σ_op (s : ℝ) (Y₂ s ω) (e₀ j) else 0 := by
        ext s ω; dsimp [Φ_τ]; split_ifs <;> simp
      rw [heq]
      exact isStronglyProgressiveOn_indicator_le_stop
        (fun u hu ↦ (hσ_prog Y₁ hY₁_adapt hY₁_cont j u hu).sub
          (hσ_prog Y₂ hY₂_adapt hY₂_cont j u hu)) hσ_stop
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
        have hcomp : BddAbove ((fun v : ℝ≥0 ↦ ‖D v ω‖) '' Iic (min r.toNNReal (σ ω))) :=
          ((isCompact_Iic_nnreal _).image (hD_cont ω).norm).bddAbove
        exact le_csSup hcomp ⟨r.toNNReal, mem_Iic.mpr (le_min le_rfl hle), rfl⟩
      · rw [norm_zero]; exact mul_nonneg hL (hM_n_nn r ω)
  have hΦ_bd : ∀ᵐ ω ∂P, ∀ s ∈ Ioc (0 : ℝ) T, ‖Φ_τ s.toNNReal ω‖ ≤ L * R_bd :=
    hD_bd.mono fun ω hω s hs ↦ by
      dsimp [Φ_τ]; split_ifs with hle
      · rw [max_eq_left hs.1.le]
        exact ((isGloballyLipschitzInState_iff.mp hσL).2 s hs.1 _ _).trans
          (mul_le_mul_of_nonneg_left (hω s.toNNReal hle) hL)
      · rw [norm_zero]; exact mul_nonneg hL hR_pos.le
  obtain ⟨Z_τ, hZ_prog, hZ_conv, hZ_s_meas, hZ_ae_int, hZ_prod_int, hZ_bdg⟩ :=
    exists_stronglyProgressive_singularMildStochasticConv_bdg hemb hp_gt2.le hβ
      ⟨hη_pos, hη_mem.2⟩ le_rfl hT hΦ_τ_prog hΦ_τ_symm (fun _ ↦ mul_nonneg hL hR_pos.le)
      (integrable_const _) hΦ_bd
  obtain ⟨I_τ, hI_τ_conv, hI_τ_fac⟩ :=
    mildConvFactorization_of_isStronglyProgressiveOn hemb hp_gt2.le hβ hη_mem le_rfl hT
      hΦ_τ_prog hΦ_τ_symm (fun _ ↦ mul_nonneg hL hR_pos.le) (integrable_const _) hΦ_bd
      hZ_prog hZ_conv
  have hI_sub_conv : IsMildStochasticConv ℱ P β b ev e₀ 0
      (fun s ω ↦ σ_op (s : ℝ) (Y₁ s ω) - σ_op (s : ℝ) (Y₂ s ω)) (fun t ω ↦ I₁ t ω - I₂ t ω) :=
    isMildStochasticConv_sub hβ hI₁_conv hI₂_conv
  have hI_eq_I_τ : ∀ᵐ ω ∂P, ∀ u : ℝ≥0, u ≤ σ ω → I₁ u ω - I₂ u ω = I_τ u ω :=
    isMildStochasticConv_ae_eq_stopped hβ hT hσ_le hσ_stop hI_sub_conv hI_τ_conv
  let g_n : ℝ → ℝ := fun t ↦ ∫ ω, M_n t ω ^ p ∂P
  have hM_t_int : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun ω ↦ M_n t ω ^ p) P := fun t ht ↦
    (integrable_const (R_bd ^ p)).mono'
      ((hM_n_prod_meas.comp
        (measurable_const.prodMk measurable_id)).pow_const p).aestronglyMeasurable
      (hM_n_bd_ae.mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn t ω) p)]
        exact Real.rpow_le_rpow (hM_n_nn t ω) (hω t ht) hp_pos.le)
  have hM_prod_all : Integrable (fun q : ℝ × Ω ↦ M_n q.1 q.2 ^ p)
      ((volume.restrict (Ioo 0 T)).prod P) :=
    (integrable_const (R_bd ^ p)).mono' (hM_n_prod_meas.pow_const p).aestronglyMeasurable
      ((ae_prod_fst_mem_Ioo.and (QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd
        hM_n_bd_ae)).mono fun q ⟨hq1, hq2⟩ ↦ by
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (hM_n_nn q.1 q.2) p)]
        exact Real.rpow_le_rpow (hM_n_nn q.1 q.2)
          (hq2 q.1 ⟨hq1.1.le, hq1.2.le⟩) hp_pos.le)
  have hgr_ineq : ∀ t ∈ Icc (0 : ℝ) T,
      g_n t ≤ 4 ^ p * (Real.sqrt T * δ) ^ p + K_gr * ∫ s in Ioo 0 t, g_n s := fun t ht ↦ by
    have hM_sub := hM_prod_all.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
    have hZ_sub := hZ_prod_int.mono_measure
      (Measure.prod_mono (Measure.restrict_mono (Ioo_subset_Ioo_right ht.2) le_rfl) le_rfl)
    have hpt_ae : ∀ᵐ ω ∂P, M_n t ω ^ p ≤
        4 ^ p * (Real.sqrt T * δ) ^ p +
        4 ^ p * (C_drift * L ^ p + C_burg * L ^ p) * (∫ s in Ioo 0 t, M_n s ω ^ p) +
        4 ^ p * C_fac * (∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p) := by
      filter_upwards [hh₁_int, hh₂_int, hmild₁_ae, hmild₂_ae, hE_bd, hI_eq_I_τ, hI_τ_fac,
        hZ_ae_int, hM_n_bd_ae] with ω h1i h2i h1 h2 hE hIe hIf hZl hMb
      exact stopped_feedback_pointwise_bound hϑ hM hL hT hp_1ϑ hp_gt2.le hη_mem hδ
        hb_meas hF_meas hb hF hbL hFL hY₁_cont hY₂_cont hM_n_eq hM_n_nn hM_n_prod_meas
        hZ_s_meas h1i h2i h1 h2 hE hIe hIf hZl hMb ht
    have hM_swap : ∫ ω, (∫ s in Ioo 0 t, M_n s ω ^ p) ∂P = ∫ s in Ioo 0 t, g_n s := by
      rw [← integral_prod_symm _ hM_sub, integral_prod _ hM_sub]
    have hM_int_w : Integrable (fun ω ↦ 4 ^ p * (C_drift * L ^ p + C_burg * L ^ p) *
        ∫ s in Ioo 0 t, M_n s ω ^ p) P := by
      simpa only [Function.comp_apply, Prod.swap_prod_mk] using
        hM_sub.swap.integral_prod_left.const_mul (4 ^ p * (C_drift * L ^ p + C_burg * L ^ p))
    have h2_int : Integrable (fun ω ↦
        4 ^ p * C_fac * ∫ s in Ioo 0 t, ‖Z_τ s.toNNReal ω‖ ^ p) P := by
      simpa only [Function.comp_apply, Prod.swap_prod_mk] using
        hZ_sub.swap.integral_prod_left.const_mul (4 ^ p * C_fac)
    have h1_int : Integrable (fun ω ↦ 4 ^ p * (Real.sqrt T * δ) ^ p +
        4 ^ p * (C_drift * L ^ p + C_burg * L ^ p) * ∫ s in Ioo 0 t, M_n s ω ^ p) P :=
      (integrable_const _).add hM_int_w
    have hstep1 := integral_mono_ae (hM_t_int t ht) (h1_int.add h2_int) hpt_ae
    dsimp only [Pi.add_apply] at hstep1
    rw [integral_add h1_int h2_int, integral_add (integrable_const _) hM_int_w, integral_const,
      smul_eq_mul, probReal_univ, one_mul, integral_const_mul, integral_const_mul, hM_swap]
      at hstep1
    have hZ_bd := stopped_feedback_bdg_integral_bound hL hT hp_gt2 hC_bdg_pos hγ_pos rfl
      hC_hs_pos he₀_bd hexp_bound hΦ_τ_symm hZ_prod_int
      (fun s hs ↦ ⟨(hZ_bdg s hs).2.1, (hZ_bdg s hs).2.2⟩) hΦ_lip hM_n_nn hM_n_prod_meas
      hM_n_bd_ae ht
    have h4C_nn : 0 ≤ 4 ^ p * C_fac := mul_nonneg (Real.rpow_nonneg (by norm_num) _) hC_fac_nn
    refine hstep1.trans ?_
    calc _ ≤ 4 ^ p * (Real.sqrt T * δ) ^ p +
          4 ^ p * (C_drift * L ^ p + C_burg * L ^ p) * (∫ s in Ioo 0 t, g_n s) +
          4 ^ p * C_fac * (C_stoch * ∫ s in Ioo 0 t, g_n s) :=
          add_le_add_right (mul_le_mul_of_nonneg_left hZ_bd h4C_nn) _
      _ = _ := by dsimp [K_gr, C_stoch]; ring
  rw [show M = M_n T from funext fun ω ↦ (hM_n_eq T ⟨hT.le, le_rfl⟩ ω).symm]
  refine ⟨hM_t_int T ⟨hT.le, le_rfl⟩, (gronwall_integrable_Ioo hT hK_gr_nn
    hM_prod_all.integral_prod_left hgr_ineq T ⟨hT.le, le_rfl⟩).trans_eq ?_⟩
  rw [Real.mul_rpow (Real.sqrt_nonneg T) hδ.le]; ring


end StoppedFeedbackStability

end PaperLib.ProbabilityTheory
