module

public import PaperLib.Dynamics.Nonautonomous.EvolutionFamily.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import PaperLib.Dynamics.Nonautonomous.ExponentialDichotomySacker.DichotomyGreenKernel
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.ODE.Gronwall

/-!
# Coppel's Roughness Theorem for Continuous-Time Exponential Dichotomies

This module proves Coppel's roughness theorem for two-sided continuous-time exponential
dichotomies on arbitrary Banach spaces using a contraction mapping argument on exponentially
weighted bounded continuous functions via bi-sided Green operators, under standard Lean axioms.

## Main declarations

- `Dynamics.PullbackDichotomySewing.coppelRoughness_smallPerturb_preservesDichot`:
  explicit small-perturbation Coppel roughness theorem yielding perturbed dichotomy projection and
  constants `K_B ≥ 1` and `α' ∈ (0, α)`.
- `Dynamics.PullbackDichotomySewing.coppelRoughness_exists_threshold_preservesDichot`:
  existential perturbation threshold corollary.
- `Dynamics.PullbackDichotomySewing.coppelRoughness_expContraction_positive_witness`,
  `Dynamics.PullbackDichotomySewing.coppelRoughness_expContraction_negative_witness`:
  compiled zero-axiom positive and negative sharpness witnesses on exponential contraction families.
-/

public section

namespace Dynamics.PullbackDichotomySewing

open Filter Function Set MeasureTheory
open scoped Topology

section CoppelRoughness

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

private noncomputable def coppelQ (K α α' δ : ℝ) : ℝ := 2 * K * α * δ / (α ^ 2 - α' ^ 2)

private noncomputable def coppelR (K α α' δ : ℝ) : ℝ :=
  2 * K ^ 2 * δ / ((α + α') * (1 - coppelQ K α α' δ))

private lemma coppel_qr_bounds {K α α' δ : ℝ} (hK : 0 < K) (hα' : 0 < α') (hα'_lt : α' < α)
    (hδ : 0 ≤ δ) (hsmall : 2 * K * (K * (α - α') + α) * δ < α ^ 2 - α' ^ 2) :
    0 ≤ coppelQ K α α' δ ∧ coppelQ K α α' δ < 1 ∧
      0 ≤ coppelR K α α' δ ∧ coppelR K α α' δ < 1 ∧ (2 * K / α) * δ < 1 := by
  have hα : 0 < α := hα'.trans hα'_lt; have hden : 0 < α ^ 2 - α' ^ 2 := by nlinarith
  have hq_nn : 0 ≤ coppelQ K α α' δ := by dsimp only [coppelQ]; positivity
  have hq_lt : coppelQ K α α' δ < 1 := by
    rw [coppelQ, div_lt_one hden]; have hpos : 0 ≤ 2 * K ^ 2 * (α - α') * δ := by positivity
    linarith [show 2 * K * (K * (α - α') + α) * δ = 2 * K ^ 2 * (α - α') * δ + 2 * K * α * δ
      by ring]
  have hr_nn : 0 ≤ coppelR K α α' δ := by
    dsimp only [coppelR]; have := sub_pos.mpr hq_lt; positivity
  have hr_lt : coppelR K α α' δ < 1 := by
    dsimp only [coppelR]; have h1q : 0 < 1 - coppelQ K α α' δ := sub_pos.mpr hq_lt
    rw [div_lt_one (mul_pos (by linarith) h1q)]; dsimp only [coppelQ]
    have hident : (α + α') * (1 - 2 * K * α * δ / (α ^ 2 - α' ^ 2)) =
        (α ^ 2 - α' ^ 2 - 2 * K * α * δ) / (α - α') := by
      have h1 : α - α' ≠ 0 := sub_ne_zero.mpr hα'_lt.ne'
      have h2 : α ^ 2 - α' ^ 2 ≠ 0 := hden.ne'
      field_simp; ring
    rw [hident, lt_div_iff₀ (sub_pos.mpr hα'_lt)]
    linarith [show 2 * K ^ 2 * δ * (α - α') + 2 * K * α * δ = 2 * K * (K * (α - α') + α) * δ
      by ring]
  have hglob : (2 * K / α) * δ < 1 := by
    rw [show (2 * K / α) * δ = 2 * K * α * δ / (α ^ 2) by field_simp,
      div_lt_one (sq_pos_of_pos hα)]
    nlinarith [sq_pos_of_pos hα', (div_lt_one hden).mp hq_lt]
  exact ⟨hq_nn, hq_lt, hr_nn, hr_lt, hglob⟩

private noncomputable def uFun (α' s : ℝ) (w : BoundedContinuousFunction ℝ X) (r : ℝ) : X :=
  Real.exp (-α' * max (r - s) 0) • w r

private lemma continuous_uFun (α' s : ℝ) (w : BoundedContinuousFunction ℝ X) :
    Continuous (uFun α' s w) :=
  (Real.continuous_exp.comp
    (continuous_const.mul ((continuous_id.sub continuous_const).max continuous_const))).smul
    w.continuous

private lemma norm_uFun_le {α' : ℝ} (hα' : 0 < α') (s : ℝ)
    (w : BoundedContinuousFunction ℝ X) (r : ℝ) : ‖uFun α' s w r‖ ≤ ‖w‖ := by
  rw [uFun, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα'.le) (le_max_right _ _)))).trans
    (w.norm_coe_le_norm r)

private lemma norm_uFun_exp_le {α' : ℝ} (hα' : 0 < α') (s : ℝ)
    (w : BoundedContinuousFunction ℝ X) (r : ℝ) :
    ‖uFun α' s w r‖ ≤ (‖w‖ * Real.exp (α' * s)) * Real.exp (-α' * r) := by
  rw [uFun, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
  have hexp : Real.exp (-α' * max (r - s) 0) ≤ Real.exp (α' * s) * Real.exp (-α' * r) := by
    rw [← Real.exp_add, Real.exp_le_exp]; nlinarith [le_max_left (r - s) 0]
  exact (mul_le_mul hexp (w.norm_coe_le_norm r) (norm_nonneg _)
    (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)).trans_eq (by ring)

private noncomputable def fwdBase {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α) {α' : ℝ} (hα'_le : α' ≤ α)
    (s : ℝ) (ξ : X) : BoundedContinuousFunction ℝ X :=
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  have hΦc : Continuous (fun t : ℝ ↦ Φ t s (P s ξ)) := by
    rw [← continuousOn_univ, ← PaperLib.Dynamics.openRay_bot]
    exact hΦ.continuousOn_apply (by simp) _
  have hcont : Continuous (fun t : ℝ ↦ Real.exp (α' * (max t s - s)) • Φ (max t s) s (P s ξ)) :=
    (Real.continuous_exp.comp
      (continuous_const.mul ((continuous_id.max continuous_const).sub continuous_const))).smul
      (hΦc.comp (continuous_id.max continuous_const))
  BoundedContinuousFunction.ofNormedAddCommGroup _ hcont (K * ‖ξ‖) fun t ↦ by
    rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have h1 := ((Φ (max t s) s).comp (P s)).le_opNorm ξ
    have h2 := hd.2.2.2.2.1 (Set.mem_univ (max t s)) (Set.mem_univ s) (le_max_right t s)
    calc Real.exp (α' * (max t s - s)) * ‖Φ (max t s) s (P s ξ)‖
        ≤ Real.exp (α' * (max t s - s)) * (K * Real.exp (-α * (max t s - s)) * ‖ξ‖) :=
          mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)))
            (Real.exp_pos _).le
      _ = K * Real.exp (-(α - α') * (max t s - s)) * ‖ξ‖ := by
          rw [show Real.exp (α' * (max t s - s)) * (K * Real.exp (-α * (max t s - s)) * ‖ξ‖) =
              K * (Real.exp (α' * (max t s - s)) * Real.exp (-α * (max t s - s))) * ‖ξ‖ by ring,
            ← Real.exp_add, show α' * (max t s - s) + -α * (max t s - s) =
              -(α - α') * (max t s - s) by ring]
      _ ≤ K * 1 * ‖ξ‖ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr
            (sub_nonneg.mpr hα'_le)) (sub_nonneg.mpr (le_max_right t s)))) hd.1.le) (norm_nonneg _)
      _ = K * ‖ξ‖ := by ring

private lemma norm_fwdBase_le {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α) {α' : ℝ} (hα'_le : α' ≤ α)
    (s : ℝ) (ξ : X) : ‖fwdBase hΦ hD hα'_le s ξ‖ ≤ K * ‖ξ‖ := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  dsimp only [fwdBase]
  exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
    (mul_nonneg hd.1.le (norm_nonneg _)) _

private noncomputable def fwdIntVec (Φ : ℝ → ℝ → X →L[ℝ] X) (P B : ℝ → X →L[ℝ] X)
    (α' s : ℝ) (w : BoundedContinuousFunction ℝ X) (t : ℝ) : X :=
  let τ := max t s; let g : ℝ → X := fun r ↦ B r (uFun α' s w r)
  Real.exp (α' * (τ - s)) • ((∫ r in s..τ, Φ τ r (P r (g r))) -
    (∫ r in Set.Ioi τ, Φ τ r ((ContinuousLinearMap.id ℝ X - P r) (g r))))

private lemma fwdIntVec_pieces {Φ : ℝ → ℝ → X →L[ℝ] X}
    {P B : ℝ → X →L[ℝ] X} {K α α' δ : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    (hB_cont : Continuous B) (hB_norm : ∀ t : ℝ, ‖B t‖ ≤ δ)
    (hα'_pos : 0 < α') (hα'_lt : α' < α) (s : ℝ) (w : BoundedContinuousFunction ℝ X) (t : ℝ) :
    let τ := max t s; let g : ℝ → X := fun r ↦ B r (uFun α' s w r)
    IntervalIntegrable (fun r ↦ Φ τ r (P r (g r))) volume s τ ∧
    IntegrableOn (fun r ↦ Φ τ r ((ContinuousLinearMap.id ℝ X - P r) (g r))) (Set.Ioi τ) ∧
    ‖fwdIntVec Φ P B α' s w t‖ ≤ coppelQ K α α' δ * ‖w‖ ∧
    ‖fwdIntVec Φ P B α' s w s‖ ≤ (K * δ / (α + α')) * ‖w‖ := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  have hK := hd.1; have hα := hd.2.1; have hδ_nn : 0 ≤ δ := (norm_nonneg (B 0)).trans (hB_norm 0)
  set τ := max t s; set g : ℝ → X := fun r ↦ B r (uFun α' s w r)
  have hg : Continuous g := hB_cont.clm_apply (continuous_uFun α' s w)
  have hge : ∀ r : ℝ, ‖g r‖ ≤ (δ * ‖w‖ * Real.exp (α' * s)) * Real.exp (-α' * r) := fun r ↦
    ((B r).le_opNorm _).trans <| (mul_le_mul (hB_norm r) (norm_uFun_exp_le hα'_pos s w r)
      (norm_nonneg _) hδ_nn).trans_eq (by ring)
  obtain ⟨hf_ioc, hf_le⟩ := norm_integral_Ioc_fwdGreenPiece_le hΦ hD hg s τ
    (by linarith) (fun r _ ↦ hge r)
  obtain ⟨hb_ioi, hb_le⟩ :=
    integrableOn_Ioi_bwdGreenPiece hΦ hD hg τ (by linarith) (fun r _ ↦ hge r)
  have hb_le_s := (integrableOn_Ioi_bwdGreenPiece hΦ hD hg s (by linarith) (fun r _ ↦ hge r)).2
  have h1 : ‖∫ r in s..τ, Φ τ r (P r (g r))‖ ≤
      K * δ * ‖w‖ * Real.exp (-α' * (τ - s)) / (α - α') := by
    rw [intervalIntegral.integral_of_le (le_max_right t s)]; refine hf_le.trans_eq ?_
    rw [show K * (δ * ‖w‖ * Real.exp (α' * s)) * Real.exp (-α' * τ) / (α + -α') =
        K * δ * ‖w‖ * (Real.exp (α' * s) * Real.exp (-α' * τ)) / (α - α') by ring,
      ← Real.exp_add, show α' * s + -α' * τ = -α' * (τ - s) by ring]
  have h2 : ‖∫ r in Set.Ioi τ, Φ τ r ((ContinuousLinearMap.id ℝ X - P r) (g r))‖ ≤
      K * δ * ‖w‖ * Real.exp (-α' * (τ - s)) / (α + α') := by
    refine (norm_integral_le_integral_norm _).trans (hb_le.trans_eq ?_)
    rw [show K * (δ * ‖w‖ * Real.exp (α' * s)) * Real.exp (-α' * τ) / (α - -α') =
        K * δ * ‖w‖ * (Real.exp (α' * s) * Real.exp (-α' * τ)) / (α + α') by ring,
      ← Real.exp_add, show α' * s + -α' * τ = -α' * (τ - s) by ring]
  refine ⟨(intervalIntegrable_iff_integrableOn_Ioc_of_le (le_max_right t s)).mpr hf_ioc, hb_ioi,
    ?_, ?_⟩
  · rw [fwdIntVec, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsum : ‖(∫ r in s..τ, Φ τ r (P r (g r))) -
        (∫ r in Set.Ioi τ, Φ τ r ((ContinuousLinearMap.id ℝ X - P r) (g r)))‖ ≤
        (coppelQ K α α' δ * ‖w‖) * Real.exp (-α' * (τ - s)) := by
      have h1' : α - α' ≠ 0 := sub_ne_zero.mpr hα'_lt.ne'; have h2' : α + α' ≠ 0 := by linarith
      have h3' : α ^ 2 - α' ^ 2 ≠ 0 := by nlinarith
      refine ((norm_sub_le _ _).trans (add_le_add h1 h2)).trans_eq ?_
      dsimp only [coppelQ]; field_simp; ring
    calc Real.exp (α' * (τ - s)) * _ ≤ Real.exp (α' * (τ - s)) *
          ((coppelQ K α α' δ * ‖w‖) * Real.exp (-α' * (τ - s))) :=
          mul_le_mul_of_nonneg_left hsum (Real.exp_pos _).le
      _ = coppelQ K α α' δ * ‖w‖ := by
          rw [mul_left_comm, ← Real.exp_add, show α' * (τ - s) + -α' * (τ - s) = 0 by ring,
            Real.exp_zero, mul_one]
  · simp only [fwdIntVec, max_self, sub_self, mul_zero, Real.exp_zero, one_smul,
      intervalIntegral.integral_same, zero_sub, norm_neg]
    refine (norm_integral_le_integral_norm _).trans (hb_le_s.trans_eq ?_)
    rw [show K * (δ * ‖w‖ * Real.exp (α' * s)) * Real.exp (-α' * s) / (α - -α') =
        (K * δ / (α + α')) * ‖w‖ * (Real.exp (α' * s) * Real.exp (-α' * s)) by ring,
      ← Real.exp_add, show α' * s + -α' * s = 0 by ring, Real.exp_zero, mul_one]

private lemma fwdIntVec_continuous [CompleteSpace X] {Φ : ℝ → ℝ → X →L[ℝ] X}
    {P B : ℝ → X →L[ℝ] X} {K α α' δ : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    (hB_cont : Continuous B) (hB_norm : ∀ t : ℝ, ‖B t‖ ≤ δ)
    (hα'_pos : 0 < α') (s : ℝ) (w : BoundedContinuousFunction ℝ X) :
    Continuous (fwdIntVec Φ P B α' s w) := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  have hδ_nn : 0 ≤ δ := (norm_nonneg (B 0)).trans (hB_norm 0)
  set g : ℝ → X := fun r ↦ B r (uFun α' s w r)
  have hg : Continuous g := hB_cont.clm_apply (continuous_uFun α' s w)
  have hg_bdd : ∀ r : ℝ, ‖g r‖ ≤ δ * ‖w‖ := fun r ↦ ((B r).le_opNorm _).trans
    (mul_le_mul (hB_norm r) (norm_uFun_le hα'_pos s w r) (norm_nonneg _) hδ_nn)
  have hC0 : ∀ r : ℝ, ‖g r‖ ≤ (δ * ‖w‖) * Real.exp ((0 : ℝ) * r) := fun r ↦ by
    simpa only [zero_mul, Real.exp_zero, mul_one] using hg_bdd r
  have hint_s :=
    (integrableOn_Iic_fwdGreenPiece hΦ hD hg s (neg_lt_zero.mpr hd.2.1) (fun r _ ↦ hC0 r)).1
  set w₀ : X := ∫ r in Set.Iic s, Φ s r (P r (g r))
  have hid : ∀ τ : ℝ, s ≤ τ → (∫ r in s..τ, Φ τ r (P r (g r))) -
      (∫ r in Set.Ioi τ, Φ τ r ((ContinuousLinearMap.id ℝ X - P r) (g r))) =
      contGreenConvolution Φ P g τ - Φ τ s w₀ := fun τ hsτ ↦ by
    have hint_τ :=
      (integrableOn_Iic_fwdGreenPiece hΦ hD hg τ (neg_lt_zero.mpr hd.2.1) (fun r _ ↦ hC0 r)).1
    have hsplit : (∫ r in Set.Iic τ, Φ τ r (P r (g r))) =
        (∫ r in Set.Iic s, Φ τ r (P r (g r))) + (∫ r in s..τ, Φ τ r (P r (g r))) := by
      rw [← Set.Iic_union_Ioc_eq_Iic hsτ, intervalIntegral.integral_of_le hsτ]
      exact setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
        (hint_τ.mono_set (Set.Iic_subset_Iic.mpr hsτ))
        (hint_τ.mono_set (Set.Ioc_subset_Iic_self (a := s) (b := τ)))
    have hcomm : Φ τ s w₀ = ∫ r in Set.Iic s, Φ τ r (P r (g r)) := by
      dsimp only [w₀]; rw [← (Φ τ s).integral_comp_comm hint_s]
      exact setIntegral_congr_fun measurableSet_Iic fun r _ ↦
        (hΦ.comp_apply (by simp) (by simp) (by simp) _).symm
    rw [contGreenConvolution_eq_sub hΦ hD hg hg_bdd τ, hsplit, hcomm]; abel
  have hcont_base : Continuous (fun τ ↦ contGreenConvolution Φ P g τ - Φ τ s w₀) :=
    (contGreenConvolution_continuous hΦ hD hg hg_bdd).sub (by
      rw [← continuousOn_univ, ← PaperLib.Dynamics.openRay_bot]
      exact hΦ.continuousOn_apply (by simp) w₀)
  have hmax : Continuous (fun t : ℝ ↦ max t s) := continuous_id.max continuous_const
  have hcont_rhs : Continuous (fun t : ℝ ↦ Real.exp (α' * (max t s - s)) •
      (contGreenConvolution Φ P g (max t s) - Φ (max t s) s w₀)) :=
    (Real.continuous_exp.comp
      ((continuous_const (y := α')).mul (hmax.sub (continuous_const (y := s))))).smul
      (hcont_base.comp hmax)
  exact hcont_rhs.congr fun t ↦ by rw [← hid (max t s) (le_max_right t s)]; rfl

private lemma mild_eq_evol_on_Icc [CompleteSpace X] {Φ Φ_B : ℝ → ℝ → X →L[ℝ] X}
    {P B : ℝ → X →L[ℝ] X} {K α δ : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    (hΦ_B : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ_B)
    (hB_cont : Continuous B) (hB_norm : ∀ t : ℝ, ‖B t‖ ≤ δ)
    (hvoc : ∀ ⦃t s : ℝ⦄, s ≤ t → ∀ v : X,
      Φ_B t s v = Φ t s v + ∫ r in s..t, Φ t r (B r (Φ_B r s v)))
    {a b : ℝ} (hab : a ≤ b) {u : ℝ → X} (hu_cont : Continuous u)
    (hu_mild : ∀ r ∈ Set.Icc a b, u r = Φ r a (u a) + ∫ x in a..r, Φ r x (B x (u x))) :
    u b = Φ_B b a (u a) := by
  have hδ_nn : 0 ≤ δ := (norm_nonneg (B 0)).trans (hB_norm 0)
  let d : ℝ → X := fun r ↦ u r - Φ_B r a (u a)
  have hΦB_cont : Continuous (fun r ↦ Φ_B r a (u a)) := by
    rw [← continuousOn_univ, ← PaperLib.Dynamics.openRay_bot]
    exact hΦ_B.continuousOn_apply (by simp) _
  have hd_cont : Continuous d := hu_cont.sub hΦB_cont
  have hBd_cont : Continuous (fun r ↦ B r (d r)) := hB_cont.clm_apply hd_cont
  obtain ⟨M, hM0, hM⟩ := exists_bound_twoSidedEvol_Icc hΦ hD a b
  have hgron : ∀ t ∈ Set.Icc a b, ‖d t‖ ≤ 0 + (M * δ) * ∫ r in a..t, ‖d r‖ := fun t ht ↦ by
    have hdt : d t = ∫ r in a..t, Φ t r (B r (d r)) := by
      dsimp only [d]; rw [hu_mild t ht, hvoc ht.1 (u a)]
      have h1 := intervalIntegrable_twoSidedEvol_apply hΦ hD (hB_cont.clm_apply hu_cont) t a t
      have h2 := intervalIntegrable_twoSidedEvol_apply hΦ hD (hB_cont.clm_apply hΦB_cont) t a t
      have heq : (fun r ↦ Φ t r (B r (d r))) =
          fun r ↦ Φ t r (B r (u r)) - Φ t r (B r (Φ_B r a (u a))) := by
        ext r; dsimp only [d]; rw [map_sub, map_sub]
      rw [heq, intervalIntegral.integral_sub h1 h2]; abel
    rw [hdt, zero_add, ← intervalIntegral.integral_const_mul]
    refine (intervalIntegral.norm_integral_le_integral_norm ht.1).trans
      (intervalIntegral.integral_mono_on ht.1
        (intervalIntegrable_twoSidedEvol_apply hΦ hD hBd_cont t a t).norm
        ((hd_cont.norm.const_mul (M * δ)).intervalIntegrable a t) fun r hr ↦ ?_)
    have hrt : r ∈ Set.Icc a b := ⟨hr.1, hr.2.trans ht.2⟩
    exact ((Φ t r).le_opNorm _).trans <|
      (mul_le_mul (hM t ht r hrt) ((B r).le_opNorm _) (norm_nonneg _) hM0).trans <|
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB_norm r) (norm_nonneg _))
          hM0).trans_eq (mul_assoc _ _ _).symm
  have hres := TauCeti.le_mul_exp_of_le_add_mul_integral hd_cont.norm.continuousOn
    (mul_nonneg hM0 hδ_nn) hgron b ⟨hab, le_rfl⟩
  rw [zero_mul] at hres; exact sub_eq_zero.mp (norm_le_zero_iff.mp hres)

private lemma coppelForwardManifold_exists [CompleteSpace X] {Φ Φ_B : ℝ → ℝ → X →L[ℝ] X}
    {P B : ℝ → X →L[ℝ] X} {K α α' δ : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    (hΦ_B : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ_B)
    (hB_cont : Continuous B) (hB_norm : ∀ t : ℝ, ‖B t‖ ≤ δ)
    (hvoc : ∀ ⦃t s : ℝ⦄, s ≤ t → ∀ v : X,
      Φ_B t s v = Φ t s v + ∫ r in s..t, Φ t r (B r (Φ_B r s v)))
    (hα'_pos : 0 < α') (hα'_lt : α' < α) (hq : coppelQ K α α' δ < 1) :
    ∃ U₀ : ℝ → X →L[ℝ] X,
      (∀ s, ‖U₀ s - P s‖ ≤ coppelR K α α' δ / 2) ∧
      (∀ s y, U₀ s (P s y) = U₀ s y ∧ U₀ s ((ContinuousLinearMap.id ℝ X - P s) y) = 0) ∧
      (∀ s t x, s ≤ t →
        ‖Φ_B t s (U₀ s x)‖ ≤ (K / (1 - coppelQ K α α' δ)) * Real.exp (-α' * (t - s)) * ‖x‖) ∧
      (∀ s t z, s ≤ t → U₀ t (Φ_B t s (U₀ s z)) = Φ_B t s (U₀ s z)) := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  have hK := hd.1; have hα := hd.2.1; have hδ := (norm_nonneg (B 0)).trans (hB_norm 0)
  have hden : 0 < α ^ 2 - α' ^ 2 := by nlinarith
  have hq_nn : 0 ≤ coppelQ K α α' δ := by dsimp only [coppelQ]; positivity
  have hidem : ∀ r y, P r (P r y) = P r y := fun r y ↦ by
    simpa only [ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] using
      DFunLike.congr_fun (hd.2.2.1 (Set.mem_univ r)).eq y
  let intOp : ℝ → BoundedContinuousFunction ℝ X → BoundedContinuousFunction ℝ X := fun s w ↦
    BoundedContinuousFunction.ofNormedAddCommGroup (fwdIntVec Φ P B α' s w)
      (fwdIntVec_continuous hΦ hD hB_cont hB_norm hα'_pos s w) (coppelQ K α α' δ * ‖w‖)
      fun t ↦ (fwdIntVec_pieces hΦ hD hB_cont hB_norm hα'_pos hα'_lt s w t).2.2.1
  have hint_add : ∀ s w₁ w₂, intOp s (w₁ + w₂) = intOp s w₁ + intOp s w₂ := fun s w₁ w₂ ↦ by
    ext t
    have p1 := fwdIntVec_pieces hΦ hD hB_cont hB_norm hα'_pos hα'_lt s w₁ t
    have p2 := fwdIntVec_pieces hΦ hD hB_cont hB_norm hα'_pos hα'_lt s w₂ t
    change fwdIntVec Φ P B α' s (w₁ + w₂) t = fwdIntVec Φ P B α' s w₁ t + fwdIntVec Φ P B α' s w₂ t
    have h1 : (fun r ↦ Φ (max t s) r (P r (B r (uFun α' s (w₁ + w₂) r)))) = fun r ↦
        Φ (max t s) r (P r (B r (uFun α' s w₁ r))) + Φ (max t s) r (P r (B r (uFun α' s w₂ r))) :=
      funext fun r ↦ by simp only [uFun, add_apply, smul_add, map_add]
    have h2 : (fun r ↦ Φ (max t s) r ((ContinuousLinearMap.id ℝ X - P r)
        (B r (uFun α' s (w₁ + w₂) r)))) = fun r ↦
        Φ (max t s) r ((ContinuousLinearMap.id ℝ X - P r) (B r (uFun α' s w₁ r))) +
        Φ (max t s) r ((ContinuousLinearMap.id ℝ X - P r) (B r (uFun α' s w₂ r))) :=
      funext fun r ↦ by simp only [uFun, add_apply, smul_add, map_add]
    dsimp only [fwdIntVec]; rw [h1, h2, intervalIntegral.integral_add p1.1 p2.1,
      integral_add p1.2.1 p2.2.1, ← smul_add]; congr 1; abel
  have hint_smul : ∀ s (c : ℝ) w, intOp s (c • w) = c • intOp s w := fun s c w ↦ by
    ext t; change fwdIntVec Φ P B α' s (c • w) t = c • fwdIntVec Φ P B α' s w t
    have h1 : ∀ r, B r (uFun α' s (c • w) r) = c • B r (uFun α' s w r) := fun r ↦ by
      simp only [uFun, smul_apply, smul_comm _ c, map_smul]
    simp only [fwdIntVec, h1, map_smul, intervalIntegral.integral_smul, integral_smul, ← smul_sub,
      smul_comm _ c]
  let op : ℝ → X → BoundedContinuousFunction ℝ X → BoundedContinuousFunction ℝ X :=
    fun s ξ w ↦ fwdBase hΦ hD hα'_lt.le s ξ + intOp s w
  have hop_contr : ∀ s ξ, ContractingWith (⟨coppelQ K α α' δ, hq_nn⟩ : NNReal) (op s ξ) :=
    fun s ξ ↦ by
      refine ⟨hq, LipschitzWith.of_dist_le_mul fun w₁ w₂ ↦ ?_⟩
      dsimp only [op]; rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub,
        show intOp s w₁ - intOp s w₂ = intOp s (w₁ - w₂) by
          rw [sub_eq_add_neg, ← neg_one_smul ℝ (intOp s w₂), ← hint_smul, ← hint_add,
            neg_one_smul, ← sub_eq_add_neg]]
      exact BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
        (mul_nonneg hq_nn (norm_nonneg _)) _
  let sol : ℝ → X → BoundedContinuousFunction ℝ X := fun s ξ ↦
    ((hop_contr s ξ).exists_fixedPoint 0 (edist_ne_top _ _)).choose
  have hsol_fp : ∀ s ξ, IsFixedPt (op s ξ) (sol s ξ) := fun s ξ ↦
    ((hop_contr s ξ).exists_fixedPoint 0 (edist_ne_top _ _)).choose_spec.1
  have hsol_norm : ∀ s ξ, ‖sol s ξ‖ ≤ (K / (1 - coppelQ K α α' δ)) * ‖ξ‖ := fun s ξ ↦ by
    have hle : ‖sol s ξ‖ ≤ K * ‖ξ‖ + coppelQ K α α' δ * ‖sol s ξ‖ := by
      conv_lhs => rw [← hsol_fp s ξ]
      exact (norm_add_le _ _).trans (add_le_add (norm_fwdBase_le hΦ hD hα'_lt.le s ξ)
        (BoundedContinuousFunction.norm_ofNormedAddCommGroup_le _
          (mul_nonneg hq_nn (norm_nonneg _)) _))
    rw [show (K / (1 - coppelQ K α α' δ)) * ‖ξ‖ = K * ‖ξ‖ / (1 - coppelQ K α α' δ) by ring,
      le_div_iff₀ (sub_pos.mpr hq)]; linarith
  have hsol_add : ∀ s ξ₁ ξ₂, sol s (ξ₁ + ξ₂) = sol s ξ₁ + sol s ξ₂ := fun s ξ₁ ξ₂ ↦ by
    refine (hop_contr s (ξ₁ + ξ₂)).fixedPoint_unique' (hsol_fp s (ξ₁ + ξ₂)) ?_
    have hb : fwdBase hΦ hD hα'_lt.le s (ξ₁ + ξ₂) =
        fwdBase hΦ hD hα'_lt.le s ξ₁ + fwdBase hΦ hD hα'_lt.le s ξ₂ := by
      ext t; simp [fwdBase, map_add, smul_add]
    change op s (ξ₁ + ξ₂) (sol s ξ₁ + sol s ξ₂) = sol s ξ₁ + sol s ξ₂; dsimp only [op]
    rw [hb, hint_add, add_add_add_comm]; exact congrArg₂ (· + ·) (hsol_fp s ξ₁) (hsol_fp s ξ₂)
  have hsol_smul : ∀ s (c : ℝ) ξ, sol s (c • ξ) = c • sol s ξ := fun s c ξ ↦ by
    refine (hop_contr s (c • ξ)).fixedPoint_unique' (hsol_fp s (c • ξ)) ?_
    have hb : fwdBase hΦ hD hα'_lt.le s (c • ξ) = c • fwdBase hΦ hD hα'_lt.le s ξ := by
      ext t; simp [fwdBase, map_smul, smul_comm _ c]
    change op s (c • ξ) (c • sol s ξ) = c • sol s ξ; dsimp only [op]
    rw [hb, hint_smul, ← smul_add]; exact congrArg (c • ·) (hsol_fp s ξ)
  let U₀ : ℝ → X →L[ℝ] X := fun s ↦ LinearMap.mkContinuous
    { toFun := fun ξ ↦ sol s ξ s
      map_add' := fun ξ₁ ξ₂ ↦ by rw [hsol_add]; rfl
      map_smul' := fun c ξ ↦ by rw [hsol_smul]; rfl }
    (K / (1 - coppelQ K α α' δ)) fun ξ ↦ ((sol s ξ).norm_coe_le_norm s).trans (hsol_norm s ξ)
  have hsol_fix_u : ∀ s ξ τ, s ≤ τ → uFun α' s (sol s ξ) τ = Φ τ s (P s ξ) +
      (∫ r in s..τ, Φ τ r (P r (B r (uFun α' s (sol s ξ) r)))) -
      (∫ r in Set.Ioi τ, Φ τ r ((ContinuousLinearMap.id ℝ X - P r)
        (B r (uFun α' s (sol s ξ) r)))) := fun s ξ τ hsτ ↦ by
    have hfτ := congrArg (fun f : BoundedContinuousFunction ℝ X ↦ f τ) (hsol_fp s ξ).symm
    rw [uFun, max_eq_left (sub_nonneg.mpr hsτ), hfτ]
    change Real.exp (-α' * (τ - s)) • (Real.exp (α' * (max τ s - s)) • Φ (max τ s) s (P s ξ) +
        fwdIntVec Φ P B α' s (sol s ξ) τ) = _
    simp only [fwdIntVec, max_eq_left hsτ, smul_add, smul_smul, ← Real.exp_add,
      show -α' * (τ - s) + α' * (τ - s) = 0 by ring, Real.exp_zero, one_smul]; abel
  have hsol_mild : ∀ s ξ t, s ≤ t → uFun α' s (sol s ξ) t =
      Φ t s (uFun α' s (sol s ξ) s) + ∫ r in s..t, Φ t r (B r (uFun α' s (sol s ξ) r)) :=
    fun s ξ t hst ↦ by
      set u := uFun α' s (sol s ξ); set g : ℝ → X := fun r ↦ B r (u r)
      have hUt := hsol_fix_u s ξ t hst; rw [intervalIntegral.integral_of_le hst] at hUt
      have hUs : uFun α' s (sol s ξ) s = P s ξ - ∫ r in Set.Ioi s,
          Φ s r ((ContinuousLinearMap.id ℝ X - P r) (g r)) := by
        simpa only [intervalIntegral.integral_same, add_zero, hΦ.id_of_mem (by simp),
          ContinuousLinearMap.id_apply] using hsol_fix_u s ξ s le_rfl
      have ps := fwdIntVec_pieces hΦ hD hB_cont hB_norm hα'_pos hα'_lt s (sol s ξ) s
      have pt := fwdIntVec_pieces hΦ hD hB_cont hB_norm hα'_pos hα'_lt s (sol s ξ) t
      simp only [max_self] at ps; simp only [max_eq_left hst] at pt
      have hcomm : Φ t s (∫ r in Set.Ioi s, Φ s r ((ContinuousLinearMap.id ℝ X - P r) (g r))) =
          ∫ r in Set.Ioi s, Φ t r ((ContinuousLinearMap.id ℝ X - P r) (g r)) := by
        rw [← (Φ t s).integral_comp_comm ps.2.1]
        exact setIntegral_congr_fun measurableSet_Ioi fun r _ ↦
          (hΦ.comp_apply (by simp) (by simp) (by simp) _).symm
      have hioi_s' : IntegrableOn (fun r ↦ Φ t r ((ContinuousLinearMap.id ℝ X - P r) (g r)))
          (Set.Ioi s) := IntegrableOn.congr_fun ((Φ t s).integrable_comp ps.2.1)
        (fun r _ ↦ (hΦ.comp_apply (by simp) (by simp) (by simp) _).symm) measurableSet_Ioi
      have hIoc_bwd := hioi_s'.mono_set (Set.Ioc_subset_Ioi_self (a := t) (b := s))
      have hsplit : (∫ r in Set.Ioi s, Φ t r ((ContinuousLinearMap.id ℝ X - P r) (g r))) =
          (∫ r in Set.Ioc s t, Φ t r ((ContinuousLinearMap.id ℝ X - P r) (g r))) +
            (∫ r in Set.Ioi t, Φ t r ((ContinuousLinearMap.id ℝ X - P r) (g r))) := by
        rw [← Set.Ioc_union_Ioi_eq_Ioi hst]
        exact setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hIoc_bwd pt.2.1
      have hIoc_fwd := (intervalIntegrable_iff_integrableOn_Ioc_of_le hst).mp pt.1
      have hadd_Ioc : (∫ r in s..t, Φ t r (g r)) = (∫ r in Set.Ioc s t, Φ t r (P r (g r))) +
          (∫ r in Set.Ioc s t, Φ t r ((ContinuousLinearMap.id ℝ X - P r) (g r))) := by
        rw [intervalIntegral.integral_of_le hst, ← integral_add hIoc_fwd hIoc_bwd]
        exact setIntegral_congr_fun measurableSet_Ioc fun r _ ↦ by
          rw [← map_add]; congr 1; dsimp only [g, u]
          simp only [sub_apply, ContinuousLinearMap.id_apply, add_sub_cancel]
      dsimp only [u] at hUt hUs hadd_Ioc ⊢; rw [hUt, hUs, map_sub, hcomm, hsplit, hadd_Ioc]; abel
  have hevol_eq : ∀ s t x, s ≤ t → Φ_B t s (U₀ s x) = Real.exp (-α' * (t - s)) • sol s x t :=
    fun s t x hst ↦ by
      have hu : uFun α' s (sol s x) s = U₀ s x := by simp [uFun, U₀]
      have heq := mild_eq_evol_on_Icc hΦ hD hΦ_B hB_cont hB_norm hvoc hst
        (continuous_uFun α' s (sol s x)) fun r hr ↦ hsol_mild s x r hr.1
      rw [hu] at heq; rw [← heq, uFun, max_eq_left (sub_nonneg.mpr hst)]
  refine ⟨U₀, fun s ↦ ?_, fun s y ↦ ?_, fun s t x hst ↦ ?_, fun s t z hst ↦ ?_⟩
  · have hr_nn : 0 ≤ coppelR K α α' δ / 2 := by
      have := sub_pos.mpr hq; dsimp only [coppelR]; positivity
    refine ContinuousLinearMap.opNorm_le_bound _ hr_nn fun ξ ↦ ?_
    have hfix := congrArg (fun f : BoundedContinuousFunction ℝ X ↦ f s) (hsol_fp s ξ).symm
    have hbase : fwdBase hΦ hD hα'_lt.le s ξ s = P s ξ := by
      change Real.exp (α' * (max s s - s)) • Φ (max s s) s (P s ξ) = P s ξ
      simp [hΦ.id_of_mem (by simp)]
    rw [sub_apply]; change ‖sol s ξ s - P s ξ‖ ≤ _
    rw [hfix, add_apply, hbase, add_sub_cancel_left]
    have hint := (fwdIntVec_pieces hΦ hD hB_cont hB_norm hα'_pos hα'_lt s (sol s ξ) s).2.2.2
    refine hint.trans ((mul_le_mul_of_nonneg_left (hsol_norm s ξ) (by positivity)).trans_eq ?_)
    have hne1 : α + α' ≠ 0 := by linarith
    have hne2 : 1 - coppelQ K α α' δ ≠ 0 := (sub_pos.mpr hq).ne'
    dsimp only [coppelR]; field_simp
  · have h1 : fwdBase hΦ hD hα'_lt.le s (P s y) = fwdBase hΦ hD hα'_lt.le s y := by
      ext t; change Real.exp _ • Φ _ s (P s (P s y)) = Real.exp _ • Φ _ s (P s y); rw [hidem]
    have h2 : fwdBase hΦ hD hα'_lt.le s ((ContinuousLinearMap.id ℝ X - P s) y) = 0 := by
      ext t; change Real.exp _ • Φ _ s (P s ((ContinuousLinearMap.id ℝ X - P s) y)) = 0
      simp [sub_apply, hidem]
    have hfp1 : sol s (P s y) = sol s y :=
      (hop_contr s (P s y)).fixedPoint_unique' (hsol_fp s (P s y)) (by
        change fwdBase hΦ hD hα'_lt.le s (P s y) + intOp s (sol s y) = sol s y
        rw [h1]; exact hsol_fp s y)
    have hfp0 : sol s ((ContinuousLinearMap.id ℝ X - P s) y) = 0 :=
      (hop_contr s _).fixedPoint_unique' (hsol_fp s _) (by
        change fwdBase hΦ hD hα'_lt.le s _ + intOp s 0 = 0
        rw [h2, zero_add]; ext t; simp [intOp, fwdIntVec, uFun])
    exact ⟨congrArg (fun f : BoundedContinuousFunction ℝ X ↦ f s) hfp1,
      congrArg (fun f : BoundedContinuousFunction ℝ X ↦ f s) hfp0⟩
  · rw [hevol_eq s t x hst, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact (mul_le_mul_of_nonneg_left (((sol s x).norm_coe_le_norm t).trans (hsol_norm s x))
      (Real.exp_pos _).le).trans_eq (by ring)
  · set ws := sol s z; set us := uFun α' s ws; set ξt := Φ_B t s (U₀ s z)
    have hξt_eq : ξt = us t := by
      dsimp only [ξt, us]; rw [hevol_eq s t z hst, uFun, max_eq_left (sub_nonneg.mpr hst)]
    have hcont_yt : Continuous (fun x : ℝ ↦ Real.exp (-α' * (t - s)) • ws (max x t)) :=
      continuous_const.smul (ws.continuous.comp (continuous_id.max continuous_const))
    let yt : BoundedContinuousFunction ℝ X := BoundedContinuousFunction.ofNormedAddCommGroup _
      hcont_yt (Real.exp (-α' * (t - s)) * ‖ws‖) fun x ↦ by
        rw [norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_mul_of_nonneg_left (ws.norm_coe_le_norm _) (Real.exp_pos _).le
    have h_ut_eq_us : ∀ r, t ≤ r → uFun α' t yt r = us r := fun r htr ↦ by
      rw [uFun, max_eq_left (sub_nonneg.mpr htr)]
      change Real.exp (-α' * (r - t)) • (Real.exp (-α' * (t - s)) • ws (max r t)) = us r
      dsimp only [us]; rw [max_eq_left htr, smul_smul, ← Real.exp_add,
        show -α' * (r - t) + -α' * (t - s) = -α' * (r - s) by ring,
        uFun, max_eq_left (sub_nonneg.mpr (hst.trans htr))]
    have hPt_ξ : P t ξt = Φ t s (P s z) + ∫ r in s..t, Φ t r (P r (B r (us r))) := by
      have pt := fwdIntVec_pieces hΦ hD hB_cont hB_norm hα'_pos hα'_lt s ws t
      simp only [max_eq_left hst] at pt
      have hP_fwd : P t (∫ r in s..t, Φ t r (P r (B r (us r)))) =
          ∫ r in s..t, Φ t r (P r (B r (us r))) := by
        rw [← (P t).intervalIntegral_comp_comm pt.1]
        exact intervalIntegral.integral_congr fun r _ ↦ by
          rw [← ContinuousLinearMap.comp_apply, isTwoSidedEvolutionFamily_comm_proj hΦ hD t r,
            ContinuousLinearMap.comp_apply, hidem]
      have hP_bwd : P t (∫ r in Set.Ioi t, Φ t r ((ContinuousLinearMap.id ℝ X - P r)
          (B r (us r)))) = 0 := by
        rw [← (P t).integral_comp_comm pt.2.1]
        exact (setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
          rw [← ContinuousLinearMap.comp_apply, isTwoSidedEvolutionFamily_comm_proj hΦ hD t r,
            ContinuousLinearMap.comp_apply, sub_apply, ContinuousLinearMap.id_apply, map_sub,
            hidem, sub_self, map_zero]).trans (by simp)
      have hP_base : P t (Φ t s (P s z)) = Φ t s (P s z) := by
        rw [← ContinuousLinearMap.comp_apply, isTwoSidedEvolutionFamily_comm_proj hΦ hD t s,
          ContinuousLinearMap.comp_apply, hidem]
      dsimp only [us] at hP_fwd hP_bwd ⊢; rw [hξt_eq]; dsimp only [us]
      rw [hsol_fix_u s z t hst, map_sub, map_add, hP_base, hP_fwd, hP_bwd, sub_zero]
    have hfp_yt : IsFixedPt (op t ξt) yt := by
      ext x; set τ := max x t; have htτ : t ≤ τ := le_max_right x t
      change Real.exp (α' * (τ - t)) • Φ τ t (P t ξt) + fwdIntVec Φ P B α' t yt x = yt x
      have ps_t := fwdIntVec_pieces hΦ hD hB_cont hB_norm hα'_pos hα'_lt s ws t
      have ps_τ := fwdIntVec_pieces hΦ hD hB_cont hB_norm hα'_pos hα'_lt s ws τ
      simp only [max_eq_left hst] at ps_t; simp only [max_eq_left (hst.trans htτ)] at ps_τ
      have hsplit_fwd : Φ τ t (∫ r in s..t, Φ t r (P r (B r (us r)))) +
          (∫ r in t..τ, Φ τ r (P r (B r (uFun α' t yt r)))) =
          ∫ r in s..τ, Φ τ r (P r (B r (us r))) := by
        have hi1 := ps_τ.1.mono_set (by
          rw [uIcc_of_le hst, uIcc_of_le (hst.trans htτ)]; exact Set.Icc_subset_Icc_right htτ)
        have hi2 := ps_τ.1.mono_set (by
          rw [uIcc_of_le htτ, uIcc_of_le (hst.trans htτ)]; exact Set.Icc_subset_Icc_left hst)
        have hcomm1 : Φ τ t (∫ r in s..t, Φ t r (P r (B r (us r)))) =
            ∫ r in s..t, Φ τ r (P r (B r (us r))) := by
          rw [← (Φ τ t).intervalIntegral_comp_comm ps_t.1]
          exact intervalIntegral.integral_congr fun r _ ↦
            (hΦ.comp_apply (by simp) (by simp) (by simp) _).symm
        have heq_tτ : (∫ r in t..τ, Φ τ r (P r (B r (uFun α' t yt r)))) =
            ∫ r in t..τ, Φ τ r (P r (B r (us r))) :=
          intervalIntegral.integral_congr fun r hr ↦ by
            rw [uIcc_of_le htτ] at hr; rw [h_ut_eq_us r hr.1]
        rw [hcomm1, heq_tτ, intervalIntegral.integral_add_adjacent_intervals hi1 hi2]
      have heq_bwd : (∫ r in Set.Ioi τ, Φ τ r ((ContinuousLinearMap.id ℝ X - P r)
          (B r (uFun α' t yt r)))) =
          ∫ r in Set.Ioi τ, Φ τ r ((ContinuousLinearMap.id ℝ X - P r) (B r (us r))) :=
        setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
          rw [h_ut_eq_us r (htτ.trans (Set.mem_Ioi.mp hr).le)]
      have hτ_eq : Φ τ t (P t ξt) + ((∫ r in t..τ, Φ τ r (P r (B r (uFun α' t yt r)))) -
          ∫ r in Set.Ioi τ, Φ τ r ((ContinuousLinearMap.id ℝ X - P r) (B r (uFun α' t yt r)))) =
          us τ := by
        rw [← add_sub_assoc, hPt_ξ, map_add, ← hΦ.comp_apply (s := t) (by simp) (by simp) (by simp),
          add_assoc, hsplit_fwd, heq_bwd]
        exact (hsol_fix_u s z τ (hst.trans htτ)).symm
      change Real.exp (α' * (τ - t)) • Φ τ t (P t ξt) + Real.exp (α' * (τ - t)) •
          ((∫ r in t..τ, Φ τ r (P r (B r (uFun α' t yt r)))) - (∫ r in Set.Ioi τ,
            Φ τ r ((ContinuousLinearMap.id ℝ X - P r) (B r (uFun α' t yt r))))) = _
      rw [← smul_add, hτ_eq]; dsimp only [us]
      rw [uFun, max_eq_left (sub_nonneg.mpr (hst.trans htτ)), smul_smul, ← Real.exp_add,
        show α' * (τ - t) + -α' * (τ - s) = -α' * (t - s) by ring]; rfl
    have hval := congrArg (fun f : BoundedContinuousFunction ℝ X ↦ f t)
      ((hop_contr t ξt).fixedPoint_unique' (hsol_fp t ξt) hfp_yt)
    change U₀ t ξt = yt t at hval
    rw [hval]; change Real.exp (-α' * (t - s)) • ws (max t t) = ξt
    dsimp only [us] at hξt_eq; rw [max_self, hξt_eq, uFun, max_eq_left (sub_nonneg.mpr hst)]

private def revEvol (Φ : ℝ → ℝ → X →L[ℝ] X) (t s : ℝ) : X →L[ℝ] X := Φ (-t) (-s)

private def revProj (P : ℝ → X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X := ContinuousLinearMap.id ℝ X - P (-t)

private def revPert (B : ℝ → X →L[ℝ] X) (t : ℝ) : X →L[ℝ] X := -B (-t)

private lemma isTwoSidedEvolutionFamily_rev {Φ : ℝ → ℝ → X →L[ℝ] X}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ) :
    PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ (revEvol Φ) := by
  rw [PaperLib.Dynamics.isTwoSidedEvolutionFamily_iff, PaperLib.Dynamics.isEvolutionFamily_iff]
  refine ⟨⟨fun t _ ↦ hΦ.id_of_mem (by simp), fun t s r _ _ _ ↦
      hΦ.comp (by simp) (by simp) (by simp), fun s _ v ↦ ?_⟩,
    fun t s r _ _ _ ↦ hΦ.comp (by simp) (by simp) (by simp)⟩
  have hcont : Continuous (fun t : ℝ ↦ Φ t (-s) v) := by
    rw [← continuousOn_univ, ← PaperLib.Dynamics.openRay_bot]
    exact hΦ.continuousOn_apply (by simp) v
  exact (hcont.comp continuous_neg).continuousOn

private lemma hasExpDichotomyWith_rev {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α) :
    PaperLib.Dynamics.HasExpDichotomyWith (revEvol Φ) Set.univ (revProj P) K α := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  refine ((isTwoSidedEvolutionFamily_rev hΦ).hasExpDichotomyWith_iff (by simp)).mpr
    ⟨hd.1, hd.2.1, fun t _ ↦ (hd.2.2.1 (Set.mem_univ (-t))).one_sub,
      fun t s _ _ _ ↦ isTwoSidedEvolutionFamily_comm_one_sub_proj hΦ hD (-t) (-s),
      fun t s _ _ hst ↦ ?_, fun t s _ _ hts ↦ ?_⟩
  · simpa only [revEvol, revProj, ← ContinuousLinearMap.one_def, show -s - -t = t - s by ring] using
      hd.2.2.2.2.2 (Set.mem_univ (-t)) (Set.mem_univ (-s)) (neg_le_neg hst)
  · have hsub : 1 - revProj P s = P (-s) := by ext x; simp [revProj, sub_apply]
    rw [hsub]
    simpa only [revEvol, show -t - -s = s - t by ring] using
      hd.2.2.2.2.1 (Set.mem_univ (-t)) (Set.mem_univ (-s)) (neg_le_neg hts)

private lemma voc_rev [CompleteSpace X] {Φ Φ_B : ℝ → ℝ → X →L[ℝ] X} {P B : ℝ → X →L[ℝ] X}
    {K α : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    (hΦ_B : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ_B) (hB_cont : Continuous B)
    (hvoc : ∀ ⦃t s : ℝ⦄, s ≤ t → ∀ v : X,
      Φ_B t s v = Φ t s v + ∫ r in s..t, Φ t r (B r (Φ_B r s v))) :
    ∀ ⦃t s : ℝ⦄, s ≤ t → ∀ v : X,
      revEvol Φ_B t s v = revEvol Φ t s v +
        ∫ r in s..t, revEvol Φ t r (revPert B r (revEvol Φ_B r s v)) := by
  intro t s hst v
  have h1 := hvoc (neg_le_neg hst) (Φ_B (-t) (-s) v)
  rw [hΦ_B.comp_inv_apply (by simp) (by simp)] at h1
  have hΦB_cont : Continuous (fun u : ℝ ↦ Φ_B u (-s) v) := by
    rw [← continuousOn_univ, ← PaperLib.Dynamics.openRay_bot]
    exact hΦ_B.continuousOn_apply (by simp) v
  have hi : IntervalIntegrable
      (fun r ↦ Φ (-s) r (B r (Φ_B r (-t) (Φ_B (-t) (-s) v)))) volume (-t) (-s) := by
    simpa only [← hΦ_B.comp_apply (by simp) (by simp) (by simp)] using
      intervalIntegrable_twoSidedEvol_apply hΦ hD (hB_cont.clm_apply hΦB_cont) (-s) (-t) (-s)
  have h2 := congrArg (Φ (-t) (-s)) h1
  rw [map_add, hΦ.comp_inv_apply (by simp) (by simp),
    ← (Φ (-t) (-s)).intervalIntegral_comp_comm hi] at h2
  have hint : (∫ u in (-t)..(-s), Φ (-t) (-s) (Φ (-s) u (B u (Φ_B u (-t) (Φ_B (-t) (-s) v))))) =
      -∫ r in s..t, revEvol Φ t r (revPert B r (revEvol Φ_B r s v)) := by
    have heq : (fun u : ℝ ↦ Φ (-t) (-s) (Φ (-s) u (B u (Φ_B u (-t) (Φ_B (-t) (-s) v))))) =
        fun u : ℝ ↦ Φ (-t) u (B u (Φ_B u (-s) v)) := by
      ext u; rw [← hΦ.comp_apply (by simp) (by simp) (by simp),
        ← hΦ_B.comp_apply (by simp) (by simp) (by simp)]
    rw [heq, ← intervalIntegral.integral_comp_neg (f := fun u ↦ Φ (-t) u (B u (Φ_B u (-s) v))),
      ← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun r _ ↦ by simp [revEvol, revPert, map_neg]
  rw [hint] at h2; change revEvol Φ t s v = revEvol Φ_B t s v + _ at h2; rw [h2]; abel

private lemma bounded_homog_eq_zero [CompleteSpace X] {Φ : ℝ → ℝ → X →L[ℝ] X}
    {P B : ℝ → X →L[ℝ] X} {K α δ : ℝ} (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    (hB_cont : Continuous B) (hB_norm : ∀ t : ℝ, ‖B t‖ ≤ δ)
    (hglob : (2 * K / α) * δ < 1) {y : ℝ → X} (hy_cont : Continuous y)
    (hy_bdd : ∃ B₀ : ℝ, ∀ t : ℝ, ‖y t‖ ≤ B₀)
    (hy_voc : ∀ ⦃t s : ℝ⦄, s ≤ t → y t = Φ t s (y s) + ∫ r in s..t, Φ t r (B r (y r))) :
    ∀ t : ℝ, y t = 0 := by
  have hδ := (norm_nonneg (B 0)).trans (hB_norm 0); obtain ⟨B₀, hB₀⟩ := hy_bdd
  let M : ℝ := sSup (Set.range fun t : ℝ ↦ ‖y t‖)
  have hbdd : BddAbove (Set.range fun t : ℝ ↦ ‖y t‖) := ⟨B₀, Set.forall_mem_range.mpr hB₀⟩
  have hM_nn : 0 ≤ M := (norm_nonneg (y 0)).trans (le_csSup hbdd ⟨0, rfl⟩)
  have hyM : ∀ t, ‖y t‖ ≤ M := fun t ↦ le_csSup hbdd ⟨t, rfl⟩
  have hg : Continuous (fun r ↦ B r (y r)) := hB_cont.clm_apply hy_cont
  have hg_bd : ∀ r, ‖B r (y r)‖ ≤ δ * M := fun r ↦
    ((B r).le_opNorm _).trans (mul_le_mul (hB_norm r) (hyM r) (norm_nonneg _) hδ)
  have heq := eq_contGreenConvolution_of_bounded hΦ hD hg hg_bd ⟨B₀, hB₀⟩ hy_voc
  have hle : ∀ t, ‖y t‖ ≤ (2 * K / α) * (δ * M) := fun t ↦ by
    rw [heq]; exact contGreenConvolution_norm_le hΦ hD hg hg_bd t
  have hM_le : M ≤ ((2 * K / α) * δ) * M :=
    (csSup_le (Set.range_nonempty _) (Set.forall_mem_range.mpr hle)).trans_eq (by ring)
  exact fun t ↦ norm_le_zero_iff.mp ((hyM t).trans_eq (le_antisymm (by nlinarith) hM_nn))

/-- **Coppel Roughness Theorem**: small bounded continuous operator perturbations preserve
two-sided continuous-time exponential dichotomies on any Banach space with explicit perturbed
constants `K_B ≥ 1` and `α' ∈ (0, α)`. -/
theorem coppelRoughness_smallPerturb_preservesDichot [CompleteSpace X]
    {Φ Φ_B : ℝ → ℝ → X →L[ℝ] X} {P B : ℝ → X →L[ℝ] X} {K α α' δ : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    (hΦ_B : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ_B)
    (hB_cont : Continuous B) (hB_norm : ∀ t : ℝ, ‖B t‖ ≤ δ)
    (hvoc : ∀ ⦃t s : ℝ⦄, s ≤ t → ∀ v : X,
      Φ_B t s v = Φ t s v + ∫ r in s..t, Φ t r (B r (Φ_B r s v)))
    (hα'_pos : 0 < α') (hα'_lt : α' < α)
    (hsmall : 2 * K * (K * (α - α') + α) * δ < α ^ 2 - α' ^ 2) :
    ∃ K_B P_B, 1 ≤ K_B ∧ PaperLib.Dynamics.HasExpDichotomyWith Φ_B Set.univ P_B K_B α' ∧
      PaperLib.Dynamics.HasExpDichotomy Φ_B Set.univ := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  have hδ : 0 ≤ δ := (norm_nonneg (B 0)).trans (hB_norm 0)
  obtain ⟨hq_nn, hq_lt, hr_nn, hr_lt, hglob⟩ := coppel_qr_bounds hd.1 hα'_pos hα'_lt hδ hsmall
  obtain ⟨U₀, hU_sub, hU_proj, hU_decay, hU_inv⟩ :=
    coppelForwardManifold_exists hΦ hD hΦ_B hB_cont hB_norm hvoc hα'_pos hα'_lt hq_lt
  obtain ⟨U₀r, hUr_sub, hUr_proj, hUr_decay, hUr_inv⟩ := coppelForwardManifold_exists
    (isTwoSidedEvolutionFamily_rev hΦ) (hasExpDichotomyWith_rev hΦ hD)
    (isTwoSidedEvolutionFamily_rev hΦ_B) (B := revPert B) (hB_cont.comp continuous_neg).neg
    (fun t ↦ by dsimp only [revPert]; rw [norm_neg]; exact hB_norm (-t))
    (voc_rev hΦ hD hΦ_B hB_cont hvoc) hα'_pos hα'_lt hq_lt
  let V₀ : ℝ → X →L[ℝ] X := fun s ↦ U₀r (-s)
  have hV_sub : ∀ s, ‖V₀ s - (ContinuousLinearMap.id ℝ X - P s)‖ ≤ coppelR K α α' δ / 2 :=
    fun s ↦ by simpa only [revProj, neg_neg] using hUr_sub (-s)
  have hV_proj : ∀ s y, V₀ s ((ContinuousLinearMap.id ℝ X - P s) y) = V₀ s y ∧ V₀ s (P s y) = 0 :=
    fun s y ↦ by
      have hp := hUr_proj (-s) y
      have h0 : revProj P (-s) y = (ContinuousLinearMap.id ℝ X - P s) y := by simp [revProj]
      have h1 : (ContinuousLinearMap.id ℝ X - revProj P (-s)) y = P s y := by simp [revProj]
      rw [h0, h1] at hp; exact hp
  have hV_decay : ∀ t s x, t ≤ s →
      ‖Φ_B t s (V₀ s x)‖ ≤ (K / (1 - coppelQ K α α' δ)) * Real.exp (-α' * (s - t)) * ‖x‖ :=
    fun t s x hts ↦ by
      simpa only [revEvol, neg_neg, show -t - -s = s - t by ring] using
        hUr_decay (-s) (-t) x (neg_le_neg hts)
  have hV_inv : ∀ s t w, s ≤ t → V₀ s (Φ_B s t (V₀ t w)) = Φ_B s t (V₀ t w) := fun s t w hst ↦ by
    simpa only [V₀, revEvol, neg_neg] using hUr_inv (-t) (-s) w (neg_le_neg hst)
  let J : ℝ → X →L[ℝ] X := fun s ↦ U₀ s + V₀ s
  have hJ_sub : ∀ s : ℝ, ‖1 - J s‖ ≤ coppelR K α α' δ := fun s ↦ by
    have h1 : (1 : X →L[ℝ] X) - J s =
        (P s - U₀ s) + ((ContinuousLinearMap.id ℝ X - P s) - V₀ s) := by ext x; simp [J]; abel
    calc ‖1 - J s‖ ≤ ‖P s - U₀ s‖ + ‖(ContinuousLinearMap.id ℝ X - P s) - V₀ s‖ := by
          rw [h1]; exact norm_add_le _ _
      _ = ‖U₀ s - P s‖ + ‖V₀ s - (ContinuousLinearMap.id ℝ X - P s)‖ := by
          rw [norm_sub_rev, norm_sub_rev (ContinuousLinearMap.id ℝ X - P s)]
      _ ≤ coppelR K α α' δ / 2 + coppelR K α α' δ / 2 := add_le_add (hU_sub s) (hV_sub s)
      _ = coppelR K α α' δ := by ring
  have hJ_unit : ∀ s : ℝ, IsUnit (J s) := fun s ↦ by
    simpa only [sub_sub_cancel] using isUnit_one_sub_of_norm_lt_one ((hJ_sub s).trans_lt hr_lt)
  let Jinv : ℝ → X →L[ℝ] X := fun s ↦ ((hJ_unit s).unit⁻¹ : (X →L[ℝ] X)ˣ)
  have hJ_mul : ∀ s : ℝ, (J s).comp (Jinv s) = ContinuousLinearMap.id ℝ X ∧
      (Jinv s).comp (J s) = ContinuousLinearMap.id ℝ X := fun s ↦ by
    refine ⟨?_, ?_⟩
    · change J s * Jinv s = 1; rw [← (hJ_unit s).unit_spec]; exact Units.mul_inv _
    · change Jinv s * J s = 1; rw [← (hJ_unit s).unit_spec]; exact Units.inv_mul _
  have hJinv_norm : ∀ s : ℝ, ‖Jinv s‖ ≤ (1 - coppelR K α α' δ)⁻¹ := fun s ↦ by
    have hinv_eq : Jinv s = 1 + (1 - J s) * Jinv s := by
      calc Jinv s = 1 * Jinv s := (one_mul _).symm
        _ = J s * Jinv s + (1 - J s) * Jinv s := by rw [← add_mul, add_sub_cancel]
        _ = 1 + (1 - J s) * Jinv s := by rw [show J s * Jinv s = 1 from (hJ_mul s).1]
    have hle : ‖Jinv s‖ ≤ 1 + coppelR K α α' δ * ‖Jinv s‖ := by
      conv_lhs => rw [hinv_eq]
      exact (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hJ_sub s) (norm_nonneg _))))
    rw [inv_eq_one_div, le_div_iff₀ (sub_pos.mpr hr_lt)]; linarith
  let P_B : ℝ → X →L[ℝ] X := fun s ↦ (U₀ s).comp (Jinv s)
  have hJU : ∀ s y, J s (P s y) = U₀ s y := fun s y ↦ by
    change U₀ s (P s y) + V₀ s (P s y) = _; rw [(hU_proj s y).1, (hV_proj s y).2, add_zero]
  have hPU : ∀ s y, P_B s (U₀ s y) = U₀ s y := fun s y ↦ by
    calc P_B s (U₀ s y) = U₀ s (Jinv s (U₀ s y)) := rfl
      _ = U₀ s (Jinv s (J s (P s y))) := by rw [← hJU s y]
      _ = U₀ s ((Jinv s).comp (J s) (P s y)) := rfl
      _ = U₀ s (P s y) := by rw [(hJ_mul s).2, ContinuousLinearMap.id_apply]
      _ = U₀ s y := (hU_proj s y).1
  have hQB_eq : ∀ s x, (1 - P_B s) x = V₀ s (Jinv s x) := fun s x ↦ by
    have hx : x = J s (Jinv s x) := by
      simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] using
        (DFunLike.congr_fun (hJ_mul s).1 x).symm
    change x - U₀ s (Jinv s x) = V₀ s (Jinv s x)
    nth_rw 1 [hx]; change (U₀ s (Jinv s x) + V₀ s (Jinv s x)) - U₀ s (Jinv s x) = _; abel
  have hcomm_B : ∀ ⦃t s : ℝ⦄, t ∈ Set.univ → s ∈ Set.univ → s ≤ t →
      (P_B t).comp (Φ_B t s) = (Φ_B t s).comp (P_B s) := fun t s _ _ hst ↦ by
    ext x; simp only [ContinuousLinearMap.comp_apply]
    have hsplit : x = P_B s x + (1 - P_B s) x := by simp
    have h1 : P_B t (Φ_B t s (P_B s x)) = Φ_B t s (P_B s x) := by
      change P_B t (Φ_B t s (U₀ s (Jinv s x))) = Φ_B t s (U₀ s (Jinv s x))
      rw [← hU_inv s t (Jinv s x) hst]; exact hPU t _
    have h2 : P_B t (Φ_B t s ((1 - P_B s) x)) = 0 := by
      rw [hQB_eq s x]; set yv := Φ_B t s (V₀ s (Jinv s x))
      set ut := P_B t yv; set vt := (1 - P_B t) yv
      let y : ℝ → X := fun r ↦ Φ_B r t ut
      have hy_cont : Continuous y := by
        rw [← continuousOn_univ, ← PaperLib.Dynamics.openRay_bot]
        exact hΦ_B.continuousOn_apply (by simp) ut
      have hy_voc : ∀ ⦃r₂ r₁ : ℝ⦄, r₁ ≤ r₂ →
          y r₂ = Φ r₂ r₁ (y r₁) + ∫ u in r₁..r₂, Φ r₂ u (B u (y u)) := fun r₂ r₁ hr₁₂ ↦ by
        have heq : Set.EqOn (fun u ↦ Φ r₂ u (B u (Φ_B u r₁ (y r₁))))
            (fun u ↦ Φ r₂ u (B u (y u))) (Set.uIcc r₁ r₂) := fun u _ ↦ by
          simp only [y, ← hΦ_B.comp_apply (by simp) (by simp) (by simp)]
        rw [show y r₂ = Φ_B r₂ r₁ (y r₁) from
            hΦ_B.comp_apply (by simp) (by simp) (by simp) ut,
          hvoc hr₁₂ (y r₁), intervalIntegral.integral_congr heq]
      have hut_st : Φ_B s t ut = V₀ s (Jinv s x - Φ_B s t (V₀ t (Jinv t yv))) := by
        have hsub : ut = yv - vt := by simp [ut, vt]
        calc Φ_B s t ut = Φ_B s t yv - Φ_B s t vt := by rw [hsub, map_sub]
          _ = V₀ s (Jinv s x) - Φ_B s t (V₀ t (Jinv t yv)) := by
              dsimp only [vt]
              rw [show Φ_B s t yv = V₀ s (Jinv s x) from
                hΦ_B.comp_inv_apply (by simp) (by simp) _, hQB_eq t yv]
          _ = V₀ s (Jinv s x) - V₀ s (Φ_B s t (V₀ t (Jinv t yv))) := by
              rw [hV_inv s t (Jinv t yv) hst]
          _ = V₀ s (Jinv s x - Φ_B s t (V₀ t (Jinv t yv))) := (map_sub _ _ _).symm
      obtain ⟨C3, hC3⟩ := isCompact_Icc.bddAbove_image (hy_cont.norm.continuousOn (s :=
        Set.Icc s t))
      let C1 := (K / (1 - coppelQ K α α' δ)) * ‖Jinv t yv‖
      let C2 := (K / (1 - coppelQ K α α' δ)) * ‖Jinv s x - Φ_B s t (V₀ t (Jinv t yv))‖
      have hK_nn : 0 ≤ K / (1 - coppelQ K α α' δ) := div_nonneg hd.1.le (sub_pos.mpr hq_lt).le
      have hy_bdd : ∀ r : ℝ, ‖y r‖ ≤ max C1 (max C2 (max C3 0)) := fun r ↦ by
        rcases le_or_gt t r with htr | hrt
        · have hb : ‖y r‖ ≤ C1 * Real.exp (-α' * (r - t)) :=
            (hU_decay t r (Jinv t yv) htr).trans_eq (by dsimp only [C1]; ring)
          exact (hb.trans (mul_le_of_le_one_right (mul_nonneg hK_nn (norm_nonneg _))
            (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα'_pos.le)
              (sub_nonneg.mpr htr))))).trans (le_max_left _ _)
        · rcases le_or_gt r s with hrs | hsr
          · have hb : ‖y r‖ ≤ C2 * Real.exp (-α' * (s - r)) := by
              rw [show y r = Φ_B r s (Φ_B s t ut) from
                  hΦ_B.comp_apply (by simp) (by simp) (by simp) ut, hut_st]
              exact (hV_decay r s _ hrs).trans_eq (by dsimp only [C2]; ring)
            exact (hb.trans (mul_le_of_le_one_right (mul_nonneg hK_nn (norm_nonneg _))
              (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα'_pos.le)
                (sub_nonneg.mpr hrs))))).trans (le_max_of_le_right (le_max_left _ _))
          · exact ((hC3 ⟨r, ⟨hsr.le, hrt.le⟩, rfl⟩).trans (le_max_left C3 0)).trans
              (le_max_of_le_right (le_max_of_le_right le_rfl))
      have hy0 := bounded_homog_eq_zero hΦ hD hB_cont hB_norm hglob hy_cont ⟨_, hy_bdd⟩ hy_voc t
      simpa only [y, hΦ_B.id_of_mem (by simp), ContinuousLinearMap.id_apply] using hy0
    nth_rw 1 [hsplit]; rw [map_add, map_add, h1, h2, add_zero]
  let K_B : ℝ := max ((K / (1 - coppelQ K α α' δ)) * (1 - coppelR K α α' δ)⁻¹) 1
  have hKB_ge : 1 ≤ K_B := le_max_right _ _
  have hKB_pos : 0 < K_B := zero_lt_one.trans_le hKB_ge
  have hbound_aux : ∀ (s : ℝ) (x : X) (d : ℝ), 0 ≤ d →
      (K / (1 - coppelQ K α α' δ)) * Real.exp (-α' * d) * ‖Jinv s x‖ ≤
        K_B * Real.exp (-α' * d) * ‖x‖ := fun s x d _ ↦ by
    have hK_nn : 0 ≤ K / (1 - coppelQ K α α' δ) := div_nonneg hd.1.le (sub_pos.mpr hq_lt).le
    have hj := ((Jinv s).le_opNorm x).trans
      (mul_le_mul_of_nonneg_right (hJinv_norm s) (norm_nonneg _))
    calc (K / (1 - coppelQ K α α' δ)) * Real.exp (-α' * d) * ‖Jinv s x‖
        ≤ (K / (1 - coppelQ K α α' δ)) * Real.exp (-α' * d) *
            ((1 - coppelR K α α' δ)⁻¹ * ‖x‖) :=
          mul_le_mul_of_nonneg_left hj (mul_nonneg hK_nn (Real.exp_pos _).le)
      _ = ((K / (1 - coppelQ K α α' δ)) * (1 - coppelR K α α' δ)⁻¹) *
            Real.exp (-α' * d) * ‖x‖ := by ring
      _ ≤ K_B * Real.exp (-α' * d) * ‖x‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (Real.exp_pos _).le) (norm_nonneg _)
  have hD_B : PaperLib.Dynamics.HasExpDichotomyWith Φ_B Set.univ P_B K_B α' :=
    (hΦ_B.hasExpDichotomyWith_iff (by simp)).mpr ⟨hKB_pos, hα'_pos,
      fun t _ ↦ by ext x; exact hPU t (Jinv t x), hcomm_B,
      fun t s _ _ hst ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg hKB_pos.le (Real.exp_pos _).le) fun x ↦
          (hU_decay s t (Jinv s x) hst).trans (hbound_aux s x (t - s) (sub_nonneg.mpr hst)),
      fun t s _ _ hts ↦ ContinuousLinearMap.opNorm_le_bound _
        (mul_nonneg hKB_pos.le (Real.exp_pos _).le) fun x ↦ by
          simp only [ContinuousLinearMap.comp_apply, hQB_eq s x]
          exact (hV_decay t s (Jinv s x) hts).trans (hbound_aux s x (s - t) (sub_nonneg.mpr hts))⟩
  refine ⟨K_B, P_B, hKB_ge, hD_B, ?_⟩
  rw [PaperLib.Dynamics.hasExpDichotomy_def, PaperLib.Dynamics.hasHDichotomy_iff]
  exact ⟨P_B, K_B, α', (PaperLib.Dynamics.hasExpDichotomyWith_def _ _ _ _ _).mp hD_B⟩

/-- Existential threshold corollary of Coppel's roughness theorem. -/
theorem coppelRoughness_exists_threshold_preservesDichot [CompleteSpace X]
    {Φ : ℝ → ℝ → X →L[ℝ] X} {P : ℝ → X →L[ℝ] X} {K α α' : ℝ}
    (hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ)
    (hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ P K α)
    (hα'_pos : 0 < α') (hα'_lt : α' < α) :
    ∃ δ₀ > 0, ∀ {δ : ℝ}, δ ≤ δ₀ → ∀ {B : ℝ → X →L[ℝ] X} {Φ_B : ℝ → ℝ → X →L[ℝ] X},
      PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ_B → Continuous B → (∀ t : ℝ, ‖B t‖ ≤ δ) →
      (∀ ⦃t s : ℝ⦄, s ≤ t → ∀ v : X,
        Φ_B t s v = Φ t s v + ∫ r in s..t, Φ t r (B r (Φ_B r s v))) →
      ∃ K_B P_B, 1 ≤ K_B ∧ PaperLib.Dynamics.HasExpDichotomyWith Φ_B Set.univ P_B K_B α' ∧
        PaperLib.Dynamics.HasExpDichotomy Φ_B Set.univ := by
  have hd := (hΦ.hasExpDichotomyWith_iff (by simp)).mp hD
  have hK := hd.1; have hα := hd.2.1
  have hden : 0 < 4 * K * (K * (α - α') + α) := by
    have : 0 < K * (α - α') + α := by nlinarith
    positivity
  refine ⟨(α ^ 2 - α' ^ 2) / (4 * K * (K * (α - α') + α)), div_pos (by nlinarith) hden,
    fun {δ} hδ {B} {Φ_B} hΦ_B hB_cont hB_norm hvoc ↦ ?_⟩
  have hsmall : 2 * K * (K * (α - α') + α) * δ < α ^ 2 - α' ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hδ (a := 2 * K * (K * (α - α') + α)) (by
      have : 0 ≤ K * (α - α') + α := by nlinarith
      positivity)
    have h2 : 2 * K * (K * (α - α') + α) * ((α ^ 2 - α' ^ 2) / (4 * K * (K * (α - α') + α))) =
        (α ^ 2 - α' ^ 2) / 2 := by
      have hne : K * (α - α') + α ≠ 0 := by nlinarith
      have hKne : K ≠ 0 := hK.ne'
      field_simp; ring
    linarith [show 0 < α ^ 2 - α' ^ 2 by nlinarith]
  exact coppelRoughness_smallPerturb_preservesDichot hΦ hD hΦ_B hB_cont hB_norm hvoc
    hα'_pos hα'_lt hsmall

private lemma isTwoSidedEvol_expScaled (c : ℝ) :
    PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥
      (fun t s : ℝ ↦ Real.exp (-c * (t - s)) • ContinuousLinearMap.id ℝ X) := by
  rw [PaperLib.Dynamics.isTwoSidedEvolutionFamily_iff, PaperLib.Dynamics.isEvolutionFamily_iff]
  refine ⟨⟨fun t _ ↦ by simp, fun t s r _ _ _ ↦ ?_, fun s _ v ↦ ?_⟩, fun t s r _ _ _ ↦ ?_⟩
  · ext x; simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, ← Real.exp_add]; congr 2; ring
  · exact ((Real.continuous_exp.comp
      (continuous_const.mul (continuous_id.sub continuous_const))).smul
        continuous_const).continuousOn
  · ext x; simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      smul_smul, ← Real.exp_add]; congr 2; ring

private lemma voc_expContraction [CompleteSpace X] (a : ℝ) :
    ∀ ⦃t s : ℝ⦄, s ≤ t → ∀ v : X,
      (Real.exp (-(1 - a) * (t - s)) • ContinuousLinearMap.id ℝ X) v =
        (Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ X) v +
          ∫ r in s..t, (Real.exp (-(t - r)) • ContinuousLinearMap.id ℝ X)
            ((a • ContinuousLinearMap.id ℝ X)
              ((Real.exp (-(1 - a) * (r - s)) • ContinuousLinearMap.id ℝ X) v)) := by
  intro t s _ v
  let F : ℝ → X := fun r ↦ Real.exp (a * r + (-t + (1 - a) * s)) • v
  have hd : ∀ r ∈ Set.uIcc s t, HasDerivAt F
      (Real.exp (-(t - r)) • (a • Real.exp (-(1 - a) * (r - s)) • v)) r := fun r _ ↦ by
    refine ((((hasDerivAt_id r).const_mul a).add_const (-t + (1 - a) * s)).exp.smul_const
      v).congr_deriv ?_
    rw [smul_smul, smul_smul]; congr 1
    rw [mul_one, show Real.exp (-(t - r)) * a * Real.exp (-(1 - a) * (r - s)) =
      (Real.exp (-(t - r)) * Real.exp (-(1 - a) * (r - s))) * a by ring, ← Real.exp_add]
    congr 2; simp only [id_eq]; ring
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by fun_prop) s t)
  simp only [smul_apply, ContinuousLinearMap.id_apply]
  rw [heq]; dsimp only [F]
  rw [show a * t + (-t + (1 - a) * s) = -(1 - a) * (t - s) by ring,
    show a * s + (-t + (1 - a) * s) = -(t - s) by ring, add_sub_cancel]

/-- Positive Banach-space witness for `coppelRoughness_smallPerturb_preservesDichot`: perturbing
`expContractionEvol` by `(1 / 16) • id` preserves an exponential dichotomy with exponent `1 / 2`. -/
theorem coppelRoughness_expContraction_positive_witness [CompleteSpace X] :
    ∃ K_B P_B, 1 ≤ K_B ∧
      PaperLib.Dynamics.HasExpDichotomyWith
        (fun t s : ℝ ↦ Real.exp (-(1 - (1 / 16 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X)
        Set.univ P_B K_B (1 / 2) ∧
      PaperLib.Dynamics.HasExpDichotomy
        (fun t s : ℝ ↦ Real.exp (-(1 - (1 / 16 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X)
        Set.univ := by
  let Φ : ℝ → ℝ → X →L[ℝ] X := fun t s ↦ Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ X
  have hΦ : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥ Φ := by
    simpa only [Φ, neg_one_mul] using isTwoSidedEvol_expScaled (X := X) 1
  have hD : PaperLib.Dynamics.HasExpDichotomyWith Φ Set.univ
      (fun _ ↦ ContinuousLinearMap.id ℝ X) 1 1 := by
    refine (hΦ.hasExpDichotomyWith_iff (by simp)).mpr
      ⟨zero_lt_one, zero_lt_one, fun _ _ ↦ ContinuousLinearMap.id_comp _,
        fun _ _ _ _ _ ↦ by rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp],
        fun t s _ _ _ ↦ ?_, fun t s _ _ _ ↦ ?_⟩
    · simp only [Φ, ContinuousLinearMap.comp_id, norm_smul, Real.norm_of_nonneg (Real.exp_pos _).le,
        one_mul, neg_one_mul]
      exact mul_le_of_le_one_right (Real.exp_pos _).le ContinuousLinearMap.norm_id_le
    · rw [ContinuousLinearMap.one_def, sub_self, ContinuousLinearMap.comp_zero, norm_zero]
      positivity
  have hΦ_B : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥
      (fun t s : ℝ ↦ Real.exp (-(1 - (1 / 16 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X) :=
    isTwoSidedEvol_expScaled (1 - 1 / 16)
  exact coppelRoughness_smallPerturb_preservesDichot hΦ hD hΦ_B continuous_const
    (δ := 1 / 16) (fun _ ↦ by
      rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 16)]
      exact mul_le_of_le_one_right (by norm_num) ContinuousLinearMap.norm_id_le)
    (voc_expContraction (1 / 16)) (by norm_num) (by norm_num) (by norm_num)

/-- Negative sharpness witness for `coppelRoughness_smallPerturb_preservesDichot`: perturbing
`expContractionEvol` by `1 • id` yields the identity evolution family, which has no exponential
dichotomy on any nontrivial Banach space. -/
theorem coppelRoughness_expContraction_negative_witness [CompleteSpace X] [Nontrivial X] :
    PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥
      (fun t s : ℝ ↦ Real.exp (-(1 - (1 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X) ∧
    (∀ ⦃t s : ℝ⦄, s ≤ t → ∀ v : X,
      (Real.exp (-(1 - (1 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X) v =
        (Real.exp (-(t - s)) • ContinuousLinearMap.id ℝ X) v +
          ∫ r in s..t, (Real.exp (-(t - r)) • ContinuousLinearMap.id ℝ X)
            (((1 : ℝ) • ContinuousLinearMap.id ℝ X)
              ((Real.exp (-(1 - (1 : ℝ)) * (r - s)) • ContinuousLinearMap.id ℝ X) v))) ∧
    ¬ PaperLib.Dynamics.HasExpDichotomy
      (fun t s : ℝ ↦ Real.exp (-(1 - (1 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X)
      Set.univ := by
  refine ⟨by simpa using isTwoSidedEvol_expScaled (X := X) 0, voc_expContraction 1, ?_⟩
  intro h
  rw [PaperLib.Dynamics.hasExpDichotomy_def, PaperLib.Dynamics.hasHDichotomy_iff] at h
  rcases h with ⟨P, D, lam, hd⟩
  have hid_eq : (fun t s : ℝ ↦ Real.exp (-(1 - (1 : ℝ)) * (t - s)) • ContinuousLinearMap.id ℝ X) =
      fun _ _ : ℝ ↦ ContinuousLinearMap.id ℝ X := by ext t s x; simp
  have hid : PaperLib.Dynamics.IsTwoSidedEvolutionFamily ℝ ⊥
      (fun _ _ : ℝ ↦ ContinuousLinearMap.id ℝ X) := by
    rw [← hid_eq]; simpa using isTwoSidedEvol_expScaled (X := X) 0
  have hd_id : PaperLib.Dynamics.HasExpDichotomyWith (fun _ _ : ℝ ↦ ContinuousLinearMap.id ℝ X)
      Set.univ P D lam := by
    rw [← hid_eq, PaperLib.Dynamics.hasExpDichotomyWith_def]; exact hd
  rcases (hid.hasExpDichotomyWith_iff (by simp)).mp hd_id with
    ⟨hD, hlam, hidem, hcomm, hstab, hunstab⟩
  have hP_const : ∀ t : ℝ, 0 ≤ t → P t = P 0 := fun t ht ↦ by
    simpa only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp] using
      hcomm (Set.mem_univ t) (Set.mem_univ 0) ht
  let t : ℝ := max 0 ((Real.log (D + 1) + 1) / lam)
  have ht : 0 ≤ t := le_max_left _ _
  have hsmall : D * Real.exp (-lam * t) < 1 := by
    have hlamt : Real.log (D + 1) + 1 ≤ lam * t := by
      have := mul_le_mul_of_nonneg_left (le_max_right 0 ((Real.log (D + 1) + 1) / lam)) hlam.le
      rwa [mul_div_cancel₀ _ hlam.ne'] at this
    have hexp : Real.exp (-lam * t) < (D + 1)⁻¹ := by
      rw [neg_mul, Real.exp_neg, inv_lt_inv₀ (Real.exp_pos _) (by linarith)]
      calc D + 1 = Real.exp (Real.log (D + 1)) := (Real.exp_log (by linarith)).symm
        _ < Real.exp (lam * t) := Real.exp_lt_exp.mpr (by linarith)
    calc D * Real.exp (-lam * t) < D * (D + 1)⁻¹ := mul_lt_mul_of_pos_left hexp hD
      _ = D / (D + 1) := by rw [div_eq_mul_inv]
      _ < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hP0_lt : ‖P 0‖ < 1 := by
    have hs := hstab (Set.mem_univ t) (Set.mem_univ 0) ht
    rw [ContinuousLinearMap.id_comp, sub_zero] at hs; exact hs.trans_lt hsmall
  have hP0_zero : P 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖P 0‖ := norm_pos_iff.mpr hne
    have hsq : ‖P 0‖ ≤ ‖P 0‖ * ‖P 0‖ := by
      calc ‖P 0‖ = ‖P 0 * P 0‖ := by rw [(hidem (Set.mem_univ 0)).eq]
        _ ≤ ‖P 0‖ * ‖P 0‖ := norm_mul_le _ _
    nlinarith
  have hQ0_lt : ‖(1 : X →L[ℝ] X) - P 0‖ < 1 := by
    have hu := hunstab (Set.mem_univ 0) (Set.mem_univ t) ht
    rw [ContinuousLinearMap.id_comp, hP_const t ht, sub_zero] at hu; exact hu.trans_lt hsmall
  obtain ⟨v, hv⟩ := exists_ne (0 : X)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hv_eq : ((1 : X →L[ℝ] X) - P 0) v = v := by
    simp [ContinuousLinearMap.one_def, hP0_zero]
  have hnorm_v : ‖v‖ ≤ ‖(1 : X →L[ℝ] X) - P 0‖ * ‖v‖ := by
    calc ‖v‖ = ‖((1 : X →L[ℝ] X) - P 0) v‖ := by rw [hv_eq]
      _ ≤ ‖(1 : X →L[ℝ] X) - P 0‖ * ‖v‖ := ((1 : X →L[ℝ] X) - P 0).le_opNorm v
  nlinarith

end CoppelRoughness

end Dynamics.PullbackDichotomySewing
