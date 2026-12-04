/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.HarmonicAnalysis.SchwartzBruhat.SecD_1_7.ElemQuotientCutoff

import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Integral
import TauCeti.Analysis.Calculus.IteratedFDeriv.CompLinear
import TauCeti.Analysis.Calculus.IteratedFDeriv.Reciprocal

/-!
# Quotient Fiber Averaging on Elementary Abelian Lie Models

This module proves that fiber averaging along the closed kernel `K = ker q` of any continuous,
open, surjective additive homomorphism
`q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂` defines a continuous,
surjective `ℂ`-linear map `elemQuotientAverageCLM : ElemLieSchwartz n₁ m₁ r₁ F₁ →L[ℂ]
ElemLieSchwartz n₂ m₂ r₂ F₂` (and the corresponding multiplicative quotient wrapper
`elemMulQuotientAverageCLM`), without case analysis on the structure of closed subgroups.

## Main declarations

- `SchwartzBruhat.elemQuotientAverage`, `SchwartzBruhat.elemQuotientAverage_def`,
  `SchwartzBruhat.elemQuotientAverage_apply`: fiber average of `ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁`
  along the kernel of `q`.
- `SchwartzBruhat.elemQuotientAverageCLM`, `SchwartzBruhat.elemQuotientAverageCLM_apply`:
  continuous `ℂ`-linear fiber averaging map onto `ElemLieSchwartz n₂ m₂ r₂ F₂`.
- `SchwartzBruhat.elemQuotientAverageCLM_surjective`: surjectivity of `elemQuotientAverageCLM`
  via a smooth partition-of-unity lift along an affine-linear section.
- `SchwartzBruhat.mulToAddContinuousHom`, `SchwartzBruhat.mulToAddContinuousHom_apply`,
  `SchwartzBruhat.elemMulQuotientAverageCLM`, `SchwartzBruhat.elemMulQuotientAverageCLM_apply`,
  `SchwartzBruhat.elemMulQuotientAverageCLM_quotientAverage`,
  `SchwartzBruhat.elemMulQuotientAverageCLM_surjective`: wrapper for closed subgroups of
  `Multiplicative (ElemLieModel n₁ m₁ r₁ F₁)` matching `WeilQuotient.fiberAverage` and
  `WeilQuotient.quotientAverage`.
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology Complex
open scoped BigOperators ContDiff ENNReal NNReal Real

namespace SchwartzBruhat

/-! ### 3. Fiber averaging on `ElemLieSchwartz` and continuity (`elemQuotientAverageCLM`) -/

section QuotientAverageCLM

/-- Fiber average of `ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁` along the kernel of a continuous surjective
additive homomorphism `q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂` with
respect to a measure `μK` on `ker q`. -/
@[expose] def elemQuotientAverage {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁]
    [AddCommGroup F₂] [TopologicalSpace F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hq_surj : Function.Surjective q)
    (μK : Measure q.toAddMonoidHom.ker)
    (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) (y : ElemLieModel n₂ m₂ r₂ F₂) : ℂ :=
  ∫ h : q.toAddMonoidHom.ker, ϕ (h.1 + Function.surjInv hq_surj y) ∂μK

/-- Function-level formula for `elemQuotientAverage`. -/
theorem elemQuotientAverage_def {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁]
    [AddCommGroup F₂] [TopologicalSpace F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hq_surj : Function.Surjective q)
    (μK : Measure q.toAddMonoidHom.ker) (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) :
    elemQuotientAverage q hq_surj μK ϕ =
      fun y ↦ ∫ h : q.toAddMonoidHom.ker, ϕ (h.1 + Function.surjInv hq_surj y) ∂μK :=
  rfl

@[simp, grind =]
theorem elemQuotientAverage_apply {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [AddCommGroup F₂] [TopologicalSpace F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hq_surj : Function.Surjective q)
    (μK : Measure q.toAddMonoidHom.ker) [μK.IsAddLeftInvariant]
    (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) (x : ElemLieModel n₁ m₁ r₁ F₁) :
    elemQuotientAverage q hq_surj μK ϕ (q x) =
      ∫ h : q.toAddMonoidHom.ker, ϕ (h.1 + x) ∂μK := by
  let _ : BorelSpace (ElemLieModel n₁ m₁ r₁ F₁) := borelSpace_elemAbelianModel n₁ m₁ r₁ F₁
  let _ : BorelSpace q.toAddMonoidHom.ker := Subtype.borelSpace _
  let _ : MeasurableAdd q.toAddMonoidHom.ker := ContinuousAdd.measurableAdd
  let x₀ := Function.surjInv hq_surj (q x)
  have hx₀ : q x₀ = q x := Function.surjInv_eq hq_surj (q x)
  let h₀ : q.toAddMonoidHom.ker := ⟨x₀ - x, by
    rw [AddMonoidHom.mem_ker]; change q (x₀ - x) = 0; rw [map_sub, hx₀, sub_self]⟩
  have heq : (fun h : q.toAddMonoidHom.ker ↦ ϕ (h.1 + x₀)) =
      fun h : q.toAddMonoidHom.ker ↦ ϕ ((h₀ + h).1 + x) := funext fun h ↦ by
    rw [show h.1 + x₀ = (h₀ + h).1 + x by change h.1 + x₀ = (x₀ - x + h.1) + x; abel]
  change (∫ h : q.toAddMonoidHom.ker, ϕ (h.1 + x₀) ∂μK) = _
  rw [heq]
  exact integral_add_left_eq_self (μ := μK) (fun h : q.toAddMonoidHom.ker ↦ ϕ (h.1 + x)) h₀

private lemma exists_torus_rep_and_iteratedFDeriv_eq {n₂ m₂ r₂ : ℕ} {F₂ E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    (x₂ : EuclideanSpace ℝ (Fin n₂)) (θ₂ : EuclideanSpace ℝ (Fin m₂))
    (z₂ : Fin r₂ → ℤ) (a₂ : F₂) :
    ∃ θ₂' : EuclideanSpace ℝ (Fin m₂),
      ‖θ₂'‖ ≤ Real.sqrt m₂ ∧
      (fun j ↦ (θ₂' j : UnitAddCircle)) = (fun j ↦ (θ₂ j : UnitAddCircle)) ∧
      ∀ (f : ElemLieModel n₂ m₂ r₂ F₂ → E) (p : ℕ),
        iteratedFDeriv ℝ p (fun q : ContPart n₂ m₂ ↦ f (toContElem q z₂ a₂)) (x₂, θ₂) =
          iteratedFDeriv ℝ p (fun q : ContPart n₂ m₂ ↦ f (toContElem q z₂ a₂)) (x₂, θ₂') := by
  let θ₂' : EuclideanSpace ℝ (Fin m₂) := (EuclideanSpace.equiv (Fin m₂) ℝ).symm
    (fun j ↦ (AddCircle.equivIco (1 : ℝ) 0 (θ₂ j : UnitAddCircle) : ℝ))
  have hnorm : ‖θ₂'‖ ≤ Real.sqrt m₂ := by
    rw [EuclideanSpace.norm_eq]; refine Real.sqrt_le_sqrt ?_
    calc ∑ j : Fin m₂, ‖θ₂' j‖ ^ 2 ≤ ∑ _j : Fin m₂, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hj := (AddCircle.equivIco (1 : ℝ) 0 (θ₂ j : UnitAddCircle)).2
          have h0 : 0 ≤ ((AddCircle.equivIco (1 : ℝ) 0 (θ₂ j : UnitAddCircle)) : ℝ) := hj.1
          have h1 : ((AddCircle.equivIco (1 : ℝ) 0 (θ₂ j : UnitAddCircle)) : ℝ) < 1 := by
            linarith [hj.2]
          change |((AddCircle.equivIco (1 : ℝ) 0 (θ₂ j : UnitAddCircle)) : ℝ)| ^ 2 ≤ 1
          rw [abs_of_nonneg h0]; nlinarith
      _ = m₂ := by simp
  have hcoe : (fun j ↦ (θ₂' j : UnitAddCircle)) = (fun j ↦ (θ₂ j : UnitAddCircle)) := by
    ext j; exact AddCircle.coe_equivIco (p := (1 : ℝ)) (a := 0) (y := (θ₂ j : UnitAddCircle))
  refine ⟨θ₂', hnorm, hcoe, fun f p ↦ ?_⟩
  have hper : (fun q : ContPart n₂ m₂ ↦ f (toContElem (q + (0, θ₂ - θ₂')) z₂ a₂)) =
      fun q : ContPart n₂ m₂ ↦ f (toContElem q z₂ a₂) := by
    funext q; congr 1; ext j
    · exact add_zero (q.1 j)
    · change ((q.2 j + (θ₂ j - θ₂' j) : ℝ) : UnitAddCircle) = (q.2 j : UnitAddCircle)
      rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_sub, congrFun hcoe j, sub_self, add_zero]
    · rfl
    · rfl
  have hderiv := congrArg (fun g ↦ iteratedFDeriv ℝ p g (x₂, θ₂')) hper
  have hcomp : iteratedFDeriv ℝ p (fun q : ContPart n₂ m₂ ↦
      f (toContElem (q + (0, θ₂ - θ₂')) z₂ a₂)) (x₂, θ₂') =
      iteratedFDeriv ℝ p (fun q : ContPart n₂ m₂ ↦ f (toContElem q z₂ a₂))
        ((x₂, θ₂') + (0, θ₂ - θ₂')) :=
    iteratedFDeriv_comp_add_right (f := fun q : ContPart n₂ m₂ ↦ f (toContElem q z₂ a₂))
      p (0, θ₂ - θ₂') (x₂, θ₂')
  have hpt : (x₂, θ₂') + (0, θ₂ - θ₂') = (x₂, θ₂) := by ext j <;> simp
  rw [hcomp, hpt] at hderiv; exact hderiv

private lemma norm_iteratedFDeriv_fiber_le {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁)
    (k p : ℕ) (h : q.toAddMonoidHom.ker) (p₂ : ContPart n₂ m₂) (z₂ : Fin r₂ → ℤ) (a₂ : F₂) :
    ‖iteratedFDeriv ℝ p (fun p₂' ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) p₂‖ ≤
      ‖S.s‖ ^ p *
        (elemWeight (h.1 + S.sec p₂ z₂ a₂).1 (h.1 + S.sec p₂ z₂ a₂).2.2.1) ^ (-((k : ℝ))) *
        ϕ.cSeminorm k p := by
  let p_h := liftElem h.1
  let zTot := h.1.2.2.1 + (S.σD (z₂, a₂)).1; let aTot := h.1.2.2.2 + (S.σD (z₂, a₂)).2
  have hsum (p₂' : ContPart n₂ m₂) : h.1 + S.sec p₂' z₂ a₂ =
      toContElem (S.s p₂' + (p_h + S.p₀ (z₂, a₂))) zTot aTot := by
    calc h.1 + S.sec p₂' z₂ a₂ = toContElem p_h h.1.2.2.1 h.1.2.2.2 + S.sec p₂' z₂ a₂ := by
          rw [toContElem_liftElem]
      _ = toContElem (p_h + (S.s p₂' + S.p₀ (z₂, a₂))) zTot aTot := by
          rw [S.hSec_def p₂' z₂ a₂, ← toContElem_add]
      _ = toContElem (S.s p₂' + (p_h + S.p₀ (z₂, a₂))) zTot aTot := by congr 1; abel
  have hcomp : (fun p₂' : ContPart n₂ m₂ ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) =
      (fun w : ContPart n₁ m₁ ↦ ϕ.lift zTot aTot (w + (p_h + S.p₀ (z₂, a₂)))) ∘ S.s := by
    funext p₂'; rw [Function.comp_apply, ElemLieSchwartz.lift_apply, hsum p₂']
  rw [hcomp]
  have hcd : ContDiff ℝ ∞ (fun w : ContPart n₁ m₁ ↦
      ϕ.lift zTot aTot (w + (p_h + S.p₀ (z₂, a₂)))) :=
    (ϕ.smooth_lift zTot aTot).comp (contDiff_id.add contDiff_const)
  have hder := S.s.norm_iteratedFDeriv_comp_right_le hcd p₂ (i := p) (mod_cast le_top)
  simp only [Function.comp_def, iteratedFDeriv_comp_add_right] at hder
  have hfst : (S.s p₂ + (p_h + S.p₀ (z₂, a₂))).1 = (h.1 + S.sec p₂ z₂ a₂).1 := by
    rw [hsum p₂]; rfl
  have hz : zTot = (h.1 + S.sec p₂ z₂ a₂).2.2.1 := by rw [S.hSec_def p₂ z₂ a₂]; rfl
  have hsem : elemWeight (h.1 + S.sec p₂ z₂ a₂).1 (h.1 + S.sec p₂ z₂ a₂).2.2.1 ^ k *
      ‖iteratedFDeriv ℝ p (ϕ.lift zTot aTot) (S.s p₂ + (p_h + S.p₀ (z₂, a₂)))‖ ≤
      ϕ.cSeminorm k p := by
    rw [← hfst, ← hz]; exact ϕ.le_seminorm k p _ _ zTot aTot
  have hw_pos : 0 < elemWeight (h.1 + S.sec p₂ z₂ a₂).1 (h.1 + S.sec p₂ z₂ a₂).2.2.1 :=
    elemWeight_pos _ _
  have hder_bound :
      ‖iteratedFDeriv ℝ p (ϕ.lift zTot aTot) (S.s p₂ + (p_h + S.p₀ (z₂, a₂)))‖ ≤
        (elemWeight (h.1 + S.sec p₂ z₂ a₂).1 (h.1 + S.sec p₂ z₂ a₂).2.2.1) ^ (-((k : ℝ))) *
          ϕ.cSeminorm k p := by
    have hdiv : ‖iteratedFDeriv ℝ p (ϕ.lift zTot aTot) (S.s p₂ + (p_h + S.p₀ (z₂, a₂)))‖ ≤
        ϕ.cSeminorm k p / elemWeight (h.1 + S.sec p₂ z₂ a₂).1 (h.1 + S.sec p₂ z₂ a₂).2.2.1 ^ k :=
      (le_div_iff₀ (pow_pos hw_pos k)).2 (by rw [mul_comm]; exact hsem)
    refine hdiv.trans_eq ?_; rw [Real.rpow_neg hw_pos.le, Real.rpow_natCast, div_eq_inv_mul]
  calc ‖iteratedFDeriv ℝ p ((fun w ↦ ϕ.lift zTot aTot (w + (p_h + S.p₀ (z₂, a₂)))) ∘ S.s) p₂‖
      ≤ ‖iteratedFDeriv ℝ p (ϕ.lift zTot aTot) (S.s p₂ + (p_h + S.p₀ (z₂, a₂)))‖ * ‖S.s‖ ^ p := hder
    _ ≤ ((elemWeight (h.1 + S.sec p₂ z₂ a₂).1 (h.1 + S.sec p₂ z₂ a₂).2.2.1) ^ (-((k : ℝ))) *
          ϕ.cSeminorm k p) * ‖S.s‖ ^ p :=
        mul_le_mul_of_nonneg_right hder_bound (pow_nonneg (norm_nonneg _) p)
    _ = ‖S.s‖ ^ p *
          (elemWeight (h.1 + S.sec p₂ z₂ a₂).1 (h.1 + S.sec p₂ z₂ a₂).2.2.1) ^ (-((k : ℝ))) *
          ϕ.cSeminorm k p := by ring

private lemma elemWeight_ball_comparable {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    {q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂}
    (S : ElemQuotientSection q) (h : ElemLieModel n₁ m₁ r₁ F₁)
    {p₂ p₂₀ : ContPart n₂ m₂} (hp₂ : p₂ ∈ Metric.ball p₂₀ 1) (z₂ : Fin r₂ → ℤ) (a₂ : F₂) :
    elemWeight (h + S.sec p₂₀ z₂ a₂).1 (h + S.sec p₂₀ z₂ a₂).2.2.1 ≤
      (1 + ‖S.s‖) * elemWeight (h + S.sec p₂ z₂ a₂).1 (h + S.sec p₂ z₂ a₂).2.2.1 := by
  have hz_eq : (h + S.sec p₂₀ z₂ a₂).2.2.1 = (h + S.sec p₂ z₂ a₂).2.2.1 := by
    rw [S.hSec_def p₂₀ z₂ a₂, S.hSec_def p₂ z₂ a₂]; rfl
  have hdiff : (h + S.sec p₂₀ z₂ a₂).1 = (h + S.sec p₂ z₂ a₂).1 + (S.s (p₂₀ - p₂)).1 := by
    rw [S.hSec_def p₂₀ z₂ a₂, S.hSec_def p₂ z₂ a₂]
    change h.1 + (S.s p₂₀ + S.p₀ (z₂, a₂)).1 = h.1 + (S.s p₂ + S.p₀ (z₂, a₂)).1 + (S.s (p₂₀ - p₂)).1
    rw [map_sub]; ext i; simp; ring
  have hsn : ‖(S.s (p₂₀ - p₂)).1‖ ≤ ‖S.s‖ := by
    refine (norm_fst_le _).trans ((S.s.le_opNorm _).trans ?_)
    have hdist : ‖p₂₀ - p₂‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hp₂
    exact mul_le_of_le_one_right (norm_nonneg _) hdist.le
  rw [hz_eq]
  have hnorm : ‖(h + S.sec p₂₀ z₂ a₂).1‖ ≤ ‖(h + S.sec p₂ z₂ a₂).1‖ + ‖S.s‖ := by
    rw [hdiff]; exact (norm_add_le _ _).trans (by gcongr)
  have h_le : elemWeight (h + S.sec p₂₀ z₂ a₂).1 (h + S.sec p₂ z₂ a₂).2.2.1 ≤
      elemWeight (h + S.sec p₂ z₂ a₂).1 (h + S.sec p₂ z₂ a₂).2.2.1 + ‖S.s‖ := by
    change 1 + ‖(h + S.sec p₂₀ z₂ a₂).1‖ + _ ≤ 1 + ‖(h + S.sec p₂ z₂ a₂).1‖ + _ + ‖S.s‖; linarith
  have hw1 : 1 ≤ elemWeight (h + S.sec p₂ z₂ a₂).1 (h + S.sec p₂ z₂ a₂).2.2.1 :=
    one_le_elemWeight _ _
  calc elemWeight (h + S.sec p₂₀ z₂ a₂).1 (h + S.sec p₂ z₂ a₂).2.2.1
      ≤ elemWeight (h + S.sec p₂ z₂ a₂).1 (h + S.sec p₂ z₂ a₂).2.2.1 + ‖S.s‖ := h_le
    _ ≤ elemWeight (h + S.sec p₂ z₂ a₂).1 (h + S.sec p₂ z₂ a₂).2.2.1 +
          ‖S.s‖ * elemWeight (h + S.sec p₂ z₂ a₂).1 (h + S.sec p₂ z₂ a₂).2.2.1 := by
        gcongr; exact le_mul_of_one_le_right (norm_nonneg _) hw1
    _ = (1 + ‖S.s‖) * elemWeight (h + S.sec p₂ z₂ a₂).1 (h + S.sec p₂ z₂ a₂).2.2.1 := by ring

private lemma elemQuotientAverage_slice_taylor {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hq_surj : Function.Surjective q) (S : ElemQuotientSection q)
    (μK : Measure q.toAddMonoidHom.ker) [μK.IsAddLeftInvariant]
    (hB_K : ∀ x₀ : ElemLieModel n₁ m₁ r₁ F₁,
      Integrable (fun h : q.toAddMonoidHom.ker ↦
        (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-((n₁ + r₁ + 2 : ℕ) : ℝ))) μK)
    (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) (z₂ : Fin r₂ → ℤ) (a₂ : F₂) :
    ContDiff ℝ ∞ (fun p₂ : ContPart n₂ m₂ ↦
      elemQuotientAverage q hq_surj μK ϕ (toContElem p₂ z₂ a₂)) ∧
    ∀ (i : ℕ) (p₂ : ContPart n₂ m₂),
      iteratedFDeriv ℝ i (fun p₂' : ContPart n₂ m₂ ↦
        elemQuotientAverage q hq_surj μK ϕ (toContElem p₂' z₂ a₂)) p₂ =
        ∫ h : q.toAddMonoidHom.ker,
          iteratedFDeriv ℝ i (fun p₂' : ContPart n₂ m₂ ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) p₂ ∂μK := by
  let K := q.toAddMonoidHom.ker
  have hEq : (fun p₂' : ContPart n₂ m₂ ↦
      elemQuotientAverage q hq_surj μK ϕ (toContElem p₂' z₂ a₂)) =
      fun p₂' : ContPart n₂ m₂ ↦ ∫ h : K, ϕ (h.1 + S.sec p₂' z₂ a₂) ∂μK := funext fun p₂' ↦ by
    rw [← S.hSec_eq p₂' z₂ a₂, elemQuotientAverage_apply]
  rw [hEq]
  let M : ℕ := n₁ + r₁ + 2
  have hTaylor : ∀ p₂₀ : ContPart n₂ m₂,
      HasFTaylorSeriesUpToOn (∞ : ℕ∞ω)
        (fun p₂' : ContPart n₂ m₂ ↦ ∫ h : K, ϕ (h.1 + S.sec p₂' z₂ a₂) ∂μK)
        (fun p₂' i ↦ ∫ h : K,
          iteratedFDeriv ℝ i (fun p₂'' ↦ ϕ (h.1 + S.sec p₂'' z₂ a₂)) p₂' ∂μK)
        (Metric.ball p₂₀ 1) := fun p₂₀ ↦ by
    let x₀ : ElemLieModel n₁ m₁ r₁ F₁ := S.sec p₂₀ z₂ a₂
    let bound : ℕ → K → ℝ := fun i h ↦
      ‖S.s‖ ^ i * (1 + ‖S.s‖) ^ M * ϕ.cSeminorm M i *
        (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-(M : ℝ))
    refine hasFTaylorSeriesUpToOn_integral_of_le_bound (bound := bound)
      Metric.isOpen_ball ?_ ?_ ?_ ?_
    · intro p₂ _ i _
      have _ := secondCountable_sub (K : Set (ElemLieModel n₁ m₁ r₁ F₁))
      exact (continuous_iteratedFDeriv_fiber S K ϕ ϕ.smooth_lift z₂ a₂ i p₂).aestronglyMeasurable
    · refine ae_of_all μK fun h p₂ hp₂ i _ ↦ ?_
      have h1 := norm_iteratedFDeriv_fiber_le S ϕ M i h p₂ z₂ a₂
      have hcomp := elemWeight_ball_comparable S h.1 hp₂ z₂ a₂
      have hw_pos : 0 < elemWeight (h.1 + S.sec p₂ z₂ a₂).1 (h.1 + S.sec p₂ z₂ a₂).2.2.1 :=
        elemWeight_pos _ _
      have hw0_pos : 0 < elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1 := elemWeight_pos _ _
      have hpow : elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1 ^ M ≤
          (1 + ‖S.s‖) ^ M *
            elemWeight (h.1 + S.sec p₂ z₂ a₂).1 (h.1 + S.sec p₂ z₂ a₂).2.2.1 ^ M := by
        rw [← mul_pow]; exact pow_le_pow_left₀ hw0_pos.le hcomp M
      have hinv : (elemWeight (h.1 + S.sec p₂ z₂ a₂).1 (h.1 + S.sec p₂ z₂ a₂).2.2.1) ^ (-(M : ℝ)) ≤
          (1 + ‖S.s‖) ^ M * (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-(M : ℝ)) := by
        rw [Real.rpow_neg hw_pos.le, Real.rpow_neg hw0_pos.le, Real.rpow_natCast, Real.rpow_natCast,
          inv_eq_one_div, inv_eq_one_div, mul_one_div,
          div_le_div_iff₀ (pow_pos hw_pos M) (pow_pos hw0_pos M)]
        linarith
      have hsem0 : 0 ≤ ϕ.cSeminorm M i := apply_nonneg _ _
      have hs0 : 0 ≤ ‖S.s‖ ^ i := pow_nonneg (norm_nonneg _) i
      calc ‖iteratedFDeriv ℝ i (fun p₂' ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) p₂‖
          ≤ ‖S.s‖ ^ i *
              (elemWeight (h.1 + S.sec p₂ z₂ a₂).1 (h.1 + S.sec p₂ z₂ a₂).2.2.1) ^ (-(M : ℝ)) *
              ϕ.cSeminorm M i := h1
        _ ≤ ‖S.s‖ ^ i *
              ((1 + ‖S.s‖) ^ M * (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-(M : ℝ))) *
              ϕ.cSeminorm M i := by gcongr
        _ = bound i h := by dsimp [bound]; ring
    · exact fun i _ ↦ (hB_K x₀).const_mul _
    · refine ae_of_all μK fun h ↦ ?_
      have hcd : ContDiff ℝ ∞ (fun p₂' : ContPart n₂ m₂ ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) := by
        have hcomp : (fun p₂' : ContPart n₂ m₂ ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) =
            (ϕ.lift (h.1.2.2.1 + (S.σD (z₂, a₂)).1) (h.1.2.2.2 + (S.σD (z₂, a₂)).2)) ∘
              fun p₂' ↦ liftElem h.1 + S.s p₂' + S.p₀ (z₂, a₂) := funext fun p₂' ↦ by
          have hsum : h.1 + S.sec p₂' z₂ a₂ =
              toContElem (liftElem h.1 + S.s p₂' + S.p₀ (z₂, a₂))
                (h.1.2.2.1 + (S.σD (z₂, a₂)).1) (h.1.2.2.2 + (S.σD (z₂, a₂)).2) := by
            nth_rw 1 [← toContElem_liftElem h.1]
            rw [S.hSec_def p₂' z₂ a₂, ← toContElem_add]; congr 1; abel
          rw [Function.comp_apply, ElemLieSchwartz.lift_apply, hsum]
        rw [hcomp]
        exact (ϕ.smooth_lift _ _).comp ((contDiff_const.add S.s.contDiff).add contDiff_const)
      exact (hcd.ftaylorSeries (𝕜 := ℝ)).hasFTaylorSeriesUpToOn (Metric.ball p₂₀ 1)
  refine ⟨contDiff_iff_contDiffAt.2 fun p₂₀ ↦
      ((hTaylor p₂₀).contDiffOn.contDiffAt (Metric.ball_mem_nhds p₂₀ zero_lt_one)).of_le
        (mod_cast le_top),
    fun i p₂ ↦ ?_⟩
  have hft := (hTaylor p₂).eq_iteratedFDerivWithin_of_uniqueDiffOn (m := i) (mod_cast le_top)
    Metric.isOpen_ball.uniqueDiffOn (Metric.mem_ball_self zero_lt_one)
  rw [iteratedFDerivWithin_of_isOpen i Metric.isOpen_ball
    (Metric.mem_ball_self zero_lt_one)] at hft
  exact hft.symm

private lemma fiber_integrable {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [AddCommGroup F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (μK : Measure q.toAddMonoidHom.ker) [μK.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μK]
    (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) (x₀ : ElemLieModel n₁ m₁ r₁ F₁) :
    Integrable (fun h : q.toAddMonoidHom.ker ↦ ϕ (h.1 + x₀)) μK := by
  obtain ⟨_, _, hBK⟩ := uniform_kernel_weight_integrable (ker_isClosed q) μK
  have _ := secondCountable_sub
    (q.toAddMonoidHom.ker : Set (ElemLieModel n₁ m₁ r₁ F₁))
  let M : ℕ := n₁ + r₁ + 2
  have hcont : Continuous (fun h : q.toAddMonoidHom.ker ↦ ϕ (h.1 + x₀)) :=
    ϕ.continuous.comp (continuous_subtype_val.add continuous_const)
  refine ((hBK x₀).1.const_mul (ϕ.cSeminorm M 0)).mono' hcont.aestronglyMeasurable
    (.of_forall fun h ↦ ?_)
  have hw_pos : 0 < elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1 := elemWeight_pos _ _
  have hle := ϕ.norm_apply_le_seminorm M (h.1 + x₀)
  rw [Real.rpow_neg hw_pos.le, Real.rpow_natCast, ← div_eq_mul_inv,
    le_div_iff₀ (pow_pos hw_pos M), mul_comm]
  exact hle

/-- Continuous `ℂ`-linear fiber averaging map
`ElemLieSchwartz n₁ m₁ r₁ F₁ →L[ℂ] ElemLieSchwartz n₂ m₂ r₂ F₂` along the kernel of a continuous,
open, surjective additive homomorphism `q`. -/
def elemQuotientAverageCLM {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (μK : Measure q.toAddMonoidHom.ker) [μK.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μK] :
    ElemLieSchwartz n₁ m₁ r₁ F₁ →L[ℂ] ElemLieSchwartz n₂ m₂ r₂ F₂ :=
  ElemLieSchwartz.mkCLM (elemQuotientAverage q hq_surj μK)
    (fun f g y ↦ by
      obtain ⟨x, rfl⟩ := hq_surj y
      simp only [elemQuotientAverage_apply, ElemLieSchwartz.add_apply]
      exact integral_add (fiber_integrable q μK f x) (fiber_integrable q μK g x))
    (fun c f y ↦ by
      obtain ⟨x, rfl⟩ := hq_surj y
      simp only [elemQuotientAverage_apply, ElemLieSchwartz.smul_apply]
      exact integral_const_mul c _)
    (fun ϕ z₂ a₂ ↦ by
      let S := (buildElemQuotientSection q hq_open hq_surj).some
      obtain ⟨_, _, hBK⟩ := uniform_kernel_weight_integrable (ker_isClosed q) μK
      exact (elemQuotientAverage_slice_taylor q hq_surj S μK (fun x₀ ↦ (hBK x₀).1) ϕ z₂ a₂).1)
    fun ⟨l, p⟩ ↦ by
      let S := (buildElemQuotientSection q hq_open hq_surj).some
      obtain ⟨B_K, hBK_nn, hBK_spec⟩ := uniform_kernel_weight_integrable (ker_isClosed q) μK
      let M : ℕ := n₁ + r₁ + 2
      let C : ℝ := S.cQuotient ^ l * ‖S.s‖ ^ p * B_K
      have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg (pow_nonneg (by linarith [S.hC_q]) l)
        (pow_nonneg (norm_nonneg _) p)) hBK_nn
      refine ⟨{(l + M, p)}, C, hC_nn, fun ϕ x₂ θ₂ z₂ a₂ ↦ ?_⟩
      obtain ⟨θ₂', _, _, hθ₂'_der⟩ := exists_torus_rep_and_iteratedFDeriv_eq
        (n₂ := n₂) (m₂ := m₂) (r₂ := r₂) (F₂ := F₂) (E := ℂ) x₂ θ₂ z₂ a₂
      rw [hθ₂'_der (elemQuotientAverage q hq_surj μK ϕ) p,
        (elemQuotientAverage_slice_taylor q hq_surj S μK (fun x₀ ↦ (hBK_spec x₀).1)
          ϕ z₂ a₂).2 p (x₂, θ₂')]
      let x₀ := S.sec (x₂, θ₂') z₂ a₂
      have hw_le : ∀ h : q.toAddMonoidHom.ker,
          elemWeight x₂ z₂ ≤ S.cQuotient * elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1 := fun h ↦ by
        let p_tot := liftElem (h.1 + x₀)
        have hq_eq : q (h.1 + x₀) = toContElem (x₂, θ₂') z₂ a₂ := by
          have hk0 : q h.1 = 0 := AddMonoidHom.mem_ker.1 h.2
          rw [map_add, hk0, zero_add]; exact S.hSec_eq (x₂, θ₂') z₂ a₂
        rw [← toContElem_liftElem (h.1 + x₀), S.hLift] at hq_eq
        have h1 : (S.L p_tot + S.c ((h.1 + x₀).2.2.1, (h.1 + x₀).2.2.2)).1 = x₂ :=
          congrArg Prod.fst hq_eq
        have h2 : (S.d ((h.1 + x₀).2.2.1, (h.1 + x₀).2.2.2)).1 = z₂ :=
          congrArg (fun u ↦ u.2.2.1) hq_eq
        have hw := S.hWeight p_tot (h.1 + x₀).2.2.1 (h.1 + x₀).2.2.2
        rwa [h1, h2] at hw
      have hpt_bd : ∀ h : q.toAddMonoidHom.ker,
          elemWeight x₂ z₂ ^ l *
            ‖iteratedFDeriv ℝ p (fun p₂' ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) (x₂, θ₂')‖ ≤
            S.cQuotient ^ l * ‖S.s‖ ^ p * ϕ.cSeminorm (l + M) p *
              (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-(M : ℝ)) := fun h ↦ by
        have hfib := norm_iteratedFDeriv_fiber_le S ϕ (l + M) p h (x₂, θ₂') z₂ a₂
        have hw_pos : 0 < elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1 := elemWeight_pos _ _
        have hwl : elemWeight x₂ z₂ ^ l ≤
            S.cQuotient ^ l * elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1 ^ l := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (elemWeight_nonneg _ _) (hw_le h) l
        have hrpow_split : elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1 ^ l *
              (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-((l + M : ℕ) : ℝ)) =
            (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-(M : ℝ)) := by
          rw [← Real.rpow_natCast (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) l,
            ← Real.rpow_add hw_pos]
          congr 1; push_cast; ring
        calc elemWeight x₂ z₂ ^ l *
              ‖iteratedFDeriv ℝ p (fun p₂' ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) (x₂, θ₂')‖
            ≤ (S.cQuotient ^ l * elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1 ^ l) *
                (‖S.s‖ ^ p *
                  (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-((l + M : ℕ) : ℝ)) *
                  ϕ.cSeminorm (l + M) p) :=
              mul_le_mul hwl hfib (norm_nonneg _) (mul_nonneg (pow_nonneg (by linarith [S.hC_q]) l)
                (pow_nonneg (elemWeight_nonneg _ _) l))
          _ = S.cQuotient ^ l * ‖S.s‖ ^ p * ϕ.cSeminorm (l + M) p *
                (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-(M : ℝ)) := by
              rw [← hrpow_split]; ring
      have hint_lhs : Integrable (fun h : q.toAddMonoidHom.ker ↦
          elemWeight x₂ z₂ ^ l *
            ‖iteratedFDeriv ℝ p (fun p₂' ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) (x₂, θ₂')‖) μK := by
        have _ := secondCountable_sub (q.toAddMonoidHom.ker : Set (ElemLieModel n₁ m₁ r₁ F₁))
        have hcont : Continuous fun h : q.toAddMonoidHom.ker ↦
            elemWeight x₂ z₂ ^ l *
              ‖iteratedFDeriv ℝ p (fun p₂' ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) (x₂, θ₂')‖ :=
          continuous_const.mul (continuous_norm.comp
            (continuous_iteratedFDeriv_fiber S q.toAddMonoidHom.ker ϕ ϕ.smooth_lift z₂ a₂ p
              (x₂, θ₂')))
        refine ((hBK_spec x₀).1.const_mul
            (S.cQuotient ^ l * ‖S.s‖ ^ p * ϕ.cSeminorm (l + M) p)).mono'
          hcont.aestronglyMeasurable (.of_forall fun h ↦ ?_)
        rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg (elemWeight_nonneg _ _) l) (norm_nonneg _))]
        exact hpt_bd h
      have h_int_mono :
          (∫ h : q.toAddMonoidHom.ker, elemWeight x₂ z₂ ^ l *
              ‖iteratedFDeriv ℝ p (fun p₂' ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) (x₂, θ₂')‖ ∂μK) ≤
            S.cQuotient ^ l * ‖S.s‖ ^ p * ϕ.cSeminorm (l + M) p *
              ∫ h : q.toAddMonoidHom.ker,
                (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-(M : ℝ)) ∂μK := by
        have h1 := integral_mono hint_lhs ((hBK_spec x₀).1.const_mul
          (S.cQuotient ^ l * ‖S.s‖ ^ p * ϕ.cSeminorm (l + M) p)) hpt_bd
        exact h1.trans_eq (integral_const_mul _ _)
      simp only [Finset.sup_singleton, elemSchwartzSeminorm_apply]
      calc elemWeight x₂ z₂ ^ l *
            ‖∫ h : q.toAddMonoidHom.ker,
              iteratedFDeriv ℝ p (fun p₂' ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) (x₂, θ₂') ∂μK‖
          ≤ elemWeight x₂ z₂ ^ l *
              ∫ h : q.toAddMonoidHom.ker,
                ‖iteratedFDeriv ℝ p (fun p₂' ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) (x₂, θ₂')‖ ∂μK :=
            mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _)
              (pow_nonneg (elemWeight_nonneg _ _) l)
        _ = ∫ h : q.toAddMonoidHom.ker, elemWeight x₂ z₂ ^ l *
              ‖iteratedFDeriv ℝ p (fun p₂' ↦ ϕ (h.1 + S.sec p₂' z₂ a₂)) (x₂, θ₂')‖ ∂μK :=
            (integral_const_mul _ _).symm
        _ ≤ S.cQuotient ^ l * ‖S.s‖ ^ p * ϕ.cSeminorm (l + M) p *
              ∫ h : q.toAddMonoidHom.ker,
                (elemWeight (h.1 + x₀).1 (h.1 + x₀).2.2.1) ^ (-(M : ℝ)) ∂μK := h_int_mono
        _ ≤ S.cQuotient ^ l * ‖S.s‖ ^ p * ϕ.cSeminorm (l + M) p * B_K :=
            mul_le_mul_of_nonneg_left (hBK_spec x₀).2
              (mul_nonneg (mul_nonneg (pow_nonneg (by linarith [S.hC_q]) l)
                (pow_nonneg (norm_nonneg _) p)) (apply_nonneg _ _))
        _ = C * ElemLieSchwartz.cSeminorm (l + M) p ϕ := by dsimp [C]; ring

@[simp]
theorem elemQuotientAverageCLM_apply {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (μK : Measure q.toAddMonoidHom.ker) [μK.IsAddLeftInvariant] [IsFiniteMeasureOnCompacts μK]
    (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) (y : ElemLieModel n₂ m₂ r₂ F₂) :
    elemQuotientAverageCLM q hq_open hq_surj μK ϕ y = elemQuotientAverage q hq_surj μK ϕ y := by
  dsimp only [elemQuotientAverageCLM]; exact ElemLieSchwartz.mkCLM_apply _ _ _ _ _ ϕ y

end QuotientAverageCLM
/-! ### 4. Surjectivity via Bruhat partition-of-unity lift -/

section Surjectivity

private lemma iteratedFDeriv_eq_of_eventuallyEq {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f g : E → F} {x : E} (h : f =ᶠ[𝓝 x] g) (p : ℕ) :
    iteratedFDeriv ℝ p f x = iteratedFDeriv ℝ p g x := by
  obtain ⟨U, hUx, hUopen, hxU⟩ := mem_nhds_iff.1 h
  rw [← iteratedFDerivWithin_of_isOpen p hUopen hxU,
    iteratedFDerivWithin_congr (fun y hy ↦ hUx hy) hxU p,
    iteratedFDerivWithin_of_isOpen p hUopen hxU]

private lemma iteratedFDeriv_zero_fun {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (p : ℕ) (x : E) : iteratedFDeriv ℝ p (fun _ : E ↦ (0 : F)) x = 0 := by
  cases p with
  | zero => ext; simp
  | succ p' =>
    exact congrFun (iteratedFDeriv_const_of_ne (𝕜 := ℝ) (E := E) (Nat.succ_ne_zero p') (0 : F)) x

/-- Surjectivity of `elemQuotientAverageCLM` onto `ElemLieSchwartz n₂ m₂ r₂ F₂`. -/
theorem elemQuotientAverageCLM_surjective {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : ElemLieModel n₁ m₁ r₁ F₁ →ₜ+ ElemLieModel n₂ m₂ r₂ F₂)
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (μK : Measure q.toAddMonoidHom.ker) [μK.IsAddHaarMeasure] :
    Function.Surjective (elemQuotientAverageCLM q hq_open hq_surj μK) := by
  classical
  let _ : BorelSpace (ElemLieModel n₁ m₁ r₁ F₁) := borelSpace_elemAbelianModel n₁ m₁ r₁ F₁
  let _ : BorelSpace q.toAddMonoidHom.ker := Subtype.borelSpace _
  let _ : MeasurableAdd q.toAddMonoidHom.ker := ContinuousAdd.measurableAdd
  obtain ⟨S⟩ := buildElemQuotientSection q hq_open hq_surj
  obtain ⟨B⟩ := exists_bruhatCutoff q hq_surj S μK
  intro ψ
  let ϕFun : ElemLieModel n₁ m₁ r₁ F₁ → ℂ := fun x ↦
    (B.χ₀ x : ℂ) * (ψ (q x) * ((B.g₀ (q x) : ℂ))⁻¹)
  have hinv_bd : ∀ j : ℕ, ∃ B_inv : ℝ, 0 ≤ B_inv ∧ ∀ z₂ a₂ (p₂ : ContPart n₂ m₂),
      ‖iteratedFDeriv ℝ j (fun p₂' ↦ (B.g₀ (toContElem p₂' z₂ a₂))⁻¹) p₂‖ ≤ B_inv := fun j ↦ by
    let ε : ℝ := min 1 B.c₀
    have hε_pos : 0 < ε := lt_min zero_lt_one B.hc₀
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    let C_der : ℝ := 1 + ∑ i ∈ Finset.range (j + 1), B.mAvg i
    have hC_ge1 : 1 ≤ C_der := by
      have : 0 ≤ ∑ i ∈ Finset.range (j + 1), B.mAvg i :=
        Finset.sum_nonneg fun i _ ↦ B.hM_g_nn i
      linarith
    refine ⟨(Nat.factorial j : ℝ) ^ 2 * C_der ^ j / ε ^ (j + 1), by positivity, fun z₂ a₂ p₂ ↦ ?_⟩
    refine TauCeti.norm_iteratedFDeriv_inv_comp_le ((B.hg₀_slice z₂ a₂).of_le (mod_cast le_top))
      hε_pos hε_le1 ((min_le_right 1 B.c₀).trans ((B.hg₀_ge _).trans (Real.le_norm_self _)))
      hC_ge1 fun i _ hi ↦ ?_
    calc ‖iteratedFDeriv ℝ i (fun p₂' ↦ B.g₀ (toContElem p₂' z₂ a₂)) p₂‖ ≤ B.mAvg i :=
          B.hg₀_deriv i z₂ a₂ p₂
      _ ≤ ∑ t ∈ Finset.range (j + 1), B.mAvg t :=
          Finset.single_le_sum (fun t _ ↦ B.hM_g_nn t) (Finset.mem_range.2 (by omega))
      _ ≤ C_der := by linarith
  choose B_inv hB_inv_nn hB_inv using hinv_bd
  have hslice_eq : ∀ z a,
      (fun p : ContPart n₁ m₁ ↦ ϕFun (toContElem p z a)) =
      fun p ↦ (Complex.ofRealCLM (B.χ₀ (toContElem p z a))) *
        ((ψ.lift (S.d (z, a)).1 (S.d (z, a)).2 (S.L p + S.c (z, a))) *
          Complex.ofRealCLM (B.g₀ (toContElem (S.L p + S.c (z, a))
            (S.d (z, a)).1 (S.d (z, a)).2))⁻¹) := fun z a ↦ by
    funext p
    have hq_pt := S.hLift p z a
    change (B.χ₀ (toContElem p z a) : ℂ) * (ψ (q (toContElem p z a)) *
      ((B.g₀ (q (toContElem p z a)) : ℂ))⁻¹) = _
    rw [hq_pt, Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, ψ.lift_apply, Complex.ofReal_inv]
  have hsmooth : ∀ z a, ContDiff ℝ ∞ (fun p : ContPart n₁ m₁ ↦ ϕFun (toContElem p z a)) := by
    intro z a; rw [hslice_eq z a]
    have h1 : ContDiff ℝ ∞ (fun p : ContPart n₁ m₁ ↦ Complex.ofRealCLM (B.χ₀ (toContElem p z a))) :=
      Complex.ofRealCLM.contDiff.comp (B.hχ₀_slice z a)
    have h2 : ContDiff ℝ ∞ (fun p : ContPart n₁ m₁ ↦
        ψ.lift (S.d (z, a)).1 (S.d (z, a)).2 (S.L p + S.c (z, a))) :=
      (ψ.smooth_lift _ _).comp (S.L.contDiff.add contDiff_const)
    have h3 : ContDiff ℝ ∞ (fun p : ContPart n₁ m₁ ↦
        Complex.ofRealCLM (B.g₀ (toContElem (S.L p + S.c (z, a))
          (S.d (z, a)).1 (S.d (z, a)).2))⁻¹) := by
      have hg_cd : ContDiff ℝ ∞ (fun p : ContPart n₁ m₁ ↦
          B.g₀ (toContElem (S.L p + S.c (z, a)) (S.d (z, a)).1 (S.d (z, a)).2)) :=
        (B.hg₀_slice _ _).comp (S.L.contDiff.add contDiff_const)
      exact Complex.ofRealCLM.contDiff.comp (hg_cd.inv fun p ↦ (lt_of_lt_of_le B.hc₀
        (B.hg₀_ge _)).ne')
    exact h1.mul (h2.mul h3)
  have hdecay : ∀ k n : ℕ, ∃ C : ℝ, ∀ x θ z a,
      elemWeight x z ^ k *
        ‖iteratedFDeriv ℝ n (fun p : ContPart n₁ m₁ ↦ ϕFun (toContElem p z a)) (x, θ)‖ ≤ C := by
    intro k n
    let D₁ : ℕ → ℝ := fun i ↦ ‖Complex.ofRealCLM‖ * B.mCutoff i
    let D₂ : ℕ → ℝ := fun i ↦
      ∑ t ∈ Finset.range (i + 1), ↑(i.choose t) *
        (ψ.cSeminorm k t * ‖S.L‖ ^ t) * (‖Complex.ofRealCLM‖ * ‖S.L‖ ^ (i - t) * B_inv (i - t))
    let C_tot : ℝ := B.cSupp ^ k * ∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * D₁ i * D₂ (n - i)
    refine ⟨C_tot, fun x θ z a ↦ ?_⟩
    by_cases hsupp : (x, θ) ∈ tsupport (fun p' : ContPart n₁ m₁ ↦ B.χ₀ (toContElem p' z a))
    · let z₂ := (S.d (z, a)).1; let a₂ := (S.d (z, a)).2
      let f₁ : ContPart n₁ m₁ → ℂ := fun p ↦ Complex.ofRealCLM (B.χ₀ (toContElem p z a))
      let f₂ : ContPart n₁ m₁ → ℂ := fun p ↦ ψ.lift z₂ a₂ (S.L p + S.c (z, a))
      let f₃ : ContPart n₁ m₁ → ℂ :=
        fun p ↦ Complex.ofRealCLM (B.g₀ (toContElem (S.L p + S.c (z, a)) z₂ a₂))⁻¹
      have hf₁_cd : ContDiff ℝ ∞ f₁ := Complex.ofRealCLM.contDiff.comp (B.hχ₀_slice z a)
      have hf₂_cd : ContDiff ℝ ∞ f₂ := (ψ.smooth_lift z₂ a₂).comp (S.L.contDiff.add contDiff_const)
      have hf₃_cd : ContDiff ℝ ∞ f₃ :=
        Complex.ofRealCLM.contDiff.comp (((B.hg₀_slice z₂ a₂).comp
          (S.L.contDiff.add contDiff_const)).inv fun p ↦ (lt_of_lt_of_le B.hc₀ (B.hg₀_ge _)).ne')
      have hf₁_bd : ∀ i : ℕ, ‖iteratedFDeriv ℝ i f₁ (x, θ)‖ ≤ D₁ i := fun i ↦ by
        have hcomp := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
          ((B.hχ₀_slice z a).contDiffAt (x := (x, θ))) (n := i) (mod_cast le_top)
        refine hcomp.trans (mul_le_mul_of_nonneg_left (B.hχ₀_deriv i z a (x, θ)) (norm_nonneg _))
      have hf₂_bd : ∀ i : ℕ,
          elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k * ‖iteratedFDeriv ℝ i f₂ (x, θ)‖ ≤
            ψ.cSeminorm k i * ‖S.L‖ ^ i := fun i ↦ by
        have hcomp : f₂ = (fun w : ContPart n₂ m₂ ↦ ψ.lift z₂ a₂ (w + S.c (z, a))) ∘ S.L := rfl
        rw [hcomp]
        have hcd : ContDiff ℝ ∞ (fun w : ContPart n₂ m₂ ↦ ψ.lift z₂ a₂ (w + S.c (z, a))) :=
          (ψ.smooth_lift z₂ a₂).comp (contDiff_id.add contDiff_const)
        have hder := S.L.norm_iteratedFDeriv_comp_right_le hcd (x, θ) (i := i) (mod_cast le_top)
        rw [iteratedFDeriv_comp_add_right (f := ψ.lift z₂ a₂) i (S.c (z, a)) (S.L (x, θ))] at hder
        have hw0 : 0 ≤ elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k :=
          pow_nonneg (elemWeight_nonneg _ _) k
        have hsem := ψ.le_seminorm k i (S.L (x, θ) + S.c (z, a)).1
          (S.L (x, θ) + S.c (z, a)).2 z₂ a₂
        calc elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k *
              ‖iteratedFDeriv ℝ i ((fun w ↦ ψ.lift z₂ a₂ (w + S.c (z, a))) ∘ S.L) (x, θ)‖
            ≤ elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k *
                (‖iteratedFDeriv ℝ i (ψ.lift z₂ a₂) (S.L (x, θ) + S.c (z, a))‖ * ‖S.L‖ ^ i) :=
              mul_le_mul_of_nonneg_left hder hw0
          _ = (elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k *
                ‖iteratedFDeriv ℝ i (ψ.lift z₂ a₂) (S.L (x, θ) + S.c (z, a))‖) * ‖S.L‖ ^ i := by
              ring
          _ ≤ ψ.cSeminorm k i * ‖S.L‖ ^ i :=
              mul_le_mul_of_nonneg_right hsem (pow_nonneg (norm_nonneg _) i)
      have hf₃_bd : ∀ i : ℕ,
          ‖iteratedFDeriv ℝ i f₃ (x, θ)‖ ≤ ‖Complex.ofRealCLM‖ * ‖S.L‖ ^ i * B_inv i := by
        intro i
        have hg_inv_cd : ContDiff ℝ ∞ (fun p : ContPart n₁ m₁ ↦
            (B.g₀ (toContElem (S.L p + S.c (z, a)) z₂ a₂))⁻¹) :=
          ((B.hg₀_slice z₂ a₂).comp (S.L.contDiff.add contDiff_const)).inv
            fun p ↦ (lt_of_lt_of_le B.hc₀ (B.hg₀_ge _)).ne'
        have hcomp := Complex.ofRealCLM.norm_iteratedFDeriv_comp_left
          (hg_inv_cd.contDiffAt (x := (x, θ))) (n := i) (mod_cast le_top)
        have hcomp2 : (fun p : ContPart n₁ m₁ ↦
            (B.g₀ (toContElem (S.L p + S.c (z, a)) z₂ a₂))⁻¹) =
            (fun w : ContPart n₂ m₂ ↦
              (B.g₀ (toContElem (w + S.c (z, a)) z₂ a₂))⁻¹) ∘ S.L := rfl
        have hg_inv_cd2 : ContDiff ℝ ∞ (fun w : ContPart n₂ m₂ ↦
            (B.g₀ (toContElem (w + S.c (z, a)) z₂ a₂))⁻¹) :=
          ((B.hg₀_slice z₂ a₂).comp (contDiff_id.add contDiff_const)).inv
            fun w ↦ (lt_of_lt_of_le B.hc₀ (B.hg₀_ge _)).ne'
        have hder2 := S.L.norm_iteratedFDeriv_comp_right_le hg_inv_cd2 (x, θ)
          (i := i) (mod_cast le_top)
        rw [← hcomp2] at hder2
        rw [iteratedFDeriv_comp_add_right
          (f := fun w : ContPart n₂ m₂ ↦ (B.g₀ (toContElem w z₂ a₂))⁻¹)
          i (S.c (z, a)) (S.L (x, θ))] at hder2
        have hB' : ‖iteratedFDeriv ℝ i (fun w : ContPart n₂ m₂ ↦
              (B.g₀ (toContElem w z₂ a₂))⁻¹) (S.L (x, θ) + S.c (z, a))‖ ≤ B_inv i :=
          hB_inv i z₂ a₂ (S.L (x, θ) + S.c (z, a))
        calc ‖iteratedFDeriv ℝ i f₃ (x, θ)‖
            ≤ ‖Complex.ofRealCLM‖ *
                ‖iteratedFDeriv ℝ i (fun p : ContPart n₁ m₁ ↦
                  (B.g₀ (toContElem (S.L p + S.c (z, a)) z₂ a₂))⁻¹) (x, θ)‖ := hcomp
          _ ≤ ‖Complex.ofRealCLM‖ * (B_inv i * ‖S.L‖ ^ i) :=
              mul_le_mul_of_nonneg_left (hder2.trans (mul_le_mul_of_nonneg_right hB'
                (pow_nonneg (norm_nonneg _) i))) (norm_nonneg _)
          _ = ‖Complex.ofRealCLM‖ * ‖S.L‖ ^ i * B_inv i := by ring
      have hf₂₃_bd : ∀ j : ℕ,
          elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k *
            ‖iteratedFDeriv ℝ j (fun p ↦ f₂ p * f₃ p) (x, θ)‖ ≤ D₂ j := fun j ↦ by
        have hmul := norm_iteratedFDeriv_mul_le hf₂_cd hf₃_cd (x, θ) (n := j) (mod_cast le_top)
        have hw_nn : 0 ≤ elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k :=
          pow_nonneg (elemWeight_nonneg _ _) k
        calc elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k *
              ‖iteratedFDeriv ℝ j (fun p ↦ f₂ p * f₃ p) (x, θ)‖
            ≤ elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k *
                ∑ t ∈ Finset.range (j + 1), (j.choose t : ℝ) *
                  ‖iteratedFDeriv ℝ t f₂ (x, θ)‖ * ‖iteratedFDeriv ℝ (j - t) f₃ (x, θ)‖ :=
              mul_le_mul_of_nonneg_left hmul hw_nn
          _ = ∑ t ∈ Finset.range (j + 1), (j.choose t : ℝ) *
                (elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k * ‖iteratedFDeriv ℝ t f₂ (x, θ)‖) *
                ‖iteratedFDeriv ℝ (j - t) f₃ (x, θ)‖ := by
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ ↦ by ring
          _ ≤ ∑ t ∈ Finset.range (j + 1), (j.choose t : ℝ) *
                (ψ.cSeminorm k t * ‖S.L‖ ^ t) *
                (‖Complex.ofRealCLM‖ * ‖S.L‖ ^ (j - t) * B_inv (j - t)) := by
              refine Finset.sum_le_sum fun t _ ↦ ?_
              have h1 := hf₂_bd t
              have h2 := hf₃_bd (j - t)
              have hnn2 : 0 ≤ ψ.cSeminorm k t * ‖S.L‖ ^ t :=
                mul_nonneg (apply_nonneg _ _) (pow_nonneg (norm_nonneg _) t)
              exact mul_le_mul (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)) h2
                (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) hnn2)
      have hw_le : elemWeight x z ^ k ≤
          B.cSupp ^ k * elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k := by
        have h1 := B.hχ₀_supp z a (x, θ) hsupp
        have hlift := S.hLift (x, θ) z a
        have hfst : (q (toContElem (x, θ) z a)).1 = (S.L (x, θ) + S.c (z, a)).1 :=
          congrArg Prod.fst hlift
        have hz : (q (toContElem (x, θ) z a)).2.2.1 = z₂ :=
          congrArg (fun u ↦ u.2.2.1) hlift
        rw [hfst, hz] at h1
        rw [← mul_pow]
        exact pow_le_pow_left₀ (elemWeight_nonneg _ _) h1 k
      have hmul := norm_iteratedFDeriv_mul_le hf₁_cd (hf₂_cd.mul hf₃_cd) (x, θ)
        (n := n) (mod_cast le_top)
      rw [hslice_eq z a]
      calc elemWeight x z ^ k *
            ‖iteratedFDeriv ℝ n (fun p ↦ f₁ p * (f₂ p * f₃ p)) (x, θ)‖
          ≤ (B.cSupp ^ k * elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k) *
              ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i f₁ (x, θ)‖ *
                ‖iteratedFDeriv ℝ (n - i) (fun p ↦ f₂ p * f₃ p) (x, θ)‖ :=
            mul_le_mul hw_le hmul (norm_nonneg _)
              (mul_nonneg (pow_nonneg (by linarith [B.hC_supp]) k)
                (pow_nonneg (elemWeight_nonneg _ _) k))
        _ = B.cSupp ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i f₁ (x, θ)‖ *
              (elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k *
                ‖iteratedFDeriv ℝ (n - i) (fun p ↦ f₂ p * f₃ p) (x, θ)‖) := by
            rw [mul_assoc, Finset.mul_sum]; congr 1
            exact Finset.sum_congr rfl fun i _ ↦ by ring
        _ ≤ B.cSupp ^ k * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * D₁ i * D₂ (n - i) := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_)
              (pow_nonneg (by linarith [B.hC_supp]) k)
            have hD10 : 0 ≤ D₁ i := mul_nonneg (norm_nonneg _) (B.hM_χ_nn i)
            have h230 : 0 ≤ elemWeight (S.L (x, θ) + S.c (z, a)).1 z₂ ^ k *
                ‖iteratedFDeriv ℝ (n - i) (fun p ↦ f₂ p * f₃ p) (x, θ)‖ :=
              mul_nonneg (pow_nonneg (elemWeight_nonneg _ _) k) (norm_nonneg _)
            rw [mul_assoc _ (D₁ i), mul_assoc _ ‖iteratedFDeriv ℝ i f₁ (x, θ)‖]
            exact mul_le_mul_of_nonneg_left (mul_le_mul (hf₁_bd i) (hf₂₃_bd (n - i)) h230 hD10)
              (Nat.cast_nonneg _)
        _ = C_tot := rfl
    · have hzero : (fun p : ContPart n₁ m₁ ↦ ϕFun (toContElem p z a)) =ᶠ[𝓝 (x, θ)]
          fun _ ↦ 0 := by
        have hnot : (x, θ) ∈ (tsupport (fun p' : ContPart n₁ m₁ ↦ B.χ₀ (toContElem p' z a)))ᶜ :=
          hsupp
        filter_upwards [(isClosed_tsupport _).isOpen_compl.mem_nhds hnot] with p' hp'
        have h0 : B.χ₀ (toContElem p' z a) = 0 :=
          image_eq_zero_of_notMem_tsupport
            (f := fun p'' : ContPart n₁ m₁ ↦ B.χ₀ (toContElem p'' z a)) hp'
        simp [ϕFun, h0]
      rw [iteratedFDeriv_eq_of_eventuallyEq hzero n, iteratedFDeriv_zero_fun, norm_zero, mul_zero]
      have hB_inv0 : ∀ t, 0 ≤ D₂ t := fun t ↦ Finset.sum_nonneg fun s _ ↦
        mul_nonneg (mul_nonneg (Nat.cast_nonneg _)
          (mul_nonneg (apply_nonneg _ _) (pow_nonneg (norm_nonneg _) _)))
          (mul_nonneg (mul_nonneg (norm_nonneg _) (pow_nonneg (norm_nonneg _) _))
            (hB_inv_nn _))
      have hD10 : ∀ t, 0 ≤ D₁ t := fun t ↦ mul_nonneg (norm_nonneg _) (B.hM_χ_nn t)
      have hsum_nn : 0 ≤ ∑ i ∈ Finset.range (n + 1), ↑(n.choose i) * D₁ i * D₂ (n - i) :=
        Finset.sum_nonneg fun i _ ↦
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hD10 i)) (hB_inv0 _)
      exact mul_nonneg (pow_nonneg (by linarith [B.hC_supp]) k) hsum_nn
  let ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁ := ⟨ϕFun, hsmooth, hdecay⟩
  refine ⟨ϕ, ElemLieSchwartz.ext fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := hq_surj y
  rw [elemQuotientAverageCLM_apply, elemQuotientAverage_apply]
  have hfn : (fun h : q.toAddMonoidHom.ker ↦ ϕ (h.1 + x)) =
      fun h : q.toAddMonoidHom.ker ↦
        (ψ (q x) * ((B.g₀ (q x) : ℂ))⁻¹) * (B.χ₀ (h.1 + x) : ℂ) := funext fun h ↦ by
    have hq_hx : q (h.1 + x) = q x := by
      rw [map_add, show q h.1 = 0 from AddMonoidHom.mem_ker.1 h.2, zero_add]
    change (B.χ₀ (h.1 + x) : ℂ) * (ψ (q (h.1 + x)) * ((B.g₀ (q (h.1 + x)) : ℂ))⁻¹) = _
    rw [hq_hx]; ring
  rw [hfn, integral_const_mul]
  have heq_g : ∫ h : q.toAddMonoidHom.ker, (B.χ₀ (h.1 + x) : ℂ) ∂μK = (B.g₀ (q x) : ℂ) := by
    have hc := Complex.ofRealCLM.integral_comp_comm (B.hg₀_eq x).1
    change ∫ h : q.toAddMonoidHom.ker, (B.χ₀ (h.1 + x) : ℂ) ∂μK =
      Complex.ofRealCLM (∫ h : q.toAddMonoidHom.ker, B.χ₀ (h.1 + x) ∂μK) at hc
    rw [hc, (B.hg₀_eq x).2]; rfl
  rw [heq_g]
  have hg_ne : (B.g₀ (q x) : ℂ) ≠ 0 := by
    exact_mod_cast (lt_of_lt_of_le B.hc₀ (B.hg₀_ge (q x))).ne'
  rw [mul_assoc, inv_mul_cancel₀ hg_ne, mul_one]

end Surjectivity

/-! ### 5. Multiplicative elementary quotient averaging -/

section MultiplicativeQuotientAverage

private def ofAddHomeomorph (α : Type*) [TopologicalSpace α] : α ≃ₜ Multiplicative α :=
  ⟨Multiplicative.ofAdd, continuous_ofAdd, continuous_toAdd⟩

/-- Convert a continuous multiplicative homomorphism between `Multiplicative` groups into a
continuous additive homomorphism between the underlying additive groups. -/
@[expose] def mulToAddContinuousHom {H₁ H₂ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [AddCommGroup H₂] [TopologicalSpace H₂]
    (q : Multiplicative H₁ →ₜ* Multiplicative H₂) : H₁ →ₜ+ H₂ where
  toFun x := (q (Multiplicative.ofAdd x)).toAdd
  map_zero' := by simp
  map_add' x y := by simp [ofAdd_add, map_mul, toAdd_mul]
  continuous_toFun := continuous_toAdd.comp (q.continuous.comp continuous_ofAdd)

@[simp]
theorem mulToAddContinuousHom_apply {H₁ H₂ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [AddCommGroup H₂] [TopologicalSpace H₂]
    (q : Multiplicative H₁ →ₜ* Multiplicative H₂) (x : H₁) :
    mulToAddContinuousHom q x = (q (Multiplicative.ofAdd x)).toAdd :=
  rfl

private def mulKerHomeomorph {H₁ H₂ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [AddCommGroup H₂] [TopologicalSpace H₂]
    (q : Multiplicative H₁ →ₜ* Multiplicative H₂) :
    q.toMonoidHom.ker ≃ₜ (mulToAddContinuousHom q).toAddMonoidHom.ker where
  toFun x := ⟨x.1.toAdd, by
    rw [AddMonoidHom.mem_ker]; change (q (Multiplicative.ofAdd x.1.toAdd)).toAdd = 0
    rw [ofAdd_toAdd, show q x.1 = 1 from MonoidHom.mem_ker.1 x.2, toAdd_one]⟩
  invFun y := ⟨Multiplicative.ofAdd y.1, by
    rw [MonoidHom.mem_ker]
    apply Multiplicative.toAdd.injective
    exact (AddMonoidHom.mem_ker.1 y.2).trans toAdd_one.symm⟩
  left_inv _ := Subtype.ext rfl
  right_inv _ := Subtype.ext rfl
  continuous_toFun := (continuous_toAdd.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_ofAdd.comp continuous_subtype_val).subtype_mk _

private def mulKerMeasurableEquiv {H₁ H₂ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [MeasurableSpace H₁]
    [AddCommGroup H₂] [TopologicalSpace H₂]
    (q : Multiplicative H₁ →ₜ* Multiplicative H₂) :
    q.toMonoidHom.ker ≃ᵐ (mulToAddContinuousHom q).toAddMonoidHom.ker where
  toEquiv := (mulKerHomeomorph q).toEquiv
  measurable_toFun := (measurable_id.comp measurable_subtype_coe).subtype_mk
  measurable_invFun := (measurable_id.comp measurable_subtype_coe).subtype_mk

private lemma mulKerMeasure_addLeftInvariant {H₁ H₂ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [IsTopologicalAddGroup H₁]
    [MeasurableSpace H₁] [BorelSpace H₁]
    [AddCommGroup H₂] [TopologicalSpace H₂]
    (q : Multiplicative H₁ →ₜ* Multiplicative H₂)
    (μK : Measure q.toMonoidHom.ker) [μK.IsMulLeftInvariant] :
    (Measure.map (mulKerMeasurableEquiv q) μK).IsAddLeftInvariant := ⟨fun a ↦ by
  let _ : BorelSpace q.toMonoidHom.ker := Subtype.borelSpace _
  let _ : BorelSpace (mulToAddContinuousHom q).toAddMonoidHom.ker := Subtype.borelSpace _
  let _ : MeasurableAdd (mulToAddContinuousHom q).toAddMonoidHom.ker := ContinuousAdd.measurableAdd
  let _ : MeasurableMul q.toMonoidHom.ker := ContinuousMul.measurableMul
  let e := mulKerMeasurableEquiv q
  have hcomm : (a + ·) ∘ e = e ∘ (e.symm a * ·) := funext fun h ↦ by
    apply Subtype.ext; change a.1 + h.1.toAdd = (e.symm a * h).1.toAdd
    change a.1 + h.1.toAdd = (Multiplicative.ofAdd a.1 * h.1).toAdd
    rw [toAdd_mul, toAdd_ofAdd]
  rw [Measure.map_map (MeasurableAdd.measurable_const_add a) e.measurable, hcomm,
    ← Measure.map_map e.measurable (MeasurableMul.measurable_const_mul (e.symm a)),
    Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩

private lemma mulKerMeasure_finiteOnCompacts {H₁ H₂ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [T2Space H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [AddCommGroup H₂] [TopologicalSpace H₂]
    (q : Multiplicative H₁ →ₜ* Multiplicative H₂)
    (μK : Measure q.toMonoidHom.ker) [IsFiniteMeasureOnCompacts μK] :
    IsFiniteMeasureOnCompacts (Measure.map (mulKerMeasurableEquiv q) μK) := ⟨fun K hK ↦ by
  let eH := mulKerHomeomorph q
  let eM := mulKerMeasurableEquiv q
  have hK_closed : IsClosed K := hK.isClosed
  have _ : BorelSpace (mulToAddContinuousHom q).toAddMonoidHom.ker := Subtype.borelSpace _
  rw [Measure.map_apply eM.measurable hK_closed.measurableSet]
  have hpre : eM ⁻¹' K = eH ⁻¹' K := rfl
  rw [hpre]
  exact (eH.isCompact_preimage.mpr hK).measure_lt_top⟩

private lemma mulKerMeasure_openPos {H₁ H₂ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [MeasurableSpace H₁] [BorelSpace H₁]
    [AddCommGroup H₂] [TopologicalSpace H₂]
    (q : Multiplicative H₁ →ₜ* Multiplicative H₂)
    (μK : Measure q.toMonoidHom.ker) [μK.IsOpenPosMeasure] :
    (Measure.map (mulKerMeasurableEquiv q) μK).IsOpenPosMeasure := ⟨fun U hU ⟨y, hy⟩ ↦ by
  let eH := mulKerHomeomorph q
  let eM := mulKerMeasurableEquiv q
  have _ : BorelSpace (mulToAddContinuousHom q).toAddMonoidHom.ker := Subtype.borelSpace _
  rw [Measure.map_apply eM.measurable hU.measurableSet]
  have hpre : eM ⁻¹' U = eH ⁻¹' U := rfl
  rw [hpre]
  exact (hU.preimage eH.continuous).measure_ne_zero μK ⟨eH.symm y, by simpa using hy⟩⟩

private lemma isOpenMap_mulToAddContinuousHom {H₁ H₂ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [AddCommGroup H₂] [TopologicalSpace H₂]
    (q : Multiplicative H₁ →ₜ* Multiplicative H₂) (hq_open : IsOpenMap q) :
    IsOpenMap (mulToAddContinuousHom q) :=
  ((ofAddHomeomorph _).symm.isOpenMap.comp (hq_open.comp (ofAddHomeomorph _).isOpenMap))

private lemma surjective_mulToAddContinuousHom {H₁ H₂ : Type*}
    [AddCommGroup H₁] [TopologicalSpace H₁] [AddCommGroup H₂] [TopologicalSpace H₂]
    (q : Multiplicative H₁ →ₜ* Multiplicative H₂) (hq_surj : Function.Surjective q) :
    Function.Surjective (mulToAddContinuousHom q) :=
  Multiplicative.toAdd.surjective.comp (hq_surj.comp Multiplicative.ofAdd.surjective)

/-- Continuous `ℂ`-linear fiber averaging map on elementary Schwartz spaces along the kernel of
a continuous, open, surjective multiplicative homomorphism `q`. -/
def elemMulQuotientAverageCLM {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : Multiplicative (ElemLieModel n₁ m₁ r₁ F₁) →ₜ*
      Multiplicative (ElemLieModel n₂ m₂ r₂ F₂))
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (μK : Measure q.toMonoidHom.ker) [μK.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μK] :
    ElemLieSchwartz n₁ m₁ r₁ F₁ →L[ℂ] ElemLieSchwartz n₂ m₂ r₂ F₂ :=
  let _ : BorelSpace (ElemLieModel n₁ m₁ r₁ F₁) := borelSpace_elemAbelianModel n₁ m₁ r₁ F₁
  let _ : Measure.IsAddLeftInvariant (Measure.map (mulKerMeasurableEquiv q) μK) :=
    mulKerMeasure_addLeftInvariant q μK
  let _ : IsFiniteMeasureOnCompacts (Measure.map (mulKerMeasurableEquiv q) μK) :=
    mulKerMeasure_finiteOnCompacts q μK
  elemQuotientAverageCLM (mulToAddContinuousHom q)
    (isOpenMap_mulToAddContinuousHom q hq_open) (surjective_mulToAddContinuousHom q hq_surj)
    (Measure.map (mulKerMeasurableEquiv q) μK)

/-- Evaluation formula for `elemMulQuotientAverageCLM`. -/
@[simp, grind =]
theorem elemMulQuotientAverageCLM_apply {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : Multiplicative (ElemLieModel n₁ m₁ r₁ F₁) →ₜ*
      Multiplicative (ElemLieModel n₂ m₂ r₂ F₂))
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (μK : Measure q.toMonoidHom.ker) [μK.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μK]
    (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) (x : Multiplicative (ElemLieModel n₁ m₁ r₁ F₁)) :
    elemMulQuotientAverageCLM q hq_open hq_surj μK ϕ (q x).toAdd =
      ∫ h : q.toMonoidHom.ker, ϕ (h.1 * x).toAdd ∂μK := by
  let _ : BorelSpace (ElemLieModel n₁ m₁ r₁ F₁) := borelSpace_elemAbelianModel n₁ m₁ r₁ F₁
  let _ : Measure.IsAddLeftInvariant (Measure.map (mulKerMeasurableEquiv q) μK) :=
    mulKerMeasure_addLeftInvariant q μK
  let _ : IsFiniteMeasureOnCompacts (Measure.map (mulKerMeasurableEquiv q) μK) :=
    mulKerMeasure_finiteOnCompacts q μK
  have hqx : (q x).toAdd = mulToAddContinuousHom q x.toAdd := by
    rw [mulToAddContinuousHom_apply, ofAdd_toAdd]
  dsimp only [elemMulQuotientAverageCLM]
  rw [hqx, elemQuotientAverageCLM_apply, elemQuotientAverage_apply]
  rw [integral_map_equiv (mulKerMeasurableEquiv q)]
  refine integral_congr_ae (.of_forall fun h ↦ ?_)
  rfl

/-- Compatibility of `elemMulQuotientAverageCLM` with `WeilQuotient.quotientAverage`. -/
theorem elemMulQuotientAverageCLM_quotientAverage {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : Multiplicative (ElemLieModel n₁ m₁ r₁ F₁) →ₜ*
      Multiplicative (ElemLieModel n₂ m₂ r₂ F₂))
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (μK : Measure q.toMonoidHom.ker) [MeasurableMul q.toMonoidHom.ker]
    [μK.IsMulLeftInvariant] [IsFiniteMeasureOnCompacts μK]
    (ϕ : ElemLieSchwartz n₁ m₁ r₁ F₁) (x : Multiplicative (ElemLieModel n₁ m₁ r₁ F₁)) :
    elemMulQuotientAverageCLM q hq_open hq_surj μK ϕ (q x).toAdd =
      quotientAverage μK (fun y ↦ ϕ y.toAdd) (QuotientGroup.mk x) := by
  rw [elemMulQuotientAverageCLM_apply, quotientAverage_mk]

/-- Surjectivity of `elemMulQuotientAverageCLM` onto `ElemLieSchwartz n₂ m₂ r₂ F₂`. -/
theorem elemMulQuotientAverageCLM_surjective {n₁ m₁ r₁ n₂ m₂ r₂ : ℕ} {F₁ F₂ : Type*}
    [AddCommGroup F₁] [Fintype F₁] [TopologicalSpace F₁] [DiscreteTopology F₁]
    [MeasurableSpace F₁] [BorelSpace F₁]
    [AddCommGroup F₂] [Fintype F₂] [TopologicalSpace F₂] [DiscreteTopology F₂]
    (q : Multiplicative (ElemLieModel n₁ m₁ r₁ F₁) →ₜ*
      Multiplicative (ElemLieModel n₂ m₂ r₂ F₂))
    (hq_open : IsOpenMap q) (hq_surj : Function.Surjective q)
    (μK : Measure q.toMonoidHom.ker) [μK.IsHaarMeasure] :
    Function.Surjective (elemMulQuotientAverageCLM q hq_open hq_surj μK) := by
  let _ : BorelSpace (ElemLieModel n₁ m₁ r₁ F₁) := borelSpace_elemAbelianModel n₁ m₁ r₁ F₁
  let _ : BorelSpace (mulToAddContinuousHom q).toAddMonoidHom.ker := Subtype.borelSpace _
  let _ : Measure.IsAddLeftInvariant (Measure.map (mulKerMeasurableEquiv q) μK) :=
    mulKerMeasure_addLeftInvariant q μK
  let _ : IsFiniteMeasureOnCompacts (Measure.map (mulKerMeasurableEquiv q) μK) :=
    mulKerMeasure_finiteOnCompacts q μK
  let _ : Measure.IsOpenPosMeasure (Measure.map (mulKerMeasurableEquiv q) μK) :=
    mulKerMeasure_openPos q μK
  have _ : (Measure.map (mulKerMeasurableEquiv q) μK).IsAddHaarMeasure := {}
  exact elemQuotientAverageCLM_surjective (mulToAddContinuousHom q)
    (isOpenMap_mulToAddContinuousHom q hq_open) (surjective_mulToAddContinuousHom q hq_surj)
    (Measure.map (mulKerMeasurableEquiv q) μK)

end MultiplicativeQuotientAverage

end SchwartzBruhat
