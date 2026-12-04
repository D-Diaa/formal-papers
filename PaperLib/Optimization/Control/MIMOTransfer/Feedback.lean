/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Optimization.Control.MIMOTransfer.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Nonsingular

/-!
# MIMO Feedback Stability, Para-Hermitian Projection, L2 Inner Product, and Blaschke Quotients

Virtual feedback interconnection matrices, Gang-of-Four sensitivity transfer matrices, internal
feedback stability, and linear fractional transformation (LFT) closed-loop reduction over
`RatFunc ℝ`; the para-Hermitian involution `PaperLib.RatFunc.compNeg` and
`PaperLib.Matrix.paraConj`, frequency-wise orthogonal projection `PaperLib.Matrix.pwProj` and
residual `PaperLib.Matrix.pwRes` for full column-rank rational matrices, the frequency-domain
$L_2(i\mathbb{R})$ inner product `PaperLib.RatFunc.vecL2Inner` with Cauchy--Lorentz integrals;
and RHP polynomial Blaschke quotients `PaperLib.Polynomial.rhpMirror` and
`PaperLib.RatFunc.blaschkeRat`.

## Main declarations

* Feedback, Gang-of-Four, internal stability, and LFT:
  `PaperLib.Matrix.feedbackLoopMat`, `PaperLib.Matrix.feedbackLoopMat_def`,
  `PaperLib.Matrix.feedbackLoopMat_apply`, `PaperLib.Matrix.inputSensitivity`,
  `PaperLib.Matrix.inputSensitivity_def`, `PaperLib.Matrix.outputSensitivity`,
  `PaperLib.Matrix.outputSensitivity_def`, `PaperLib.Matrix.inputCompSensitivity`,
  `PaperLib.Matrix.inputCompSensitivity_def`, `PaperLib.Matrix.outputCompSensitivity`,
  `PaperLib.Matrix.outputCompSensitivity_def`, `PaperLib.Matrix.IsInternallyStableFeedback`,
  `PaperLib.Matrix.isInternallyStableFeedback_def`, `PaperLib.Matrix.isUnit_one_add_mul_comm`,
  `PaperLib.Matrix.isUnit_feedbackLoopMat_iff`,
  `PaperLib.Matrix.inv_feedbackLoopMat_eq_fromBlocks`,
  `PaperLib.Matrix.isInternallyStableFeedback_iff`,
  `PaperLib.Matrix.one_sub_outputCompSensitivity`, `PaperLib.Matrix.lftClosedLoop`,
  `PaperLib.Matrix.lftClosedLoop_def`, `PaperLib.Matrix.lftClosedLoop_eq_mul_outputSensitivity`.
* Para-Hermitian conjugation, frequency-wise projection, and $L_2(i\mathbb{R})$ inner product:
  `PaperLib.RatFunc.compNeg`, `PaperLib.RatFunc.compNeg_X`, `PaperLib.RatFunc.compNeg_C`,
  `PaperLib.RatFunc.compNeg_compNeg`, `PaperLib.RatFunc.compNeg_evalℂ_imag`,
  `PaperLib.RatFunc.IsRLInfty.compNeg`, `PaperLib.RatFunc.IsRL2.compNeg`,
  `PaperLib.Matrix.paraConj`, `PaperLib.Matrix.paraConj_def`, `PaperLib.Matrix.paraConj_apply`,
  `PaperLib.Matrix.paraConj_paraConj`, `PaperLib.Matrix.paraConj_mul`,
  `PaperLib.Matrix.paraConj_inv`, `PaperLib.Matrix.evalℂ_paraConj_imag`,
  `PaperLib.Matrix.isUnit_paraConj_mul_of_rank_eq`, `PaperLib.Matrix.pwProj`,
  `PaperLib.Matrix.pwProj_def`, `PaperLib.Matrix.pwRes`, `PaperLib.Matrix.pwRes_def`,
  `PaperLib.Matrix.pwProj_mul_self_left`, `PaperLib.Matrix.pwProj_mul_pwProj`,
  `PaperLib.Matrix.paraConj_pwProj`, `PaperLib.Matrix.pwProj_mulVec_of_mem_range`,
  `PaperLib.Matrix.pwRes_eq_zero_of_mem_range`, `PaperLib.Matrix.paraConj_mulVec_pwRes`,
  `PaperLib.RatFunc.vecL2Inner`, `PaperLib.RatFunc.vecL2Inner_def`,
  `PaperLib.RatFunc.vecL2Inner_conj_symm`, `PaperLib.RatFunc.vecL2Inner_self_nonneg`,
  `PaperLib.RatFunc.vecL2Inner_pwRes_col_eq_zero`,
  `PaperLib.RatFunc.vecL2Inner_X_add_one_inv_self`,
  `PaperLib.RatFunc.vecL2Inner_X_add_one_inv_X_add_two_inv`.
* RHP Blaschke quotients:
  `PaperLib.Polynomial.rhpMirror`, `PaperLib.Polynomial.rhpMirror_def`,
  `PaperLib.Polynomial.rhpMirror_monic`, `PaperLib.Polynomial.rhpMirror_ne_zero`,
  `PaperLib.Polynomial.eval_map_rhpMirror_ne_zero_of_re_nonneg`,
  `PaperLib.RatFunc.blaschkeRat`, `PaperLib.RatFunc.blaschkeRat_def`,
  `PaperLib.RatFunc.isRHInfty_blaschkeRat`, `PaperLib.RatFunc.norm_blaschkeRat_evalℂ_imag`,
  `PaperLib.RatFunc.norm_blaschkeRat_evalℂ_le_one`, `PaperLib.RatFunc.blaschkeRat_evalℂ_zero`.
-/

public section

noncomputable section

open MeasureTheory
open scoped Topology

namespace PaperLib.Matrix

open scoped _root_.Matrix

section FeedbackStability

section LoopMat
variable {p m : Type*} [DecidableEq m] [DecidableEq p]

/-- The virtual closed-loop feedback interconnection matrix `[[I, K], [-P, I]]` mapping
`(u, y)` to `(u₁, u₂)` in standard negative feedback with plant `P` and controller `K`. -/
def feedbackLoopMat (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) :
    _root_.Matrix (m ⊕ p) (m ⊕ p) (_root_.RatFunc ℝ) :=
  _root_.Matrix.fromBlocks 1 K (-P) 1
theorem feedbackLoopMat_def (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) :
    feedbackLoopMat P K = _root_.Matrix.fromBlocks 1 K (-P) 1 := by rfl
@[simp, grind =] theorem feedbackLoopMat_apply (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) (i j : m ⊕ p) :
    feedbackLoopMat P K i j = _root_.Matrix.fromBlocks 1 K (-P) 1 i j := by rfl
end LoopMat

section Sensitivities
variable {p m : Type*} [Fintype m] [Fintype p]

/-- Input sensitivity transfer matrix `S_i := (I + K * P)⁻¹`. -/
def inputSensitivity [DecidableEq m] (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) : _root_.Matrix m m (_root_.RatFunc ℝ) :=
  (1 + K * P)⁻¹
theorem inputSensitivity_def [DecidableEq m] (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) : inputSensitivity P K = (1 + K * P)⁻¹ := by rfl

/-- Output sensitivity transfer matrix `S_o := (I + P * K)⁻¹`. -/
def outputSensitivity [DecidableEq p] (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) : _root_.Matrix p p (_root_.RatFunc ℝ) :=
  (1 + P * K)⁻¹
theorem outputSensitivity_def [DecidableEq p] (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) : outputSensitivity P K = (1 + P * K)⁻¹ := by rfl

/-- Input complementary sensitivity transfer matrix `T_i := (I + K * P)⁻¹ * K * P`. -/
def inputCompSensitivity [DecidableEq m] (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) : _root_.Matrix m m (_root_.RatFunc ℝ) :=
  (1 + K * P)⁻¹ * K * P
theorem inputCompSensitivity_def [DecidableEq m] (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) :
    inputCompSensitivity P K = (1 + K * P)⁻¹ * K * P := by rfl

/-- Output complementary sensitivity transfer matrix `T_o := (I + P * K)⁻¹ * P * K`. -/
def outputCompSensitivity [DecidableEq p] (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) : _root_.Matrix p p (_root_.RatFunc ℝ) :=
  (1 + P * K)⁻¹ * P * K
theorem outputCompSensitivity_def [DecidableEq p] (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) :
    outputCompSensitivity P K = (1 + P * K)⁻¹ * P * K := by rfl

/-- Internal stability of the negative feedback interconnection `(P, K)`: `feedbackLoopMat P K` is
invertible over `_root_.RatFunc ℝ` and all entries of its inverse belong to
$\mathcal{RH}_\infty$. -/
def IsInternallyStableFeedback [DecidableEq m] [DecidableEq p]
    (P : _root_.Matrix p m (_root_.RatFunc ℝ)) (K : _root_.Matrix m p (_root_.RatFunc ℝ)) : Prop :=
  IsUnit (feedbackLoopMat P K) ∧ ∀ i j, RatFunc.IsRHInfty (((feedbackLoopMat P K)⁻¹) i j)
theorem isInternallyStableFeedback_def [DecidableEq m] [DecidableEq p]
    (P : _root_.Matrix p m (_root_.RatFunc ℝ)) (K : _root_.Matrix m p (_root_.RatFunc ℝ)) :
    IsInternallyStableFeedback P K =
      (IsUnit (feedbackLoopMat P K) ∧
        ∀ i j, RatFunc.IsRHInfty (((feedbackLoopMat P K)⁻¹) i j)) := by rfl

private theorem inv_one_add_mul_comm_aux [DecidableEq m] [DecidableEq p]
    (P : _root_.Matrix p m (_root_.RatFunc ℝ)) (K : _root_.Matrix m p (_root_.RatFunc ℝ))
    (hu : IsUnit (1 + K * P)) :
    IsUnit (1 + P * K) ∧ (1 + P * K)⁻¹ = 1 - P * (1 + K * P)⁻¹ * K := by
  let S : _root_.Matrix m m (_root_.RatFunc ℝ) := (1 + K * P)⁻¹
  let B : _root_.Matrix p p (_root_.RatFunc ℝ) := 1 - P * S * K
  have hS1 : (1 + K * P) * S = 1 :=
    _root_.Matrix.mul_nonsing_inv _ ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hS2 : S * (1 + K * P) = 1 :=
    _root_.Matrix.nonsing_inv_mul _ ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hright : (1 + P * K) * B = 1 := by
    calc (1 + P * K) * (1 - P * S * K)
        = (1 + P * K) * 1 - (1 + P * K) * (P * S * K) := _root_.Matrix.mul_sub _ _ _
      _ = 1 + P * K - P * ((1 + K * P) * S) * K := by
          simp only [_root_.Matrix.add_mul, _root_.Matrix.mul_add, _root_.Matrix.one_mul,
            _root_.Matrix.mul_one, _root_.Matrix.mul_assoc]
      _ = 1 := by rw [hS1, _root_.Matrix.mul_one, add_sub_cancel_right]
  have hleft : B * (1 + P * K) = 1 := by
    calc (1 - P * S * K) * (1 + P * K)
        = 1 * (1 + P * K) - (P * S * K) * (1 + P * K) := _root_.Matrix.sub_mul _ _ _
      _ = 1 + P * K - P * (S * (1 + K * P)) * K := by
          simp only [_root_.Matrix.add_mul, _root_.Matrix.mul_add, _root_.Matrix.one_mul,
            _root_.Matrix.mul_one, _root_.Matrix.mul_assoc]
      _ = 1 := by rw [hS2, _root_.Matrix.mul_one, add_sub_cancel_right]
  have huPK : IsUnit (1 + P * K) := ⟨⟨1 + P * K, B, hright, hleft⟩, rfl⟩
  have hm := _root_.Matrix.nonsing_inv_mul (1 + P * K)
    ((_root_.Matrix.isUnit_iff_isUnit_det _).mp huPK)
  refine ⟨huPK, ?_⟩; change (1 + P * K)⁻¹ = B
  calc (1 + P * K)⁻¹ = (1 + P * K)⁻¹ * ((1 + P * K) * B) := by rw [hright, _root_.Matrix.mul_one]
    _ = B := by rw [← _root_.Matrix.mul_assoc, hm, _root_.Matrix.one_mul]

/-- Invertibility of `I + K * P` is equivalent to invertibility of `I + P * K`, witnessed by the
explicit matrix inversion identity `(I + P * K)⁻¹ = I - P * (I + K * P)⁻¹ * K`. -/
theorem isUnit_one_add_mul_comm [DecidableEq m] [DecidableEq p]
    (P : _root_.Matrix p m (_root_.RatFunc ℝ)) (K : _root_.Matrix m p (_root_.RatFunc ℝ)) :
    IsUnit (1 + K * P) ↔ IsUnit (1 + P * K) :=
  ⟨fun hu ↦ (inv_one_add_mul_comm_aux P K hu).1, fun hu ↦ (inv_one_add_mul_comm_aux K P hu).1⟩

private theorem mul_inv_one_add_comm [DecidableEq m] [DecidableEq p]
    (P : _root_.Matrix p m (_root_.RatFunc ℝ)) (K : _root_.Matrix m p (_root_.RatFunc ℝ))
    (hu : IsUnit (1 + K * P)) :
    K * (1 + P * K)⁻¹ = (1 + K * P)⁻¹ * K := by
  have huPK := (isUnit_one_add_mul_comm P K).mp hu
  have hS1 : (1 + K * P)⁻¹ * (1 + K * P) = 1 :=
    _root_.Matrix.nonsing_inv_mul _ ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hS2 : (1 + P * K) * (1 + P * K)⁻¹ = 1 :=
    _root_.Matrix.mul_nonsing_inv _ ((_root_.Matrix.isUnit_iff_isUnit_det _).mp huPK)
  have hinter : (1 + K * P) * K = K * (1 + P * K) := by
    simp only [_root_.Matrix.add_mul, _root_.Matrix.mul_add, _root_.Matrix.one_mul,
      _root_.Matrix.mul_one, _root_.Matrix.mul_assoc]
  calc K * (1 + P * K)⁻¹
      = ((1 + K * P)⁻¹ * (1 + K * P)) * (K * (1 + P * K)⁻¹) := by rw [hS1, _root_.Matrix.one_mul]
    _ = (1 + K * P)⁻¹ * (((1 + K * P) * K) * (1 + P * K)⁻¹) := by
        simp only [_root_.Matrix.mul_assoc]
    _ = (1 + K * P)⁻¹ * (K * ((1 + P * K) * (1 + P * K)⁻¹)) := by
        rw [hinter, _root_.Matrix.mul_assoc]
    _ = (1 + K * P)⁻¹ * K := by rw [hS2, _root_.Matrix.mul_one]

/-- The feedback loop matrix `[[I, K], [-P, I]]` is a unit if and only if `I + K * P` is a unit. -/
theorem isUnit_feedbackLoopMat_iff [DecidableEq m] [DecidableEq p]
    (P : _root_.Matrix p m (_root_.RatFunc ℝ)) (K : _root_.Matrix m p (_root_.RatFunc ℝ)) :
    IsUnit (feedbackLoopMat P K) ↔ IsUnit (1 + K * P) := by
  let : Invertible (1 : _root_.Matrix m m (_root_.RatFunc ℝ)) := invertibleOne
  rw [feedbackLoopMat_def, _root_.Matrix.isUnit_fromBlocks_iff_of_invertible₁₁, invOf_one]
  simp only [_root_.Matrix.mul_one, _root_.Matrix.neg_mul, sub_neg_eq_add]
  exact (isUnit_one_add_mul_comm P K).symm

end Sensitivities

private theorem nonsing_inv_eq_zero_of_not_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {M : _root_.Matrix n n (_root_.RatFunc ℝ)} (hM : ¬ IsUnit M) : M⁻¹ = 0 := by
  have hdet : M.det = 0 := by
    by_contra h0; exact hM ((_root_.Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr h0))
  rw [_root_.Matrix.inv_def, hdet, Ring.inverse_zero, zero_smul]

section SensitivitiesMore
variable {p m : Type*} [Fintype m] [Fintype p]

/-- Explicit Gang-of-Four block formula for the inverse of `feedbackLoopMat P K`. -/
theorem inv_feedbackLoopMat_eq_fromBlocks [DecidableEq m] [DecidableEq p]
    (P : _root_.Matrix p m (_root_.RatFunc ℝ)) (K : _root_.Matrix m p (_root_.RatFunc ℝ)) :
    (feedbackLoopMat P K)⁻¹ =
      _root_.Matrix.fromBlocks ((1 + K * P)⁻¹) (-(1 + K * P)⁻¹ * K)
        (P * (1 + K * P)⁻¹) ((1 + P * K)⁻¹) := by
  by_cases hu : IsUnit (1 + K * P)
  · have huF : IsUnit (feedbackLoopMat P K) := (isUnit_feedbackLoopMat_iff P K).mpr hu
    have hinvPK : (1 + P * K)⁻¹ = 1 - P * (1 + K * P)⁻¹ * K :=
      (inv_one_add_mul_comm_aux P K hu).2
    have hSi : (1 + K * P) * (1 + K * P)⁻¹ = 1 :=
      _root_.Matrix.mul_nonsing_inv _ ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu)
    let G : _root_.Matrix (m ⊕ p) (m ⊕ p) (_root_.RatFunc ℝ) :=
      _root_.Matrix.fromBlocks ((1 + K * P)⁻¹) (-(1 + K * P)⁻¹ * K)
        (P * (1 + K * P)⁻¹) ((1 + P * K)⁻¹)
    have hFG : feedbackLoopMat P K * G = 1 := by
      rw [feedbackLoopMat_def]
      simp only [G, _root_.Matrix.fromBlocks_multiply, _root_.Matrix.one_mul,
        _root_.Matrix.neg_mul, _root_.Matrix.mul_neg]
      rw [← _root_.Matrix.mul_assoc K P (1 + K * P)⁻¹,
        show (1 + K * P)⁻¹ + K * P * (1 + K * P)⁻¹ = (1 + K * P) * (1 + K * P)⁻¹ by
          rw [_root_.Matrix.add_mul, _root_.Matrix.one_mul],
        hSi, mul_inv_one_add_comm P K hu, neg_add_cancel, neg_add_cancel, neg_neg, hinvPK,
        ← _root_.Matrix.mul_assoc P (1 + K * P)⁻¹ K, add_sub_cancel, ← _root_.Matrix.fromBlocks_one]
    have hml := _root_.Matrix.nonsing_inv_mul (feedbackLoopMat P K)
      ((_root_.Matrix.isUnit_iff_isUnit_det _).mp huF)
    calc (feedbackLoopMat P K)⁻¹
        = (feedbackLoopMat P K)⁻¹ * (feedbackLoopMat P K * G) := by rw [hFG, _root_.Matrix.mul_one]
      _ = G := by rw [← _root_.Matrix.mul_assoc, hml, _root_.Matrix.one_mul]
  · have huPK : ¬ IsUnit (1 + P * K) := fun h ↦ hu ((isUnit_one_add_mul_comm P K).mpr h)
    have huF : ¬ IsUnit (feedbackLoopMat P K) := fun h ↦
      hu ((isUnit_feedbackLoopMat_iff P K).mp h)
    rw [nonsing_inv_eq_zero_of_not_isUnit huF, nonsing_inv_eq_zero_of_not_isUnit hu,
      nonsing_inv_eq_zero_of_not_isUnit huPK, neg_zero, _root_.Matrix.zero_mul,
      _root_.Matrix.mul_zero, _root_.Matrix.fromBlocks_zero]

/-- Gang-of-Four characterization of internal feedback stability: `(P, K)` is internally stable if
and only if `I + K * P` is invertible and all four blocks `S_i`, `S_i * K`, `P * S_i`, `S_o` have
entries in $\mathcal{RH}_\infty$. -/
@[grind =] theorem isInternallyStableFeedback_iff [DecidableEq m] [DecidableEq p]
    (P : _root_.Matrix p m (_root_.RatFunc ℝ)) (K : _root_.Matrix m p (_root_.RatFunc ℝ)) :
    IsInternallyStableFeedback P K ↔
      IsUnit (1 + K * P) ∧
        (∀ i j : m,
          RatFunc.IsRHInfty (((1 + K * P)⁻¹ : _root_.Matrix m m (_root_.RatFunc ℝ)) i j)) ∧
        (∀ (i : m) (j : p),
          RatFunc.IsRHInfty (((1 + K * P)⁻¹ * K : _root_.Matrix m p (_root_.RatFunc ℝ)) i j)) ∧
        (∀ (i : p) (j : m),
          RatFunc.IsRHInfty ((P * (1 + K * P)⁻¹ : _root_.Matrix p m (_root_.RatFunc ℝ)) i j)) ∧
        (∀ i j : p,
          RatFunc.IsRHInfty (((1 + P * K)⁻¹ : _root_.Matrix p p (_root_.RatFunc ℝ)) i j)) := by
  rw [isInternallyStableFeedback_def, isUnit_feedbackLoopMat_iff, inv_feedbackLoopMat_eq_fromBlocks]
  constructor
  · rintro ⟨hu, hRH⟩
    refine ⟨hu, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_, fun i j ↦ ?_⟩
    · simpa using hRH (Sum.inl i) (Sum.inl j)
    · have h12 := hRH (Sum.inl i) (Sum.inr j)
      simp only [_root_.Matrix.fromBlocks_apply₁₂, _root_.Matrix.neg_mul,
        _root_.Matrix.neg_apply] at h12
      simpa using h12.neg
    · simpa using hRH (Sum.inr i) (Sum.inl j)
    · simpa using hRH (Sum.inr i) (Sum.inr j)
  · rintro ⟨hu, h11, h12, h21, h22⟩
    refine ⟨hu, fun i j ↦ ?_⟩
    rcases i with i | i <;> rcases j with j | j
    · simpa using h11 i j
    · simp only [_root_.Matrix.fromBlocks_apply₁₂, _root_.Matrix.neg_mul, _root_.Matrix.neg_apply]
      exact (h12 i j).neg
    · simpa using h21 i j
    · simpa using h22 i j

/-- Identity `I - T_o = S_o` relating output sensitivity and complementary output sensitivity when
`I + P * K` is invertible. -/
theorem one_sub_outputCompSensitivity [DecidableEq p]
    {P : _root_.Matrix p m (_root_.RatFunc ℝ)} {K : _root_.Matrix m p (_root_.RatFunc ℝ)}
    (hu : IsUnit (1 + P * K)) :
    1 - outputCompSensitivity P K = outputSensitivity P K := by
  rw [outputCompSensitivity_def, outputSensitivity_def]
  have hmul : (1 + P * K)⁻¹ * (1 + P * K) = 1 :=
    _root_.Matrix.nonsing_inv_mul _ ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu)
  calc 1 - (1 + P * K)⁻¹ * P * K
      = (1 + P * K)⁻¹ * (1 + P * K) - (1 + P * K)⁻¹ * (P * K) := by
          rw [hmul, _root_.Matrix.mul_assoc]
    _ = (1 + P * K)⁻¹ * ((1 + P * K) - P * K) := (_root_.Matrix.mul_sub _ _ _).symm
    _ = (1 + P * K)⁻¹ := by rw [add_sub_cancel_right, _root_.Matrix.mul_one]

/-- Weighted closed-loop linear fractional transformation (LFT) `W_P + W_P * P * K * S_o * (-I)`. -/
def lftClosedLoop {q : Type*} [DecidableEq p]
    (W_P : _root_.Matrix q p (_root_.RatFunc ℝ)) (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) : _root_.Matrix q p (_root_.RatFunc ℝ) :=
  W_P + (W_P * P) * K * (1 + P * K)⁻¹ * (-1 : _root_.Matrix p p (_root_.RatFunc ℝ))
theorem lftClosedLoop_def {q : Type*} [DecidableEq p]
    (W_P : _root_.Matrix q p (_root_.RatFunc ℝ)) (P : _root_.Matrix p m (_root_.RatFunc ℝ))
    (K : _root_.Matrix m p (_root_.RatFunc ℝ)) :
    lftClosedLoop W_P P K =
      W_P + (W_P * P) * K * (1 + P * K)⁻¹ * (-1 : _root_.Matrix p p (_root_.RatFunc ℝ)) := by rfl

/-- Reduction of the weighted LFT closed-loop transfer matrix to `W_P * S_o` when `I + P * K` is
invertible. -/
theorem lftClosedLoop_eq_mul_outputSensitivity {q : Type*} [DecidableEq p]
    (W_P : _root_.Matrix q p (_root_.RatFunc ℝ)) {P : _root_.Matrix p m (_root_.RatFunc ℝ)}
    {K : _root_.Matrix m p (_root_.RatFunc ℝ)} (hu : IsUnit (1 + P * K)) :
    lftClosedLoop W_P P K = W_P * outputSensitivity P K := by
  rw [lftClosedLoop_def, outputSensitivity_def]
  have hmul : (1 + P * K) * (1 + P * K)⁻¹ = 1 :=
    _root_.Matrix.mul_nonsing_inv _ ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu)
  have hsub : 1 - P * K * (1 + P * K)⁻¹ = (1 + P * K)⁻¹ := by
    calc 1 - P * K * (1 + P * K)⁻¹
        = (1 + P * K) * (1 + P * K)⁻¹ - (P * K) * (1 + P * K)⁻¹ := by rw [hmul]
      _ = ((1 + P * K) - P * K) * (1 + P * K)⁻¹ := (_root_.Matrix.sub_mul _ _ _).symm
      _ = (1 + P * K)⁻¹ := by rw [add_sub_cancel_right, _root_.Matrix.one_mul]
  calc W_P + (W_P * P) * K * (1 + P * K)⁻¹ * (-1 : _root_.Matrix p p (_root_.RatFunc ℝ))
      = W_P - W_P * (P * K * (1 + P * K)⁻¹) := by
          simp only [_root_.Matrix.mul_neg, _root_.Matrix.mul_one, ← sub_eq_add_neg,
            _root_.Matrix.mul_assoc]
    _ = W_P * (1 - P * K * (1 + P * K)⁻¹) := by rw [_root_.Matrix.mul_sub, _root_.Matrix.mul_one]
    _ = W_P * (1 + P * K)⁻¹ := by rw [hsub]

end SensitivitiesMore

end FeedbackStability

end PaperLib.Matrix

namespace PaperLib.RatFunc

section ParaHermitian

private lemma eval_map_star (p : Polynomial ℝ) (z : ℂ) :
    (p.map Complex.ofRealHom).eval (star z) = star ((p.map Complex.ofRealHom).eval z) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Complex.star_def, Polynomial.hom_eval₂]
  congr 1; ext r; simp

private lemma neg_ofReal_mul_I (ω : ℝ) : -((ω : ℂ) * Complex.I) = star ((ω : ℂ) * Complex.I) := by
  simp [mul_comm]

/-- Real-algebra involution `f(X) ↦ f(-X)` on `_root_.RatFunc ℝ`. -/
def compNeg : _root_.RatFunc ℝ ≃ₐ[ℝ] _root_.RatFunc ℝ :=
  _root_.RatFunc.mobiusAutOf (a := (-1 : ℝ)) (b := 0) (c := 0) (d := 1) (by norm_num)
@[simp, grind =] theorem compNeg_X : compNeg _root_.RatFunc.X = -_root_.RatFunc.X := by
  rw [compNeg, _root_.RatFunc.mobiusAutOf_X, _root_.RatFunc.mobiusOf_def]; simp
@[simp, grind =] theorem compNeg_C (r : ℝ) : compNeg (_root_.RatFunc.C r) = _root_.RatFunc.C r := by
  rw [← _root_.RatFunc.algebraMap_eq_C, AlgEquiv.commutes, _root_.RatFunc.algebraMap_eq_C]
@[simp, grind =] theorem compNeg_compNeg (f : _root_.RatFunc ℝ) : compNeg (compNeg f) = f := by
  exact AlgEquiv.congr_fun
    (_root_.RatFunc.algEquiv_ext (by simp) : compNeg.trans compNeg = AlgEquiv.refl) f
@[simp] theorem compNeg_symm : compNeg.symm = compNeg := by
  exact AlgEquiv.ext fun f ↦ compNeg.injective (by simp)

/-- Action of `compNeg` on polynomial images in `_root_.RatFunc ℝ`. -/
theorem compNeg_algebraMap (p : Polynomial ℝ) :
    compNeg (algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) p) =
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (p.comp (-Polynomial.X)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp only [map_add, Polynomial.add_comp, hp, hq]
  | monomial n a =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, map_neg,
      _root_.RatFunc.algebraMap_C, _root_.RatFunc.algebraMap_X, Polynomial.mul_comp,
      Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp, compNeg_C, compNeg_X]

private theorem compNeg_eq_div_poly (f : _root_.RatFunc ℝ) :
    compNeg f = algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (f.num.comp (-Polynomial.X)) /
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (f.denom.comp (-Polynomial.X)) := by
  conv_lhs =>
    rw [← _root_.RatFunc.num_div_denom f, map_div₀, compNeg_algebraMap, compNeg_algebraMap]

private theorem eval_map_comp_neg_X (p : Polynomial ℝ) (z : ℂ) :
    ((p.comp (-Polynomial.X)).map Complex.ofRealHom).eval z =
      (p.map Complex.ofRealHom).eval (-z) := by
  rw [Polynomial.map_comp, Polynomial.map_neg, Polynomial.map_X, Polynomial.eval_comp,
    Polynomial.eval_neg, Polynomial.eval_X]

private theorem denom_compNeg_dvd (f : _root_.RatFunc ℝ) :
    (compNeg f).denom ∣ f.denom.comp (-Polynomial.X) := by
  rw [compNeg_eq_div_poly]; exact _root_.RatFunc.denom_div_dvd _ _

private theorem denom_dvd_comp_neg_denom_compNeg (f : _root_.RatFunc ℝ) :
    f.denom ∣ (compNeg f).denom.comp (-Polynomial.X) := by
  have h := denom_compNeg_dvd (compNeg f); rwa [compNeg_compNeg] at h

/-- Complex evaluation of `compNeg f` at `z : ℂ` agrees unconditionally with `evalℂ f (-z)`. -/
theorem compNeg_evalℂ (f : _root_.RatFunc ℝ) (z : ℂ) : evalℂ (compNeg f) z = evalℂ f (-z) := by
  by_cases hden : (f.denom.map Complex.ofRealHom).eval (-z) = 0
  · obtain ⟨r, hr⟩ := denom_dvd_comp_neg_denom_compNeg f
    have hev := congrArg (fun p : Polynomial ℝ ↦ (p.map Complex.ofRealHom).eval (-z)) hr
    rw [eval_map_comp_neg_X, neg_neg, Polynomial.map_mul, Polynomial.eval_mul, hden,
      zero_mul] at hev
    rw [evalℂ_def, hev, div_zero, evalℂ_def, hden, div_zero]
  · have hcomp0 : f.denom.comp (-Polynomial.X) ≠ 0 :=
      (Polynomial.comp_neg_X_eq_zero_iff).not.mpr (_root_.RatFunc.denom_ne_zero f)
    have hcomp_ne : ((f.denom.comp (-Polynomial.X)).map Complex.ofRealHom).eval z ≠ 0 := by
      rwa [eval_map_comp_neg_X]
    rw [compNeg_eq_div_poly, evalℂ_div_poly hcomp0 hcomp_ne,
      eval_map_comp_neg_X, eval_map_comp_neg_X, evalℂ_def]

/-- Along the imaginary axis `i ℝ`, `compNeg f` evaluates to the complex conjugate of `f`. -/
theorem compNeg_evalℂ_imag (f : _root_.RatFunc ℝ) (ω : ℝ) :
    evalℂ (compNeg f) (ω * Complex.I) = star (evalℂ f (ω * Complex.I)) := by
  rw [compNeg_evalℂ, neg_ofReal_mul_I, evalℂ_star]

theorem compNeg_denom_evalℂ_ne_zero_iff (f : _root_.RatFunc ℝ) (z : ℂ) :
    ((compNeg f).denom.map Complex.ofRealHom).eval z ≠ 0 ↔
      (f.denom.map Complex.ofRealHom).eval (-z) ≠ 0 := by
  refine ⟨fun h hz ↦ h ?_, fun h hz ↦ h ?_⟩
  · obtain ⟨r, hr⟩ := denom_dvd_comp_neg_denom_compNeg f
    have hev := congrArg (fun p : Polynomial ℝ ↦ (p.map Complex.ofRealHom).eval (-z)) hr
    rwa [eval_map_comp_neg_X, neg_neg, Polynomial.map_mul, Polynomial.eval_mul, hz, zero_mul] at hev
  · obtain ⟨r, hr⟩ := denom_compNeg_dvd f
    have hev := congrArg (fun p : Polynomial ℝ ↦ (p.map Complex.ofRealHom).eval z) hr
    rwa [eval_map_comp_neg_X, Polynomial.map_mul, Polynomial.eval_mul, hz, zero_mul] at hev

@[simp] theorem intDegree_compNeg (f : _root_.RatFunc ℝ) : (compNeg f).intDegree = f.intDegree := by
  by_cases hf : f = 0
  · subst hf; simp
  have hcomp_ne : compNeg f ≠ 0 := fun h ↦ hf (compNeg.injective (by simpa using h))
  have hq0 : f.denom.comp (-Polynomial.X) ≠ 0 :=
    (Polynomial.comp_neg_X_eq_zero_iff).not.mpr (_root_.RatFunc.denom_ne_zero f)
  have hrel : (compNeg f).num * (f.denom.comp (-Polynomial.X)) =
      (f.num.comp (-Polynomial.X)) * (compNeg f).denom :=
    (_root_.RatFunc.num_mul_eq_mul_denom_iff hq0).mpr (compNeg_eq_div_poly f)
  have hdeg := congrArg Polynomial.natDegree hrel
  rw [Polynomial.natDegree_mul (_root_.RatFunc.num_ne_zero hcomp_ne) hq0,
    Polynomial.natDegree_mul ((Polynomial.comp_neg_X_eq_zero_iff).not.mpr
      (_root_.RatFunc.num_ne_zero hf)) (_root_.RatFunc.denom_ne_zero _),
    Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_comp_neg_X (p := f.denom)),
    Polynomial.natDegree_eq_of_degree_eq (Polynomial.degree_comp_neg_X (p := f.num))] at hdeg
  rw [_root_.RatFunc.intDegree, _root_.RatFunc.intDegree]; omega

/-- If `f` belongs to $\mathcal{RL}_\infty$, then so does `compNeg f`. -/
theorem IsRLInfty.compNeg {f : _root_.RatFunc ℝ} (hf : IsRLInfty f) : IsRLInfty (compNeg f) := by
  rw [isRLInfty_iff] at hf ⊢
  refine ⟨?_, fun ω ↦ (compNeg_denom_evalℂ_ne_zero_iff f (ω * Complex.I)).mpr ?_⟩
  · rw [isProper_def, intDegree_compNeg]; exact (isProper_def f).mp hf.1
  · rw [neg_ofReal_mul_I, eval_map_star]; exact star_ne_zero.mpr (hf.2 ω)

/-- If `f` belongs to $\mathcal{RL}_2$, then so does `compNeg f`. -/
theorem IsRL2.compNeg {f : _root_.RatFunc ℝ} (hf : IsRL2 f) : IsRL2 (compNeg f) := by
  have hfRL := hf.isRLInfty.compNeg
  rw [isRL2_iff] at hf ⊢
  refine ⟨?_, hfRL.denom_evalℂ_ne_zero⟩
  rw [isStrictlyProper_def, intDegree_compNeg]
  rcases (isStrictlyProper_def f).mp hf.1 with rfl | hlt
  · exact Or.inl (map_zero _)
  · exact Or.inr hlt

end ParaHermitian

end PaperLib.RatFunc

namespace PaperLib.Matrix

open scoped _root_.Matrix

section ParaHermitian

private lemma eval_map_star_matrix (p : Polynomial ℝ) (z : ℂ) :
    (p.map Complex.ofRealHom).eval (star z) = star ((p.map Complex.ofRealHom).eval z) := by
  rw [Polynomial.eval_map, Polynomial.eval_map, Complex.star_def, Polynomial.hom_eval₂]
  congr 1; ext r; simp

/-- Para-Hermitian conjugate `M^~(X) := M(-X)ᵀ` of a rational transfer matrix. -/
def paraConj {p m : Type*} (M : _root_.Matrix p m (_root_.RatFunc ℝ)) :
    _root_.Matrix m p (_root_.RatFunc ℝ) := Mᵀ.map RatFunc.compNeg
theorem paraConj_def {p m : Type*} (M : _root_.Matrix p m (_root_.RatFunc ℝ)) :
    paraConj M = Mᵀ.map RatFunc.compNeg := by rfl
@[simp, grind =] theorem paraConj_apply {p m : Type*} (M : _root_.Matrix p m (_root_.RatFunc ℝ))
    (i : m) (j : p) : paraConj M i j = RatFunc.compNeg (M j i) := by rfl
@[simp, grind =] theorem paraConj_paraConj {p m : Type*}
    (M : _root_.Matrix p m (_root_.RatFunc ℝ)) : paraConj (paraConj M) = M := by ext i j; simp
@[simp, grind =] theorem paraConj_zero {p m : Type*} :
    paraConj (0 : _root_.Matrix p m (_root_.RatFunc ℝ)) = 0 := by ext i j; simp
@[simp, grind =] theorem paraConj_one {p : Type*} [DecidableEq p] :
    paraConj (1 : _root_.Matrix p p (_root_.RatFunc ℝ)) = 1 := by
  ext i j; by_cases h : i = j <;> simp [_root_.Matrix.one_apply, h, eq_comm]
@[simp, grind =] theorem paraConj_neg {p m : Type*} (M : _root_.Matrix p m (_root_.RatFunc ℝ)) :
    paraConj (-M) = -paraConj M := by ext i j; simp
@[simp, grind =] theorem paraConj_add {p m : Type*}
    (A B : _root_.Matrix p m (_root_.RatFunc ℝ)) :
    paraConj (A + B) = paraConj A + paraConj B := by ext i j; simp
@[simp, grind =] theorem paraConj_sub {p m : Type*}
    (A B : _root_.Matrix p m (_root_.RatFunc ℝ)) :
    paraConj (A - B) = paraConj A - paraConj B := by ext i j; simp
@[simp, grind =] theorem paraConj_smul {p m : Type*} (r : ℝ)
    (M : _root_.Matrix p m (_root_.RatFunc ℝ)) : paraConj (r • M) = r • paraConj M := by
  ext i j
  rw [paraConj_apply, _root_.Matrix.smul_apply, _root_.Matrix.smul_apply,
    _root_.RatFunc.smul_eq_C_mul, _root_.RatFunc.smul_eq_C_mul, map_mul, RatFunc.compNeg_C,
    paraConj_apply]
@[simp, grind =] theorem paraConj_mul {p q r : Type*} [Fintype q]
    (A : _root_.Matrix p q (_root_.RatFunc ℝ)) (B : _root_.Matrix q r (_root_.RatFunc ℝ)) :
    paraConj (A * B) = paraConj B * paraConj A := by
  ext i j; simp only [paraConj_apply, _root_.Matrix.mul_apply, map_sum, map_mul]
  exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- On the imaginary axis `i ℝ`, `paraConj M` evaluates to the conjugate transpose of `M(iω)`. -/
theorem evalℂ_paraConj_imag {p m : Type*} (M : _root_.Matrix p m (_root_.RatFunc ℝ)) (ω : ℝ) :
    evalℂ (paraConj M) (ω * Complex.I) = (evalℂ M (ω * Complex.I))ᴴ := by
  ext i j; rw [evalℂ_apply, paraConj_apply, _root_.Matrix.conjTranspose_apply, evalℂ_apply,
    RatFunc.compNeg_evalℂ_imag]

/-- Para-Hermitian conjugation commutes with matrix inversion. -/
theorem paraConj_inv {p : Type*} [Fintype p] [DecidableEq p]
    (M : _root_.Matrix p p (_root_.RatFunc ℝ)) : (paraConj M)⁻¹ = paraConj (M⁻¹) := by
  by_cases hM : IsUnit M
  · have h1 : M * M⁻¹ = 1 :=
      _root_.Matrix.mul_nonsing_inv M ((_root_.Matrix.isUnit_iff_isUnit_det M).mp hM)
    have h2 : M⁻¹ * M = 1 :=
      _root_.Matrix.nonsing_inv_mul M ((_root_.Matrix.isUnit_iff_isUnit_det M).mp hM)
    have hp1 : paraConj (M⁻¹) * paraConj M = 1 := by rw [← paraConj_mul, h1, paraConj_one]
    have hp2 : paraConj M * paraConj (M⁻¹) = 1 := by rw [← paraConj_mul, h2, paraConj_one]
    have huP : IsUnit (paraConj M) := ⟨⟨paraConj M, paraConj (M⁻¹), hp2, hp1⟩, rfl⟩
    have hml := _root_.Matrix.nonsing_inv_mul (paraConj M)
      ((_root_.Matrix.isUnit_iff_isUnit_det _).mp huP)
    calc (paraConj M)⁻¹ = (paraConj M)⁻¹ * (paraConj M * paraConj (M⁻¹)) := by
            rw [hp2, _root_.Matrix.mul_one]
      _ = paraConj (M⁻¹) := by rw [← _root_.Matrix.mul_assoc, hml, _root_.Matrix.one_mul]
  · have huP : ¬ IsUnit (paraConj M) := by
      intro ⟨u, hu⟩
      have hu' : IsUnit (paraConj (paraConj M)) :=
        ⟨⟨paraConj (u : _root_.Matrix p p (_root_.RatFunc ℝ)),
          paraConj (↑u⁻¹ : _root_.Matrix p p (_root_.RatFunc ℝ)),
          by rw [← paraConj_mul, Units.inv_mul, paraConj_one],
          by rw [← paraConj_mul, Units.mul_inv, paraConj_one]⟩, by simp [hu]⟩
      rw [paraConj_paraConj] at hu'; exact hM hu'
    rw [nonsing_inv_eq_zero_of_not_isUnit hM, nonsing_inv_eq_zero_of_not_isUnit huP, paraConj_zero]

section
open scoped ComplexOrder
private lemma isUnit_conjTranspose_mul_self_of_inj {p r : Type*} [Fintype p] [Fintype r]
    [DecidableEq r] (A : _root_.Matrix p r ℂ) (hinj : Function.Injective A.mulVec) :
    IsUnit (Aᴴ * A) := (_root_.Matrix.PosDef.conjTranspose_mul_self A hinj).isUnit
end

private theorem exists_submatrix_det_ne_zero_of_rank_eq {p r : Type*} [Finite p] [Fintype r]
    [DecidableEq r] {L : _root_.Matrix p r (_root_.RatFunc ℝ)} (hrank : L.rank = Fintype.card r) :
    ∃ rows : r → p, (L.submatrix rows id).det ≠ 0 := by
  classical
  have := Fintype.ofFinite p
  have hspan_top : Submodule.span (_root_.RatFunc ℝ) (Set.range (Lᵀ).col) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    rw [← _root_.Matrix.rank_eq_finrank_span_cols, _root_.Matrix.rank_transpose, hrank,
      Module.finrank_pi]
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ :=
    exists_linearIndependent (_root_.RatFunc ℝ) (Set.range (Lᵀ).col)
  have hfin : Finite t := ht_li.finite
  have := Fintype.ofFinite t
  have hcard : Fintype.card t = Fintype.card r := by
    rw [linearIndependent_iff_card_eq_finrank_span.mp ht_li, Subtype.range_coe, Set.finrank,
      ht_span, hspan_top, finrank_top, Module.finrank_pi]
  let e : r ≃ t := Fintype.equivOfCardEq hcard.symm
  have hmem : ∀ i : r, ∃ k : p, L.row k = (e i).1 := fun i ↦ by
    simpa [_root_.Matrix.col_transpose] using ht_sub (e i).2
  choose rows hrows using hmem
  refine ⟨rows, ?_⟩
  have hli_rows : LinearIndependent (_root_.RatFunc ℝ) (L.submatrix rows id).row := by
    have hcomp : (L.submatrix rows id).row = (Subtype.val : t → r → _root_.RatFunc ℝ) ∘ e := by
      ext i j; exact congrFun (hrows i) j
    rw [hcomp]; exact ht_li.comp e e.injective
  exact _root_.Matrix.nonsingular_iff_det_ne_zero.mp
    (_root_.Matrix.Nonsingular.of_linearIndependent_row hli_rows)

/-- A rational matrix `L : _root_.Matrix p r (_root_.RatFunc ℝ)` of full column rank
(`L.rank = Fintype.card r`) yields an invertible normal matrix `paraConj L * L`. -/
theorem isUnit_paraConj_mul_of_rank_eq {p r : Type*} [Fintype p] [Fintype r]
    [DecidableEq r] {L : _root_.Matrix p r (_root_.RatFunc ℝ)}
    (hrank : L.rank = Fintype.card r) : IsUnit (paraConj L * L) := by
  obtain ⟨rows, hdet_ne0⟩ := exists_submatrix_det_ne_zero_of_rank_eq hrank
  let d : _root_.RatFunc ℝ := (L.submatrix rows id).det
  let q : Polynomial ℝ := (d.num * d.denom) * ∏ i : p, ∏ j : r, (L i j).denom
  have hq_ne0 : q ≠ 0 := mul_ne_zero (mul_ne_zero (_root_.RatFunc.num_ne_zero hdet_ne0)
      (_root_.RatFunc.denom_ne_zero d)) (Finset.prod_ne_zero_iff.mpr fun i _ ↦
    Finset.prod_ne_zero_iff.mpr fun j _ ↦ _root_.RatFunc.denom_ne_zero (L i j))
  let qC : Polynomial ℂ := q.map Complex.ofRealHom
  have hqC_ne0 : qC ≠ 0 := (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hq_ne0
  let f : ℝ → ℂ := fun ω ↦ (ω : ℂ) * Complex.I
  have hf_inj : Function.Injective f := fun a b h ↦
    Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero h)
  let S : Finset ℝ := qC.roots.toFinset.preimage f hf_inj.injOn
  obtain ⟨ω₀, hω₀⟩ := Infinite.exists_notMem_finset S
  let z₀ : ℂ := (ω₀ : ℂ) * Complex.I
  have hqC_ev : qC.eval z₀ ≠ 0 := fun h0 ↦ hω₀ <| by
    dsimp [S]
    rw [Finset.mem_preimage, Multiset.mem_toFinset, Polynomial.mem_roots hqC_ne0,
      Polynomial.IsRoot.def]; exact h0
  simp only [qC, q, Polynomial.map_mul, Polynomial.map_prod, Polynomial.eval_mul,
    Polynomial.eval_prod] at hqC_ev
  have hd_num_ne : (d.num.map Complex.ofRealHom).eval z₀ ≠ 0 := fun h ↦ by simp [h] at hqC_ev
  have hd_den_ne : (d.denom.map Complex.ofRealHom).eval z₀ ≠ 0 := fun h ↦ by simp [h] at hqC_ev
  have hL_den : ∀ i : p, ∀ j : r, ((L i j).denom.map Complex.ofRealHom).eval z₀ ≠ 0 := by
    intro i j h0; apply hqC_ev
    have hp : (∏ x : p, ∏ y : r, ((L x y).denom.map Complex.ofRealHom).eval z₀) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (Finset.prod_eq_zero (Finset.mem_univ j) h0)
    rw [hp, mul_zero]
  have hsub_det_ne : ((evalℂ L z₀).submatrix rows id).det ≠ 0 := by
    have hev : (evalℂ L z₀).submatrix rows id = evalℂ (L.submatrix rows id) z₀ := by
      ext i j; simp [evalℂ_apply]
    rw [hev, ← evalℂ_det (M := L.submatrix rows id) fun i j ↦ hL_den (rows i) j, RatFunc.evalℂ_def]
    exact div_ne_zero hd_num_ne hd_den_ne
  have hL_inj : Function.Injective (evalℂ L z₀).mulVec := by
    intro v₁ v₂ hv
    have hv' : (evalℂ L z₀) *ᵥ (v₁ - v₂) = 0 := by rw [_root_.Matrix.mulVec_sub, hv, sub_self]
    have hsub_mul : ((evalℂ L z₀).submatrix rows id) *ᵥ (v₁ - v₂) = 0 := by
      ext i; simpa [_root_.Matrix.mulVec, dotProduct] using congrFun hv' (rows i)
    exact sub_eq_zero.mp (_root_.Matrix.eq_zero_of_mulVec_eq_zero hsub_det_ne hsub_mul)
  have huℂ := isUnit_conjTranspose_mul_self_of_inj (evalℂ L z₀) hL_inj
  have hpara_den : ∀ j : r, ∀ i : p,
      (((paraConj L j i).denom.map Complex.ofRealHom).eval z₀) ≠ 0 := fun j i ↦ by
    rw [paraConj_apply, RatFunc.compNeg_denom_evalℂ_ne_zero_iff,
      show -z₀ = star z₀ by simp [z₀, mul_comm], eval_map_star_matrix, star_ne_zero]
    exact hL_den i j
  have hprod_den : ∀ i j : r,
      ((((paraConj L * L) i j).denom.map Complex.ofRealHom).eval z₀) ≠ 0 := fun i j ↦ by
    rw [_root_.Matrix.mul_apply]
    exact RatFunc.denom_sum_evalℂ_ne_zero Finset.univ _ fun k _ ↦
      RatFunc.denom_mul_evalℂ_ne_zero (hpara_den i k) (hL_den k j)
  have hdet_prod_ev : RatFunc.evalℂ (paraConj L * L).det z₀ ≠ 0 := by
    rw [evalℂ_det hprod_den, evalℂ_mul hpara_den hL_den, evalℂ_paraConj_imag]
    exact ((_root_.Matrix.isUnit_iff_isUnit_det _).mp huℂ).ne_zero
  have hdet_prod_ne0 : (paraConj L * L).det ≠ 0 := fun h0 ↦ by
    rw [h0, RatFunc.evalℂ_zero] at hdet_prod_ev; exact hdet_prod_ev rfl
  exact (_root_.Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet_prod_ne0)

/-- Variant of `PaperLib.Matrix.isUnit_paraConj_mul_of_rank_eq` assuming linear independence of
columns. -/
theorem isUnit_paraConj_mul_of_linearIndependent_col {p r : Type*} [Fintype p] [Fintype r]
    [DecidableEq r] {L : _root_.Matrix p r (_root_.RatFunc ℝ)}
    (hcol : LinearIndependent (_root_.RatFunc ℝ) L.col) : IsUnit (paraConj L * L) := by
  apply isUnit_paraConj_mul_of_rank_eq
  rw [_root_.Matrix.rank_eq_finrank_span_cols, linearIndependent_iff_card_eq_finrank_span.mp hcol,
    Set.finrank]

section PWProjection
variable {p r : Type*} [Fintype p] [Fintype r] [DecidableEq r]

/-- Frequency-wise orthogonal projection matrix `L * (L^~ * L)⁻¹ * L^~` onto the column space of
`L : _root_.Matrix p r (_root_.RatFunc ℝ)`. -/
def pwProj (L : _root_.Matrix p r (_root_.RatFunc ℝ)) : _root_.Matrix p p (_root_.RatFunc ℝ) :=
  L * (paraConj L * L)⁻¹ * paraConj L
theorem pwProj_def (L : _root_.Matrix p r (_root_.RatFunc ℝ)) :
    pwProj L = L * (paraConj L * L)⁻¹ * paraConj L := by rfl

/-- Frequency-wise orthogonal projection residual `F - pwProj L *ᵥ F`. -/
def pwRes (L : _root_.Matrix p r (_root_.RatFunc ℝ)) (F : p → _root_.RatFunc ℝ) :
    p → _root_.RatFunc ℝ := F - pwProj L *ᵥ F
theorem pwRes_def (L : _root_.Matrix p r (_root_.RatFunc ℝ)) (F : p → _root_.RatFunc ℝ) :
    pwRes L F = F - pwProj L *ᵥ F := by rfl

/-- Left invariance `pwProj L * L = L` whenever `paraConj L * L` is a unit. -/
theorem pwProj_mul_self_left {L : _root_.Matrix p r (_root_.RatFunc ℝ)}
    (hu : IsUnit (paraConj L * L)) :
    pwProj L * L = L := by
  rw [pwProj_def, _root_.Matrix.mul_assoc, _root_.Matrix.mul_assoc L,
    _root_.Matrix.nonsing_inv_mul _ ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu),
    _root_.Matrix.mul_one]

/-- Right invariance `paraConj L * pwProj L = paraConj L` whenever `paraConj L * L` is a unit. -/
theorem paraConj_mul_pwProj {L : _root_.Matrix p r (_root_.RatFunc ℝ)}
    (hu : IsUnit (paraConj L * L)) :
    paraConj L * pwProj L = paraConj L := by
  rw [pwProj_def, ← _root_.Matrix.mul_assoc (paraConj L), ← _root_.Matrix.mul_assoc (paraConj L),
    _root_.Matrix.mul_nonsing_inv _ ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu),
    _root_.Matrix.one_mul]

/-- Idempotence `pwProj L * pwProj L = pwProj L` whenever `paraConj L * L` is a unit. -/
theorem pwProj_mul_pwProj {L : _root_.Matrix p r (_root_.RatFunc ℝ)}
    (hu : IsUnit (paraConj L * L)) :
    pwProj L * pwProj L = pwProj L := by
  calc pwProj L * pwProj L
      = (L * (paraConj L * L)⁻¹) * (paraConj L * pwProj L) := by
          rw [pwProj_def]; simp only [_root_.Matrix.mul_assoc]
    _ = (L * (paraConj L * L)⁻¹) * paraConj L := by rw [paraConj_mul_pwProj hu]
    _ = pwProj L := by rw [pwProj_def]

/-- Para-Hermitian self-adjointness `paraConj (pwProj L) = pwProj L`. -/
theorem paraConj_pwProj (L : _root_.Matrix p r (_root_.RatFunc ℝ)) :
    paraConj (pwProj L) = pwProj L := by
  rw [pwProj_def, paraConj_mul, paraConj_mul, paraConj_paraConj, ← paraConj_inv, paraConj_mul,
    paraConj_paraConj, _root_.Matrix.mul_assoc]

/-- Any rational vector `F` in the column range of `L` is fixed by `pwProj L`. -/
theorem pwProj_mulVec_of_mem_range {L : _root_.Matrix p r (_root_.RatFunc ℝ)}
    (hu : IsUnit (paraConj L * L)) {F : p → _root_.RatFunc ℝ}
    (hF : F ∈ LinearMap.range L.mulVecLin) : pwProj L *ᵥ F = F := by
  rcases hF with ⟨c, rfl⟩
  change pwProj L *ᵥ (L *ᵥ c) = L *ᵥ c
  rw [_root_.Matrix.mulVec_mulVec, pwProj_mul_self_left hu]

/-- The projection residual `pwRes L F` vanishes whenever `F` lies in the column range of `L`. -/
theorem pwRes_eq_zero_of_mem_range {L : _root_.Matrix p r (_root_.RatFunc ℝ)}
    (hu : IsUnit (paraConj L * L)) {F : p → _root_.RatFunc ℝ}
    (hF : F ∈ LinearMap.range L.mulVecLin) : pwRes L F = 0 := by
  rw [pwRes_def, pwProj_mulVec_of_mem_range hu hF, sub_self]

/-- Characterization of vanishing residual `pwRes L F = 0` when `paraConj L * L` is a unit. -/
theorem pwRes_eq_zero_iff_mem_range {L : _root_.Matrix p r (_root_.RatFunc ℝ)}
    (hu : IsUnit (paraConj L * L)) (F : p → _root_.RatFunc ℝ) :
    pwRes L F = 0 ↔ F ∈ LinearMap.range L.mulVecLin := by
  refine ⟨fun h ↦ ?_, pwRes_eq_zero_of_mem_range hu⟩
  have hproj : F = pwProj L *ᵥ F := sub_eq_zero.mp (pwRes_def L F ▸ h)
  refine ⟨(paraConj L * L)⁻¹ *ᵥ (paraConj L *ᵥ F), ?_⟩
  change L *ᵥ ((paraConj L * L)⁻¹ *ᵥ (paraConj L *ᵥ F)) = F
  rw [_root_.Matrix.mulVec_mulVec, _root_.Matrix.mulVec_mulVec, ← pwProj_def, ← hproj]

/-- Para-Hermitian orthogonality `paraConj L *ᵥ pwRes L F = 0` whenever `paraConj L * L` is a
unit. -/
theorem paraConj_mulVec_pwRes {L : _root_.Matrix p r (_root_.RatFunc ℝ)}
    (hu : IsUnit (paraConj L * L)) (F : p → _root_.RatFunc ℝ) :
    paraConj L *ᵥ pwRes L F = 0 := by
  rw [pwRes_def, _root_.Matrix.mulVec_sub, _root_.Matrix.mulVec_mulVec, paraConj_mul_pwProj hu,
    sub_self]

end PWProjection

end ParaHermitian

end PaperLib.Matrix

namespace PaperLib.RatFunc

section L2InnerProduct

/-- Frequency-domain $L_2(i\mathbb{R})$ inner product of rational vector functions
`F, G : p → _root_.RatFunc ℝ`, defined by
`⟨F, G⟩ := (1 / (2π)) ∫_{-∞}^{∞} F(iω)ᴴ G(iω) dω`. -/
def vecL2Inner {p : Type*} [Fintype p] (F G : p → _root_.RatFunc ℝ) : ℂ :=
  (1 / (2 * Real.pi : ℂ)) *
    ∫ ω : ℝ, ∑ k : p, star (evalℂ (F k) (ω * Complex.I)) * evalℂ (G k) (ω * Complex.I)
theorem vecL2Inner_def {p : Type*} [Fintype p] (F G : p → _root_.RatFunc ℝ) :
    vecL2Inner F G = (1 / (2 * Real.pi : ℂ)) *
      ∫ ω : ℝ, ∑ k : p, star (evalℂ (F k) (ω * Complex.I)) * evalℂ (G k) (ω * Complex.I) := by rfl

/-- Conjugate symmetry `vecL2Inner G F = star (vecL2Inner F G)`. -/
theorem vecL2Inner_conj_symm {p : Type*} [Fintype p] (F G : p → _root_.RatFunc ℝ) :
    vecL2Inner G F = star (vecL2Inner F G) := by
  rw [vecL2Inner_def, vecL2Inner_def, star_mul]
  have hpi : star (1 / (2 * (Real.pi : ℂ))) = 1 / (2 * (Real.pi : ℂ)) := by simp
  have hint : (∫ ω : ℝ, ∑ k : p,
      star (evalℂ (G k) (ω * Complex.I)) * evalℂ (F k) (ω * Complex.I)) =
      star (∫ ω : ℝ, ∑ k : p,
        star (evalℂ (F k) (ω * Complex.I)) * evalℂ (G k) (ω * Complex.I)) := by
    rw [Complex.star_def, ← integral_conj]
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp [mul_comm]
  rw [hpi, hint, mul_comm]

/-- Nonnegativity of `vecL2Inner F F`: real part is nonnegative and imaginary part vanishes. -/
theorem vecL2Inner_self_nonneg {p : Type*} [Fintype p] (F : p → _root_.RatFunc ℝ) :
    0 ≤ (vecL2Inner F F).re ∧ (vecL2Inner F F).im = 0 := by
  have hintegrand : ∀ ω : ℝ,
      (∑ k : p, star (evalℂ (F k) (ω * Complex.I)) * evalℂ (F k) (ω * Complex.I)) =
        (((∑ k : p, ‖evalℂ (F k) (ω * Complex.I)‖ ^ 2 : ℝ)) : ℂ) := fun ω ↦ by
    push_cast
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Complex.star_def, Complex.conj_mul']
  have hint_real : (∫ ω : ℝ,
      (((∑ k : p, ‖evalℂ (F k) (ω * Complex.I)‖ ^ 2 : ℝ)) : ℂ)) =
      ↑(∫ ω : ℝ, ∑ k : p, ‖evalℂ (F k) (ω * Complex.I)‖ ^ 2) := integral_ofReal
  rw [vecL2Inner_def]
  simp_rw [hintegrand]
  rw [hint_real,
    show (1 / (2 * (Real.pi : ℂ))) = (((2 * Real.pi)⁻¹ : ℝ) : ℂ) by push_cast; rw [one_div],
    ← Complex.ofReal_mul]
  refine ⟨mul_nonneg (inv_nonneg.mpr (by positivity)) ?_, Complex.ofReal_im _⟩
  exact MeasureTheory.integral_nonneg fun ω ↦ Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- Entries in $\mathcal{RL}_2$ satisfy an `O((1 + ω^2)⁻¹)` quadratic-product integrability
bound on `ℝ`. -/
theorem integrable_evalℂ_imag_mul_of_isRL2 {f g : _root_.RatFunc ℝ} (hf : IsRL2 f)
    (hg : IsRL2 g) :
    Integrable (fun ω : ℝ ↦ star (evalℂ f (ω * Complex.I)) * evalℂ g (ω * Complex.I)) := by
  have hbound_single : ∀ {h : _root_.RatFunc ℝ}, IsRL2 h →
      ∃ C ≥ 0, ∀ ω : ℝ, ‖evalℂ h (ω * Complex.I)‖ ^ 2 ≤ C * (1 + ω ^ 2)⁻¹ := by
    intro h hh
    obtain ⟨C₀, hC₀, hbd₀⟩ := hh.isRLInfty.exists_norm_evalℂ_imag_le
    by_cases hh0 : h = 0
    · subst hh0; refine ⟨0, le_rfl, fun ω ↦ by simp⟩
    · have hX_RL : IsRLInfty (h * _root_.RatFunc.X) := by
        rw [isRLInfty_iff]
        refine ⟨?_, fun ω ↦ ?_⟩
        · rw [isProper_def, _root_.RatFunc.intDegree_mul hh0 _root_.RatFunc.X_ne_zero,
            _root_.RatFunc.intDegree_X]
          have hlt : h.intDegree < 0 :=
            (isStrictlyProper_def h).mp hh.isStrictlyProper |>.resolve_left hh0
          omega
        · have hdvd := _root_.RatFunc.denom_mul_dvd h _root_.RatFunc.X
          rw [_root_.RatFunc.denom_X, mul_one] at hdvd
          intro hroot; apply hh.denom_evalℂ_ne_zero ω
          rcases hdvd with ⟨r, hr⟩
          rw [hr, _root_.Polynomial.map_mul, _root_.Polynomial.eval_mul, hroot, zero_mul]
      obtain ⟨C₁, hC₁, hbd₁⟩ := hX_RL.exists_norm_evalℂ_imag_le
      refine ⟨C₀ ^ 2 + C₁ ^ 2, by positivity, fun ω ↦ ?_⟩
      have hmul_ev : evalℂ (h * _root_.RatFunc.X) (ω * Complex.I) =
          evalℂ h (ω * Complex.I) * ((ω : ℂ) * Complex.I) := by
        rw [evalℂ_mul (hh.denom_evalℂ_ne_zero ω) (by simp), evalℂ_X]
      have h1 : |ω| * ‖evalℂ h (ω * Complex.I)‖ ≤ C₁ := by
        have := hbd₁ ω
        rwa [hmul_ev, norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
          mul_comm] at this
      rw [le_mul_inv_iff₀ (by positivity : 0 < 1 + ω ^ 2), mul_add, mul_one]
      have hsq0 : ‖evalℂ h (ω * Complex.I)‖ ^ 2 ≤ C₀ ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (evalℂ h (ω * Complex.I)), hbd₀ ω]) (hbd₀ ω)
      have hsq1 : (|ω| * ‖evalℂ h (ω * Complex.I)‖) ^ 2 ≤ C₁ ^ 2 :=
        sq_le_sq' (by nlinarith [abs_nonneg ω, norm_nonneg (evalℂ h (ω * Complex.I))]) h1
      calc ‖evalℂ h (ω * Complex.I)‖ ^ 2 + ‖evalℂ h (ω * Complex.I)‖ ^ 2 * ω ^ 2
          = ‖evalℂ h (ω * Complex.I)‖ ^ 2 + (|ω| * ‖evalℂ h (ω * Complex.I)‖) ^ 2 := by
              rw [mul_pow, sq_abs]; ring
        _ ≤ C₀ ^ 2 + C₁ ^ 2 := add_le_add hsq0 hsq1
  obtain ⟨Cf, _, hbdf⟩ := hbound_single hf
  obtain ⟨Cg, _, hbdg⟩ := hbound_single hg
  have hcont : Continuous (fun ω : ℝ ↦
      star (evalℂ f (ω * Complex.I)) * evalℂ g (ω * Complex.I)) := by
    have hfc := (continuousOn_evalℂ f).comp_continuous
      (Complex.continuous_ofReal.mul continuous_const) fun ω ↦ hf.denom_evalℂ_ne_zero ω
    have hgc := (continuousOn_evalℂ g).comp_continuous
      (Complex.continuous_ofReal.mul continuous_const) fun ω ↦ hg.denom_evalℂ_ne_zero ω
    exact (Complex.continuous_conj.comp hfc).mul hgc
  refine (integrable_inv_one_add_sq.const_mul (Cf + Cg)).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with ω
  rw [norm_mul, norm_star]
  have h2ab : 2 * (‖evalℂ f (ω * Complex.I)‖ * ‖evalℂ g (ω * Complex.I)‖) ≤
      ‖evalℂ f (ω * Complex.I)‖ ^ 2 + ‖evalℂ g (ω * Complex.I)‖ ^ 2 := by
    nlinarith [sq_nonneg (‖evalℂ f (ω * Complex.I)‖ - ‖evalℂ g (ω * Complex.I)‖)]
  calc ‖evalℂ f (ω * Complex.I)‖ * ‖evalℂ g (ω * Complex.I)‖
      ≤ ‖evalℂ f (ω * Complex.I)‖ ^ 2 + ‖evalℂ g (ω * Complex.I)‖ ^ 2 := by
          linarith [mul_nonneg (norm_nonneg (evalℂ f (ω * Complex.I)))
            (norm_nonneg (evalℂ g (ω * Complex.I)))]
    _ ≤ Cf * (1 + ω ^ 2)⁻¹ + Cg * (1 + ω ^ 2)⁻¹ := add_le_add (hbdf ω) (hbdg ω)
    _ = (Cf + Cg) * (1 + ω ^ 2)⁻¹ := by ring

private lemma ae_denom_imag_ne_zero (g : _root_.RatFunc ℝ) :
    ∀ᵐ ω : ℝ ∂volume, (g.denom.map Complex.ofRealHom).eval (ω * Complex.I) ≠ 0 := by
  let qC := g.denom.map Complex.ofRealHom
  have hqC0 : qC ≠ 0 :=
    (Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr (_root_.RatFunc.denom_ne_zero g)
  have hroots_fin : {z : ℂ | qC.eval z = 0}.Finite :=
    qC.roots.toFinset.finite_toSet.subset fun z hz ↦ by
      simpa [Polynomial.mem_roots hqC0, Polynomial.IsRoot.def] using hz
  have hfin : {ω : ℝ | qC.eval (ω * Complex.I) = 0}.Finite :=
    hroots_fin.preimage fun a _ b _ h ↦
      Complex.ofReal_inj.mp (mul_right_cancel₀ Complex.I_ne_zero h)
  rw [MeasureTheory.ae_iff]
  simpa only [not_ne_iff] using hfin.measure_zero volume

/-- Frequency-domain $L_2(i\mathbb{R})$ orthogonality of `PaperLib.Matrix.pwRes L F` to every
column of `L` whenever `paraConj L * L` is a unit. -/
theorem vecL2Inner_pwRes_col_eq_zero {p r : Type*} [Fintype p] [Fintype r] [DecidableEq r]
    {L : _root_.Matrix p r (_root_.RatFunc ℝ)} (hu : IsUnit (Matrix.paraConj L * L))
    (F : p → _root_.RatFunc ℝ) (j : r) :
    vecL2Inner (L.col j) (Matrix.pwRes L F) = 0 := by
  rw [vecL2Inner_def]
  have hae : ∀ᵐ ω : ℝ ∂volume,
      (∀ k : p, ((L k j).denom.map Complex.ofRealHom).eval (ω * Complex.I) ≠ 0) ∧
      (∀ k : p, (((Matrix.pwRes L F k).denom.map Complex.ofRealHom).eval
        (ω * Complex.I)) ≠ 0) :=
    (MeasureTheory.ae_all_iff.mpr fun k ↦ ae_denom_imag_ne_zero (L k j)).and
      (MeasureTheory.ae_all_iff.mpr fun k ↦ ae_denom_imag_ne_zero (Matrix.pwRes L F k))
  have hzero : ∫ ω : ℝ, ∑ k : p,
      star (evalℂ (L.col j k) (ω * Complex.I)) * evalℂ (Matrix.pwRes L F k) (ω * Complex.I) =
      0 := by
    refine MeasureTheory.integral_eq_zero_of_ae (hae.mono fun ω ⟨hLω, hRω⟩ ↦ ?_)
    have hpara_den : ∀ k : p,
        (((Matrix.paraConj L j k).denom.map Complex.ofRealHom).eval (ω * Complex.I)) ≠ 0 := by
      intro k
      rw [Matrix.paraConj_apply, compNeg_denom_evalℂ_ne_zero_iff, neg_ofReal_mul_I, eval_map_star]
      exact star_ne_zero.mpr (hLω k)
    have hterm : ∀ k : p,
        star (evalℂ (L.col j k) (ω * Complex.I)) * evalℂ (Matrix.pwRes L F k) (ω * Complex.I) =
          evalℂ (Matrix.paraConj L j k * Matrix.pwRes L F k) (ω * Complex.I) := fun k ↦ by
      rw [_root_.Matrix.col_apply, ← compNeg_evalℂ_imag, ← Matrix.paraConj_apply,
        evalℂ_mul (hpara_den k) (hRω k)]
    simp_rw [hterm]
    rw [← evalℂ_sum Finset.univ _ fun k _ ↦ denom_mul_evalℂ_ne_zero (hpara_den k) (hRω k)]
    have hrow : ∑ k : p, Matrix.paraConj L j k * Matrix.pwRes L F k =
        _root_.Matrix.mulVec (Matrix.paraConj L) (Matrix.pwRes L F) j := rfl
    rw [hrow, Matrix.paraConj_mulVec_pwRes hu F]; simp
  rw [hzero, mul_zero]

private theorem evalℂ_X_add_pos_inv_imag (a : ℝ) (ha : 0 < a) (ω : ℝ) :
    evalℂ ((_root_.RatFunc.X + _root_.RatFunc.C a : _root_.RatFunc ℝ)⁻¹) (ω * Complex.I) =
      (ω * Complex.I + a)⁻¹ := by
  have heq : (_root_.RatFunc.X + _root_.RatFunc.C a : _root_.RatFunc ℝ)⁻¹ =
      algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
        algebraMap (Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.X + Polynomial.C a) := by
    simp [one_div]
  have hq0 : (Polynomial.X + Polynomial.C a : Polynomial ℝ) ≠ 0 := by
    intro h0; have := congrArg (fun p : Polynomial ℝ ↦ p.coeff 0) h0; simp at this; linarith
  have hz : ((Polynomial.X + Polynomial.C a : Polynomial ℝ).map Complex.ofRealHom).eval
      (ω * Complex.I) ≠ 0 := by
    intro h0
    simp only [Polynomial.map_add, Polynomial.map_X, Polynomial.map_C, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_C] at h0
    have hre := congrArg Complex.re h0; simp at hre; linarith
  rw [heq, evalℂ_div_poly hq0 hz]; simp [one_div]

/-- Exact Cauchy--Lorentz calculation: `‖(X + 1)⁻¹‖²_{L₂(iℝ)} = 1 / 2`. -/
theorem vecL2Inner_X_add_one_inv_self :
    vecL2Inner (fun _ : Fin 1 ↦ (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹)
      (fun _ : Fin 1 ↦ (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹) = 1 / 2 := by
  rw [vecL2Inner_def]
  have hterm : ∀ ω : ℝ,
      star (evalℂ ((_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹) (ω * Complex.I)) *
        evalℂ ((_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹) (ω * Complex.I) =
          (((1 + ω ^ 2)⁻¹ : ℝ) : ℂ) := by
    intro ω
    have hev := evalℂ_X_add_pos_inv_imag 1 zero_lt_one ω
    simp only [map_one, Complex.ofReal_one] at hev
    rw [hev, Complex.star_def, map_inv₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      map_one, ← mul_inv]
    have hden : (ω * -Complex.I + 1) * (ω * Complex.I + 1) = (((1 + ω ^ 2 : ℝ) : ℂ)) := by
      push_cast; linear_combination (-((ω : ℂ) ^ 2)) * Complex.I_sq
    rw [hden, Complex.ofReal_inv]
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hterm]
  have hint_eq : (∫ ω : ℝ, (((1 + ω ^ 2)⁻¹ : ℝ) : ℂ)) =
      ((∫ ω : ℝ, (1 + ω ^ 2)⁻¹ : ℝ) : ℂ) := integral_ofReal
  rw [hint_eq, integral_univ_inv_one_add_sq]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi0]

/-- Exact Cauchy--Lorentz cross-inner-product: `⟨(X + 1)⁻¹, (X + 2)⁻¹⟩_{L₂(iℝ)} = 1 / 3`. -/
theorem vecL2Inner_X_add_one_inv_X_add_two_inv :
    vecL2Inner (fun _ : Fin 1 ↦ (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹)
      (fun _ : Fin 1 ↦ (_root_.RatFunc.X + 2 : _root_.RatFunc ℝ)⁻¹) = 1 / 3 := by
  rw [vecL2Inner_def]
  let f₁ : ℝ → ℝ := fun ω ↦ (1 / 3 : ℝ) * (1 + ω ^ 2)⁻¹
  let f₂ : ℝ → ℝ := fun ω ↦ (2 / 3 : ℝ) * (4 + ω ^ 2)⁻¹
  let g : ℝ → ℝ := fun ω ↦ ω / ((1 + ω ^ 2) * (4 + ω ^ 2))
  have hterm : ∀ ω : ℝ,
      star (evalℂ ((_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹) (ω * Complex.I)) *
        evalℂ ((_root_.RatFunc.X + 2 : _root_.RatFunc ℝ)⁻¹) (ω * Complex.I) =
        (((f₁ ω + f₂ ω : ℝ) : ℂ)) + Complex.I * ((g ω : ℝ) : ℂ) := by
    intro ω
    have h1 := evalℂ_X_add_pos_inv_imag 1 zero_lt_one ω
    have h2 := evalℂ_X_add_pos_inv_imag 2 (by norm_num) ω
    simp only [map_one, map_ofNat] at h1 h2
    rw [h1, h2, Complex.star_def, map_inv₀, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_one, map_one, ← mul_inv]
    have hden1 : (1 + ω ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (show (1 + ω ^ 2 : ℝ) ≠ 0 by positivity)
    have hden2 : (4 + ω ^ 2 : ℂ) ≠ 0 := by exact_mod_cast (show (4 + ω ^ 2 : ℝ) ≠ 0 by positivity)
    simp only [f₁, f₂, g]; push_cast
    refine (eq_inv_of_mul_eq_one_right ?_).symm
    field_simp [hden1, hden2]; ring_nf; simp [Complex.I_sq]; ring
  have hf₁_int : Integrable f₁ := integrable_inv_one_add_sq.const_mul (1 / 3)
  have hf₂_eq : f₂ = fun ω ↦ (1 / 6 : ℝ) * (1 + ((1 / 2 : ℝ) * ω) ^ 2)⁻¹ := by
    ext ω; dsimp [f₂]; field_simp; ring
  have hf₂_int : Integrable f₂ :=
    hf₂_eq ▸ (integrable_inv_one_add_mul_sq (by norm_num : (1 / 2 : ℝ) ≠ 0)).const_mul (1 / 6)
  have hf_int : Integrable (fun ω ↦ f₁ ω + f₂ ω) := hf₁_int.add hf₂_int
  have hg_int : Integrable g := by
    have hcont : Continuous g := continuous_iff_continuousAt.mpr fun ω ↦
      ContinuousAt.div continuousAt_id ((continuousAt_const.add (continuousAt_id.pow 2)).mul
        (continuousAt_const.add (continuousAt_id.pow 2))) (by positivity)
    refine ((integrable_inv_one_add_mul_sq (by norm_num : (1 / 2 : ℝ) ≠ 0)).const_mul
      (1 / 4 : ℝ)).mono' hcont.aestronglyMeasurable ?_
    filter_upwards with ω
    have hden_pos : 0 < (1 + ω ^ 2) * (4 + ω ^ 2) := by positivity
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hden_pos]
    have hnum : |ω| ≤ 1 + ω ^ 2 := by nlinarith [abs_nonneg ω, sq_abs ω]
    have h4 : (4 + ω ^ 2 : ℝ)⁻¹ = (1 / 4 : ℝ) * (1 + ((1 / 2 : ℝ) * ω) ^ 2)⁻¹ := by
      field_simp; ring
    calc |ω| / ((1 + ω ^ 2) * (4 + ω ^ 2))
        ≤ (1 + ω ^ 2) / ((1 + ω ^ 2) * (4 + ω ^ 2)) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
      _ = (4 + ω ^ 2)⁻¹ := by rw [div_mul_eq_div_div, div_self (by positivity), one_div]
      _ = (1 / 4 : ℝ) * (1 + ((1 / 2 : ℝ) * ω) ^ 2)⁻¹ := h4
  have hg_zero : ∫ ω : ℝ, g ω = 0 := by
    have hneg := Measure.integral_comp_mul_left g (-1 : ℝ)
    simp only [abs_inv, abs_neg, abs_one, inv_one, one_smul, neg_one_mul] at hneg
    have hodd : (fun ω : ℝ ↦ g (-ω)) = fun ω : ℝ ↦ -g ω := by ext ω; simp [g, neg_div]
    rw [hodd, integral_neg] at hneg; linarith
  have hf_intC : Integrable (fun ω : ℝ ↦ ((f₁ ω + f₂ ω : ℝ) : ℂ)) := hf_int.ofReal
  have hg_intC : Integrable (fun ω : ℝ ↦ Complex.I * ((g ω : ℝ) : ℂ)) :=
    (hg_int.ofReal (𝕜 := ℂ)).const_mul Complex.I
  have hint_f : (∫ ω : ℝ, ((f₁ ω + f₂ ω : ℝ) : ℂ)) = ((∫ ω : ℝ, f₁ ω + f₂ ω : ℝ) : ℂ) :=
    integral_ofReal
  have hint_g : (∫ ω : ℝ, ((g ω : ℝ) : ℂ)) = ((∫ ω : ℝ, g ω : ℝ) : ℂ) := integral_ofReal
  simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, hterm]
  rw [integral_add hf_intC hg_intC, hint_f, integral_const_mul, hint_g, hg_zero,
    Complex.ofReal_zero, mul_zero, add_zero, integral_add hf₁_int hf₂_int]
  have hf₁_val : ∫ ω : ℝ, f₁ ω = Real.pi / 3 := by
    dsimp [f₁]; rw [integral_const_mul, integral_univ_inv_one_add_sq]; ring
  have hf₂_val : ∫ ω : ℝ, f₂ ω = Real.pi / 3 := by
    rw [hf₂_eq, integral_const_mul, integral_univ_inv_one_add_mul_sq (1 / 2 : ℝ)]
    norm_num; ring
  rw [hf₁_val, hf₂_val]
  have hpi0 : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  push_cast; field_simp [hpi0]; ring

end L2InnerProduct

end PaperLib.RatFunc

namespace PaperLib.Polynomial

section RHPMirror

/-- RHP mirror polynomial `p^~(X) := (-1) ^ deg(p) • p(-X)` preserving monicity and reflecting
complex roots across the imaginary axis. -/
def rhpMirror (p : _root_.Polynomial ℝ) : _root_.Polynomial ℝ :=
  (-1 : ℝ) ^ p.natDegree • p.comp (-_root_.Polynomial.X)
theorem rhpMirror_def (p : _root_.Polynomial ℝ) :
    rhpMirror p = (-1 : ℝ) ^ p.natDegree • p.comp (-_root_.Polynomial.X) := by rfl

/-- `rhpMirror` preserves monicity. -/
theorem rhpMirror_monic {p : _root_.Polynomial ℝ} (hp : p.Monic) : (rhpMirror p).Monic := by
  rw [rhpMirror_def, _root_.Polynomial.smul_eq_C_mul]
  simpa [← _root_.Polynomial.C_pow] using hp.neg_one_pow_natDegree_mul_comp_neg_X

/-- `rhpMirror p` is nonzero whenever `p ≠ 0`. -/
theorem rhpMirror_ne_zero {p : _root_.Polynomial ℝ} (hp : p ≠ 0) : rhpMirror p ≠ 0 := by
  rw [rhpMirror_def, _root_.Polynomial.smul_eq_C_mul]
  exact mul_ne_zero (_root_.Polynomial.C_ne_zero.mpr (pow_ne_zero _ (by norm_num)))
    ((_root_.Polynomial.comp_neg_X_eq_zero_iff).not.mpr hp)

/-- `rhpMirror p` has the same `natDegree` as `p`. -/
@[simp] theorem natDegree_rhpMirror (p : _root_.Polynomial ℝ) :
    (rhpMirror p).natDegree = p.natDegree := by
  rw [rhpMirror_def, _root_.Polynomial.smul_eq_C_mul,
    _root_.Polynomial.natDegree_C_mul (pow_ne_zero _ (by norm_num))]
  exact _root_.Polynomial.natDegree_eq_of_degree_eq (_root_.Polynomial.degree_comp_neg_X (p := p))

/-- Complex evaluation formula for `rhpMirror p` at `z : ℂ`. -/
theorem eval_map_rhpMirror (p : _root_.Polynomial ℝ) (z : ℂ) :
    ((rhpMirror p).map Complex.ofRealHom).eval z =
      (-1 : ℂ) ^ p.natDegree * (p.map Complex.ofRealHom).eval (-z) := by
  rw [rhpMirror_def, _root_.Polynomial.smul_eq_C_mul, _root_.Polynomial.map_mul,
    _root_.Polynomial.map_C, _root_.Polynomial.map_comp, _root_.Polynomial.map_neg,
    _root_.Polynomial.map_X, _root_.Polynomial.eval_mul, _root_.Polynomial.eval_C,
    _root_.Polynomial.eval_comp, _root_.Polynomial.eval_neg, _root_.Polynomial.eval_X]
  simp

/-- If every complex root of `p : _root_.Polynomial ℝ` lies in the open right half-plane
`{z : ℂ | 0 < z.re}`, then `rhpMirror p` has no roots in `{z : ℂ | 0 ≤ z.re}`. -/
theorem eval_map_rhpMirror_ne_zero_of_re_nonneg {p : _root_.Polynomial ℝ}
    (hroots : ∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → 0 < z.re)
    {z : ℂ} (hz : 0 ≤ z.re) : ((rhpMirror p).map Complex.ofRealHom).eval z ≠ 0 := by
  rw [eval_map_rhpMirror]
  refine mul_ne_zero (pow_ne_zero _ (by norm_num)) fun h0 ↦ ?_
  have hpos := hroots (-z) h0
  rw [Complex.neg_re] at hpos; linarith

end RHPMirror

end PaperLib.Polynomial

namespace PaperLib.RatFunc

section Blaschke

/-- Rational Blaschke quotient `p / rhpMirror p` in `_root_.RatFunc ℝ`. -/
def blaschkeRat (p : _root_.Polynomial ℝ) : _root_.RatFunc ℝ :=
  algebraMap (_root_.Polynomial ℝ) (_root_.RatFunc ℝ) p /
    algebraMap (_root_.Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.rhpMirror p)
theorem blaschkeRat_def (p : _root_.Polynomial ℝ) :
    blaschkeRat p =
      algebraMap (_root_.Polynomial ℝ) (_root_.RatFunc ℝ) p /
        algebraMap (_root_.Polynomial ℝ) (_root_.RatFunc ℝ) (Polynomial.rhpMirror p) := by rfl

/-- When `p ≠ 0` has all complex roots in `{z : ℂ | 0 < z.re}`, `blaschkeRat p` belongs to
$\mathcal{RH}_\infty$. -/
theorem isRHInfty_blaschkeRat {p : _root_.Polynomial ℝ} (hp : p ≠ 0)
    (hroots : ∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → 0 < z.re) :
    IsRHInfty (blaschkeRat p) := by
  rw [isRHInfty_iff]
  refine ⟨?_, fun z hz ↦ ?_⟩
  · rw [isProper_def, blaschkeRat_def,
      _root_.RatFunc.intDegree_div (_root_.RatFunc.algebraMap_ne_zero hp)
        (_root_.RatFunc.algebraMap_ne_zero (Polynomial.rhpMirror_ne_zero hp)),
      _root_.RatFunc.intDegree_polynomial, _root_.RatFunc.intDegree_polynomial,
      Polynomial.natDegree_rhpMirror, sub_self]
  · intro h0
    apply Polynomial.eval_map_rhpMirror_ne_zero_of_re_nonneg hroots hz
    rcases _root_.RatFunc.denom_div_dvd p (Polynomial.rhpMirror p) with ⟨r, hr⟩
    rw [← blaschkeRat_def] at hr
    rw [hr, _root_.Polynomial.map_mul, _root_.Polynomial.eval_mul, h0, zero_mul]

/-- A rational Blaschke quotient has unit modulus everywhere on the imaginary axis `i ℝ`. -/
theorem norm_blaschkeRat_evalℂ_imag {p : _root_.Polynomial ℝ} (hp : p ≠ 0)
    (hroots : ∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → 0 < z.re) (ω : ℝ) :
    ‖evalℂ (blaschkeRat p) (ω * Complex.I)‖ = 1 := by
  have hden_ne : ((Polynomial.rhpMirror p).map Complex.ofRealHom).eval (ω * Complex.I) ≠ 0 :=
    Polynomial.eval_map_rhpMirror_ne_zero_of_re_nonneg hroots (by simp)
  rw [blaschkeRat_def, evalℂ_div_poly (Polynomial.rhpMirror_ne_zero hp) hden_ne,
    Polynomial.eval_map_rhpMirror, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul, neg_ofReal_mul_I, eval_map_star, norm_star]
  have hnum_ne : (p.map Complex.ofRealHom).eval ((ω : ℂ) * Complex.I) ≠ 0 := fun h0 ↦ by
    have := hroots ((ω : ℂ) * Complex.I) h0; simp at this
  exact div_self (norm_ne_zero_iff.mpr hnum_ne)

/-- A rational Blaschke quotient is contractive (`‖·‖ ≤ 1`) on the closed right half-plane
`{z : ℂ | 0 ≤ z.re}`. -/
theorem norm_blaschkeRat_evalℂ_le_one {p : _root_.Polynomial ℝ} (hp : p ≠ 0)
    (hroots : ∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → 0 < z.re)
    {z : ℂ} (hz : 0 ≤ z.re) : ‖evalℂ (blaschkeRat p) z‖ ≤ 1 := by
  have hden_ne : ((Polynomial.rhpMirror p).map Complex.ofRealHom).eval z ≠ 0 :=
    Polynomial.eval_map_rhpMirror_ne_zero_of_re_nonneg hroots hz
  rw [blaschkeRat_def, evalℂ_div_poly (Polynomial.rhpMirror_ne_zero hp) hden_ne,
    Polynomial.eval_map_rhpMirror, norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow,
    one_mul]
  let pC : _root_.Polynomial ℂ := p.map Complex.ofRealHom
  have hpC_splits : pC.Splits := IsAlgClosed.splits pC
  have hpC_ne0 : pC ≠ 0 := (_root_.Polynomial.map_ne_zero_iff Complex.ofRealHom.injective).mpr hp
  have hneg_ne : 0 < ‖pC.eval (-z)‖ := norm_pos_iff.mpr fun h0 ↦ by
    have hpos := hroots (-z) h0; rw [Complex.neg_re] at hpos; linarith
  refine (div_le_one hneg_ne).mpr ?_
  conv_rhs => rw [← norm_star]; dsimp only [pC]; rw [← eval_map_star p (-z)]
  rw [hpC_splits.eval_eq_prod_roots z, hpC_splits.eval_eq_prod_roots (star (-z)), norm_mul,
    norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  have hprod : ∀ m : Multiset ℂ, (∀ a ∈ m, 0 < a.re) →
      ‖(m.map fun a ↦ z - a).prod‖ ≤ ‖(m.map fun a ↦ star (-z) - a).prod‖ := by
    intro m hm
    induction m using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons,
        norm_mul, norm_mul]
      have ha_re : 0 < a.re := hm a (Multiset.mem_cons_self a s)
      have hfactor : ‖z - a‖ ≤ ‖star (-z) - a‖ := by
        rw [show star (-z) - a = -star (z + star a) by rw [star_neg, star_add, star_star]; ring,
          norm_neg, norm_star]
        have hsq : ‖z - a‖ ^ 2 ≤ ‖z + star a‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.normSq_apply]
          simp only [Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
            Complex.star_def, Complex.conj_re, Complex.conj_im]
          nlinarith
        exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      exact mul_le_mul hfactor (ih fun b hb ↦ hm b (Multiset.mem_cons_of_mem hb))
        (norm_nonneg _) (norm_nonneg _)
  exact hprod pC.roots fun a ha ↦ hroots a ((_root_.Polynomial.mem_roots hpC_ne0).mp ha)

/-- Value of a rational Blaschke quotient at `z = 0`:
`evalℂ (blaschkeRat p) 0 = (-1) ^ deg(p)`. -/
theorem blaschkeRat_evalℂ_zero {p : _root_.Polynomial ℝ} (hp : p ≠ 0)
    (hroots : ∀ z : ℂ, (p.map Complex.ofRealHom).eval z = 0 → 0 < z.re) :
    evalℂ (blaschkeRat p) 0 = (-1 : ℂ) ^ p.natDegree := by
  have hden_ne : ((Polynomial.rhpMirror p).map Complex.ofRealHom).eval 0 ≠ 0 :=
    Polynomial.eval_map_rhpMirror_ne_zero_of_re_nonneg hroots le_rfl
  rw [blaschkeRat_def, evalℂ_div_poly (Polynomial.rhpMirror_ne_zero hp) hden_ne,
    Polynomial.eval_map_rhpMirror, neg_zero]
  have hp0 : (p.map Complex.ofRealHom).eval 0 ≠ 0 := fun h0 ↦ by
    have := hroots 0 h0; simp at this
  have hinv : ((-1 : ℂ) ^ p.natDegree)⁻¹ = (-1 : ℂ) ^ p.natDegree :=
    inv_eq_of_mul_eq_one_left (by rw [← mul_pow]; simp)
  rw [mul_comm ((-1 : ℂ) ^ p.natDegree), ← div_div, div_self hp0, one_div, hinv]

end Blaschke

end PaperLib.RatFunc

section Witnesses

namespace PaperLib.Matrix

open scoped _root_.Matrix _root_.Matrix.Norms.L2Operator

private theorem ratFunc_X_add_C_ne_zero {a : ℝ} (ha : 0 < a) :
    (_root_.RatFunc.X + _root_.RatFunc.C a) ≠ 0 := fun h0 ↦ by
  have hev := congrArg (fun f : _root_.RatFunc ℝ ↦ RatFunc.evalℂ f 0) h0
  rw [RatFunc.evalℂ_add (by simp) (by simp), RatFunc.evalℂ_X, RatFunc.evalℂ_C,
    RatFunc.evalℂ_zero] at hev
  have hre := congrArg Complex.re hev
  simp only [zero_add, Complex.ofReal_re, Complex.zero_re] at hre; linarith

private theorem poly_X_add_C_ne_zero {a : ℝ} (ha : 0 < a) :
    (_root_.Polynomial.X + _root_.Polynomial.C a : _root_.Polynomial ℝ) ≠ 0 := fun h0 ↦ by
  have := congrArg (fun p : _root_.Polynomial ℝ ↦ p.coeff 0) h0
  simp only [_root_.Polynomial.coeff_add, _root_.Polynomial.coeff_X_zero, zero_add,
    _root_.Polynomial.coeff_C_zero, _root_.Polynomial.coeff_zero] at this
  linarith

private theorem evalℂ_X_add_one_inv_norm_le {z : ℂ} (hz : 0 ≤ z.re) :
    ‖RatFunc.evalℂ ((_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹) z‖ ≤ 1 := by
  have heq : (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹ =
      algebraMap (_root_.Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
        algebraMap (_root_.Polynomial ℝ) (_root_.RatFunc ℝ)
          (_root_.Polynomial.X + _root_.Polynomial.C 1) := by simp [one_div]
  have hnz : ((_root_.Polynomial.X + _root_.Polynomial.C 1 : _root_.Polynomial ℝ).map
      Complex.ofRealHom).eval z ≠ 0 := by
    intro h0; simp only [_root_.Polynomial.map_add, _root_.Polynomial.map_X,
      _root_.Polynomial.map_C, _root_.Polynomial.eval_add, _root_.Polynomial.eval_X,
      _root_.Polynomial.eval_C] at h0
    linarith [show z.re + 1 = 0 by simpa using congrArg Complex.re h0]
  rw [heq, RatFunc.evalℂ_div_poly (poly_X_add_C_ne_zero zero_lt_one) hnz]
  simp only [_root_.Polynomial.map_one, _root_.Polynomial.eval_one, _root_.Polynomial.map_add,
    _root_.Polynomial.map_X, _root_.Polynomial.map_C, _root_.Polynomial.eval_add,
    _root_.Polynomial.eval_X, _root_.Polynomial.eval_C, norm_div, norm_one]
  simpa [one_div] using inv_le_one_of_one_le₀
    ((by simp [hz] : (1 : ℝ) ≤ (z + 1).re).trans (Complex.re_le_norm (z + 1)))

private theorem X_add_one_inv_evalℂ_zero_eq :
    RatFunc.evalℂ ((_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹) 0 = 1 := by
  have heq : (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹ =
      algebraMap (_root_.Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
        algebraMap (_root_.Polynomial ℝ) (_root_.RatFunc ℝ)
          (_root_.Polynomial.X + _root_.Polynomial.C 1) := by simp [one_div]
  rw [heq, RatFunc.evalℂ_div_poly (poly_X_add_C_ne_zero zero_lt_one) (by simp)]; simp

/-- Coupled `2 × 2` internal feedback stability and LFT reduction witness: `P` and `K` have
genuine off-diagonal coupling, `(P, K)` is internally stable (`IsInternallyStableFeedback P K`),
`lftClosedLoop W_P P K = W_P * outputSensitivity P K`, and the closed-loop LFT and sensitivity
matrices retain nonzero off-diagonal coupling `(0, 1)`. -/
private theorem exists_fin2_internallyStableFeedback_lft_witness :
    ∃ (P K W_P : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ)),
      P 0 1 ≠ 0 ∧ K 0 1 ≠ 0 ∧ IsInternallyStableFeedback P K ∧ IsUnit (1 + P * K) ∧
      lftClosedLoop W_P P K = W_P * outputSensitivity P K ∧
      (inputSensitivity P K) 0 1 ≠ 0 ∧ (lftClosedLoop W_P P K) 0 1 ≠ 0 := by
  let g : _root_.RatFunc ℝ := (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹
  let U : _root_.Matrix (Fin 2) (Fin 2) ℝ := _root_.Matrix.of fun i j ↦
    if i = 1 ∧ j = 0 then -1 else 1
  let P : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ) :=
    _root_.Matrix.of fun i j ↦ ((1 / 4 : ℝ) * U i j) • g
  let K : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ) :=
    _root_.Matrix.of fun i j ↦ _root_.RatFunc.C ((1 / 4 : ℝ) * U i j)
  let W_P : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ) :=
    _root_.Matrix.of fun i j ↦ if i = j then 1 else if i = 0 ∧ j = 1 then g else 0
  have hP_RH : ∀ i j, RatFunc.IsRHInfty (P i j) := fun i j ↦
    RatFunc.isRHInfty_X_add_one_inv.smul ((1 / 4 : ℝ) * U i j)
  have hK_RH : ∀ i j, RatFunc.IsRHInfty (K i j) := fun i j ↦
    RatFunc.isRHInfty_C ((1 / 4 : ℝ) * U i j)
  have hW_RH : ∀ i j, RatFunc.IsRHInfty (W_P i j) := fun i j ↦ by
    dsimp [W_P]; split_ifs
    · exact RatFunc.isRHInfty_one
    · exact RatFunc.isRHInfty_X_add_one_inv
    · exact RatFunc.isRHInfty_zero
  have hKP_eq_PK : K * P = P * K := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [P, K, U, _root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.RatFunc.smul_eq_C_mul] <;>
      ring
  have hKP_entry : ∀ i j, (K * P) i j = if i = 0 ∧ j = 1 then (1 / 8 : ℝ) • g else
      if i = 1 ∧ j = 0 then (-1 / 8 : ℝ) • g else 0 := fun i j ↦ by
    have hC4 : _root_.RatFunc.C (4 : ℝ) = 4 := map_ofNat _root_.RatFunc.C 4
    have hC8 : _root_.RatFunc.C (8 : ℝ) = 8 := map_ofNat _root_.RatFunc.C 8
    fin_cases i <;> fin_cases j <;>
      simp [P, K, U, _root_.Matrix.mul_apply, Fin.sum_univ_two, _root_.RatFunc.smul_eq_C_mul,
        hC4, hC8] <;> ring
  have hKP_RH : ∀ i j, RatFunc.IsRHInfty ((K * P) i j) := fun i j ↦ by
    rw [hKP_entry i j]; split_ifs
    · exact RatFunc.isRHInfty_X_add_one_inv.smul (1 / 8 : ℝ)
    · exact RatFunc.isRHInfty_X_add_one_inv.smul (-1 / 8 : ℝ)
    · exact RatFunc.isRHInfty_zero
  have hKP_norm : ∀ z : ℂ, 0 ≤ z.re → ‖evalℂ (K * P) z‖ ≤ (1 / 2 : ℝ) := fun z hz ↦ by
    have hent : ∀ i j, ‖evalℂ (K * P) z i j‖ ≤ (1 / 8 : ℝ) := fun i j ↦ by
      rw [evalℂ_apply, hKP_entry i j]; have hg := evalℂ_X_add_one_inv_norm_le hz; split_ifs
      · rw [RatFunc.evalℂ_smul, norm_mul, Complex.norm_real]
        calc ‖(1 / 8 : ℝ)‖ * ‖RatFunc.evalℂ g z‖ ≤ (1 / 8) * 1 := by norm_num; exact hg
          _ = 1 / 8 := by norm_num
      · rw [RatFunc.evalℂ_smul, norm_mul, Complex.norm_real]
        calc ‖(-1 / 8 : ℝ)‖ * ‖RatFunc.evalℂ g z‖ ≤ (1 / 8) * 1 := by norm_num; exact hg
          _ = 1 / 8 := by norm_num
      · simp
    have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    calc ‖evalℂ (K * P) z‖
        ≤ Real.sqrt (Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) * (1 / 8 : ℝ) :=
          l2_opNorm_le_of_entry_le (by norm_num) hent
      _ = Real.sqrt 2 * 2 * (1 / 8 : ℝ) := by simp
      _ ≤ 2 * 2 * (1 / 8 : ℝ) := by gcongr
      _ = 1 / 2 := by norm_num
  obtain ⟨hSi_RH, hpt, _⟩ := isRHInfty_inv_one_add_of_norm_le hKP_RH
    (by norm_num : (1 / 2 : ℝ) < 1) hKP_norm
  have hSo_RH : ∀ i j, RatFunc.IsRHInfty (((1 + P * K)⁻¹) i j) := by
    rw [← hKP_eq_PK]; exact hSi_RH
  have hden1 : ∀ i j,
      (((1 : _root_.Matrix (Fin 2) (Fin 2) (_root_.RatFunc ℝ)) i j).denom.map
        Complex.ofRealHom).eval 0 ≠ 0 :=
    fun i j ↦ by by_cases h : i = j <;> simp [_root_.Matrix.one_apply, h]
  have hden_KP : ∀ i j, (((K * P) i j).denom.map Complex.ofRealHom).eval 0 ≠ 0 := fun i j ↦
    (hKP_RH i j).denom_evalℂ_ne_zero le_rfl
  have hden_1KP : ∀ i j, (((1 + K * P) i j).denom.map Complex.ofRealHom).eval 0 ≠ 0 :=
    fun i j ↦ by
      simpa only [_root_.Matrix.add_apply] using
        RatFunc.denom_add_evalℂ_ne_zero (hden1 i j) (hden_KP i j)
  have hev_1KP : evalℂ (1 + K * P) 0 = 1 + evalℂ (K * P) 0 := by
    rw [evalℂ_add hden1 hden_KP, evalℂ_one]
  have hu0 : IsUnit (evalℂ (1 + K * P) 0) := by rw [hev_1KP]; exact (hpt 0 le_rfl).1
  have hdet_ne : RatFunc.evalℂ (1 + K * P).det 0 ≠ 0 := by
    rw [evalℂ_det hden_1KP]; exact ((_root_.Matrix.isUnit_iff_isUnit_det _).mp hu0).ne_zero
  have huKP : IsUnit (1 + K * P) := (_root_.Matrix.isUnit_iff_isUnit_det _).mpr <|
    isUnit_iff_ne_zero.mpr fun h0 ↦ by rw [h0, RatFunc.evalℂ_zero] at hdet_ne; exact hdet_ne rfl
  have huPK : IsUnit (1 + P * K) := (isUnit_one_add_mul_comm P K).mp huKP
  have hSiK_RH : ∀ i j, RatFunc.IsRHInfty (((1 + K * P)⁻¹ * K) i j) := fun i j ↦ by
    rw [_root_.Matrix.mul_apply]; exact RatFunc.isRHInfty_sum Finset.univ _ fun l _ ↦
      (hSi_RH i l).mul (hK_RH l j)
  have hPSi_RH : ∀ i j, RatFunc.IsRHInfty ((P * (1 + K * P)⁻¹) i j) := fun i j ↦ by
    rw [_root_.Matrix.mul_apply]; exact RatFunc.isRHInfty_sum Finset.univ _ fun l _ ↦
      (hP_RH i l).mul (hSi_RH l j)
  have hstab : IsInternallyStableFeedback P K :=
    (isInternallyStableFeedback_iff P K).mpr ⟨huKP, hSi_RH, hSiK_RH, hPSi_RH, hSo_RH⟩
  have hP01 : P 0 1 ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun f : _root_.RatFunc ℝ ↦ RatFunc.evalℂ f 0) h0
    simp only [P, U, _root_.Matrix.of_apply, RatFunc.evalℂ_smul, RatFunc.evalℂ_zero,
      show ¬((0 : Fin 2) = 1 ∧ (1 : Fin 2) = 0) by decide, ↓reduceIte, mul_one] at hev
    dsimp [g] at hev; rw [X_add_one_inv_evalℂ_zero_eq] at hev; norm_num at hev
  have hK01 : K 0 1 ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun f : _root_.RatFunc ℝ ↦ RatFunc.evalℂ f 0) h0
    simp only [K, U, _root_.Matrix.of_apply, RatFunc.evalℂ_C, RatFunc.evalℂ_zero,
      show ¬((0 : Fin 2) = 1 ∧ (1 : Fin 2) = 0) by decide, ↓reduceIte, mul_one] at hev
    norm_num at hev
  have hlft := lftClosedLoop_eq_mul_outputSensitivity W_P huPK
  have hinv_ev0 : evalℂ ((1 + K * P)⁻¹) 0 = (1 + evalℂ (K * P) 0)⁻¹ := by
    rw [(evalℂ_inv hden_1KP hu0).2, hev_1KP]
  have hmul0 := _root_.Matrix.mul_nonsing_inv (1 + evalℂ (K * P) 0)
    ((_root_.Matrix.isUnit_iff_isUnit_det _).mp (hpt 0 le_rfl).1)
  have hg0 : RatFunc.evalℂ g 0 = 1 := X_add_one_inv_evalℂ_zero_eq
  have hM00 : (1 + evalℂ (K * P) 0) 0 0 = 1 := by simp [evalℂ_apply, hKP_entry 0 0]
  have hM01 : (1 + evalℂ (K * P) 0) 0 1 = 1 / 8 := by simp [evalℂ_apply, hKP_entry 0 1, hg0]
  have hM10 : (1 + evalℂ (K * P) 0) 1 0 = -1 / 8 := by simp [evalℂ_apply, hKP_entry 1 0, hg0]
  have hM11 : (1 + evalℂ (K * P) 0) 1 1 = 1 := by simp [evalℂ_apply, hKP_entry 1 1]
  have h01' := congrArg (fun N : _root_.Matrix (Fin 2) (Fin 2) ℂ ↦ N 0 1) hmul0
  have h11' := congrArg (fun N : _root_.Matrix (Fin 2) (Fin 2) ℂ ↦ N 1 1) hmul0
  simp only [_root_.Matrix.mul_apply, Fin.sum_univ_two, hM00, hM01, hM10, hM11, one_mul,
    _root_.Matrix.one_apply_eq,
    _root_.Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01' h11'
  have hinv11_val : (1 + evalℂ (K * P) 0)⁻¹ 1 1 = 64 / 65 := by
    linear_combination (64 / 65) * h11' + (8 / 65) * h01'
  have hinv01_val : (1 + evalℂ (K * P) 0)⁻¹ 0 1 = -8 / 65 := by
    linear_combination (64 / 65) * h01' - (8 / 65) * h11'
  have hSi01 : (inputSensitivity P K) 0 1 ≠ 0 := fun h0 ↦ by
    have hev : evalℂ (inputSensitivity P K) 0 0 1 = 0 := by
      rw [evalℂ_apply, h0, RatFunc.evalℂ_zero]
    rw [inputSensitivity_def, hinv_ev0, hinv01_val] at hev; norm_num at hev
  have hlft01 : (lftClosedLoop W_P P K) 0 1 ≠ 0 := fun h0 ↦ by
    rw [hlft, outputSensitivity_def, ← hKP_eq_PK] at h0
    have hev := congrArg (fun f : _root_.RatFunc ℝ ↦ RatFunc.evalℂ f 0) h0
    rw [← evalℂ_apply (W_P * (1 + K * P)⁻¹), evalℂ_mul (fun i j ↦ (hW_RH i j).denom_evalℂ_ne_zero
        le_rfl) (fun i j ↦ (hSi_RH i j).denom_evalℂ_ne_zero le_rfl), hinv_ev0,
      _root_.Matrix.mul_apply, Fin.sum_univ_two] at hev
    have hW00 : evalℂ W_P 0 0 0 = 1 := by simp [W_P]
    have hW01 : evalℂ W_P 0 0 1 = 1 := by simp [W_P, hg0]
    rw [hW00, hW01, hinv01_val, hinv11_val, RatFunc.evalℂ_zero] at hev; norm_num at hev
  exact ⟨P, K, W_P, hP01, hK01, hstab, huPK, hlft, hSi01, hlft01⟩

/-- Concrete `2 × 1` `pwProj` / `pwRes` witness: `pwProj L` fixes and `pwRes L` annihilates
vectors in `LinearMap.range L.mulVecLin`, while `pwRes L` is nonzero off `range L.mulVecLin`. -/
private theorem exists_fin2_fin1_pwProj_pwRes_witness :
    ∃ (L : _root_.Matrix (Fin 2) (Fin 1) (_root_.RatFunc ℝ))
      (F_in F_out : Fin 2 → _root_.RatFunc ℝ),
      L.rank = Fintype.card (Fin 1) ∧ IsUnit (paraConj L * L) ∧
      F_in ∈ LinearMap.range L.mulVecLin ∧ pwProj L *ᵥ F_in = F_in ∧ pwRes L F_in = 0 ∧
      F_out ∉ LinearMap.range L.mulVecLin ∧ pwRes L F_out ≠ 0 := by
  let L : _root_.Matrix (Fin 2) (Fin 1) (_root_.RatFunc ℝ) := _root_.Matrix.of fun i _ ↦
    if i = 0 then (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹
    else (_root_.RatFunc.X + 2 : _root_.RatFunc ℝ)⁻¹
  let F_in : Fin 2 → _root_.RatFunc ℝ := L.col 0
  let F_out : Fin 2 → _root_.RatFunc ℝ := fun i ↦ if i = 0 then 1 else 0
  have hL00 : L 0 0 ≠ 0 := by
    have hX1 : (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ) ≠ 0 := by
      simpa using ratFunc_X_add_C_ne_zero zero_lt_one
    simpa [L] using inv_ne_zero hX1
  have hL10 : L 1 0 ≠ 0 := by
    have hX2 : (_root_.RatFunc.X + 2 : _root_.RatFunc ℝ) ≠ 0 := by
      have := ratFunc_X_add_C_ne_zero (a := 2) (by norm_num); rwa [map_ofNat] at this
    simpa [L] using inv_ne_zero hX2
  have hcol_li : LinearIndependent (_root_.RatFunc ℝ) L.col := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    have h0 := congrFun hc 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply,
      smul_eq_mul, _root_.Matrix.col_apply, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right hL00
  have hrank : L.rank = Fintype.card (Fin 1) := by
    rw [_root_.Matrix.rank_eq_finrank_span_cols,
      linearIndependent_iff_card_eq_finrank_span.mp hcol_li, Set.finrank]
  have hu : IsUnit (paraConj L * L) := isUnit_paraConj_mul_of_rank_eq hrank
  have hmem : F_in ∈ LinearMap.range L.mulVecLin :=
    ⟨fun _ ↦ 1, by ext i; simp [F_in, _root_.Matrix.mulVec, dotProduct]⟩
  have hnot_mem : F_out ∉ LinearMap.range L.mulVecLin := by
    rintro ⟨c, hc⟩; have h1 := congrFun hc 1
    simp only [_root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, F_out, show (1 : Fin 2) ≠ 0 by decide,
      ↓reduceIte] at h1
    have hc0 : c 0 = 0 := (mul_eq_zero.mp h1).resolve_left hL10
    have h0 := congrFun hc 0
    simp only [_root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, F_out, ↓reduceIte, hc0, mul_zero] at h0
    exact one_ne_zero h0.symm
  exact ⟨L, F_in, F_out, hrank, hu, hmem, pwProj_mulVec_of_mem_range hu hmem,
    pwRes_eq_zero_of_mem_range hu hmem, hnot_mem,
    (pwRes_eq_zero_iff_mem_range hu F_out).not.mpr hnot_mem⟩

end PaperLib.Matrix

namespace PaperLib.RatFunc

/-- Concrete `1 × 1` separation between frequency-wise rational projection and constant-scalar
Gram--Schmidt projection: `(X + 2)⁻¹` lies in the `_root_.RatFunc ℝ`-column range of
`L = [(X + 1)⁻¹]` with `pwRes L F = 0`, yet its literal constant $L_2(i\mathbb{R})$ Gram--Schmidt
residual `F - (⟨L₀, F⟩ / ⟨L₀, L₀⟩).re • L₀` (and indeed `F - c • L₀` for every constant `c : ℝ`)
is nonzero. -/
private theorem exists_fin1_constant_gramSchmidt_vs_pwRes_witness :
    ∃ (L : _root_.Matrix (Fin 1) (Fin 1) (_root_.RatFunc ℝ)) (L₀ F : Fin 1 → _root_.RatFunc ℝ),
      L₀ = L.col 0 ∧ IsUnit (Matrix.paraConj L * L) ∧ F ∈ LinearMap.range L.mulVecLin ∧
      Matrix.pwRes L F = 0 ∧ vecL2Inner L₀ F / vecL2Inner L₀ L₀ = (2 / 3 : ℂ) ∧
      F - ((vecL2Inner L₀ F / vecL2Inner L₀ L₀).re) • L₀ ≠ 0 ∧ ∀ c : ℝ, F - c • L₀ ≠ 0 := by
  let L : _root_.Matrix (Fin 1) (Fin 1) (_root_.RatFunc ℝ) :=
    _root_.Matrix.of fun _ _ ↦ (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹
  let L₀ : Fin 1 → _root_.RatFunc ℝ := fun _ ↦ (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹
  let F : Fin 1 → _root_.RatFunc ℝ := fun _ ↦ (_root_.RatFunc.X + 2 : _root_.RatFunc ℝ)⁻¹
  have hX1 : (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ) ≠ 0 := fun h0 ↦ by
    have hev := congrArg (fun f : _root_.RatFunc ℝ ↦ evalℂ f 0) h0
    rw [evalℂ_add (by simp) (by simp), evalℂ_X, evalℂ_one, evalℂ_zero] at hev; norm_num at hev
  have hL00 : L 0 0 ≠ 0 := by simp [L, inv_ne_zero hX1]
  have hcol_li : LinearIndependent (_root_.RatFunc ℝ) L.col := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; fin_cases i
    have h0 := congrFun hc 0
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Pi.smul_apply,
      smul_eq_mul, _root_.Matrix.col_apply, Pi.zero_apply] at h0
    exact (mul_eq_zero.mp h0).resolve_right hL00
  have hu : IsUnit (Matrix.paraConj L * L) :=
    Matrix.isUnit_paraConj_mul_of_linearIndependent_col hcol_li
  have hmem : F ∈ LinearMap.range L.mulVecLin := by
    refine ⟨fun _ ↦ (_root_.RatFunc.X + 1) / (_root_.RatFunc.X + 2), ?_⟩; ext i
    simp only [_root_.Matrix.mulVecLin_apply, _root_.Matrix.mulVec, dotProduct, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, L, _root_.Matrix.of_apply, F, div_eq_mul_inv]
    rw [← mul_assoc, inv_mul_cancel₀ hX1, one_mul]
  have hgs : vecL2Inner L₀ F / vecL2Inner L₀ L₀ = (2 / 3 : ℂ) := by
    dsimp [L₀, F]; rw [vecL2Inner_X_add_one_inv_X_add_two_inv, vecL2Inner_X_add_one_inv_self]
    norm_num
  have hconst_ne : ∀ c : ℝ, F - c • L₀ ≠ 0 := fun c hc ↦ by
    have h0 := congrFun hc 0
    simp only [Pi.sub_apply, Pi.smul_apply, Pi.zero_apply, sub_eq_zero, F, L₀] at h0
    have hev0 := congrArg (fun f : _root_.RatFunc ℝ ↦ evalℂ f 0) h0
    have hev1 := congrArg (fun f : _root_.RatFunc ℝ ↦ evalℂ f 1) h0
    have hpoly1 : (_root_.Polynomial.X + 1 : _root_.Polynomial ℝ) ≠ 0 := fun h ↦ by
      have := congrArg (fun p : _root_.Polynomial ℝ ↦ p.coeff 0) h; norm_num at this
    have hpoly2 : (_root_.Polynomial.X + 2 : _root_.Polynomial ℝ) ≠ 0 := fun h ↦ by
      have := congrArg (fun p : _root_.Polynomial ℝ ↦ p.coeff 0) h; norm_num at this
    have hX1_eq : (_root_.RatFunc.X + 1 : _root_.RatFunc ℝ)⁻¹ =
        algebraMap (_root_.Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
          algebraMap (_root_.Polynomial ℝ) (_root_.RatFunc ℝ) (_root_.Polynomial.X + 1) := by
      simp [one_div]
    have hX2_eq : (_root_.RatFunc.X + 2 : _root_.RatFunc ℝ)⁻¹ =
        algebraMap (_root_.Polynomial ℝ) (_root_.RatFunc ℝ) 1 /
          algebraMap (_root_.Polynomial ℝ) (_root_.RatFunc ℝ) (_root_.Polynomial.X + 2) := by
      simp [one_div, map_ofNat]
    rw [evalℂ_smul, hX1_eq, hX2_eq, evalℂ_div_poly hpoly2 (by simp),
      evalℂ_div_poly hpoly1 (by simp)] at hev0
    rw [evalℂ_smul, hX1_eq, hX2_eq, evalℂ_div_poly hpoly2 (by simp; norm_num),
      evalℂ_div_poly hpoly1 (by simp)] at hev1
    simp only [_root_.Polynomial.map_one, _root_.Polynomial.eval_one, _root_.Polynomial.map_add,
      _root_.Polynomial.map_X, _root_.Polynomial.map_ofNat, _root_.Polynomial.eval_add,
      _root_.Polynomial.eval_X, _root_.Polynomial.eval_ofNat, zero_add, one_div] at hev0 hev1
    have hre0 := congrArg Complex.re hev0
    have hre1 := congrArg Complex.re hev1
    norm_num at hre0 hre1; linarith
  exact ⟨L, L₀, F, rfl, hu, hmem, Matrix.pwRes_eq_zero_of_mem_range hu hmem, hgs,
    hconst_ne _, hconst_ne⟩

/-- Blaschke witness for `p = X - 1`: `blaschkeRat (X - 1) = (X - 1) / (X + 1)` lies in
$\mathcal{RH}_\infty$, has unit modulus along `i ℝ`, is contractive on `{z : ℂ | 0 ≤ z.re}`, and
evaluates to `-1` at `z = 0`. -/
private theorem blaschkeRat_X_sub_one_witness :
    IsRHInfty (blaschkeRat (_root_.Polynomial.X - 1)) ∧
    (∀ ω : ℝ, ‖evalℂ (blaschkeRat (_root_.Polynomial.X - 1)) (ω * Complex.I)‖ = 1) ∧
    (∀ z : ℂ, 0 ≤ z.re → ‖evalℂ (blaschkeRat (_root_.Polynomial.X - 1)) z‖ ≤ 1) ∧
    evalℂ (blaschkeRat (_root_.Polynomial.X - 1)) 0 = -1 := by
  have hp : (_root_.Polynomial.X - 1 : _root_.Polynomial ℝ) ≠ 0 := by
    intro h0; have := congrArg (fun p : _root_.Polynomial ℝ ↦ p.coeff 0) h0; norm_num at this
  have hroots : ∀ z : ℂ,
      ((_root_.Polynomial.X - 1 : _root_.Polynomial ℝ).map Complex.ofRealHom).eval z = 0 →
        0 < z.re := by
    intro z hz
    simp only [_root_.Polynomial.map_sub, _root_.Polynomial.map_X, _root_.Polynomial.map_one,
      _root_.Polynomial.eval_sub, _root_.Polynomial.eval_X, _root_.Polynomial.eval_one,
      sub_eq_zero] at hz
    rw [hz]; simp
  have hev0 := blaschkeRat_evalℂ_zero hp hroots
  rw [← _root_.Polynomial.C_1, _root_.Polynomial.natDegree_X_sub_C, pow_one] at hev0
  refine ⟨isRHInfty_blaschkeRat hp hroots, norm_blaschkeRat_evalℂ_imag hp hroots,
    fun z hz ↦ norm_blaschkeRat_evalℂ_le_one hp hroots hz, hev0⟩

end PaperLib.RatFunc

end Witnesses

end
