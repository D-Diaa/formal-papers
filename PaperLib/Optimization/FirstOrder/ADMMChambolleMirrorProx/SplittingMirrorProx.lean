/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.ADMM.Convergence
public import PaperLib.Optimization.FirstOrder.AcceleratedProximal
public import Mathlib.Analysis.Normed.Module.Dual
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

import TauCeti.Analysis.Convex.Conjugate
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.Strong
import TauCeti.Analysis.Convex.Subdifferential
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.EReal.Operations
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# ADMM, Chambolle–Pock Primal–Dual Splitting, Bregman Mirror Descent, and Mirror-Prox

Non-asymptotic convergence theory for four first-order convex optimization and monotone variational
inequality families over real Hilbert and normed spaces under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):
1. Two-block ADMM $O(1/N)$ ergodic (`admm_ergodicPrimalDual_oneOverK_rate`) and strongly convex
   smooth linear contraction (`admm_stronglyConvex_smooth_linearRate`) rates.
2. Chambolle–Pock $O(1/N)$ ergodic saddle-point gap (`chambollePock_saddlePoint_gapRate`,
   `chambollePock_operatorSaddleGap_rate`).
3. Bregman Mirror Descent regret (`bregmanMirrorDescent_threePoint_regret`,
   `bregmanMirrorDescent_ergodic_oneOverSqrtK`), simplex multiplicative weights
   (`simplexMultiplicativeWeights_sqrtLogD_regret`), and Nesterov–FISTA
   (`nesterovFista_oneOverKSq_rate`).
4. Nemirovski Bregman Mirror-Prox (`bregmanMirrorProx_twoStep_le`,
   `nemirovskiMirrorProx_monotoneVI_oneOverK`) and non-vacuity witnesses on `ℝ` and `Fin 2`.
-/

open scoped RealInnerProductSpace NNReal BigOperators

namespace Optimization.ADMMMultilinearNetCode

public section

/-! ## Section 1: Two-Block ADMM Ergodic $O(1/N)$ Rate and Linear Convergence -/

section ADMMCore
variable {H H₁ H₂ H₃ : Type*}
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
variable [NormedAddCommGroup H₃] [InnerProductSpace ℝ H₃]
private lemma inv_mul_sum_const {N : ℕ} (hN : 0 < N) (a : ℝ) :
    (N : ℝ)⁻¹ * ∑ _k ∈ Finset.range N, a = a := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← mul_assoc,
    inv_mul_cancel₀ hN_pos.ne', one_mul]

private lemma tan_of_convexOn_hasFDerivAt {f : H → ℝ} {gradf : H → H}
    (hgrad : ∀ u, HasFDerivAt f (innerSL ℝ (gradf u)) u) (hf_conv : ConvexOn ℝ Set.univ f)
    (a b : H) : f a + ⟪gradf a, b - a⟫ ≤ f b := by
  simpa [innerSL_apply_apply] using
    (strongConvexOn_zero.mpr hf_conv).add_add_le_of_hasFDerivWithinAt
      (Set.mem_univ a) (Set.mem_univ b) (hgrad a).hasFDerivWithinAt

/-- Saddle point `(xStar, zStar, lamStar)` of the two-block ADMM Lagrangian. -/
@[expose] def IsAdmmSaddlePoint [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃)
    (c : H₃) (xStar : H₁) (zStar : H₂) (lamStar : H₃) : Prop :=
  A xStar + B zStar = c ∧ (-A.adjoint lamStar) ∈ TauCeti.subdifferential (innerₗ H₁) f xStar ∧
    (-B.adjoint lamStar) ∈ TauCeti.subdifferential (innerₗ H₂) g zStar

/-- Exact two-block ADMM trajectory with dual ascent `lam (k + 1) = lam k + ρ • r_{k+1}`. -/
@[expose] def IsExactAdmmTraj [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    (f : H₁ → EReal) (g : H₂ → EReal) (A : H₁ →L[ℝ] H₃) (B : H₂ →L[ℝ] H₃)
    (c : H₃) (ρ : ℝ) (x : ℕ → H₁) (z : ℕ → H₂) (lam : ℕ → H₃) : Prop :=
  ∀ k : ℕ, (-A.adjoint (lam k + ρ • (A (x (k + 1)) + B (z k) - c))) ∈
      TauCeti.subdifferential (innerₗ H₁) f (x (k + 1)) ∧
    (-B.adjoint (lam k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c))) ∈
      TauCeti.subdifferential (innerₗ H₂) g (z (k + 1)) ∧
    lam (k + 1) = lam k + ρ • (A (x (k + 1)) + B (z (k + 1)) - c)

private lemma exists_dual_align (v : H₃) {r : ℝ} (hr : 0 ≤ r) :
    ∃ d : H₃, ‖d‖ ≤ r ∧ ⟪d, v⟫ = r * ‖v‖ := by
  by_cases hv : v = 0
  · exact ⟨0, by simp [hr], by simp [hv]⟩
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨(r / ‖v‖) • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hr hpos.le),
        div_mul_cancel₀ r hpos.ne']
    · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, sq]; field_simp

private lemma admm_step_variational_le [CompleteSpace H₁] [CompleteSpace H₂] [CompleteSpace H₃]
    {f : H₁ → EReal} {g : H₂ → EReal} {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ}
    (hρ : 0 < ρ) {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃}
    (htraj : IsExactAdmmTraj f g A B c ρ x z lam) {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar) (μ : H₃) (k : ℕ) :
    (f (x (k + 1))).toReal - (f xStar).toReal + (g (z (k + 1))).toReal - (g zStar).toReal +
        ⟪μ, A (x (k + 1)) + B (z (k + 1)) - c⟫ ≤
      ((1 / (2 * ρ)) * ‖lam k - μ‖ ^ 2 + (ρ / 2) * ‖B (z k - zStar)‖ ^ 2) -
        ((1 / (2 * ρ)) * ‖lam (k + 1) - μ‖ ^ 2 + (ρ / 2) * ‖B (z (k + 1) - zStar)‖ ^ 2) := by
  obtain ⟨hfeas, hsF, hsG⟩ := hsad; obtain ⟨hxsub, hzsub, hlam⟩ := htraj k
  set r₁ := A (x (k + 1)) + B (z (k + 1)) - c; set dB := B (z (k + 1) - z k)
  have hfx := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hxsub
    (TauCeti.ne_top_of_mem_subdifferential _ hsF)
  rw [innerₗ_apply_apply, show lam k + ρ • (A (x (k + 1)) + B (z k) - c) = lam (k + 1) - ρ • dB by
      rw [hlam, show A (x (k + 1)) + B (z k) - c = r₁ - dB by simp only [r₁, dB, map_sub]; abel,
        smul_sub]; abel,
    inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub,
    show A xStar - A (x (k + 1)) = -(A (x (k + 1)) - A xStar) by abel, inner_neg_left, neg_neg,
    show A (x (k + 1)) - A xStar = r₁ - B (z (k + 1) - zStar) by
      simp only [r₁, map_sub]; rw [← hfeas]; abel, inner_sub_right, real_inner_smul_right] at hfx
  have hgz := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hzsub
    (TauCeti.ne_top_of_mem_subdifferential _ hsG)
  rw [innerₗ_apply_apply, ← hlam, inner_neg_right, ContinuousLinearMap.adjoint_inner_right,
    map_sub, show B zStar - B (z (k + 1)) = -B (z (k + 1) - zStar) by rw [map_sub]; abel,
    inner_neg_left, neg_neg] at hgz
  have h1 : ⟪r₁ - B (z (k + 1) - zStar), lam (k + 1)⟫ + ⟪B (z (k + 1) - zStar), lam (k + 1)⟫ =
      ⟪lam (k + 1), r₁⟫ := by rw [inner_sub_left, real_inner_comm r₁]; ring
  have h2 : ⟪r₁ - B (z (k + 1) - zStar), dB⟫ = ⟪dB, r₁⟫ - ⟪dB, B (z (k + 1) - zStar)⟫ := by
    rw [inner_sub_left, real_inner_comm dB r₁, real_inner_comm dB (B _)]
  have hsum_fg : (f (x (k + 1))).toReal - (f xStar).toReal + (g (z (k + 1))).toReal -
      (g zStar).toReal + ⟪μ, r₁⟫ ≤
      ⟪μ - lam (k + 1), r₁⟫ + ρ * ⟪dB, r₁⟫ - ρ * ⟪dB, B (z (k + 1) - zStar)⟫ := by
    rw [inner_sub_left]; nlinarith
  have hlam_id : ⟪μ - lam (k + 1), r₁⟫ =
      (1 / (2 * ρ)) * (‖lam k - μ‖ ^ 2 - ‖lam (k + 1) - μ‖ ^ 2) - (ρ / 2) * ‖r₁‖ ^ 2 := by
    have hsq := norm_sub_sq_real (x := lam (k + 1) - μ) (y := ρ • r₁)
    rw [show (lam (k + 1) - μ) - ρ • r₁ = lam k - μ by rw [hlam]; abel, norm_smul,
      Real.norm_eq_abs, abs_of_pos hρ, mul_pow, real_inner_smul_right,
      show ⟪lam (k + 1) - μ, r₁⟫ = -⟪μ - lam (k + 1), r₁⟫ by
        rw [← neg_sub μ, inner_neg_left]] at hsq
    have hdiv : 2 * ρ * ⟪μ - lam (k + 1), r₁⟫ =
        ‖lam k - μ‖ ^ 2 - ‖lam (k + 1) - μ‖ ^ 2 - ρ ^ 2 * ‖r₁‖ ^ 2 := by linarith
    have : 2 * ρ ≠ 0 := by positivity
    rw [show ⟪μ - lam (k + 1), r₁⟫ = (2 * ρ * ⟪μ - lam (k + 1), r₁⟫) / (2 * ρ) by field_simp, hdiv]
    field_simp
  have hBz_id : -ρ * ⟪dB, B (z (k + 1) - zStar)⟫ =
      (ρ / 2) * (‖B (z k - zStar)‖ ^ 2 - ‖B (z (k + 1) - zStar)‖ ^ 2 - ‖dB‖ ^ 2) := by
    have hsq := norm_sub_sq_real (x := B (z (k + 1) - zStar)) (y := dB)
    rw [show B (z (k + 1) - zStar) - dB = B (z k - zStar) by
      simp only [dB, ← map_sub]; congr 1; abel, real_inner_comm dB (B (z (k + 1) - zStar))] at hsq
    nlinarith
  have hdamp : 0 ≤ (ρ / 2) * ‖r₁ - dB‖ ^ 2 := by positivity
  rw [norm_sub_sq_real, real_inner_comm dB r₁] at hdamp; linarith

/-- **Weighted primal–dual $O(1/N)$ ergodic convergence rate for exact two-block convex ADMM**:
gives domain finiteness, weighted Lagrangian-plus-feasibility and objective-plus-feasibility
bounds, plus individual $O(1/N)$ feasibility and objective gap bounds. -/
theorem admm_ergodicPrimalDual_oneOverK_rate [CompleteSpace H₁] [CompleteSpace H₂]
    [CompleteSpace H₃] {f : H₁ → EReal} {g : H₂ → EReal}
    {A : H₁ →L[ℝ] H₃} {B : H₂ →L[ℝ] H₃} {c : H₃} {ρ : ℝ} (hρ : 0 < ρ)
    (hf_conv : Convex ℝ {p : H₁ × ℝ | f p.1 ≤ (p.2 : EReal)}) (hf_bot : ∀ u, f u ≠ ⊥)
    (hg_conv : Convex ℝ {p : H₂ × ℝ | g p.1 ≤ (p.2 : EReal)}) (hg_bot : ∀ w, g w ≠ ⊥)
    {x : ℕ → H₁} {z : ℕ → H₂} {lam : ℕ → H₃} (htraj : IsExactAdmmTraj f g A B c ρ x z lam)
    {xStar : H₁} {zStar : H₂} {lamStar : H₃}
    (hsad : IsAdmmSaddlePoint f g A B c xStar zStar lamStar)
    {N : ℕ} (hN : 0 < N) {r : ℝ} (hr : 0 ≤ r) :
    let xBar := ADMM.ergodicAvg x N; let zBar := ADMM.ergodicAvg z N; let R := A xBar + B zBar - c
    let D₀ : ℝ := (1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    let D₀Plus : ℝ :=
      (1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2
    f xBar ≠ ⊤ ∧ g zBar ≠ ⊤ ∧
      ((f xBar).toReal + (g zBar).toReal + ⟪lamStar, R⟫ -
          ((f xStar).toReal + (g zStar).toReal) + r * ‖R‖ ≤
        ((1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + r) ^ 2 +
          (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) / (N : ℝ)) ∧
      ((f xBar).toReal + (g zBar).toReal - ((f xStar).toReal + (g zStar).toReal) + r * ‖R‖ ≤
        ((1 / (2 * ρ)) * (‖lam 0‖ + r) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) / (N : ℝ)) ∧
      ‖R‖ ≤ D₀Plus / (N : ℝ) ∧
      |(f xBar).toReal + (g zBar).toReal - ((f xStar).toReal + (g zStar).toReal)| ≤
        (D₀ + ‖lamStar‖ * D₀Plus) / (N : ℝ) := by
  dsimp only
  set xBar := ADMM.ergodicAvg x N; set zBar := ADMM.ergodicAvg z N; set R := A xBar + B zBar - c
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hx_top : ∀ k, f (x (k + 1)) ≠ ⊤ :=
    fun k ↦ TauCeti.ne_top_of_mem_subdifferential _ (htraj k).1
  have hz_top : ∀ k, g (z (k + 1)) ≠ ⊤ := fun k ↦
    TauCeti.ne_top_of_mem_subdifferential _ (htraj k).2.1
  have hxBar_top : f xBar ≠ ⊤ :=
    ADMM.ergodicAvg_mem_of_convex (TauCeti.convex_setOf_ne_top hf_conv) hN (fun k _ ↦ hx_top k)
  have hzBar_top : g zBar ≠ ⊤ :=
    ADMM.ergodicAvg_mem_of_convex (TauCeti.convex_setOf_ne_top hg_conv) hN (fun k _ ↦ hz_top k)
  have htele : ∀ μ : H₃,
      (f xBar).toReal - (f xStar).toReal + (g zBar).toReal - (g zStar).toReal + ⟪μ, R⟫ ≤
        ((1 / (2 * ρ)) * ‖lam 0 - μ‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) / (N : ℝ) := fun μ ↦ by
    set φ : ℕ → ℝ := fun k ↦ (1 / (2 * ρ)) * ‖lam k - μ‖ ^ 2 + (ρ / 2) * ‖B (z k - zStar)‖ ^ 2
    have hsum := Finset.sum_le_sum (s := Finset.range N)
      (fun k _ ↦ admm_step_variational_le hρ htraj hsad μ k)
    rw [Finset.sum_range_sub' φ N] at hsum
    have hφN : 0 ≤ φ N := by dsimp only [φ]; positivity
    have hfj := ADMM.convexOn_eval_ergodicAvg (TauCeti.convexOn_toReal hf_conv hf_bot) hN
      (fun k _ ↦ hx_top k)
    have hgj := ADMM.convexOn_eval_ergodicAvg (TauCeti.convexOn_toReal hg_conv hg_bot) hN
      (fun k _ ↦ hz_top k)
    have hR : ⟪μ, R⟫ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N,
        ⟪μ, A (x (k + 1)) + B (z (k + 1)) - c⟫ := by
      rw [show R = (N : ℝ)⁻¹ • ∑ k ∈ Finset.range N, (A (x (k + 1)) + B (z (k + 1)) - c) by
        simp only [R, xBar, zBar, ADMM.ergodicAvg_def, Finset.sum_sub_distrib,
          Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_sub, smul_add,
          map_smul, map_sum, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hN_pos.ne',
          one_smul],
        real_inner_smul_right, inner_sum]
    have hmul := mul_le_mul_of_nonneg_left (show ∑ k ∈ Finset.range N,
        ((f (x (k + 1))).toReal - (f xStar).toReal + (g (z (k + 1))).toReal - (g zStar).toReal +
          ⟪μ, A (x (k + 1)) + B (z (k + 1)) - c⟫) ≤ φ 0 by linarith) (inv_nonneg.mpr hN_pos.le)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, mul_add, mul_sub,
      inv_mul_sum_const hN, ← hR] at hmul
    rw [div_eq_inv_mul]; dsimp only [φ] at hmul; linarith
  have hlag_nn : 0 ≤ (f xBar).toReal + (g zBar).toReal + ⟪lamStar, R⟫ -
      ((f xStar).toReal + (g zStar).toReal) := by
    have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₁) hsad.2.1 hxBar_top
    have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H₂) hsad.2.2 hzBar_top
    rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub] at h1
    rw [innerₗ_apply_apply, inner_neg_right, ContinuousLinearMap.adjoint_inner_right, map_sub] at h2
    have : ⟪lamStar, R⟫ = ⟪A xBar - A xStar, lamStar⟫ + ⟪B zBar - B zStar, lamStar⟫ := by
      rw [show R = (A xBar - A xStar) + (B zBar - B zStar) by simp only [R]; rw [← hsad.1]; abel,
        inner_add_right, real_inner_comm, real_inner_comm lamStar (B zBar - B zStar)]
    linarith
  have hcoeff : 0 ≤ 1 / (2 * ρ) := by positivity
  have hweighted : ∀ (μ₀ : H₃) {w : ℝ}, 0 ≤ w →
      (f xBar).toReal + (g zBar).toReal + ⟪μ₀, R⟫ -
          ((f xStar).toReal + (g zStar).toReal) + w * ‖R‖ ≤
        ((1 / (2 * ρ)) * (‖lam 0 - μ₀‖ + w) ^ 2 +
          (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) / (N : ℝ) := fun μ₀ {w} hw ↦ by
    obtain ⟨d, hd_norm, hd_inner⟩ := exists_dual_align R hw
    have h1 := htele (μ₀ + d); rw [inner_add_left, hd_inner] at h1
    have htri : ‖lam 0 - (μ₀ + d)‖ ≤ ‖lam 0 - μ₀‖ + w := by
      rw [show lam 0 - (μ₀ + d) = (lam 0 - μ₀) - d by abel]
      exact (norm_sub_le _ _).trans (by linarith)
    have hnorm : ‖lam 0 - (μ₀ + d)‖ ^ 2 ≤ (‖lam 0 - μ₀‖ + w) ^ 2 := by
      nlinarith [norm_nonneg (lam 0 - (μ₀ + d)), norm_nonneg (lam 0 - μ₀)]
    have hrhs := div_le_div_of_nonneg_right (c := (N : ℝ)) (by nlinarith :
      (1 / (2 * ρ)) * ‖lam 0 - (μ₀ + d)‖ ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2 ≤
      (1 / (2 * ρ)) * (‖lam 0 - μ₀‖ + w) ^ 2 + (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) (Nat.cast_nonneg N)
    linarith
  have hfeas_one : ‖R‖ ≤ ((1 / (2 * ρ)) * (‖lam 0 - lamStar‖ + 1) ^ 2 +
      (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) / (N : ℝ) := by linarith [hweighted lamStar zero_le_one]
  have hgap_up : (f xBar).toReal + (g zBar).toReal + ⟪lamStar, R⟫ -
      ((f xStar).toReal + (g zStar).toReal) ≤ ((1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 +
        (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) / (N : ℝ) := by simpa using hweighted lamStar le_rfl
  refine ⟨hxBar_top, hzBar_top, hweighted lamStar hr, by simpa using hweighted 0 hr, hfeas_one, ?_⟩
  have hcs := abs_le.mp (abs_real_inner_le_norm lamStar R)
  have hmul_R := mul_le_mul_of_nonneg_left hfeas_one (norm_nonneg lamStar)
  have hD0_nn : 0 ≤ ((1 / (2 * ρ)) * ‖lam 0 - lamStar‖ ^ 2 +
      (ρ / 2) * ‖B (z 0 - zStar)‖ ^ 2) / (N : ℝ) := by positivity
  rw [abs_le, add_div, mul_div_assoc]; constructor <;> linarith

/-- Explicit geometric contraction factor for strongly convex smooth two-block ADMM. -/
@[expose] noncomputable def admmLinearRateFactor (m L ρ : ℝ) : ℝ :=
  (1 + (1 / 3 : ℝ) * min (ρ / L) (min 1 (m / ρ)))⁻¹

/-- Defining formula of `admmLinearRateFactor`. -/
theorem admmLinearRateFactor_def (m L ρ : ℝ) :
    admmLinearRateFactor m L ρ = (1 + (1 / 3 : ℝ) * min (ρ / L) (min 1 (m / ρ)))⁻¹ := rfl

/-- Positivity and strict contraction (`< 1`) of `admmLinearRateFactor`. -/
theorem admmLinearRateFactor_pos_lt_one {m L ρ : ℝ} (hm : 0 < m) (hL : 0 < L) (hρ : 0 < ρ) :
    0 < admmLinearRateFactor m L ρ ∧ admmLinearRateFactor m L ρ < 1 := by
  rw [admmLinearRateFactor_def]
  have := lt_min (div_pos hρ hL) (lt_min zero_lt_one (div_pos hm hρ))
  exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩

private lemma eq_grad_of_mem_subdifferential {f : H → ℝ} {gradf : H → H}
    (hgrad : ∀ u, HasFDerivAt f (innerSL ℝ (gradf u)) u) {x v : H}
    (hv : v ∈ TauCeti.subdifferential (innerₗ H) (fun u ↦ (f u : EReal)) x) : gradf x = v := by
  have hmin : IsLocalMin (fun u ↦ f u - ⟪v, u⟫) x := Filter.Eventually.of_forall fun u ↦ by
    have h := (TauCeti.mem_subdifferential_coe_iff (B := innerₗ H) f).mp hv u
    rw [innerₗ_apply_apply, inner_sub_left, real_inner_comm v u, real_inner_comm v x] at h; linarith
  have hder : HasFDerivAt (fun u ↦ f u - ⟪v, u⟫) (innerSL ℝ (gradf x - v)) x := by
    rw [show innerSL ℝ (gradf x - v) = innerSL ℝ (gradf x) - innerSL ℝ v by ext w; simp]
    exact (hgrad x).sub (innerSL ℝ v).hasFDerivAt
  have h0 : ⟪gradf x - v, gradf x - v⟫ = 0 := by
    simpa only [innerSL_apply_apply, zero_apply] using
      DFunLike.congr_fun (hmin.hasFDerivAt_eq_zero hder) (gradf x - v)
  exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)

private lemma baillon_haddad_cocoercive {f : H → ℝ} {gradf : H → H} {L : ℝ} (hL : 0 < L)
    (hgrad : ∀ u, HasFDerivAt f (innerSL ℝ (gradf u)) u) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : ∀ u v, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖) (u v : H) :
    (1 / L) * ‖gradf u - gradf v‖ ^ 2 ≤ ⟪gradf u - gradf v, u - v⟫ := by
  have hhalf : ∀ a b : H, (1 / (2 * L)) * ‖gradf b - gradf a‖ ^ 2 ≤
      f b - f a - ⟪gradf a, b - a⟫ := fun a b ↦ by
    set h : H → ℝ := fun w ↦ f w - ⟪gradf a, w⟫; set w := b - (1 / L) • (gradf b - gradf a)
    have hdesc := TauCeti.apply_le_add_inner_add_div_norm_sq (f := h) (fun z ↦ by
      rw [show innerSL ℝ (gradf z - gradf a) = innerSL ℝ (gradf z) - innerSL ℝ (gradf a) by
        ext t; simp]; exact (hgrad z).sub (innerSL ℝ (gradf a)).hasFDerivAt)
      (fun x y ↦ by simpa using hf_lip x y) b w
    have hmin_a : h a ≤ h w := by
      have := tan_of_convexOn_hasFDerivAt hgrad hf_conv a w
      simp only [h, inner_sub_right] at this ⊢; linarith
    rw [show w - b = -((1 / L) • (gradf b - gradf a)) by simp only [w]; abel, inner_neg_right,
      norm_neg, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hL), mul_pow, show h b + -(1 / L * ‖gradf b - gradf a‖ ^ 2) +
        L / 2 * ((1 / L) ^ 2 * ‖gradf b - gradf a‖ ^ 2) =
        h b - (1 / (2 * L)) * ‖gradf b - gradf a‖ ^ 2 by field_simp; ring] at hdesc
    simp only [h, inner_sub_right] at hmin_a hdesc ⊢; linarith
  have h1 := hhalf u v; have h2 := hhalf v u
  rw [norm_sub_rev (gradf v) (gradf u), show v - u = -(u - v) by abel, inner_neg_right] at h1
  have : (1 / (2 * L)) * ‖gradf u - gradf v‖ ^ 2 + (1 / (2 * L)) * ‖gradf u - gradf v‖ ^ 2 =
      (1 / L) * ‖gradf u - gradf v‖ ^ 2 := by ring
  rw [inner_sub_left]; linarith

/-- **Global linear convergence of strongly convex smooth two-block ADMM** (Deng & Yin, 2016):
for `m`-strongly convex `L`-smooth `f : H → ℝ` (`0 < m`, `m ≤ L`), convex `g : H → EReal`,
coupling `A = id`, `B = -id`, `c = 0`, and `ρ > 0`, the ADMM Lyapunov energy contracts geometrically
with factor `q = admmLinearRateFactor m L ρ < 1`. -/
theorem admm_stronglyConvex_smooth_linearRate [CompleteSpace H]
    {f : H → ℝ} {gradf : H → H} {g : H → EReal}
    {m L ρ : ℝ} (hm : 0 < m) (hL : m ≤ L) (hρ : 0 < ρ)
    (hgrad : ∀ u : H, HasFDerivAt f (innerSL ℝ (gradf u)) u) (hf_sc : StrongConvexOn Set.univ m f)
    (hf_lip : ∀ u v : H, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖) {x z lam : ℕ → H}
    (htraj : IsExactAdmmTraj (fun u ↦ (f u : EReal)) g
      (ContinuousLinearMap.id ℝ H) (-ContinuousLinearMap.id ℝ H) 0 ρ x z lam)
    {xStar zStar lamStar : H} (hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g
      (ContinuousLinearMap.id ℝ H) (-ContinuousLinearMap.id ℝ H) 0 xStar zStar lamStar) :
    let B : H →L[ℝ] H := -ContinuousLinearMap.id ℝ H; let q : ℝ := admmLinearRateFactor m L ρ
    0 < q ∧ q < 1 ∧
      (∀ k : ℕ, ADMM.admmLyapunovEnergy B ρ zStar lamStar (z (k + 1)) (lam (k + 1)) ≤
        q * ADMM.admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k)) ∧
      (∀ k : ℕ, ADMM.admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k) ≤
        q ^ k * ADMM.admmLyapunovEnergy B ρ zStar lamStar (z 0) (lam 0)) := by
  dsimp only
  set B : H →L[ℝ] H := -ContinuousLinearMap.id ℝ H; set q := admmLinearRateFactor m L ρ
  have hL_pos : 0 < L := lt_of_lt_of_le hm hL
  obtain ⟨hq_pos, hq_lt⟩ := admmLinearRateFactor_pos_lt_one hm hL_pos hρ
  have hxStar_eq : xStar = zStar := sub_eq_zero.mp (by simpa [B, sub_eq_add_neg] using hsad.1)
  have hgrad_star : gradf xStar = -lamStar := by
    simpa [ContinuousLinearMap.adjoint_id] using eq_grad_of_mem_subdifferential hgrad hsad.2.1
  have hmono : ∀ u v : H, m * ‖u - v‖ ^ 2 ≤ ⟪gradf u - gradf v, u - v⟫ := fun u v ↦ by
    have h1 := hf_sc.add_add_le_of_hasFDerivWithinAt (Set.mem_univ u) (Set.mem_univ v)
      (hgrad u).hasFDerivWithinAt
    have h2 := hf_sc.add_add_le_of_hasFDerivWithinAt (Set.mem_univ v) (Set.mem_univ u)
      (hgrad v).hasFDerivWithinAt
    simp only [innerSL_apply_apply] at h1 h2
    rw [norm_sub_rev v u, show v - u = -(u - v) by abel, inner_neg_right] at h1
    rw [inner_sub_left]; linarith
  have hcoc := baillon_haddad_cocoercive hL_pos hgrad (strongConvexOn_zero.mp (hf_sc.mono hm.le))
    hf_lip
  have hstep : ∀ k : ℕ, ADMM.admmLyapunovEnergy B ρ zStar lamStar (z (k + 1)) (lam (k + 1)) ≤
      q * ADMM.admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k) := fun k ↦ by
    obtain ⟨hxsub, hzsub, hlam⟩ := htraj k
    have hlam_upd : lam (k + 1) = lam k + ρ • (x (k + 1) - z (k + 1)) := by
      simpa [B, sub_eq_add_neg] using hlam
    have hgrad_k : gradf (x (k + 1)) = -(lam k + ρ • (x (k + 1) - z k)) := by
      simpa [B, ContinuousLinearMap.adjoint_id, sub_eq_add_neg] using
        eq_grad_of_mem_subdifferential hgrad hxsub
    set Δx := x (k + 1) - xStar; set Δz := z (k + 1) - zStar; set Δz₀ := z k - zStar
    set Δlam := lam (k + 1) - lamStar; set Δlam₀ := lam k - lamStar
    have hupd_Δ : Δlam₀ = Δlam - ρ • (Δx - Δz) := by
      rw [show Δx - Δz = x (k + 1) - z (k + 1) by simp only [Δx, Δz, hxStar_eq]; abel,
        show Δlam = Δlam₀ + ρ • (x (k + 1) - z (k + 1)) by
          simp only [Δlam, Δlam₀, hlam_upd]; abel]; abel
    have hgrad_diff : gradf (x (k + 1)) - gradf xStar = -(Δlam + ρ • (Δz - Δz₀)) := by
      rw [hgrad_k, hgrad_star, sub_neg_eq_add,
        show lam k + ρ • (x (k + 1) - z k) = lam (k + 1) + ρ • (z (k + 1) - z k) by
          rw [hlam_upd, show x (k + 1) - z k = (x (k + 1) - z (k + 1)) + (z (k + 1) - z k) by abel,
            smul_add, add_assoc],
        show z (k + 1) - z k = Δz - Δz₀ by simp only [Δz, Δz₀]; abel]; simp only [Δlam]; abel
    have hinner_nn : 0 ≤ ⟪Δlam, Δz⟫ := by
      have h1 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsad.2.2
        (TauCeti.ne_top_of_mem_subdifferential _ hzsub)
      have h2 := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hzsub
        (TauCeti.ne_top_of_mem_subdifferential _ hsad.2.2)
      rw [← hlam] at h2
      have hB : ∀ w : H, (-B.adjoint w) = w := fun w ↦ by
        simp [B, map_neg, ContinuousLinearMap.adjoint_id]
      rw [hB, innerₗ_apply_apply] at h1; rw [hB, innerₗ_apply_apply] at h2
      rw [show zStar - z (k + 1) = -Δz by simp only [Δz]; abel, inner_neg_left] at h2
      rw [inner_sub_left, real_inner_comm Δz (lam (k + 1)), real_inner_comm Δz lamStar]; linarith
    have hE_eq : ∀ w μ : H, ADMM.admmLyapunovEnergy B ρ zStar lamStar w μ =
        (1 / ρ) * ‖μ - lamStar‖ ^ 2 + ρ * ‖w - zStar‖ ^ 2 := fun _ _ ↦ by
      simp [ADMM.admmLyapunovEnergy_def, B, norm_sub_rev]
    set E₀ := ADMM.admmLyapunovEnergy B ρ zStar lamStar (z k) (lam k)
    set E₁ := ADMM.admmLyapunovEnergy B ρ zStar lamStar (z (k + 1)) (lam (k + 1))
    have hdiff : E₀ - E₁ = 2 * ⟪gradf (x (k + 1)) - gradf xStar, Δx⟫ + 2 * ⟪Δlam, Δz⟫ +
        ρ * ‖Δx - Δz₀‖ ^ 2 := by
      dsimp only [E₀, E₁]; rw [hgrad_diff, hE_eq, hE_eq]
      change (1 / ρ) * ‖Δlam₀‖ ^ 2 + ρ * ‖Δz₀‖ ^ 2 - ((1 / ρ) * ‖Δlam‖ ^ 2 + ρ * ‖Δz‖ ^ 2) = _
      rw [hupd_Δ, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_pow,
        real_inner_smul_right, inner_sub_right, norm_sub_sq_real (x := Δx) (y := Δz),
        norm_sub_sq_real (x := Δx) (y := Δz₀), inner_neg_left, inner_add_left,
        real_inner_smul_left, inner_sub_left (x := Δz) (y := Δz₀), real_inner_comm Δz Δx,
        real_inner_comm Δz₀ Δx]
      field_simp; ring
    have hfg_lb : m * ‖Δx‖ ^ 2 + (1 / L) * ‖gradf (x (k + 1)) - gradf xStar‖ ^ 2 ≤
        2 * ⟪gradf (x (k + 1)) - gradf xStar, Δx⟫ := by
      linarith [hmono (x (k + 1)) xStar, hcoc (x (k + 1)) xStar]
    set δ := (1 / 3 : ℝ) * min (ρ / L) (min 1 (m / ρ))
    have hδ_pos : 0 < δ := by
      have := lt_min (div_pos hρ hL_pos) (lt_min zero_lt_one (div_pos hm hρ)); positivity
    set u := Δlam + ρ • (Δz - Δz₀); set v := ρ • (Δz₀ - Δx); set w := ρ • Δx
    have hnorm_sum : ‖Δlam‖ ^ 2 + ‖ρ • Δz‖ ^ 2 ≤ 3 * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
      have h1 : ‖Δlam‖ ^ 2 + ‖ρ • Δz‖ ^ 2 ≤ ‖u + v + w‖ ^ 2 := by
        rw [show u + v + w = Δlam + ρ • Δz by simp only [u, v, w, smul_sub]; abel,
          norm_add_sq_real, real_inner_smul_right]; nlinarith
      have h2 : ‖u + v + w‖ ≤ ‖u‖ + ‖v‖ + ‖w‖ := by
        linarith [norm_add_le (u + v) w, norm_add_le u v]
      nlinarith [norm_nonneg (u + v + w), norm_nonneg u, norm_nonneg v, norm_nonneg w,
        sq_nonneg (‖u‖ - ‖v‖), sq_nonneg (‖v‖ - ‖w‖), sq_nonneg (‖w‖ - ‖u‖)]
    have hE₁_eq : E₁ = (1 / ρ) * (‖Δlam‖ ^ 2 + ‖ρ • Δz‖ ^ 2) := by
      dsimp only [E₁]; rw [hE_eq, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_pow]
      dsimp only [Δlam, Δz]; field_simp
    have h3δ_1 : 3 * δ / ρ ≤ 1 / L := by
      rw [div_le_iff₀ hρ, show 1 / L * ρ = ρ / L by ring]; dsimp only [δ]
      linarith [min_le_left (ρ / L) (min 1 (m / ρ))]
    have h3δ_2 : 3 * δ / ρ ≤ 1 / ρ := div_le_div_of_nonneg_right (by
      dsimp only [δ]
      linarith [(min_le_right (ρ / L) (min 1 (m / ρ))).trans (min_le_left 1 (m / ρ))]) hρ.le
    have h3δ_3 : 3 * δ / ρ ≤ m / ρ ^ 2 := by
      rw [div_le_iff₀ hρ, show m / ρ ^ 2 * ρ = m / ρ by field_simp]; dsimp only [δ]
      linarith [(min_le_right (ρ / L) (min 1 (m / ρ))).trans (min_le_right 1 (m / ρ))]
    have hδE₁ : δ * E₁ ≤ E₀ - E₁ := by
      have h1 : δ * E₁ ≤ (3 * δ / ρ) * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) := by
        rw [hE₁_eq, show δ * (1 / ρ * (‖Δlam‖ ^ 2 + ‖ρ • Δz‖ ^ 2)) =
          (δ / ρ) * (‖Δlam‖ ^ 2 + ‖ρ • Δz‖ ^ 2) by ring]
        exact (mul_le_mul_of_nonneg_left hnorm_sum (div_nonneg hδ_pos.le hρ.le)).trans_eq (by ring)
      have h2 : (3 * δ / ρ) * (‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2) ≤
          (1 / L) * ‖u‖ ^ 2 + (1 / ρ) * ‖v‖ ^ 2 + (m / ρ ^ 2) * ‖w‖ ^ 2 := by
        nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖, sq_nonneg ‖w‖]
      have h3 : (1 / L) * ‖u‖ ^ 2 + (1 / ρ) * ‖v‖ ^ 2 + (m / ρ ^ 2) * ‖w‖ ^ 2 =
          (1 / L) * ‖gradf (x (k + 1)) - gradf xStar‖ ^ 2 + ρ * ‖Δx - Δz₀‖ ^ 2 + m * ‖Δx‖ ^ 2 := by
        rw [show ‖u‖ ^ 2 = ‖gradf (x (k + 1)) - gradf xStar‖ ^ 2 by rw [hgrad_diff, norm_neg],
          show ‖v‖ ^ 2 = ρ ^ 2 * ‖Δx - Δz₀‖ ^ 2 by
            simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_pow, norm_sub_rev Δz₀ Δx],
          show ‖w‖ ^ 2 = ρ ^ 2 * ‖Δx‖ ^ 2 by
            simp only [w, norm_smul, Real.norm_eq_abs, abs_of_pos hρ, mul_pow]]; field_simp
      linarith
    rw [show q = (1 + δ)⁻¹ from rfl, inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
  refine ⟨hq_pos, hq_lt, hstep, fun k ↦ Nat.rec (by simp) (fun k ih ↦
    (hstep k).trans <| (mul_le_mul_of_nonneg_left ih hq_pos.le).trans_eq (by rw [pow_succ']; ring))
      k⟩

end ADMMCore

/-! ## Section 2: Chambolle–Pock Primal–Dual $O(1/N)$ Ergodic Saddle-Point Gap -/

-- Self-contained Chambolle–Pock and Bregman carriers (independent of `FejerMonotone`).
section ChambollePockGap
variable {H₁ H₂ : Type*}
variable [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]
variable [NormedAddCommGroup H₂] [InnerProductSpace ℝ H₂]
/-- Coupled Chambolle–Pock Lyapunov energy. -/
@[expose] noncomputable def chambollePockEnergy (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (x : H₁) (y : H₂)
    (xStar : H₁) (yStar : H₂) : ℝ :=
  ‖x - xStar‖ ^ 2 / (2 * (τ : ℝ)) + ‖y - yStar‖ ^ 2 / (2 * (σ : ℝ)) - ⟪L (x - xStar), y - yStar⟫

/-- Diagonal vanishing of `chambollePockEnergy`. -/
@[simp, grind =] theorem chambollePockEnergy_self (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (xStar : H₁)
    (yStar : H₂) : chambollePockEnergy L τ σ xStar yStar xStar yStar = 0 := by
  simp [chambollePockEnergy]

/-- Nonnegativity of `chambollePockEnergy` under `τ * σ * ‖L‖ ^ 2 ≤ 1`. -/
theorem chambollePockEnergy_nonneg {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0} (hτ : 0 < τ) (hσ : 0 < σ)
    (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 ≤ 1) (x : H₁) (y : H₂) (xStar : H₁) (yStar : H₂) :
    0 ≤ chambollePockEnergy L τ σ x y xStar yStar := by
  have hτ' : (0 : ℝ) < τ := NNReal.coe_pos.mpr hτ; have hσ' : (0 : ℝ) < σ := NNReal.coe_pos.mpr hσ
  have hcs : ⟪L (x - xStar), y - yStar⟫ ≤ ‖L‖ * ‖x - xStar‖ * ‖y - yStar‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (L.le_opNorm _) (norm_nonneg _))
  have hsq : 0 ≤ (‖x - xStar‖ - (τ : ℝ) * ‖L‖ * ‖y - yStar‖) ^ 2 / (2 * (τ : ℝ)) := by positivity
  have hexp : (‖x - xStar‖ - (τ : ℝ) * ‖L‖ * ‖y - yStar‖) ^ 2 / (2 * (τ : ℝ)) =
      ‖x - xStar‖ ^ 2 / (2 * (τ : ℝ)) - ‖L‖ * ‖x - xStar‖ * ‖y - yStar‖ +
        ((τ : ℝ) * ‖L‖ ^ 2 / 2) * ‖y - yStar‖ ^ 2 := by field_simp; ring
  have hterm := mul_le_mul_of_nonneg_right
    (show (τ : ℝ) * ‖L‖ ^ 2 / 2 ≤ 1 / (2 * (σ : ℝ)) by
      rw [div_le_div_iff₀ two_pos (by positivity)]; linarith) (sq_nonneg ‖y - yStar‖)
  rw [chambollePockEnergy]; rw [one_div_mul_eq_div] at hterm; linarith

/-- Single `θ`-extrapolated Chambolle–Pock primal–dual step. -/
@[expose] noncomputable def chambollePockThetaStep [CompleteSpace H₁] [CompleteSpace H₂]
    (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ)
    (p : H₁ × H₂) : H₁ × H₂ :=
  let xNext := TauCeti.proximalMap F τ (p.1 - (τ : ℝ) • L.adjoint p.2)
  (xNext, TauCeti.proximalMap GStar σ (p.2 + (σ : ℝ) • L (xNext + θ • (xNext - p.1))))

/-- `θ`-extrapolated Chambolle–Pock iterate sequence starting at `(x₀, y₀)`. -/
@[expose] noncomputable def chambollePockThetaIter [CompleteSpace H₁] [CompleteSpace H₂]
    (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ)
    (x₀ : H₁) (y₀ : H₂) : ℕ → H₁ × H₂
  | 0 => (x₀, y₀)
  | n + 1 => chambollePockThetaStep F GStar L τ σ θ (chambollePockThetaIter F GStar L τ σ θ x₀ y₀ n)

/-- Initial iterate of `chambollePockThetaIter`. -/
@[simp, grind =] theorem chambollePockThetaIter_zero [CompleteSpace H₁] [CompleteSpace H₂]
    (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ)
    (x₀ : H₁) (y₀ : H₂) : chambollePockThetaIter F GStar L τ σ θ x₀ y₀ 0 = (x₀, y₀) := rfl

/-- Successor recurrence of `chambollePockThetaIter`. -/
@[simp, grind =] theorem chambollePockThetaIter_succ [CompleteSpace H₁] [CompleteSpace H₂]
    (F : H₁ → EReal) (GStar : H₂ → EReal) (L : H₁ →L[ℝ] H₂) (τ σ : ℝ≥0) (θ : ℝ) (x₀ : H₁)
    (y₀ : H₂) (n : ℕ) : chambollePockThetaIter F GStar L τ σ θ x₀ y₀ (n + 1) =
      chambollePockThetaStep F GStar L τ σ θ (chambollePockThetaIter F GStar L τ σ θ x₀ y₀ n) := rfl

/-- Primal–dual saddle-point gap for composite problem `G(x) + F(K x)`. -/
@[expose] noncomputable def operatorSaddleGap (K : H₁ →L[ℝ] H₂) (F : H₂ → EReal) (G : H₁ → EReal)
    (x : H₁) (y : H₂) (x' : H₁) (y' : H₂) : ℝ :=
  (⟪K x, y'⟫ + (G x).toReal - (TauCeti.fenchelConjugate (innerₗ H₂) F y').toReal) -
    (⟪K x', y⟫ + (G x').toReal - (TauCeti.fenchelConjugate (innerₗ H₂) F y).toReal)

private lemma prox_subdiff_three_point {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {Φ : H → EReal} {τ : ℝ≥0} (hΦ : TauCeti.IsProper Φ)
    (hΦ_conv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2}) (hΦ_lsc : LowerSemicontinuous Φ)
    (hτ : 0 < τ) (z₀ v : H) {z : H} (hz : Φ z ≠ ⊤) :
    Φ (TauCeti.proximalMap Φ τ (z₀ + (τ : ℝ) • v)) ≠ ⊤ ∧
      (Φ (TauCeti.proximalMap Φ τ (z₀ + (τ : ℝ) • v))).toReal - (Φ z).toReal ≤
        (‖z₀ - z‖ ^ 2 - ‖TauCeti.proximalMap Φ τ (z₀ + (τ : ℝ) • v) - z‖ ^ 2 -
          ‖TauCeti.proximalMap Φ τ (z₀ + (τ : ℝ) • v) - z₀‖ ^ 2) / (2 * (τ : ℝ)) +
          ⟪TauCeti.proximalMap Φ τ (z₀ + (τ : ℝ) • v) - z, v⟫ := by
  set z₁ := TauCeti.proximalMap Φ τ (z₀ + (τ : ℝ) • v)
  have hτ_pos : (0 : ℝ) < (τ : ℝ) := NNReal.coe_pos.mpr hτ
  have hsub :=
    TauCeti.smul_sub_proximalMap_mem_subdifferential hΦ hΦ_conv hΦ_lsc hτ (z₀ + (τ : ℝ) • v)
  refine ⟨TauCeti.ne_top_of_mem_subdifferential _ hsub, ?_⟩
  have hineq := TauCeti.toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hsub hz
  have h3p : ⟪z - z₁, z₀ - z₁⟫ = (‖z₁ - z‖ ^ 2 + ‖z₁ - z₀‖ ^ 2 - ‖z₀ - z‖ ^ 2) / 2 := by
    have hsq := norm_sub_sq_real (x := z₀ - z₁) (y := z - z₁)
    rw [show (z₀ - z₁) - (z - z₁) = z₀ - z by abel, norm_sub_rev z₀ z₁, norm_sub_rev z z₁,
      real_inner_comm] at hsq; linarith
  rw [innerₗ_apply_apply, show (τ : ℝ)⁻¹ • ((z₀ + (τ : ℝ) • v) - z₁) = (τ : ℝ)⁻¹ • (z₀ - z₁) + v by
      rw [show (z₀ + (τ : ℝ) • v) - z₁ = (z₀ - z₁) + (τ : ℝ) • v by abel, smul_add,
        inv_smul_smul₀ hτ_pos.ne'],
    inner_add_right, real_inner_smul_right, h3p,
    show ⟪z - z₁, v⟫ = -⟪z₁ - z, v⟫ by rw [← neg_sub z₁ z, inner_neg_left]] at hineq
  have : (τ : ℝ)⁻¹ * ((‖z₁ - z‖ ^ 2 + ‖z₁ - z₀‖ ^ 2 - ‖z₀ - z‖ ^ 2) / 2) =
      -((‖z₀ - z‖ ^ 2 - ‖z₁ - z‖ ^ 2 - ‖z₁ - z₀‖ ^ 2) / (2 * (τ : ℝ))) := by field_simp; ring
  linarith

/-- Single-step Chambolle–Pock variational inequality at unit extrapolation `θ = 1`. -/
theorem chambollePock_step_gap_le [CompleteSpace H₁] [CompleteSpace H₂]
    {F : H₁ → EReal} {GStar : H₂ → EReal} {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hF : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : H₁ × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F) (hG : TauCeti.IsProper GStar)
    (hG_conv : Convex ℝ {p : H₂ × ℝ | GStar p.1 ≤ p.2}) (hG_lsc : LowerSemicontinuous GStar)
    (hτ : 0 < τ) (hσ : 0 < σ) (x₀ : H₁) (y₀ : H₂) {x : H₁} {y : H₂} (hx : F x ≠ ⊤)
    (hy : GStar y ≠ ⊤) :
    let p₁ := chambollePockThetaStep F GStar L τ σ 1 (x₀, y₀)
    F p₁.1 ≠ ⊤ ∧ GStar p₁.2 ≠ ⊤ ∧ ((F p₁.1).toReal + ⟪L p₁.1, y⟫ - (GStar y).toReal) -
        ((F x).toReal + ⟪L x, p₁.2⟫ - (GStar p₁.2).toReal) ≤ chambollePockEnergy L τ σ x₀ y₀ x y -
        chambollePockEnergy L τ σ p₁.1 p₁.2 x y - chambollePockEnergy L τ σ p₁.1 p₁.2 x₀ y₀ := by
  dsimp only [chambollePockThetaStep]
  set x₁ := TauCeti.proximalMap F τ (x₀ - (τ : ℝ) • L.adjoint y₀)
  set y₁ := TauCeti.proximalMap GStar σ (y₀ + (σ : ℝ) • L (x₁ + (1 : ℝ) • (x₁ - x₀)))
  have hF_step := prox_subdiff_three_point hF hF_conv hF_lsc hτ x₀ (-L.adjoint y₀) hx
  rw [smul_neg, ← sub_eq_add_neg, inner_neg_right,
    ContinuousLinearMap.adjoint_inner_right] at hF_step
  have hG_step := prox_subdiff_three_point hG hG_conv hG_lsc hσ y₀ (L (x₁ + (1 : ℝ) • (x₁ - x₀))) hy
  rw [real_inner_comm (L _) (y₁ - y)] at hG_step; refine ⟨hF_step.1, hG_step.1, ?_⟩
  have hcross : -⟪L (x₁ - x), y₀⟫ + ⟪L (x₁ + (1 : ℝ) • (x₁ - x₀)), y₁ - y⟫ + ⟪L x₁, y⟫ -
      ⟪L x, y₁⟫ = ⟪L (x₁ - x), y₁ - y⟫ - ⟪L (x₀ - x), y₀ - y⟫ + ⟪L (x₁ - x₀), y₁ - y₀⟫ := by
    simp only [one_smul, map_add, map_sub, inner_add_left, inner_sub_left, inner_sub_right]; ring
  have hsum : (‖x₀ - x‖ ^ 2 - ‖x₁ - x‖ ^ 2 - ‖x₁ - x₀‖ ^ 2) / (2 * (τ : ℝ)) +
        (‖y₀ - y‖ ^ 2 - ‖y₁ - y‖ ^ 2 - ‖y₁ - y₀‖ ^ 2) / (2 * (σ : ℝ)) =
      (‖x₀ - x‖ ^ 2 / (2 * (τ : ℝ)) + ‖y₀ - y‖ ^ 2 / (2 * (σ : ℝ))) -
        (‖x₁ - x‖ ^ 2 / (2 * (τ : ℝ)) + ‖y₁ - y‖ ^ 2 / (2 * (σ : ℝ))) -
        (‖x₁ - x₀‖ ^ 2 / (2 * (τ : ℝ)) + ‖y₁ - y₀‖ ^ 2 / (2 * (σ : ℝ))) := by ring
  simp only [chambollePockEnergy]; linarith [hF_step.2, hG_step.2]

/-- **Chambolle–Pock (2011, Theorem 1) $O(1/N)$ ergodic primal–dual saddle-point gap decay**. -/
theorem chambollePock_saddlePoint_gapRate [CompleteSpace H₁] [CompleteSpace H₂]
    {F : H₁ → EReal} {GStar : H₂ → EReal} {L : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hF : TauCeti.IsProper F) (hF_conv : Convex ℝ {p : H₁ × ℝ | F p.1 ≤ p.2})
    (hF_lsc : LowerSemicontinuous F) (hG : TauCeti.IsProper GStar)
    (hG_conv : Convex ℝ {p : H₂ × ℝ | GStar p.1 ≤ p.2}) (hG_lsc : LowerSemicontinuous GStar)
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : (τ : ℝ) * (σ : ℝ) * ‖L‖ ^ 2 < 1) (x₀ : H₁) (y₀ : H₂)
    {x : H₁} {y : H₂} (hx : F x ≠ ⊤) (hy : GStar y ≠ ⊤) {N : ℕ} (hN : 0 < N) :
    let xSeq : ℕ → H₁ := fun k ↦ (chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ k).1
    let ySeq : ℕ → H₂ := fun k ↦ (chambollePockThetaIter F GStar L τ σ 1 x₀ y₀ k).2
    let xBar : H₁ := ADMM.ergodicAvg xSeq N; let yBar : H₂ := ADMM.ergodicAvg ySeq N
    F xBar ≠ ⊤ ∧ GStar yBar ≠ ⊤ ∧ ((F xBar).toReal + ⟪L xBar, y⟫ - (GStar y).toReal) -
        ((F x).toReal + ⟪L x, yBar⟫ - (GStar yBar).toReal) ≤
        chambollePockEnergy L τ σ x₀ y₀ x y / (N : ℝ) := by
  dsimp only; set iter := chambollePockThetaIter F GStar L τ σ 1 x₀ y₀
  set xSeq : ℕ → H₁ := fun k ↦ (iter k).1; set ySeq : ℕ → H₂ := fun k ↦ (iter k).2
  set xBar := ADMM.ergodicAvg xSeq N; set yBar := ADMM.ergodicAvg ySeq N
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hper : ∀ k : ℕ, F (xSeq (k + 1)) ≠ ⊤ ∧ GStar (ySeq (k + 1)) ≠ ⊤ ∧
      ((F (xSeq (k + 1))).toReal + ⟪L (xSeq (k + 1)), y⟫ - (GStar y).toReal) -
          ((F x).toReal + ⟪L x, ySeq (k + 1)⟫ - (GStar (ySeq (k + 1))).toReal) ≤
        chambollePockEnergy L τ σ (xSeq k) (ySeq k) x y -
          chambollePockEnergy L τ σ (xSeq (k + 1)) (ySeq (k + 1)) x y := fun k ↦ by
    have h1 := chambollePock_step_gap_le (L := L) hF hF_conv hF_lsc hG hG_conv hG_lsc hτ hσ
      (xSeq k) (ySeq k) hx hy
    rw [show chambollePockThetaStep F GStar L τ σ 1 (xSeq k, ySeq k) = iter (k + 1) by
      simp [iter, xSeq, ySeq, chambollePockThetaIter_succ]] at h1
    have := chambollePockEnergy_nonneg hτ hσ hstep.le (xSeq (k + 1)) (ySeq (k + 1))
      (xSeq k) (ySeq k)
    exact ⟨h1.1, h1.2.1, by linarith [h1.2.2]⟩
  refine ⟨ADMM.ergodicAvg_mem_of_convex (TauCeti.convex_setOf_ne_top hF_conv) hN
      (fun k _ ↦ (hper k).1),
    ADMM.ergodicAvg_mem_of_convex (TauCeti.convex_setOf_ne_top hG_conv) hN
      (fun k _ ↦ (hper k).2.1), ?_⟩
  set E : ℕ → ℝ := fun k ↦ chambollePockEnergy L τ σ (xSeq k) (ySeq k) x y
  have hsum := Finset.sum_le_sum (s := Finset.range N) (fun k _ ↦ (hper k).2.2)
  rw [Finset.sum_range_sub' E N] at hsum
  have hEN_nn : 0 ≤ E N := chambollePockEnergy_nonneg hτ hσ hstep.le _ _ _ _
  have hF_j := ADMM.convexOn_eval_ergodicAvg
    (TauCeti.convexOn_toReal hF_conv (TauCeti.isProper_iff.mp hF).1) hN (fun k _ ↦ (hper k).1)
  have hG_j := ADMM.convexOn_eval_ergodicAvg
    (TauCeti.convexOn_toReal hG_conv (TauCeti.isProper_iff.mp hG).1) hN (fun k _ ↦ (hper k).2.1)
  have hinnerL : ⟪L xBar, y⟫ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ⟪L (xSeq (k + 1)), y⟫ := by
    simp only [xBar, ADMM.ergodicAvg_def, map_smul, map_sum, real_inner_smul_left, sum_inner]
  have hinnerR : ⟪L x, yBar⟫ = (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, ⟪L x, ySeq (k + 1)⟫ := by
    dsimp only [yBar]; rw [ADMM.ergodicAvg_def, real_inner_smul_right, inner_sum]
  have hmul := mul_le_mul_of_nonneg_left (show ∑ k ∈ Finset.range N,
      (((F (xSeq (k + 1))).toReal + ⟪L (xSeq (k + 1)), y⟫ - (GStar y).toReal) -
        ((F x).toReal + ⟪L x, ySeq (k + 1)⟫ - (GStar (ySeq (k + 1))).toReal)) ≤ E 0 by linarith)
    (inv_nonneg.mpr hN_pos.le)
  simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, mul_sub, mul_add,
    ← hinnerL, ← hinnerR, inv_mul_sum_const hN] at hmul
  rw [show E 0 = chambollePockEnergy L τ σ x₀ y₀ x y from rfl] at hmul
  rw [div_eq_inv_mul]; linarith

/-- Corollary of `chambollePock_saddlePoint_gapRate` stated in terms of `operatorSaddleGap`. -/
theorem chambollePock_operatorSaddleGap_rate [CompleteSpace H₁] [CompleteSpace H₂]
    {G : H₁ → EReal} {F : H₂ → EReal} {K : H₁ →L[ℝ] H₂} {τ σ : ℝ≥0}
    (hG : TauCeti.IsProper G) (hG_conv : Convex ℝ {p : H₁ × ℝ | G p.1 ≤ p.2})
    (hG_lsc : LowerSemicontinuous G) (hF : TauCeti.IsProper F)
    (hF_conv : Convex ℝ {p : H₂ × ℝ | F p.1 ≤ p.2}) (hF_lsc : LowerSemicontinuous F)
    (hτ : 0 < τ) (hσ : 0 < σ) (hstep : (τ : ℝ) * (σ : ℝ) * ‖K‖ ^ 2 < 1) (x₀ : H₁) (y₀ : H₂)
    {x : H₁} {y : H₂} (hx : G x ≠ ⊤) (hy : TauCeti.fenchelConjugate (innerₗ H₂) F y ≠ ⊤)
    {N : ℕ} (hN : 0 < N) :
    let FStar := TauCeti.fenchelConjugate (innerₗ H₂) F
    let xSeq : ℕ → H₁ := fun k ↦ (chambollePockThetaIter G FStar K τ σ 1 x₀ y₀ k).1
    let ySeq : ℕ → H₂ := fun k ↦ (chambollePockThetaIter G FStar K τ σ 1 x₀ y₀ k).2
    operatorSaddleGap K F G (ADMM.ergodicAvg xSeq N) (ADMM.ergodicAvg ySeq N) x y ≤
      chambollePockEnergy K τ σ x₀ y₀ x y / (N : ℝ) := by
  dsimp only
  have hgap := (chambollePock_saddlePoint_gapRate hG hG_conv hG_lsc
    (TauCeti.isProper_fenchelConjugate_innerₗ hF hF_conv hF_lsc)
    (TauCeti.convex_epigraph_fenchelConjugate (B := innerₗ H₂) F)
    (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ F) hτ hσ hstep x₀ y₀ hx hy hN).2.2
  rw [operatorSaddleGap]; linarith

end ChambollePockGap

/-! ## Section 3: Bregman Mirror Descent, Simplex Multiplicative Weights, and Nesterov–FISTA -/

section BregmanMirrorDescent
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private lemma opNorm_sub_apply_le (v : StrongDual ℝ E) (a b : E) : v (a - b) ≤ ‖v‖ * ‖b - a‖ :=
  (le_abs_self _).trans <| (Real.norm_eq_abs _).symm.le.trans <|
    (v.le_opNorm _).trans_eq (by rw [norm_sub_rev a b])

private lemma opt_step_balance {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a / Real.sqrt (2 * a / b) + Real.sqrt (2 * a / b) / 2 * b = Real.sqrt (2 * a * b) := by
  set s := Real.sqrt (2 * a / b)
  have hs : 0 < s := Real.sqrt_pos.mpr (by positivity)
  have hsq : s ^ 2 = 2 * a / b := Real.sq_sqrt (by positivity)
  rw [← Real.sqrt_sq (by positivity : 0 ≤ a / s + s / 2 * b)]; congr 1
  rw [show (a / s + s / 2 * b) ^ 2 = a ^ 2 / s ^ 2 + a * b + s ^ 2 * b ^ 2 / 4 by
    field_simp; ring, hsq]; field_simp; ring

/-- Bregman divergence `D_Φ(x, y) = Φ x - Φ y - fderiv ℝ Φ y (x - y)` on a real normed space. -/
@[expose] noncomputable def bregmanDiv (Φ : E → ℝ) (x y : E) : ℝ := Φ x - Φ y - fderiv ℝ Φ y (x - y)

/-- Diagonal vanishing of `bregmanDiv`. -/
@[simp, grind =] theorem bregmanDiv_self (Φ : E → ℝ) (x : E) :
    bregmanDiv Φ x x = 0 := by simp [bregmanDiv]

/-- Bregman three-point identity. -/
theorem bregmanDiv_three_point (Φ : E → ℝ) (x y z : E) :
    bregmanDiv Φ x z = bregmanDiv Φ x y + bregmanDiv Φ y z +
      (fderiv ℝ Φ y - fderiv ℝ Φ z) (x - y) := by
  simp only [bregmanDiv, sub_apply]; rw [show x - z = (x - y) + (y - z) by abel, map_add]; ring

/-- Strong-convexity quadratic lower bound `(m / 2) * ‖x - y‖ ^ 2 ≤ bregmanDiv Φ x y`. -/
theorem bregmanDiv_ge_half_mul_norm_sq {X : Set E} {Φ : E → ℝ} {m : ℝ} {x y : E}
    (hΦ : StrongConvexOn X m Φ) (hx : x ∈ X) (hy : y ∈ X) (hd : DifferentiableAt ℝ Φ y) :
    m / 2 * ‖x - y‖ ^ 2 ≤ bregmanDiv Φ x y := by
  have := hΦ.add_add_le_of_hasFDerivWithinAt hy hx hd.hasFDerivAt.hasFDerivWithinAt
  rw [bregmanDiv]; linarith

/-- Bregman proximal subproblem objective `x ↦ v x + α * bregmanDiv Φ x y`. -/
@[expose] noncomputable def bregmanProxObj (Φ : E → ℝ) (v : StrongDual ℝ E) (α : ℝ)
    (y x : E) : ℝ := v x + α * bregmanDiv Φ x y

/-- Bregman proximal operator choosing a minimizer of `bregmanProxObj Φ v α y` over `X`. -/
@[expose] noncomputable def bregmanProx (X : Set E) (Φ : E → ℝ) (v : StrongDual ℝ E) (α : ℝ)
    (y : E) : E := by
  classical exact if h : ∃ x ∈ X, IsMinOn (bregmanProxObj Φ v α y) X x then h.choose else y

private lemma exists_isMinOn_bregmanProxObj {X : Set E} {Φ : E → ℝ} (v : StrongDual ℝ E) (α : ℝ)
    (y : E) (hX_comp : IsCompact X) (hX_ne : X.Nonempty) (hΦ_cont : ContinuousOn Φ X) :
    ∃ x ∈ X, IsMinOn (bregmanProxObj Φ v α y) X x :=
  hX_comp.exists_isMinOn hX_ne <| v.continuous.continuousOn.add <| continuousOn_const.mul <|
    (hΦ_cont.sub continuousOn_const).sub
      ((fderiv ℝ Φ y).continuous.comp (continuous_id.sub continuous_const)).continuousOn

/-- Membership of `bregmanProx` in a nonempty compact set `X`. -/
theorem bregmanProx_mem {X : Set E} {Φ : E → ℝ} (v : StrongDual ℝ E) (α : ℝ) (y : E)
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) (hΦ_cont : ContinuousOn Φ X) :
    bregmanProx X Φ v α y ∈ X := by
  classical
  have h := exists_isMinOn_bregmanProxObj v α y hX_comp hX_ne hΦ_cont
  simp only [bregmanProx, h, ↓reduceDIte]; exact h.choose_spec.1

/-- Optimality of `bregmanProx` on a nonempty compact set `X`. -/
theorem isMinOn_bregmanProx {X : Set E} {Φ : E → ℝ} (v : StrongDual ℝ E) (α : ℝ) (y : E)
    (hX_comp : IsCompact X) (hX_ne : X.Nonempty) (hΦ_cont : ContinuousOn Φ X) :
    IsMinOn (bregmanProxObj Φ v α y) X (bregmanProx X Φ v α y) := by
  classical
  have h := exists_isMinOn_bregmanProxObj v α y hX_comp hX_ne hΦ_cont
  simp only [bregmanProx, h, ↓reduceDIte]; exact h.choose_spec.2

/-- **Chen–Teboulle Bregman three-point proximal inequality**. -/
theorem bregman_three_point_prox_le {X : Set E} {Φ : E → ℝ} {v : StrongDual ℝ E} {α : ℝ}
    {y xStar x : E} (hX_conv : Convex ℝ X) (hxStar : xStar ∈ X) (hx : x ∈ X)
    (hmin : IsMinOn (bregmanProxObj Φ v α y) X xStar) (hdiff : DifferentiableAt ℝ Φ xStar) :
    v (xStar - x) ≤ α * (bregmanDiv Φ x y - bregmanDiv Φ x xStar - bregmanDiv Φ xStar y) := by
  set h := bregmanProxObj Φ v α y
  set L : StrongDual ℝ E := v + α • (fderiv ℝ Φ xStar - fderiv ℝ Φ y)
  have hder : HasFDerivAt h L xStar := by
    have h1 := (hdiff.hasFDerivAt.sub_const (Φ y)).sub
      ((fderiv ℝ Φ y).hasFDerivAt.comp xStar ((hasFDerivAt_id xStar).sub_const y))
    rw [ContinuousLinearMap.comp_id] at h1; exact v.hasFDerivAt.add (h1.const_mul α)
  have hline : HasDerivAt (h ∘ fun t : ℝ ↦ xStar + t • (x - xStar)) (L (x - xStar)) 0 :=
    (by simpa using hder : HasFDerivAt h L (xStar + (0 : ℝ) • (x - xStar))).comp_hasDerivAt 0
      (by simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (x - xStar)).const_add xStar)
  have : (nhdsWithin (0 : ℝ) (Set.Ioo 0 1)).NeBot :=
    mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo zero_ne_one]; simp)
  have hvi : 0 ≤ L (x - xStar) := ge_of_tendsto ((hasDerivAt_iff_tendsto_slope.mp hline).mono_left
      (nhdsWithin_mono 0 (show Set.Ioo (0 : ℝ) 1 ⊆ {(0 : ℝ)}ᶜ from fun _ ht ↦ ne_of_gt ht.1))) <| by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have hmem : xStar + t • (x - xStar) ∈ X := by
      rw [show xStar + t • (x - xStar) = (1 - t) • xStar + t • x by module]
      exact hX_conv hxStar hx (by linarith [ht.2]) ht.1.le (by ring)
    simpa [slope_def_field, div_eq_inv_mul, Function.comp_apply] using
      div_nonneg (sub_nonneg.mpr (hmin hmem)) ht.1.le
  have h3 : (fderiv ℝ Φ xStar - fderiv ℝ Φ y) (x - xStar) =
      bregmanDiv Φ x y - bregmanDiv Φ x xStar - bregmanDiv Φ xStar y := by
    linarith [bregmanDiv_three_point Φ x xStar y]
  have hv : v (x - xStar) = -v (xStar - x) := by rw [← neg_sub xStar x, map_neg]
  simp only [L, add_apply, smul_apply, smul_eq_mul, h3, hv] at hvi; linarith

/-- Bregman Mirror Descent iterate sequence: `x (k + 1) = bregmanProx X Φ (g k) η⁻¹ (x k)`. -/
@[expose] noncomputable def bregmanMirrorDescentSeq (X : Set E) (Φ : E → ℝ)
    (g : ℕ → StrongDual ℝ E) (η : ℝ) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => bregmanProx X Φ (g k) η⁻¹ (bregmanMirrorDescentSeq X Φ g η x₀ k)

/-- Initial iterate of `bregmanMirrorDescentSeq`. -/
@[simp, grind =] theorem bregmanMirrorDescentSeq_zero (X : Set E) (Φ : E → ℝ)
    (g : ℕ → StrongDual ℝ E) (η : ℝ) (x₀ : E) : bregmanMirrorDescentSeq X Φ g η x₀ 0 = x₀ := rfl

/-- Successor recurrence of `bregmanMirrorDescentSeq`. -/
@[simp, grind =] theorem bregmanMirrorDescentSeq_succ (X : Set E) (Φ : E → ℝ)
    (g : ℕ → StrongDual ℝ E) (η : ℝ) (x₀ : E) (k : ℕ) :
    bregmanMirrorDescentSeq X Φ g η x₀ (k + 1) =
      bregmanProx X Φ (g k) η⁻¹ (bregmanMirrorDescentSeq X Φ g η x₀ k) := rfl

/-- Domain membership of `bregmanMirrorDescentSeq`. -/
theorem bregmanMirrorDescentSeq_mem {X : Set E} {Φ : E → ℝ} (hX_comp : IsCompact X)
    (hΦ_cont : ContinuousOn Φ X) (g : ℕ → StrongDual ℝ E) (η : ℝ) {x₀ : E} (hx₀ : x₀ ∈ X)
    (k : ℕ) : bregmanMirrorDescentSeq X Φ g η x₀ k ∈ X :=
  Nat.casesOn k hx₀ fun _ ↦ bregmanProx_mem _ _ _ hX_comp ⟨x₀, hx₀⟩ hΦ_cont

/-- Cesàro ergodic average of the first `K` Bregman Mirror Descent iterates. -/
@[expose] noncomputable def bregmanMirrorDescentAvg (X : Set E) (Φ : E → ℝ)
    (g : ℕ → StrongDual ℝ E) (η : ℝ) (x₀ : E) (K : ℕ) : E :=
  (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, bregmanMirrorDescentSeq X Φ g η x₀ k

/-- Zero-horizon value of `bregmanMirrorDescentAvg`. -/
@[simp, grind =] theorem bregmanMirrorDescentAvg_zero (X : Set E) (Φ : E → ℝ)
    (g : ℕ → StrongDual ℝ E) (η : ℝ) (x₀ : E) :
    bregmanMirrorDescentAvg X Φ g η x₀ 0 = 0 := by simp [bregmanMirrorDescentAvg]

/-- **Beck–Teboulle Bregman Mirror Descent three-point regret bound**. -/
theorem bregmanMirrorDescent_threePoint_regret {X : Set E} {Φ f : E → ℝ}
    {g : ℕ → StrongDual ℝ E} {m η : ℝ} {x₀ u : E}
    (hX_comp : IsCompact X) (hΦ_cont : ContinuousOn Φ X)
    (hΦ_sc : StrongConvexOn X m Φ) (hm : 0 < m)
    (hΦ_diff : ∀ z ∈ X, DifferentiableAt ℝ Φ z) (hη : 0 < η) (hx₀ : x₀ ∈ X) (hu : u ∈ X)
    (hsub : ∀ k : ℕ, f (bregmanMirrorDescentSeq X Φ g η x₀ k) - f u ≤
        g k (bregmanMirrorDescentSeq X Φ g η x₀ k - u)) (K : ℕ) :
    ∑ k ∈ Finset.range K, (f (bregmanMirrorDescentSeq X Φ g η x₀ k) - f u) ≤
      (1 / η) * bregmanDiv Φ u x₀ + (η / (2 * m)) * ∑ k ∈ Finset.range K, ‖g k‖ ^ 2 := by
  set x := bregmanMirrorDescentSeq X Φ g η x₀
  have hx_mem : ∀ k, x k ∈ X := bregmanMirrorDescentSeq_mem hX_comp hΦ_cont g η hx₀
  have hα : 0 < η⁻¹ := inv_pos.mpr hη
  have hsum : ∑ k ∈ Finset.range K, (f (x k) - f u) ≤ ∑ k ∈ Finset.range K,
      ((1 / η) * (bregmanDiv Φ u (x k) - bregmanDiv Φ u (x (k + 1))) +
        (η / (2 * m)) * ‖g k‖ ^ 2) := Finset.sum_le_sum fun k _ ↦ by
    have h3 := bregman_three_point_prox_le hΦ_sc.1 (hx_mem (k + 1)) hu
      (isMinOn_bregmanProx _ _ _ hX_comp ⟨x₀, hx₀⟩ hΦ_cont) (hΦ_diff _ (hx_mem (k + 1)))
    have hq := mul_le_mul_of_nonneg_left (bregmanDiv_ge_half_mul_norm_sq hΦ_sc (hx_mem (k + 1))
      (hx_mem k) (hΦ_diff _ (hx_mem k))) hα.le
    have hsplit : g k (x k - u) = g k (x k - x (k + 1)) + g k (x (k + 1) - u) := by
      rw [show x k - u = (x k - x (k + 1)) + (x (k + 1) - u) by abel, map_add]
    have hop := opNorm_sub_apply_le (g k) (x k) (x (k + 1))
    have hsq : ‖g k‖ * ‖x (k + 1) - x k‖ - η⁻¹ * (m / 2 * ‖x (k + 1) - x k‖ ^ 2) ≤
        (η / (2 * m)) * ‖g k‖ ^ 2 := by
      have h1 : ‖g k‖ * ‖x (k + 1) - x k‖ - η⁻¹ * (m / 2 * ‖x (k + 1) - x k‖ ^ 2) ≤
          ‖g k‖ ^ 2 / (2 * m * η⁻¹) := by
        rw [le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg (m * η⁻¹ * ‖x (k + 1) - x k‖ - ‖g k‖)]
      rwa [show ‖g k‖ ^ 2 / (2 * m * η⁻¹) = (η / (2 * m)) * ‖g k‖ ^ 2 by field_simp] at h1
    rw [show (1 / η : ℝ) = η⁻¹ from one_div η]; linarith [hsub k]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
    Finset.sum_range_sub' (fun k ↦ bregmanDiv Φ u (x k)) K] at hsum
  have hdiv_nn : 0 ≤ bregmanDiv Φ u (x K) := by
    have := bregmanDiv_ge_half_mul_norm_sq hΦ_sc hu (hx_mem K) (hΦ_diff _ (hx_mem K))
    have : 0 ≤ m / 2 * ‖u - x K‖ ^ 2 := by positivity
    linarith
  have h1 := mul_le_mul_of_nonneg_left (show bregmanDiv Φ u (x 0) - bregmanDiv Φ u (x K) ≤
      bregmanDiv Φ u x₀ by rw [show x 0 = x₀ from rfl]; linarith) (by positivity : 0 ≤ 1 / η)
  linarith

/-- **$O(1/\sqrt{K})$ ergodic suboptimality rate for Bregman Mirror Descent** with optimal step
size `η = √(2 * m * D / (K * G ^ 2))`. -/
theorem bregmanMirrorDescent_ergodic_oneOverSqrtK {X : Set E} {Φ f : E → ℝ}
    {g : ℕ → StrongDual ℝ E} {m D G : ℝ} {x₀ u : E} {K : ℕ}
    (hX_comp : IsCompact X) (hΦ_cont : ContinuousOn Φ X) (hΦ_sc : StrongConvexOn X m Φ)
    (hm : 0 < m) (hΦ_diff : ∀ z ∈ X, DifferentiableAt ℝ Φ z) (hf_conv : ConvexOn ℝ X f)
    (hx₀ : x₀ ∈ X) (hu : u ∈ X) (hK : 0 < K) (hD : 0 < D) (hG : 0 < G)
    (hdiv : bregmanDiv Φ u x₀ ≤ D) (hg_bdd : ∀ k < K, ‖g k‖ ≤ G) (hsub : ∀ k : ℕ,
      f (bregmanMirrorDescentSeq X Φ g (Real.sqrt (2 * m * D / ((K : ℝ) * G ^ 2))) x₀ k) - f u ≤
        g k (bregmanMirrorDescentSeq X Φ g
          (Real.sqrt (2 * m * D / ((K : ℝ) * G ^ 2))) x₀ k - u)) :
    let η : ℝ := Real.sqrt (2 * m * D / ((K : ℝ) * G ^ 2))
    f (bregmanMirrorDescentAvg X Φ g η x₀ K) - f u ≤ G * Real.sqrt (2 * D / (m * (K : ℝ))) := by
  dsimp only; set η := Real.sqrt (2 * m * D / ((K : ℝ) * G ^ 2))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hη_pos : 0 < η := Real.sqrt_pos.mpr (by positivity)
  have hreg := bregmanMirrorDescent_threePoint_regret hX_comp hΦ_cont hΦ_sc hm hΦ_diff
    hη_pos hx₀ hu hsub K
  have hjensen : f (bregmanMirrorDescentAvg X Φ g η x₀ K) ≤
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, f (bregmanMirrorDescentSeq X Φ g η x₀ k) := by
    rw [bregmanMirrorDescentAvg, Finset.smul_sum]
    simpa [smul_eq_mul, ← Finset.mul_sum] using hf_conv.map_sum_le (t := Finset.range K)
      (w := fun _ ↦ (K : ℝ)⁻¹) (p := bregmanMirrorDescentSeq X Φ g η x₀)
      (fun _ _ ↦ inv_nonneg.mpr hK_pos.le)
      (by simp [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hK_pos.ne'])
      (fun k _ ↦ bregmanMirrorDescentSeq_mem hX_comp hΦ_cont g η hx₀ k)
  have hsum_g : ∑ k ∈ Finset.range K, ‖g k‖ ^ 2 ≤ (K : ℝ) * G ^ 2 := by
    have h1 : ∑ k ∈ Finset.range K, ‖g k‖ ^ 2 ≤ ∑ _k ∈ Finset.range K, G ^ 2 :=
      Finset.sum_le_sum fun k hk ↦ by
        have := hg_bdd k (Finset.mem_range.mp hk); nlinarith [norm_nonneg (g k)]
    exact h1.trans_eq (by simp [Finset.sum_const, nsmul_eq_mul])
  have havg_f : f (bregmanMirrorDescentAvg X Φ g η x₀ K) - f u ≤
      (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, (f (bregmanMirrorDescentSeq X Φ g η x₀ k) - f u) := by
    rw [Finset.sum_sub_distrib, mul_sub, inv_mul_sum_const hK]; linarith
  have h1 := mul_le_mul_of_nonneg_left hreg (inv_nonneg.mpr hK_pos.le)
  have h2 : (K : ℝ)⁻¹ * ((1 / η) * bregmanDiv Φ u x₀) ≤ (D / (K : ℝ)) / η := by
    rw [show (K : ℝ)⁻¹ * ((1 / η) * bregmanDiv Φ u x₀) = (bregmanDiv Φ u x₀ / (K : ℝ)) / η by
      field_simp]
    exact div_le_div_of_nonneg_right (div_le_div_of_nonneg_right hdiv hK_pos.le) hη_pos.le
  have h3 : (K : ℝ)⁻¹ * ((η / (2 * m)) * ∑ k ∈ Finset.range K, ‖g k‖ ^ 2) ≤
      η / 2 * (G ^ 2 / m) := by
    have hm1 : (K : ℝ)⁻¹ * ((η / (2 * m)) * ∑ k ∈ Finset.range K, ‖g k‖ ^ 2) ≤
        ((K : ℝ)⁻¹ * (η / (2 * m))) * ((K : ℝ) * G ^ 2) := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_left hsum_g (by positivity)
    exact hm1.trans_eq (by field_simp)
  have hbal := opt_step_balance (a := D / (K : ℝ)) (b := G ^ 2 / m) (by positivity) (by positivity)
  rw [show Real.sqrt (2 * (D / (K : ℝ)) / (G ^ 2 / m)) = η by congr 1; field_simp,
    show Real.sqrt (2 * (D / (K : ℝ)) * (G ^ 2 / m)) = G * Real.sqrt (2 * D / (m * (K : ℝ))) by
      rw [show 2 * (D / (K : ℝ)) * (G ^ 2 / m) =
        G ^ 2 * (2 * D / (m * (K : ℝ))) by field_simp,
        Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG.le]] at hbal
  linarith

end BregmanMirrorDescent

section SimplexMultiplicativeWeights
/-- Unnormalized exponential weight of expert `i : Fin d` after `k` rounds. -/
@[expose] noncomputable def simplexMWWeight {d : ℕ} (g : ℕ → Fin d → ℝ) (η : ℝ) (k : ℕ)
    (i : Fin d) : ℝ := Real.exp (-η * ∑ t ∈ Finset.range k, g t i)

/-- Initial unit weights of `simplexMWWeight`. -/
@[simp, grind =] theorem simplexMWWeight_zero {d : ℕ} (g : ℕ → Fin d → ℝ) (η : ℝ) (i : Fin d) :
    simplexMWWeight g η 0 i = 1 := by simp [simplexMWWeight]

/-- Multiplicative update recurrence of `simplexMWWeight`. -/
theorem simplexMWWeight_succ {d : ℕ} (g : ℕ → Fin d → ℝ) (η : ℝ) (k : ℕ) (i : Fin d) :
    simplexMWWeight g η (k + 1) i = simplexMWWeight g η k i * Real.exp (-η * g k i) := by
  simp only [simplexMWWeight, Finset.sum_range_succ, mul_add, Real.exp_add]

/-- Normalized multiplicative weights iterate on the `d`-simplex (`Fin d → ℝ`). -/
@[expose] noncomputable def simplexMWIter {d : ℕ} (g : ℕ → Fin d → ℝ) (η : ℝ) (k : ℕ)
    (i : Fin d) : ℝ := simplexMWWeight g η k i / ∑ j : Fin d, simplexMWWeight g η k j

/-- Uniform initialization `1 / d` of `simplexMWIter`. -/
@[simp, grind =] theorem simplexMWIter_zero {d : ℕ} (g : ℕ → Fin d → ℝ) (η : ℝ) (i : Fin d) :
    simplexMWIter g η 0 i = (d : ℝ)⁻¹ := by simp [simplexMWIter, one_div]

/-- Nonnegativity of every coordinate of `simplexMWIter`. -/
theorem simplexMWIter_nonneg {d : ℕ} (g : ℕ → Fin d → ℝ) (η : ℝ) (k : ℕ) (i : Fin d) :
    0 ≤ simplexMWIter g η k i :=
  div_nonneg (Real.exp_pos _).le (Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le)

/-- Normalization of `simplexMWIter` on the probability simplex (`∑ i, x_k i = 1`) for `1 ≤ d`. -/
theorem sum_simplexMWIter {d : ℕ} (hd : 1 ≤ d) (g : ℕ → Fin d → ℝ) (η : ℝ) (k : ℕ) :
    ∑ i : Fin d, simplexMWIter g η k i = 1 := by
  simp only [simplexMWIter, ← Finset.sum_div]
  exact div_self (Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hd⟩, Finset.mem_univ _⟩).ne'

private lemma one_sub_add_mul_exp_pos {p t : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    0 < 1 - p + p * Real.exp t := by
  by_cases hp : p = 0
  · simp [hp]
  · linarith [mul_pos (lt_of_le_of_ne hp0 (Ne.symm hp)) (Real.exp_pos t)]

private lemma hoeffding_log_mgf_le {p s : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hs : 0 ≤ s) :
    Real.log (1 - p + p * Real.exp s) ≤ p * s + s ^ 2 / 8 := by
  set ψ : ℝ → ℝ := fun t ↦ Real.log (1 - p + p * Real.exp t) - p * t - t ^ 2 / 8
  set ψ' : ℝ → ℝ := fun t ↦ p * Real.exp t / (1 - p + p * Real.exp t) - p - t / 4
  have hden : ∀ t : ℝ, 0 < 1 - p + p * Real.exp t := fun _ ↦ one_sub_add_mul_exp_pos hp0 hp1
  have hdψ : ∀ t : ℝ, HasDerivAt ψ (ψ' t) t := fun t ↦
    (((by simpa using ((Real.hasDerivAt_exp t).const_mul p).const_add (1 - p) :
        HasDerivAt (fun u ↦ 1 - p + p * Real.exp u) (p * Real.exp t) t).log (hden t).ne').sub
      (by simpa using (hasDerivAt_id t).const_mul p)).sub
      (by convert (hasDerivAt_pow 2 t).div_const (8 : ℝ) using 1; ring)
  have hdψ' : ∀ t : ℝ, HasDerivAt ψ'
      (p * (1 - p) * Real.exp t / (1 - p + p * Real.exp t) ^ 2 - 1 / 4) t := fun t ↦ by
    have hnum := (Real.hasDerivAt_exp t).const_mul p
    have hden' : HasDerivAt (fun u ↦ 1 - p + p * Real.exp u) (p * Real.exp t) t := by
      simpa using hnum.const_add (1 - p)
    exact (by convert (hnum.div hden' (hden t).ne').sub_const p using 1; ring :
      HasDerivAt (fun u ↦ p * Real.exp u / (1 - p + p * Real.exp u) - p) _ t).sub
      (by simpa using (hasDerivAt_id t).div_const (4 : ℝ))
  have hψ'_anti : AntitoneOn ψ' (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ ↦ (hdψ' t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hdψ' t).differentiableAt.differentiableWithinAt) fun t _ ↦ by
      rw [(hdψ' t).deriv, sub_nonpos,
        div_le_div_iff₀ (sq_pos_of_pos (hden t)) (by norm_num : (0 : ℝ) < 4)]
      nlinarith [sq_nonneg (1 - p - p * Real.exp t)]
  have hψ_anti : AntitoneOn ψ (Set.Ici 0) := antitoneOn_of_deriv_nonpos (convex_Ici 0)
    (fun t _ ↦ (hdψ t).continuousAt.continuousWithinAt)
    (fun t _ ↦ (hdψ t).differentiableAt.differentiableWithinAt) fun t ht ↦ by
      have ht0 : (0 : ℝ) ≤ t := le_of_lt (by simpa [interior_Ici] using ht)
      rw [(hdψ t).deriv]
      linarith [hψ'_anti Set.self_mem_Ici (Set.mem_Ici.mpr ht0) ht0, show ψ' 0 = 0 by simp [ψ']]
  have hle : ψ s ≤ ψ 0 := hψ_anti Set.self_mem_Ici (Set.mem_Ici.mpr hs) hs
  rw [show ψ 0 = 0 by simp [ψ]] at hle; dsimp only [ψ] at hle; linarith

private lemma hoeffding_finite_exp_le {d : ℕ} {x v : Fin d → ℝ} {η G : ℝ}
    (hx_nonneg : ∀ i, 0 ≤ x i) (hx_sum : ∑ i, x i = 1) (hη : 0 < η) (hG : 0 ≤ G)
    (hv : ∀ i, |v i| ≤ G) :
    ∑ i : Fin d, x i * Real.exp (-η * v i) ≤
      Real.exp (-η * (∑ i : Fin d, x i * v i) + η ^ 2 * G ^ 2 / 2) := by
  by_cases hG0 : G = 0
  · have hv0 : ∀ i, v i = 0 := fun i ↦ abs_nonpos_iff.mp (hG0 ▸ hv i); simp [hv0, hG0, hx_sum]
  · have hG_pos : 0 < G := lt_of_le_of_ne hG (Ne.symm hG0)
    have hconv : ∀ i : Fin d, Real.exp (-η * v i) ≤ ((G + v i) / (2 * G)) * Real.exp (-η * G) +
        ((G - v i) / (2 * G)) * Real.exp (η * G) := fun i ↦ by
      have hvi := abs_le.mp (hv i)
      have ha : 0 ≤ (G + v i) / (2 * G) := div_nonneg (by linarith [hvi.1]) (by positivity)
      have hb : 0 ≤ (G - v i) / (2 * G) := div_nonneg (by linarith [hvi.2]) (by positivity)
      have hab : (G + v i) / (2 * G) + (G - v i) / (2 * G) = 1 := by field_simp; ring
      have h := convexOn_exp.2 (Set.mem_univ (-η * G)) (Set.mem_univ (η * G)) ha hb hab
      rw [show ((G + v i) / (2 * G)) • (-η * G) + ((G - v i) / (2 * G)) • (η * G) = -η * v i by
        simp only [smul_eq_mul]; field_simp; ring] at h
      simpa [smul_eq_mul] using h
    set μ := ∑ i : Fin d, x i * v i
    have hμ_le : |μ| ≤ G :=
      ((Finset.abs_sum_le_sum_abs _ _).trans_eq <| Finset.sum_congr rfl fun i _ ↦ by
        rw [abs_mul, abs_of_nonneg (hx_nonneg i)]).trans <|
      (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hv i) (hx_nonneg i)).trans_eq
        (by rw [← Finset.sum_mul, hx_sum, one_mul])
    have hsum_le : ∑ i : Fin d, x i * Real.exp (-η * v i) ≤
        ((G + μ) / (2 * G)) * Real.exp (-η * G) + ((G - μ) / (2 * G)) * Real.exp (η * G) := by
      refine (Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_left (hconv i) (hx_nonneg i)).trans_eq ?_
      simp_rw [show ∀ i : Fin d, x i * (((G + v i) / (2 * G)) * Real.exp (-η * G) +
          ((G - v i) / (2 * G)) * Real.exp (η * G)) =
        (x i * G + x i * v i) * (Real.exp (-η * G) / (2 * G)) +
          (x i * G - x i * v i) * (Real.exp (η * G) / (2 * G)) from fun _ ↦ by ring]
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_add_distrib,
        Finset.sum_sub_distrib, ← Finset.sum_mul, hx_sum, one_mul]; ring
    set p := (G - μ) / (2 * G); set s := 2 * η * G; have hμb := abs_le.mp hμ_le
    have hp0 : 0 ≤ p := div_nonneg (by linarith [hμb.2]) (by positivity)
    have hp1 : p ≤ 1 := (div_le_one (by positivity)).mpr (by linarith [hμb.1])
    have hexp_mgf : 1 - p + p * Real.exp s ≤ Real.exp (p * s + s ^ 2 / 8) :=
      (Real.log_le_iff_le_exp (one_sub_add_mul_exp_pos hp0 hp1)).mp
        (hoeffding_log_mgf_le hp0 hp1 (by positivity))
    have hfactor : ((G + μ) / (2 * G)) * Real.exp (-η * G) +
        ((G - μ) / (2 * G)) * Real.exp (η * G) = Real.exp (-η * G) * (1 - p + p * Real.exp s) := by
      rw [show 1 - p = (G + μ) / (2 * G) by dsimp only [p]; field_simp; ring,
        show Real.exp (η * G) = Real.exp (-η * G) * Real.exp s by
          rw [← Real.exp_add]; congr 1; dsimp only [s]; ring]; ring
    refine (hfactor ▸ hsum_le).trans <|
      (mul_le_mul_of_nonneg_left hexp_mgf (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]; congr 1; dsimp only [p, s]; field_simp; ring

/-- **Simplex Multiplicative Weights $O(\sqrt{K \log d})$ regret bound** for `d ≥ 1` and bounded
losses `|g k i| ≤ G`, giving both the arbitrary-`η` bound and the tuned `G * √(2 * K * log d)`. -/
theorem simplexMultiplicativeWeights_sqrtLogD_regret {d K : ℕ} (hd : 1 ≤ d)
    {g : ℕ → Fin d → ℝ} {G : ℝ} (hG : 0 ≤ G) (hg_bdd : ∀ k < K, ∀ i : Fin d, |g k i| ≤ G)
    {u : Fin d → ℝ} (hu_nonneg : ∀ i, 0 ≤ u i) (hu_sum : ∑ i, u i = 1) :
    (∀ {η : ℝ}, 0 < η → ∑ k ∈ Finset.range K, ∑ i : Fin d, g k i * (simplexMWIter g η k i - u i) ≤
        Real.log (d : ℝ) / η + (η / 2) * (K : ℝ) * G ^ 2) ∧
    (2 ≤ d → 0 < K → 0 < G →
      let ηOpt : ℝ := Real.sqrt (2 * Real.log (d : ℝ) / ((K : ℝ) * G ^ 2))
      ∑ k ∈ Finset.range K, ∑ i : Fin d, g k i * (simplexMWIter g ηOpt k i - u i) ≤
        G * Real.sqrt (2 * (K : ℝ) * Real.log (d : ℝ))) := by
  have hgen : ∀ {η : ℝ}, 0 < η →
      ∑ k ∈ Finset.range K, ∑ i : Fin d, g k i * (simplexMWIter g η k i - u i) ≤
        Real.log (d : ℝ) / η + (η / 2) * (K : ℝ) * G ^ 2 := fun {η} hη ↦ by
    set W : ℕ → ℝ := fun k ↦ ∑ i : Fin d, simplexMWWeight g η k i
    have hW_pos : ∀ k, 0 < W k := fun k ↦
      Finset.sum_pos (fun _ _ ↦ Real.exp_pos _) ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    have hsum_log : ∑ k ∈ Finset.range K, (Real.log (W (k + 1)) - Real.log (W k)) ≤
        ∑ k ∈ Finset.range K, (-η * (∑ i : Fin d, simplexMWIter g η k i * g k i) +
          η ^ 2 * G ^ 2 / 2) := Finset.sum_le_sum fun k hk ↦ by
      rw [← Real.log_div (hW_pos (k + 1)).ne' (hW_pos k).ne',
        Real.log_le_iff_le_exp (div_pos (hW_pos (k + 1)) (hW_pos k)),
        show W (k + 1) / W k = ∑ i : Fin d, simplexMWIter g η k i * Real.exp (-η * g k i) by
          simp only [W, simplexMWWeight_succ, simplexMWIter, div_mul_eq_mul_div, ← Finset.sum_div]]
      exact hoeffding_finite_exp_le (simplexMWIter_nonneg g η k)
        (sum_simplexMWIter hd g η k) hη hG (hg_bdd k (Finset.mem_range.mp hk))
    rw [Finset.sum_range_sub (fun k ↦ Real.log (W k)) K, show W 0 = (d : ℝ) by simp [W],
      Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul] at hsum_log
    have hWK_lb : -η * ∑ k ∈ Finset.range K, ∑ i : Fin d, u i * g k i ≤ Real.log (W K) := by
      calc -η * ∑ k ∈ Finset.range K, ∑ i : Fin d, u i * g k i
          = ∑ i : Fin d, u i * (-η * ∑ k ∈ Finset.range K, g k i) := by
            rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
            simp only [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ ≤ ∑ i : Fin d, u i * Real.log (W K) := Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_left (by
              have hlog := Real.log_le_log (Real.exp_pos (-η * ∑ k ∈ Finset.range K, g k i))
                (Finset.single_le_sum (f := fun j ↦ simplexMWWeight g η K j)
                  (fun _ _ ↦ (Real.exp_pos _).le) (Finset.mem_univ i))
              rwa [Real.log_exp] at hlog) (hu_nonneg i)
        _ = Real.log (W K) := by rw [← Finset.sum_mul, hu_sum, one_mul]
    have hrew : ∑ k ∈ Finset.range K, ∑ i : Fin d, g k i * (simplexMWIter g η k i - u i) =
        (∑ k ∈ Finset.range K, ∑ i : Fin d, simplexMWIter g η k i * g k i) -
          (∑ k ∈ Finset.range K, ∑ i : Fin d, u i * g k i) := by
      simp only [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦
        Finset.sum_congr rfl fun _ _ ↦ by ring
    have hdiv := div_le_div_of_nonneg_right (show η * ∑ k ∈ Finset.range K, ∑ i : Fin d,
        g k i * (simplexMWIter g η k i - u i) ≤ Real.log (d : ℝ) + (K : ℝ) * (η ^ 2 * G ^ 2 / 2)
      by rw [hrew]; linarith) hη.le
    rwa [mul_div_cancel_left₀ _ hη.ne', show (Real.log (d : ℝ) + (K : ℝ) * (η ^ 2 * G ^ 2 / 2)) / η
      = Real.log (d : ℝ) / η + (η / 2) * (K : ℝ) * G ^ 2 by field_simp] at hdiv
  refine ⟨hgen, fun hd2 hK hG_pos ↦ ?_⟩; dsimp only
  have hlog_pos : 0 < Real.log (d : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < d))
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have h1 := hgen (Real.sqrt_pos.mpr (by positivity) :
    0 < Real.sqrt (2 * Real.log (d : ℝ) / ((K : ℝ) * G ^ 2)))
  have hbal := opt_step_balance (a := Real.log (d : ℝ)) (b := (K : ℝ) * G ^ 2) hlog_pos
    (by positivity)
  rw [show Real.sqrt (2 * Real.log (d : ℝ) * ((K : ℝ) * G ^ 2)) =
      G * Real.sqrt (2 * (K : ℝ) * Real.log (d : ℝ)) by
      rw [show 2 * Real.log (d : ℝ) * ((K : ℝ) * G ^ 2) = G ^ 2 * (2 * (K : ℝ) * Real.log (d : ℝ))
          by ring, Real.sqrt_mul (sq_nonneg G), Real.sqrt_sq hG_pos.le]] at hbal
  linarith
end SimplexMultiplicativeWeights

section NesterovFISTA
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
/-- **Nesterov–FISTA $O(1/k^2)$ composite convergence rate** for differentiable convex `L`-smooth
`f : H → ℝ` plus proper lower semicontinuous epigraph-convex `ψ : H → EReal`. -/
theorem nesterovFista_oneOverKSq_rate {f : H → ℝ} {gradf : H → H} {ψ : H → EReal}
    {γ : ℝ≥0} {L : ℝ} {x y : ℕ → H} (hψ : TauCeti.IsProper ψ) (hψ_lsc : LowerSemicontinuous ψ)
    (hψ_conv : Convex ℝ {p : H × ℝ | ψ p.1 ≤ p.2})
    (hgrad : ∀ u : H, HasFDerivAt f (innerSL ℝ (gradf u)) u) (hf_conv : ConvexOn ℝ Set.univ f)
    (hf_lip : ∀ u v : H, ‖gradf u - gradf v‖ ≤ L * ‖u - v‖) (hγ : 0 < γ) (hγL : (γ : ℝ) * L ≤ 1)
    (htraj : TauCeti.IsAcceleratedProxGradSeq gradf ψ γ x y TauCeti.nesterovWeight)
    {z : H} (hz : ψ z ≠ ⊤) {k : ℕ} (hk : 1 ≤ k) :
    TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ z ≤
        2 * ‖x 0 - z‖ ^ 2 / ((γ : ℝ) * ((k : ℝ) + 1) ^ 2) ∧
      TauCeti.compositeObj f ψ (x k) - TauCeti.compositeObj f ψ z ≤
        2 * ‖x 0 - z‖ ^ 2 / ((γ : ℝ) * (k : ℝ) ^ 2) := by
  have hrate := TauCeti.compositeObj_sub_le_of_isAcceleratedProxGradSeq_nesterovWeight
    hψ hψ_lsc hψ_conv hγ (fun w v ↦ TauCeti.apply_le_add_inner_add_div_norm_sq hgrad hf_lip v w)
    (tan_of_convexOn_hasFDerivAt hgrad hf_conv) hγL htraj hz hk
  have hγ_pos : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  exact ⟨hrate, hrate.trans <| div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left (by nlinarith) hγ_pos.le)⟩

end NesterovFISTA

/-! ## Section 4: Nemirovski Bregman Mirror-Prox for Monotone Variational Inequalities -/

section BregmanMirrorProx
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
/-- Bregman Mirror-Prox half-step map: `z = bregmanProx X Φ (F x) η⁻¹ x`. -/
@[expose] noncomputable def bregmanMirrorProxHalf (X : Set E) (Φ : E → ℝ) (η : ℝ)
    (F : E → StrongDual ℝ E) (x : E) : E := bregmanProx X Φ (F x) η⁻¹ x

/-- Bregman Mirror-Prox full-step map: `x⁺ = bregmanProx X Φ (F z) η⁻¹ x`. -/
@[expose] noncomputable def bregmanMirrorProxStep (X : Set E) (Φ : E → ℝ) (η : ℝ)
    (F : E → StrongDual ℝ E) (x : E) : E :=
  bregmanProx X Φ (F (bregmanMirrorProxHalf X Φ η F x)) η⁻¹ x

/-- Bregman Mirror-Prox outer iterate sequence starting at `x₀`. -/
@[expose] noncomputable def bregmanMirrorProxSeq (X : Set E) (Φ : E → ℝ) (η : ℝ)
    (F : E → StrongDual ℝ E) (x₀ : E) : ℕ → E
  | 0 => x₀
  | k + 1 => bregmanMirrorProxStep X Φ η F (bregmanMirrorProxSeq X Φ η F x₀ k)

/-- Initial iterate of `bregmanMirrorProxSeq`. -/
@[simp, grind =] theorem bregmanMirrorProxSeq_zero (X : Set E) (Φ : E → ℝ) (η : ℝ)
    (F : E → StrongDual ℝ E) (x₀ : E) : bregmanMirrorProxSeq X Φ η F x₀ 0 = x₀ := rfl

/-- Successor recurrence of `bregmanMirrorProxSeq`. -/
@[simp, grind =] theorem bregmanMirrorProxSeq_succ (X : Set E) (Φ : E → ℝ) (η : ℝ)
    (F : E → StrongDual ℝ E) (x₀ : E) (k : ℕ) :
    bregmanMirrorProxSeq X Φ η F x₀ (k + 1) =
      bregmanMirrorProxStep X Φ η F (bregmanMirrorProxSeq X Φ η F x₀ k) := rfl

/-- Bregman Mirror-Prox half-step sequence `z k = bregmanMirrorProxHalf X Φ η F (x k)`. -/
@[expose] noncomputable def bregmanMirrorProxHalfSeq (X : Set E) (Φ : E → ℝ) (η : ℝ)
    (F : E → StrongDual ℝ E) (x₀ : E) (k : ℕ) : E :=
  bregmanMirrorProxHalf X Φ η F (bregmanMirrorProxSeq X Φ η F x₀ k)

/-- Ergodic average of the first `K` Bregman Mirror-Prox half-step iterates. -/
@[expose] noncomputable def bregmanMirrorProxAvg (X : Set E) (Φ : E → ℝ) (η : ℝ)
    (F : E → StrongDual ℝ E) (x₀ : E) (K : ℕ) : E :=
  (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, bregmanMirrorProxHalfSeq X Φ η F x₀ k

/-- Zero-horizon value of `bregmanMirrorProxAvg`. -/
@[simp, grind =] theorem bregmanMirrorProxAvg_zero (X : Set E) (Φ : E → ℝ) (η : ℝ)
    (F : E → StrongDual ℝ E) (x₀ : E) :
    bregmanMirrorProxAvg X Φ η F x₀ 0 = 0 := by simp [bregmanMirrorProxAvg]

/-- Domain membership of `bregmanMirrorProxSeq`. -/
theorem bregmanMirrorProxSeq_mem {X : Set E} {Φ : E → ℝ} (hX_comp : IsCompact X)
    (hΦ_cont : ContinuousOn Φ X) (η : ℝ) (F : E → StrongDual ℝ E) {x₀ : E} (hx₀ : x₀ ∈ X)
    (k : ℕ) : bregmanMirrorProxSeq X Φ η F x₀ k ∈ X :=
  Nat.casesOn k hx₀ fun _ ↦ bregmanProx_mem _ _ _ hX_comp ⟨x₀, hx₀⟩ hΦ_cont

/-- Domain membership of `bregmanMirrorProxHalfSeq`. -/
theorem bregmanMirrorProxHalfSeq_mem {X : Set E} {Φ : E → ℝ} (hX_comp : IsCompact X)
    (hΦ_cont : ContinuousOn Φ X) (η : ℝ) (F : E → StrongDual ℝ E) {x₀ : E} (hx₀ : x₀ ∈ X)
    (k : ℕ) : bregmanMirrorProxHalfSeq X Φ η F x₀ k ∈ X :=
  bregmanProx_mem _ _ _ hX_comp ⟨x₀, hx₀⟩ hΦ_cont

/-- **Nemirovski's (2004) two-step Bregman Mirror-Prox lemma** for `η * L ≤ m`. -/
theorem bregmanMirrorProx_twoStep_le {X : Set E} {Φ : E → ℝ} {F : E → StrongDual ℝ E}
    {m L η : ℝ} {x u : E} (hX_comp : IsCompact X) (hΦ_cont : ContinuousOn Φ X)
    (hΦ_sc : StrongConvexOn X m Φ) (hΦ_diff : ∀ w ∈ X, DifferentiableAt ℝ Φ w)
    (hη : 0 < η) (hL : 0 ≤ L) (hηL : η * L ≤ m) (hx : x ∈ X) (hu : u ∈ X)
    (hlip : ‖F (bregmanMirrorProxHalf X Φ η F x) - F x‖ ≤
      L * ‖bregmanMirrorProxHalf X Φ η F x - x‖) :
    let z := bregmanMirrorProxHalf X Φ η F x; let xNext := bregmanMirrorProxStep X Φ η F x
    F z (z - u) ≤ η⁻¹ * (bregmanDiv Φ u x - bregmanDiv Φ u xNext) := by
  dsimp only; set z := bregmanMirrorProxHalf X Φ η F x; set xNext := bregmanMirrorProxStep X Φ η F x
  have hz : z ∈ X := bregmanProx_mem _ _ _ hX_comp ⟨x, hx⟩ hΦ_cont
  have hxNext : xNext ∈ X := bregmanProx_mem _ _ _ hX_comp ⟨x, hx⟩ hΦ_cont
  have h3_1 := bregman_three_point_prox_le hΦ_sc.1 hz hxNext
    (isMinOn_bregmanProx _ _ _ hX_comp ⟨x, hx⟩ hΦ_cont) (hΦ_diff z hz)
  have h3_2 := bregman_three_point_prox_le hΦ_sc.1 hxNext hu
    (isMinOn_bregmanProx _ _ _ hX_comp ⟨x, hx⟩ hΦ_cont) (hΦ_diff xNext hxNext)
  have hq1 := bregmanDiv_ge_half_mul_norm_sq hΦ_sc hz hx (hΦ_diff x hx)
  have hq2 := bregmanDiv_ge_half_mul_norm_sq hΦ_sc hxNext hz (hΦ_diff z hz)
  have hsplit : F z (z - u) = (F z - F x) (z - xNext) + F x (z - xNext) + F z (xNext - u) := by
    rw [show z - u = (z - xNext) + (xNext - u) by abel, map_add, sub_apply]; ring
  have hpair : (F z - F x) (z - xNext) ≤ (L / 2) * (‖z - x‖ ^ 2 + ‖xNext - z‖ ^ 2) := by
    have := opNorm_sub_apply_le (F z - F x) z xNext
    have := mul_le_mul_of_nonneg_right hlip (norm_nonneg (xNext - z))
    nlinarith [sq_nonneg (‖z - x‖ - ‖xNext - z‖)]
  have hdamp : (L / 2) * (‖z - x‖ ^ 2 + ‖xNext - z‖ ^ 2) ≤
      η⁻¹ * (bregmanDiv Φ xNext z + bregmanDiv Φ z x) :=
    (mul_le_mul_of_nonneg_right (by rw [inv_mul_eq_div, le_div_iff₀ hη]; linarith :
        L / 2 ≤ η⁻¹ * (m / 2)) (by positivity)).trans <| by
      rw [show η⁻¹ * (m / 2) * (‖z - x‖ ^ 2 + ‖xNext - z‖ ^ 2) =
        η⁻¹ * (m / 2 * ‖xNext - z‖ ^ 2 + m / 2 * ‖z - x‖ ^ 2) by ring]
      exact mul_le_mul_of_nonneg_left (by linarith) (inv_pos.mpr hη).le
  linarith

/-- **Nemirovski (2004) $O(L/(mK))$ monotone variational inequality rate for Bregman Mirror-Prox**
for `L`-Lipschitz monotone `F` on compact `X`, `η > 0`, `η * L ≤ m`, `0 < K`, and `u ∈ X`. -/
theorem nemirovskiMirrorProx_monotoneVI_oneOverK {X : Set E} {Φ : E → ℝ}
    {F : E → StrongDual ℝ E} {m L η : ℝ} {x₀ u : E} {K : ℕ}
    (hX_comp : IsCompact X) (hΦ_cont : ContinuousOn Φ X) (hΦ_sc : StrongConvexOn X m Φ)
    (hm : 0 < m) (hΦ_diff : ∀ w ∈ X, DifferentiableAt ℝ Φ w)
    (hmono : ∀ a ∈ X, ∀ b ∈ X, 0 ≤ (F a - F b) (a - b))
    (hlip : ∀ a ∈ X, ∀ b ∈ X, ‖F a - F b‖ ≤ L * ‖a - b‖)
    (hL : 0 ≤ L) (hη : 0 < η) (hηL : η * L ≤ m) (hx₀ : x₀ ∈ X) (hu : u ∈ X) (hK : 0 < K) :
    let z := bregmanMirrorProxHalfSeq X Φ η F x₀; let zBar := bregmanMirrorProxAvg X Φ η F x₀ K
    ((K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, F (z k) (z k - u) ≤ bregmanDiv Φ u x₀ / (η * (K : ℝ))) ∧
      (F u (zBar - u) ≤ bregmanDiv Φ u x₀ / (η * (K : ℝ))) := by
  dsimp only; set x := bregmanMirrorProxSeq X Φ η F x₀; set z := bregmanMirrorProxHalfSeq X Φ η F x₀
  set zBar := bregmanMirrorProxAvg X Φ η F x₀ K
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  have hx_mem : ∀ k, x k ∈ X := bregmanMirrorProxSeq_mem hX_comp hΦ_cont η F hx₀
  have hz_mem : ∀ k, z k ∈ X := bregmanMirrorProxHalfSeq_mem hX_comp hΦ_cont η F hx₀
  have hsum : ∑ k ∈ Finset.range K, F (z k) (z k - u) ≤
      ∑ k ∈ Finset.range K, η⁻¹ * (bregmanDiv Φ u (x k) - bregmanDiv Φ u (x (k + 1))) :=
    Finset.sum_le_sum fun k _ ↦ bregmanMirrorProx_twoStep_le hX_comp hΦ_cont hΦ_sc hΦ_diff hη hL
      hηL (hx_mem k) hu (hlip (z k) (hz_mem k) (x k) (hx_mem k))
  rw [← Finset.mul_sum, Finset.sum_range_sub' (fun k ↦ bregmanDiv Φ u (x k)) K] at hsum
  have hdiv_nn : 0 ≤ bregmanDiv Φ u (x K) := by
    have := bregmanDiv_ge_half_mul_norm_sq hΦ_sc hu (hx_mem K) (hΦ_diff _ (hx_mem K))
    linarith [show (0 : ℝ) ≤ m / 2 * ‖u - x K‖ ^ 2 by positivity]
  have havg_bound : (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, F (z k) (z k - u) ≤
      bregmanDiv Φ u x₀ / (η * (K : ℝ)) := by
    have h1 := mul_le_mul_of_nonneg_left (show bregmanDiv Φ u (x 0) - bregmanDiv Φ u (x K) ≤
      bregmanDiv Φ u x₀ by rw [show x 0 = x₀ from rfl]; linarith) (inv_pos.mpr hη).le
    have hmul := mul_le_mul_of_nonneg_left (hsum.trans h1) (inv_nonneg.mpr hK_pos.le)
    rwa [show (K : ℝ)⁻¹ * (η⁻¹ * bregmanDiv Φ u x₀) = bregmanDiv Φ u x₀ / (η * (K : ℝ)) by
      field_simp] at hmul
  refine ⟨havg_bound, ?_⟩
  have hlin : F u (zBar - u) = (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, F u (z k - u) := by
    rw [show zBar - u = (K : ℝ)⁻¹ • ∑ k ∈ Finset.range K, (z k - u) by
      dsimp only [zBar, bregmanMirrorProxAvg]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, smul_sub,
        ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hK_pos.ne', one_smul],
      map_smul, map_sum, smul_eq_mul]
  refine (hlin.le.trans <| mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ ↦ ?_)
    (inv_nonneg.mpr hK_pos.le)).trans havg_bound
  have hm' := hmono (z k) (hz_mem k) u hu; rw [sub_apply] at hm'; linarith
end BregmanMirrorProx

/-! ## Section 5: Concrete Non-Vacuity Witnesses -/

section NonVacuityWitnesses
private lemma strongConvexOn_mul_sq (X : Set ℝ) (hX : Convex ℝ X) (c : ℝ) :
    StrongConvexOn X (2 * c) (fun z : ℝ ↦ c * ‖z‖ ^ 2) := ⟨hX, fun x _ y _ a b _ _ hab ↦ by
  simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
  have hid : (a + b) * (a * x ^ 2 + b * y ^ 2) - a * b * (x - y) ^ 2 =
      (a * x + b * y) ^ 2 := by ring
  rw [hab, one_mul] at hid
  linarith [show c * (a * x + b * y) ^ 2 =
    a * (c * x ^ 2) + b * (c * y ^ 2) - a * b * (2 * c / 2 * (x - y) ^ 2) by rw [← hid]; ring]⟩

private lemma hasFDerivAt_half_sq_real (y : ℝ) :
    HasFDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) (innerSL ℝ y) y := by
  rw [show (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) = (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) by
    funext z; simp [Real.norm_eq_abs]]
  convert ((by convert (hasDerivAt_pow 2 y).const_mul (1 / 2 : ℝ) using 1; ring :
    HasDerivAt (fun z : ℝ ↦ (1 / 2 : ℝ) * z ^ 2) y y).hasFDerivAt) using 1
  ext; simp [innerSL_apply_apply]

private lemma bregmanDiv_half_sq_real (x y : ℝ) :
    bregmanDiv (fun z : ℝ ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2) x y = (1 / 2 : ℝ) * (x - y) ^ 2 := by
  rw [bregmanDiv, (hasFDerivAt_half_sq_real y).fderiv]
  simp only [Real.norm_eq_abs, sq_abs, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]; ring

/-- Concrete nontrivial witness on `ℝ` for `admm_stronglyConvex_smooth_linearRate`. -/
theorem admm_stronglyConvex_smooth_linearRate_witness :
    let A : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ; let B := -ContinuousLinearMap.id ℝ ℝ
    let f : ℝ → ℝ := fun u ↦ u ^ 2; let g : ℝ → EReal := fun u ↦ if (1 : ℝ) ≤ u then 0 else ⊤
    let x : ℕ → ℝ := fun k ↦ if k ≤ 1 then 0 else 1; let z : ℕ → ℝ := fun k ↦ if k = 0 then 0 else 1
    let lam : ℕ → ℝ := fun k ↦ if k = 0 then 0 else -2
    0 < ADMM.admmLyapunovEnergy B 2 1 (-2) (z 0) (lam 0) ∧ admmLinearRateFactor 2 2 2 = 3 / 4 ∧
      IsExactAdmmTraj (fun u ↦ (f u : EReal)) g A B 0 2 x z lam ∧
      IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B 0 1 1 (-2) ∧
      (∀ k : ℕ, ADMM.admmLyapunovEnergy B 2 1 (-2) (z k) (lam k) ≤
        (admmLinearRateFactor 2 2 2) ^ k * ADMM.admmLyapunovEnergy B 2 1 (-2) (z 0) (lam 0)) := by
  intro A B f g x z lam
  have hsub_f : ∀ a : ℝ, (2 * a : ℝ) ∈ TauCeti.subdifferential (innerₗ ℝ)
      (fun u : ℝ ↦ ((u ^ 2 : ℝ) : EReal)) a := fun a ↦
    (TauCeti.mem_subdifferential_coe_iff (B := innerₗ ℝ) (fun u : ℝ ↦ u ^ 2)).mpr fun u ↦ by
      simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (u - a)]
  have hsub_g : ∀ c : ℝ, c ≤ 0 → c ∈ TauCeti.subdifferential (innerₗ ℝ) g 1 := fun c hc ↦
    (TauCeti.mem_subdifferential_iff (innerₗ ℝ)).mpr ⟨by simp [g], by simp [g], fun u ↦ by
      by_cases hu : (1 : ℝ) ≤ u
      · simp only [g, le_refl, ↓reduceIte, hu, zero_add]
        exact EReal.coe_le_coe_iff.mpr (by
          simp only [innerₗ_apply_apply, RCLike.inner_apply, conj_trivial]; nlinarith)
      · simp only [g, hu, ↓reduceIte]; exact le_top⟩
  have hsad : IsAdmmSaddlePoint (fun u ↦ (f u : EReal)) g A B 0 1 1 (-2) :=
    ⟨by simp [A, B], by simpa [A, ContinuousLinearMap.adjoint_id, f] using hsub_f 1,
      by simpa [B, map_neg, ContinuousLinearMap.adjoint_id] using hsub_g (-2) (by norm_num)⟩
  have htraj : IsExactAdmmTraj (fun u ↦ (f u : EReal)) g A B 0 2 x z lam := fun k ↦ by
    cases k with
    | zero => exact ⟨by simpa [A, B, x, z, lam, ContinuousLinearMap.adjoint_id, f] using hsub_f 0,
        by simpa [A, B, x, z, lam, map_neg, ContinuousLinearMap.adjoint_id] using
          hsub_g (-2) (by norm_num), by simp [A, B, x, z, lam, smul_eq_mul]⟩
    | succ m =>
      have hnot : ¬ m + 1 + 1 ≤ 1 := by omega
      exact ⟨by simpa [A, B, x, z, lam, hnot, ContinuousLinearMap.adjoint_id, f] using hsub_f 1,
        by simpa [A, B, x, z, lam, hnot, map_neg, ContinuousLinearMap.adjoint_id] using
          hsub_g (-2) (by norm_num), by simp [A, B, x, z, lam, hnot, smul_eq_mul]⟩
  have hlin := admm_stronglyConvex_smooth_linearRate (gradf := fun u : ℝ ↦ 2 * u) (by norm_num)
    (le_refl 2) (by norm_num)
    (fun u ↦ by convert (hasDerivAt_pow 2 u).hasFDerivAt using 1; ext; simp [innerSL_apply_apply])
    (by simpa [f, Real.norm_eq_abs] using strongConvexOn_mul_sq Set.univ convex_univ 1)
    (fun u v ↦ by rw [← mul_sub, norm_mul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)])
    htraj hsad
  refine ⟨?_, by rw [admmLinearRateFactor_def]; norm_num, htraj, hsad, hlin.2.2.2⟩
  simp only [ADMM.admmLyapunovEnergy_def, B, z, lam, neg_apply, ContinuousLinearMap.id_apply,
    ↓reduceIte]
  norm_num

/-- Concrete nontrivial witness on `ℝ` for `chambollePock_saddlePoint_gapRate`. -/
theorem chambollePock_saddlePoint_gapRate_witness :
    let F : ℝ → EReal := fun u ↦ ((‖u‖ ^ 2 / 2 : ℝ) : EReal)
    let L : ℝ →L[ℝ] ℝ := ContinuousLinearMap.id ℝ ℝ; let τ : ℝ≥0 := ⟨(1 / 2 : ℝ), by norm_num⟩
    0 < chambollePockEnergy L τ τ (1 : ℝ) (0 : ℝ) 0 0 ∧
      ∀ N : ℕ, 0 < N →
        let xSeq : ℕ → ℝ := fun k ↦ (chambollePockThetaIter F F L τ τ 1 1 0 k).1
        let ySeq : ℕ → ℝ := fun k ↦ (chambollePockThetaIter F F L τ τ 1 1 0 k).2
        let xBar := ADMM.ergodicAvg xSeq N; let yBar := ADMM.ergodicAvg ySeq N
        ((F xBar).toReal + ⟪L xBar, (0 : ℝ)⟫ - (F 0).toReal) -
            ((F 0).toReal + ⟪L 0, yBar⟫ - (F yBar).toReal) ≤
          chambollePockEnergy L τ τ 1 0 0 0 / (N : ℝ) := by
  intro F L τ
  have hF_prop : TauCeti.IsProper F :=
    TauCeti.isProper_iff.mpr ⟨fun _ ↦ EReal.coe_ne_bot _, ⟨0, EReal.coe_ne_top _⟩⟩
  have hF_lsc : LowerSemicontinuous F :=
    (EReal.continuous_coe_iff.mpr ((continuous_norm.pow 2).div_const 2)).lowerSemicontinuous
  have hτ_pos : 0 < τ := by change (0 : ℝ) < (1 / 2 : ℝ); norm_num
  have hstep : (τ : ℝ) * (τ : ℝ) * ‖L‖ ^ 2 < 1 := by
    have : ‖L‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    have : ‖L‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg L]
    rw [show (τ : ℝ) = 1 / 2 from rfl]; nlinarith
  exact ⟨by rw [chambollePockEnergy, show (τ : ℝ) = 1 / 2 from rfl]; norm_num [L],
    fun N hN ↦ (chambollePock_saddlePoint_gapRate hF_prop TauCeti.convex_epigraph_half_norm_sq
      hF_lsc hF_prop TauCeti.convex_epigraph_half_norm_sq hF_lsc hτ_pos hτ_pos hstep 1 0
      (EReal.coe_ne_top _) (EReal.coe_ne_top _) hN).2.2⟩

/-- Concrete nontrivial witness for Bregman Mirror Descent and Simplex Multiplicative Weights. -/
theorem bregmanMirrorDescent_and_simplexMW_witness :
    (let X : Set ℝ := Set.Icc (-1 : ℝ) 1; let Φ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
     let g : ℕ → StrongDual ℝ ℝ := fun _ ↦ innerSL ℝ (1 : ℝ)
     let η : ℝ := Real.sqrt (2 * 1 * 2 / ((4 : ℝ) * 1 ^ 2))
     0 < bregmanDiv Φ (-1) 1 ∧ (bregmanMirrorDescentAvg X Φ g η 1 4 - (-1 : ℝ)) ≤
         1 * Real.sqrt (2 * 2 / (1 * (4 : ℝ)))) ∧
    (let g2 : ℕ → Fin 2 → ℝ := fun _ ↦ ![1, 0]; let u2 : Fin 2 → ℝ := ![0, 1]
     let ηOpt : ℝ := Real.sqrt (2 * Real.log (2 : ℝ) / ((4 : ℝ) * 1 ^ 2))
     0 < Real.log (2 : ℝ) ∧ ∑ k ∈ Finset.range 4, ∑ i : Fin 2,
         g2 k i * (simplexMWIter g2 ηOpt k i - u2 i) ≤
         1 * Real.sqrt (2 * (4 : ℝ) * Real.log (2 : ℝ))) := by
  refine ⟨?_, ?_⟩
  · intro X Φ g η
    have hdiv_eq : bregmanDiv Φ (-1) 1 = 2 := by rw [bregmanDiv_half_sq_real]; norm_num
    have hsc : StrongConvexOn X 1 Φ := by
      convert strongConvexOn_mul_sq X (convex_Icc (-1) 1) (1 / 2 : ℝ); norm_num
    refine ⟨by linarith, ?_⟩
    simpa [η] using bregmanMirrorDescent_ergodic_oneOverSqrtK (X := X) (Φ := Φ) (f := id)
      (g := g) (m := 1) (D := 2) (G := 1) (x₀ := 1) (u := -1) (K := 4) isCompact_Icc
      (((continuous_norm.pow 2).const_mul (1 / 2 : ℝ)).continuousOn) hsc zero_lt_one
      (fun z _ ↦ (hasFDerivAt_half_sq_real z).differentiableAt) (convexOn_id (convex_Icc (-1) 1))
      (by norm_num [X]) (by norm_num [X]) (by norm_num) (by norm_num) (by norm_num) (by linarith)
      (fun _ _ ↦ by simp [g]) (fun _ ↦ by simp [g, innerSL_apply_apply])
  · intro g2 u2 ηOpt
    exact ⟨Real.log_pos (by norm_num), (simplexMultiplicativeWeights_sqrtLogD_regret (d := 2)
      (K := 4) (by norm_num) (g := g2) (G := 1) (by norm_num)
      (fun _ _ i ↦ by fin_cases i <;> norm_num [g2]) (u := u2)
      (fun i ↦ by fin_cases i <;> norm_num [u2]) (by simp [Fin.sum_univ_two, u2])).2
      (by norm_num) (by norm_num) zero_lt_one⟩

/-- Concrete nontrivial witness on `ℝ` for `nemirovskiMirrorProx_monotoneVI_oneOverK`. -/
theorem nemirovskiMirrorProx_monotoneVI_witness :
    let X : Set ℝ := Set.Icc (-1 : ℝ) 1; let Φ : ℝ → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
    let F : ℝ → StrongDual ℝ ℝ := fun z ↦ innerSL ℝ z
    0 < bregmanDiv Φ 0 1 ∧ ∀ K : ℕ, 0 < K →
        (K : ℝ)⁻¹ * ∑ k ∈ Finset.range K, F (bregmanMirrorProxHalfSeq X Φ 1 F 1 k)
            (bregmanMirrorProxHalfSeq X Φ 1 F 1 k - 0) ≤ bregmanDiv Φ 0 1 / (1 * (K : ℝ)) := by
  intro X Φ F
  have hsc : StrongConvexOn X 1 Φ := by
    convert strongConvexOn_mul_sq X (convex_Icc (-1) 1) (1 / 2 : ℝ); norm_num
  refine ⟨by rw [bregmanDiv_half_sq_real]; norm_num, fun K hK ↦ ?_⟩
  exact (nemirovskiMirrorProx_monotoneVI_oneOverK (X := X) (Φ := Φ) (F := F)
    (m := 1) (L := 1) (η := 1) (x₀ := 1) (u := 0) (K := K) isCompact_Icc
    (((continuous_norm.pow 2).const_mul (1 / 2 : ℝ)).continuousOn) hsc zero_lt_one
    (fun z _ ↦ (hasFDerivAt_half_sq_real z).differentiableAt) (fun a _ b _ ↦ by
      simp only [F, sub_apply, innerSL_apply_apply, RCLike.inner_apply, conj_trivial]
      nlinarith [sq_nonneg (a - b)])
    (fun a _ b _ ↦ by
      rw [show F a - F b = innerSL ℝ (a - b) by ext; simp [F, innerSL_apply_apply],
        innerSL_apply_norm, one_mul])
    zero_le_one zero_lt_one (by norm_num) (by norm_num [X]) (by norm_num [X]) hK).1

end NonVacuityWitnesses

end

end Optimization.ADMMMultilinearNetCode
