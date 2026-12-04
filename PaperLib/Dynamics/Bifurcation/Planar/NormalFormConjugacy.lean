module

public import PaperLib.Dynamics.Bifurcation.Planar.NormalForm
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.MetricSpace.HausdorffDistance

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.FDeriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Star
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TaylorIntegral
import Mathlib.Analysis.Normed.Operator.LinearIsometry
import Mathlib.Analysis.Normed.Operator.NormedSpace
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Quantitative Local Normal-Form Conjugacy and Circle Pushforward

Quantitative local inversion of the cubic normal-form conjugacy $\Phi$, uniform $O(\|w\|^4)$ value
and $O(\|w\|^3)$ derivative remainder estimates for $\widetilde{G} = \Phi^{-1} \circ G \circ \Phi$,
$C^4$ Taylor remainder extraction, and bi-Lipschitz pushforward of attracting invariant topological
circles.

## Main declarations

- **Local normal-form conjugacy & remainder extraction**:
  `Dynamics.nfConjugacy_localInverse_estimates`, `Dynamics.nfConjugacyRadius`,
  `Dynamics.nfConjugacyConst`, `Dynamics.exists_normalForm_conjugacy_estimates`,
  `Dynamics.cubicTaylor_remainder_of_contDiffAt`, `Dynamics.pushforward_attracting_circle`.
-/

namespace Dynamics

open Filter Function Metric Set
open scoped NNReal Topology

/-! ### 1. Local inversion and conjugated cubic normal-form estimates -/

private noncomputable def conjCLM : ℂ →L[ℝ] ℂ := Complex.conjLIE.toContinuousLinearEquiv

private lemma conj_opNorm_le : ‖conjCLM‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z ↦ by simp [conjCLM]

private lemma fderiv_clm_mul₂_zero (c : ℂ) (L₁ L₂ : ℂ →L[ℝ] ℂ) :
    fderiv ℝ (fun w ↦ c * (L₁ w * L₂ w)) 0 = 0 := by
  rw [(((L₁.differentiable.fun_mul L₂.differentiable) 0).hasFDerivAt.const_mul c).fderiv,
    (L₁.hasFDerivAt.fun_mul L₂.hasFDerivAt).fderiv]; simp

private lemma fderiv_clm_mul₃_zero (c : ℂ) (L₁ L₂ L₃ : ℂ →L[ℝ] ℂ) :
    fderiv ℝ (fun w ↦ c * (L₁ w * L₂ w * L₃ w)) 0 = 0 := by
  rw [((((L₁.differentiable.fun_mul L₂.differentiable).fun_mul L₃.differentiable)
    0).hasFDerivAt.const_mul c).fderiv,
    ((L₁.hasFDerivAt.fun_mul L₂.hasFDerivAt).fun_mul L₃.hasFDerivAt (x := 0)).fderiv]; simp

private lemma fderiv_smul_clm_mul₂_lip {H : ℝ} (hH : 0 ≤ H) (c : ℂ) (hc : ‖c‖ ≤ H)
    (L₁ L₂ : ℂ →L[ℝ] ℂ) (h₁ : ‖L₁‖ ≤ 1) (h₂ : ‖L₂‖ ≤ 1) (w₁ w₂ : ℂ) :
    ‖fderiv ℝ (fun w ↦ c * (L₁ w * L₂ w)) w₁ - fderiv ℝ (fun w ↦ c * (L₁ w * L₂ w)) w₂‖ ≤
      2 * H * ‖w₁ - w₂‖ := by
  have hfd (w : ℂ) : fderiv ℝ (fun u ↦ c * (L₁ u * L₂ u)) w = c • (L₁ w • L₂ + L₂ w • L₁) := by
    rw [(((L₁.differentiable.fun_mul L₂.differentiable) w).hasFDerivAt.const_mul c).fderiv,
      (L₁.hasFDerivAt.fun_mul L₂.hasFDerivAt).fderiv]
  rw [hfd, hfd, ← smul_sub, show (L₁ w₁ • L₂ + L₂ w₁ • L₁) - (L₁ w₂ • L₂ + L₂ w₂ • L₁) =
    L₁ (w₁ - w₂) • L₂ + L₂ (w₁ - w₂) • L₁ by ext v; simp [map_sub]; ring]
  have hinner : ‖L₁ (w₁ - w₂) • L₂ + L₂ (w₁ - w₂) • L₁‖ ≤ 2 * ‖w₁ - w₂‖ := by
    calc ‖L₁ (w₁ - w₂) • L₂ + L₂ (w₁ - w₂) • L₁‖
        ≤ (‖L₁‖ * ‖w₁ - w₂‖) * ‖L₂‖ + (‖L₂‖ * ‖w₁ - w₂‖) * ‖L₁‖ := by
          grw [norm_add_le, norm_smul_le, norm_smul_le, ContinuousLinearMap.le_opNorm,
            ContinuousLinearMap.le_opNorm]
      _ ≤ (1 * ‖w₁ - w₂‖) * 1 + (1 * ‖w₁ - w₂‖) * 1 := by gcongr
      _ = 2 * ‖w₁ - w₂‖ := by ring
  exact (norm_smul_le c _).trans ((mul_le_mul hc hinner (norm_nonneg _) hH).trans_eq (by ring))

private lemma fderiv_smul_clm_mul₃_lip {H : ℝ} (hH : 0 ≤ H) (c : ℂ) (hc : ‖c‖ ≤ H)
    (L₁ L₂ L₃ : ℂ →L[ℝ] ℂ) (h₁ : ‖L₁‖ ≤ 1) (h₂ : ‖L₂‖ ≤ 1) (h₃ : ‖L₃‖ ≤ 1)
    {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1) :
    ‖fderiv ℝ (fun w ↦ c * (L₁ w * L₂ w * L₃ w)) w₁ -
      fderiv ℝ (fun w ↦ c * (L₁ w * L₂ w * L₃ w)) w₂‖ ≤ 6 * H * ‖w₁ - w₂‖ := by
  have hfd (w : ℂ) : fderiv ℝ (fun u ↦ c * (L₁ u * L₂ u * L₃ u)) w =
      c • ((L₂ w * L₃ w) • L₁ + (L₁ w * L₃ w) • L₂ + (L₁ w * L₂ w) • L₃) := by
    rw [((((L₁.differentiable.fun_mul L₂.differentiable).fun_mul L₃.differentiable)
      w).hasFDerivAt.const_mul c).fderiv,
      ((L₁.hasFDerivAt.fun_mul L₂.hasFDerivAt).fun_mul L₃.hasFDerivAt (x := w)).fderiv]
    congr 1; ext v; simp; ring
  have hp (A B : ℂ →L[ℝ] ℂ) (hA : ‖A‖ ≤ 1) (hB : ‖B‖ ≤ 1) :
      ‖A w₁ * B w₁ - A w₂ * B w₂‖ ≤ 2 * ‖w₁ - w₂‖ := by
    rw [show A w₁ * B w₁ - A w₂ * B w₂ = A (w₁ - w₂) * B w₁ + A w₂ * B (w₁ - w₂) by
      simp only [map_sub]; ring]
    calc ‖A (w₁ - w₂) * B w₁ + A w₂ * B (w₁ - w₂)‖
        ≤ (‖A‖ * ‖w₁ - w₂‖) * (‖B‖ * ‖w₁‖) + (‖A‖ * ‖w₂‖) * (‖B‖ * ‖w₁ - w₂‖) := by
          grw [norm_add_le, norm_mul_le, norm_mul_le, ContinuousLinearMap.le_opNorm A,
            ContinuousLinearMap.le_opNorm B, ContinuousLinearMap.le_opNorm A,
            ContinuousLinearMap.le_opNorm B]
      _ ≤ (1 * ‖w₁ - w₂‖) * (1 * 1) + (1 * 1) * (1 * ‖w₁ - w₂‖) := by gcongr
      _ = 2 * ‖w₁ - w₂‖ := by ring
  rw [hfd, hfd, ← smul_sub, show
      ((L₂ w₁ * L₃ w₁) • L₁ + (L₁ w₁ * L₃ w₁) • L₂ + (L₁ w₁ * L₂ w₁) • L₃) -
        ((L₂ w₂ * L₃ w₂) • L₁ + (L₁ w₂ * L₃ w₂) • L₂ + (L₁ w₂ * L₂ w₂) • L₃) =
      (L₂ w₁ * L₃ w₁ - L₂ w₂ * L₃ w₂) • L₁ + (L₁ w₁ * L₃ w₁ - L₁ w₂ * L₃ w₂) • L₂ +
        (L₁ w₁ * L₂ w₁ - L₁ w₂ * L₂ w₂) • L₃ by ext v; simp; ring]
  have hinner : ‖(L₂ w₁ * L₃ w₁ - L₂ w₂ * L₃ w₂) • L₁ + (L₁ w₁ * L₃ w₁ - L₁ w₂ * L₃ w₂) • L₂ +
      (L₁ w₁ * L₂ w₁ - L₁ w₂ * L₂ w₂) • L₃‖ ≤ 6 * ‖w₁ - w₂‖ := by
    calc _ ≤ (2 * ‖w₁ - w₂‖) * 1 + (2 * ‖w₁ - w₂‖) * 1 + (2 * ‖w₁ - w₂‖) * 1 := by
          grw [norm_add_le, norm_add_le, norm_smul_le, norm_smul_le, norm_smul_le,
            hp L₂ L₃ h₂ h₃, hp L₁ L₃ h₁ h₃, hp L₁ L₂ h₁ h₂, h₁, h₂, h₃]
      _ = 6 * ‖w₁ - w₂‖ := by ring
  exact (norm_smul_le c _).trans ((mul_le_mul hc hinner (norm_nonneg _) hH).trans_eq (by ring))

private lemma fderiv_sub_add6 {f₁ f₂ f₃ f₄ f₅ f₆ : ℂ → ℂ} (h₁ : Differentiable ℝ f₁)
    (h₂ : Differentiable ℝ f₂) (h₃ : Differentiable ℝ f₃) (h₄ : Differentiable ℝ f₄)
    (h₅ : Differentiable ℝ f₅) (h₆ : Differentiable ℝ f₆) (w₁ w₂ : ℂ) :
    ‖fderiv ℝ (fun w ↦ f₁ w + f₂ w + f₃ w + f₄ w + f₅ w + f₆ w) w₁ -
      fderiv ℝ (fun w ↦ f₁ w + f₂ w + f₃ w + f₄ w + f₅ w + f₆ w) w₂‖ ≤
      ‖fderiv ℝ f₁ w₁ - fderiv ℝ f₁ w₂‖ + ‖fderiv ℝ f₂ w₁ - fderiv ℝ f₂ w₂‖ +
        ‖fderiv ℝ f₃ w₁ - fderiv ℝ f₃ w₂‖ + ‖fderiv ℝ f₄ w₁ - fderiv ℝ f₄ w₂‖ +
        ‖fderiv ℝ f₅ w₁ - fderiv ℝ f₅ w₂‖ + ‖fderiv ℝ f₆ w₁ - fderiv ℝ f₆ w₂‖ := by
  have hadd (u₁ u₂ : ℂ → ℂ) (hu₁ : Differentiable ℝ u₁) (hu₂ : Differentiable ℝ u₂) :
      fderiv ℝ (fun w ↦ u₁ w + u₂ w) w₁ - fderiv ℝ (fun w ↦ u₁ w + u₂ w) w₂ =
        (fderiv ℝ u₁ w₁ - fderiv ℝ u₁ w₂) + (fderiv ℝ u₂ w₁ - fderiv ℝ u₂ w₂) := by
    rw [fderiv_fun_add (hu₁ w₁) (hu₂ w₁), fderiv_fun_add (hu₁ w₂) (hu₂ w₂)]; abel
  repeat rw [hadd _ _ (by fun_prop) (by fun_prop)]
  grw [norm_add_le, norm_add_le, norm_add_le, norm_add_le, norm_add_le]

private lemma nfConjugacy_eq_clm_sum (h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ : ℂ) :
    let idL : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
    nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ =
      fun w ↦ idL w + (h₂₀ * (idL w * idL w) + h₁₁ * (idL w * conjCLM w) +
        h₀₂ * (conjCLM w * conjCLM w) + h₃₀ * (idL w * idL w * idL w) +
        h₁₂ * (idL w * conjCLM w * conjCLM w) + h₀₃ * (conjCLM w * conjCLM w * conjCLM w)) := by
  ext w; simp [nfConjugacy_def, conjCLM]; ring

private lemma nfConjugacy_fderiv_lipschitzOn
    (h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ : ℂ) {H : ℝ} (hH : 0 ≤ H) (hh20 : ‖h₂₀‖ ≤ H)
    (hh11 : ‖h₁₁‖ ≤ H) (hh02 : ‖h₀₂‖ ≤ H) (hh30 : ‖h₃₀‖ ≤ H) (hh12 : ‖h₁₂‖ ≤ H)
    (hh03 : ‖h₀₃‖ ≤ H) {w₁ w₂ : ℂ} (hw₁ : ‖w₁‖ ≤ 1) (hw₂ : ‖w₂‖ ≤ 1) :
    ‖fderiv ℝ (nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃) w₁ -
      fderiv ℝ (nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃) w₂‖ ≤ 24 * H * ‖w₁ - w₂‖ := by
  let idL : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
  have hidL : ‖idL‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hconjL : ‖conjCLM‖ ≤ 1 := conj_opNorm_le
  rw [nfConjugacy_eq_clm_sum, fderiv_fun_add (idL.differentiable w₁) (by fun_prop),
    fderiv_fun_add (idL.differentiable w₂) (by fun_prop), idL.fderiv, idL.fderiv,
    add_sub_add_left_eq_sub]
  have hd20 := fderiv_smul_clm_mul₂_lip hH h₂₀ hh20 idL idL hidL hidL w₁ w₂
  have hd11 := fderiv_smul_clm_mul₂_lip hH h₁₁ hh11 idL conjCLM hidL hconjL w₁ w₂
  have hd02 := fderiv_smul_clm_mul₂_lip hH h₀₂ hh02 conjCLM conjCLM hconjL hconjL w₁ w₂
  have hd30 := fderiv_smul_clm_mul₃_lip hH h₃₀ hh30 idL idL idL hidL hidL hidL hw₁ hw₂
  have hd12 := fderiv_smul_clm_mul₃_lip hH h₁₂ hh12 idL conjCLM conjCLM hidL hconjL hconjL hw₁ hw₂
  have hd03 := fderiv_smul_clm_mul₃_lip hH h₀₃ hh03 conjCLM conjCLM conjCLM hconjL hconjL hconjL
    hw₁ hw₂
  have hsum := fderiv_sub_add6
    (f₁ := fun w ↦ h₂₀ * (idL w * idL w)) (f₂ := fun w ↦ h₁₁ * (idL w * conjCLM w))
    (f₃ := fun w ↦ h₀₂ * (conjCLM w * conjCLM w))
    (f₄ := fun w ↦ h₃₀ * (idL w * idL w * idL w))
    (f₅ := fun w ↦ h₁₂ * (idL w * conjCLM w * conjCLM w))
    (f₆ := fun w ↦ h₀₃ * (conjCLM w * conjCLM w * conjCLM w))
    (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) w₁ w₂
  linarith

private lemma nfConjugacy_fderiv_zero (h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ : ℂ) :
    fderiv ℝ (nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃) 0 = ContinuousLinearMap.id ℝ ℂ := by
  let idL : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
  rw [nfConjugacy_eq_clm_sum, fderiv_fun_add (idL.differentiable 0) (by fun_prop), idL.fderiv]
  repeat rw [fderiv_fun_add (by fun_prop) (by fun_prop)]
  rw [fderiv_clm_mul₂_zero, fderiv_clm_mul₂_zero, fderiv_clm_mul₂_zero,
    fderiv_clm_mul₃_zero, fderiv_clm_mul₃_zero, fderiv_clm_mul₃_zero]; simp [idL]

/-- Quantitative local inverse theorem for `nfConjugacy` with uniform radius
$\rho = \min(1,\, 1/(48H + 2))$ depending only on an upper bound $H$ for the coefficients
$\|h_{ij}\|$. -/
public theorem nfConjugacy_localInverse_estimates
    (h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ : ℂ) {H : ℝ} (hH : 0 ≤ H)
    (hh20 : ‖h₂₀‖ ≤ H) (hh11 : ‖h₁₁‖ ≤ H) (hh02 : ‖h₀₂‖ ≤ H)
    (hh30 : ‖h₃₀‖ ≤ H) (hh12 : ‖h₁₂‖ ≤ H) (hh03 : ‖h₀₃‖ ≤ H) :
    let Φ := nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃
    let ρ := min (1 : ℝ) (1 / (48 * H + 2))
    ∃ Ψ : ℂ → ℂ,
      0 < ρ ∧ ρ ≤ 1 ∧ IsOpen (Φ '' Metric.ball 0 ρ) ∧
      Set.InjOn Φ (Metric.ball 0 ρ) ∧
      Metric.closedBall 0 (ρ / 4) ⊆ Φ '' Metric.ball 0 ρ ∧
      (∀ w ∈ Metric.ball 0 ρ, Ψ (Φ w) = w) ∧
      (∀ z ∈ Φ '' Metric.ball 0 ρ, Φ (Ψ z) = z) ∧
      ContinuousOn Ψ (Φ '' Metric.ball 0 ρ) ∧
      (∀ w₁ ∈ Metric.ball 0 ρ, ∀ w₂ ∈ Metric.ball 0 ρ,
        (1 / 2 : ℝ) * ‖w₁ - w₂‖ ≤ ‖Φ w₁ - Φ w₂‖ ∧
          ‖Φ w₁ - Φ w₂‖ ≤ (3 / 2 : ℝ) * ‖w₁ - w₂‖) ∧
      (∀ z₁ ∈ Φ '' Metric.ball 0 ρ, ∀ z₂ ∈ Φ '' Metric.ball 0 ρ,
        ‖Ψ z₁ - Ψ z₂‖ ≤ 2 * ‖z₁ - z₂‖) ∧
      (∀ z ∈ Φ '' Metric.ball 0 ρ, DifferentiableAt ℝ Ψ z ∧ ‖fderiv ℝ Ψ z‖ ≤ 2) ∧
      (∀ z₁ ∈ Φ '' Metric.ball 0 ρ, ∀ z₂ ∈ Φ '' Metric.ball 0 ρ,
        ‖fderiv ℝ Ψ z₁ - fderiv ℝ Ψ z₂‖ ≤ 96 * H * ‖Ψ z₁ - Ψ z₂‖) := by
  dsimp only; set Φ := nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃; set ρ := min (1 : ℝ) (1 / (48 * H + 2))
  have hρ_pos : 0 < ρ := lt_min zero_lt_one (one_div_pos.mpr (by linarith))
  have hρ1 : ρ ≤ 1 := min_le_left _ _; have hρH : ρ ≤ 1 / (48 * H + 2) := min_le_right _ _
  have hdiffΦ : Differentiable ℝ Φ := differentiable_nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃
  have hf_bound : ∀ w ∈ Metric.ball (0 : ℂ) ρ,
      ‖fderiv ℝ Φ w - ContinuousLinearMap.id ℝ ℂ‖ ≤ (1 / 2 : ℝ) := fun w hw ↦ by
    rw [Metric.mem_ball, dist_zero_right] at hw
    have hle := nfConjugacy_fderiv_lipschitzOn h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃
      hH hh20 hh11 hh02 hh30 hh12 hh03 (hw.le.trans hρ1) (by rw [norm_zero]; exact zero_le_one)
    have hsub0 : fderiv ℝ Φ w - ContinuousLinearMap.id ℝ ℂ = fderiv ℝ Φ w - fderiv ℝ Φ 0 := by
      rw [nfConjugacy_fderiv_zero]
    rw [hsub0]
    have hfrac : 24 * H * (1 / (48 * H + 2)) ≤ (1 / 2 : ℝ) := by
      rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    exact (by simpa only [sub_zero] using hle :
      ‖fderiv ℝ Φ w - fderiv ℝ Φ 0‖ ≤ 24 * H * ‖w‖).trans
      ((mul_le_mul_of_nonneg_left (hw.le.trans hρH) (by linarith)).trans hfrac)
  have happrox : ApproximatesLinearOn Φ
      ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      (Metric.ball 0 ρ) (1 / 2 : ℝ≥0) := fun x hx y hy ↦ by
    have hmvt := (convex_ball (0 : ℂ) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
      (f := fun u ↦ Φ u - u) (f' := fun u ↦ fderiv ℝ Φ u - ContinuousLinearMap.id ℝ ℂ)
      (fun u _ ↦ ((hdiffΦ u).hasFDerivAt.fun_sub (hasFDerivAt_id u)).hasFDerivWithinAt)
      hf_bound hy hx
    rwa [show (Φ x - x) - (Φ y - y) =
      Φ x - Φ y - (ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) (x - y) by simp; abel] at hmvt
  have hnorm_id : ‖(ContinuousLinearMap.id ℝ ℂ)‖₊ = 1 :=
    NNReal.coe_injective (ContinuousLinearMap.norm_id (𝕜 := ℝ) (E := ℂ))
  have hN_lt : (1 / 2 : ℝ≥0) <
      ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊⁻¹ := by
    change (1 / 2 : ℝ≥0) < ‖ContinuousLinearMap.id ℝ ℂ‖₊⁻¹; rw [hnorm_id, inv_one]; norm_num
  let e : OpenPartialHomeomorph ℂ ℂ := ApproximatesLinearOn.toOpenPartialHomeomorph
    Φ (Metric.ball 0 ρ) happrox (Or.inr hN_lt) isOpen_ball
  have hinv : ∀ z ∈ Φ '' Metric.ball 0 ρ,
      ∃ (B : ℂ →L[ℝ] ℂ), fderiv ℝ e.symm z = B ∧ DifferentiableAt ℝ e.symm z ∧
        (fderiv ℝ Φ (e.symm z)).comp B = ContinuousLinearMap.id ℝ ℂ ∧
        B.comp (fderiv ℝ Φ (e.symm z)) = ContinuousLinearMap.id ℝ ℂ ∧ ‖B‖ ≤ 2 := fun z hz ↦ by
    set A := fderiv ℝ Φ (e.symm z)
    have hA_near : ‖(1 : ℂ →L[ℝ] ℂ) - A‖ ≤ 1 / 2 := by
      rw [show (1 : ℂ →L[ℝ] ℂ) - A = -(A - (1 : ℂ →L[ℝ] ℂ)) by abel, norm_neg]
      exact hf_bound (e.symm z) (e.map_target hz)
    set u := Units.oneSub ((1 : ℂ →L[ℝ] ℂ) - A) (lt_of_le_of_lt hA_near (by norm_num))
    set B : ℂ →L[ℝ] ℂ := ((u⁻¹ : (ℂ →L[ℝ] ℂ)ˣ) : ℂ →L[ℝ] ℂ)
    have hu_val : ((u : (ℂ →L[ℝ] ℂ)ˣ) : ℂ →L[ℝ] ℂ) = A := sub_sub_cancel 1 A
    have hBA : B * A = 1 := hu_val ▸ u.inv_mul
    have hAB : A * B = 1 := hu_val ▸ u.mul_inv
    let E : ℂ ≃L[ℝ] ℂ :=
      { toFun := A, invFun := B, map_add' := A.map_add, map_smul' := A.map_smul,
        left_inv := fun v ↦ congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hBA,
        right_inv := fun v ↦ congrArg (fun L : ℂ →L[ℝ] ℂ ↦ L v) hAB,
        continuous_toFun := A.continuous, continuous_invFun := B.continuous }
    have hfd := e.hasFDerivAt_symm (f' := E) hz ((hdiffΦ (e.symm z)).hasFDerivAt)
    have hBnorm : ‖B‖ ≤ 2 := by
      have hB_le : ‖B‖ ≤ 1 + ‖B‖ * (1 / 2) := by
        conv_lhs => rw [show B = (1 : ℂ →L[ℝ] ℂ) + B * ((1 : ℂ →L[ℝ] ℂ) - A) by
          rw [mul_sub, mul_one, hBA]; abel]
        calc ‖(1 : ℂ →L[ℝ] ℂ) + B * (1 - A)‖ ≤ 1 + ‖B‖ * ‖(1 : ℂ →L[ℝ] ℂ) - A‖ :=
              (norm_add_le _ _).trans (add_le_add ContinuousLinearMap.norm_id_le (norm_mul_le _ _))
          _ ≤ 1 + ‖B‖ * (1 / 2) := by gcongr
      linarith
    exact ⟨B, hfd.fderiv, hfd.differentiableAt, hAB, hBA, hBnorm⟩
  refine ⟨e.symm, hρ_pos, hρ1, e.open_target, happrox.injOn (Or.inr hN_lt), ?_,
    fun w hw ↦ e.left_inv hw, fun z hz ↦ e.right_inv hz, e.continuousOn_invFun, ?_, ?_, ?_, ?_⟩
  · have hsub := ApproximatesLinearOn.closedBall_subset_target (f := Φ)
      (f' := ContinuousLinearEquiv.refl ℝ ℂ) (s := Metric.ball 0 ρ) happrox (Or.inr hN_lt)
      isOpen_ball (b := (0 : ℂ)) (ε := ρ / 2) (by linarith)
      (Metric.closedBall_subset_ball (by linarith))
    have hcoe_id : (‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ : ℝ) = 1 := by
      simp [hnorm_id]
    have hrad : ρ / 4 = ((‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ : ℝ)⁻¹ -
        ((1 / 2 : ℝ≥0) : ℝ)) * (ρ / 2) := by rw [hcoe_id]; norm_num; ring
    have hΦ0 : Φ 0 = 0 := by simp [Φ, nfConjugacy_def]
    rw [hΦ0] at hsub; exact hrad ▸ hsub
  · intro w₁ hw₁ w₂ hw₂
    have h1 := happrox w₁ hw₁ w₂ hw₂
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h1
    have htri1 := norm_sub_norm_le (w₁ - w₂) (Φ w₁ - Φ w₂); rw [norm_sub_rev (w₁ - w₂)] at htri1
    have htri2 : ‖Φ w₁ - Φ w₂‖ ≤ ‖w₁ - w₂‖ + ‖Φ w₁ - Φ w₂ - (w₁ - w₂)‖ := by
      simpa using norm_add_le (w₁ - w₂) (Φ w₁ - Φ w₂ - (w₁ - w₂))
    exact ⟨by linarith, by linarith⟩
  · intro z₁ hz₁ z₂ hz₂
    have h1 := happrox (e.symm z₁) (e.map_target hz₁) (e.symm z₂) (e.map_target hz₂)
    simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.refl_apply,
      NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat] at h1
    change ‖Φ (e.symm z₁) - Φ (e.symm z₂) - (e.symm z₁ - e.symm z₂)‖ ≤ _ at h1
    rw [show Φ (e.symm z₁) = z₁ from e.right_inv hz₁,
      show Φ (e.symm z₂) = z₂ from e.right_inv hz₂] at h1
    have htri := norm_sub_norm_le (e.symm z₁ - e.symm z₂) (z₁ - z₂)
    rw [norm_sub_rev (e.symm z₁ - e.symm z₂)] at htri; linarith
  · intro z hz; obtain ⟨B, hfd, hda, _, _, hBnorm⟩ := hinv z hz; exact ⟨hda, hfd.symm ▸ hBnorm⟩
  · intro z₁ hz₁ z₂ hz₂
    obtain ⟨B₁, hf₁, _, _, hBA₁, _⟩ := hinv z₁ hz₁; obtain ⟨B₂, hf₂, _, hAB₂, _, _⟩ := hinv z₂ hz₂
    have hball : ∀ z ∈ Φ '' Metric.ball 0 ρ, ‖e.symm z‖ ≤ 1 := fun z hz ↦ by
      have hm := e.map_target hz
      rw [ApproximatesLinearOn.toOpenPartialHomeomorph_source, Metric.mem_ball,
        dist_zero_right] at hm; exact hm.le.trans hρ1
    rw [hf₁, hf₂, show B₁ - B₂ = B₁ * (fderiv ℝ Φ (e.symm z₂) - fderiv ℝ Φ (e.symm z₁)) * B₂ by
      rw [mul_sub, sub_mul, mul_assoc B₁ (fderiv ℝ Φ (e.symm z₂)) B₂,
        show fderiv ℝ Φ (e.symm z₂) * B₂ = 1 from hAB₂, mul_one,
        show B₁ * fderiv ℝ Φ (e.symm z₁) = 1 from hBA₁, one_mul]]
    have hflip := nfConjugacy_fderiv_lipschitzOn h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃
      hH hh20 hh11 hh02 hh30 hh12 hh03 (hball z₂ hz₂) (hball z₁ hz₁)
    calc ‖B₁ * (fderiv ℝ Φ (e.symm z₂) - fderiv ℝ Φ (e.symm z₁)) * B₂‖
        ≤ ‖B₁‖ * ‖fderiv ℝ Φ (e.symm z₂) - fderiv ℝ Φ (e.symm z₁)‖ * ‖B₂‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 2 * (24 * H * ‖e.symm z₂ - e.symm z₁‖) * 2 := by gcongr
      _ = 96 * H * ‖e.symm z₁ - e.symm z₂‖ := by rw [norm_sub_rev]; ring

private lemma complexCubicPoly_fderiv_lip_and_norm
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) {z₁ z₂ : ℂ} (hz₁ : ‖z₁‖ ≤ 1) (hz₂ : ‖z₂‖ ≤ 1) :
    let M_g := ‖g₂₀‖ + ‖g₁₁‖ + ‖g₀₂‖ + ‖g₃₀‖ + ‖g₂₁‖ + ‖g₁₂‖ + ‖g₀₃‖
    ‖fderiv ℝ (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) z₁ -
      fderiv ℝ (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) z₂‖ ≤
      30 * M_g * ‖z₁ - z₂‖ ∧
    ‖fderiv ℝ (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) z₁‖ ≤ ‖lam‖ + 30 * M_g := by
  dsimp only; set M_g := ‖g₂₀‖ + ‖g₁₁‖ + ‖g₀₂‖ + ‖g₃₀‖ + ‖g₂₁‖ + ‖g₁₂‖ + ‖g₀₃‖
  have hMg0 : 0 ≤ M_g := by dsimp [M_g]; positivity
  let idL : ℂ →L[ℝ] ℂ := ContinuousLinearMap.id ℝ ℂ
  have hidL : ‖idL‖ ≤ 1 := ContinuousLinearMap.norm_id_le
  have hconjL : ‖conjCLM‖ ≤ 1 := conj_opNorm_le
  have hP_eq : complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ =
      fun w ↦ lam * idL w +
        (g₂₀ * (idL w * idL w) + g₁₁ * (idL w * conjCLM w) + g₀₂ * (conjCLM w * conjCLM w) +
         g₃₀ * (idL w * idL w * idL w) + g₂₁ * (idL w * idL w * conjCLM w) +
         g₁₂ * (idL w * conjCLM w * conjCLM w)) + g₀₃ * (conjCLM w * conjCLM w * conjCLM w) := by
    ext w; simp [complexCubicPoly_def, idL, conjCLM]; ring
  have hdiff_tail (w₁' w₂' : ℂ) (hw₁' : ‖w₁'‖ ≤ 1) (hw₂' : ‖w₂'‖ ≤ 1) :
      ‖fderiv ℝ (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) w₁' -
        fderiv ℝ (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) w₂'‖ ≤
        30 * M_g * ‖w₁' - w₂'‖ := by
    have hadd (u₁ u₂ : ℂ → ℂ) (hu₁ : Differentiable ℝ u₁) (hu₂ : Differentiable ℝ u₂) :
        fderiv ℝ (fun w ↦ u₁ w + u₂ w) w₁' - fderiv ℝ (fun w ↦ u₁ w + u₂ w) w₂' =
          (fderiv ℝ u₁ w₁' - fderiv ℝ u₁ w₂') + (fderiv ℝ u₂ w₁' - fderiv ℝ u₂ w₂') := by
      rw [fderiv_fun_add (hu₁ w₁') (hu₂ w₁'), fderiv_fun_add (hu₁ w₂') (hu₂ w₂')]; abel
    have hlin : fderiv ℝ (fun w ↦ lam * idL w) w₁' - fderiv ℝ (fun w ↦ lam * idL w) w₂' = 0 := by
      rw [((idL.differentiable w₁').hasFDerivAt.const_mul lam).fderiv,
        ((idL.differentiable w₂').hasFDerivAt.const_mul lam).fderiv, idL.fderiv, idL.fderiv,
        sub_self]
    rw [hP_eq, hadd _ _ (by fun_prop) (by fun_prop), hadd _ _ (by fun_prop) (by fun_prop),
      hlin, zero_add]
    have h6 := fderiv_sub_add6
      (f₁ := fun w ↦ g₂₀ * (idL w * idL w)) (f₂ := fun w ↦ g₁₁ * (idL w * conjCLM w))
      (f₃ := fun w ↦ g₀₂ * (conjCLM w * conjCLM w))
      (f₄ := fun w ↦ g₃₀ * (idL w * idL w * idL w))
      (f₅ := fun w ↦ g₂₁ * (idL w * idL w * conjCLM w))
      (f₆ := fun w ↦ g₁₂ * (idL w * conjCLM w * conjCLM w))
      (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) w₁' w₂'
    have hg_le : ‖g₂₀‖ ≤ M_g ∧ ‖g₁₁‖ ≤ M_g ∧ ‖g₀₂‖ ≤ M_g ∧
        ‖g₃₀‖ ≤ M_g ∧ ‖g₂₁‖ ≤ M_g ∧ ‖g₁₂‖ ≤ M_g ∧ ‖g₀₃‖ ≤ M_g := by
      dsimp [M_g]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
        linarith [norm_nonneg g₂₀, norm_nonneg g₁₁, norm_nonneg g₀₂,
          norm_nonneg g₃₀, norm_nonneg g₂₁, norm_nonneg g₁₂, norm_nonneg g₀₃]
    have h20 := fderiv_smul_clm_mul₂_lip hMg0 g₂₀ hg_le.1 idL idL hidL hidL w₁' w₂'
    have h11 := fderiv_smul_clm_mul₂_lip hMg0 g₁₁ hg_le.2.1 idL conjCLM hidL hconjL w₁' w₂'
    have h02 := fderiv_smul_clm_mul₂_lip hMg0 g₀₂ hg_le.2.2.1 conjCLM conjCLM hconjL hconjL w₁' w₂'
    have h30 := fderiv_smul_clm_mul₃_lip hMg0 g₃₀ hg_le.2.2.2.1 idL idL idL hidL hidL hidL hw₁' hw₂'
    have h21 := fderiv_smul_clm_mul₃_lip hMg0 g₂₁ hg_le.2.2.2.2.1 idL idL conjCLM
      hidL hidL hconjL hw₁' hw₂'
    have h12 := fderiv_smul_clm_mul₃_lip hMg0 g₁₂ hg_le.2.2.2.2.2.1 idL conjCLM conjCLM
      hidL hconjL hconjL hw₁' hw₂'
    have h03 := fderiv_smul_clm_mul₃_lip hMg0 g₀₃ hg_le.2.2.2.2.2.2 conjCLM conjCLM conjCLM
      hconjL hconjL hconjL hw₁' hw₂'
    exact (norm_add_le _ _).trans (by linarith [norm_nonneg (w₁' - w₂')])
  refine ⟨hdiff_tail z₁ z₂ hz₁ hz₂, ?_⟩
  have h0 : fderiv ℝ (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) 0 = lam • idL := by
    rw [hP_eq, fderiv_fun_add (by fun_prop) (by fun_prop),
      fderiv_fun_add (by fun_prop) (by fun_prop),
      ((idL.differentiable 0).hasFDerivAt.const_mul lam).fderiv, idL.fderiv]
    repeat rw [fderiv_fun_add (by fun_prop) (by fun_prop)]
    rw [fderiv_clm_mul₂_zero, fderiv_clm_mul₂_zero, fderiv_clm_mul₂_zero,
      fderiv_clm_mul₃_zero, fderiv_clm_mul₃_zero, fderiv_clm_mul₃_zero, fderiv_clm_mul₃_zero]
    simp [idL]
  have hdiff0 := hdiff_tail z₁ 0 hz₁ (by simp); rw [h0, sub_zero] at hdiff0
  have hlam0 : ‖lam • idL‖ ≤ ‖lam‖ :=
    (norm_smul_le lam idL).trans (mul_le_of_le_one_right (norm_nonneg lam) hidL)
  calc ‖fderiv ℝ (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) z₁‖
      ≤ ‖fderiv ℝ (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) z₁ - lam • idL‖ +
          ‖lam • idL‖ := by
        simpa using norm_add_le
          (fderiv ℝ (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) z₁ - lam • idL) (lam • idL)
    _ ≤ 30 * M_g * 1 + ‖lam‖ := add_le_add (hdiff0.trans (by gcongr)) hlam0
    _ = ‖lam‖ + 30 * M_g := by ring

/-- Explicit conjugacy ball radius $r_1 > 0$ for `exists_normalForm_conjugacy_estimates`. -/
@[expose] public noncomputable def nfConjugacyRadius
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (r₀ C_G : ℝ) : ℝ :=
  let h₂₀ := nfH20 lam g₂₀; let h₁₁ := nfH11 lam g₁₁; let h₀₂ := nfH02 lam g₀₂
  let h₃₀ := nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀; let h₁₂ := nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂
  let h₀₃ := nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃; let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
  let H := 1 + ‖h₂₀‖ + ‖h₁₁‖ + ‖h₀₂‖ + ‖h₃₀‖ + ‖h₁₂‖ + ‖h₀₃‖
  let ρ := min (1 : ℝ) (1 / (48 * H + 2))
  let B := nfResidualBound lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁
  let K_N := ‖lam‖ + ‖c₂₁‖
  let M_N := K_N + B + (81 / 16 : ℝ) * C_G
  min (ρ / 2) (min (r₀ / 2) (min (ρ / (8 * (K_N + 1))) (ρ / (8 * (M_N + 1)))))

/-- Definitional expansion of `Dynamics.nfConjugacyRadius`. -/
public theorem nfConjugacyRadius_def
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (r₀ C_G : ℝ) :
    nfConjugacyRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G =
      let h₂₀ := nfH20 lam g₂₀; let h₁₁ := nfH11 lam g₁₁; let h₀₂ := nfH02 lam g₀₂
      let h₃₀ := nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀; let h₁₂ := nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂
      let h₀₃ := nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃; let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
      let H := 1 + ‖h₂₀‖ + ‖h₁₁‖ + ‖h₀₂‖ + ‖h₃₀‖ + ‖h₁₂‖ + ‖h₀₃‖
      let ρ := min (1 : ℝ) (1 / (48 * H + 2))
      let B := nfResidualBound lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁
      let K_N := ‖lam‖ + ‖c₂₁‖
      let M_N := K_N + B + (81 / 16 : ℝ) * C_G
      min (ρ / 2) (min (r₀ / 2) (min (ρ / (8 * (K_N + 1))) (ρ / (8 * (M_N + 1))))) := rfl

/-- Explicit quartic/cubic remainder constant $C_4 \ge 0$ for
`exists_normalForm_conjugacy_estimates`. -/
@[expose] public noncomputable def nfConjugacyConst
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (C_G : ℝ) : ℝ :=
  let h₂₀ := nfH20 lam g₂₀; let h₁₁ := nfH11 lam g₁₁; let h₀₂ := nfH02 lam g₀₂
  let h₃₀ := nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀; let h₁₂ := nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂
  let h₀₃ := nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃; let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
  let H := 1 + ‖h₂₀‖ + ‖h₁₁‖ + ‖h₀₂‖ + ‖h₃₀‖ + ‖h₁₂‖ + ‖h₀₃‖
  let B := nfResidualBound lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁
  let L_P := ‖lam‖ + 30 * (‖g₂₀‖ + ‖g₁₁‖ + ‖g₀₂‖ + ‖g₃₀‖ + ‖g₂₁‖ + ‖g₁₂‖ + ‖g₀₃‖)
  2 * B + (81 / 8 : ℝ) * C_G + 384 * H * (B + (81 / 16 : ℝ) * C_G) * (C_G + L_P)

/-- Definitional expansion of `Dynamics.nfConjugacyConst`. -/
public theorem nfConjugacyConst_def
    (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ) (C_G : ℝ) :
    nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G =
      let h₂₀ := nfH20 lam g₂₀; let h₁₁ := nfH11 lam g₁₁; let h₀₂ := nfH02 lam g₀₂
      let h₃₀ := nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀; let h₁₂ := nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂
      let h₀₃ := nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃; let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
      let H := 1 + ‖h₂₀‖ + ‖h₁₁‖ + ‖h₀₂‖ + ‖h₃₀‖ + ‖h₁₂‖ + ‖h₀₃‖
      let B := nfResidualBound lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁
      let L_P := ‖lam‖ + 30 * (‖g₂₀‖ + ‖g₁₁‖ + ‖g₀₂‖ + ‖g₃₀‖ + ‖g₂₁‖ + ‖g₁₂‖ + ‖g₀₃‖)
      2 * B + (81 / 8 : ℝ) * C_G + 384 * H * (B + (81 / 16 : ℝ) * C_G) * (C_G + L_P) := rfl

private lemma exists_normalForm_conjugacy_fderiv_bound
    {Φ G P N Ψ : ℂ → ℂ} {ρ r₀ C_G B H L_P C₄ : ℝ}
    (hρH : ρ ≤ 1 / (48 * H + 2)) (hC_G : 0 ≤ C_G) (hB0 : 0 ≤ B) (hH0 : 0 ≤ H) (hLP0 : 0 ≤ L_P)
    (hC4_ge : 192 * H * (B + (81 / 16 : ℝ) * C_G) * ((3 / 2 : ℝ) * (C_G + L_P)) +
      (2 * B + (81 / 8 : ℝ) * C_G) ≤ C₄)
    (hΦ_diff : Differentiable ℝ Φ) (hN_diff : Differentiable ℝ N) (hP_diff : Differentiable ℝ P)
    (hΦ_lip : ∀ w₁ : ℂ, ‖w₁‖ ≤ 1 → ∀ w₂ : ℂ, ‖w₂‖ ≤ 1 →
      ‖fderiv ℝ Φ w₁ - fderiv ℝ Φ w₂‖ ≤ 24 * H * ‖w₁ - w₂‖)
    (hΦ_fd0 : fderiv ℝ Φ 0 = ContinuousLinearMap.id ℝ ℂ)
    (hP_fd : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖fderiv ℝ P z‖ ≤ L_P)
    (hΨΦ : ∀ w ∈ Metric.ball (0 : ℂ) ρ, Ψ (Φ w) = w)
    (hΨ_diff : ∀ z ∈ Φ '' Metric.ball 0 ρ, DifferentiableAt ℝ Ψ z ∧ ‖fderiv ℝ Ψ z‖ ≤ 2)
    (hΨ_fdlip : ∀ z₁ ∈ Φ '' Metric.ball 0 ρ, ∀ z₂ ∈ Φ '' Metric.ball 0 ρ,
      ‖fderiv ℝ Ψ z₁ - fderiv ℝ Ψ z₂‖ ≤ 96 * H * ‖Ψ z₁ - Ψ z₂‖)
    (hG_diff : ∀ z ∈ Metric.ball (0 : ℂ) r₀, DifferentiableAt ℝ G z)
    (hG_rem2 : ∀ z ∈ Metric.ball (0 : ℂ) r₀, ‖fderiv ℝ G z - fderiv ℝ P z‖ ≤ C_G * ‖z‖ ^ 3)
    (hRes2 : ∀ w : ℂ, ‖w‖ ≤ 1 → ‖fderiv ℝ (fun u ↦ Φ (N u) - P (Φ u)) w‖ ≤ B * ‖w‖ ^ 3)
    {w : ℂ} (hw_rho : w ∈ Metric.ball (0 : ℂ) ρ) (hw1 : ‖w‖ ≤ 1)
    (hΦ_le : ‖Φ w‖ ≤ (3 / 2 : ℝ) * ‖w‖) (hΦ_r0 : Φ w ∈ Metric.ball (0 : ℂ) r₀)
    (hΦ_1 : Φ w ∈ Metric.ball (0 : ℂ) 1) (hN_rho : N w ∈ Metric.ball (0 : ℂ) ρ)
    (hG_img : G (Φ w) ∈ Φ '' Metric.ball 0 ρ) (hΦN_img : Φ (N w) ∈ Φ '' Metric.ball 0 ρ)
    (hval_tot : ‖Ψ (G (Φ w)) - N w‖ ≤ (2 * B + (81 / 8 : ℝ) * C_G) * ‖w‖ ^ 4) :
    ‖fderiv ℝ (fun u ↦ Ψ (G (Φ u)) - N u) w‖ ≤ C₄ * ‖w‖ ^ 3 := by
  have hΨΦN_eq : (fun u ↦ Ψ (Φ (N u))) =ᶠ[𝓝 w] N := by
    filter_upwards [(isOpen_ball.preimage hN_diff.continuous).mem_nhds hN_rho] with u hu
    exact hΨΦ (N u) hu
  have hdiff_GF : DifferentiableAt ℝ (fun u ↦ G (Φ u)) w := (hG_diff (Φ w) hΦ_r0).comp w (hΦ_diff w)
  have hdiff_PF : DifferentiableAt ℝ (fun u ↦ P (Φ u)) w := (hP_diff (Φ w)).comp w (hΦ_diff w)
  have hdiff_ΦN : DifferentiableAt ℝ (fun u ↦ Φ (N u)) w := (hΦ_diff (N w)).comp w (hN_diff w)
  have hfd_sub : fderiv ℝ (fun u ↦ Ψ (G (Φ u)) - N u) w =
      (fderiv ℝ Ψ (G (Φ w)) - fderiv ℝ Ψ (Φ (N w))).comp (fderiv ℝ (fun u ↦ G (Φ u)) w) +
        (fderiv ℝ Ψ (Φ (N w))).comp
          ((fderiv ℝ (fun u ↦ G (Φ u)) w - fderiv ℝ (fun u ↦ P (Φ u)) w) -
            (fderiv ℝ (fun u ↦ Φ (N u)) w - fderiv ℝ (fun u ↦ P (Φ u)) w)) := by
    have hd1 : DifferentiableAt ℝ (fun u ↦ Ψ (G (Φ u))) w := (hΨ_diff _ hG_img).1.comp w hdiff_GF
    have hfd_N : fderiv ℝ N w = (fderiv ℝ Ψ (Φ (N w))).comp (fderiv ℝ (fun u ↦ Φ (N u)) w) := by
      rw [← hΨΦN_eq.fderiv_eq]
      exact ((hΨ_diff _ hΦN_img).1.hasFDerivAt.comp w hdiff_ΦN.hasFDerivAt).fderiv
    have hfd_G : fderiv ℝ (fun u ↦ Ψ (G (Φ u))) w =
        (fderiv ℝ Ψ (G (Φ w))).comp (fderiv ℝ (fun u ↦ G (Φ u)) w) :=
      ((hΨ_diff _ hG_img).1.hasFDerivAt.comp w hdiff_GF.hasFDerivAt).fderiv
    rw [fderiv_fun_sub hd1 (hN_diff w), hfd_G, hfd_N]; ext v; simp
  have hΦ_df : ‖fderiv ℝ Φ w‖ ≤ 3 / 2 := by
    have hb := hΦ_lip w hw1 0 (by simp); rw [hΦ_fd0, sub_zero] at hb
    have hwρ' : ‖w‖ ≤ ρ := (by simpa [Metric.mem_ball, dist_zero_right] using hw_rho : ‖w‖ < ρ).le
    have h24 : 24 * H * ‖w‖ ≤ 1 / 2 := by
      calc 24 * H * ‖w‖ ≤ 24 * H * (1 / (48 * H + 2)) :=
            mul_le_mul_of_nonneg_left (hwρ'.trans hρH) (by linarith)
        _ ≤ 1 / 2 := by rw [mul_one_div, div_le_iff₀ (by linarith)]; linarith
    calc ‖fderiv ℝ Φ w‖ ≤ ‖fderiv ℝ Φ w - ContinuousLinearMap.id ℝ ℂ‖ +
          ‖ContinuousLinearMap.id ℝ ℂ‖ := by
            simpa using norm_add_le (fderiv ℝ Φ w - ContinuousLinearMap.id ℝ ℂ)
              (ContinuousLinearMap.id ℝ ℂ)
      _ ≤ 1 / 2 + 1 := add_le_add (hb.trans h24) ContinuousLinearMap.norm_id_le
      _ = 3 / 2 := by norm_num
  have hΦ_1_norm : ‖Φ w‖ ≤ 1 :=
    (by simpa [Metric.mem_ball, dist_zero_right] using hΦ_1 : ‖Φ w‖ < 1).le
  have hGF_df : ‖fderiv ℝ (fun u ↦ G (Φ u)) w‖ ≤ (3 / 2 : ℝ) * (C_G + L_P) := by
    have hc := ((hG_diff (Φ w) hΦ_r0).hasFDerivAt.comp w (hΦ_diff w).hasFDerivAt).fderiv
    change ‖fderiv ℝ (G ∘ Φ) w‖ ≤ _; rw [hc]
    have hG_df : ‖fderiv ℝ G (Φ w)‖ ≤ C_G + L_P := by
      calc ‖fderiv ℝ G (Φ w)‖ ≤ ‖fderiv ℝ G (Φ w) - fderiv ℝ P (Φ w)‖ + ‖fderiv ℝ P (Φ w)‖ := by
            simpa using norm_add_le (fderiv ℝ G (Φ w) - fderiv ℝ P (Φ w)) (fderiv ℝ P (Φ w))
        _ ≤ C_G * 1 + L_P := add_le_add ((hG_rem2 (Φ w) hΦ_r0).trans
            (mul_le_mul_of_nonneg_left (pow_le_one₀ (norm_nonneg _) hΦ_1_norm) hC_G)) (hP_fd _ hΦ_1)
        _ = C_G + L_P := by ring
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul hG_df hΦ_df (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _))
  have hGF_PF : ‖fderiv ℝ (fun u ↦ G (Φ u)) w - fderiv ℝ (fun u ↦ P (Φ u)) w‖ ≤
      (81 / 16 : ℝ) * C_G * ‖w‖ ^ 3 := by
    have h1 := ((hG_diff (Φ w) hΦ_r0).hasFDerivAt.comp w (hΦ_diff w).hasFDerivAt).fderiv
    have h2 := ((hP_diff (Φ w)).hasFDerivAt.comp w (hΦ_diff w).hasFDerivAt).fderiv
    change ‖fderiv ℝ (G ∘ Φ) w - fderiv ℝ (P ∘ Φ) w‖ ≤ _
    rw [h1, h2, ← ContinuousLinearMap.sub_comp]
    have hp3 : C_G * ‖Φ w‖ ^ 3 ≤ C_G * ((3 / 2 : ℝ) * ‖w‖) ^ 3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΦ_le 3) hC_G
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      ((mul_le_mul ((hG_rem2 (Φ w) hΦ_r0).trans hp3) hΦ_df (norm_nonneg _) (by positivity)).trans_eq
        (by ring))
  have hΦN_PF : ‖fderiv ℝ (fun u ↦ Φ (N u)) w - fderiv ℝ (fun u ↦ P (Φ u)) w‖ ≤ B * ‖w‖ ^ 3 := by
    rw [← fderiv_fun_sub hdiff_ΦN hdiff_PF]; exact hRes2 w hw1
  have hΨ_lip_fd : ‖fderiv ℝ Ψ (G (Φ w)) - fderiv ℝ Ψ (Φ (N w))‖ ≤
      192 * H * (B + (81 / 16 : ℝ) * C_G) * ‖w‖ ^ 4 := by
    have h2 : ‖Ψ (G (Φ w)) - Ψ (Φ (N w))‖ ≤ 2 * (B + (81 / 16 : ℝ) * C_G) * ‖w‖ ^ 4 := by
      rw [hΨΦ (N w) hN_rho]; exact hval_tot.trans_eq (by ring)
    exact (hΨ_fdlip (G (Φ w)) hG_img (Φ (N w)) hΦN_img).trans
      ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
  have hpow43 : ‖w‖ ^ 4 ≤ ‖w‖ ^ 3 := by
    calc ‖w‖ ^ 4 = ‖w‖ ^ 3 * ‖w‖ := by ring
      _ ≤ ‖w‖ ^ 3 * 1 := mul_le_mul_of_nonneg_left hw1 (pow_nonneg (norm_nonneg w) 3)
      _ = ‖w‖ ^ 3 := mul_one _
  have hterm1 : ‖(fderiv ℝ Ψ (G (Φ w)) - fderiv ℝ Ψ (Φ (N w))).comp
      (fderiv ℝ (fun u ↦ G (Φ u)) w)‖ ≤
      192 * H * (B + (81 / 16 : ℝ) * C_G) * ((3 / 2 : ℝ) * (C_G + L_P)) * ‖w‖ ^ 3 := by
    refine (ContinuousLinearMap.opNorm_comp_le _ _).trans ?_
    calc _ ≤ (192 * H * (B + (81 / 16 : ℝ) * C_G) * ‖w‖ ^ 4) * ((3 / 2 : ℝ) * (C_G + L_P)) :=
          mul_le_mul hΨ_lip_fd hGF_df (norm_nonneg _) (by positivity)
      _ ≤ (192 * H * (B + (81 / 16 : ℝ) * C_G) * ‖w‖ ^ 3) * ((3 / 2 : ℝ) * (C_G + L_P)) := by gcongr
      _ = _ := by ring
  have hterm2 : ‖(fderiv ℝ Ψ (Φ (N w))).comp
      ((fderiv ℝ (fun u ↦ G (Φ u)) w - fderiv ℝ (fun u ↦ P (Φ u)) w) -
        (fderiv ℝ (fun u ↦ Φ (N u)) w - fderiv ℝ (fun u ↦ P (Φ u)) w))‖ ≤
      (2 * B + (81 / 8 : ℝ) * C_G) * ‖w‖ ^ 3 :=
    (ContinuousLinearMap.opNorm_comp_le _ _).trans ((mul_le_mul (hΨ_diff _ hΦN_img).2
      ((norm_sub_le _ _).trans (add_le_add hGF_PF hΦN_PF)) (norm_nonneg _) (by norm_num)).trans_eq
      (by ring))
  rw [hfd_sub]
  exact ((norm_add_le _ _).trans (add_le_add hterm1 hterm2)).trans ((le_of_eq (by ring)).trans
    (mul_le_mul_of_nonneg_right hC4_ge (pow_nonneg (norm_nonneg w) 3)))

/-- **Conjugated Cubic Normal Form with Quantitative $O(\|w\|^4)$ Value and $O(\|w\|^3)$ Derivative
Estimates**: given a non-resonant multiplier $\lambda$ and a map $G$ whose cubic Taylor expansion
$P$ has $O(\|z\|^4)$ value and $O(\|z\|^3)$ derivative remainder on $B(0, r_0)$, the locally
conjugated map $\widetilde{G} \coloneqq \Psi \circ G \circ \Phi$ equals $N + \widetilde{R}_4$
on a ball $B(0, r_1)$ with both $\|\widetilde{R}_4(w)\| \le C_4 \|w\|^4$ and
$\|D\widetilde{R}_4(w)\| \le C_4 \|w\|^3$. -/
public theorem exists_normalForm_conjugacy_estimates
    {lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ} (hres : IsNonresonantNormalForm lam)
    {G : ℂ → ℂ} {r₀ C_G : ℝ} (hr₀ : 0 < r₀) (hC_G : 0 ≤ C_G)
    (hG_diff : ∀ z ∈ Metric.ball (0 : ℂ) r₀, DifferentiableAt ℝ G z)
    (hG_rem : ∀ z ∈ Metric.ball (0 : ℂ) r₀,
      let P := complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
      ‖G z - P z‖ ≤ C_G * ‖z‖ ^ 4 ∧ ‖fderiv ℝ G z - fderiv ℝ P z‖ ≤ C_G * ‖z‖ ^ 3) :
    let h₂₀ := nfH20 lam g₂₀; let h₁₁ := nfH11 lam g₁₁; let h₀₂ := nfH02 lam g₀₂
    let h₃₀ := nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀; let h₁₂ := nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂
    let h₀₃ := nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃; let c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
    let Φ := nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃
    let N := nfNormalForm lam c₂₁
    let r₁ := nfConjugacyRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G
    let C₄ := nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
    ∃ Ψ : ℂ → ℂ, 0 < r₁ ∧ 0 ≤ C₄ ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r₁, Ψ (Φ w) = w) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r₁, Φ (Ψ (G (Φ w))) = G (Φ w)) ∧
      (∀ w ∈ Metric.ball (0 : ℂ) r₁, DifferentiableAt ℝ (fun u ↦ Ψ (G (Φ u))) w) ∧
      ∀ w ∈ Metric.ball (0 : ℂ) r₁,
        ‖Ψ (G (Φ w)) - N w‖ ≤ C₄ * ‖w‖ ^ 4 ∧
        ‖fderiv ℝ (fun u ↦ Ψ (G (Φ u)) - N u) w‖ ≤ C₄ * ‖w‖ ^ 3 := by
  dsimp only
  set h₂₀ := nfH20 lam g₂₀; set h₁₁ := nfH11 lam g₁₁; set h₀₂ := nfH02 lam g₀₂
  set h₃₀ := nfH30 lam g₂₀ g₁₁ g₀₂ g₃₀; set h₁₂ := nfH12 lam g₂₀ g₁₁ g₀₂ g₁₂
  set h₀₃ := nfH03 lam g₂₀ g₁₁ g₀₂ g₀₃; set c₂₁ := nfC21 lam g₂₀ g₁₁ g₀₂ g₂₁
  set Φ := nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃
  set P := complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
  set N := nfNormalForm lam c₂₁
  set H := 1 + ‖h₂₀‖ + ‖h₁₁‖ + ‖h₀₂‖ + ‖h₃₀‖ + ‖h₁₂‖ + ‖h₀₃‖
  have hH0 : 0 ≤ H := by dsimp [H]; positivity
  have hHb : ‖h₂₀‖ ≤ H ∧ ‖h₁₁‖ ≤ H ∧ ‖h₀₂‖ ≤ H ∧ ‖h₃₀‖ ≤ H ∧ ‖h₁₂‖ ≤ H ∧ ‖h₀₃‖ ≤ H := by
    dsimp [H]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      linarith [norm_nonneg h₂₀, norm_nonneg h₁₁, norm_nonneg h₀₂,
        norm_nonneg h₃₀, norm_nonneg h₁₂, norm_nonneg h₀₃]
  obtain ⟨Ψ, hρ_pos, hρ1, _, _, hcb_sub, hΨΦ, hΦΨ, _, hΦ_bilip, hΨ_lip, hΨ_diff, hΨ_fdlip⟩ :=
    nfConjugacy_localInverse_estimates h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ hH0
      hHb.1 hHb.2.1 hHb.2.2.1 hHb.2.2.2.1 hHb.2.2.2.2.1 hHb.2.2.2.2.2
  set ρ := min (1 : ℝ) (1 / (48 * H + 2))
  obtain ⟨_, hRes_O4⟩ := nfConjugacy_residual_O4 (g₂₀ := g₂₀) (g₁₁ := g₁₁) (g₀₂ := g₀₂)
    (g₃₀ := g₃₀) (g₂₁ := g₂₁) (g₁₂ := g₁₂) (g₀₃ := g₀₃) hres
  set B := nfResidualBound lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ c₂₁
  have hB0 : 0 ≤ B := nfResidualBound_nonneg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
  set K_N := ‖lam‖ + ‖c₂₁‖
  set L_P := ‖lam‖ + 30 * (‖g₂₀‖ + ‖g₁₁‖ + ‖g₀₂‖ + ‖g₃₀‖ + ‖g₂₁‖ + ‖g₁₂‖ + ‖g₀₃‖)
  have hKN0 : 0 ≤ K_N := by dsimp [K_N]; positivity
  have hLP0 : 0 ≤ L_P := by dsimp [L_P]; positivity
  set M_N := K_N + B + (81 / 16 : ℝ) * C_G
  set r₁ := nfConjugacyRadius lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ r₀ C_G
  set C₄ := nfConjugacyConst lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ C_G
  have hr₁_eq : r₁ =
      min (ρ / 2) (min (r₀ / 2) (min (ρ / (8 * (K_N + 1))) (ρ / (8 * (M_N + 1))))) := rfl
  have hr₁_pos : 0 < r₁ := by
    rw [hr₁_eq]; exact lt_min (by linarith) (lt_min (by linarith)
      (lt_min (div_pos hρ_pos (by linarith)) (div_pos hρ_pos (by positivity))))
  have hr₁_rho2 : r₁ ≤ ρ / 2 := by rw [hr₁_eq]; exact min_le_left _ _
  have hr₁_rho : r₁ ≤ ρ := hr₁_rho2.trans (by linarith); have hr₁_one : r₁ ≤ 1 := hr₁_rho.trans hρ1
  have hr₁_r0 : r₁ ≤ r₀ / 2 := by rw [hr₁_eq]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hr₁_N : r₁ ≤ ρ / (8 * (K_N + 1)) := by
    rw [hr₁_eq]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hr₁_M : r₁ ≤ ρ / (8 * (M_N + 1)) := by
    rw [hr₁_eq]; exact (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have hC₄_eq : C₄ =
      2 * B + (81 / 8 : ℝ) * C_G + 384 * H * (B + (81 / 16 : ℝ) * C_G) * (C_G + L_P) := rfl
  have hC₄_nonneg : 0 ≤ C₄ := by rw [hC₄_eq]; positivity
  clear_value B
  have hΦ0 : Φ 0 = 0 := by simp [Φ, nfConjugacy_def]
  have hΦ_diff := differentiable_nfConjugacy h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃
  have hN_diff := differentiable_nfNormalForm lam c₂₁
  have hP_diff := differentiable_complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
  have hw_ball : ∀ w ∈ Metric.ball (0 : ℂ) r₁,
      w ∈ Metric.ball (0 : ℂ) ρ ∧ ‖w‖ ≤ 1 ∧ ‖Φ w‖ ≤ (3 / 2 : ℝ) * ‖w‖ ∧
      Φ w ∈ Metric.ball (0 : ℂ) r₀ ∧ Φ w ∈ Metric.ball (0 : ℂ) 1 ∧
      N w ∈ Metric.ball (0 : ℂ) ρ ∧ Φ (N w) ∈ Metric.closedBall (0 : ℂ) (ρ / 4) ∧
      G (Φ w) ∈ Metric.closedBall (0 : ℂ) (ρ / 4) := fun w hw ↦ by
    have hw_r1 : ‖w‖ < r₁ := by simpa [Metric.mem_ball, dist_zero_right] using hw
    have hw_rho : w ∈ Metric.ball (0 : ℂ) ρ :=
      Metric.mem_ball.mpr (by simpa [dist_zero_right] using hw_r1.trans_le hr₁_rho)
    have hw1 : ‖w‖ ≤ 1 := hw_r1.le.trans hr₁_one
    have hΦ_le : ‖Φ w‖ ≤ (3 / 2 : ℝ) * ‖w‖ := by
      simpa [hΦ0] using (hΦ_bilip w hw_rho 0 (Metric.mem_ball_self hρ_pos)).2
    have hΦ_r0 : Φ w ∈ Metric.ball (0 : ℂ) r₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖Φ w‖ ≤ (3 / 2 : ℝ) * ‖w‖ := hΦ_le
        _ < (3 / 2 : ℝ) * (r₀ / 2) := by gcongr; exact hw_r1.trans_le hr₁_r0
        _ ≤ r₀ := by linarith
    have hΦ_1 : Φ w ∈ Metric.ball (0 : ℂ) 1 := by
      rw [Metric.mem_ball, dist_zero_right]
      calc ‖Φ w‖ ≤ (3 / 2 : ℝ) * ‖w‖ := hΦ_le
        _ < (3 / 2 : ℝ) * (ρ / 2) := by gcongr; exact hw_r1.trans_le hr₁_rho2
        _ ≤ (3 / 2 : ℝ) * (1 / 2) := by linarith
        _ < 1 := by norm_num
    have hN_le : ‖N w‖ ≤ K_N * ‖w‖ := by
      dsimp [K_N, N]; rw [nfNormalForm_def]
      calc ‖lam * w + c₂₁ * w ^ 2 * starRingEnd ℂ w‖
          ≤ ‖lam‖ * ‖w‖ + ‖c₂₁‖ * ‖w‖ ^ 2 * ‖w‖ := (norm_add_le _ _).trans (by simp [norm_pow])
        _ ≤ ‖lam‖ * ‖w‖ + ‖c₂₁‖ * 1 * ‖w‖ := by gcongr; exact pow_le_one₀ (norm_nonneg w) hw1
        _ = (‖lam‖ + ‖c₂₁‖) * ‖w‖ := by ring
    have hN_rho4 : ‖N w‖ ≤ ρ / 8 := by
      calc ‖N w‖ ≤ K_N * (ρ / (8 * (K_N + 1))) :=
            hN_le.trans (mul_le_mul_of_nonneg_left (hw_r1.le.trans hr₁_N) hKN0)
        _ ≤ ρ / 8 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    have hN_rho : N w ∈ Metric.ball (0 : ℂ) ρ :=
      Metric.mem_ball.mpr (by simpa [dist_zero_right] using hN_rho4.trans_lt (by linarith))
    have hΦN_norm : ‖Φ (N w)‖ ≤ (3 / 2 : ℝ) * ‖N w‖ := by
      simpa [hΦ0] using (hΦ_bilip (N w) hN_rho 0 (Metric.mem_ball_self hρ_pos)).2
    have hΦN_cb : Φ (N w) ∈ Metric.closedBall (0 : ℂ) (ρ / 4) := by
      rw [Metric.mem_closedBall, dist_zero_right]; linarith
    have hG_cb : G (Φ w) ∈ Metric.closedBall (0 : ℂ) (ρ / 4) := by
      rw [Metric.mem_closedBall, dist_zero_right]
      have hpow4 : ‖w‖ ^ 4 ≤ ‖w‖ := by
        calc ‖w‖ ^ 4 = ‖w‖ ^ 3 * ‖w‖ := by ring
          _ ≤ 1 * ‖w‖ := by gcongr; exact pow_le_one₀ (norm_nonneg w) hw1
          _ = ‖w‖ := one_mul _
      have hΦpow4 : ‖Φ w‖ ^ 4 ≤ (81 / 16 : ℝ) * ‖w‖ := by
        calc ‖Φ w‖ ^ 4 ≤ ((3 / 2 : ℝ) * ‖w‖) ^ 4 := pow_le_pow_left₀ (norm_nonneg _) hΦ_le 4
          _ = (81 / 16 : ℝ) * ‖w‖ ^ 4 := by ring
          _ ≤ (81 / 16 : ℝ) * ‖w‖ := mul_le_mul_of_nonneg_left hpow4 (by norm_num)
      calc ‖G (Φ w)‖ = ‖Φ (N w) + ((G (Φ w) - P (Φ w)) - (Φ (N w) - P (Φ w)))‖ := by congr 1; ring
        _ ≤ ‖Φ (N w)‖ + (‖G (Φ w) - P (Φ w)‖ + ‖Φ (N w) - P (Φ w)‖) :=
            (norm_add_le _ _).trans (add_le_add le_rfl (norm_sub_le _ _))
        _ ≤ (3 / 2 : ℝ) * (K_N * ‖w‖) + (C_G * ((81 / 16 : ℝ) * ‖w‖) + B * ‖w‖) :=
            add_le_add (hΦN_norm.trans (mul_le_mul_of_nonneg_left hN_le (by norm_num)))
              (add_le_add ((hG_rem (Φ w) hΦ_r0).1.trans (mul_le_mul_of_nonneg_left hΦpow4 hC_G))
                ((hRes_O4 w hw1).1.trans (mul_le_mul_of_nonneg_left hpow4 hB0)))
        _ ≤ 2 * M_N * (ρ / (8 * (M_N + 1))) := by
            rw [show (3 / 2 : ℝ) * (K_N * ‖w‖) + (C_G * ((81 / 16 : ℝ) * ‖w‖) + B * ‖w‖) =
              ((3 / 2 : ℝ) * K_N + B + (81 / 16 : ℝ) * C_G) * ‖w‖ by ring]
            exact mul_le_mul (by dsimp [M_N]; linarith) (hw_r1.le.trans hr₁_M) (norm_nonneg _)
              (by positivity)
        _ ≤ ρ / 4 := by
            rw [mul_div_assoc', div_le_div_iff₀ (by positivity) (by norm_num)]
            linarith [mul_nonneg hρ_pos.le (show 0 ≤ M_N by positivity)]
    exact ⟨hw_rho, hw1, hΦ_le, hΦ_r0, hΦ_1, hN_rho, hΦN_cb, hG_cb⟩
  refine ⟨Ψ, hr₁_pos, hC₄_nonneg, fun w hw ↦ hΨΦ w (hw_ball w hw).1,
    fun w hw ↦ hΦΨ _ (hcb_sub (hw_ball w hw).2.2.2.2.2.2.2),
    fun w hw ↦ (hΨ_diff (G (Φ w)) (hcb_sub (hw_ball w hw).2.2.2.2.2.2.2)).1.comp w
      ((hG_diff (Φ w) (hw_ball w hw).2.2.2.1).comp w (hΦ_diff w)),
    fun w hw ↦ ?_⟩
  obtain ⟨hw_rho, hw1, hΦ_le, hΦ_r0, hΦ_1, hN_rho, hΦN_cb, hG_cb⟩ := hw_ball w hw
  have hG_img : G (Φ w) ∈ Φ '' Metric.ball 0 ρ := hcb_sub hG_cb
  have hΦN_img : Φ (N w) ∈ Φ '' Metric.ball 0 ρ := hcb_sub hΦN_cb
  have hval_tot : ‖Ψ (G (Φ w)) - N w‖ ≤ (2 * B + (81 / 8 : ℝ) * C_G) * ‖w‖ ^ 4 := by
    rw [← hΨΦ (N w) hN_rho]
    have hpowΦ4 : C_G * ‖Φ w‖ ^ 4 ≤ C_G * ((3 / 2 : ℝ) * ‖w‖) ^ 4 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hΦ_le 4) hC_G
    calc ‖Ψ (G (Φ w)) - Ψ (Φ (N w))‖ ≤ 2 * ‖G (Φ w) - Φ (N w)‖ := hΨ_lip _ hG_img _ hΦN_img
      _ ≤ 2 * (‖G (Φ w) - P (Φ w)‖ + ‖Φ (N w) - P (Φ w)‖) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          rw [show G (Φ w) - Φ (N w) = (G (Φ w) - P (Φ w)) - (Φ (N w) - P (Φ w)) by ring]
          exact norm_sub_le _ _
      _ ≤ 2 * (C_G * ((3 / 2 : ℝ) * ‖w‖) ^ 4 + B * ‖w‖ ^ 4) :=
          mul_le_mul_of_nonneg_left
            (add_le_add ((hG_rem (Φ w) hΦ_r0).1.trans hpowΦ4) (hRes_O4 w hw1).1) (by norm_num)
      _ = (2 * B + (81 / 8 : ℝ) * C_G) * ‖w‖ ^ 4 := by ring
  have h0_prod : 0 ≤ H * (B + (81 / 16 : ℝ) * C_G) * (C_G + L_P) :=
    mul_nonneg (mul_nonneg hH0 (by linarith only [hB0, hC_G])) (by linarith only [hC_G, hLP0])
  have hC4_val : 2 * B + (81 / 8 : ℝ) * C_G ≤ C₄ := by rw [hC₄_eq]; linarith only [h0_prod]
  have hC4_ge : 192 * H * (B + (81 / 16 : ℝ) * C_G) * ((3 / 2 : ℝ) * (C_G + L_P)) +
      (2 * B + (81 / 8 : ℝ) * C_G) ≤ C₄ := by rw [hC₄_eq]; linarith only [h0_prod]
  refine ⟨hval_tot.trans (mul_le_mul_of_nonneg_right hC4_val (pow_nonneg (norm_nonneg w) 4)), ?_⟩
  have hΦ_lip_aux : ∀ w₁ : ℂ, ‖w₁‖ ≤ 1 → ∀ w₂ : ℂ, ‖w₂‖ ≤ 1 →
      ‖fderiv ℝ Φ w₁ - fderiv ℝ Φ w₂‖ ≤ 24 * H * ‖w₁ - w₂‖ := fun w₁ hw₁ w₂ hw₂ ↦
    nfConjugacy_fderiv_lipschitzOn h₂₀ h₁₁ h₀₂ h₃₀ h₁₂ h₀₃ hH0
      hHb.1 hHb.2.1 hHb.2.2.1 hHb.2.2.2.1 hHb.2.2.2.2.1 hHb.2.2.2.2.2 hw₁ hw₂
  have hP_fd_aux : ∀ z ∈ Metric.ball (0 : ℂ) 1, ‖fderiv ℝ P z‖ ≤ L_P := fun z hz ↦
    (complexCubicPoly_fderiv_lip_and_norm lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
      (by have h := Metric.mem_ball.mp hz; rw [dist_zero_right] at h; exact h.le)
      (by rw [norm_zero]; exact zero_le_one)).2
  exact exists_normalForm_conjugacy_fderiv_bound (min_le_right _ _) hC_G hB0 hH0 hLP0
    hC4_ge hΦ_diff hN_diff hP_diff hΦ_lip_aux (nfConjugacy_fderiv_zero _ _ _ _ _ _) hP_fd_aux
    hΨΦ hΨ_diff hΨ_fdlip hG_diff (fun z hz ↦ (hG_rem z hz).2)
    (fun u hu ↦ (hRes_O4 u hu).2) hw_rho hw1 hΦ_le hΦ_r0 hΦ_1 hN_rho hG_img hΦN_img hval_tot

/-! ### 2. $C^4$ Taylor remainder extraction and attracting invariant circle pushforward -/

private lemma contDiff_complexCubicPoly (lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ)
    (n : WithTop ℕ∞) : ContDiff ℝ n (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) := by
  have hconj : ContDiff ℝ n (starRingEnd ℂ) := conjCLM.contDiff
  change ContDiff ℝ n (fun z ↦ lam * z + g₂₀ * z ^ 2 + g₁₁ * z * starRingEnd ℂ z +
    g₀₂ * (starRingEnd ℂ z) ^ 2 + g₃₀ * z ^ 3 + g₂₁ * z ^ 2 * starRingEnd ℂ z +
    g₁₂ * z * (starRingEnd ℂ z) ^ 2 + g₀₃ * (starRingEnd ℂ z) ^ 3); fun_prop

private lemma iteratedFDeriv_sub_eventuallyEq {f g : ℂ → ℂ} {k : ℕ}
    (hf : ContDiffAt ℝ k f 0) (hg : ContDiffAt ℝ k g 0) :
    iteratedFDeriv ℝ k (fun z ↦ f z - g z) =ᶠ[𝓝 0]
      fun z ↦ iteratedFDeriv ℝ k f z - iteratedFDeriv ℝ k g z := by
  induction k with
  | zero => filter_upwards with z; ext m; simp [iteratedFDeriv_zero_apply]
  | succ k ih =>
    have hfd_eq := (ih (hf.of_le (by norm_cast; omega)) (hg.of_le (by norm_cast; omega))).fderiv
      (𝕜 := ℝ)
    filter_upwards [hf.eventually (by simp), hg.eventually (by simp), hfd_eq] with z hfz hgz hfz_eq
    have df := hfz.differentiableAt_iteratedFDeriv (m := k) (by norm_cast; omega)
    have dg := hgz.differentiableAt_iteratedFDeriv (m := k) (by norm_cast; omega)
    ext m
    rw [iteratedFDeriv_succ_apply_left, hfz_eq, (df.hasFDerivAt.fun_sub dg.hasFDerivAt).fderiv]
    simp [iteratedFDeriv_succ_apply_left]

private lemma taylor_integral_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] {f : ℂ → F} {z : ℂ} {n : ℕ} {M : ℝ} (hM : 0 ≤ M)
    (hcont : ∀ t ∈ Set.Icc (0 : ℝ) 1, ContDiffAt ℝ (n + 1 : ℕ) f (0 + t • z))
    (hzero : ∀ k ≤ n, iteratedFDeriv ℝ k f 0 (fun _ ↦ z) = 0)
    (hbound : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ (n + 1) f (0 + t • z)‖ ≤ M) :
    ‖f z‖ ≤ M * ‖z‖ ^ (n + 1) := by
  have htaylor := map_add_eq_sum_add_integral_iteratedFDeriv (n := n) hcont
  rw [zero_add] at htaylor
  have hsum0 : (∑ k ∈ Finset.range (n + 1),
      ((Nat.factorial k : ℝ)⁻¹ • iteratedFDeriv ℝ k f 0 (fun _ ↦ z))) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [hzero k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), smul_zero]
  rw [htaylor, hsum0, zero_add, norm_smul, Real.norm_of_nonneg (by positivity)]
  have hint : ‖∫ t in (0 : ℝ)..1,
        (1 - t) ^ n • iteratedFDeriv ℝ (n + 1) f (0 + t • z) fun _ ↦ z‖ ≤
      (M * ‖z‖ ^ (n + 1)) * |(1 : ℝ) - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun t ht ↦ ?_
    have ht01 : t ∈ Set.Icc (0 : ℝ) 1 := by
      rw [Set.uIoc_of_le zero_le_one] at ht; exact ⟨ht.1.le, ht.2⟩
    have h1mt : 0 ≤ 1 - t := sub_nonneg.mpr ht01.2
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg h1mt n)]
    calc (1 - t) ^ n * ‖iteratedFDeriv ℝ (n + 1) f (0 + t • z) fun _ ↦ z‖
        ≤ 1 * (‖iteratedFDeriv ℝ (n + 1) f (0 + t • z)‖ * ∏ _i : Fin (n + 1), ‖z‖) := by
          gcongr
          · exact pow_le_one₀ h1mt (by linarith [ht01.1])
          · exact ContinuousMultilinearMap.le_opNorm _ _
      _ ≤ 1 * (M * ‖z‖ ^ (n + 1)) := by
          gcongr
          · exact hbound t ht01
          · simp [Finset.prod_const]
      _ = M * ‖z‖ ^ (n + 1) := one_mul _
  rw [show |(1 : ℝ) - 0| = 1 by norm_num, mul_one] at hint
  exact (mul_le_mul (inv_le_one_of_one_le₀ (by exact_mod_cast Nat.factorial_pos n))
    hint (norm_nonneg _) zero_le_one).trans_eq (one_mul _)

/-- For a $C^4$ map $G : \mathbb{C} \to \mathbb{C}$ with $G(0) = 0$ whose third-order Taylor
polynomial at $0$ agrees with `complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃`, Taylor's
theorem with integral remainder gives uniform $O(\|z\|^4)$ value and $O(\|z\|^3)$ derivative
bounds on a neighborhood $B(0, r_0)$. -/
public theorem cubicTaylor_remainder_of_contDiffAt
    {G : ℂ → ℂ} {lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ : ℂ}
    (hG : ContDiffAt ℝ 4 G 0)
    (h0 : G 0 = complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ 0)
    (h1 : fderiv ℝ G 0 = fderiv ℝ (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) 0)
    (h2 : iteratedFDeriv ℝ 2 G 0 =
      iteratedFDeriv ℝ 2 (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) 0)
    (h3 : iteratedFDeriv ℝ 3 G 0 =
      iteratedFDeriv ℝ 3 (complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃) 0) :
    ∃ r₀ C_G : ℝ, 0 < r₀ ∧ 0 ≤ C_G ∧
      (∀ z ∈ Metric.ball (0 : ℂ) r₀, DifferentiableAt ℝ G z) ∧
      ∀ z ∈ Metric.ball (0 : ℂ) r₀,
        let P := complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
        ‖G z - P z‖ ≤ C_G * ‖z‖ ^ 4 ∧ ‖fderiv ℝ G z - fderiv ℝ P z‖ ≤ C_G * ‖z‖ ^ 3 := by
  dsimp only; set P := complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃
  have hP : ContDiff ℝ 4 P := contDiff_complexCubicPoly lam g₂₀ g₁₁ g₀₂ g₃₀ g₂₁ g₁₂ g₀₃ 4
  let R : ℂ → ℂ := fun z ↦ G z - P z
  obtain ⟨r₁, hr₁_pos, hr₁⟩ :=
    Metric.eventually_nhds_iff_ball.mp ((hG.sub hP.contDiffAt).eventually (by simp))
  set r₀ := r₁ / 2; have hr₀_pos : 0 < r₀ := half_pos hr₁_pos
  have hcb_sub : Metric.closedBall (0 : ℂ) r₀ ⊆ Metric.ball (0 : ℂ) r₁ :=
    Metric.closedBall_subset_ball (by dsimp [r₀]; linarith)
  obtain ⟨zmax, _, hzmax⟩ := (isCompact_closedBall (0 : ℂ) r₀).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hr₀_pos.le⟩
    (fun z hz ↦ ((hr₁ z (hcb_sub hz)).continuousAt_iteratedFDeriv le_rfl).norm.continuousWithinAt)
  set M := ‖iteratedFDeriv ℝ 4 R zmax‖
  have hk_zero : ∀ k ≤ 3, iteratedFDeriv ℝ k R 0 = 0 := fun k hk ↦ by
    have hkeq := (iteratedFDeriv_sub_eventuallyEq (k := k)
      (hG.of_le (by norm_cast; omega)) (hP.contDiffAt.of_le (by norm_cast; omega))).eq_of_nhds
    rw [show R = fun z ↦ G z - P z from rfl, hkeq]
    interval_cases k
    · ext m; simp [iteratedFDeriv_zero_apply, h0]
    · ext m; simp [iteratedFDeriv_one_apply, h1]
    · simp [h2]
    · simp [h3]
  refine ⟨r₀, M, hr₀_pos, norm_nonneg _, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · have dR := (hr₁ z (hcb_sub (Metric.ball_subset_closedBall hz))).differentiableAt (by simp)
    convert dR.add (hP.differentiable (by simp) z) using 1; ext u; simp
  · have hz_norm : ‖z‖ ≤ r₀ := (by simpa [Metric.mem_ball, dist_zero_right] using hz : ‖z‖ < r₀).le
    have htz : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 + t • z ∈ Metric.closedBall (0 : ℂ) r₀ := fun t ht ↦ by
      rw [zero_add, Metric.mem_closedBall, dist_zero_right, norm_smul, Real.norm_of_nonneg ht.1]
      exact (mul_le_mul ht.2 hz_norm (norm_nonneg z) zero_le_one).trans_eq (one_mul _)
    have hfd_R : fderiv ℝ R z = fderiv ℝ G z - fderiv ℝ P z := by
      have dR := (hr₁ z (hcb_sub (Metric.ball_subset_closedBall hz))).differentiableAt (by simp)
      have dP := hP.differentiable (by simp) z
      have dG : DifferentiableAt ℝ G z := by convert dR.add dP using 1; ext u; simp
      exact (dG.hasFDerivAt.fun_sub dP.hasFDerivAt).fderiv
    refine ⟨taylor_integral_norm_le (n := 3) (norm_nonneg _)
      (fun t ht ↦ hr₁ _ (hcb_sub (htz t ht))) (fun k hk ↦ by rw [hk_zero k hk]; simp)
      (fun t ht ↦ hzmax (htz t ht)), ?_⟩
    rw [← hfd_R]
    refine taylor_integral_norm_le (n := 2) (norm_nonneg _)
      (fun t ht ↦ (hr₁ _ (hcb_sub (htz t ht))).fderiv_right (by norm_num))
      (fun k hk ↦ ?_) (fun t ht ↦ ?_)
    · ext u
      have hsucc := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := R) (x := 0)
        (Fin.snoc (fun _ : Fin k ↦ z) u)
      simp only [Fin.init_snoc, Fin.snoc_last] at hsucc
      rw [← hsucc, hk_zero (k + 1) (by omega)]
      simp
    · rw [show (2 + 1 : ℕ) = 3 from rfl, ContinuousMultilinearMap.opNorm_le_iff (norm_nonneg _)]
      intro m
      rw [ContinuousLinearMap.opNorm_le_iff (mul_nonneg (norm_nonneg _)
        (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _))]
      intro u
      have hsucc := iteratedFDeriv_succ_apply_right (𝕜 := ℝ) (f := R) (x := 0 + t • z)
        (Fin.snoc m u)
      simp only [Fin.init_snoc, Fin.snoc_last] at hsucc
      rw [← hsucc]
      exact (ContinuousMultilinearMap.le_opNorm _ _).trans <| by
        rw [Fin.prod_univ_castSucc]
        simp only [Fin.snoc_castSucc, Fin.snoc_last]
        have hz4 : ‖iteratedFDeriv ℝ 4 R (0 + t • z)‖ ≤ ‖iteratedFDeriv ℝ 4 R zmax‖ :=
          hzmax (htz t ht)
        calc ‖iteratedFDeriv ℝ 4 R (0 + t • z)‖ * ((∏ i : Fin 3, ‖m i‖) * ‖u‖)
            ≤ ‖iteratedFDeriv ℝ 4 R zmax‖ * ((∏ i : Fin 3, ‖m i‖) * ‖u‖) :=
              mul_le_mul_of_nonneg_right hz4
                (mul_nonneg (Finset.prod_nonneg fun _ _ ↦ norm_nonneg _) (norm_nonneg _))
          _ = (‖iteratedFDeriv ℝ 4 R zmax‖ * ∏ i : Fin 3, ‖m i‖) * ‖u‖ := by ring

end Dynamics

public section

namespace Dynamics

open Filter Function Metric Set
open scoped NNReal Topology

/-- **Pushforward of an Attracting Invariant Topological Circle under Local Conjugacy**:
if $H_c$ is a homeomorphism on $B(0, r)$ onto an open neighborhood in $\mathbb{C}$ satisfying
$L_{\mathrm{lo}} \|w_1 - w_2\| \le \|H_c(w_1) - H_c(w_2)\| \le L_{\mathrm{hi}} \|w_1 - w_2\|$
($0 < L_{\mathrm{lo}} \le L_{\mathrm{hi}}$) and semiconjugating $\widetilde{G}$ to $F$
($F(H_c(w)) = H_c(\widetilde{G}(w))$), then any $\widetilde{G}$-invariant attracting
topological circle $\widetilde{\mathcal{C}} \subset B(0, r)$ with attracting open
neighborhood $\widetilde{\mathcal{U}} \subseteq B(0, r)$ pushes forward to an
$F$-invariant attracting topological circle $\mathcal{C} = H_c(\widetilde{\mathcal{C}})$ with
open attracting neighborhood $\mathcal{U} = H_c(\widetilde{\mathcal{U}})$. -/
theorem pushforward_attracting_circle
    {H_c F G_tilde : ℂ → ℂ} {r L_lo L_hi : ℝ}
    (hL_lo : 0 < L_lo) (hL_hi : L_lo ≤ L_hi)
    (hHc_bilip : ∀ w₁ ∈ Metric.ball (0 : ℂ) r, ∀ w₂ ∈ Metric.ball (0 : ℂ) r,
      L_lo * ‖w₁ - w₂‖ ≤ ‖H_c w₁ - H_c w₂‖ ∧ ‖H_c w₁ - H_c w₂‖ ≤ L_hi * ‖w₁ - w₂‖)
    (hHc_open : ∀ U ⊆ Metric.ball (0 : ℂ) r, IsOpen U → IsOpen (H_c '' U))
    (hsemi : ∀ w ∈ Metric.ball (0 : ℂ) r, F (H_c w) = H_c (G_tilde w))
    {C_tilde U_tilde : Set ℂ}
    (hC_sub : C_tilde ⊆ Metric.ball (0 : ℂ) r) (hU_sub : U_tilde ⊆ Metric.ball (0 : ℂ) r)
    (hU_open : IsOpen U_tilde) (hCU : C_tilde ⊆ U_tilde)
    (hC_homeo : Nonempty (Circle ≃ₜ C_tilde)) (hC_inv : G_tilde '' C_tilde = C_tilde)
    (hU_inv : ∀ w ∈ U_tilde, ∀ n : ℕ, G_tilde^[n] w ∈ U_tilde)
    (hU_attr : ∀ w ∈ U_tilde,
      Filter.Tendsto (fun n ↦ Metric.infDist (G_tilde^[n] w) C_tilde) Filter.atTop (𝓝 0))
    (q_att : ℝ) (hq_att : ∀ w ∈ U_tilde, ∀ n : ℕ,
      Metric.infDist (G_tilde^[n] w) C_tilde ≤ q_att ^ n) :
    let C := H_c '' C_tilde; let U := H_c '' U_tilde
    Nonempty (Circle ≃ₜ C) ∧ IsOpen U ∧ C ⊆ U ∧ F '' C = C ∧
      (∀ z ∈ U, ∀ n : ℕ, F^[n] z ∈ U ∧ Metric.infDist (F^[n] z) C ≤ L_hi * q_att ^ n) ∧
      ∀ z ∈ U, Filter.Tendsto (fun n ↦ Metric.infDist (F^[n] z) C) Filter.atTop (𝓝 0) := by
  dsimp only
  have hHc_inj : Set.InjOn H_c (Metric.ball (0 : ℂ) r) := fun w₁ hw₁ w₂ hw₂ heq ↦ by
    have h0 := (hHc_bilip w₁ hw₁ w₂ hw₂).1; rw [heq, sub_self, norm_zero] at h0
    exact sub_eq_zero.mp (norm_le_zero_iff.mp (by nlinarith))
  have hHc_cont : ContinuousOn H_c (Metric.ball (0 : ℂ) r) := fun w hw ↦
    Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ⟨ε / L_hi, div_pos hε (hL_lo.trans_le hL_hi),
      fun u hu hdu ↦ by
        rw [dist_eq_norm] at hdu ⊢
        calc ‖H_c u - H_c w‖ ≤ L_hi * ‖u - w‖ := (hHc_bilip u hu w hw).2
          _ < L_hi * (ε / L_hi) := by gcongr; exact hL_lo.trans_le hL_hi
          _ = ε := mul_div_cancel₀ _ (hL_lo.trans_le hL_hi).ne'⟩
  have hsemi_iter : ∀ w ∈ U_tilde, ∀ n : ℕ, F^[n] (H_c w) = H_c (G_tilde^[n] w) := fun w hw n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
        hsemi (G_tilde^[n] w) (hU_sub (hU_inv w hw n))]
  have hinf_le : ∀ w ∈ U_tilde, ∀ n : ℕ,
      Metric.infDist (H_c (G_tilde^[n] w)) (H_c '' C_tilde) ≤
        L_hi * Metric.infDist (G_tilde^[n] w) C_tilde := fun w hw n ↦ by
    obtain ⟨e⟩ := hC_homeo; have hC_ne : C_tilde.Nonempty := ⟨(e 1).1, (e 1).2⟩
    have hci : Metric.infDist (H_c (G_tilde^[n] w)) (H_c '' C_tilde) / L_hi ≤
        Metric.infDist (G_tilde^[n] w) C_tilde :=
      (Metric.le_infDist hC_ne).mpr fun y hy ↦ (div_le_iff₀ (hL_lo.trans_le hL_hi)).mpr <| by
        have hbb := (hHc_bilip (G_tilde^[n] w) (hU_sub (hU_inv w hw n)) y (hC_sub hy)).2
        rw [← dist_eq_norm, ← dist_eq_norm] at hbb
        exact ((Metric.infDist_le_dist_of_mem (Set.mem_image_of_mem H_c hy)).trans hbb).trans_eq
          (mul_comm _ _)
    exact ((div_le_iff₀ (hL_lo.trans_le hL_hi)).mp hci).trans_eq (mul_comm _ _)
  refine ⟨?_, hHc_open U_tilde hU_sub hU_open, Set.image_mono hCU, ?_, ?_, ?_⟩
  · obtain ⟨e⟩ := hC_homeo
    let φ : Circle → H_c '' C_tilde := fun s ↦ ⟨H_c (e s).1, (e s).1, (e s).2, rfl⟩
    have hφ_cont : Continuous φ := Continuous.subtype_mk (hHc_cont.comp_continuous
      (continuous_subtype_val.comp e.continuous) fun s ↦ hC_sub (e s).2) _
    have hφ_bij : Function.Bijective φ := ⟨fun s₁ s₂ h ↦ e.injective (Subtype.ext
      (hHc_inj (hC_sub (e s₁).2) (hC_sub (e s₂).2) (congrArg Subtype.val h))),
      fun ⟨_, w, hw, h⟩ ↦ ⟨e.symm ⟨w, hw⟩, Subtype.ext (by simp [φ, h])⟩⟩
    exact ⟨hφ_cont.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ_bij)⟩
  · rw [← Set.image_comp]
    have hcongr : (F ∘ H_c) '' C_tilde = (H_c ∘ G_tilde) '' C_tilde :=
      Set.image_congr (fun w hw ↦ hsemi w (hC_sub hw))
    rw [hcongr, Set.image_comp, hC_inv]
  · rintro z ⟨w, hw, rfl⟩ n
    refine ⟨⟨G_tilde^[n] w, hU_inv w hw n, (hsemi_iter w hw n).symm⟩, ?_⟩
    rw [hsemi_iter w hw n]
    exact (hinf_le w hw n).trans (mul_le_mul_of_nonneg_left (hq_att w hw n) (hL_lo.le.trans hL_hi))
  · rintro z ⟨w, hw, rfl⟩
    refine squeeze_zero (fun _ ↦ Metric.infDist_nonneg)
      (fun n ↦ ?_) (by simpa using (hU_attr w hw).const_mul L_hi)
    rw [hsemi_iter w hw n]; exact hinf_le w hw n


end Dynamics
