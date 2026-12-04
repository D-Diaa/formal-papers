/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Probability.MarkovChain.SmallStep.Flow

import PaperLib.Probability.MarkovChain.SmallStep.UniformReachability

/-!
# Bush–Mosteller Linear Learning Chain

This module constructs the classic symmetric two-branch Bush–Mosteller random learning Markov
kernel `PaperLib.ProbabilityTheory.bushMostellerKernel` on `[0, 1]` and proves
`PaperLib.ProbabilityTheory.bushMosteller_norman_conditions`, verifying all hypotheses of Norman's
ODE approximation theorem, nonzero limiting covariance `(1 / 4) • id`, the exact projected flow
`1 / 2 + (x - 1 / 2) * exp (-t)` for `t ≥ 0`, and almost-sure infinitely-often visits to
`[1 / 4, 3 / 4]` at step size `θ = 1 / 2`, all proved unconditionally under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.ProbabilityTheory.bushMostellerKernel`: two-branch Bush–Mosteller random learning
  kernel on `ℝ`.
* `PaperLib.ProbabilityTheory.instIsMarkovKernelBushMosteller`: `IsMarkovKernel` instance for
  `bushMostellerKernel θ`.

## Main results

* `PaperLib.ProbabilityTheory.bushMostellerKernel_apply`: explicit formula for
  `bushMostellerKernel θ x`.
* `PaperLib.ProbabilityTheory.bushMosteller_norman_conditions`: verification of Norman's
  small-step moment conditions, global Lipschitz drift derivative, exact exponential flow, and
  almost-sure recurrence to `[1 / 4, 3 / 4]`.

## References

* R. R. Bush and F. Mosteller, *Stochastic Models for Learning*, John Wiley & Sons, 1955,
  doi:10.1037/14496-000.
* M. F. Norman, "Some convergence theorems for stochastic learning models with distance
  diminishing operators", *Journal of Mathematical Psychology* (1968),
  doi:10.1016/0022-2496(68)90058-8.
* H. J. Kushner and D. S. Clark, *Stochastic Approximation Methods for Constrained and
  Unconstrained Systems*, Springer, New York, 1978, doi:10.1007/978-1-4684-9352-8.
* V. S. Borkar, *Stochastic Approximation*, Hindustan Book Agency, 2008,
  doi:10.1007/978-93-86279-38-5.

## Tags

Markov chain, Bush–Mosteller, stochastic learning, Norman approximation, small-step
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace PaperLib.ProbabilityTheory

section BushMosteller

/-- Two-branch Bush–Mosteller random learning kernel on $\mathbb{R}$ with step parameter $\theta$:
from $x$, it jumps with probability $1/2$ to $x + \theta(1 - x)$ and with probability $1/2$ to
$x - \theta x$. -/
@[expose] def bushMostellerKernel (θ : ℝ) : Kernel ℝ ℝ where
  toFun x := (1 / 2 : ℝ≥0∞) • Measure.dirac (x + θ * (1 - x)) +
    (1 / 2 : ℝ≥0∞) • Measure.dirac (x - θ * x)
  measurable' := by
    have hm1 : Measurable fun x : ℝ ↦ x + θ * (1 - x) :=
      measurable_id.add (measurable_const.mul (measurable_const.sub measurable_id))
    have hm2 : Measurable fun x : ℝ ↦ x - θ * x :=
      measurable_id.sub (measurable_const.mul measurable_id)
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h1 : Measurable fun x : ℝ ↦ (1 / 2 : ℝ≥0∞) * s.indicator 1 (x + θ * (1 - x)) :=
      measurable_const.mul (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp hm1)
    have h2 : Measurable fun x : ℝ ↦ (1 / 2 : ℝ≥0∞) * s.indicator 1 (x - θ * x) :=
      measurable_const.mul (((measurable_const (a := (1 : ℝ≥0∞))).indicator hs).comp hm2)
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      Measure.dirac_apply' _ hs]
    exact h1.add h2

/-- Explicit formula for `bushMostellerKernel θ x` as an equal-weight mixture of Dirac masses. -/
theorem bushMostellerKernel_apply (θ x : ℝ) :
    bushMostellerKernel θ x = (1 / 2 : ℝ≥0∞) • Measure.dirac (x + θ * (1 - x)) +
      (1 / 2 : ℝ≥0∞) • Measure.dirac (x - θ * x) := rfl

/-- `bushMostellerKernel θ` is a Markov transition kernel on `ℝ`. -/
instance instIsMarkovKernelBushMosteller (θ : ℝ) : IsMarkovKernel (bushMostellerKernel θ) where
  isProbabilityMeasure x := ⟨by
    rw [bushMostellerKernel_apply]
    simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
      measure_univ, mul_one]
    simpa [one_div] using ENNReal.inv_two_add_inv_two⟩

private theorem bushMostellerKernel_integral {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (θ x : ℝ) (f : ℝ → F) :
    ∫ y, f y ∂(bushMostellerKernel θ x) =
      (1 / 2 : ℝ) • f (x + θ * (1 - x)) + (1 / 2 : ℝ) • f (x - θ * x) := by
  have h1 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (x + θ * (1 - x))) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  have h2 : Integrable f ((1 / 2 : ℝ≥0∞) • Measure.dirac (x - θ * x)) :=
    (integrable_dirac (by simp)).smul_measure (by norm_num)
  rw [bushMostellerKernel_apply, integral_add_measure h1 h2, integral_smul_measure,
    integral_smul_measure, integral_dirac, integral_dirac]
  simp [ENNReal.toReal_inv]

private theorem bushMostellerKernel_ae_mem_Icc {θ x : ℝ} (hθ : θ ∈ Set.Ioo (0 : ℝ) 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    ∀ᵐ y ∂(bushMostellerKernel θ x), y ∈ Set.Icc (0 : ℝ) 1 := by
  rcases hθ with ⟨_, _⟩
  rcases hx with ⟨_, _⟩
  have hmem1 : x + θ * (1 - x) ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  have hmem2 : x - θ * x ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith, by nlinarith⟩
  rw [ae_iff, bushMostellerKernel_apply]
  simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  change (1 / 2 : ℝ≥0∞) * Measure.dirac (x + θ * (1 - x)) (Set.Icc (0 : ℝ) 1)ᶜ +
    (1 / 2 : ℝ≥0∞) * Measure.dirac (x - θ * x) (Set.Icc (0 : ℝ) 1)ᶜ = 0
  rw [Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl,
    Measure.dirac_apply' _ isClosed_Icc.measurableSet.compl,
    Set.indicator_of_notMem (notMem_compl_iff.2 hmem1),
    Set.indicator_of_notMem (notMem_compl_iff.2 hmem2)]
  simp

/-- Concrete Bush–Mosteller two-operator learning chain on $[0, 1]$ satisfying all Norman
hypotheses, nonzero limiting covariance $(1/4)\mathrm{id}$, exact exponential flow
$\frac{1}{2} + (x - \frac{1}{2})e^{-t}$ for $t \ge 0$, and almost-sure infinitely-often visits to
$[1/4, 3/4]$ at step size $\theta = 1/2$. -/
theorem bushMosteller_norman_conditions :
    let I : Set ℝ := Set.Icc 0 1
    let hI_ne : I.Nonempty := ⟨0, by norm_num [I]⟩
    let hI_closed : IsClosed I := isClosed_Icc
    let hI_conv : Convex ℝ I := convex_Icc 0 1
    let w : ℝ → ℝ := fun x ↦ 1 / 2 - x
    let w' : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (-1 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    let s : ℝ → ℝ →L[ℝ] ℝ := fun _ ↦ (1 / 4 : ℝ) • ContinuousLinearMap.id ℝ ℝ
    (∀ θ ∈ Set.Ioo (0 : ℝ) 1, ∀ x ∈ I,
      (∀ᵐ y ∂(bushMostellerKernel θ x), y ∈ I) ∧
        smallStepDrift (bushMostellerKernel θ) θ x = w x ∧
        smallStepCov (bushMostellerKernel θ) θ x = s x ∧
        Integrable (fun y ↦ ‖smallStepIncrement θ x y‖ ^ 3) (bushMostellerKernel θ x) ∧
        smallStepThirdMoment (bushMostellerKernel θ) θ x ≤ 1) ∧
      (∀ x ∈ I, HasFDerivWithinAt w (w' x) I x) ∧
      LipschitzWith 1 w ∧
      (∀ x : ℝ, HasFDerivAt w (w' x) x) ∧
      (∀ t : ℝ, 0 ≤ t → ∀ x ∈ I,
        normanFlow I hI_ne hI_closed hI_conv w ⟨1, by
          refine LipschitzOnWith.of_dist_le_mul fun a _ b _ ↦ ?_
          rw [Real.dist_eq, Real.dist_eq]; dsimp [w]
          rw [show (1 / 2 - a) - (1 / 2 - b) = -(a - b) by ring, abs_neg]; simp⟩ t x =
          1 / 2 + (x - 1 / 2) * Real.exp (-t)) ∧
      (∀ x₀ ∈ I, TauCeti.Probability.markovChainLaw (Measure.dirac x₀)
        (bushMostellerKernel (1 / 2))
        {ω | ∀ m : ℕ, ∃ t ≥ m, ω t ∈ Set.Icc (1 / 4 : ℝ) (3 / 4)} = 1) := by
  intro I hI_ne hI_closed hI_conv w w' s
  have hw_lip : LipschitzWith 1 w := by
    refine LipschitzWith.of_dist_le_mul fun a b ↦ ?_
    rw [Real.dist_eq, Real.dist_eq]
    dsimp [w]
    rw [show (1 / 2 - a) - (1 / 2 - b) = -(a - b) by ring, abs_neg]
    simp
  have hw_fderiv : ∀ x : ℝ, HasFDerivAt w (w' x) x := fun x ↦ by
    convert ((hasFDerivAt_id (𝕜 := ℝ) x).neg.const_add (1 / 2 : ℝ)) using 1
    · funext y; dsimp [w]; ring
    · ext; simp [w']
  refine ⟨?_, ?_, hw_lip, hw_fderiv, ?_, ?_⟩
  -- Step 1: Invariance of `[0, 1]` and small-step drift, covariance, and third-moment bounds.
  · intro θ hθ x hx
    have hθ0 : 0 < θ := hθ.1
    have hx0 : 0 ≤ x := hx.1
    have hx1 : x ≤ 1 := hx.2
    have hae : ∀ᵐ y ∂(bushMostellerKernel θ x), y ∈ I :=
      bushMostellerKernel_ae_mem_Icc hθ hx
    have hinc1 : smallStepIncrement θ x (x + θ * (1 - x)) = 1 - x := by
      rw [smallStepIncrement_apply, smul_eq_mul, add_sub_cancel_left,
        inv_mul_cancel_left₀ hθ0.ne']
    have hinc2 : smallStepIncrement θ x (x - θ * x) = -x := by
      rw [smallStepIncrement_apply, smul_eq_mul, sub_sub_cancel_left]
      field_simp [hθ0.ne']
    have hd : smallStepDrift (bushMostellerKernel θ) θ x = w x := by
      rw [smallStepDrift_def, bushMostellerKernel_integral, hinc1, hinc2]
      dsimp [w]; ring
    have hS : smallStepSecondMoment (bushMostellerKernel θ) θ x =
        (x ^ 2 - x + 1 / 2 : ℝ) • ContinuousLinearMap.id ℝ ℝ := by
      rw [smallStepSecondMoment_def, bushMostellerKernel_integral, hinc1, hinc2]; ext
      simp only [add_apply, smul_apply, rankOneOp_apply, smul_eq_mul, ContinuousLinearMap.id_apply]
      change (1 / 2 : ℝ) * (1 * (1 - x) * (1 - x)) + (1 / 2 : ℝ) * (1 * (-x) * (-x)) =
        (x ^ 2 - x + 1 / 2 : ℝ) * 1
      ring
    have hcov : smallStepCov (bushMostellerKernel θ) θ x = s x := by
      rw [smallStepCov_def, hS, hd]; ext
      simp only [sub_apply, smul_apply, rankOneOp_apply, smul_eq_mul,
        ContinuousLinearMap.id_apply, s, w]
      change (x ^ 2 - x + 1 / 2 : ℝ) * 1 - (1 * (1 / 2 - x) * (1 / 2 - x)) =
        (1 / 4 : ℝ) * 1
      ring
    have h3_int : Integrable (fun y ↦ ‖smallStepIncrement θ x y‖ ^ 3)
        (bushMostellerKernel θ x) := by
      rw [bushMostellerKernel_apply]
      exact ((integrable_dirac (by simp)).smul_measure (by norm_num)).add_measure
        ((integrable_dirac (by simp)).smul_measure (by norm_num))
    have h3_le : smallStepThirdMoment (bushMostellerKernel θ) θ x ≤ 1 := by
      rw [smallStepThirdMoment_def, bushMostellerKernel_integral, hinc1, hinc2]
      simp only [smul_eq_mul, Real.norm_eq_abs, abs_neg]
      have h1 : |1 - x| ^ 3 ≤ 1 := by
        rw [abs_of_nonneg (by linarith)]
        have : 1 - x ≤ 1 := by linarith
        nlinarith [sq_nonneg (1 - x)]
      have h2 : |x| ^ 3 ≤ 1 := by rw [abs_of_nonneg hx0]; nlinarith [sq_nonneg x]
      linarith
    exact ⟨hae, hd, hcov, h3_int, h3_le⟩
  -- Step 2: Fréchet derivative of the drift `w(x) = 1 / 2 - x` within `[0, 1]`.
  · exact fun x _ ↦ (hw_fderiv x).hasFDerivWithinAt
  -- Step 3: Explicit exponential trajectory of `normanFlow` on `[0, 1]`.
  · intro t ht x hx
    let γ : ℝ → ℝ := fun τ ↦ 1 / 2 + (x - 1 / 2) * Real.exp (-τ)
    have hγ_deriv : ∀ τ, HasDerivAt γ (w (γ τ)) τ := fun τ ↦ by
      have hd : HasDerivAt (fun s : ℝ ↦ 1 / 2 + (x - 1 / 2) * Real.exp (-s))
          ((x - 1 / 2) * (Real.exp (-τ) * (-1))) τ :=
        (((hasDerivAt_id τ).neg.exp).const_mul (x - 1 / 2)).const_add (1 / 2)
      refine hd.congr_deriv ?_; dsimp [w, γ]; ring
    have hγ_mem : ∀ τ ∈ uIcc 0 t, γ τ ∈ I := fun τ hτ ↦ by
      rw [uIcc_of_le ht] at hτ
      have hexp_le : Real.exp (-τ) ≤ 1 := Real.exp_le_one_iff.2 (by linarith [hτ.1])
      have hexp_nonneg : 0 ≤ Real.exp (-τ) := (Real.exp_pos _).le
      rcases hx with ⟨hx0, hx1⟩; exact ⟨by dsimp [γ]; nlinarith, by dsimp [γ]; nlinarith⟩
    have hcurve : IsIntegralCurveOn γ (fun _ y ↦ w y) (uIcc 0 t) :=
      fun τ _ ↦ (hγ_deriv τ).hasDerivWithinAt
    have heq := eq_normanFlow_of_mem_I I hI_ne hI_closed hI_conv w
      ⟨1, hw_lip.lipschitzOnWith⟩ hcurve le_rfl hγ_mem
    have hγ0 : γ 0 = x := by simp [γ]
    rw [hγ0] at heq; exact heq.symm
  -- Step 4: Almost-sure infinitely-often recurrence to `[1 / 4, 3 / 4]` at `θ = 1 / 2`.
  · intro x₀ hx₀
    let U : Set ℝ := Set.Icc (1 / 4 : ℝ) (3 / 4)
    refine markovChain_ae_frequently_mem_of_uniform_reach (bushMostellerKernel (1 / 2))
      isClosed_Icc.measurableSet isClosed_Icc.measurableSet ?_ ?_ hx₀
    · exact fun _ hx ↦ bushMostellerKernel_ae_mem_Icc ⟨by norm_num, by norm_num⟩ hx
    · refine ⟨1, 1 / 2, by norm_num, fun x hx ↦ ?_⟩; rcases hx with ⟨hx0, hx1⟩
      have h1 : (TauCeti.Probability.markovChainLaw (Measure.dirac x)
          (bushMostellerKernel (1 / 2))).map (fun ω ↦ ω 1) =
          bushMostellerKernel (1 / 2) x := by
        rw [Measure.markovChainLaw_map_eval, pow_one, Measure.dirac_bind (Kernel.measurable _)]
      have hU_meas : MeasurableSet U := isClosed_Icc.measurableSet
      have h_eq : TauCeti.Probability.markovChainLaw (Measure.dirac x)
          (bushMostellerKernel (1 / 2)) {ω | ω 1 ∈ U} =
          bushMostellerKernel (1 / 2) x U := by
        rw [← h1, Measure.map_apply (measurable_pi_apply 1) hU_meas]; rfl
      rw [h_eq, bushMostellerKernel_apply]
      simp only [FunLike.coe_add, Pi.add_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        Measure.dirac_apply' _ hU_meas]
      have hhalf : ENNReal.ofReal (1 / 2) = (1 / 2 : ℝ≥0∞) := by
        rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
      rw [hhalf]
      rcases le_or_gt x (1 / 2) with hle | hgt
      · have hin : x + (1 / 2 : ℝ) * (1 - x) ∈ U := ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_mem hin, Pi.one_apply, mul_one]; exact le_self_add
      · have hin : x - (1 / 2 : ℝ) * x ∈ U := ⟨by linarith, by linarith⟩
        rw [Set.indicator_of_mem hin, Pi.one_apply, mul_one]; exact le_add_self

end BushMosteller

end PaperLib.ProbabilityTheory
