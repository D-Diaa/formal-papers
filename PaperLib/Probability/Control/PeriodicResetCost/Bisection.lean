module

public import PaperLib.Probability.Control.PeriodicResetCost.Bellman

import Mathlib.MeasureTheory.Integral.Prod

/-!
# Monotone Bracket Bisection and Measurable Bellman-Optimal Policy Selection

This module develops two algorithmic and measurable-selection companions to the coupled backward
Bellman recursion in `PaperLib.Probability.Control.PeriodicResetCost.Bellman`:

1. **Exponential monotone bracket bisection**: upper bracket bound
   `ProbabilityTheory.resetBisectionUpper`, bisection step `ProbabilityTheory.resetBisectionStep`,
   iterated brackets `ProbabilityTheory.resetBisectionIter`, and midpoints
   `ProbabilityTheory.resetBisectionMidpoint`. Proves the sign equivalences
   `ProbabilityTheory.resetScalarMap_lt_self_iff` and
   `ProbabilityTheory.self_le_resetScalarMap_iff`, the bracket invariants
   `ProbabilityTheory.resetBisectionIter_fst_le_optimalResetScalar` and
   `ProbabilityTheory.optimalResetScalar_le_resetBisectionIter_snd`, exact width halving
   `ProbabilityTheory.resetBisectionIter_width`, and exponential uniform approximation of both
   $J_0^*$ and $J(x, t)$.
2. **Leftmost unit-interval minimizer and measurable Bellman-optimal policy selection**:
   leftmost continuous minimizer `ProbabilityTheory.leftmostUnitMinimizer` and nonnegative
   setup-cost jump minimizer `ProbabilityTheory.leftmostUnitJumpMinimizer` on $[0, 1]$, continuity
   of compact parametric infima `ProbabilityTheory.continuousOn_sInf_Icc`, subspace measurability
   `ProbabilityTheory.measurable_leftmostUnitMinimizer_subtype` and
   `ProbabilityTheory.measurable_leftmostUnitJumpMinimizer_subtype`, continuity-to-measurability
   bridges for `HasMeasurableBackwardValue`, and existence of admissible Bellman-optimal stationary
   Markov policies `ProbabilityTheory.exists_isBellmanOptimalResetPolicy_of_unitInterval` and
   `ProbabilityTheory.exists_isBellmanOptimalResetPolicy_of_unitInterval_jump`.

## Main declarations

* `ProbabilityTheory.resetBisectionUpper`, `ProbabilityTheory.resetBisectionStep`,
  `ProbabilityTheory.resetBisectionIter`, `ProbabilityTheory.resetBisectionMidpoint`:
  monotone bracket bisection definitions.
* `ProbabilityTheory.resetScalarMap_lt_self_iff`,
  `ProbabilityTheory.self_le_resetScalarMap_iff`,
  `ProbabilityTheory.resetScalarMap_le_self_iff`,
  `ProbabilityTheory.resetBisectionUpper_nonneg`,
  `ProbabilityTheory.optimalResetScalar_le_resetBisectionUpper`,
  `ProbabilityTheory.resetBisectionIter_fst_le_optimalResetScalar`,
  `ProbabilityTheory.optimalResetScalar_le_resetBisectionIter_snd`,
  `ProbabilityTheory.resetBisectionIter_width`,
  `ProbabilityTheory.exists_resetBisectionIter_width_le`,
  `ProbabilityTheory.abs_resetBisectionMidpoint_sub_optimalResetScalar_le`,
  `ProbabilityTheory.abs_backwardResetValue_midpoint_sub_optimalResetValue_le`,
  `ProbabilityTheory.abs_resetBisectionMidpoint_sub_optimalResetScalar_le_half`,
  `ProbabilityTheory.abs_backwardResetValue_midpoint_sub_optimalResetValue_le_half`:
  bisection correctness, width halving, and approximation bounds.
* `ProbabilityTheory.leftmostUnitMinimizer`, `ProbabilityTheory.leftmostUnitJumpMinimizer`:
  leftmost unit-interval minimizer and setup-cost jump minimizer.
* `ProbabilityTheory.leftmostUnitMinimizer_mem_Icc`,
  `ProbabilityTheory.leftmostUnitMinimizer_eq_sInf`,
  `ProbabilityTheory.isLeast_leftmostUnitMinimizer`,
  `ProbabilityTheory.leftmostUnitMinimizer_le_iff`,
  `ProbabilityTheory.continuousOn_sInf_compact`,
  `ProbabilityTheory.continuousOn_sInf_Icc`,
  `ProbabilityTheory.measurable_leftmostUnitMinimizer_subtype`,
  `ProbabilityTheory.leftmostUnitJumpMinimizer_mem_Icc`,
  `ProbabilityTheory.isLeast_leftmostUnitJumpMinimizer`,
  `ProbabilityTheory.sInf_unitJump_eq_min`,
  `ProbabilityTheory.continuousOn_sInf_unitJump`,
  `ProbabilityTheory.measurable_leftmostUnitJumpMinimizer_subtype`:
  parametric minimization, continuity, and subspace measurability.
* `ProbabilityTheory.hasMeasurableBackwardValue_of_continuousOn`,
  `ProbabilityTheory.continuousOn_backwardResetValue_of_unitInterval`,
  `ProbabilityTheory.hasMeasurableBackwardValue_of_unitInterval`,
  `ProbabilityTheory.continuousOn_backwardResetValue_of_unitInterval_jump`,
  `ProbabilityTheory.hasMeasurableBackwardValue_of_unitInterval_jump`,
  `ProbabilityTheory.exists_isBellmanOptimalResetPolicy_of_unitInterval`,
  `ProbabilityTheory.exists_isBellmanOptimalResetPolicy_of_unitInterval_jump`:
  continuity-to-measurability bridges and measurable Bellman-optimal stationary policy existence.
* `ProbabilityTheory.exists_bisection_and_unitInterval_policy_real`: positive non-vacuity witness
  on $\mathbb{R}$.
-/

@[expose] public section

namespace ProbabilityTheory

section MonotoneBracketBisection

open MeasureTheory

variable {X U W : Type*} [MeasurableSpace W]

/-- Initial upper bisection bracket bound
$\overline{J}_0 = (1 - \gamma)^{-1} \inf_{u \in \mathcal{U}_0(\zeta, 0)}
\int_W (g(\zeta, 0, u, w) + \gamma \bar{s}(h(\zeta, 0, u, w), 1))\,\mathrm{d}\mu(w)$. -/
noncomputable def resetBisectionUpper (μ : Measure W) (ζ : X) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) : ℝ :=
  (1 - γ)⁻¹ *
    sInf ((fun u ↦ ∫ w, (g ζ 0 u w + γ * expectedResetCost μ s (h ζ 0 u w) 1) ∂μ) '' U₀ ζ 0)

/-- Definitional formula for `resetBisectionUpper`. -/
lemma resetBisectionUpper_def (μ : Measure W) (ζ : X) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) :
    resetBisectionUpper μ ζ γ U₀ h g s =
      (1 - γ)⁻¹ *
        sInf ((fun u ↦ ∫ w, (g ζ 0 u w + γ * expectedResetCost μ s (h ζ 0 u w) 1) ∂μ) ''
          U₀ ζ 0) := rfl

/-- One step of monotone bracket bisection on $[a, b]$ using the midpoint test
$\Psi((a + b) / 2) < (a + b) / 2$. -/
noncomputable def resetBisectionStep (μ : Measure W) (ζ : X) (k : ℕ) (γ : ℝ)
    (U₀ : X → ℕ → Set U) (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ)
    (s : X → ℕ → W → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  let c := (p.1 + p.2) / 2
  if resetScalarMap μ ζ k γ U₀ h g s c < c then (p.1, c) else (c, p.2)

/-- Evaluation formula for `resetBisectionStep`. -/
lemma resetBisectionStep_apply (μ : Measure W) (ζ : X) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (p : ℝ × ℝ) :
    resetBisectionStep μ ζ k γ U₀ h g s p =
      if resetScalarMap μ ζ k γ U₀ h g s ((p.1 + p.2) / 2) < (p.1 + p.2) / 2 then
        (p.1, (p.1 + p.2) / 2)
      else ((p.1 + p.2) / 2, p.2) := rfl

/-- The $m$-th bisection bracket $(a_m, b_m)$ starting from $(0, \overline{J}_0)$. -/
noncomputable def resetBisectionIter (μ : Measure W) (ζ : X) (k : ℕ) (γ : ℝ)
    (U₀ : X → ℕ → Set U) (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ)
    (s : X → ℕ → W → ℝ) (m : ℕ) : ℝ × ℝ :=
  (resetBisectionStep μ ζ k γ U₀ h g s)^[m] (0, resetBisectionUpper μ ζ γ U₀ h g s)

/-- Base case of `resetBisectionIter` at `m = 0`. -/
@[simp, grind =]
lemma resetBisectionIter_zero (μ : Measure W) (ζ : X) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) :
    resetBisectionIter μ ζ k γ U₀ h g s 0 = (0, resetBisectionUpper μ ζ γ U₀ h g s) := rfl

/-- Step recursion of `resetBisectionIter` at `m + 1`. -/
@[simp, grind =]
lemma resetBisectionIter_succ (μ : Measure W) (ζ : X) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (m : ℕ) :
    resetBisectionIter μ ζ k γ U₀ h g s (m + 1) =
      resetBisectionStep μ ζ k γ U₀ h g s (resetBisectionIter μ ζ k γ U₀ h g s m) :=
  Function.iterate_succ_apply' _ m _

/-- Midpoint estimate $c_m = (a_m + b_m) / 2$ of the $m$-th bisection bracket. -/
noncomputable def resetBisectionMidpoint (μ : Measure W) (ζ : X) (k : ℕ) (γ : ℝ)
    (U₀ : X → ℕ → Set U) (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ)
    (s : X → ℕ → W → ℝ) (m : ℕ) : ℝ :=
  ((resetBisectionIter μ ζ k γ U₀ h g s m).1 + (resetBisectionIter μ ζ k γ U₀ h g s m).2) / 2

/-- Definitional formula for `resetBisectionMidpoint`. -/
lemma resetBisectionMidpoint_def (μ : Measure W) (ζ : X) (k : ℕ) (γ : ℝ) (U₀ : X → ℕ → Set U)
    (h : X → ℕ → U → W → X) (g : X → ℕ → U → W → ℝ) (s : X → ℕ → W → ℝ) (m : ℕ) :
    resetBisectionMidpoint μ ζ k γ U₀ h g s m =
      ((resetBisectionIter μ ζ k γ U₀ h g s m).1 +
        (resetBisectionIter μ ζ k γ U₀ h g s m).2) / 2 := rfl

variable [MeasurableSpace X] [MeasurableSpace U]
variable {μ : Measure W} [IsProbabilityMeasure μ] {S : Set X} {ζ : X} {k : ℕ} {γ : ℝ}
  {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ}

/-- Strict bisection test equivalence: $\Psi(J_0) < J_0 \iff J_0^* < J_0$. -/
theorem resetScalarMap_lt_self_iff (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (J₀ : ℝ) :
    resetScalarMap μ ζ k γ U₀ h g s J₀ < J₀ ↔ optimalResetScalar μ ζ k γ U₀ h g s < J₀ := by
  set Jstar := optimalResetScalar μ ζ k γ U₀ h g s
  have hfix := resetScalarMap_optimalResetScalar hζ hk hγ0 hγ1 hm hb hmv
  have hdist := (contractingWith_resetScalarMap hζ hk hγ0 hγ1 hm hb hmv).dist_le_mul J₀ Jstar
  rw [Real.dist_eq, Real.dist_eq, hfix] at hdist
  change |resetScalarMap μ ζ k γ U₀ h g s J₀ - Jstar| ≤ γ * |J₀ - Jstar| at hdist
  constructor
  · intro hlt
    by_contra hle
    push Not at hle
    have habs : |J₀ - Jstar| = Jstar - J₀ := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]
    rw [habs] at hdist
    have h1 := (abs_sub_le_iff.mp hdist).2
    nlinarith
  · intro hlt
    rw [abs_of_pos (by linarith : 0 < J₀ - Jstar)] at hdist
    have h1 := (abs_sub_le_iff.mp hdist).1
    nlinarith

/-- Non-strict bisection test equivalence: $J_0 \le \Psi(J_0) \iff J_0 \le J_0^*$. -/
theorem self_le_resetScalarMap_iff (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (J₀ : ℝ) :
    J₀ ≤ resetScalarMap μ ζ k γ U₀ h g s J₀ ↔ J₀ ≤ optimalResetScalar μ ζ k γ U₀ h g s := by
  rw [← not_lt, ← not_lt, resetScalarMap_lt_self_iff hζ hk hγ0 hγ1 hm hb hmv]

/-- Non-strict upper test equivalence: $\Psi(J_0) \le J_0 \iff J_0^* \le J_0$. -/
theorem resetScalarMap_le_self_iff (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (J₀ : ℝ) :
    resetScalarMap μ ζ k γ U₀ h g s J₀ ≤ J₀ ↔ optimalResetScalar μ ζ k γ U₀ h g s ≤ J₀ := by
  set Jstar := optimalResetScalar μ ζ k γ U₀ h g s
  have hfix := resetScalarMap_optimalResetScalar hζ hk hγ0 hγ1 hm hb hmv
  have hdist := (contractingWith_resetScalarMap hζ hk hγ0 hγ1 hm hb hmv).dist_le_mul J₀ Jstar
  rw [Real.dist_eq, Real.dist_eq, hfix] at hdist
  change |resetScalarMap μ ζ k γ U₀ h g s J₀ - Jstar| ≤ γ * |J₀ - Jstar| at hdist
  constructor
  · intro hle
    by_contra hlt
    push Not at hlt
    have habs : |J₀ - Jstar| = Jstar - J₀ := by rw [abs_sub_comm, abs_of_pos (by linarith)]
    rw [habs] at hdist
    have h1 := (abs_sub_le_iff.mp hdist).2
    nlinarith
  · intro hle
    rw [abs_of_nonneg (by linarith : 0 ≤ J₀ - Jstar)] at hdist
    have h1 := (abs_sub_le_iff.mp hdist).1
    nlinarith

/-- Measurability of $x \mapsto \bar{s}(x, t)$ under joint measurability of $s$. -/
lemma measurable_expectedResetCost (hm : IsMeasurablePeriodicReset S k U₀ h g s) (t : ℕ) :
    Measurable (fun x : X ↦ expectedResetCost μ s x t) := by
  have hs_meas : Measurable (fun p : X × W ↦ s p.1 t p.2) :=
    hm.2.2.1.comp (measurable_fst.prodMk (measurable_const.prodMk measurable_snd))
  exact hs_meas.stronglyMeasurable.integral_prod_right'.measurable

omit [IsProbabilityMeasure μ] in
/-- Nonnegativity $0 \le \overline{J}_0$ of the initial upper bisection bracket bound. -/
theorem resetBisectionUpper_nonneg (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) :
    0 ≤ resetBisectionUpper μ ζ γ U₀ h g s := by
  refine mul_nonneg (inv_nonneg.mpr (by linarith))
    (le_csInf ((hm.2.2.2.2.2.1 ζ hζ 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hk)).image _) ?_)
  rintro _ ⟨u, _, rfl⟩
  exact integral_nonneg fun w ↦ add_nonneg (hm.2.2.2.1 _ _ _ _)
    (mul_nonneg hγ0 (expectedResetCost_nonneg hm.2.2.2.2.1 _ 1))

/-- Upper bracket bound $J_0^* \le \overline{J}_0$. -/
theorem optimalResetScalar_le_resetBisectionUpper (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) :
    optimalResetScalar μ ζ k γ U₀ h g s ≤ resetBisectionUpper μ ζ γ U₀ h g s := by
  have hk0 : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  set Jbar := resetBisectionUpper μ ζ γ U₀ h g s
  rw [← resetScalarMap_le_self_iff hζ hk hγ0 hγ1 hm hb hmv]
  have h1γ : 0 < 1 - γ := by linarith
  suffices hsub : resetScalarMap μ ζ k γ U₀ h g s Jbar - γ * Jbar ≤ (1 - γ) * Jbar by linarith
  have hmul_eq : (1 - γ) * Jbar =
      sInf ((fun u ↦ ∫ w, (g ζ 0 u w + γ * expectedResetCost μ s (h ζ 0 u w) 1) ∂μ) ''
        U₀ ζ 0) := by
    dsimp only [Jbar, resetBisectionUpper]
    rw [← mul_assoc, mul_inv_cancel₀ h1γ.ne', one_mul]
  rw [hmul_eq]
  refine le_csInf ((hm.2.2.2.2.2.1 ζ hζ 0 hk0).image _) ?_
  rintro _ ⟨u, hu, rfl⟩
  rw [sub_le_iff_le_add]
  have hinf := csInf_le (bddBelow_resetBellmanQ_backward hγ0 hγ1 hm hb hmv Jbar hζ hk0)
    ⟨u, hu, rfl⟩
  dsimp only at hinf ⊢
  refine le_trans hinf ?_
  rcases hb with ⟨C, hC, hg_bnd, hs_bnd⟩
  have hs_meas : Measurable (fun x : S ↦ expectedResetCost μ s x.1 1) :=
    (measurable_expectedResetCost (μ := μ) hm 1).comp measurable_subtype_coe
  have hs_bnd1 : ∀ y ∈ S, |expectedResetCost μ s y 1| ≤ C := fun y hy ↦ by
    rw [abs_of_nonneg (expectedResetCost_nonneg hm.2.2.2.2.1 y 1)]
    exact (hs_bnd y hy 1 hk).2
  have hs_int : Integrable (fun w : W ↦ expectedResetCost μ s (h ζ 0 u w) 1) μ :=
    integrable_transition_of_subspace_measurable_bounded (μ := μ) hm hs_meas hs_bnd1 hζ hk0 hu
  have hR_int : Integrable (fun w : W ↦ g ζ 0 u w + γ * expectedResetCost μ s (h ζ 0 u w) 1) μ :=
    (hg_bnd ζ hζ 0 hk0 u hu).1.add (hs_int.const_mul γ)
  have hL_int := integrable_resetBellmanQ_backward hγ0 hγ1 hm ⟨C, hC, hg_bnd, hs_bnd⟩ hmv Jbar
    hζ hk0 hu
  have hadd : (∫ w, (g ζ 0 u w + γ * expectedResetCost μ s (h ζ 0 u w) 1) ∂μ) + γ * Jbar =
      ∫ w, ((g ζ 0 u w + γ * expectedResetCost μ s (h ζ 0 u w) 1) + γ * Jbar) ∂μ := by
    rw [integral_add hR_int (integrable_const _)]; simp
  rw [resetBellmanQ_apply, hadd]
  refine integral_mono hL_int (hR_int.add (integrable_const _)) fun w ↦ ?_
  nlinarith [backwardResetValue_le_add_expectedResetCost μ k γ U₀ h g s Jbar (h ζ 0 u w) 1]

private lemma resetBisectionIter_bounds (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) :
    ∀ m : ℕ, (resetBisectionIter μ ζ k γ U₀ h g s m).1 ≤ optimalResetScalar μ ζ k γ U₀ h g s ∧
      optimalResetScalar μ ζ k γ U₀ h g s ≤ (resetBisectionIter μ ζ k γ U₀ h g s m).2
  | 0 => ⟨optimalResetScalar_nonneg hζ hk hγ0 hγ1 hm hb hmv,
      optimalResetScalar_le_resetBisectionUpper hζ hk hγ0 hγ1 hm hb hmv⟩
  | m + 1 => by
    obtain ⟨hlo, hhi⟩ := resetBisectionIter_bounds hζ hk hγ0 hγ1 hm hb hmv m
    rw [resetBisectionIter_succ, resetBisectionStep_apply]
    split_ifs with hlt
    · exact ⟨hlo, le_of_lt ((resetScalarMap_lt_self_iff hζ hk hγ0 hγ1 hm hb hmv _).mp hlt)⟩
    · exact ⟨(self_le_resetScalarMap_iff hζ hk hγ0 hγ1 hm hb hmv _).mp (not_lt.mp hlt), hhi⟩

/-- Lower bracket invariant $a_m \le J_0^*$ for all $m \in \mathbb{N}$. -/
theorem resetBisectionIter_fst_le_optimalResetScalar (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (m : ℕ) :
    (resetBisectionIter μ ζ k γ U₀ h g s m).1 ≤ optimalResetScalar μ ζ k γ U₀ h g s :=
  (resetBisectionIter_bounds hζ hk hγ0 hγ1 hm hb hmv m).1

/-- Upper bracket invariant $J_0^* \le b_m$ for all $m \in \mathbb{N}$. -/
theorem optimalResetScalar_le_resetBisectionIter_snd (hζ : ζ ∈ S) (hk : 1 ≤ k) (hγ0 : 0 ≤ γ)
    (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (m : ℕ) :
    optimalResetScalar μ ζ k γ U₀ h g s ≤ (resetBisectionIter μ ζ k γ U₀ h g s m).2 :=
  (resetBisectionIter_bounds hζ hk hγ0 hγ1 hm hb hmv m).2

omit [MeasurableSpace X] [MeasurableSpace U] [IsProbabilityMeasure μ] in
/-- Exact exponential width halving $b_m - a_m = \overline{J}_0 / 2^m$. -/
theorem resetBisectionIter_width (m : ℕ) :
    (resetBisectionIter μ ζ k γ U₀ h g s m).2 - (resetBisectionIter μ ζ k γ U₀ h g s m).1 =
      resetBisectionUpper μ ζ γ U₀ h g s / (2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [resetBisectionIter_succ, resetBisectionStep_apply, pow_succ, ← div_div]
    split_ifs <;> (dsimp only; linarith)

omit [MeasurableSpace X] [MeasurableSpace U] [IsProbabilityMeasure μ] in
/-- For any $\varepsilon > 0$, there exists $m \in \mathbb{N}$ with $b_m - a_m \le \varepsilon$. -/
theorem exists_resetBisectionIter_width_le {ε : ℝ} (hε : 0 < ε) :
    ∃ m : ℕ, (resetBisectionIter μ ζ k γ U₀ h g s m).2 -
        (resetBisectionIter μ ζ k γ U₀ h g s m).1 ≤ ε := by
  have hlim : Filter.Tendsto
      (fun m : ℕ ↦ resetBisectionUpper μ ζ γ U₀ h g s * ((1 / 2 : ℝ) ^ m))
      Filter.atTop (nhds (resetBisectionUpper μ ζ γ U₀ h g s * 0)) :=
    tendsto_const_nhds.mul (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
  rw [mul_zero] at hlim
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hlim ε hε)
  refine ⟨m, ?_⟩
  rw [resetBisectionIter_width, div_eq_mul_inv, ← inv_pow, ← one_div]
  have h1 := hm m le_rfl
  rw [Real.dist_eq, sub_zero] at h1
  exact le_trans (le_abs_self _) h1.le

/-- Midpoint scalar error bound $|c_m - J_0^*| \le \overline{J}_0 / 2^{m + 1}$. -/
theorem abs_resetBisectionMidpoint_sub_optimalResetScalar_le (hζ : ζ ∈ S) (hk : 1 ≤ k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (m : ℕ) :
    |resetBisectionMidpoint μ ζ k γ U₀ h g s m - optimalResetScalar μ ζ k γ U₀ h g s| ≤
      resetBisectionUpper μ ζ γ U₀ h g s / (2 : ℝ) ^ (m + 1) := by
  have hlo := resetBisectionIter_fst_le_optimalResetScalar hζ hk hγ0 hγ1 hm hb hmv m
  have hhi := optimalResetScalar_le_resetBisectionIter_snd hζ hk hγ0 hγ1 hm hb hmv m
  have hw := resetBisectionIter_width (μ := μ) (ζ := ζ) (k := k) (γ := γ) (U₀ := U₀) (h := h)
    (g := g) (s := s) m
  rw [resetBisectionMidpoint_def, pow_succ, ← div_div]
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

/-- Uniform state-age value approximation $|\widetilde{J}_{c_m}(x, t) - J(x, t)| \le
\overline{J}_0 / 2^{m + 1}$ for all $x \in S$ and $t \le k$. -/
theorem abs_backwardResetValue_midpoint_sub_optimalResetValue_le (hζ : ζ ∈ S) (hk : 1 ≤ k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) (m : ℕ) {x : X} (hx : x ∈ S) {t : ℕ}
    (ht : t ≤ k) :
    |backwardResetValue μ k γ U₀ h g s (resetBisectionMidpoint μ ζ k γ U₀ h g s m) x t -
        optimalResetValue μ ζ k γ U₀ h g s x t| ≤
      resetBisectionUpper μ ζ γ U₀ h g s / (2 : ℝ) ^ (m + 1) :=
  le_trans (abs_backwardResetValue_sub_le hγ0 hγ1 hm hb hmv hx ht _ _)
    (abs_resetBisectionMidpoint_sub_optimalResetScalar_le hζ hk hγ0 hγ1 hm hb hmv m)

/-- Stopping-criterion scalar bound $|c_m - J_0^*| \le \varepsilon / 2$ whenever
$b_m - a_m \le \varepsilon$. -/
theorem abs_resetBisectionMidpoint_sub_optimalResetScalar_le_half (hζ : ζ ∈ S) (hk : 1 ≤ k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {m : ℕ} {ε : ℝ}
    (hw : (resetBisectionIter μ ζ k γ U₀ h g s m).2 -
      (resetBisectionIter μ ζ k γ U₀ h g s m).1 ≤ ε) :
    |resetBisectionMidpoint μ ζ k γ U₀ h g s m - optimalResetScalar μ ζ k γ U₀ h g s| ≤ ε / 2 := by
  have h1 := abs_resetBisectionMidpoint_sub_optimalResetScalar_le hζ hk hγ0 hγ1 hm hb hmv m
  rw [resetBisectionIter_width] at hw
  rw [pow_succ, ← div_div] at h1
  linarith

/-- Stopping-criterion uniform value bound $|\widetilde{J}_{c_m}(x, t) - J(x, t)| \le
\varepsilon / 2$ whenever $b_m - a_m \le \varepsilon$. -/
theorem abs_backwardResetValue_midpoint_sub_optimalResetValue_le_half (hζ : ζ ∈ S) (hk : 1 ≤ k)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s) {m : ℕ} {ε : ℝ}
    (hw : (resetBisectionIter μ ζ k γ U₀ h g s m).2 -
      (resetBisectionIter μ ζ k γ U₀ h g s m).1 ≤ ε)
    {x : X} (hx : x ∈ S) {t : ℕ} (ht : t ≤ k) :
    |backwardResetValue μ k γ U₀ h g s (resetBisectionMidpoint μ ζ k γ U₀ h g s m) x t -
        optimalResetValue μ ζ k γ U₀ h g s x t| ≤ ε / 2 :=
  le_trans (abs_backwardResetValue_sub_le hγ0 hγ1 hm hb hmv hx ht _ _)
    (abs_resetBisectionMidpoint_sub_optimalResetScalar_le_half hζ hk hγ0 hγ1 hm hb hmv hw)

end MonotoneBracketBisection

section LeftmostUnitMinimizer

open MeasureTheory Filter Topology

variable {X : Type*}

/-- Leftmost minimizer $\theta^*(x) = \inf\{\theta \in [0, 1] : q(x, \theta) =
\inf_{\vartheta \in [0, 1]} q(x, \vartheta)\}$ on the unit interval. -/
noncomputable def leftmostUnitMinimizer (q : X → ℝ → ℝ) (x : X) : ℝ :=
  sInf {θ ∈ Set.Icc (0 : ℝ) 1 | q x θ = sInf (q x '' Set.Icc (0 : ℝ) 1)}

/-- Definitional formula for `leftmostUnitMinimizer`. -/
lemma leftmostUnitMinimizer_def (q : X → ℝ → ℝ) (x : X) :
    leftmostUnitMinimizer q x =
      sInf {θ ∈ Set.Icc (0 : ℝ) 1 | q x θ = sInf (q x '' Set.Icc (0 : ℝ) 1)} := rfl

/-- Leftmost minimizer on $[0, 1]$ under a nonnegative setup-cost jump $K \ge 0$ for $\theta > 0$,
preferring $\theta = 0$ on ties. -/
noncomputable def leftmostUnitJumpMinimizer (q₀ : X → ℝ → ℝ) (K : ℝ) (x : X) : ℝ :=
  if q₀ x 0 ≤ sInf (q₀ x '' Set.Icc (0 : ℝ) 1) + K then 0 else leftmostUnitMinimizer q₀ x

/-- Definitional formula for `leftmostUnitJumpMinimizer`. -/
lemma leftmostUnitJumpMinimizer_def (q₀ : X → ℝ → ℝ) (K : ℝ) (x : X) :
    leftmostUnitJumpMinimizer q₀ K x =
      if q₀ x 0 ≤ sInf (q₀ x '' Set.Icc (0 : ℝ) 1) + K then 0
      else leftmostUnitMinimizer q₀ x := rfl

private lemma leftmostUnitMinimizer_mem_set {q : X → ℝ → ℝ} {x : X}
    (hqx : ContinuousOn (q x) (Set.Icc (0 : ℝ) 1)) :
    leftmostUnitMinimizer q x ∈
      {θ ∈ Set.Icc (0 : ℝ) 1 | q x θ = sInf (q x '' Set.Icc (0 : ℝ) 1)} := by
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr zero_le_one) hqx
  have hleast : IsLeast (q x '' Set.Icc (0 : ℝ) 1) (q x θ₀) :=
    ⟨⟨θ₀, hθ₀_mem, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hθ₀_min hθ⟩
  exact (hqx.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton).csInf_mem
    ⟨θ₀, hθ₀_mem, hleast.csInf_eq.symm⟩ ⟨0, fun _ hθ ↦ hθ.1.1⟩

/-- The leftmost minimizer $\theta^*(x)$ belongs to $[0, 1]$ whenever $q(x, \cdot)$ is continuous
on $[0, 1]$. -/
theorem leftmostUnitMinimizer_mem_Icc {q : X → ℝ → ℝ} {x : X}
    (hqx : ContinuousOn (q x) (Set.Icc (0 : ℝ) 1)) :
    leftmostUnitMinimizer q x ∈ Set.Icc (0 : ℝ) 1 :=
  (leftmostUnitMinimizer_mem_set hqx).1

/-- Attainment $q(x, \theta^*(x)) = \inf_{\theta \in [0, 1]} q(x, \theta)$ for continuous
$q(x, \cdot)$ on $[0, 1]$. -/
theorem leftmostUnitMinimizer_eq_sInf {q : X → ℝ → ℝ} {x : X}
    (hqx : ContinuousOn (q x) (Set.Icc (0 : ℝ) 1)) :
    q x (leftmostUnitMinimizer q x) = sInf (q x '' Set.Icc (0 : ℝ) 1) :=
  (leftmostUnitMinimizer_mem_set hqx).2

/-- `IsLeast` attainment of `leftmostUnitMinimizer` on $[0, 1]$. -/
theorem isLeast_leftmostUnitMinimizer {q : X → ℝ → ℝ} {x : X}
    (hqx : ContinuousOn (q x) (Set.Icc (0 : ℝ) 1)) :
    IsLeast (q x '' Set.Icc (0 : ℝ) 1) (q x (leftmostUnitMinimizer q x)) := by
  have hmem := leftmostUnitMinimizer_mem_set hqx
  have hbdd : BddBelow (q x '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hqx).bddBelow
  refine ⟨⟨leftmostUnitMinimizer q x, hmem.1, rfl⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  rw [hmem.2]; exact csInf_le hbdd ⟨θ, hθ, rfl⟩

/-- Sublevel equivalence $\theta^*(x) \le a \iff \inf_{\vartheta \in [0, a]} q(x, \vartheta) \le
\inf_{\vartheta \in [0, 1]} q(x, \vartheta)$ for $a \in [0, 1]$. -/
theorem leftmostUnitMinimizer_le_iff {q : X → ℝ → ℝ} {x : X}
    (hqx : ContinuousOn (q x) (Set.Icc (0 : ℝ) 1)) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    leftmostUnitMinimizer q x ≤ a ↔
      sInf (q x '' Set.Icc (0 : ℝ) a) ≤ sInf (q x '' Set.Icc (0 : ℝ) 1) := by
  have hmem := leftmostUnitMinimizer_mem_set hqx
  have hbdd1 : BddBelow (q x '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hqx).bddBelow
  have hsub : Set.Icc (0 : ℝ) a ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_right ha.2
  constructor
  · intro hle
    rw [← hmem.2]
    exact csInf_le (hbdd1.mono (Set.image_mono hsub))
      ⟨leftmostUnitMinimizer q x, ⟨hmem.1.1, hle⟩, rfl⟩
  · intro hle
    obtain ⟨θ₁, hθ₁_mem, hθ₁_min⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.mpr ha.1) (hqx.mono hsub)
    have hleast : IsLeast (q x '' Set.Icc (0 : ℝ) a) (q x θ₁) :=
      ⟨⟨θ₁, hθ₁_mem, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hθ₁_min hθ⟩
    have hq_eq : q x θ₁ = sInf (q x '' Set.Icc (0 : ℝ) 1) :=
      le_antisymm (hleast.csInf_eq ▸ hle) (csInf_le hbdd1 ⟨θ₁, hsub hθ₁_mem, rfl⟩)
    exact le_trans (csInf_le ⟨0, fun _ hθ ↦ hθ.1.1⟩ ⟨hsub hθ₁_mem, hq_eq⟩) hθ₁_mem.2

/-- Continuity on $S$ of the parametric infimum $x \mapsto \inf_{\theta \in K} q(x, \theta)$ for
any nonempty compact $K \subseteq \mathbb{R}$ and jointly continuous $q$ on $S \times K$. -/
theorem continuousOn_sInf_compact [TopologicalSpace X] {S : Set X} {K : Set ℝ}
    (hK_comp : IsCompact K) (hK_ne : K.Nonempty) {q : X → ℝ → ℝ}
    (hq : ContinuousOn (fun p : X × ℝ ↦ q p.1 p.2) (S ×ˢ K)) :
    ContinuousOn (fun x ↦ sInf (q x '' K)) S := by
  classical
  intro x₀ hx₀
  rw [ContinuousWithinAt, Metric.tendsto_nhds]
  intro ε hε
  have hqx : ∀ x ∈ S, ContinuousOn (q x) K := fun x hx ↦
    hq.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨hx, hθ⟩
  obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ := hK_comp.exists_isMinOn hK_ne (hqx x₀ hx₀)
  have hleast₀ : IsLeast (q x₀ '' K) (q x₀ θ₀) :=
    ⟨⟨θ₀, hθ₀_mem, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hθ₀_min hθ⟩
  have hinf₀ : sInf (q x₀ '' K) = q x₀ θ₀ := hleast₀.csInf_eq
  have hU₁ : {x : X | q x θ₀ < q x₀ θ₀ + ε} ∈ 𝓝[S] x₀ :=
    ((hq.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, hθ₀_mem⟩)
      x₀ hx₀).preimage_mem_nhdsWithin
      (Iio_mem_nhds (by dsimp only [Function.comp_apply, id_eq]; linarith))
  have hcover : ∀ θ ∈ K, ∃ V : Set X, ∃ W : Set ℝ, IsOpen V ∧ x₀ ∈ V ∧ IsOpen W ∧ θ ∈ W ∧
      ∀ x ∈ V ∩ S, ∀ θ' ∈ W ∩ K, q x₀ θ - ε / 2 < q x θ' := by
    intro θ hθ
    have hmem : (fun p : X × ℝ ↦ q p.1 p.2) ⁻¹' Set.Ioi (q x₀ θ - ε / 2) ∈
        𝓝[S ×ˢ K] (x₀, θ) :=
      (hq (x₀, θ) ⟨hx₀, hθ⟩).preimage_mem_nhdsWithin (Ioi_mem_nhds (by linarith))
    rw [nhdsWithin_prod_eq, Filter.mem_prod_iff] at hmem
    rcases hmem with ⟨A, hA, B, hB, hAB⟩
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hA hB
    rcases hA with ⟨A', hA', hAsub⟩
    rcases hB with ⟨B', hB', hBsub⟩
    rcases mem_nhds_iff.mp hA' with ⟨V, hVA', hVopen, hx₀V⟩
    rcases mem_nhds_iff.mp hB' with ⟨W, hWB', hWopen, hθW⟩
    refine ⟨V, W, hVopen, hx₀V, hWopen, hθW, fun x hx θ' hθ' ↦ ?_⟩
    exact hAB (Set.mk_mem_prod (hAsub ⟨hVA' hx.1, hx.2⟩) (hBsub ⟨hWB' hθ'.1, hθ'.2⟩))
  choose V W hVopen hx₀V hWopen hθW hVW using hcover
  obtain ⟨t, ht_sub, ht_cov⟩ := hK_comp.elim_nhds_subcover
    (U := fun θ ↦ if hθ : θ ∈ K then W θ hθ else Set.univ)
    (fun θ hθ ↦ by simp only [hθ, ↓reduceDIte]; exact (hWopen θ hθ).mem_nhds (hθW θ hθ))
  have hU₂ : (⋂ θ ∈ t, if hθ : θ ∈ K then V θ hθ else Set.univ) ∈ 𝓝[S] x₀ := by
    refine nhdsWithin_le_nhds ((isOpen_biInter_finset fun θ _ ↦ ?_).mem_nhds ?_)
    · split_ifs with hθ <;> [exact hVopen θ hθ; exact isOpen_univ]
    · simp only [Set.mem_iInter]; intro θ _
      split_ifs with hθ <;> [exact hx₀V θ hθ; trivial]
  filter_upwards [hU₁, hU₂, self_mem_nhdsWithin] with x hxU₁ hxU₂ hxS
  rw [Real.dist_eq, abs_sub_lt_iff]
  have hbddx : BddBelow (q x '' K) := (hK_comp.image_of_continuousOn (hqx x hxS)).bddBelow
  constructor
  · have hle : sInf (q x '' K) ≤ q x θ₀ := csInf_le hbddx ⟨θ₀, hθ₀_mem, rfl⟩
    rw [hinf₀]; linarith [show q x θ₀ < q x₀ θ₀ + ε from hxU₁]
  · have hge : sInf (q x₀ '' K) - ε / 2 ≤ sInf (q x '' K) := by
      refine le_csInf (hK_ne.image _) ?_
      rintro _ ⟨θ', hθ'K, rfl⟩
      rcases Set.mem_iUnion₂.mp (ht_cov hθ'K) with ⟨θ, hθt, hθ'W⟩
      have hθK : θ ∈ K := ht_sub θ hθt
      simp only [hθK, ↓reduceDIte] at hθ'W
      have hxV : x ∈ V θ hθK := by
        simpa only [hθK, ↓reduceDIte] using Set.mem_iInter₂.mp hxU₂ θ hθt
      have hlt := hVW θ hθK x ⟨hxV, hxS⟩ θ' ⟨hθ'W, hθ'K⟩
      have hinf_le : sInf (q x₀ '' K) ≤ q x₀ θ := by rw [hinf₀]; exact hθ₀_min hθK
      linarith
    linarith

/-- Continuity on $S$ of $x \mapsto \inf_{\theta \in [0, 1]} q(x, \theta)$ for jointly continuous
$q$ on $S \times [0, 1]$. -/
theorem continuousOn_sInf_Icc [TopologicalSpace X] {S : Set X} {q : X → ℝ → ℝ}
    (hq : ContinuousOn (fun p : X × ℝ ↦ q p.1 p.2) (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn (fun x ↦ sInf (q x '' Set.Icc (0 : ℝ) 1)) S :=
  continuousOn_sInf_compact isCompact_Icc (Set.nonempty_Icc.mpr zero_le_one) hq

/-- Subspace measurability on $S$ of `leftmostUnitMinimizer q` when $q$ is continuous on
$S \times [0, 1]$. -/
theorem measurable_leftmostUnitMinimizer_subtype [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {S : Set X} {q : X → ℝ → ℝ}
    (hq : ContinuousOn (fun p : X × ℝ ↦ q p.1 p.2) (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    Measurable (fun x : S ↦ leftmostUnitMinimizer q x.1) := by
  have hqx : ∀ x : S, ContinuousOn (q x.1) (Set.Icc (0 : ℝ) 1) := fun x ↦
    hq.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨x.2, hθ⟩
  refine measurable_of_Iic fun a ↦ ?_
  by_cases ha0 : a < 0
  · have hempty : (fun x : S ↦ leftmostUnitMinimizer q x.1) ⁻¹' Set.Iic a = ∅ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_le]
      exact lt_of_lt_of_le ha0 (leftmostUnitMinimizer_mem_Icc (hqx x)).1
    rw [hempty]; exact MeasurableSet.empty
  · by_cases ha1 : 1 ≤ a
    · have huniv : (fun x : S ↦ leftmostUnitMinimizer q x.1) ⁻¹' Set.Iic a = Set.univ := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_univ, iff_true]
        exact le_trans (leftmostUnitMinimizer_mem_Icc (hqx x)).2 ha1
      rw [huniv]; exact MeasurableSet.univ
    · have ha : a ∈ Set.Icc (0 : ℝ) 1 := ⟨not_lt.mp ha0, le_of_not_ge ha1⟩
      have hset : (fun x : S ↦ leftmostUnitMinimizer q x.1) ⁻¹' Set.Iic a =
          {x : S | sInf (q x.1 '' Set.Icc (0 : ℝ) a) ≤ sInf (q x.1 '' Set.Icc (0 : ℝ) 1)} := by
        ext x; exact leftmostUnitMinimizer_le_iff (hqx x) ha
      rw [hset]
      have hc1 : Continuous (fun x : S ↦ sInf (q x.1 '' Set.Icc (0 : ℝ) 1)) :=
        continuousOn_iff_continuous_domRestrict.mp (continuousOn_sInf_Icc hq)
      have hca : Continuous (fun x : S ↦ sInf (q x.1 '' Set.Icc (0 : ℝ) a)) :=
        continuousOn_iff_continuous_domRestrict.mp
          (continuousOn_sInf_compact isCompact_Icc (Set.nonempty_Icc.mpr ha.1)
            (hq.mono (Set.prod_mono_right (Set.Icc_subset_Icc_right ha.2))))
      exact (isClosed_le hca hc1).measurableSet

/-- Membership $\theta^*_K(x) \in [0, 1]$ for `leftmostUnitJumpMinimizer`. -/
theorem leftmostUnitJumpMinimizer_mem_Icc {q₀ : X → ℝ → ℝ} {K : ℝ} {x : X}
    (hqx : ContinuousOn (q₀ x) (Set.Icc (0 : ℝ) 1)) :
    leftmostUnitJumpMinimizer q₀ K x ∈ Set.Icc (0 : ℝ) 1 := by
  rw [leftmostUnitJumpMinimizer_def]
  split_ifs <;> [exact ⟨le_rfl, zero_le_one⟩; exact leftmostUnitMinimizer_mem_Icc hqx]

private lemma unitJumpMinimizer_value_eq_min {q₀ : X → ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) {x : X}
    (hqx : ContinuousOn (q₀ x) (Set.Icc (0 : ℝ) 1)) :
    q₀ x (leftmostUnitJumpMinimizer q₀ K x) +
      (if 0 < leftmostUnitJumpMinimizer q₀ K x then K else 0) =
      min (q₀ x 0) (sInf (q₀ x '' Set.Icc (0 : ℝ) 1) + K) := by
  rw [leftmostUnitJumpMinimizer_def]
  by_cases hle : q₀ x 0 ≤ sInf (q₀ x '' Set.Icc (0 : ℝ) 1) + K
  · simp [hle]
  · simp only [hle, ↓reduceIte]
    by_cases hpos : 0 < leftmostUnitMinimizer q₀ x
    · simp only [hpos, ↓reduceIte]
      rw [leftmostUnitMinimizer_eq_sInf hqx, min_eq_right (le_of_not_ge hle)]
    · exfalso
      have h0 : leftmostUnitMinimizer q₀ x = 0 :=
        le_antisymm (not_lt.mp hpos) (leftmostUnitMinimizer_mem_Icc hqx).1
      have heq := leftmostUnitMinimizer_eq_sInf hqx
      rw [h0] at heq; linarith [hK]

/-- `IsLeast` attainment of `leftmostUnitJumpMinimizer` under a nonnegative setup-cost jump
$K \ge 0$ at $\theta > 0$. -/
theorem isLeast_leftmostUnitJumpMinimizer {q₀ : X → ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) {x : X}
    (hqx : ContinuousOn (q₀ x) (Set.Icc (0 : ℝ) 1)) :
    IsLeast ((fun θ ↦ q₀ x θ + if 0 < θ then K else 0) '' Set.Icc (0 : ℝ) 1)
      ((fun θ ↦ q₀ x θ + if 0 < θ then K else 0) (leftmostUnitJumpMinimizer q₀ K x)) := by
  have hbdd : BddBelow (q₀ x '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hqx).bddBelow
  refine ⟨⟨leftmostUnitJumpMinimizer q₀ K x, leftmostUnitJumpMinimizer_mem_Icc hqx, rfl⟩, ?_⟩
  rintro _ ⟨θ, hθ, rfl⟩
  dsimp only
  rw [unitJumpMinimizer_value_eq_min hK hqx]
  by_cases hpos : 0 < θ
  · simp only [hpos, ↓reduceIte]
    exact le_trans (min_le_right _ _) (add_le_add (csInf_le hbdd ⟨θ, hθ, rfl⟩) le_rfl)
  · have h0 : θ = 0 := le_antisymm (not_lt.mp hpos) hθ.1
    simp only [h0, lt_self_iff_false, ↓reduceIte, add_zero]
    exact min_le_left _ _

/-- Closed-form infimum formula under a nonnegative setup-cost jump $K \ge 0$ at $\theta > 0$. -/
theorem sInf_unitJump_eq_min {q₀ : X → ℝ → ℝ} {K : ℝ} (hK : 0 ≤ K) {x : X}
    (hqx : ContinuousOn (q₀ x) (Set.Icc (0 : ℝ) 1)) :
    sInf ((fun θ ↦ q₀ x θ + if 0 < θ then K else 0) '' Set.Icc (0 : ℝ) 1) =
      min (q₀ x 0) (sInf (q₀ x '' Set.Icc (0 : ℝ) 1) + K) :=
  (isLeast_leftmostUnitJumpMinimizer hK hqx).csInf_eq.trans
    (unitJumpMinimizer_value_eq_min hK hqx)

/-- Continuity on $S$ of the setup-cost jump infimum
$x \mapsto \inf_{\theta \in [0, 1]} (q_0(x, \theta) + K \mathbf{1}_{\theta > 0})$. -/
theorem continuousOn_sInf_unitJump [TopologicalSpace X] {S : Set X} {q₀ : X → ℝ → ℝ} {K : ℝ}
    (hK : 0 ≤ K) (hq₀ : ContinuousOn (fun p : X × ℝ ↦ q₀ p.1 p.2) (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    ContinuousOn
      (fun x ↦ sInf ((fun θ ↦ q₀ x θ + if 0 < θ then K else 0) '' Set.Icc (0 : ℝ) 1)) S := by
  have h0 : ContinuousOn (fun x ↦ q₀ x 0) S :=
    hq₀.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, le_rfl, zero_le_one⟩
  have hmin : ContinuousOn (fun x ↦ min (q₀ x 0) (sInf (q₀ x '' Set.Icc (0 : ℝ) 1) + K)) S :=
    h0.inf ((continuousOn_sInf_Icc hq₀).add continuousOn_const)
  refine hmin.congr fun x hx ↦ ?_
  exact sInf_unitJump_eq_min hK
    (hq₀.comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨hx, hθ⟩)

/-- Subspace measurability on $S$ of `leftmostUnitJumpMinimizer q₀ K`. -/
theorem measurable_leftmostUnitJumpMinimizer_subtype [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {S : Set X} {q₀ : X → ℝ → ℝ} {K : ℝ}
    (hq₀ : ContinuousOn (fun p : X × ℝ ↦ q₀ p.1 p.2) (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    Measurable (fun x : S ↦ leftmostUnitJumpMinimizer q₀ K x.1) := by
  have h0 : Continuous (fun x : S ↦ q₀ x.1 0) :=
    continuousOn_iff_continuous_domRestrict.mp
      (hq₀.comp (continuousOn_id.prodMk continuousOn_const) fun x hx ↦ ⟨hx, le_rfl, zero_le_one⟩)
  have hinf : Continuous (fun x : S ↦ sInf (q₀ x.1 '' Set.Icc (0 : ℝ) 1) + K) :=
    (continuousOn_iff_continuous_domRestrict.mp (continuousOn_sInf_Icc hq₀)).add continuous_const
  exact Measurable.ite (isClosed_le h0 hinf).measurableSet measurable_const
    (measurable_leftmostUnitMinimizer_subtype hq₀)

end LeftmostUnitMinimizer

section MeasurablePolicySelection

open MeasureTheory

variable {X U W : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U] [MeasurableSpace W]
variable {μ : Measure W} [IsProbabilityMeasure μ] {S : Set X} {ζ : X} {k : ℕ} {γ : ℝ}
  {U₀ : X → ℕ → Set U} {h : X → ℕ → U → W → X} {g : X → ℕ → U → W → ℝ} {s : X → ℕ → W → ℝ}

omit [TopologicalSpace U] [MeasurableSpace U] [BorelSpace U] [IsProbabilityMeasure μ] in
/-- Continuity of $x \mapsto \widetilde{J}_{J_0}(x, t)$ on $S$ for $1 \le t \le k$ implies
`HasMeasurableBackwardValue`. -/
theorem hasMeasurableBackwardValue_of_continuousOn
    (hcont : ∀ J₀ : ℝ, ∀ t, 1 ≤ t → t ≤ k →
      ContinuousOn (fun x ↦ backwardResetValue μ k γ U₀ h g s J₀ x t) S) :
    HasMeasurableBackwardValue μ S k γ U₀ h g s := fun J₀ t h1 ht ↦
  (continuousOn_iff_continuous_domRestrict.mp (hcont J₀ t h1 ht)).measurable

omit [TopologicalSpace U] [BorelSpace U] in
private lemma continuousOn_and_bounds_backwardResetValue_of_op
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    {C : ℝ} (hC : 0 ≤ C)
    (hg_bnd : ∀ ξ ∈ S, ∀ τ < k, ∀ u ∈ U₀ ξ τ,
      Integrable (fun w : W ↦ g ξ τ u w) μ ∧ (∫ w : W, g ξ τ u w ∂μ) ≤ C)
    (hs_bnd : ∀ x ∈ S, ∀ t ≤ k,
      Integrable (fun w : W ↦ s x t w) μ ∧ (∫ w : W, s x t w ∂μ) ≤ C)
    (hs_cont : ∀ t ≤ k, ContinuousOn (fun x ↦ expectedResetCost μ s x t) S)
    (hT_cont : ∀ V : X → ℝ, ContinuousOn V S → (∃ M : ℝ, ∀ x ∈ S, |V x| ≤ M) →
      ∀ τ < k, ContinuousOn (fun x ↦ noResetBellmanOp μ γ U₀ h g V x τ) S) (J₀ : ℝ) :
    ∀ m : ℕ, m ≤ k →
      ContinuousOn (fun x ↦ backwardResetValue μ k γ U₀ h g s J₀ x (k - m)) S ∧
        ∀ x ∈ S, min J₀ 0 ≤ backwardResetValue μ k γ U₀ h g s J₀ x (k - m) ∧
          backwardResetValue μ k γ U₀ h g s J₀ x (k - m) ≤ |J₀| + C
  | 0, _ => by
    refine ⟨((continuousOn_const (c := J₀)).add (hs_cont k le_rfl)).congr fun x _ ↦ ?_,
      fun x hx ↦ ?_⟩
    · simp only [Nat.sub_zero, backwardResetValue_of_ge _ _ _ _ _ _ _ _ _ le_rfl]; rfl
    · simp only [Nat.sub_zero, backwardResetValue_of_ge _ _ _ _ _ _ _ _ _ le_rfl]
      exact ⟨le_trans (min_le_left J₀ 0) (le_add_of_nonneg_right
        (expectedResetCost_nonneg hm.2.2.2.2.1 x k)),
        add_le_add (le_abs_self J₀) (hs_bnd x hx k le_rfl).2⟩
  | m + 1, hmle => by
    have ht_lt : k - (m + 1) < k := by omega
    have hsucc : k - (m + 1) + 1 = k - m := by omega
    obtain ⟨ih_cont, ih_bnd⟩ := continuousOn_and_bounds_backwardResetValue_of_op hγ0 hγ1 hm hC
      hg_bnd hs_bnd hs_cont hT_cont J₀ m (Nat.le_of_succ_le hmle)
    have hV_bnd : ∀ y ∈ S, |backwardResetValue μ k γ U₀ h g s J₀ y (k - m)| ≤ |J₀| + C := by
      intro y hy
      have h1 : -|J₀| ≤ min J₀ 0 := le_min (neg_abs_le J₀) (neg_nonpos.mpr (abs_nonneg J₀))
      exact abs_le.mpr ⟨by linarith [(ih_bnd y hy).1], (ih_bnd y hy).2⟩
    have hT := hT_cont _ ih_cont ⟨|J₀| + C, hV_bnd⟩ (k - (m + 1)) ht_lt
    refine ⟨(((continuousOn_const (c := J₀)).add (hs_cont (k - (m + 1)) (by omega))).inf hT).congr
      (fun x _ ↦ ?_), fun x hx ↦ ?_⟩
    · dsimp only
      rw [backwardResetValue_of_lt _ _ _ _ _ _ _ _ _ ht_lt, hsucc]; rfl
    · rw [backwardResetValue_of_lt _ _ _ _ _ _ _ _ _ ht_lt]
      refine ⟨le_min (le_trans (min_le_left J₀ 0)
          (le_add_of_nonneg_right (expectedResetCost_nonneg hm.2.2.2.2.1 x _))) ?_,
        le_trans (min_le_left _ _) (add_le_add (le_abs_self J₀) (hs_bnd x hx _ (by omega)).2)⟩
      rw [noResetBellmanOp_apply]
      refine le_csInf ((hm.2.2.2.2.2.1 x hx _ ht_lt).image _) ?_
      rintro _ ⟨u, hu, rfl⟩
      dsimp only
      have hV_int := integrable_transition_of_subspace_measurable_bounded (μ := μ) hm
        (V := fun y ↦ backwardResetValue μ k γ U₀ h g s J₀ y (k - m))
        (continuousOn_iff_continuous_domRestrict.mp ih_cont).measurable hV_bnd hx ht_lt hu
      have hsum_int : Integrable (fun w : W ↦ g x (k - (m + 1)) u w +
          γ * backwardResetValue μ k γ U₀ h g s J₀ (h x (k - (m + 1)) u w) (k - m)) μ :=
        (hg_bnd x hx _ ht_lt u hu).1.add (hV_int.const_mul γ)
      rw [resetBellmanQ_apply, hsucc, show min J₀ 0 = ∫ _ : W, min J₀ 0 ∂μ by simp]
      refine integral_mono (integrable_const _) hsum_int fun w ↦ ?_
      have hmin0 : min J₀ 0 ≤ 0 := min_le_right J₀ 0
      have hmul : min J₀ 0 ≤ γ * min J₀ 0 := by nlinarith
      nlinarith [(ih_bnd _ (hm.2.2.2.2.2.2 x hx _ ht_lt u hu w)).1,
        hm.2.2.2.1 x (k - (m + 1)) u w]

omit [TopologicalSpace U] [BorelSpace U] in
/-- Continuity on $S$ of $x \mapsto \widetilde{J}_{J_0}(x, t)$ for all $t \le k$ under a continuous
unit-interval action parameterization $\Phi$. -/
theorem continuousOn_backwardResetValue_of_unitInterval (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hs_cont : ∀ t ≤ k, ContinuousOn (fun x ↦ expectedResetCost μ s x t) S)
    {Φ : X → ℕ → ℝ → U} (hU₀ : ∀ x ∈ S, ∀ τ < k, Φ x τ '' Set.Icc (0 : ℝ) 1 = U₀ x τ)
    (hQ_cont : ∀ V : X → ℝ, ContinuousOn V S → (∃ M : ℝ, ∀ x ∈ S, |V x| ≤ M) → ∀ τ < k,
      ContinuousOn (fun p : X × ℝ ↦ resetBellmanQ μ γ h g V p.1 τ (Φ p.1 τ p.2))
        (S ×ˢ Set.Icc (0 : ℝ) 1))
    (J₀ : ℝ) {t : ℕ} (ht : t ≤ k) :
    ContinuousOn (fun x ↦ backwardResetValue μ k γ U₀ h g s J₀ x t) S := by
  rcases hb with ⟨C, hC, hg_bnd, hs_bnd⟩
  have hT : ∀ V : X → ℝ, ContinuousOn V S → (∃ M : ℝ, ∀ x ∈ S, |V x| ≤ M) → ∀ τ < k,
      ContinuousOn (fun x ↦ noResetBellmanOp μ γ U₀ h g V x τ) S := fun V hVc hVb τ hτ ↦
    (continuousOn_sInf_Icc (hQ_cont V hVc hVb τ hτ)).congr fun x hx ↦ by
      rw [noResetBellmanOp_apply, ← hU₀ x hx τ hτ, Set.image_image]
  simpa only [show k - (k - t) = t by omega] using
    (continuousOn_and_bounds_backwardResetValue_of_op hγ0 hγ1 hm hC hg_bnd hs_bnd hs_cont hT J₀
      (k - t) (Nat.sub_le k t)).1

omit [TopologicalSpace U] [BorelSpace U] in
/-- `HasMeasurableBackwardValue` under a continuous unit-interval action parameterization $\Phi$.
-/
theorem hasMeasurableBackwardValue_of_unitInterval (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hs_cont : ∀ t ≤ k, ContinuousOn (fun x ↦ expectedResetCost μ s x t) S)
    {Φ : X → ℕ → ℝ → U} (hU₀ : ∀ x ∈ S, ∀ τ < k, Φ x τ '' Set.Icc (0 : ℝ) 1 = U₀ x τ)
    (hQ_cont : ∀ V : X → ℝ, ContinuousOn V S → (∃ M : ℝ, ∀ x ∈ S, |V x| ≤ M) → ∀ τ < k,
      ContinuousOn (fun p : X × ℝ ↦ resetBellmanQ μ γ h g V p.1 τ (Φ p.1 τ p.2))
        (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    HasMeasurableBackwardValue μ S k γ U₀ h g s :=
  hasMeasurableBackwardValue_of_continuousOn fun J₀ _ _ ht ↦
    continuousOn_backwardResetValue_of_unitInterval hγ0 hγ1 hm hb hs_cont hU₀ hQ_cont J₀ ht

omit [TopologicalSpace U] [BorelSpace U] in
/-- Continuity on $S$ of $x \mapsto \widetilde{J}_{J_0}(x, t)$ for all $t \le k$ under a
unit-interval parameterization $\Phi$ with a nonnegative setup-cost jump $K \ge 0$ at $\theta > 0$.
-/
theorem continuousOn_backwardResetValue_of_unitInterval_jump (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hs_cont : ∀ t ≤ k, ContinuousOn (fun x ↦ expectedResetCost μ s x t) S)
    {Φ : X → ℕ → ℝ → U} (hU₀ : ∀ x ∈ S, ∀ τ < k, Φ x τ '' Set.Icc (0 : ℝ) 1 = U₀ x τ)
    {K : ℝ} (hK : 0 ≤ K) {q₀ : (X → ℝ) → X → ℕ → ℝ → ℝ}
    (hq₀_cont : ∀ V : X → ℝ, ContinuousOn V S → (∃ M : ℝ, ∀ x ∈ S, |V x| ≤ M) → ∀ τ < k,
      ContinuousOn (fun p : X × ℝ ↦ q₀ V p.1 τ p.2) (S ×ˢ Set.Icc (0 : ℝ) 1))
    (hQ_eq : ∀ V : X → ℝ, ContinuousOn V S → (∃ M : ℝ, ∀ x ∈ S, |V x| ≤ M) →
      ∀ x ∈ S, ∀ τ < k, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        resetBellmanQ μ γ h g V x τ (Φ x τ θ) = q₀ V x τ θ + if 0 < θ then K else 0)
    (J₀ : ℝ) {t : ℕ} (ht : t ≤ k) :
    ContinuousOn (fun x ↦ backwardResetValue μ k γ U₀ h g s J₀ x t) S := by
  rcases hb with ⟨C, hC, hg_bnd, hs_bnd⟩
  have hT : ∀ V : X → ℝ, ContinuousOn V S → (∃ M : ℝ, ∀ x ∈ S, |V x| ≤ M) → ∀ τ < k,
      ContinuousOn (fun x ↦ noResetBellmanOp μ γ U₀ h g V x τ) S := fun V hVc hVb τ hτ ↦
    (continuousOn_sInf_unitJump hK (hq₀_cont V hVc hVb τ hτ)).congr fun x hx ↦ by
      rw [noResetBellmanOp_apply, ← hU₀ x hx τ hτ, Set.image_image]
      congr 1; exact Set.image_congr fun θ hθ ↦ hQ_eq V hVc hVb x hx τ hτ θ hθ
  simpa only [show k - (k - t) = t by omega] using
    (continuousOn_and_bounds_backwardResetValue_of_op hγ0 hγ1 hm hC hg_bnd hs_bnd hs_cont hT J₀
      (k - t) (Nat.sub_le k t)).1

omit [TopologicalSpace U] [BorelSpace U] in
/-- `HasMeasurableBackwardValue` under a unit-interval parameterization $\Phi$ with a nonnegative
setup-cost jump $K \ge 0$ at $\theta > 0$. -/
theorem hasMeasurableBackwardValue_of_unitInterval_jump (hγ0 : 0 ≤ γ) (hγ1 : γ < 1)
    (hm : IsMeasurablePeriodicReset S k U₀ h g s) (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hs_cont : ∀ t ≤ k, ContinuousOn (fun x ↦ expectedResetCost μ s x t) S)
    {Φ : X → ℕ → ℝ → U} (hU₀ : ∀ x ∈ S, ∀ τ < k, Φ x τ '' Set.Icc (0 : ℝ) 1 = U₀ x τ)
    {K : ℝ} (hK : 0 ≤ K) {q₀ : (X → ℝ) → X → ℕ → ℝ → ℝ}
    (hq₀_cont : ∀ V : X → ℝ, ContinuousOn V S → (∃ M : ℝ, ∀ x ∈ S, |V x| ≤ M) → ∀ τ < k,
      ContinuousOn (fun p : X × ℝ ↦ q₀ V p.1 τ p.2) (S ×ˢ Set.Icc (0 : ℝ) 1))
    (hQ_eq : ∀ V : X → ℝ, ContinuousOn V S → (∃ M : ℝ, ∀ x ∈ S, |V x| ≤ M) →
      ∀ x ∈ S, ∀ τ < k, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
        resetBellmanQ μ γ h g V x τ (Φ x τ θ) = q₀ V x τ θ + if 0 < θ then K else 0) :
    HasMeasurableBackwardValue μ S k γ U₀ h g s :=
  hasMeasurableBackwardValue_of_continuousOn fun J₀ _ _ ht ↦
    continuousOn_backwardResetValue_of_unitInterval_jump hγ0 hγ1 hm hb hs_cont hU₀ hK hq₀_cont
      hQ_eq J₀ ht

private lemma measurable_dite_of_subtype {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {A : Set α} [DecidablePred (· ∈ A)] (hA : MeasurableSet A) {f : A → β} (hf : Measurable f)
    (b₀ : β) : Measurable (fun x : α ↦ if hx : x ∈ A then f ⟨x, hx⟩ else b₀) := by
  classical
  intro B hB
  have hpre : (fun x : α ↦ if hx : x ∈ A then f ⟨x, hx⟩ else b₀) ⁻¹' B =
      (Subtype.val '' (f ⁻¹' B)) ∪ (Aᶜ ∩ if b₀ ∈ B then Set.univ else ∅) := by
    ext x
    by_cases hx : x ∈ A
    · simp only [Set.mem_preimage, hx, ↓reduceDIte, Set.mem_union, Set.mem_image,
        Set.mem_inter_iff, Set.mem_compl_iff, not_true_eq_false, false_and, or_false]
      exact ⟨fun h ↦ ⟨⟨x, hx⟩, h, rfl⟩, fun ⟨⟨_, _⟩, h, hEq⟩ ↦ hEq ▸ h⟩
    · simp only [Set.mem_preimage, hx, ↓reduceDIte, Set.mem_union, Set.mem_image,
        Set.mem_inter_iff, Set.mem_compl_iff, not_false_eq_true, true_and]
      have hnot : ¬ ∃ y : A, f y ∈ B ∧ y.1 = x := by rintro ⟨y, _, rfl⟩; exact hx y.2
      simp only [hnot, false_or]
      by_cases hb0 : b₀ ∈ B <;> simp [hb0]
  rw [hpre]
  refine ((MeasurableEmbedding.subtype_coe hA).measurableSet_image.mpr (hf hB)).union
    (hA.compl.inter ?_)
  split_ifs <;> [exact MeasurableSet.univ; exact MeasurableSet.empty]

private lemma measurable_compose_unitInterval_selector
    {Φ : X → ℕ → ℝ → U} {τ : ℕ}
    (hΦ_cont : ContinuousOn (fun p : X × ℝ ↦ Φ p.1 τ p.2) (S ×ˢ Set.Icc (0 : ℝ) 1))
    {θSel : S → ℝ} (hθ_meas : Measurable θSel) (hθ_mem : ∀ x : S, θSel x ∈ Set.Icc (0 : ℝ) 1) :
    Measurable (fun x : S ↦ Φ x.1 τ (θSel x)) := by
  have hf₁ : Measurable (fun x : S ↦ (x, (⟨θSel x, hθ_mem x⟩ : Set.Icc (0 : ℝ) 1))) :=
    measurable_id.prodMk hθ_meas.subtype_mk
  have hmap : Continuous
      (fun p : S × Set.Icc (0 : ℝ) 1 ↦
        (⟨(p.1.1, p.2.1), ⟨p.1.2, p.2.2⟩⟩ : ↑(S ×ˢ Set.Icc (0 : ℝ) 1))) :=
    ((continuous_subtype_val.comp continuous_fst).prodMk
      (continuous_subtype_val.comp continuous_snd)).subtype_mk _
  exact ((continuousOn_iff_continuous_domRestrict.mp hΦ_cont).comp hmap).measurable.comp hf₁

omit [TopologicalSpace X] [OpensMeasurableSpace X] [TopologicalSpace U] [BorelSpace U] in
private lemma exists_isBellmanOptimalResetPolicy_of_selectors (hS : MeasurableSet S) (hζ : ζ ∈ S)
    (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s)
    (σ : ∀ τ < k, S → U)
    (hσ_meas : ∀ τ (hτ : τ < k), Measurable (σ τ hτ))
    (hσ_mem : ∀ τ (hτ : τ < k) (x : S), σ τ hτ x ∈ U₀ x.1 τ)
    (hσ_att : ∀ τ (hτ : τ < k) (x : S),
      resetBellmanQ μ γ h g (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (τ + 1)) x.1 τ
          (σ τ hτ x) =
        noResetBellmanOp μ γ U₀ h g (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (τ + 1)) x.1 τ)
    (hT_meas : ∀ τ < k, Measurable (fun x : S ↦
      noResetBellmanOp μ γ U₀ h g (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (τ + 1)) x.1 τ)) :
    ∃ π : StationaryResetPolicy X U, IsBellmanOptimalResetPolicy μ S ζ k γ U₀ h g s π := by
  classical
  have hk0 : 0 < k := Nat.lt_of_lt_of_le Nat.zero_lt_one hk
  let u₀ : U := σ 0 hk0 ⟨ζ, hζ⟩
  let uExt : ℕ → X → U := fun τ x ↦
    if hτ : τ < k then (if hx : x ∈ S then σ τ hτ ⟨x, hx⟩ else u₀) else u₀
  let rPred : X → ℕ → Prop := fun x t ↦
    optimalResetValue μ ζ k γ U₀ h g s ζ 0 + expectedResetCost μ s x t ≤
      noResetBellmanOp μ γ U₀ h g (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (t + 1)) x t
  let rFun : X → ℕ → Bool := fun x t ↦
    if t < k then (if x ∈ S then decide (rPred x t) else true) else true
  let π : StationaryResetPolicy X U := ⟨rFun, fun x t ↦ if rFun x t then u₀ else uExt t x⟩
  have hr_meas_t : ∀ t : ℕ, Measurable (fun x : X ↦ rFun x t) := by
    intro t
    by_cases ht : t < k
    · have hset : MeasurableSet {x : S | rPred x.1 t} :=
        measurableSet_le
          (measurable_const.add ((measurable_expectedResetCost (μ := μ) hm t).comp
            measurable_subtype_coe))
          (hT_meas t ht)
      have hsub : Measurable (fun x : S ↦ decide (rPred x.1 t)) := by
        have hfun : (fun x : S ↦ decide (rPred x.1 t)) =
            fun x : S ↦ if x ∈ {x : S | rPred x.1 t} then true else false := by
          funext x; by_cases hp : rPred x.1 t <;> simp [hp]
        rw [hfun]; exact Measurable.ite hset measurable_const measurable_const
      have heq : (fun x : X ↦ rFun x t) =
          fun x : X ↦ if hx : x ∈ S then decide (rPred x t) else true :=
        funext fun x ↦ by simp [rFun, ht]
      rw [heq]; exact measurable_dite_of_subtype hS hsub true
    · have heq : (fun x : X ↦ rFun x t) = fun _ ↦ true := funext fun x ↦ by simp [rFun, ht]
      rw [heq]; exact measurable_const
  have huExt_meas : ∀ t : ℕ, Measurable (uExt t) := by
    intro t
    by_cases ht : t < k
    · have heq : uExt t = fun x : X ↦ if hx : x ∈ S then σ t ht ⟨x, hx⟩ else u₀ :=
        funext fun x ↦ by simp [uExt, ht]
      rw [heq]; exact measurable_dite_of_subtype hS (hσ_meas t ht) u₀
    · have heq : uExt t = fun _ ↦ u₀ := funext fun x ↦ by simp [uExt, ht]
      rw [heq]; exact measurable_const
  refine ⟨π, ⟨measurable_from_prod_countable_left hr_meas_t,
    measurable_from_prod_countable_left fun t ↦
      Measurable.ite ((hr_meas_t t) (measurableSet_singleton true)) measurable_const (huExt_meas t),
    fun x _ ↦ by simp [π, rFun], fun x hx t _ ↦ ?_⟩, fun x hx t ht ↦ ?_⟩
  · dsimp only [π]
    by_cases hrt : rFun x t = true
    · simp only [hrt, ↓reduceIte, pseudoState_true, pseudoAge_true]; exact hσ_mem 0 hk0 ⟨ζ, hζ⟩
    · have ht_lt : t < k := by by_contra hge; exact hrt (by simp [rFun, hge])
      have hrf : rFun x t = false := Bool.eq_false_iff.mpr hrt
      simp only [hrf, Bool.false_eq_true, ↓reduceIte, pseudoState_false, pseudoAge_false, uExt,
        ht_lt, hx, ↓reduceDIte]
      exact hσ_mem t ht_lt ⟨x, hx⟩
  · dsimp only [π]
    by_cases hrt : rFun x t = true
    · simp only [hrt, ↓reduceIte, pseudoState_true, pseudoAge_true]
      have hq0 : resetBellmanQ μ γ h g
          (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y 1) ζ 0 u₀ =
          optimalResetValue μ ζ k γ U₀ h g s ζ 0 := by
        rw [hσ_att 0 hk0 ⟨ζ, hζ⟩, ← optimalResetValue_reset_bellman hζ hk hγ0 hγ1 hm hb hmv]
      rw [hq0, add_comm]
      rcases lt_or_eq_of_le ht with hlt | rfl
      · have hdec : decide (rPred x t) = true := by simpa only [rFun, hlt, hx, ↓reduceIte] using hrt
        rw [optimalResetValue_bellman_of_lt hζ hk hγ0 hγ1 hm hb hmv x hlt,
          min_eq_left (of_decide_eq_true hdec)]
      · exact (optimalResetValue_horizon hζ hk hγ0 hγ1 hm hb hmv x).symm
    · have ht_lt : t < k := by by_contra hge; exact hrt (by simp [rFun, hge])
      have hrf : rFun x t = false := Bool.eq_false_iff.mpr hrt
      have hdec : decide (rPred x t) = false := by
        simpa only [rFun, ht_lt, hx, ↓reduceIte] using hrf
      have hgt : noResetBellmanOp μ γ U₀ h g
          (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (t + 1)) x t <
          optimalResetValue μ ζ k γ U₀ h g s ζ 0 + expectedResetCost μ s x t :=
        lt_of_not_ge (of_decide_eq_false hdec)
      simp only [hrf, Bool.false_eq_true, ↓reduceIte, zero_add, pseudoState_false, pseudoAge_false,
        uExt, ht_lt, hx, ↓reduceDIte]
      rw [hσ_att t ht_lt ⟨x, hx⟩, optimalResetValue_bellman_of_lt hζ hk hγ0 hγ1 hm hb hmv x ht_lt,
        min_eq_right hgt.le]

/-- Existence of an admissible Bellman-optimal stationary Markov policy $\pi^*$ under a continuous
unit-interval action parameterization $\Phi$ with jointly continuous $Q$-functionals on
$S \times [0, 1]$. -/
theorem exists_isBellmanOptimalResetPolicy_of_unitInterval (hS : MeasurableSet S) (hζ : ζ ∈ S)
    (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s)
    {Φ : X → ℕ → ℝ → U}
    (hΦ_cont : ∀ τ < k, ContinuousOn (fun p : X × ℝ ↦ Φ p.1 τ p.2) (S ×ˢ Set.Icc (0 : ℝ) 1))
    (hU₀ : ∀ x ∈ S, ∀ τ < k, Φ x τ '' Set.Icc (0 : ℝ) 1 = U₀ x τ)
    (hQ_cont : ∀ τ < k, ContinuousOn (fun p : X × ℝ ↦
      resetBellmanQ μ γ h g (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (τ + 1)) p.1 τ
        (Φ p.1 τ p.2)) (S ×ˢ Set.Icc (0 : ℝ) 1)) :
    ∃ π : StationaryResetPolicy X U, IsBellmanOptimalResetPolicy μ S ζ k γ U₀ h g s π := by
  let q : ℕ → X → ℝ → ℝ := fun τ x θ ↦
    resetBellmanQ μ γ h g (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (τ + 1)) x τ (Φ x τ θ)
  refine exists_isBellmanOptimalResetPolicy_of_selectors hS hζ hk hγ0 hγ1 hm hb hmv
    (fun τ _ x ↦ Φ x.1 τ (leftmostUnitMinimizer (q τ) x.1))
    (fun τ hτ ↦ measurable_compose_unitInterval_selector (hΦ_cont τ hτ)
      (measurable_leftmostUnitMinimizer_subtype (hQ_cont τ hτ))
      fun x ↦ leftmostUnitMinimizer_mem_Icc
        ((hQ_cont τ hτ).comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨x.2, hθ⟩))
    (fun τ hτ x ↦ by
      rw [← hU₀ x.1 x.2 τ hτ]
      exact ⟨_, leftmostUnitMinimizer_mem_Icc
        ((hQ_cont τ hτ).comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨x.2, hθ⟩),
        rfl⟩)
    (fun τ hτ x ↦ by
      rw [noResetBellmanOp_apply, ← hU₀ x.1 x.2 τ hτ, Set.image_image]
      exact leftmostUnitMinimizer_eq_sInf
        ((hQ_cont τ hτ).comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨x.2, hθ⟩))
    (fun τ hτ ↦ ?_)
  have hcont : ContinuousOn (fun x ↦ noResetBellmanOp μ γ U₀ h g
      (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (τ + 1)) x τ) S :=
    (continuousOn_sInf_Icc (hQ_cont τ hτ)).congr fun x hx ↦ by
      rw [noResetBellmanOp_apply, ← hU₀ x hx τ hτ, Set.image_image]
  exact (continuousOn_iff_continuous_domRestrict.mp hcont).measurable

/-- Existence of an admissible Bellman-optimal stationary Markov policy $\pi^*$ under a continuous
unit-interval action parameterization $\Phi$ with a nonnegative setup-cost jump $K \ge 0$ at
$\theta > 0$. -/
theorem exists_isBellmanOptimalResetPolicy_of_unitInterval_jump (hS : MeasurableSet S) (hζ : ζ ∈ S)
    (hk : 1 ≤ k) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hm : IsMeasurablePeriodicReset S k U₀ h g s)
    (hb : IsExpectationBoundedReset μ S k U₀ g s)
    (hmv : HasMeasurableBackwardValue μ S k γ U₀ h g s)
    {Φ : X → ℕ → ℝ → U}
    (hΦ_cont : ∀ τ < k, ContinuousOn (fun p : X × ℝ ↦ Φ p.1 τ p.2) (S ×ˢ Set.Icc (0 : ℝ) 1))
    (hU₀ : ∀ x ∈ S, ∀ τ < k, Φ x τ '' Set.Icc (0 : ℝ) 1 = U₀ x τ)
    {K : ℝ} (hK : 0 ≤ K) {q₀ : X → ℕ → ℝ → ℝ}
    (hq₀_cont : ∀ τ < k, ContinuousOn (fun p : X × ℝ ↦ q₀ p.1 τ p.2) (S ×ˢ Set.Icc (0 : ℝ) 1))
    (hQ_eq : ∀ x ∈ S, ∀ τ < k, ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      resetBellmanQ μ γ h g (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (τ + 1)) x τ
        (Φ x τ θ) = q₀ x τ θ + if 0 < θ then K else 0) :
    ∃ π : StationaryResetPolicy X U, IsBellmanOptimalResetPolicy μ S ζ k γ U₀ h g s π := by
  let qτ : ℕ → X → ℝ → ℝ := fun τ y θ ↦ q₀ y τ θ
  refine exists_isBellmanOptimalResetPolicy_of_selectors hS hζ hk hγ0 hγ1 hm hb hmv
    (fun τ _ x ↦ Φ x.1 τ (leftmostUnitJumpMinimizer (qτ τ) K x.1))
    (fun τ hτ ↦ measurable_compose_unitInterval_selector (hΦ_cont τ hτ)
      (measurable_leftmostUnitJumpMinimizer_subtype (hq₀_cont τ hτ))
      fun x ↦ leftmostUnitJumpMinimizer_mem_Icc (q₀ := qτ τ)
        ((hq₀_cont τ hτ).comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨x.2, hθ⟩))
    (fun τ hτ x ↦ by
      rw [← hU₀ x.1 x.2 τ hτ]
      exact ⟨_, leftmostUnitJumpMinimizer_mem_Icc (q₀ := qτ τ)
        ((hq₀_cont τ hτ).comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨x.2, hθ⟩),
        rfl⟩)
    (fun τ hτ x ↦ by
      have hqx : ContinuousOn (qτ τ x.1) (Set.Icc (0 : ℝ) 1) :=
        (hq₀_cont τ hτ).comp (continuousOn_const.prodMk continuousOn_id) fun θ hθ ↦ ⟨x.2, hθ⟩
      have hmem := leftmostUnitJumpMinimizer_mem_Icc (q₀ := qτ τ) (K := K) hqx
      rw [hQ_eq x.1 x.2 τ hτ _ hmem, noResetBellmanOp_apply, ← hU₀ x.1 x.2 τ hτ, Set.image_image,
        Set.image_congr fun θ hθ ↦ hQ_eq x.1 x.2 τ hτ θ hθ]
      exact (isLeast_leftmostUnitJumpMinimizer hK hqx).csInf_eq.symm)
    (fun τ hτ ↦ ?_)
  have hcont : ContinuousOn (fun x ↦ noResetBellmanOp μ γ U₀ h g
      (fun y ↦ optimalResetValue μ ζ k γ U₀ h g s y (τ + 1)) x τ) S :=
    (continuousOn_sInf_unitJump hK (hq₀_cont τ hτ)).congr fun x hx ↦ by
      rw [noResetBellmanOp_apply, ← hU₀ x hx τ hτ, Set.image_image]
      congr 1; exact Set.image_congr fun θ hθ ↦ hQ_eq x hx τ hτ θ hθ
  exact (continuousOn_iff_continuous_domRestrict.mp hcont).measurable

end MeasurablePolicySelection

section BisectionWitnesses

open MeasureTheory

/-- Positive non-vacuity witness on $\mathbb{R}$ exercising both monotone bracket bisection and
unit-interval measurable Bellman-optimal stationary policy selection (with global causal
optimality). -/
theorem exists_bisection_and_unitInterval_policy_real :
    ∃ (μ : Measure ℝ) (_ : IsProbabilityMeasure μ) (S : Set ℝ) (ζ : ℝ) (U₀ : ℝ → ℕ → Set ℝ)
      (h : ℝ → ℕ → ℝ → ℝ → ℝ) (g : ℝ → ℕ → ℝ → ℝ → ℝ) (s : ℝ → ℕ → ℝ → ℝ)
      (πs : StationaryResetPolicy ℝ ℝ),
      ζ ∈ S ∧ IsMeasurablePeriodicReset S 2 U₀ h g s ∧
        IsExpectationBoundedReset μ S 2 U₀ g s ∧
        HasMeasurableBackwardValue μ S 2 (1 / 2) U₀ h g s ∧
        IsBellmanOptimalResetPolicy μ S ζ 2 (1 / 2) U₀ h g s πs ∧
        (∀ m : ℕ,
          |resetBisectionMidpoint μ ζ 2 (1 / 2) U₀ h g s m -
              optimalResetScalar μ ζ 2 (1 / 2) U₀ h g s| ≤
            resetBisectionUpper μ ζ (1 / 2) U₀ h g s / (2 : ℝ) ^ (m + 1)) ∧
        (∀ x₀ ∈ S, ∀ t₀ ≤ 2,
          IsLeast
            ((fun σ : CausalResetPolicy ℝ ℝ ℝ ↦
                expectedInfiniteResetCost μ ζ (1 / 2) h g s σ x₀ t₀) ''
              {σ | IsAdmissibleCausalResetPolicy S ζ 2 U₀ h σ})
            (optimalResetValue μ ζ 2 (1 / 2) U₀ h g s x₀ t₀)) := by
  let μ : Measure ℝ := Measure.dirac 0
  let S : Set ℝ := Set.Icc (0 : ℝ) 1
  let U₀ : ℝ → ℕ → Set ℝ := fun ξ _ ↦ Set.Icc (0 : ℝ) (1 - ξ)
  let h : ℝ → ℕ → ℝ → ℝ → ℝ := fun ξ _ u w ↦ max (ξ + u - max w 0) 0
  let g : ℝ → ℕ → ℝ → ℝ → ℝ := fun _ _ u _ ↦ |u|
  let s : ℝ → ℕ → ℝ → ℝ := fun x _ _ ↦ 1 + |x|
  let Φ : ℝ → ℕ → ℝ → ℝ := fun x _ θ ↦ θ * (1 - x)
  have hζ : (0 : ℝ) ∈ S := ⟨le_rfl, zero_le_one⟩
  have hm : IsMeasurablePeriodicReset S 2 U₀ h g s := by
    refine ⟨((measurable_fst.add measurable_snd.snd.fst).sub
        (measurable_snd.snd.snd.max measurable_const)).max measurable_const,
      continuous_abs.measurable.comp measurable_snd.snd.fst,
      measurable_const.add (continuous_abs.measurable.comp measurable_fst),
      fun _ _ u _ ↦ abs_nonneg u, fun x _ _ ↦ add_nonneg zero_le_one (abs_nonneg x),
      fun _ hx _ _ ↦ ⟨0, le_rfl, sub_nonneg.mpr hx.2⟩,
      fun ξ _ _ _ u hu w ↦ ⟨le_max_right _ _, max_le (sub_le_iff_le_add.mpr
        ((le_sub_iff_add_le'.mp hu.2).trans (le_add_of_nonneg_right (le_max_right w 0))))
        zero_le_one⟩⟩
  have hs_bnd : ∀ x ∈ S, ∀ t ≤ 2,
      Integrable (fun w : ℝ ↦ s x t w) μ ∧ (∫ w : ℝ, s x t w ∂μ) ≤ 2 :=
    fun x hx _ _ ↦ ⟨integrable_const _, by
      simp only [μ, s, integral_dirac]; rw [abs_of_nonneg hx.1]; linarith [hx.2]⟩
  have hb : IsExpectationBoundedReset μ S 2 U₀ g s :=
    ⟨2, zero_le_two, fun _ hξ _ _ u hu ↦ ⟨integrable_const _, by
        simp only [μ, g, integral_dirac]; rw [abs_of_nonneg hu.1]; linarith [hξ.1, hu.2]⟩, hs_bnd⟩
  have hs_cont : ∀ t ≤ 2, ContinuousOn (fun x ↦ expectedResetCost μ s x t) S := fun t _ ↦ by
    have heq : (fun x : ℝ ↦ expectedResetCost μ s x t) = fun x ↦ 1 + |x| :=
      funext fun x ↦ by simp [expectedResetCost_apply, μ, s]
    rw [heq]; exact (continuous_const.add continuous_abs).continuousOn
  have hΦ_cont : ∀ τ < 2, ContinuousOn (fun p : ℝ × ℝ ↦ Φ p.1 τ p.2) (S ×ˢ Set.Icc (0 : ℝ) 1) :=
    fun _ _ ↦ (continuous_snd.mul (continuous_const.sub continuous_fst)).continuousOn
  have hU₀ : ∀ x ∈ S, ∀ τ < 2, Φ x τ '' Set.Icc (0 : ℝ) 1 = U₀ x τ := by
    intro x hx _ _
    ext u; constructor
    · rintro ⟨θ, hθ, rfl⟩
      exact ⟨mul_nonneg hθ.1 (sub_nonneg.mpr hx.2), by dsimp only [Φ]; nlinarith [hθ.2, hx.2]⟩
    · intro hu
      dsimp only [U₀] at hu
      by_cases hx1 : 1 - x = 0
      · exact ⟨0, ⟨le_rfl, zero_le_one⟩, by dsimp only [Φ]; linarith [hu.1, hu.2]⟩
      · have hpos : 0 < 1 - x := lt_of_le_of_ne (sub_nonneg.mpr hx.2) (Ne.symm hx1)
        exact ⟨u / (1 - x), ⟨div_nonneg hu.1 hpos.le, (div_le_one hpos).mpr hu.2⟩,
          div_mul_cancel₀ u hx1⟩
  have hQ_cont : ∀ V : ℝ → ℝ, ContinuousOn V S → (∃ M : ℝ, ∀ x ∈ S, |V x| ≤ M) → ∀ τ < 2,
      ContinuousOn (fun p : ℝ × ℝ ↦ resetBellmanQ μ (1 / 2) h g V p.1 τ (Φ p.1 τ p.2))
        (S ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro V hVc _ τ hτ
    have heq : (fun p : ℝ × ℝ ↦ resetBellmanQ μ (1 / 2) h g V p.1 τ (Φ p.1 τ p.2)) =
        fun p : ℝ × ℝ ↦ |Φ p.1 τ p.2| + (1 / 2) * V (max (p.1 + Φ p.1 τ p.2) 0) :=
      funext fun p ↦ by simp [resetBellmanQ_apply, μ, g, h]
    rw [heq]
    have hmap : ContinuousOn (fun p : ℝ × ℝ ↦ max (p.1 + Φ p.1 τ p.2) 0)
        (S ×ˢ Set.Icc (0 : ℝ) 1) :=
      (continuous_fst.continuousOn.add (hΦ_cont τ hτ)).sup (continuousOn_const (c := (0 : ℝ)))
    have h2 : ContinuousOn (fun p : ℝ × ℝ ↦ V (max (p.1 + Φ p.1 τ p.2) 0))
        (S ×ˢ Set.Icc (0 : ℝ) 1) :=
      hVc.comp hmap fun p hp ↦ by
        simpa [h] using hm.2.2.2.2.2.2 p.1 hp.1 τ hτ (Φ p.1 τ p.2)
          (by rw [← hU₀ p.1 hp.1 τ hτ]; exact ⟨p.2, hp.2, rfl⟩) 0
    exact (continuous_abs.comp_continuousOn (hΦ_cont τ hτ)).add (continuousOn_const.mul h2)
  have hmv := hasMeasurableBackwardValue_of_unitInterval (by norm_num) (by norm_num) hm hb
    hs_cont hU₀ hQ_cont
  have hJ_cont : ∀ τ < 2, ContinuousOn (fun p : ℝ × ℝ ↦
      resetBellmanQ μ (1 / 2) h g
        (fun y ↦ optimalResetValue μ 0 2 (1 / 2) U₀ h g s y (τ + 1)) p.1 τ (Φ p.1 τ p.2))
      (S ×ˢ Set.Icc (0 : ℝ) 1) := by
    intro τ hτ
    refine hQ_cont _ (continuousOn_backwardResetValue_of_unitInterval (by norm_num) (by norm_num)
      hm hb hs_cont hU₀ hQ_cont _ (Nat.succ_le_of_lt hτ)) ?_ τ hτ
    refine ⟨|optimalResetScalar μ 0 2 (1 / 2) U₀ h g s| + 2, fun y hy ↦ abs_le.mpr ⟨?_, ?_⟩⟩
    · have hlo := neg_abs_le_backwardResetValue (by norm_num) (by norm_num) hm hb hmv
        (optimalResetScalar μ 0 2 (1 / 2) U₀ h g s) hy (Nat.succ_le_of_lt hτ)
      linarith
    · exact backwardResetValue_le_abs_add hs_bnd _ hy (Nat.succ_le_of_lt hτ)
  obtain ⟨πs, hopt⟩ := exists_isBellmanOptimalResetPolicy_of_unitInterval measurableSet_Icc hζ
    (by decide) (by norm_num) (by norm_num) hm hb hmv hΦ_cont hU₀ hJ_cont
  exact ⟨μ, Measure.dirac.isProbabilityMeasure, S, 0, U₀, h, g, s, πs, hζ, hm, hb, hmv, hopt,
    fun m ↦ abs_resetBisectionMidpoint_sub_optimalResetScalar_le hζ (by decide) (by norm_num)
      (by norm_num) hm hb hmv m,
    fun x₀ hx₀ t₀ ht₀ ↦ isLeast_expectedInfiniteResetCost_of_isBellmanOptimal hζ (by decide)
      (by norm_num) (by norm_num) hm hb hmv hopt hx₀ ht₀⟩

end BisectionWitnesses

end ProbabilityTheory
