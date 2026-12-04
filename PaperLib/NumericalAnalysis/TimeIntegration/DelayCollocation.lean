/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumericalAnalysis.TimeIntegration.Collocation

import Mathlib.Topology.Algebra.Polynomial

/-!
# Embedded Collocation Runge–Kutta Integrators and Discontinuity Tracking for Delay Equations

History-candidate trajectory splicing, enclosed ordinary vector fields for multi-delay state- and
time-dependent retarded functional differential equations, constrained-step invariance and one-step
early termination of explicit-stage collocation completion, Banach contraction and geometric
waveform convergence of unconstrained collocation Runge–Kutta stage-slope operators on overlapping
steps ($h > \tau$ or $\tau = 0$), additive constant-delay discontinuity propagation lattices,
sample-grid sign-change root enclosures and Lipschitz uniqueness for state-dependent derivative
jumps, and concrete overlapping-step and threshold sharpness witnesses. All results are proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `ButcherTableau.historySplice`: spliced history-candidate trajectory across `tPrev`.
* `ButcherTableau.enclosedDelayField`, `ButcherTableau.enclosedConstDelayField`: enclosed ordinary
  vector fields for multi-delay and constant-delay retarded equations.
* `ButcherTableau.ddeStageMap`, `ButcherTableau.ddeStageOut`,
  `ButcherTableau.ddeExplicitCollocationStep`: enclosed Runge–Kutta stage operators and
  explicit-stage collocation completion operator.
* `ButcherTableau.collocationLebesgueIntConst`: integrated `[0, 1]` Lebesgue constant for
  collocation nodes.
* `ButcherTableau.ddeCollocationSlopeMap`, `ButcherTableau.ddeCollocationIterPoly`: unconstrained
  collocation stage-slope fixed-point operator and iterated waveform polynomials.
* `ButcherTableau.propagatedDiscontinuities`, `ButcherTableau.discontinuityResidual`,
  `ButcherTableau.uniformSamplePoint`: propagated constant-delay discontinuity lattice,
  state-dependent jump residual, and uniform sample grid.

## Main results

* `ButcherTableau.continuous_historySplice`, `ButcherTableau.norm_historySplice_sub_le`:
  continuity and perturbation stability of `historySplice`.
* `ButcherTableau.hasDerivWithinAt_enclosedDelayField_iff`,
  `ButcherTableau.hasDerivWithinAt_enclosedDelayField_iff_of_eqOn_Iic`: derivative exactness of
  enclosed delay fields.
* `ButcherTableau.ddeExplicitCollocationStep_eq_of_step_le_delay`,
  `ButcherTableau.ddeExplicitCollocationStep_idempotent_of_step_le_delay`: constrained-step
  candidate independence and one-step waveform idempotence.
* `ButcherTableau.norm_collocationPoly_sub_le_on_Icc`,
  `ButcherTableau.isFixedPt_ddeCollocationSlopeMap_iff`,
  `ButcherTableau.contractingWith_ddeCollocationSlopeMap`,
  `ButcherTableau.existsUnique_isFixedPt_ddeCollocationSlopeMap`,
  `ButcherTableau.norm_ddeCollocationIterPoly_sub_le`,
  `ButcherTableau.norm_ddeCollocationIterPoly_sub_apriori_le`,
  `ButcherTableau.tendstoUniformlyOn_ddeCollocationIterPoly`: exact collocation characterization,
  Banach contraction, and geometric uniform waveform convergence on unconstrained steps.
* `ButcherTableau.mono_propagatedDiscontinuities`,
  `ButcherTableau.add_nsmul_mem_propagatedDiscontinuities`,
  `ButcherTableau.exists_stateDepDiscontinuity_of_sign_change`,
  `ButcherTableau.strictMonoOn_sub_stateDepDelay`,
  `ButcherTableau.unique_stateDepDiscontinuity_of_lipschitz`: discontinuity propagation lattice
  inclusion, sign-change root enclosure, and Lipschitz uniqueness.
* `ButcherTableau.unconstrained_midpoint_dde_witness`,
  `ButcherTableau.not_exists_fixedPt_ddeCollocationSlopeMap_threshold`: overlapping-step positive
  witness and critical contraction-threshold sharpness counterexample.

## References

* A. Bellen and M. Zennaro, *Numerical Methods for Delay Differential Equations*, Numerical
  Mathematics and Scientific Computation, Oxford University Press, Oxford, 2003,
  ISBN 0-19-850654-6.
* E. Hairer, S. P. Nørsett, and G. Wanner, *Solving Ordinary Differential Equations I: Nonstiff
  Problems*, 2nd rev. ed., Springer Series in Computational Mathematics **8**, Springer-Verlag,
  Berlin, 1993, Section II.15.

## Tags

delay differential equations, collocation Runge-Kutta, waveform relaxation, Banach contraction,
discontinuity tracking
-/

public section

open scoped Polynomial Topology

namespace ButcherTableau

/-! ### History Splicing and Enclosed Ordinary Vector Fields -/

section EnclosedField

/-- Spliced history-candidate trajectory agreeing with `hist` on `(-∞, tPrev]` and `cand` on
`(tPrev, ∞)`. -/
@[expose] noncomputable def historySplice {E : Type*} (tPrev : ℝ) (hist cand : ℝ → E) (t : ℝ) :
    E :=
  if t ≤ tPrev then hist t else cand t

/-- Definitional unfolding of `historySplice`. -/
lemma historySplice_def {E : Type*} (tPrev : ℝ) (hist cand : ℝ → E) :
    historySplice tPrev hist cand = fun t ↦ if t ≤ tPrev then hist t else cand t := rfl

/-- On `t ≤ tPrev`, `historySplice` evaluates to `hist t`. -/
@[simp, grind =] lemma historySplice_of_le {E : Type*} {tPrev t : ℝ} (ht : t ≤ tPrev)
    (hist cand : ℝ → E) : historySplice tPrev hist cand t = hist t := by
  rw [historySplice, ite_eq_left_of_eq_true _ _ (eq_true ht)]

/-- On `tPrev < t`, `historySplice` evaluates to `cand t`. -/
@[simp, grind =] lemma historySplice_of_gt {E : Type*} {tPrev t : ℝ} (ht : tPrev < t)
    (hist cand : ℝ → E) : historySplice tPrev hist cand t = cand t := by
  rw [historySplice, ite_eq_right_of_eq_false _ _ (eq_false (not_le.mpr ht))]

/-- Splicing a trajectory with itself leaves it unchanged. -/
@[simp, grind =] lemma historySplice_self {E : Type*} (tPrev : ℝ) (hist : ℝ → E) :
    historySplice tPrev hist hist = hist := by
  ext t; dsimp only [historySplice]; exact ite_self (hist t)

/-- Splicing `hist` continuous on `(-∞, tPrev]` with `cand` continuous on `[tPrev, ∞)` yields a
globally continuous trajectory whenever `hist tPrev = cand tPrev`. -/
theorem continuous_historySplice {X : Type*} [TopologicalSpace X] {tPrev : ℝ} {hist cand : ℝ → X}
    (hhist : ContinuousOn hist (Set.Iic tPrev)) (hcand : ContinuousOn cand (Set.Ici tPrev))
    (hmatch : hist tPrev = cand tPrev) : Continuous (historySplice tPrev hist cand) := by
  have hleft : ContinuousOn (historySplice tPrev hist cand) (Set.Iic tPrev) :=
    hhist.congr fun t ht ↦ historySplice_of_le ht hist cand
  have hright : ContinuousOn (historySplice tPrev hist cand) (Set.Ici tPrev) :=
    hcand.congr fun t ht ↦ by
      rcases eq_or_lt_of_le (Set.mem_Ici.mp ht) with rfl | hgt
      · rw [historySplice_of_le le_rfl, hmatch]
      · exact historySplice_of_gt hgt hist cand
  rw [← continuousOn_univ, ← Set.Iic_union_Ici (a := tPrev)]
  exact hleft.union_of_isClosed hright isClosed_Iic isClosed_Ici

/-- Pointwise perturbation bound for `historySplice`: if `‖cand₁ s - cand₂ s‖ ≤ C` (`0 ≤ C`) on
`[tPrev, tNext]`, then the spliced difference is bounded by `C` for every `t ≤ tNext`. -/
theorem norm_historySplice_sub_le {E : Type*} [NormedAddCommGroup E] {tPrev tNext t C : ℝ}
    {hist cand₁ cand₂ : ℝ → E} (ht : t ≤ tNext)
    (hcand : ∀ s ∈ Set.Icc tPrev tNext, ‖cand₁ s - cand₂ s‖ ≤ C) (hC : 0 ≤ C) :
    ‖historySplice tPrev hist cand₁ t - historySplice tPrev hist cand₂ t‖ ≤ C := by
  by_cases hle : t ≤ tPrev
  · rw [historySplice_of_le hle, historySplice_of_le hle, sub_self, norm_zero]; exact hC
  · have hgt : tPrev < t := not_le.mp hle
    rw [historySplice_of_gt hgt, historySplice_of_gt hgt]; exact hcand t ⟨hgt.le, ht⟩

/-- Non-autonomous ordinary vector field obtained by enclosing `interp : ℝ → E` inside the delayed
arguments `t - τ i t u` of `f : ℝ → E → (ι → E) → E`. -/
@[expose] def enclosedDelayField {E ι : Type*} (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ → E → ℝ)
    (interp : ℝ → E) (t : ℝ) (u : E) : E :=
  f t u (fun i ↦ interp (t - τ i t u))

/-- Definitional unfolding of `enclosedDelayField`. -/
lemma enclosedDelayField_def {E ι : Type*} (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ → E → ℝ)
    (interp : ℝ → E) :
    enclosedDelayField f τ interp = fun t u ↦ f t u (fun i ↦ interp (t - τ i t u)) := rfl

/-- Evaluation formula for `enclosedDelayField`. -/
@[simp, grind =] lemma enclosedDelayField_apply {E ι : Type*} (f : ℝ → E → (ι → E) → E)
    (τ : ι → ℝ → E → ℝ) (interp : ℝ → E) (t : ℝ) (u : E) :
    enclosedDelayField f τ interp t u = f t u (fun i ↦ interp (t - τ i t u)) := rfl

/-- Single constant-delay specialization `f t u (interp (t - τ))` of `enclosedDelayField`. -/
@[expose] def enclosedConstDelayField {E : Type*} (f : ℝ → E → E → E) (τ : ℝ) (interp : ℝ → E)
    (t : ℝ) (u : E) : E :=
  f t u (interp (t - τ))

/-- Definitional unfolding of `enclosedConstDelayField`. -/
lemma enclosedConstDelayField_def {E : Type*} (f : ℝ → E → E → E) (τ : ℝ) (interp : ℝ → E) :
    enclosedConstDelayField f τ interp = fun t u ↦ f t u (interp (t - τ)) := rfl

/-- Evaluation formula for `enclosedConstDelayField`. -/
@[simp, grind =] lemma enclosedConstDelayField_apply {E : Type*} (f : ℝ → E → E → E) (τ : ℝ)
    (interp : ℝ → E) (t : ℝ) (u : E) :
    enclosedConstDelayField f τ interp t u = f t u (interp (t - τ)) := rfl

/-- `enclosedConstDelayField` is the `Unit`-indexed constant-lag case of `enclosedDelayField`. -/
theorem enclosedConstDelayField_eq_enclosedDelayField {E : Type*} (f : ℝ → E → E → E) (τ : ℝ)
    (interp : ℝ → E) : enclosedConstDelayField f τ interp =
      enclosedDelayField (fun t u w ↦ f t u (w ())) (fun (_ : Unit) _ _ ↦ τ) interp := rfl

/-- **Derivative exactness equivalence**: when `interp` agrees with `x` at every retarded point
`t - τ i t (x t)`, `enclosedDelayField` matches the exact DDE derivative within `S` at `t`. -/
theorem hasDerivWithinAt_enclosedDelayField_iff {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ → E → ℝ} {interp x : ℝ → E}
    {S : Set ℝ} {t : ℝ} (hinterp : ∀ i : ι, interp (t - τ i t (x t)) = x (t - τ i t (x t))) :
    HasDerivWithinAt x (enclosedDelayField f τ interp t (x t)) S t ↔
      HasDerivWithinAt x (f t (x t) (fun i ↦ x (t - τ i t (x t)))) S t := by
  rw [enclosedDelayField_apply, funext hinterp]

/-- **Past-agreement derivative exactness**: if `interp` agrees with `x` on `(-∞, T]`, `t ≤ T`, and
`0 ≤ τ i t (x t)`, then the enclosed ODE within `S` at `t` is equivalent to the exact DDE. -/
theorem hasDerivWithinAt_enclosedDelayField_iff_of_eqOn_Iic {E ι : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ → E → ℝ} {interp x : ℝ → E}
    {S : Set ℝ} {t T : ℝ} (heq : Set.EqOn interp x (Set.Iic T)) (ht : t ≤ T)
    (hτ : ∀ i : ι, 0 ≤ τ i t (x t)) :
    HasDerivWithinAt x (enclosedDelayField f τ interp t (x t)) S t ↔
      HasDerivWithinAt x (f t (x t) (fun i ↦ x (t - τ i t (x t)))) S t :=
  hasDerivWithinAt_enclosedDelayField_iff fun i ↦ heq (Set.mem_Iic.mpr (by linarith [hτ i]))

end EnclosedField

/-! ### Constrained Step Invariance and Explicit Collocation Completion -/

private lemma stage_delay_le_prev_of_step_le_delay {s : ℕ} {E ι : Type*} {T : ButcherTableau s}
    {τ : ι → ℝ → E → ℝ} {tPrev h δ : ℝ} (hh0 : 0 ≤ h) (hhδ : h ≤ δ)
    (hc : ∀ j : Fin s, T.nodes j ≤ 1) (hτ : ∀ (i : ι) (t : ℝ) (u : E), δ ≤ τ i t u)
    (j : Fin s) (u : E) (i : ι) :
    tPrev + h * T.nodes j - τ i (tPrev + h * T.nodes j) u ≤ tPrev := by
  linarith [show h * T.nodes j ≤ h by nlinarith [hc j], hτ i (tPrev + h * T.nodes j) u]

private lemma enclosedDelayField_historySplice_eq {E ι : Type*}
    {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ → E → ℝ} {tPrev : ℝ} {hist cand : ℝ → E}
    {t : ℝ} {u : E} (hpast : ∀ i : ι, t - τ i t u ≤ tPrev) :
    enclosedDelayField f τ (historySplice tPrev hist cand) t u =
      enclosedDelayField f τ hist t u := by
  simp only [enclosedDelayField_apply]
  congr 1
  exact funext fun i ↦ historySplice_of_le (hpast i) hist cand

section ConstrainedStep

variable {s : ℕ} {E : Type*} [AddCommMonoid E] [Module ℝ E]

/-- Non-autonomous Runge–Kutta stage map for the enclosed spliced delay vector field. -/
@[expose] noncomputable def ddeStageMap (T : ButcherTableau s) {ι : Type*}
    (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (hist cand : ℝ → E)
    (yPrev : E) (Y : Fin s → E) : Fin s → E :=
  T.stageMapNonauto (enclosedDelayField f τ (historySplice tPrev hist cand)) tPrev h yPrev Y

/-- Definitional unfolding of `ddeStageMap`. -/
lemma ddeStageMap_def (T : ButcherTableau s) {ι : Type*} (f : ℝ → E → (ι → E) → E)
    (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (hist cand : ℝ → E) (yPrev : E) (Y : Fin s → E) :
    T.ddeStageMap f τ tPrev h hist cand yPrev Y =
      T.stageMapNonauto (enclosedDelayField f τ (historySplice tPrev hist cand)) tPrev h yPrev Y :=
  rfl

/-- Stage-wise evaluation formula for `ddeStageMap`. -/
@[simp, grind =] lemma ddeStageMap_apply (T : ButcherTableau s) {ι : Type*}
    (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (hist cand : ℝ → E) (yPrev : E)
    (Y : Fin s → E) (m : Fin s) :
    T.ddeStageMap f τ tPrev h hist cand yPrev Y m =
      yPrev + h • ∑ j : Fin s, T.matrix m j • f (tPrev + h * T.nodes j) (Y j)
        (fun i ↦ historySplice tPrev hist cand
          (tPrev + h * T.nodes j - τ i (tPrev + h * T.nodes j) (Y j))) := rfl

/-- Non-autonomous Runge–Kutta stage readout for the enclosed spliced delay vector field. -/
@[expose] noncomputable def ddeStageOut (T : ButcherTableau s) {ι : Type*}
    (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (hist cand : ℝ → E)
    (yPrev : E) (Y : Fin s → E) : E :=
  T.stageOutNonauto (enclosedDelayField f τ (historySplice tPrev hist cand)) tPrev h yPrev Y

/-- Definitional unfolding of `ddeStageOut`. -/
lemma ddeStageOut_def (T : ButcherTableau s) {ι : Type*} (f : ℝ → E → (ι → E) → E)
    (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (hist cand : ℝ → E) (yPrev : E) (Y : Fin s → E) :
    T.ddeStageOut f τ tPrev h hist cand yPrev Y =
      T.stageOutNonauto (enclosedDelayField f τ (historySplice tPrev hist cand)) tPrev h yPrev Y :=
  rfl

/-- Readout evaluation formula for `ddeStageOut`. -/
@[simp, grind =] lemma ddeStageOut_apply (T : ButcherTableau s) {ι : Type*}
    (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (hist cand : ℝ → E) (yPrev : E)
    (Y : Fin s → E) :
    T.ddeStageOut f τ tPrev h hist cand yPrev Y =
      yPrev + h • ∑ j : Fin s, T.weights j • f (tPrev + h * T.nodes j) (Y j)
        (fun i ↦ historySplice tPrev hist cand
          (tPrev + h * T.nodes j - τ i (tPrev + h * T.nodes j) (Y j))) := rfl

/-- **Past-domain stage independence**: if every retarded stage argument lies in `(-∞, tPrev]`,
`ddeStageMap` coincides with the pure-history non-autonomous stage map, independently of `cand`. -/
theorem ddeStageMap_eq_of_le_prev (T : ButcherTableau s) {ι : Type*} {f : ℝ → E → (ι → E) → E}
    {τ : ι → ℝ → E → ℝ} {tPrev h : ℝ} (hist cand : ℝ → E) (yPrev : E) {Y : Fin s → E}
    (hpast : ∀ (j : Fin s) (i : ι),
      tPrev + h * T.nodes j - τ i (tPrev + h * T.nodes j) (Y j) ≤ tPrev) :
    T.ddeStageMap f τ tPrev h hist cand yPrev Y =
      T.stageMapNonauto (enclosedDelayField f τ hist) tPrev h yPrev Y := by
  ext m
  rw [ddeStageMap_def, stageMapNonauto_apply, stageMapNonauto_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [enclosedDelayField_historySplice_eq (hpast j)]

/-- **Past-domain readout independence**: if every retarded stage argument lies in `(-∞, tPrev]`,
`ddeStageOut` coincides with the pure-history non-autonomous readout, independently of `cand`. -/
theorem ddeStageOut_eq_of_le_prev (T : ButcherTableau s) {ι : Type*} {f : ℝ → E → (ι → E) → E}
    {τ : ι → ℝ → E → ℝ} {tPrev h : ℝ} (hist cand : ℝ → E) (yPrev : E) {Y : Fin s → E}
    (hpast : ∀ (j : Fin s) (i : ι),
      tPrev + h * T.nodes j - τ i (tPrev + h * T.nodes j) (Y j) ≤ tPrev) :
    T.ddeStageOut f τ tPrev h hist cand yPrev Y =
      T.stageOutNonauto (enclosedDelayField f τ hist) tPrev h yPrev Y := by
  rw [ddeStageOut_def, stageOutNonauto_apply, stageOutNonauto_apply]
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [enclosedDelayField_historySplice_eq (hpast j)]

section StepLeDelay

variable (T : ButcherTableau s) {ι : Type*} {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ → E → ℝ}
  {tPrev h δ : ℝ}

/-- **Constrained-step stage independence**: when `0 ≤ h ≤ δ`, `T.nodes j ≤ 1`, and `δ ≤ τ i t u`,
`ddeStageMap` coincides identically with `T.stageMapNonauto (enclosedDelayField f τ hist)`. -/
theorem ddeStageMap_eq_of_step_le_delay (hh0 : 0 ≤ h) (hhδ : h ≤ δ)
    (hc : ∀ j : Fin s, T.nodes j ≤ 1) (hτ : ∀ (i : ι) (t : ℝ) (u : E), δ ≤ τ i t u)
    (hist cand : ℝ → E) (yPrev : E) (Y : Fin s → E) :
    T.ddeStageMap f τ tPrev h hist cand yPrev Y =
      T.stageMapNonauto (enclosedDelayField f τ hist) tPrev h yPrev Y :=
  T.ddeStageMap_eq_of_le_prev hist cand yPrev fun j i ↦
    stage_delay_le_prev_of_step_le_delay hh0 hhδ hc hτ j (Y j) i

/-- **Constrained-step readout independence**: when `0 ≤ h ≤ δ`, `T.nodes j ≤ 1`, and
`δ ≤ τ i t u`, `ddeStageOut` coincides with `T.stageOutNonauto (enclosedDelayField f τ hist)`. -/
theorem ddeStageOut_eq_of_step_le_delay (hh0 : 0 ≤ h) (hhδ : h ≤ δ)
    (hc : ∀ j : Fin s, T.nodes j ≤ 1) (hτ : ∀ (i : ι) (t : ℝ) (u : E), δ ≤ τ i t u)
    (hist cand : ℝ → E) (yPrev : E) (Y : Fin s → E) :
    T.ddeStageOut f τ tPrev h hist cand yPrev Y =
      T.stageOutNonauto (enclosedDelayField f τ hist) tPrev h yPrev Y :=
  T.ddeStageOut_eq_of_le_prev hist cand yPrev fun j i ↦
    stage_delay_le_prev_of_step_le_delay hh0 hhδ hc hτ j (Y j) i

/-- Under `0 ≤ h ≤ δ`, `T.nodes j ≤ 1`, and `δ ≤ τ i t u`, `explicitStagesNonauto` for the spliced
enclosed field agrees with that of `enclosedDelayField f τ hist`, independently of `cand`. -/
theorem explicitStagesNonauto_enclosedDelayField_eq_of_step_le_delay (hh0 : 0 ≤ h) (hhδ : h ≤ δ)
    (hc : ∀ j : Fin s, T.nodes j ≤ 1) (hτ : ∀ (i : ι) (t : ℝ) (u : E), δ ≤ τ i t u)
    (hist cand : ℝ → E) (yPrev : E) :
    T.explicitStagesNonauto (enclosedDelayField f τ (historySplice tPrev hist cand))
        tPrev h yPrev =
      T.explicitStagesNonauto (enclosedDelayField f τ hist) tPrev h yPrev := by
  ext m
  suffices hrec : ∀ k : ℕ, ∀ r : Fin s, r.1 = k →
      T.explicitStagesNonauto (enclosedDelayField f τ (historySplice tPrev hist cand))
          tPrev h yPrev r =
        T.explicitStagesNonauto (enclosedDelayField f τ hist) tPrev h yPrev r from
    hrec m.1 m rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro r hr
    rw [explicitStagesNonauto_apply, explicitStagesNonauto_apply]
    congr 2
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < r.1
    · simp only [hj, ↓reduceIte, ih j.1 (hr ▸ hj) j rfl]
      rw [enclosedDelayField_historySplice_eq fun i ↦
        stage_delay_le_prev_of_step_le_delay hh0 hhδ hc hτ j _ i]
    · simp [hj]

/-- Under `0 ≤ h ≤ δ`, `T.nodes j ≤ 1`, and `δ ≤ τ i t u`, `explicitStepNonauto` for the spliced
enclosed field agrees with that of `enclosedDelayField f τ hist`, independently of `cand`. -/
theorem explicitStepNonauto_enclosedDelayField_eq_of_step_le_delay (hh0 : 0 ≤ h) (hhδ : h ≤ δ)
    (hc : ∀ j : Fin s, T.nodes j ≤ 1) (hτ : ∀ (i : ι) (t : ℝ) (u : E), δ ≤ τ i t u)
    (hist cand : ℝ → E) (yPrev : E) :
    T.explicitStepNonauto (enclosedDelayField f τ (historySplice tPrev hist cand))
        tPrev h yPrev =
      T.explicitStepNonauto (enclosedDelayField f τ hist) tPrev h yPrev := by
  rw [explicitStepNonauto_apply, explicitStepNonauto_apply,
    T.explicitStagesNonauto_enclosedDelayField_eq_of_step_le_delay hh0 hhδ hc hτ hist cand yPrev,
    ← ddeStageOut_def, T.ddeStageOut_eq_of_step_le_delay hh0 hhδ hc hτ hist cand yPrev]

end StepLeDelay
end ConstrainedStep

section ExplicitCollocationStep

variable {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Explicit-stage collocation completion operator on `[tPrev, tPrev + h]`: evaluates the recursive
explicit stages of `T` for `g := enclosedDelayField f τ (historySplice tPrev hist cand)` and
returns `collocationPoly` on `ξ` with slopes `m ↦ g (tPrev + h * T.nodes m) (Y m)`. -/
@[expose] noncomputable def ddeExplicitCollocationStep (T : ButcherTableau (M + 1)) {ι : Type*}
    (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (ξ : Fin (M + 1) → ℝ)
    (hist : ℝ → E) (yPrev : E) (cand : ℝ → E) : ℝ → E :=
  let g := enclosedDelayField f τ (historySplice tPrev hist cand)
  let Y := T.explicitStagesNonauto g tPrev h yPrev
  collocationPoly tPrev h ξ yPrev (fun m ↦ g (tPrev + h * T.nodes m) (Y m))

/-- Definitional unfolding of `ddeExplicitCollocationStep`. -/
lemma ddeExplicitCollocationStep_def (T : ButcherTableau (M + 1)) {ι : Type*}
    (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (ξ : Fin (M + 1) → ℝ)
    (hist : ℝ → E) (yPrev : E) (cand : ℝ → E) :
    T.ddeExplicitCollocationStep f τ tPrev h ξ hist yPrev cand =
      let g := enclosedDelayField f τ (historySplice tPrev hist cand)
      let Y := T.explicitStagesNonauto g tPrev h yPrev
      collocationPoly tPrev h ξ yPrev (fun m ↦ g (tPrev + h * T.nodes m) (Y m)) := rfl

/-- Pointwise evaluation formula for `ddeExplicitCollocationStep`. -/
@[simp, grind =] lemma ddeExplicitCollocationStep_apply (T : ButcherTableau (M + 1)) {ι : Type*}
    (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (ξ : Fin (M + 1) → ℝ)
    (hist : ℝ → E) (yPrev : E) (cand : ℝ → E) (t : ℝ) :
    T.ddeExplicitCollocationStep f τ tPrev h ξ hist yPrev cand t =
      yPrev + ∫ s in tPrev..t, Lagrange.nodalReconstruct (fun j ↦ tPrev + h * ξ j)
        (fun m ↦
          let g := enclosedDelayField f τ (historySplice tPrev hist cand)
          g (tPrev + h * T.nodes m) (T.explicitStagesNonauto g tPrev h yPrev m)) s := rfl

/-- **Constrained-step explicit collocation invariance**: when `0 ≤ h ≤ δ`, `T.nodes m ≤ 1`, and
`δ ≤ τ i t u`, `ddeExplicitCollocationStep` depends only on `hist` and is independent of `cand`. -/
theorem ddeExplicitCollocationStep_eq_of_step_le_delay (T : ButcherTableau (M + 1)) {ι : Type*}
    {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ → E → ℝ} {tPrev h δ : ℝ} (hh0 : 0 ≤ h) (hhδ : h ≤ δ)
    (hc : ∀ m : Fin (M + 1), T.nodes m ≤ 1) (hτ : ∀ (i : ι) (t : ℝ) (u : E), δ ≤ τ i t u)
    (ξ : Fin (M + 1) → ℝ) (hist : ℝ → E) (yPrev : E) (cand : ℝ → E) :
    T.ddeExplicitCollocationStep f τ tPrev h ξ hist yPrev cand =
      collocationPoly tPrev h ξ yPrev (fun m ↦
        enclosedDelayField f τ hist (tPrev + h * T.nodes m)
          (T.explicitStagesNonauto (enclosedDelayField f τ hist) tPrev h yPrev m)) := by
  rw [ddeExplicitCollocationStep_def]
  dsimp only
  have hY := T.explicitStagesNonauto_enclosedDelayField_eq_of_step_le_delay (f := f)
    (tPrev := tPrev) hh0 hhδ hc hτ hist cand yPrev
  congr 1
  ext m
  rw [hY, enclosedDelayField_historySplice_eq fun i ↦
    stage_delay_le_prev_of_step_le_delay hh0 hhδ hc hτ m _ i]

/-- **One-step early termination of constrained explicit-collocation waveform iteration**: when
`0 ≤ h ≤ δ`, `T.nodes m ≤ 1`, and `δ ≤ τ i t u`, for every initial extrapolation `cand₀`, the first
iterate `cand₁ := T.ddeExplicitCollocationStep f τ tPrev h ξ hist yPrev cand₀` is an exact fixed
point of `T.ddeExplicitCollocationStep f τ tPrev h ξ hist yPrev`. -/
theorem ddeExplicitCollocationStep_idempotent_of_step_le_delay (T : ButcherTableau (M + 1))
    {ι : Type*} {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ → E → ℝ} {tPrev h δ : ℝ} (hh0 : 0 ≤ h)
    (hhδ : h ≤ δ) (hc : ∀ m : Fin (M + 1), T.nodes m ≤ 1)
    (hτ : ∀ (i : ι) (t : ℝ) (u : E), δ ≤ τ i t u) (ξ : Fin (M + 1) → ℝ) (hist : ℝ → E)
    (yPrev : E) (cand₀ : ℝ → E) :
    let cand₁ := T.ddeExplicitCollocationStep f τ tPrev h ξ hist yPrev cand₀
    T.ddeExplicitCollocationStep f τ tPrev h ξ hist yPrev cand₁ = cand₁ := by
  dsimp only
  rw [T.ddeExplicitCollocationStep_eq_of_step_le_delay hh0 hhδ hc hτ ξ hist yPrev
      (T.ddeExplicitCollocationStep f τ tPrev h ξ hist yPrev cand₀),
    T.ddeExplicitCollocationStep_eq_of_step_le_delay hh0 hhδ hc hτ ξ hist yPrev cand₀]

end ExplicitCollocationStep

/-! ### Unconstrained Collocation Waveform Fixed-Point Iteration -/

section CollocationLebesgueInt

/-- Integrated collocation Lebesgue constant `∑ r, ∫₀^1 |ℓ_r(τ)| dτ` on `[0, 1]` for node tuple
`ξ : Fin (M + 1) → ℝ`. -/
@[expose] noncomputable def collocationLebesgueIntConst {M : ℕ} (ξ : Fin (M + 1) → ℝ) : ℝ :=
  ∑ r : Fin (M + 1), ∫ τ in (0 : ℝ)..1, |(Lagrange.basis Finset.univ ξ r).eval τ|

/-- Definitional unfolding of `collocationLebesgueIntConst`. -/
lemma collocationLebesgueIntConst_def {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    collocationLebesgueIntConst ξ =
      ∑ r : Fin (M + 1), ∫ τ in (0 : ℝ)..1, |(Lagrange.basis Finset.univ ξ r).eval τ| := rfl

/-- `collocationLebesgueIntConst ξ` equals the `[0, 1]` integral of `Lagrange.lebesgueSum ξ`. -/
theorem collocationLebesgueIntConst_eq_integral_lebesgueSum {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    collocationLebesgueIntConst ξ = ∫ τ in (0 : ℝ)..1, Lagrange.lebesgueSum ξ τ := by
  rw [collocationLebesgueIntConst_def, ← intervalIntegral.integral_finsetSum fun r _ ↦
    (Lagrange.basis Finset.univ ξ r).continuous.abs.intervalIntegrable 0 1]
  exact intervalIntegral.integral_congr fun τ _ ↦ (Lagrange.lebesgueSum_apply ξ τ).symm

/-- The integrated collocation Lebesgue constant is non-negative for every node tuple `ξ`. -/
theorem collocationLebesgueIntConst_nonneg {M : ℕ} (ξ : Fin (M + 1) → ℝ) :
    0 ≤ collocationLebesgueIntConst ξ :=
  Finset.sum_nonneg fun _ _ ↦
    intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _

/-- For pairwise distinct nodes `ξ`, `1 ≤ collocationLebesgueIntConst ξ`. -/
theorem one_le_collocationLebesgueIntConst {M : ℕ} {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) : 1 ≤ collocationLebesgueIntConst ξ := by
  rw [collocationLebesgueIntConst_eq_integral_lebesgueSum]
  have h1 : (∫ _ in (0 : ℝ)..1, (1 : ℝ)) = 1 := by simp
  conv_lhs => rw [← h1]
  exact intervalIntegral.integral_mono_on zero_le_one
    (continuous_const.intervalIntegrable (μ := MeasureTheory.volume) 0 1)
    ((Lagrange.continuous_lebesgueSum ξ).intervalIntegrable 0 1) fun τ _ ↦
    Lagrange.one_le_lebesgueSum hξ τ

/-- For a single collocation node (`M = 0`), `collocationLebesgueIntConst ξ = 1`. -/
@[simp, grind =] theorem collocationLebesgueIntConst_zero (ξ : Fin 1 → ℝ) :
    collocationLebesgueIntConst ξ = 1 := by
  have hbasis : Lagrange.basis Finset.univ ξ 0 = 1 := by rw [Lagrange.basis]; simp
  rw [collocationLebesgueIntConst_def, Fin.sum_univ_one, hbasis]; simp

end CollocationLebesgueInt

section UnconstrainedCollocation

variable {M : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Unconstrained collocation stage-slope fixed-point operator on `Fin (M + 1) → E`. -/
@[expose] noncomputable def ddeCollocationSlopeMap {ι : Type*} (f : ℝ → E → (ι → E) → E)
    (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (ξ : Fin (M + 1) → ℝ) (hist : ℝ → E) (yPrev : E)
    (K : Fin (M + 1) → E) : Fin (M + 1) → E :=
  fun m ↦ enclosedDelayField f τ (historySplice tPrev hist (collocationPoly tPrev h ξ yPrev K))
    (tPrev + h * ξ m) (collocationPoly tPrev h ξ yPrev K (tPrev + h * ξ m))

/-- Definitional unfolding of `ddeCollocationSlopeMap`. -/
lemma ddeCollocationSlopeMap_def {ι : Type*} (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ → E → ℝ)
    (tPrev h : ℝ) (ξ : Fin (M + 1) → ℝ) (hist : ℝ → E) (yPrev : E) (K : Fin (M + 1) → E) :
    ddeCollocationSlopeMap f τ tPrev h ξ hist yPrev K = fun m ↦
      enclosedDelayField f τ (historySplice tPrev hist (collocationPoly tPrev h ξ yPrev K))
        (tPrev + h * ξ m) (collocationPoly tPrev h ξ yPrev K (tPrev + h * ξ m)) := rfl

/-- Componentwise evaluation formula for `ddeCollocationSlopeMap`. -/
@[grind =] lemma ddeCollocationSlopeMap_apply {ι : Type*} (f : ℝ → E → (ι → E) → E)
    (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (ξ : Fin (M + 1) → ℝ) (hist : ℝ → E) (yPrev : E)
    (K : Fin (M + 1) → E) (m : Fin (M + 1)) :
    ddeCollocationSlopeMap f τ tPrev h ξ hist yPrev K m =
      enclosedDelayField f τ (historySplice tPrev hist (collocationPoly tPrev h ξ yPrev K))
        (tPrev + h * ξ m) (collocationPoly tPrev h ξ yPrev K (tPrev + h * ξ m)) := rfl

/-- The `n`-th iterated collocation waveform generated from initial slope guess `K₀`. -/
@[expose] noncomputable def ddeCollocationIterPoly {ι : Type*} (f : ℝ → E → (ι → E) → E)
    (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (ξ : Fin (M + 1) → ℝ) (hist : ℝ → E) (yPrev : E)
    (K₀ : Fin (M + 1) → E) (n : ℕ) : ℝ → E :=
  collocationPoly tPrev h ξ yPrev ((ddeCollocationSlopeMap f τ tPrev h ξ hist yPrev)^[n] K₀)

/-- Definitional unfolding of `ddeCollocationIterPoly`. -/
lemma ddeCollocationIterPoly_def {ι : Type*} (f : ℝ → E → (ι → E) → E) (τ : ι → ℝ → E → ℝ)
    (tPrev h : ℝ) (ξ : Fin (M + 1) → ℝ) (hist : ℝ → E) (yPrev : E) (K₀ : Fin (M + 1) → E)
    (n : ℕ) : ddeCollocationIterPoly f τ tPrev h ξ hist yPrev K₀ n =
      collocationPoly tPrev h ξ yPrev ((ddeCollocationSlopeMap f τ tPrev h ξ hist yPrev)^[n] K₀) :=
  rfl

/-- Zeroth iterate of `ddeCollocationIterPoly` equals `collocationPoly` at `K₀`. -/
@[simp, grind =] lemma ddeCollocationIterPoly_zero {ι : Type*} (f : ℝ → E → (ι → E) → E)
    (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (ξ : Fin (M + 1) → ℝ) (hist : ℝ → E) (yPrev : E)
    (K₀ : Fin (M + 1) → E) :
    ddeCollocationIterPoly f τ tPrev h ξ hist yPrev K₀ 0 = collocationPoly tPrev h ξ yPrev K₀ :=
  rfl

/-- Every iterated collocation polynomial takes value `yPrev` at `tPrev`. -/
@[simp, grind =] lemma ddeCollocationIterPoly_left {ι : Type*} (f : ℝ → E → (ι → E) → E)
    (τ : ι → ℝ → E → ℝ) (tPrev h : ℝ) (ξ : Fin (M + 1) → ℝ) (hist : ℝ → E) (yPrev : E)
    (K₀ : Fin (M + 1) → E) (n : ℕ) :
    ddeCollocationIterPoly f τ tPrev h ξ hist yPrev K₀ n tPrev = yPrev :=
  collocationPoly_left tPrev h ξ yPrev _

section Complete

variable [CompleteSpace E]

/-- **Uniform collocation polynomial perturbation bound**: on any real Banach space `E`, for
`0 ≤ h` and `t ∈ [tPrev, tPrev + h]`, changing nodal slopes from `K₁` to `K₂` perturbs
`collocationPoly` by at most `h * collocationLebesgueIntConst ξ * ‖K₁ - K₂‖`. -/
theorem norm_collocationPoly_sub_le_on_Icc {tPrev h : ℝ} (hh : 0 ≤ h) (ξ : Fin (M + 1) → ℝ)
    (yPrev : E) (K₁ K₂ : Fin (M + 1) → E) {t : ℝ} (ht : t ∈ Set.Icc tPrev (tPrev + h)) :
    ‖collocationPoly tPrev h ξ yPrev K₁ t - collocationPoly tPrev h ξ yPrev K₂ t‖ ≤
      h * collocationLebesgueIntConst ξ * ‖K₁ - K₂‖ := by
  rcases eq_or_lt_of_le hh with rfl | hh_pos
  · have ht_eq : t = tPrev := le_antisymm (by simpa using ht.2) ht.1
    subst ht_eq
    rw [collocationPoly_left, collocationPoly_left, sub_self, norm_zero, zero_mul, zero_mul]
  · -- Step 1: Parameterize `t = tPrev + h * θ` for `θ ∈ [0, 1]` and combine the two integrals.
    set θ : ℝ := (t - tPrev) / h
    have hθ0 : 0 ≤ θ := div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le
    have hθ1 : θ ≤ 1 := (div_le_one hh_pos).mpr (by linarith [ht.2])
    have ht_eq : t = tPrev + h * θ := by
      dsimp only [θ]; rw [mul_div_cancel₀ _ hh_pos.ne', add_sub_cancel]
    have hcont : ∀ K : Fin (M + 1) → E,
        Continuous (Lagrange.nodalReconstruct (fun j ↦ tPrev + h * ξ j) K) := fun K ↦
      (Lagrange.contDiff_nodalReconstruct (fun j ↦ tPrev + h * ξ j) K 0).continuous
    have hsub : collocationPoly tPrev h ξ yPrev K₁ t - collocationPoly tPrev h ξ yPrev K₂ t =
        ∫ s in tPrev..(tPrev + h * θ),
          Lagrange.nodalReconstruct (fun j ↦ tPrev + h * ξ j) (K₁ - K₂) s := by
      rw [ht_eq, collocationPoly_apply, collocationPoly_apply, add_sub_add_left_eq_sub,
        ← intervalIntegral.integral_sub ((hcont K₁).intervalIntegrable _ _)
          ((hcont K₂).intervalIntegrable _ _)]
      exact intervalIntegral.integral_congr fun s _ ↦ by
        simp only [Lagrange.nodalReconstruct_apply, Pi.sub_apply, smul_sub, Finset.sum_sub_distrib]
    -- Step 2: Rescale `s = tPrev + h * τ` to unit coordinates and expand in the Lagrange basis.
    have hcomp := intervalIntegral.integral_comp_mul_add (a := (0 : ℝ)) (b := θ)
      (f := Lagrange.nodalReconstruct (fun j ↦ tPrev + h * ξ j) (K₁ - K₂)) hh_pos.ne' tPrev
    simp only [mul_zero, zero_add] at hcomp
    have hrew : (∫ τ in (0 : ℝ)..θ, Lagrange.nodalReconstruct ξ (K₁ - K₂) τ) =
        ∫ τ in (0 : ℝ)..θ,
          Lagrange.nodalReconstruct (fun j ↦ tPrev + h * ξ j) (K₁ - K₂) (h * τ + tPrev) :=
      intervalIntegral.integral_congr fun τ _ ↦ by
        rw [add_comm (h * τ) tPrev, Lagrange.nodalReconstruct_affine hh_pos.ne' (K₁ - K₂) τ]
    have hchange : (∫ s in tPrev..(tPrev + h * θ),
          Lagrange.nodalReconstruct (fun j ↦ tPrev + h * ξ j) (K₁ - K₂) s) =
        h • ∑ r : Fin (M + 1),
          (∫ τ in (0 : ℝ)..θ, (Lagrange.basis Finset.univ ξ r).eval τ) • (K₁ - K₂) r := by
      have hstep : (∫ s in tPrev..(tPrev + h * θ),
            Lagrange.nodalReconstruct (fun j ↦ tPrev + h * ξ j) (K₁ - K₂) s) =
          h • ∫ τ in (0 : ℝ)..θ, Lagrange.nodalReconstruct ξ (K₁ - K₂) τ := by
        rw [hrew, hcomp, smul_smul, mul_inv_cancel₀ hh_pos.ne', one_smul, add_comm (h * θ) tPrev]
      rw [hstep]; congr 1; simp_rw [Lagrange.nodalReconstruct_apply]
      have hc : ∀ r : Fin (M + 1),
          Continuous fun τ : ℝ ↦ (Lagrange.basis Finset.univ ξ r).eval τ • (K₁ - K₂) r :=
        fun r ↦ by have := (Lagrange.basis Finset.univ ξ r).continuous; fun_prop
      rw [intervalIntegral.integral_finsetSum fun r _ ↦ (hc r).intervalIntegrable _ _]
      exact Finset.sum_congr rfl fun r _ ↦ intervalIntegral.integral_smul_const _ _
    -- Step 3: Bound each basis integral on `[0, θ] ⊆ [0, 1]` by the integrated Lebesgue constant.
    rw [hsub, hchange, norm_smul, Real.norm_eq_abs, abs_of_pos hh_pos]
    have hb : ∀ r : Fin (M + 1), |∫ τ in (0 : ℝ)..θ, (Lagrange.basis Finset.univ ξ r).eval τ| ≤
        ∫ τ in (0 : ℝ)..1, |(Lagrange.basis Finset.univ ξ r).eval τ| := fun r ↦
      (intervalIntegral.abs_integral_le_integral_abs hθ0).trans
        (intervalIntegral.integral_mono_interval le_rfl hθ0 hθ1
          (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _)
          ((Lagrange.basis Finset.univ ξ r).continuous.abs.intervalIntegrable 0 1))
    calc
      h * ‖∑ r : Fin (M + 1),
          (∫ τ in (0 : ℝ)..θ, (Lagrange.basis Finset.univ ξ r).eval τ) • (K₁ - K₂) r‖
          ≤ h * ∑ r : Fin (M + 1),
              ‖(∫ τ in (0 : ℝ)..θ, (Lagrange.basis Finset.univ ξ r).eval τ) • (K₁ - K₂) r‖ :=
            mul_le_mul_of_nonneg_left (norm_sum_le _ _) hh_pos.le
      _ = h * ∑ r : Fin (M + 1),
            |∫ τ in (0 : ℝ)..θ, (Lagrange.basis Finset.univ ξ r).eval τ| * ‖(K₁ - K₂) r‖ := by
            simp_rw [norm_smul, Real.norm_eq_abs]
      _ ≤ h * ∑ r : Fin (M + 1),
            (∫ τ in (0 : ℝ)..1, |(Lagrange.basis Finset.univ ξ r).eval τ|) * ‖K₁ - K₂‖ :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun r _ ↦
              mul_le_mul (hb r) (norm_le_pi_norm (K₁ - K₂) r) (norm_nonneg _)
                (intervalIntegral.integral_nonneg zero_le_one fun _ _ ↦ abs_nonneg _)) hh_pos.le
      _ = h * collocationLebesgueIntConst ξ * ‖K₁ - K₂‖ := by
            rw [← Finset.sum_mul, collocationLebesgueIntConst_def]; ring

/-- **Exact collocation characterization of unconstrained slope fixed points**: for `h ≠ 0` and
pairwise distinct nodes `ξ`, `K` is a fixed point of `ddeCollocationSlopeMap` if and only if
`u := collocationPoly tPrev h ξ yPrev K` satisfies nodal slope consistency and the exact enclosed
delay ODE collocation condition at every node `tPrev + h * ξ m`. -/
theorem isFixedPt_ddeCollocationSlopeMap_iff {ι : Type*} {f : ℝ → E → (ι → E) → E}
    {τ : ι → ℝ → E → ℝ} {tPrev h : ℝ} (hh : h ≠ 0) {ξ : Fin (M + 1) → ℝ}
    (hξ : Function.Injective ξ) {hist : ℝ → E} {yPrev : E} {K : Fin (M + 1) → E} :
    Function.IsFixedPt (ddeCollocationSlopeMap f τ tPrev h ξ hist yPrev) K ↔
      let u := collocationPoly tPrev h ξ yPrev K
      ∀ m : Fin (M + 1),
        K m = enclosedDelayField f τ (historySplice tPrev hist u)
            (tPrev + h * ξ m) (u (tPrev + h * ξ m)) ∧
          HasDerivAt u
            (enclosedDelayField f τ (historySplice tPrev hist u)
              (tPrev + h * ξ m) (u (tPrev + h * ξ m)))
            (tPrev + h * ξ m) := by
  dsimp only
  refine ⟨fun hK m ↦ ?_, fun hu ↦ funext fun m ↦ ((hu m).1).symm⟩
  have hKm : K m =
      enclosedDelayField f τ (historySplice tPrev hist (collocationPoly tPrev h ξ yPrev K))
        (tPrev + h * ξ m) (collocationPoly tPrev h ξ yPrev K (tPrev + h * ξ m)) :=
    (congrFun hK m).symm
  exact ⟨hKm, hKm ▸ hasDerivAt_collocationPoly_node hh hξ yPrev K m⟩

/-- Every fixed point `K` of `ddeCollocationSlopeMap` (`h ≠ 0`) generates `u := collocationPoly ...`
satisfying `u tPrev = yPrev` whose nodal values solve the `(collocation ξ)` stage equations. -/
theorem isStageSolutionNonauto_of_isFixedPt_ddeCollocationSlopeMap {ι : Type*}
    {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ → E → ℝ} {tPrev h : ℝ} (hh : h ≠ 0)
    {ξ : Fin (M + 1) → ℝ} {hist : ℝ → E} {yPrev : E} {K : Fin (M + 1) → E}
    (hK : Function.IsFixedPt (ddeCollocationSlopeMap f τ tPrev h ξ hist yPrev) K) :
    let u := collocationPoly tPrev h ξ yPrev K
    u tPrev = yPrev ∧ (collocation ξ).IsStageSolutionNonauto
      (enclosedDelayField f τ (historySplice tPrev hist u))
      tPrev h yPrev (fun m ↦ u (tPrev + h * ξ m)) := by
  dsimp only
  refine ⟨collocationPoly_left tPrev h ξ yPrev K, isStageSolutionNonauto_iff_forall.mpr fun m ↦ ?_⟩
  rw [collocationPoly_node hh ξ yPrev K m]; congr 2
  exact Finset.sum_congr rfl fun r _ ↦ by
    rw [collocation_nodes_apply, ← ddeCollocationSlopeMap_apply, congrFun hK r]

section Contraction

variable {ι : Type*} [Fintype ι] {f : ℝ → E → (ι → E) → E} {τ : ι → ℝ → ℝ}
  {tPrev h L_u θ : ℝ} {L_w : ι → ℝ} {ξ : Fin (M + 1) → ℝ}

private lemma nonneg_of_collocation_step_le (hh : 0 ≤ h) (hLu : 0 ≤ L_u)
    (hLw : ∀ i : ι, 0 ≤ L_w i)
    (hstep : h * collocationLebesgueIntConst ξ * (L_u + ∑ i : ι, L_w i) ≤ θ) : 0 ≤ θ :=
  (mul_nonneg (mul_nonneg hh (collocationLebesgueIntConst_nonneg ξ))
    (add_nonneg hLu (Finset.sum_nonneg fun i _ ↦ hLw i))).trans hstep

private lemma norm_ddeCollocationSlopeMap_sub_le (hh : 0 ≤ h)
    (hξ_mem : ∀ m : Fin (M + 1), ξ m ∈ Set.Icc (0 : ℝ) 1) (hτ : ∀ (i : ι) (t : ℝ), 0 ≤ τ i t)
    (hLu : 0 ≤ L_u) (hLw : ∀ i : ι, 0 ≤ L_w i)
    (hf : ∀ t ∈ Set.Icc tPrev (tPrev + h), ∀ (u₁ u₂ : E) (w₁ w₂ : ι → E),
      ‖f t u₁ w₁ - f t u₂ w₂‖ ≤ L_u * ‖u₁ - u₂‖ + ∑ i : ι, L_w i * ‖w₁ i - w₂ i‖)
    (hstep : h * collocationLebesgueIntConst ξ * (L_u + ∑ i : ι, L_w i) ≤ θ)
    (hist : ℝ → E) (yPrev : E) (K₁ K₂ : Fin (M + 1) → E) (m : Fin (M + 1)) :
    ‖ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev K₁ m -
        ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev K₂ m‖ ≤
      θ * ‖K₁ - K₂‖ := by
  let u₁ := collocationPoly tPrev h ξ yPrev K₁
  let u₂ := collocationPoly tPrev h ξ yPrev K₂
  let C : ℝ := h * collocationLebesgueIntConst ξ * ‖K₁ - K₂‖
  have hC0 : 0 ≤ C :=
    mul_nonneg (mul_nonneg hh (collocationLebesgueIntConst_nonneg ξ)) (norm_nonneg _)
  have hu_bound : ∀ s ∈ Set.Icc tPrev (tPrev + h), ‖u₁ s - u₂ s‖ ≤ C := fun s hs ↦
    norm_collocationPoly_sub_le_on_Icc hh ξ yPrev K₁ K₂ hs
  let tm : ℝ := tPrev + h * ξ m
  have htm : tm ∈ Set.Icc tPrev (tPrev + h) :=
    ⟨by nlinarith [(hξ_mem m).1], by nlinarith [(hξ_mem m).2]⟩
  have hsp : ∀ i : ι,
      ‖historySplice tPrev hist u₁ (tm - τ i tm) - historySplice tPrev hist u₂ (tm - τ i tm)‖ ≤ C :=
    fun i ↦ norm_historySplice_sub_le (by linarith [htm.2, hτ i tm]) hu_bound hC0
  rw [ddeCollocationSlopeMap_apply, ddeCollocationSlopeMap_apply,
    enclosedDelayField_apply, enclosedDelayField_apply]
  calc
    ‖f tm (u₁ tm) (fun i ↦ historySplice tPrev hist u₁ (tm - τ i tm)) -
        f tm (u₂ tm) (fun i ↦ historySplice tPrev hist u₂ (tm - τ i tm))‖
        ≤ L_u * ‖u₁ tm - u₂ tm‖ + ∑ i : ι, L_w i *
            ‖historySplice tPrev hist u₁ (tm - τ i tm) -
              historySplice tPrev hist u₂ (tm - τ i tm)‖ := hf tm htm _ _ _ _
    _ ≤ L_u * C + ∑ i : ι, L_w i * C :=
          add_le_add (mul_le_mul_of_nonneg_left (hu_bound tm htm) hLu)
            (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (hsp i) (hLw i))
    _ = h * collocationLebesgueIntConst ξ * (L_u + ∑ i : ι, L_w i) * ‖K₁ - K₂‖ := by
          rw [← Finset.sum_mul]; dsimp only [C]; ring
    _ ≤ θ * ‖K₁ - K₂‖ := mul_le_mul_of_nonneg_right hstep (norm_nonneg _)

/-- **Unconstrained-step Banach contraction**: for `0 ≤ h` (including `h > τ` or `τ = 0`), nodes
`ξ` in `[0, 1]`, non-negative time-dependent lags `τ i t ≥ 0`, and Lipschitz bounds satisfying
`h * collocationLebesgueIntConst ξ * (L_u + ∑ i, L_w i) ≤ θ < 1`, `ddeCollocationSlopeMap` is a
`θ`-contraction on `Fin (M + 1) → E`. -/
theorem contractingWith_ddeCollocationSlopeMap (hh : 0 ≤ h)
    (hξ_mem : ∀ m : Fin (M + 1), ξ m ∈ Set.Icc (0 : ℝ) 1) (hτ : ∀ (i : ι) (t : ℝ), 0 ≤ τ i t)
    (hLu : 0 ≤ L_u) (hLw : ∀ i : ι, 0 ≤ L_w i)
    (hf : ∀ t ∈ Set.Icc tPrev (tPrev + h), ∀ (u₁ u₂ : E) (w₁ w₂ : ι → E),
      ‖f t u₁ w₁ - f t u₂ w₂‖ ≤ L_u * ‖u₁ - u₂‖ + ∑ i : ι, L_w i * ‖w₁ i - w₂ i‖)
    (hθ_nn : 0 ≤ θ) (hθ : θ < 1)
    (hstep : h * collocationLebesgueIntConst ξ * (L_u + ∑ i : ι, L_w i) ≤ θ)
    (hist : ℝ → E) (yPrev : E) :
    ContractingWith ⟨θ, hθ_nn⟩
      (ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev) := by
  refine ⟨by exact_mod_cast hθ, LipschitzWith.of_dist_le_mul fun K₁ K₂ ↦ ?_⟩
  change dist (ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev K₁)
    (ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev K₂) ≤ θ * dist K₁ K₂
  rw [dist_eq_norm, dist_eq_norm]
  exact (pi_norm_le_iff_of_nonneg (mul_nonneg hθ_nn (norm_nonneg _))).2 fun m ↦
    norm_ddeCollocationSlopeMap_sub_le hh hξ_mem hτ hLu hLw hf hstep hist yPrev K₁ K₂ m

/-- **Existence and uniqueness of unconstrained collocation slope fixed points**: whenever
`h * collocationLebesgueIntConst ξ * (L_u + ∑ i, L_w i) ≤ θ < 1`, `ddeCollocationSlopeMap` admits a
unique fixed point `K* : Fin (M + 1) → E` on any real Banach space `E`. -/
theorem existsUnique_isFixedPt_ddeCollocationSlopeMap (hh : 0 ≤ h)
    (hξ_mem : ∀ m : Fin (M + 1), ξ m ∈ Set.Icc (0 : ℝ) 1) (hτ : ∀ (i : ι) (t : ℝ), 0 ≤ τ i t)
    (hLu : 0 ≤ L_u) (hLw : ∀ i : ι, 0 ≤ L_w i)
    (hf : ∀ t ∈ Set.Icc tPrev (tPrev + h), ∀ (u₁ u₂ : E) (w₁ w₂ : ι → E),
      ‖f t u₁ w₁ - f t u₂ w₂‖ ≤ L_u * ‖u₁ - u₂‖ + ∑ i : ι, L_w i * ‖w₁ i - w₂ i‖)
    (hθ : θ < 1) (hstep : h * collocationLebesgueIntConst ξ * (L_u + ∑ i : ι, L_w i) ≤ θ)
    (hist : ℝ → E) (yPrev : E) :
    ∃! K : Fin (M + 1) → E,
      Function.IsFixedPt (ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev) K := by
  let hc := contractingWith_ddeCollocationSlopeMap hh hξ_mem hτ hLu hLw hf
    (nonneg_of_collocation_step_le hh hLu hLw hstep) hθ hstep hist yPrev
  exact ⟨hc.fixedPoint _, hc.fixedPoint_isFixedPt, fun _ hK ↦ hc.fixedPoint_unique hK⟩

/-- **Geometric waveform convergence bound**: for any fixed point `KStar` of
`ddeCollocationSlopeMap` under `θ < 1`, `ddeCollocationIterPoly` satisfies a uniform `O(θ ^ n)`
error bound across `[tPrev, tPrev + h]`. -/
theorem norm_ddeCollocationIterPoly_sub_le (hh : 0 ≤ h)
    (hξ_mem : ∀ m : Fin (M + 1), ξ m ∈ Set.Icc (0 : ℝ) 1) (hτ : ∀ (i : ι) (t : ℝ), 0 ≤ τ i t)
    (hLu : 0 ≤ L_u) (hLw : ∀ i : ι, 0 ≤ L_w i)
    (hf : ∀ t ∈ Set.Icc tPrev (tPrev + h), ∀ (u₁ u₂ : E) (w₁ w₂ : ι → E),
      ‖f t u₁ w₁ - f t u₂ w₂‖ ≤ L_u * ‖u₁ - u₂‖ + ∑ i : ι, L_w i * ‖w₁ i - w₂ i‖)
    (hθ : θ < 1) (hstep : h * collocationLebesgueIntConst ξ * (L_u + ∑ i : ι, L_w i) ≤ θ)
    {hist : ℝ → E} {yPrev : E} {KStar : Fin (M + 1) → E}
    (hKStar : Function.IsFixedPt
      (ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev) KStar)
    (K₀ : Fin (M + 1) → E) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc tPrev (tPrev + h)) :
    ‖ddeCollocationIterPoly f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev K₀ n t -
        collocationPoly tPrev h ξ yPrev KStar t‖ ≤
      h * collocationLebesgueIntConst ξ * θ ^ n * ‖K₀ - KStar‖ := by
  have hθ_nn := nonneg_of_collocation_step_le hh hLu hLw hstep
  let F := ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev
  have hc :=
    contractingWith_ddeCollocationSlopeMap hh hξ_mem hτ hLu hLw hf hθ_nn hθ hstep hist yPrev
  have hiter : ‖F^[n] K₀ - KStar‖ ≤ θ ^ n * ‖K₀ - KStar‖ := by
    induction n with
    | zero => simp
    | succ k ih =>
      conv_lhs => rw [Function.iterate_succ_apply', ← hKStar.eq]
      have hd := hc.2.dist_le_mul (F^[k] K₀) KStar
      rw [dist_eq_norm, dist_eq_norm] at hd
      exact hd.trans ((mul_le_mul_of_nonneg_left ih hθ_nn).trans_eq (by rw [pow_succ']; ring))
  exact (norm_collocationPoly_sub_le_on_Icc hh ξ yPrev (F^[n] K₀) KStar ht).trans
    ((mul_le_mul_of_nonneg_left hiter
      (mul_nonneg hh (collocationLebesgueIntConst_nonneg ξ))).trans_eq (by ring))

/-- **A priori residual waveform error bound**: bounds the uniform error of the `n`-th collocation
waveform iterate purely in terms of the initial residual `‖F K₀ - K₀‖` and `(1 - θ)⁻¹ * θ ^ n`. -/
theorem norm_ddeCollocationIterPoly_sub_apriori_le (hh : 0 ≤ h)
    (hξ_mem : ∀ m : Fin (M + 1), ξ m ∈ Set.Icc (0 : ℝ) 1) (hτ : ∀ (i : ι) (t : ℝ), 0 ≤ τ i t)
    (hLu : 0 ≤ L_u) (hLw : ∀ i : ι, 0 ≤ L_w i)
    (hf : ∀ t ∈ Set.Icc tPrev (tPrev + h), ∀ (u₁ u₂ : E) (w₁ w₂ : ι → E),
      ‖f t u₁ w₁ - f t u₂ w₂‖ ≤ L_u * ‖u₁ - u₂‖ + ∑ i : ι, L_w i * ‖w₁ i - w₂ i‖)
    (hθ : θ < 1) (hstep : h * collocationLebesgueIntConst ξ * (L_u + ∑ i : ι, L_w i) ≤ θ)
    {hist : ℝ → E} {yPrev : E} {KStar : Fin (M + 1) → E}
    (hKStar : Function.IsFixedPt
      (ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev) KStar)
    (K₀ : Fin (M + 1) → E) (n : ℕ) {t : ℝ} (ht : t ∈ Set.Icc tPrev (tPrev + h)) :
    ‖ddeCollocationIterPoly f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev K₀ n t -
        collocationPoly tPrev h ξ yPrev KStar t‖ ≤
      h * collocationLebesgueIntConst ξ * θ ^ n / (1 - θ) *
        ‖ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev K₀ - K₀‖ := by
  have hθ_nn := nonneg_of_collocation_step_le hh hLu hLw hstep
  let F := ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev
  have hc :=
    contractingWith_ddeCollocationSlopeMap hh hξ_mem hτ hLu hLw hf hθ_nn hθ hstep hist yPrev
  have hd := hc.apriori_dist_iterate_fixedPoint_le K₀ n
  rw [← hc.fixedPoint_unique hKStar, dist_eq_norm, dist_comm K₀ (F K₀), dist_eq_norm] at hd
  change ‖F^[n] K₀ - KStar‖ ≤ ‖F K₀ - K₀‖ * θ ^ n / (1 - θ) at hd
  exact (norm_collocationPoly_sub_le_on_Icc hh ξ yPrev (F^[n] K₀) KStar ht).trans
    ((mul_le_mul_of_nonneg_left hd (mul_nonneg hh (collocationLebesgueIntConst_nonneg ξ))).trans_eq
      (by ring))

/-- **Uniform convergence of unconstrained collocation waveform iterates**: under
`h * collocationLebesgueIntConst ξ * (L_u + ∑ i, L_w i) ≤ θ < 1`, `ddeCollocationIterPoly`
converges uniformly on `[tPrev, tPrev + h]` to `collocationPoly tPrev h ξ yPrev KStar`. -/
theorem tendstoUniformlyOn_ddeCollocationIterPoly (hh : 0 ≤ h)
    (hξ_mem : ∀ m : Fin (M + 1), ξ m ∈ Set.Icc (0 : ℝ) 1) (hτ : ∀ (i : ι) (t : ℝ), 0 ≤ τ i t)
    (hLu : 0 ≤ L_u) (hLw : ∀ i : ι, 0 ≤ L_w i)
    (hf : ∀ t ∈ Set.Icc tPrev (tPrev + h), ∀ (u₁ u₂ : E) (w₁ w₂ : ι → E),
      ‖f t u₁ w₁ - f t u₂ w₂‖ ≤ L_u * ‖u₁ - u₂‖ + ∑ i : ι, L_w i * ‖w₁ i - w₂ i‖)
    (hθ : θ < 1) (hstep : h * collocationLebesgueIntConst ξ * (L_u + ∑ i : ι, L_w i) ≤ θ)
    {hist : ℝ → E} {yPrev : E} {KStar : Fin (M + 1) → E}
    (hKStar : Function.IsFixedPt
      (ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev) KStar)
    (K₀ : Fin (M + 1) → E) :
    TendstoUniformlyOn
      (ddeCollocationIterPoly f (fun i t _ ↦ τ i t) tPrev h ξ hist yPrev K₀)
      (collocationPoly tPrev h ξ yPrev KStar)
      Filter.atTop (Set.Icc tPrev (tPrev + h)) := by
  have hθ_nn := nonneg_of_collocation_step_le hh hLu hLw hstep
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  have hpow : Filter.Tendsto (fun n : ℕ ↦
      h * collocationLebesgueIntConst ξ * ‖K₀ - KStar‖ * θ ^ n) Filter.atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_pow_atTop_nhds_zero_of_lt_one hθ_nn hθ).const_mul
      (h * collocationLebesgueIntConst ξ * ‖K₀ - KStar‖)
  filter_upwards [hpow.eventually (gt_mem_nhds hε)] with n hn t ht
  rw [dist_comm, dist_eq_norm]
  have hbd := norm_ddeCollocationIterPoly_sub_le hh hξ_mem hτ hLu hLw hf hθ hstep hKStar K₀ n ht
  exact (hbd.trans_eq (by ring)).trans_lt hn
end Contraction
end Complete
end UnconstrainedCollocation

/-! ### Propagated Discontinuity Lattices and State-Dependent Root Location -/

section DiscontinuityPropagation

/-- Finite set of constant-delay propagated derivative discontinuities up to generation order `k`,
starting from primary jump set `Z₀ : Finset ℝ` and constant lags `τ : Fin m → ℝ`. -/
@[expose] noncomputable def propagatedDiscontinuities (Z₀ : Finset ℝ) {m : ℕ} (τ : Fin m → ℝ) :
    ℕ → Finset ℝ
  | 0 => Z₀
  | k + 1 =>
    propagatedDiscontinuities Z₀ τ k ∪
      (propagatedDiscontinuities Z₀ τ k).biUnion
        (fun ζ ↦ Finset.univ.image (fun r : Fin m ↦ ζ + τ r))

/-- Zero-order propagated discontinuity set equals the primary jump set `Z₀`. -/
@[simp, grind =] lemma propagatedDiscontinuities_zero (Z₀ : Finset ℝ) {m : ℕ} (τ : Fin m → ℝ) :
    propagatedDiscontinuities Z₀ τ 0 = Z₀ := rfl

/-- Recursive step equation for `propagatedDiscontinuities`. -/
@[simp, grind =] lemma propagatedDiscontinuities_succ (Z₀ : Finset ℝ) {m : ℕ} (τ : Fin m → ℝ)
    (k : ℕ) : propagatedDiscontinuities Z₀ τ (k + 1) =
      propagatedDiscontinuities Z₀ τ k ∪ (propagatedDiscontinuities Z₀ τ k).biUnion
        (fun ζ ↦ Finset.univ.image (fun r : Fin m ↦ ζ + τ r)) := rfl

/-- Definitional `Nat.rec` form of `propagatedDiscontinuities`. -/
lemma propagatedDiscontinuities_def (Z₀ : Finset ℝ) {m : ℕ} (τ : Fin m → ℝ) (k : ℕ) :
    propagatedDiscontinuities Z₀ τ k = Nat.rec Z₀
      (fun _ S ↦ S ∪ S.biUnion (fun ζ ↦ Finset.univ.image (fun r : Fin m ↦ ζ + τ r))) k := by
  induction k with | zero => rfl | succ _ ih => simp [ih]

/-- Each generation of `propagatedDiscontinuities` contains the preceding generation. -/
theorem subset_propagatedDiscontinuities_succ (Z₀ : Finset ℝ) {m : ℕ} (τ : Fin m → ℝ) (k : ℕ) :
    propagatedDiscontinuities Z₀ τ k ⊆ propagatedDiscontinuities Z₀ τ (k + 1) :=
  Finset.subset_union_left

/-- Monotonicity of `propagatedDiscontinuities` in the propagation order `k`. -/
theorem mono_propagatedDiscontinuities (Z₀ : Finset ℝ) {m : ℕ} (τ : Fin m → ℝ) {k₁ k₂ : ℕ}
    (hk : k₁ ≤ k₂) :
    propagatedDiscontinuities Z₀ τ k₁ ⊆ propagatedDiscontinuities Z₀ τ k₂ := by
  induction hk with
  | refl => exact Finset.Subset.refl _
  | step _ ih => exact ih.trans (subset_propagatedDiscontinuities_succ Z₀ τ _)

/-- Shifting any order-`k` discontinuity `ζ` forward by lag `τ r` gives an order-`(k + 1)` point. -/
theorem mem_propagatedDiscontinuities_add_delay {Z₀ : Finset ℝ} {m : ℕ} {τ : Fin m → ℝ} {k : ℕ}
    {ζ : ℝ} (hζ : ζ ∈ propagatedDiscontinuities Z₀ τ k) (r : Fin m) :
    ζ + τ r ∈ propagatedDiscontinuities Z₀ τ (k + 1) :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.mpr ⟨ζ, hζ, Finset.mem_image_of_mem _ (Finset.mem_univ r)⟩)

/-- Every `k`-fold echo `ζ₀ + k * τ r` (`k ≤ p`) of `ζ₀ ∈ Z₀` belongs to
`propagatedDiscontinuities Z₀ τ p`. -/
theorem add_nsmul_mem_propagatedDiscontinuities {Z₀ : Finset ℝ} {m : ℕ} {τ : Fin m → ℝ} {ζ₀ : ℝ}
    (hζ₀ : ζ₀ ∈ Z₀) (r : Fin m) {k p : ℕ} (hkp : k ≤ p) :
    ζ₀ + (k : ℝ) * τ r ∈ propagatedDiscontinuities Z₀ τ p := by
  suffices hself : ∀ n : ℕ, ζ₀ + (n : ℝ) * τ r ∈ propagatedDiscontinuities Z₀ τ n from
    mono_propagatedDiscontinuities Z₀ τ hkp (hself k)
  intro n
  induction n with
  | zero => simpa using hζ₀
  | succ l ih =>
    have hcast : ζ₀ + ((l + 1 : ℕ) : ℝ) * τ r = ζ₀ + (l : ℝ) * τ r + τ r := by push_cast; ring
    exact hcast ▸ mem_propagatedDiscontinuities_add_delay ih r

end DiscontinuityPropagation

section StateDepDiscontinuity

/-- State-dependent discontinuity residual `ξ - τ (xApprox ξ) ξ - ζ`, vanishing at times `ξ` where
the retarded argument `ξ - τ (xApprox ξ) ξ` crosses a prior jump point `ζ`. -/
@[expose] def discontinuityResidual {E : Type*} (τ : E → ℝ → ℝ) (xApprox : ℝ → E) (ζ ξ : ℝ) : ℝ :=
  ξ - τ (xApprox ξ) ξ - ζ

/-- Definitional unfolding of `discontinuityResidual`. -/
lemma discontinuityResidual_def {E : Type*} (τ : E → ℝ → ℝ) (xApprox : ℝ → E) (ζ : ℝ) :
    discontinuityResidual τ xApprox ζ = fun ξ ↦ ξ - τ (xApprox ξ) ξ - ζ := rfl

/-- Pointwise evaluation formula for `discontinuityResidual`. -/
@[simp, grind =] lemma discontinuityResidual_apply {E : Type*} (τ : E → ℝ → ℝ) (xApprox : ℝ → E)
    (ζ ξ : ℝ) : discontinuityResidual τ xApprox ζ ξ = ξ - τ (xApprox ξ) ξ - ζ := rfl

/-- `discontinuityResidual τ xApprox ζ ξ = 0` holds if and only if `ζ = ξ - τ (xApprox ξ) ξ`. -/
theorem discontinuityResidual_eq_zero_iff {E : Type*} {τ : E → ℝ → ℝ} {xApprox : ℝ → E}
    {ζ ξ : ℝ} : discontinuityResidual τ xApprox ζ ξ = 0 ↔ ζ = ξ - τ (xApprox ξ) ξ := by
  rw [discontinuityResidual_apply, sub_eq_zero, eq_comm]

/-- Uniform sample grid point `tPrev + (i / N) * (tNext - tPrev)` on `[tPrev, tNext]`. -/
@[expose] noncomputable def uniformSamplePoint (tPrev tNext : ℝ) (N i : ℕ) : ℝ :=
  tPrev + (i : ℝ) / (N : ℝ) * (tNext - tPrev)

/-- Definitional unfolding of `uniformSamplePoint`. -/
lemma uniformSamplePoint_def (tPrev tNext : ℝ) (N i : ℕ) :
    uniformSamplePoint tPrev tNext N i = tPrev + (i : ℝ) / (N : ℝ) * (tNext - tPrev) := rfl

/-- Left endpoint evaluation `uniformSamplePoint tPrev tNext N 0 = tPrev`. -/
@[simp, grind =] lemma uniformSamplePoint_zero (tPrev tNext : ℝ) (N : ℕ) :
    uniformSamplePoint tPrev tNext N 0 = tPrev := by simp [uniformSamplePoint_def]

/-- Right endpoint evaluation `uniformSamplePoint tPrev tNext N N = tNext` for `0 < N`. -/
@[simp] lemma uniformSamplePoint_self (tPrev tNext : ℝ) {N : ℕ} (hN : 0 < N) :
    uniformSamplePoint tPrev tNext N N = tNext := by
  rw [uniformSamplePoint_def, div_self (Nat.cast_ne_zero.mpr hN.ne'), one_mul, add_sub_cancel]

/-- For `tPrev ≤ tNext`, `uniformSamplePoint tPrev tNext N` is monotone in the sample index `i`. -/
theorem monotone_uniformSamplePoint {tPrev tNext : ℝ} (ht : tPrev ≤ tNext) (N : ℕ) :
    Monotone (uniformSamplePoint tPrev tNext N) := fun _ _ hij ↦ by
  rw [uniformSamplePoint_def, uniformSamplePoint_def]
  exact add_le_add_right
    (mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right (Nat.cast_le.mpr hij) (Nat.cast_nonneg N))
      (sub_nonneg.mpr ht)) tPrev

/-- Every sample point `uniformSamplePoint tPrev tNext N i` with `tPrev ≤ tNext`, `0 < N`, and
`i ≤ N` belongs to `[tPrev, tNext]`. -/
theorem uniformSamplePoint_mem_Icc {tPrev tNext : ℝ} (ht : tPrev ≤ tNext) {N i : ℕ}
    (hN : 0 < N) (hi : i ≤ N) :
    uniformSamplePoint tPrev tNext N i ∈ Set.Icc tPrev tNext :=
  ⟨by simpa [uniformSamplePoint_zero] using monotone_uniformSamplePoint ht N (Nat.zero_le i),
    by simpa [uniformSamplePoint_self tPrev tNext hN] using monotone_uniformSamplePoint ht N hi⟩

/-- **State-dependent discontinuity root enclosure via sample-grid sign change**: if `xApprox` is
continuous on `[tPrev, tNext]`, `τ` is jointly continuous, and `discontinuityResidual` has opposite
or vanishing signs at sample indices `i ≤ j ≤ N` (`0 < N`), then `[s_i, s_j] ⊆ [tPrev, tNext]`
contains a root `ξ` satisfying `ζ = ξ - τ (xApprox ξ) ξ`. -/
theorem exists_stateDepDiscontinuity_of_sign_change {E : Type*} [TopologicalSpace E]
    {τ : E → ℝ → ℝ} {xApprox : ℝ → E} {tPrev tNext ζ : ℝ} {N i j : ℕ} (ht : tPrev ≤ tNext)
    (hN : 0 < N) (hij : i ≤ j) (hj : j ≤ N) (hx : ContinuousOn xApprox (Set.Icc tPrev tNext))
    (hτ : Continuous fun p : E × ℝ ↦ τ p.1 p.2)
    (hsign : discontinuityResidual τ xApprox ζ (uniformSamplePoint tPrev tNext N i) *
      discontinuityResidual τ xApprox ζ (uniformSamplePoint tPrev tNext N j) ≤ 0) :
    ∃ ξ ∈ Set.Icc (uniformSamplePoint tPrev tNext N i) (uniformSamplePoint tPrev tNext N j),
      ξ ∈ Set.Icc tPrev tNext ∧ ζ = ξ - τ (xApprox ξ) ξ := by
  let a := uniformSamplePoint tPrev tNext N i
  let b := uniformSamplePoint tPrev tNext N j
  have hab : a ≤ b := monotone_uniformSamplePoint ht N hij
  have ha_mem : a ∈ Set.Icc tPrev tNext := uniformSamplePoint_mem_Icc ht hN (hij.trans hj)
  have hb_mem : b ∈ Set.Icc tPrev tNext := uniformSamplePoint_mem_Icc ht hN hj
  have hsub : Set.Icc a b ⊆ Set.Icc tPrev tNext := Set.Icc_subset_Icc ha_mem.1 hb_mem.2
  have hR_cont : ContinuousOn (discontinuityResidual τ xApprox ζ) (Set.Icc a b) :=
    ((continuousOn_id.sub (hτ.comp_continuousOn (hx.prodMk continuousOn_id))).sub
      continuousOn_const).mono hsub
  by_cases hRa : discontinuityResidual τ xApprox ζ a ≤ 0
  · rcases eq_or_lt_of_le hRa with hRa0 | hRa_lt
    · exact ⟨a, Set.left_mem_Icc.mpr hab, ha_mem, discontinuityResidual_eq_zero_iff.mp hRa0⟩
    · have hRb : 0 ≤ discontinuityResidual τ xApprox ζ b := by
        by_contra hneg; linarith [mul_pos_of_neg_of_neg hRa_lt (not_le.mp hneg)]
      obtain ⟨ξ, hξ_ab, hξ0⟩ := intermediate_value_Icc hab hR_cont ⟨hRa, hRb⟩
      exact ⟨ξ, hξ_ab, hsub hξ_ab, discontinuityResidual_eq_zero_iff.mp hξ0⟩
  · have hRa_gt : 0 < discontinuityResidual τ xApprox ζ a := not_le.mp hRa
    obtain ⟨ξ, hξ_ab, hξ0⟩ := intermediate_value_Icc' hab hR_cont
      ⟨nonpos_of_mul_nonpos_right hsign hRa_gt, hRa_gt.le⟩
    exact ⟨ξ, hξ_ab, hsub hξ_ab, discontinuityResidual_eq_zero_iff.mp hξ0⟩

section LipschitzUnique

variable {E : Type*} [NormedAddCommGroup E] {τ : E → ℝ → ℝ} {xApprox : ℝ → E}
  {tPrev tNext L_x L_u L_t : ℝ}

/-- **Strict monotonicity of the retarded-time map**: under Lipschitz bounds `L_x` on `xApprox`
and `(L_u, L_t)` on `τ` with `0 ≤ L_u` and `L_u * L_x + L_t < 1`, `ξ ↦ ξ - τ (xApprox ξ) ξ` is
strictly increasing on `[tPrev, tNext]`. -/
theorem strictMonoOn_sub_stateDepDelay (hLu : 0 ≤ L_u)
    (hx_lip : ∀ s₁ ∈ Set.Icc tPrev tNext, ∀ s₂ ∈ Set.Icc tPrev tNext,
      ‖xApprox s₁ - xApprox s₂‖ ≤ L_x * |s₁ - s₂|)
    (hτ_lip : ∀ (u₁ u₂ : E) (s₁ s₂ : ℝ),
      |τ u₁ s₁ - τ u₂ s₂| ≤ L_u * ‖u₁ - u₂‖ + L_t * |s₁ - s₂|)
    (hsub_one : L_u * L_x + L_t < 1) :
    StrictMonoOn (fun ξ ↦ ξ - τ (xApprox ξ) ξ) (Set.Icc tPrev tNext) := by
  intro s₁ hs₁ s₂ hs₂ hs_lt
  have hdiff_pos : 0 < s₂ - s₁ := sub_pos.mpr hs_lt
  have hτ_diff : τ (xApprox s₂) s₂ - τ (xApprox s₁) s₁ < s₂ - s₁ := by
    calc
      τ (xApprox s₂) s₂ - τ (xApprox s₁) s₁
          ≤ |τ (xApprox s₂) s₂ - τ (xApprox s₁) s₁| := le_abs_self _
      _ ≤ L_u * ‖xApprox s₂ - xApprox s₁‖ + L_t * |s₂ - s₁| :=
            hτ_lip (xApprox s₂) (xApprox s₁) s₂ s₁
      _ ≤ L_u * (L_x * |s₂ - s₁|) + L_t * |s₂ - s₁| :=
            add_le_add (mul_le_mul_of_nonneg_left (hx_lip s₂ hs₂ s₁ hs₁) hLu) le_rfl
      _ = (L_u * L_x + L_t) * (s₂ - s₁) := by rw [abs_of_pos hdiff_pos]; ring
      _ < 1 * (s₂ - s₁) := mul_lt_mul_of_pos_right hsub_one hdiff_pos
      _ = s₂ - s₁ := one_mul _
  linarith

/-- **Uniqueness of state-dependent derivative discontinuities**: under `0 ≤ L_u` and
`L_u * L_x + L_t < 1`, at most one `ξ ∈ [tPrev, tNext]` satisfies `ζ = ξ - τ (xApprox ξ) ξ`. -/
theorem unique_stateDepDiscontinuity_of_lipschitz {ζ : ℝ} (hLu : 0 ≤ L_u)
    (hx_lip : ∀ s₁ ∈ Set.Icc tPrev tNext, ∀ s₂ ∈ Set.Icc tPrev tNext,
      ‖xApprox s₁ - xApprox s₂‖ ≤ L_x * |s₁ - s₂|)
    (hτ_lip : ∀ (u₁ u₂ : E) (s₁ s₂ : ℝ),
      |τ u₁ s₁ - τ u₂ s₂| ≤ L_u * ‖u₁ - u₂‖ + L_t * |s₁ - s₂|)
    (hsub_one : L_u * L_x + L_t < 1) {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ Set.Icc tPrev tNext)
    (hξ₂ : ξ₂ ∈ Set.Icc tPrev tNext) (hroot₁ : ζ = ξ₁ - τ (xApprox ξ₁) ξ₁)
    (hroot₂ : ζ = ξ₂ - τ (xApprox ξ₂) ξ₂) :
    ξ₁ = ξ₂ :=
  (strictMonoOn_sub_stateDepDelay hLu hx_lip hτ_lip hsub_one).injOn hξ₁ hξ₂
    (hroot₁.symm.trans hroot₂)

end LipschitzUnique
end StateDepDiscontinuity

/-! ### Concrete Overlapping-Step and Threshold Sharpness Witnesses -/

section Witnesses

/-- **Positive overlapping-step collocation DDE witness**: for the 1-stage implicit midpoint node
`ξ = ![1 / 2]` on an unconstrained step `h = 1 > τ = 1 / 10` of `x'(t) = -(1 / 4) x(t - 1 / 10)`,
`tPrev + 1 * (1 / 2) - 1 / 10 > tPrev` overlaps the current step, the contraction factor is
`1 / 4 < 1`, and `ddeCollocationSlopeMap` has a unique fixed point for all `tPrev, hist, yPrev`. -/
theorem unconstrained_midpoint_dde_witness (tPrev : ℝ) (hist : ℝ → ℝ) (yPrev : ℝ) :
    let ξ : Fin 1 → ℝ := ![(1 / 2 : ℝ)]
    let f : ℝ → ℝ → (Unit → ℝ) → ℝ := fun _ _ w ↦ -(1 / 4 : ℝ) * w ()
    let τ : Unit → ℝ → ℝ := fun _ _ ↦ (1 / 10 : ℝ)
    tPrev < tPrev + (1 : ℝ) * ξ 0 - τ () (tPrev + (1 : ℝ) * ξ 0) ∧
      (1 : ℝ) * collocationLebesgueIntConst ξ * (0 + ∑ _ : Unit, (1 / 4 : ℝ)) = 1 / 4 ∧
      ∃! K : Fin 1 → ℝ,
        Function.IsFixedPt
          (ddeCollocationSlopeMap f (fun i t _ ↦ τ i t) tPrev 1 ξ hist yPrev) K := by
  dsimp only
  refine ⟨by simp; linarith, by rw [collocationLebesgueIntConst_zero]; simp, ?_⟩
  refine existsUnique_isFixedPt_ddeCollocationSlopeMap (L_u := 0) (L_w := fun _ ↦ (1 / 4 : ℝ))
    (θ := 1 / 4) zero_le_one (fun m ↦ by rw [Fin.eq_zero m]; constructor <;> norm_num)
    (fun _ _ ↦ by norm_num) le_rfl (fun _ ↦ by norm_num) ?_ (by norm_num) ?_ hist yPrev
  · intro _ _ _ _ w₁ w₂
    simp only [Fintype.univ_punit, Finset.sum_singleton, zero_mul, zero_add]
    have hrew : -(1 / 4 : ℝ) * w₁ () - -(1 / 4 : ℝ) * w₂ () = -(1 / 4 : ℝ) * (w₁ () - w₂ ()) := by
      ring
    rw [hrew, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]; norm_num
  · rw [collocationLebesgueIntConst_zero]; norm_num

/-- **Critical contraction-threshold counterexample**: at `h = 1`, `ξ = ![1]`, `tPrev = 0`,
`yPrev = 1`, and `f(t, u, _) = u` (`L_u = 1`, `L_w = 0`), the contraction product equals `1`,
`ddeCollocationSlopeMap` maps `K ↦ fun _ ↦ 1 + K 0`, and no fixed point exists. -/
theorem not_exists_fixedPt_ddeCollocationSlopeMap_threshold {ι : Type*} (τ : ι → ℝ → ℝ → ℝ)
    (hist : ℝ → ℝ) :
    let ξ : Fin 1 → ℝ := ![(1 : ℝ)]
    let f : ℝ → ℝ → (ι → ℝ) → ℝ := fun _ u _ ↦ u
    (1 : ℝ) * collocationLebesgueIntConst ξ * 1 = 1 ∧
      (∀ K : Fin 1 → ℝ, ddeCollocationSlopeMap f τ 0 1 ξ hist 1 K = fun _ ↦ 1 + K 0) ∧
      ¬ ∃ K : Fin 1 → ℝ, Function.IsFixedPt (ddeCollocationSlopeMap f τ 0 1 ξ hist 1) K := by
  dsimp only
  have hmap : ∀ K : Fin 1 → ℝ,
      ddeCollocationSlopeMap (fun _ (u : ℝ) (_ : ι → ℝ) ↦ u) τ 0 1 ![(1 : ℝ)] hist 1 K =
        fun _ ↦ 1 + K 0 := by
    intro K
    ext m
    rw [Fin.eq_zero m, ddeCollocationSlopeMap_apply, enclosedDelayField_apply,
      collocationPoly_apply]
    have hrecon : ∀ s : ℝ,
        Lagrange.nodalReconstruct (fun j : Fin 1 ↦ (0 : ℝ) + 1 * ![(1 : ℝ)] j) K s = K 0 := by
      intro s
      have hb : Lagrange.basis Finset.univ (fun j : Fin 1 ↦ (0 : ℝ) + 1 * ![(1 : ℝ)] j) 0 = 1 := by
        rw [Lagrange.basis]; simp
      rw [Lagrange.nodalReconstruct_apply, Fin.sum_univ_one, hb]; simp
    simp_rw [hrecon]; simp
  refine ⟨by rw [collocationLebesgueIntConst_zero]; ring, hmap, ?_⟩
  rintro ⟨K, hK⟩
  have h0 : (fun _ : Fin 1 ↦ 1 + K 0) 0 = K 0 := by rw [← hmap K]; exact congrFun hK 0
  dsimp only at h0; linarith

end Witnesses
end ButcherTableau
