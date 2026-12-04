/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.ODE.Caratheodory
public import PaperLib.Optimization.Control.ArrowSufficiency
public import PaperLib.Optimization.Control.FilippovInclusion
public import PaperLib.Optimization.Control.MaximumPrinciple.Nonlinear
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Topology.Metrizable.Basic

import PaperLib.Optimization.Control.TrajectoryCompactness
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Function.AbsolutelyContinuous.Comp
import TauCeti.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun

/-!
# Optimal Control Trajectories, Pontryagin Maximum Principle, and Filippov Feedback Bridges

Continuous-time Carathéodory admissible controls and trajectories over control constraint sets
`Ω : Set U`, dynamics `f : ℝ → E → U → E`, running Lagrangian cost `L : ℝ → E → U → ℝ`, and
terminal cost `Φ : E → ℝ`, bridging `Dynamics.bolzaCost`, `Dynamics.pontryaginHamiltonian`,
`Dynamics.minimizedHamiltonian`, `Dynamics.IsPiecewiseAdmissibleProcess`, Carathéodory
existence/uniqueness and $L^1$-Grönwall stability, fixed-horizon and free-horizon Pontryagin
maximum principles, Mangasarian and Arrow sufficiency via absolutely continuous inner-product
integration by parts, control-affine trajectory compactness, and closed-loop Filippov differential
inclusion bridges.

All theorems are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Sec. 1**: `Optimization.IsAdmissibleControl`, `Optimization.IsAdmissibleTrajectory`,
  `Dynamics.IsPiecewiseAdmissibleProcess.isAdmissibleTrajectory`.
- **Sec. 2**: `Optimization.existsUnique_caratheodoryTrajectory`,
  `Optimization.caratheodoryTrajectory_stability`.
- **Sec. 3**: `Optimization.pontryagin_maximum_principle_fixedHorizon_admissible`,
  `Optimization.pontryagin_maximum_principle_freeHorizon_admissible`.
- **Sec. 4**: `Optimization.bolzaCost_le_of_pontryagin_free_endpoint`,
  `Optimization.bolzaCost_le_of_arrow_free_endpoint`.
- **Sec. 5**: `Optimization.exists_subseq_tendstoUniformlyOn_controlAffine_admissible`.
- **Sec. 6**: `Optimization.IsAdmissibleTrajectory.isFilippovSolutionOn_feedback`,
  `Optimization.isAdmissibleTrajectory_feedback_of_isFilippovSolutionOn`,
  `Optimization.exists_isFilippovSolutionOn_feedback`.
- **Sec. 7**: `Optimization.witness_doubleIntegrator_admissibleTrajectory`,
  `Optimization.witness_linearQuadratic_arrow_optimal`,
  `Optimization.sharpness_nonLipschitz_nonUniqueness`.
-/

public section

open Filter Function MeasureTheory Metric Set
open scoped NNReal ENNReal Topology

universe u v

namespace Optimization

/-! ### 1. Admissible Controls and Carathéodory Trajectories -/

section Admissibility

variable {E : Type u} {U : Type v}

/-- A control `u : ℝ → U` is **admissible** for constraint set `Ω ⊆ U` on `[a, b]` if it is
`AEStronglyMeasurable` with respect to `volume.restrict (Icc a b)` and takes values in `Ω` at
every `t ∈ Icc a b`. -/
def IsAdmissibleControl [TopologicalSpace U] (Ω : Set U) (a b : ℝ) (u : ℝ → U) : Prop :=
  AEStronglyMeasurable u (volume.restrict (Icc a b)) ∧ ∀ t ∈ Icc a b, u t ∈ Ω

/-- Definitional unfolding of `Optimization.IsAdmissibleControl`. -/
theorem isAdmissibleControl_def [TopologicalSpace U] (Ω : Set U) (a b : ℝ) (u : ℝ → U) :
    IsAdmissibleControl Ω a b u =
      (AEStronglyMeasurable u (volume.restrict (Icc a b)) ∧ ∀ t ∈ Icc a b, u t ∈ Ω) := by
  unfold IsAdmissibleControl; rfl

/-- Characterization of `Optimization.IsAdmissibleControl`. -/
@[simp, grind =]
theorem isAdmissibleControl_iff [TopologicalSpace U] {Ω : Set U} {a b : ℝ} {u : ℝ → U} :
    IsAdmissibleControl Ω a b u ↔
      AEStronglyMeasurable u (volume.restrict (Icc a b)) ∧ ∀ t ∈ Icc a b, u t ∈ Ω := by
  rw [isAdmissibleControl_def]

/-- Extract `AEStronglyMeasurable` from `IsAdmissibleControl`. -/
theorem IsAdmissibleControl.aestronglyMeasurable [TopologicalSpace U] {Ω : Set U} {a b : ℝ}
    {u : ℝ → U} (hu : IsAdmissibleControl Ω a b u) :
    AEStronglyMeasurable u (volume.restrict (Icc a b)) :=
  (isAdmissibleControl_iff.mp hu).1

/-- Extract pointwise constraint membership on `Icc a b` from `IsAdmissibleControl`. -/
theorem IsAdmissibleControl.mem [TopologicalSpace U] {Ω : Set U} {a b : ℝ} {u : ℝ → U}
    (hu : IsAdmissibleControl Ω a b u) {t : ℝ} (ht : t ∈ Icc a b) : u t ∈ Ω :=
  (isAdmissibleControl_iff.mp hu).2 t ht

/-- Extract a.e. constraint membership on `Icc a b` from `IsAdmissibleControl`. -/
theorem IsAdmissibleControl.ae_mem [TopologicalSpace U] {Ω : Set U} {a b : ℝ} {u : ℝ → U}
    (hu : IsAdmissibleControl Ω a b u) : ∀ᵐ t ∂volume.restrict (Icc a b), u t ∈ Ω :=
  (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall fun _ ht ↦ hu.mem ht)

/-- Every constant control valued in `Ω` is admissible on `[a, b]`. -/
theorem IsAdmissibleControl.const [TopologicalSpace U] (Ω : Set U) (a b : ℝ) {u₀ : U}
    (hu₀ : u₀ ∈ Ω) : IsAdmissibleControl Ω a b (fun _ ↦ u₀) :=
  isAdmissibleControl_iff.mpr ⟨aestronglyMeasurable_const, fun _ _ ↦ hu₀⟩

/-- Restrict an `IsAdmissibleControl` to a subinterval `[c, d] ⊆ [a, b]`. -/
theorem IsAdmissibleControl.mono [TopologicalSpace U] {Ω : Set U} {a b c d : ℝ} {u : ℝ → U}
    (hu : IsAdmissibleControl Ω a b u) (hsub : Icc c d ⊆ Icc a b) :
    IsAdmissibleControl Ω c d u :=
  isAdmissibleControl_iff.mpr
    ⟨hu.aestronglyMeasurable.mono_measure (Measure.restrict_mono hsub le_rfl),
      fun _ ht ↦ hu.mem (hsub ht)⟩

/-- A pair `(x, u)` is a **Carathéodory admissible trajectory** for `(Ω, f, L)` on `[a, b]`
starting at `x₀` when `u` is an admissible control, `x a = x₀`, `x` is absolutely continuous on
`[a, b]`, `t ↦ f t (x t) (u t)` and `t ↦ L t (x t) (u t)` are interval-integrable on `a..b`, and
`HasDerivAt x (f t (x t) (u t)) t` holds a.e. on `Icc a b`. -/
def IsAdmissibleTrajectory [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
    (Ω : Set U) (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ)
    (a b : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → U) : Prop :=
  IsAdmissibleControl Ω a b u ∧ x a = x₀ ∧ AbsolutelyContinuousOnInterval x a b ∧
    IntervalIntegrable (fun t ↦ f t (x t) (u t)) volume a b ∧
    IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume a b ∧
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t) (u t)) t

/-- Definitional unfolding of `Optimization.IsAdmissibleTrajectory`. -/
theorem isAdmissibleTrajectory_def [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
    (Ω : Set U) (f : ℝ → E → U → E) (L : ℝ → E → U → ℝ)
    (a b : ℝ) (x₀ : E) (x : ℝ → E) (u : ℝ → U) :
    IsAdmissibleTrajectory Ω f L a b x₀ x u =
      (IsAdmissibleControl Ω a b u ∧ x a = x₀ ∧ AbsolutelyContinuousOnInterval x a b ∧
        IntervalIntegrable (fun t ↦ f t (x t) (u t)) volume a b ∧
        IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t) (u t)) t) := by
  unfold IsAdmissibleTrajectory; rfl

/-- Characterization of `Optimization.IsAdmissibleTrajectory` with expanded control admissibility.
-/
@[simp, grind =]
theorem isAdmissibleTrajectory_iff [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
    {Ω : Set U} {f : ℝ → E → U → E} {L : ℝ → E → U → ℝ}
    {a b : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U} :
    IsAdmissibleTrajectory Ω f L a b x₀ x u ↔
      (AEStronglyMeasurable u (volume.restrict (Icc a b)) ∧ ∀ t ∈ Icc a b, u t ∈ Ω) ∧
        x a = x₀ ∧ AbsolutelyContinuousOnInterval x a b ∧
        IntervalIntegrable (fun t ↦ f t (x t) (u t)) volume a b ∧
        IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume a b ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t) (u t)) t := by
  rw [isAdmissibleTrajectory_def, isAdmissibleControl_iff]

section TrajectoryAccessors

variable [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]
  {Ω : Set U} {f : ℝ → E → U → E} {L : ℝ → E → U → ℝ}
  {a b : ℝ} {x₀ : E} {x : ℝ → E} {u : ℝ → U}

/-- Extract `IsAdmissibleControl` from `IsAdmissibleTrajectory`. -/
theorem IsAdmissibleTrajectory.isAdmissibleControl
    (hx : IsAdmissibleTrajectory Ω f L a b x₀ x u) : IsAdmissibleControl Ω a b u :=
  isAdmissibleControl_iff.mpr (isAdmissibleTrajectory_iff.mp hx).1

/-- Extract the initial condition `x a = x₀` from `IsAdmissibleTrajectory`. -/
theorem IsAdmissibleTrajectory.initial
    (hx : IsAdmissibleTrajectory Ω f L a b x₀ x u) : x a = x₀ :=
  (isAdmissibleTrajectory_iff.mp hx).2.1

/-- Extract interval absolute continuity from `IsAdmissibleTrajectory`. -/
theorem IsAdmissibleTrajectory.absolutelyContinuousOnInterval
    (hx : IsAdmissibleTrajectory Ω f L a b x₀ x u) : AbsolutelyContinuousOnInterval x a b :=
  (isAdmissibleTrajectory_iff.mp hx).2.2.1

/-- Extract dynamics interval integrability from `IsAdmissibleTrajectory`. -/
theorem IsAdmissibleTrajectory.intervalIntegrable_dynamics
    (hx : IsAdmissibleTrajectory Ω f L a b x₀ x u) :
    IntervalIntegrable (fun t ↦ f t (x t) (u t)) volume a b :=
  (isAdmissibleTrajectory_iff.mp hx).2.2.2.1

/-- Extract running-cost interval integrability from `IsAdmissibleTrajectory`. -/
theorem IsAdmissibleTrajectory.intervalIntegrable_runningCost
    (hx : IsAdmissibleTrajectory Ω f L a b x₀ x u) :
    IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume a b :=
  (isAdmissibleTrajectory_iff.mp hx).2.2.2.2.1

/-- Extract a.e. `HasDerivAt` along `Icc a b` from `IsAdmissibleTrajectory`. -/
theorem IsAdmissibleTrajectory.ae_hasDerivAt
    (hx : IsAdmissibleTrajectory Ω f L a b x₀ x u) :
    ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t) (u t)) t :=
  (isAdmissibleTrajectory_iff.mp hx).2.2.2.2.2

/-- Integral representation along any `IsAdmissibleTrajectory` on `[a, b]` (`a ≤ b`) in a Banach
space. -/
theorem IsAdmissibleTrajectory.eq_add_intervalIntegral [CompleteSpace E] (hab : a ≤ b)
    (hx : IsAdmissibleTrajectory Ω f L a b x₀ x u) :
    ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f s (x s) (u s) := by
  have hchar :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp
        hx.intervalIntegrable_dynamics)).mp
      ⟨hx.absolutelyContinuousOnInterval, hx.ae_hasDerivAt⟩
  intro t ht
  rw [← hx.initial]
  exact hchar t ht

/-- Construct an `IsAdmissibleTrajectory` on `[a, b]` (`a ≤ b`) in a Banach space from the
Carathéodory integral equation and integrability of the dynamics and running cost. -/
theorem isAdmissibleTrajectory_of_eq_add_intervalIntegral [CompleteSpace E] (hab : a ≤ b)
    (hu : IsAdmissibleControl Ω a b u)
    (hf_int : IntervalIntegrable (fun t ↦ f t (x t) (u t)) volume a b)
    (hL_int : IntervalIntegrable (fun t ↦ L t (x t) (u t)) volume a b)
    (hsol : ∀ t ∈ Icc a b, x t = x₀ + ∫ s in a..t, f s (x s) (u s)) :
    IsAdmissibleTrajectory Ω f L a b x₀ x u := by
  have hxa : x a = x₀ := by simpa using hsol a (left_mem_Icc.mpr hab)
  have hsol' : ∀ t ∈ Icc a b, x t = x a + ∫ s in a..t, f s (x s) (u s) := by
    simpa [hxa] using hsol
  have hchar :=
    (ODE.absolutelyContinuousOnInterval_and_ae_hasDerivAt_iff_eq_add_intervalIntegral hab
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hf_int)).mpr hsol'
  exact isAdmissibleTrajectory_iff.mpr
    ⟨⟨hu.aestronglyMeasurable, fun _ ht ↦ hu.mem ht⟩, hxa, hchar.1, hf_int, hL_int, hchar.2⟩

end TrajectoryAccessors

end Admissibility

end Optimization

namespace Dynamics

open MeasureTheory Set

/-- Every measurable-control `Dynamics.IsPiecewiseAdmissibleProcess` on `[a, b]` (`a ≤ b`) is an
absolutely continuous `Optimization.IsAdmissibleTrajectory`. -/
theorem IsPiecewiseAdmissibleProcess.isAdmissibleTrajectory
    {H : Type*} {U : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace U]
    {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Ω : Set U} {a b : ℝ} (hab : a ≤ b)
    {x₀ : H} {x : ℝ → H} {u : ℝ → U}
    (hpw : IsPiecewiseAdmissibleProcess f L Ω a b x₀ x u)
    (hu_meas : AEStronglyMeasurable u (volume.restrict (Icc a b))) :
    Optimization.IsAdmissibleTrajectory Ω f L a b x₀ x u := by
  obtain ⟨hxa, hx_cont, hu_mem, hf_int, hL_int, F, hderiv⟩ :=
    isPiecewiseAdmissibleProcess_iff.mp hpw
  have hx_ac : AbsolutelyContinuousOnInterval x a b := by
    refine ContinuousOn.absolutelyContinuousOnInterval_of_hasDerivAt_off_countable
      ((uIcc_of_le hab).symm ▸ hx_cont) F.countable_toSet ?_ hf_int
    rw [min_eq_left hab, max_eq_right hab]
    exact hderiv
  have hae_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f t (x t) (u t)) t := by
    have hnot_bad : ∀ᵐ t ∂volume, t ∉ ({a, b} ∪ (F : Set ℝ)) := by
      rw [ae_iff]
      simpa only [not_not, ofPred_mem_eq] using
        (({a, b} : Set ℝ).toFinite.union F.finite_toSet).measure_zero volume
    refine ((ae_restrict_iff' measurableSet_Icc).mpr ?_)
    filter_upwards [hnot_bad] with t ht ht_Icc
    have hne_a : t ≠ a := fun h ↦ ht (Or.inl (by simp [h]))
    have hne_b : t ≠ b := fun h ↦ ht (Or.inl (by simp [h]))
    have hnot_F : t ∉ (F : Set ℝ) := fun h ↦ ht (Or.inr h)
    exact hderiv t ⟨⟨lt_of_le_of_ne ht_Icc.1 hne_a.symm, lt_of_le_of_ne ht_Icc.2 hne_b⟩, hnot_F⟩
  exact Optimization.isAdmissibleTrajectory_iff.mpr
    ⟨⟨hu_meas, hu_mem⟩, hxa, hx_ac, hf_int, hL_int, hae_deriv⟩

end Dynamics

namespace Optimization

/-! ### 2. Carathéodory Existence, Uniqueness, and Grönwall Stability -/

section CaratheodoryBridges

variable {E : Type u} {U : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace U]

/-- **Carathéodory Existence and Uniqueness**: for an admissible control `u` making
`t ↦ f t x (u t)` $L^1$-Carathéodory-Lipschitz on `[a, b]` (with integrable running cost along
the Carathéodory forward solution), `hf.forwardSol x₀` is an `IsAdmissibleTrajectory` and agrees
on `[a, b]` with every other admissible trajectory for `(x₀, u)`. -/
theorem existsUnique_caratheodoryTrajectory
    {Ω : Set U} {f : ℝ → E → U → E} {L : ℝ → E → U → ℝ} {a b : ℝ} (hab : a ≤ b)
    {u : ℝ → U} (hu : IsAdmissibleControl Ω a b u) {k : ℝ → ℝ}
    (hf : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f t x (u t)) a b k) (x₀ : E)
    (hL : IntervalIntegrable (fun t ↦ L t (hf.forwardSol x₀ t) (u t)) volume a b) :
    IsAdmissibleTrajectory Ω f L a b x₀ (hf.forwardSol x₀) u ∧
      ∀ x : ℝ → E, IsAdmissibleTrajectory Ω f L a b x₀ x u →
        EqOn x (hf.forwardSol x₀) (Icc a b) := by
  refine ⟨isAdmissibleTrajectory_iff.mpr
    ⟨⟨hu.aestronglyMeasurable, fun _ ht ↦ hu.mem ht⟩,
      hf.forwardSol_initial x₀, hf.absolutelyContinuousOnInterval_forwardSol x₀,
      (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
        (hf.integrableOn_comp (hf.continuousOn_forwardSol x₀)),
      hL, hf.ae_hasDerivAt_forwardSol x₀⟩, fun x hx ↦ ?_⟩
  exact hf.eqOn_forwardSol_of_eq_add_intervalIntegral
    (hx.absolutelyContinuousOnInterval.continuousOn.mono (by rw [uIcc_of_le hab]))
    (hx.eq_add_intervalIntegral hab)

/-- **Carathéodory $L^1$-Grönwall Stability**: two admissible trajectories `(x₁, u₁)` and
`(x₂, u₂)` satisfy the quantitative Grönwall separation bound on `[a, b]` whenever
`t ↦ f t x (u₁ t)` is $L^1$-Carathéodory-Lipschitz with weight `k`. -/
theorem caratheodoryTrajectory_stability
    {Ω : Set U} {f : ℝ → E → U → E} {L : ℝ → E → U → ℝ} {a b : ℝ} (hab : a ≤ b)
    {x₁₀ x₂₀ : E} {x₁ x₂ : ℝ → E} {u₁ u₂ : ℝ → U}
    (hx₁ : IsAdmissibleTrajectory Ω f L a b x₁₀ x₁ u₁)
    (hx₂ : IsAdmissibleTrajectory Ω f L a b x₂₀ x₂ u₂) {k : ℝ → ℝ}
    (hf₁ : ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f t x (u₁ t)) a b k) :
    ∀ t ∈ Icc a b, ‖x₁ t - x₂ t‖ ≤
      (‖x₁₀ - x₂₀‖ + ∫ s in a..t, ‖f s (x₂ s) (u₁ s) - f s (x₂ s) (u₂ s)‖) *
        Real.exp (∫ s in a..t, k s) := by
  have hbound := ODE.norm_sub_le_of_eq_add_intervalIntegral (f₂ := fun s x ↦ f s x (u₂ s)) hf₁
    (hx₁.absolutelyContinuousOnInterval.continuousOn.mono (by rw [uIcc_of_le hab]))
    (hx₂.absolutelyContinuousOnInterval.continuousOn.mono (by rw [uIcc_of_le hab]))
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hab).mp hx₂.intervalIntegrable_dynamics)
    (fun t ht ↦ by rw [hx₁.initial]; exact hx₁.eq_add_intervalIntegral hab t ht)
    (fun t ht ↦ by rw [hx₂.initial]; exact hx₂.eq_add_intervalIntegral hab t ht)
  simpa only [hx₁.initial, hx₂.initial] using hbound

end CaratheodoryBridges

/-! ### 3. Fixed-Horizon and Free-Horizon Pontryagin Maximum Principle Bridges -/

section PontryaginBridges

private lemma admissibleTrajectory_controlTraj
    {E : Type u} {U : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace U]
    {f : E × U → E} {M L a b : ℝ} (hab : a ≤ b) (hf : Dynamics.IsRegularControlField f M L)
    (x₀ : E) (u : Dynamics.EkelandControl a b U) :
    IsAdmissibleTrajectory Set.univ (fun _ x v ↦ f (x, v)) (fun _ _ _ ↦ (0 : ℝ)) a b x₀
      (Dynamics.controlTraj hf hab x₀ u) u.rep := by
  refine isAdmissibleTrajectory_iff.mpr
    ⟨⟨u.aestronglyMeasurable_rep, fun _ _ ↦ Set.mem_univ _⟩,
      Dynamics.controlTraj_initial hf hab x₀ u,
      Dynamics.absolutelyContinuousOnInterval_controlTraj hf hab x₀ u, ?_, ?_, ?_⟩
  · simpa using (intervalIntegrable_iff_integrableOn_Icc_of_le hab).mpr
      ((hf.isCaratheodoryLipschitzOn_control hab u.aestronglyMeasurable_rep).integrableOn_comp
        (Dynamics.continuousOn_controlTraj hf hab x₀ u))
  · simp
  · simpa using Dynamics.ae_hasDerivAt_controlTraj hf hab x₀ u

/-- **Fixed-Horizon Pontryagin Maximum Principle**: bridges an optimal autonomous Mayer problem
to `Dynamics.pontryagin_maximum_principle_fixedHorizon`, returning an `IsAdmissibleTrajectory`,
nontrivial cost multiplier `lam ≥ 0`, adjoint `p`, limiting-normal transversality, and a.e.
Hamiltonian maximization in terms of `Dynamics.pontryaginHamiltonian`. -/
theorem pontryagin_maximum_principle_fixedHorizon_admissible
    {E : Type u} {U : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace U] [TopologicalSpace.PseudoMetrizableSpace U]
    {f : E × U → E} {M L a b : ℝ} (hab : a < b) (hf : Dynamics.IsRegularControlField f M L)
    {Φ : E → ℝ} (hΦ : ContDiff ℝ 1 Φ) {C : Set (WithLp 2 (E × E))} (hC : IsClosed C)
    (x₀ : E) (u_bar : Dynamics.EkelandControl a b U)
    (h_feas : WithLp.toLp 2 (Dynamics.controlTraj hf hab.le x₀ u_bar a,
      Dynamics.controlTraj hf hab.le x₀ u_bar b) ∈ C)
    (h_opt : ∀ (y₀ : E) (u : Dynamics.EkelandControl a b U),
      WithLp.toLp 2 (y₀, Dynamics.controlTraj hf hab.le y₀ u b) ∈ C →
        Φ (Dynamics.controlTraj hf hab.le x₀ u_bar b) ≤ Φ (Dynamics.controlTraj hf hab.le y₀ u b)) :
    IsAdmissibleTrajectory Set.univ (fun _ x v ↦ f (x, v)) (fun _ _ _ ↦ (0 : ℝ)) a b x₀
        (Dynamics.controlTraj hf hab.le x₀ u_bar) u_bar.rep ∧
      ∃ (lam : ℝ) (p : ℝ → E),
        0 ≤ lam ∧ lam + ‖p b‖ ≠ 0 ∧ AbsolutelyContinuousOnInterval p a b ∧
        (∀ t ∈ Icc a b, p t = p b +
          ∫ s in t..b, (Dynamics.controlJacobian hf hab.le x₀ u_bar s).adjoint (p s)) ∧
        WithLp.toLp 2 (p a, -p b -
          lam • gradient Φ (Dynamics.controlTraj hf hab.le x₀ u_bar b)) ∈
          VariationalAnalysis.innerLimitingNormalCone C
            (WithLp.toLp 2 (Dynamics.controlTraj hf hab.le x₀ u_bar a,
              Dynamics.controlTraj hf hab.le x₀ u_bar b)) ∧
        ∀ᵐ t ∂volume.restrict (Icc a b), ∀ v : U,
          Dynamics.pontryaginHamiltonian (fun _ x u ↦ f (x, u)) (fun _ _ _ ↦ (0 : ℝ)) t
              (Dynamics.controlTraj hf hab.le x₀ u_bar t) (p t) v ≤
            Dynamics.pontryaginHamiltonian (fun _ x u ↦ f (x, u)) (fun _ _ _ ↦ (0 : ℝ)) t
              (Dynamics.controlTraj hf hab.le x₀ u_bar t) (p t) (u_bar.rep t) := by
  refine ⟨admissibleTrajectory_controlTraj hab.le hf x₀ u_bar, ?_⟩
  obtain ⟨lam, p, h1, h2, h3, h4, h5, h6⟩ :=
    Dynamics.pontryagin_maximum_principle_fixedHorizon hab hf hΦ hC x₀ u_bar h_feas h_opt
  refine ⟨lam, p, h1, h2, h3, h4, h5, ?_⟩
  filter_upwards [h6] with t ht v
  simpa only [Dynamics.pontryaginHamiltonian_apply, zero_add] using ht v

/-- **Free-Horizon Pontryagin Maximum Principle**: bridges an optimal free-horizon autonomous
Mayer problem to `Dynamics.pontryagin_maximum_principle_freeHorizon`. -/
theorem pontryagin_maximum_principle_freeHorizon_admissible
    {E : Type u} {U : Type v} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [TopologicalSpace U] [TopologicalSpace.PseudoMetrizableSpace U]
    [CompactSpace U]
    {f : E × U → E} {M L S_bar : ℝ} (hS_bar : 0 < S_bar)
    (hf : Dynamics.IsRegularControlField f M L)
    {Φ : E → ℝ} (hΦ : ContDiff ℝ 1 Φ) {C : Set (WithLp 2 (E × E))} (hC : IsClosed C)
    (x₀ : E) (u_bar : Dynamics.EkelandControl 0 S_bar U)
    (h_feas : WithLp.toLp 2 (Dynamics.controlTraj hf hS_bar.le x₀ u_bar 0,
      Dynamics.controlTraj hf hS_bar.le x₀ u_bar S_bar) ∈ C)
    (h_opt : ∀ (S : ℝ) (hS : 0 < S) (y₀ : E) (u : Dynamics.EkelandControl 0 S U),
      WithLp.toLp 2 (y₀, Dynamics.controlTraj hf hS.le y₀ u S) ∈ C →
        Φ (Dynamics.controlTraj hf hS_bar.le x₀ u_bar S_bar) ≤
          Φ (Dynamics.controlTraj hf hS.le y₀ u S)) :
    IsAdmissibleTrajectory Set.univ (fun _ x v ↦ f (x, v)) (fun _ _ _ ↦ (0 : ℝ)) 0 S_bar x₀
        (Dynamics.controlTraj hf hS_bar.le x₀ u_bar) u_bar.rep ∧
      ∃ (lam : ℝ) (p : ℝ → E),
        0 ≤ lam ∧ lam + ‖p S_bar‖ ≠ 0 ∧ AbsolutelyContinuousOnInterval p 0 S_bar ∧
        (∀ t ∈ Icc 0 S_bar, p t = p S_bar +
          ∫ s in t..S_bar,
            (Dynamics.controlJacobian hf hS_bar.le x₀ u_bar s).adjoint (p s)) ∧
        WithLp.toLp 2 (p 0, -p S_bar -
          lam • gradient Φ (Dynamics.controlTraj hf hS_bar.le x₀ u_bar S_bar)) ∈
          VariationalAnalysis.innerLimitingNormalCone C
            (WithLp.toLp 2 (Dynamics.controlTraj hf hS_bar.le x₀ u_bar 0,
              Dynamics.controlTraj hf hS_bar.le x₀ u_bar S_bar)) ∧
        (∀ᵐ t ∂volume.restrict (Icc 0 S_bar),
          Dynamics.pontryaginHamiltonian (fun _ x u ↦ f (x, u)) (fun _ _ _ ↦ (0 : ℝ)) t
            (Dynamics.controlTraj hf hS_bar.le x₀ u_bar t) (p t) (u_bar.rep t) = 0) ∧
        (∀ t ∈ Icc 0 S_bar, ∀ v : U,
          Dynamics.pontryaginHamiltonian (fun _ x u ↦ f (x, u)) (fun _ _ _ ↦ (0 : ℝ)) t
            (Dynamics.controlTraj hf hS_bar.le x₀ u_bar t) (p t) v ≤ 0) ∧
        (∀ t ∈ Icc 0 S_bar, ∃ v : U,
          Dynamics.pontryaginHamiltonian (fun _ x u ↦ f (x, u)) (fun _ _ _ ↦ (0 : ℝ)) t
            (Dynamics.controlTraj hf hS_bar.le x₀ u_bar t) (p t) v = 0) := by
  refine ⟨admissibleTrajectory_controlTraj hS_bar.le hf x₀ u_bar, ?_⟩
  obtain ⟨lam, p, h1, h2, h3, h4, h5, h6, h7, h8⟩ :=
    Dynamics.pontryagin_maximum_principle_freeHorizon hS_bar hf hΦ hC x₀ u_bar h_feas h_opt
  refine ⟨lam, p, h1, h2, h3, h4, h5, ?_, ?_, ?_⟩
  · filter_upwards [h6] with t ht
    simpa only [Dynamics.pontryaginHamiltonian_apply, zero_add] using ht
  · intro t ht v
    simpa only [Dynamics.pontryaginHamiltonian_apply, zero_add] using h7 t ht v
  · intro t ht
    simpa only [Dynamics.pontryaginHamiltonian_apply, zero_add] using h8 t ht

end PontryaginBridges

/-! ### 4. Mangasarian and Arrow Sufficiency for Admissible Trajectories -/

section SufficiencyBridges

private lemma integral_inner_add_eq_sub_of_ac
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {a b : ℝ} (hab : a ≤ b) {p p' y y' : ℝ → H}
    (hp_ac : AbsolutelyContinuousOnInterval p a b) (hy_ac : AbsolutelyContinuousOnInterval y a b)
    (hp_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt p (p' t) t)
    (hy_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt y (y' t) t) :
    ∫ t in a..b, (inner ℝ (p t) (y' t) + inner ℝ (p' t) (y t)) =
      inner ℝ (p b) (y b) - inner ℝ (p a) (y a) := by
  let g : ℝ → ℝ := fun t ↦ inner ℝ (p t) (y t)
  have hg_ac : AbsolutelyContinuousOnInterval g a b :=
    (hp_ac.prodMk hy_ac).comp_of_contDiffAt (φ := fun q : H × H ↦ inner ℝ q.1 q.2)
      fun _ _ ↦ (isBoundedBilinearMap_inner (𝕜 := ℝ) (E := H)).contDiff.contDiffAt
  have hderiv_ae :
      ∀ᵐ t ∂volume, t ∈ uIoc a b →
        inner ℝ (p t) (y' t) + inner ℝ (p' t) (y t) = deriv g t := by
    rw [uIoc_of_le hab]
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hp_deriv,
      (ae_restrict_iff' measurableSet_Icc).mp hy_deriv] with t hpt hyt ht
    have ht_icc : t ∈ Icc a b := Ioc_subset_Icc_self ht
    exact ((hpt ht_icc).inner ℝ (hyt ht_icc)).deriv.symm
  rw [intervalIntegral.integral_congr_ae hderiv_ae, hg_ac.integral_deriv_eq_sub]

private lemma bolzaCost_le_of_hamiltonian_ineq_ac
    {H : Type u} {U : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace U]
    {Ω : Set U} {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Φ : H → ℝ}
    {a b : ℝ} (hab : a ≤ b) {x₀ : H} {x_star x : ℝ → H} {u_star u : ℝ → U}
    (hadm_star : IsAdmissibleTrajectory Ω f L a b x₀ x_star u_star)
    (hadm : IsAdmissibleTrajectory Ω f L a b x₀ x u)
    {p p' : ℝ → H} (hp_ac : AbsolutelyContinuousOnInterval p a b)
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt p (p' t) t)
    (hΦ_sub : ∀ y : H, inner ℝ (p b) (y - x_star b) ≤ Φ y - Φ (x_star b))
    (hH : ∀ t ∈ Ioo a b, -inner ℝ (p' t) (x t - x_star t) ≤
      Dynamics.pontryaginHamiltonian f L t (x t) (p t) (u t) -
        Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t)) :
    Dynamics.bolzaCost L Φ a b x_star u_star ≤ Dynamics.bolzaCost L Φ a b x u := by
  have hy_ac : AbsolutelyContinuousOnInterval (fun t ↦ x t - x_star t) a b :=
    hadm.absolutelyContinuousOnInterval.sub hadm_star.absolutelyContinuousOnInterval
  have hibp := integral_inner_add_eq_sub_of_ac hab hp_ac hy_ac hp_deriv
    (by filter_upwards [hadm.ae_hasDerivAt, hadm_star.ae_hasDerivAt] with t h1 h2
        exact h1.sub h2)
  rw [hadm.initial, hadm_star.initial, sub_self, inner_zero_right, sub_zero] at hibp
  have hint_rhs := intervalIntegral.intervalIntegrable_inner_add_of_continuousOn hab
    ((uIcc_of_le hab).symm ▸ hy_ac.continuousOn)
    ((uIcc_of_le hab).symm ▸ hp_ac.continuousOn)
    (hadm.intervalIntegrable_dynamics.sub hadm_star.intervalIntegrable_dynamics) hp'_int
  have hrun_le : -inner ℝ (p b) (x b - x_star b) ≤
      (∫ t in a..b, L t (x t) (u t)) - ∫ t in a..b, L t (x_star t) (u_star t) := by
    rw [← intervalIntegral.integral_sub hadm.intervalIntegrable_runningCost
      hadm_star.intervalIntegrable_runningCost, ← hibp, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on_of_le_Ioo hab hint_rhs.neg
      (hadm.intervalIntegrable_runningCost.sub hadm_star.intervalIntegrable_runningCost)
      fun t ht_Ioo ↦ ?_
    have hH_t := hH t ht_Ioo
    simp only [Dynamics.pontryaginHamiltonian_apply] at hH_t
    linarith [inner_sub_right (𝕜 := ℝ) (p t) (f t (x t) (u t)) (f t (x_star t) (u_star t))]
  have hΦ := hΦ_sub (x b)
  simp only [Dynamics.bolzaCost_apply]
  linarith

/-- **Mangasarian–Pontryagin Free-Endpoint Sufficiency** for Carathéodory admissible trajectories
and absolutely continuous costate `p` (without requiring `[CompleteSpace H]`). -/
theorem bolzaCost_le_of_pontryagin_free_endpoint
    {H : Type u} {U : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace U]
    {Ω : Set U} {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Φ : H → ℝ}
    {a b : ℝ} (hab : a ≤ b) {x₀ : H} {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsAdmissibleTrajectory Ω f L a b x₀ x_star u_star)
    {p p' : ℝ → H} (hp_ac : AbsolutelyContinuousOnInterval p a b)
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω,
      Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hadj : ∀ t ∈ Ioo a b, ∀ y : H, ∀ u ∈ Ω,
      -inner ℝ (p' t) (y - x_star t) ≤
        Dynamics.pontryaginHamiltonian f L t y (p t) u -
          Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hΦ_sub : ∀ y : H, inner ℝ (p b) (y - x_star b) ≤ Φ y - Φ (x_star b))
    {x : ℝ → H} {u : ℝ → U} (hadm : IsAdmissibleTrajectory Ω f L a b x₀ x u) :
    Dynamics.bolzaCost L Φ a b x_star u_star ≤ Dynamics.bolzaCost L Φ a b x u := by
  refine bolzaCost_le_of_hamiltonian_ineq_ac hab hadm_star hadm hp_ac hp'_int hp_deriv hΦ_sub
    fun t ht_Ioo ↦ ?_
  have hut : u t ∈ Ω := hadm.isAdmissibleControl.mem (Ioo_subset_Icc_self ht_Ioo)
  linarith [hmin t ht_Ioo (u t) hut, hadj t ht_Ioo (x t) (u t) hut]

/-- **Arrow Free-Endpoint Sufficiency** for Carathéodory admissible trajectories and absolutely
continuous costate `p` on a state domain `S` (without requiring `[CompleteSpace H]`). -/
theorem bolzaCost_le_of_arrow_free_endpoint
    {H : Type u} {U : Type v} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [TopologicalSpace U]
    {Ω : Set U} {f : ℝ → H → U → H} {L : ℝ → H → U → ℝ} {Φ : H → ℝ}
    {a b : ℝ} (hab : a ≤ b) {x₀ : H} {S : Set H} {x_star : ℝ → H} {u_star : ℝ → U}
    (hadm_star : IsAdmissibleTrajectory Ω f L a b x₀ x_star u_star)
    {p p' : ℝ → H} (hp_ac : AbsolutelyContinuousOnInterval p a b)
    (hp'_int : IntervalIntegrable p' volume a b)
    (hp_deriv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt p (p' t) t)
    (hmin : ∀ t ∈ Ioo a b, ∀ u ∈ Ω,
      Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u)
    (hbdd : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      BddBelow ((fun u ↦ Dynamics.pontryaginHamiltonian f L t y (p t) u) '' Ω))
    (hadj : ∀ t ∈ Ioo a b, ∀ y ∈ S,
      -inner ℝ (p' t) (y - x_star t) ≤
        Dynamics.minimizedHamiltonian f L Ω t y (p t) -
          Dynamics.minimizedHamiltonian f L Ω t (x_star t) (p t))
    (hΦ_sub : ∀ y : H, inner ℝ (p b) (y - x_star b) ≤ Φ y - Φ (x_star b))
    {x : ℝ → H} {u : ℝ → U} (hadm : IsAdmissibleTrajectory Ω f L a b x₀ x u)
    (hx_S : ∀ t ∈ Ioo a b, x t ∈ S) :
    Dynamics.bolzaCost L Φ a b x_star u_star ≤ Dynamics.bolzaCost L Φ a b x u := by
  refine bolzaCost_le_of_hamiltonian_ineq_ac hab hadm_star hadm hp_ac hp'_int hp_deriv hΦ_sub
    fun t ht_Ioo ↦ ?_
  have hut : u t ∈ Ω := hadm.isAdmissibleControl.mem (Ioo_subset_Icc_self ht_Ioo)
  have hustar : u_star t ∈ Ω := hadm_star.isAdmissibleControl.mem (Ioo_subset_Icc_self ht_Ioo)
  have hmin_eq :
      Dynamics.minimizedHamiltonian f L Ω t (x_star t) (p t) =
        Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) :=
    Dynamics.eq_minimizedHamiltonian_of_isMinOn hustar (fun v hv ↦ hmin t ht_Ioo v hv)
  have hmin_le :
      Dynamics.minimizedHamiltonian f L Ω t (x t) (p t) ≤
        Dynamics.pontryaginHamiltonian f L t (x t) (p t) (u t) :=
    Dynamics.minimizedHamiltonian_le (hbdd t ht_Ioo (x t) (hx_S t ht_Ioo)) hut
  have hadj_t := hadj t ht_Ioo (x t) (hx_S t ht_Ioo)
  rw [hmin_eq] at hadj_t
  linarith

end SufficiencyBridges

/-! ### 5. Control-Affine Trajectory Compactness Bridge -/

section CompactnessBridges

/-- **Control-Affine Admissible Trajectory Compactness**: bridges a uniformly bounded sequence of
control-affine `IsAdmissibleTrajectory` pairs on `[0, S]` (`0 < S`) with compact convex
constraint set `U ⊆ Fin m → ℝ` and continuous running cost `L` to
`Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine`, extracting a uniformly convergent
subsequence and an admissible limiting pair `(y_lim, u_lim)`. -/
theorem exists_subseq_tendstoUniformlyOn_controlAffine_admissible
    {E : Type u} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {m : ℕ} {S : ℝ} (hS : 0 < S)
    {U : Set (Fin m → ℝ)} (hU_comp : IsCompact U) (hU_conv : Convex ℝ U)
    {F₀ : E → E} {F : Fin m → E → E} (hF₀ : Continuous F₀) (hF : ∀ k : Fin m, Continuous (F k))
    {L : ℝ → E → (Fin m → ℝ) → ℝ}
    (hL_cont : Continuous (fun p : ℝ × E × (Fin m → ℝ) ↦ L p.1 p.2.1 p.2.2))
    {u : ℕ → ℝ → (Fin m → ℝ)} {y : ℕ → ℝ → E}
    (hy_adm : ∀ j, IsAdmissibleTrajectory U (fun _ x v ↦ F₀ x + ∑ k : Fin m, v k • F k x) L
      0 S (y j 0) (y j) (u j))
    (hy_bdd : ∃ R, ∀ j, ∀ t ∈ Icc 0 S, ‖y j t‖ ≤ R) :
    ∃ (φ : ℕ → ℕ) (y_lim : ℝ → E) (u_lim : ℝ → (Fin m → ℝ)),
      StrictMono φ ∧
      IsAdmissibleTrajectory U (fun _ x v ↦ F₀ x + ∑ k : Fin m, v k • F k x) L
        0 S (y_lim 0) y_lim u_lim ∧
      TendstoUniformlyOn (fun r ↦ y (φ r)) y_lim atTop (Icc 0 S) := by
  classical
  obtain ⟨φ, y_lim, u_raw, hφ_mono, hu_raw_meas, hu_raw_mem, hy_lim_ac, hy_unif, hy_lim_eq⟩ :=
    Dynamics.exists_subseq_tendstoUniformlyOn_controlAffine hS hU_comp hU_conv hF₀ hF
      (fun j ↦ (hy_adm j).isAdmissibleControl.aestronglyMeasurable)
      (fun j ↦ (hy_adm j).isAdmissibleControl.ae_mem) hy_bdd
      (fun j t ht ↦ (hy_adm j).eq_add_intervalIntegral hS.le t ht)
  let u₀ : Fin m → ℝ := u 0 0
  have hu₀ : u₀ ∈ U := (hy_adm 0).isAdmissibleControl.mem (left_mem_Icc.mpr hS.le)
  let u_lim : ℝ → (Fin m → ℝ) := fun t ↦ if u_raw t ∈ U then u_raw t else u₀
  have hu_eq_ae : u_lim =ᵐ[volume.restrict (Icc 0 S)] u_raw :=
    hu_raw_mem.mono fun t ht ↦ by simp [u_lim, ht]
  have hu_lim_adm : IsAdmissibleControl U 0 S u_lim :=
    isAdmissibleControl_iff.mpr ⟨hu_raw_meas.congr hu_eq_ae.symm, fun t _ ↦ by
      dsimp only [u_lim]; split_ifs with h <;> assumption⟩
  have hy_lim_cont : ContinuousOn y_lim (Icc 0 S) := (uIcc_of_le hS.le) ▸ hy_lim_ac.continuousOn
  have hy_lim_meas : AEStronglyMeasurable y_lim (volume.restrict (Icc 0 S)) :=
    hy_lim_cont.aestronglyMeasurable measurableSet_Icc
  let K : Set (ℝ × E × (Fin m → ℝ)) := (Icc 0 S) ×ˢ (y_lim '' Icc 0 S) ×ˢ U
  have hK_comp : IsCompact K :=
    isCompact_Icc.prod ((isCompact_Icc.image_of_continuousOn hy_lim_cont).prod hU_comp)
  have hsum_cont : Continuous (fun p : ℝ × E × (Fin m → ℝ) ↦
      ∑ k : Fin m, p.2.2 k • F k p.2.1) := by
    fun_prop
  have hf_cont : Continuous (fun p : ℝ × E × (Fin m → ℝ) ↦
      F₀ p.2.1 + ∑ k : Fin m, p.2.2 k • F k p.2.1) :=
    (hF₀.comp continuous_snd.fst).add hsum_cont
  have harg_meas : AEStronglyMeasurable (fun t ↦ (t, y_lim t, u_lim t))
      (volume.restrict (Icc 0 S)) :=
    aestronglyMeasurable_id.prodMk (hy_lim_meas.prodMk hu_lim_adm.aestronglyMeasurable)
  obtain ⟨M_f, hM_f⟩ := (hK_comp.image hf_cont).isBounded.subset_closedBall 0
  obtain ⟨M_L, hM_L⟩ := (hK_comp.image hL_cont).isBounded.subset_closedBall 0
  have hf_int : IntervalIntegrable
      (fun t ↦ F₀ (y_lim t) + ∑ k : Fin m, u_lim t k • F k (y_lim t)) volume 0 S := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hS.le]
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M_f)).mono'
      (hf_cont.comp_aestronglyMeasurable harg_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hM_f ⟨(t, y_lim t, u_lim t), ⟨ht, mem_image_of_mem _ ht, hu_lim_adm.mem ht⟩, rfl⟩
  have hL_int : IntervalIntegrable (fun t ↦ L t (y_lim t) (u_lim t)) volume 0 S := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hS.le]
    refine (integrableOn_const (hs := measure_Icc_lt_top.ne) (C := M_L)).mono'
      (hL_cont.comp_aestronglyMeasurable harg_meas) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa [Metric.mem_closedBall, dist_zero_right] using
      hM_L ⟨(t, y_lim t, u_lim t), ⟨ht, mem_image_of_mem _ ht, hu_lim_adm.mem ht⟩, rfl⟩
  have hy_lim_sol : ∀ t ∈ Icc 0 S, y_lim t = y_lim 0 +
      ∫ s in (0 : ℝ)..t, (F₀ (y_lim s) + ∑ k : Fin m, u_lim s k • F k (y_lim s)) := by
    intro t ht
    rw [hy_lim_eq t ht]; congr 1
    refine intervalIntegral.integral_congr_ae ?_
    have hsub : uIoc 0 t ⊆ Icc 0 S := by
      rw [uIoc_of_le ht.1]; exact Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2)
    filter_upwards [(ae_restrict_iff' measurableSet_Icc).mp hu_eq_ae] with s hs hs_ioc
    simp [hs (hsub hs_ioc)]
  exact ⟨φ, y_lim, u_lim, hφ_mono,
    isAdmissibleTrajectory_of_eq_add_intervalIntegral hS.le hu_lim_adm hf_int hL_int hy_lim_sol,
    hy_unif⟩

end CompactnessBridges

/-! ### 6. Closed-Loop Filippov Differential Inclusion Bridges -/

section FilippovFeedbackBridges

variable {E : Type u} {U : Type v} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace U]

/-- **Closed-Loop Admissible Trajectory to Filippov Solution**: if `(x, k ∘ x)` is an admissible
trajectory of an autonomous feedback system `f` on `[a, b]` and `y ↦ f y (k y)` is continuous at
`x t` for a.e. `t ∈ [a, b]`, then `x` is a Filippov solution on `[a, b]`. -/
theorem IsAdmissibleTrajectory.isFilippovSolutionOn_feedback
    [MeasureSpace E] [(volume : Measure E).IsOpenPosMeasure]
    {Ω : Set U} {f : E → U → E} {L : ℝ → E → U → ℝ} {a b : ℝ} {x₀ : E} {x : ℝ → E} {k : E → U}
    (hx : IsAdmissibleTrajectory Ω (fun _ y v ↦ f y v) L a b x₀ x (k ∘ x))
    (hcont : ∀ᵐ t ∂volume.restrict (Icc a b), ContinuousAt (fun y ↦ f y (k y)) (x t)) :
    IsFilippovSolutionOn (fun y ↦ f y (k y)) (Icc a b) x :=
  IsFilippovSolutionOn.of_hasDerivAt_continuousAt hx.absolutelyContinuousOnInterval
    (by simpa [Function.comp_def] using hx.ae_hasDerivAt) hcont

/-- **Filippov Solution to Closed-Loop Admissible Trajectory**: in finite dimensions, any Filippov
solution `x` on `[a, b]` (`a ≤ b`) along which `y ↦ f y (k y)` is continuous a.e. and `k ∘ x`
is admissible with integrable running cost yields an `IsAdmissibleTrajectory`. -/
theorem isAdmissibleTrajectory_feedback_of_isFilippovSolutionOn
    [FiniteDimensional ℝ E] [MeasureSpace E] [(volume : Measure E).IsOpenPosMeasure]
    {Ω : Set U} {f : E → U → E} {L : ℝ → E → U → ℝ} {a b : ℝ} (hab : a ≤ b)
    {x : ℝ → E} {k : E → U}
    (hx_fil : IsFilippovSolutionOn (fun y ↦ f y (k y)) (Icc a b) x)
    (hk_adm : IsAdmissibleControl Ω a b (k ∘ x))
    (hcont : ∀ᵐ t ∂volume.restrict (Icc a b), ContinuousAt (fun y ↦ f y (k y)) (x t))
    (hL_int : IntervalIntegrable (fun t ↦ L t (x t) (k (x t))) volume a b) :
    IsAdmissibleTrajectory Ω (fun _ y v ↦ f y v) L a b (x a) x (k ∘ x) := by
  have hx_ac : AbsolutelyContinuousOnInterval x a b :=
    hx_fil.absolutelyContinuousOnInterval hab Subset.rfl
  have hderiv : ∀ᵐ t ∂volume.restrict (Icc a b), HasDerivAt x (f (x t) (k (x t))) t := by
    filter_upwards [hx_fil.ae_differentiableAt, hx_fil.ae_deriv_mem, hcont]
      with t hdiff hmem hc
    rw [filippovConvexification_eq_singleton_of_continuousAt hc, mem_singleton_iff] at hmem
    exact hmem ▸ hdiff.hasDerivAt
  have hf_int : IntervalIntegrable (fun t ↦ f (x t) (k (x t))) volume a b := by
    refine hx_ac.intervalIntegrable_deriv_of_finiteDimensional.congr_ae ?_
    change deriv x =ᵐ[volume.restrict (uIoc a b)] fun t ↦ f (x t) (k (x t))
    rw [uIoc_of_le hab]
    filter_upwards [hderiv.filter_mono
      (MeasureTheory.ae_mono (Measure.restrict_mono Ioc_subset_Icc_self le_rfl))] with t ht
    exact ht.deriv
  exact isAdmissibleTrajectory_iff.mpr
    ⟨⟨hk_adm.aestronglyMeasurable, fun _ ht ↦ hk_adm.mem ht⟩, rfl, hx_ac, hf_int, hL_int, hderiv⟩

omit [TopologicalSpace U] in
/-- **Global Closed-Loop Filippov Existence**: for a feedback law `k : E → U` valued in `Ω` whose
closed-loop field `y ↦ f y (k y)` is bounded and `AEStronglyMeasurable` on a finite-dimensional
real normed space with Haar volume, every `(t₀, x₀)` admits a globally `M`-Lipschitz Filippov
closed-loop trajectory. -/
theorem exists_isFilippovSolutionOn_feedback
    [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E] [(volume : Measure E).IsAddHaarMeasure]
    {Ω : Set U} {f : E → U → E} {k : E → U} {M : ℝ}
    (hk_mem : ∀ y, k y ∈ Ω) (hmeas : AEStronglyMeasurable (fun y ↦ f y (k y)) volume)
    (hbdd : ∀ y, ‖f y (k y)‖ ≤ M) (t₀ : ℝ) (x₀ : E) :
    ∃ x : ℝ → E, x t₀ = x₀ ∧ LipschitzWith M.toNNReal x ∧ (∀ t, k (x t) ∈ Ω) ∧
      IsFilippovSolutionOn (fun y ↦ f y (k y)) Set.univ x := by
  obtain ⟨x, hx0, hlip, hsol⟩ :=
    exists_isFilippovSolutionOn_of_bounded_aestronglyMeasurable hmeas hbdd t₀ x₀
  exact ⟨x, hx0, hlip, fun t ↦ hk_mem (x t), hsol⟩

end FilippovFeedbackBridges

/-! ### 7. Optimal Control and Sharpness Witnesses -/

section WitnessesAndSharpness

/-- **Non-degenerate 2D double-integrator witness**: on `E = EuclideanSpace ℝ (Fin 2)` and `U = ℝ`
with `Ω = [-1, 1]`, the constant control `u ≡ 1` drives `(0, 0)` along `x(t) = (t^2 / 2, t)` as
an `IsAdmissibleTrajectory` on `[0, 1]` with `Dynamics.bolzaCost = 3 / 4`. -/
theorem witness_doubleIntegrator_admissibleTrajectory :
    let Ω : Set ℝ := Icc (-1 : ℝ) 1
    let f : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun _ x u ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![x 1, u]
    let L : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ → ℝ := fun _ _ u ↦ u ^ 2 / 2
    let Φ : EuclideanSpace ℝ (Fin 2) → ℝ := fun x ↦ (x 0) ^ 2
    let x : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ (EuclideanSpace.equiv (Fin 2) ℝ).symm ![t ^ 2 / 2, t]
    IsAdmissibleTrajectory Ω f L 0 1 0 x (fun _ ↦ 1) ∧
      Dynamics.bolzaCost L Φ 0 1 x (fun _ ↦ 1) = 3 / 4 := by
  intro Ω f L Φ x
  let e₀ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![1, 0]
  let e₁ : EuclideanSpace ℝ (Fin 2) := (EuclideanSpace.equiv (Fin 2) ℝ).symm ![0, 1]
  have hx_eq : x = fun t : ℝ ↦ (t ^ 2 / 2) • e₀ + t • e₁ := by
    ext t i; fin_cases i <;> simp [x, e₀, e₁]
  have hdyn_eq : (fun t : ℝ ↦ f t (x t) 1) = fun t : ℝ ↦ t • e₀ + (1 : ℝ) • e₁ := by
    ext t i; fin_cases i <;> simp [f, x, e₀, e₁]
  have hx_ac : AbsolutelyContinuousOnInterval x 0 1 := by
    rw [hx_eq]
    exact (((((contDiff_id.pow 2).div_const 2).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)).contDiffOn).absolutelyContinuousOnInterval
  have hderiv : ∀ t : ℝ, HasDerivAt x (f t (x t) 1) t := fun t ↦ by
    have hd := (((hasDerivAt_pow 2 t).div_const 2).smul_const e₀).fun_add
      ((hasDerivAt_id' t).smul_const e₁)
    rw [← hx_eq] at hd
    have hval : f t (x t) 1 = (↑2 * t ^ (2 - 1) / 2) • e₀ + (1 : ℝ) • e₁ := by
      have h1 := congrFun hdyn_eq t
      simpa using h1
    rwa [hval]
  have hf_int : IntervalIntegrable (fun t ↦ f t (x t) 1) volume 0 1 := by
    rw [hdyn_eq]
    exact ((continuous_id.smul continuous_const).add continuous_const).intervalIntegrable 0 1
  refine ⟨isAdmissibleTrajectory_iff.mpr
    ⟨⟨aestronglyMeasurable_const, fun _ _ ↦ by norm_num [Ω]⟩,
      by ext i; fin_cases i <;> simp [x], hx_ac, hf_int, intervalIntegrable_const,
      Eventually.of_forall hderiv⟩, ?_⟩
  simp only [Dynamics.bolzaCost_apply, L, Φ, x]
  norm_num

/-- **Non-degenerate Arrow sufficiency optimality witness**: for `f t x u = u`,
`L t x u = x + u ^ 2 / 2`, `Φ x = 0`, `Ω = Set.univ`, and `x₀ = 1` on `[0, 1]`, the pair
`x*(t) = 1 + t ^ 2 / 2 - t`, `u*(t) = t - 1` is an admissible trajectory with Bolza cost
`5 / 6`, globally optimal over all admissible trajectories via
`bolzaCost_le_of_arrow_free_endpoint`.
-/
theorem witness_linearQuadratic_arrow_optimal :
    let Ω : Set ℝ := Set.univ
    let f : ℝ → ℝ → ℝ → ℝ := fun _ _ u ↦ u
    let L : ℝ → ℝ → ℝ → ℝ := fun _ x u ↦ x + u ^ 2 / 2
    let Φ : ℝ → ℝ := fun _ ↦ 0
    let x_star : ℝ → ℝ := fun t ↦ 1 + t ^ 2 / 2 - t
    let u_star : ℝ → ℝ := fun t ↦ t - 1
    IsAdmissibleTrajectory Ω f L 0 1 1 x_star u_star ∧
      Dynamics.bolzaCost L Φ 0 1 x_star u_star = 5 / 6 ∧
      ∀ x u : ℝ → ℝ, IsAdmissibleTrajectory Ω f L 0 1 1 x u →
        Dynamics.bolzaCost L Φ 0 1 x_star u_star ≤ Dynamics.bolzaCost L Φ 0 1 x u := by
  intro Ω f L Φ x_star u_star
  let p : ℝ → ℝ := fun t ↦ 1 - t
  let p' : ℝ → ℝ := fun _ ↦ -1
  have hx_ac : AbsolutelyContinuousOnInterval x_star 0 1 :=
    (((contDiff_const.add ((contDiff_id.pow 2).div_const 2)).sub
      contDiff_id).contDiffOn).absolutelyContinuousOnInterval
  have hp_ac : AbsolutelyContinuousOnInterval p 0 1 :=
    ((contDiff_const.sub contDiff_id).contDiffOn).absolutelyContinuousOnInterval
  have hx_deriv : ∀ t : ℝ, HasDerivAt x_star (f t (x_star t) (u_star t)) t := fun t ↦ by
    have h := (((hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_pow 2 t).div_const 2)).fun_sub
      (hasDerivAt_id t))
    simpa [f, u_star, x_star] using h
  have hadm_star : IsAdmissibleTrajectory Ω f L 0 1 1 x_star u_star :=
    isAdmissibleTrajectory_iff.mpr
      ⟨⟨(continuous_id.sub continuous_const).aestronglyMeasurable, fun _ _ ↦ Set.mem_univ _⟩,
        by norm_num [x_star], hx_ac, (continuous_id.sub continuous_const).intervalIntegrable 0 1,
        (((continuous_const.add ((continuous_pow 2).div_const 2)).sub continuous_id).add
          (((continuous_id.sub continuous_const).pow 2).div_const 2)).intervalIntegrable 0 1,
        Eventually.of_forall hx_deriv⟩
  have hcost : Dynamics.bolzaCost L Φ 0 1 x_star u_star = 5 / 6 := by
    rw [Dynamics.bolzaCost_apply]
    have hint_eq : (∫ t in (0 : ℝ)..1, L t (x_star t) (u_star t)) =
        ∫ t in (0 : ℝ)..1, ((3 / 2 : ℝ) - 2 * t + t ^ 2) := by
      refine intervalIntegral.integral_congr fun t _ ↦ ?_
      dsimp only [L, x_star, u_star]; ring
    have hprim : ∀ t ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun s : ℝ ↦ (3 / 2 : ℝ) * s - s ^ 2 + s ^ 3 / 3)
          ((3 / 2 : ℝ) - 2 * t + t ^ 2) t := fun t _ ↦ by
      have h := (((hasDerivAt_id t).const_mul (3 / 2 : ℝ)).fun_sub (hasDerivAt_pow 2 t)).fun_add
        ((hasDerivAt_pow 3 t).div_const 3)
      simpa using h
    have hcont : Continuous (fun t : ℝ ↦ (3 / 2 : ℝ) - 2 * t + t ^ 2) := by continuity
    rw [hint_eq,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hprim (hcont.intervalIntegrable 0 1)]
    norm_num [Φ]
  have hmin : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ u ∈ Ω,
      Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) ≤
        Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) u := fun t _ u _ ↦ by
    simp only [Dynamics.pontryaginHamiltonian_apply, L, f, p, u_star, RCLike.inner_apply,
      RCLike.conj_to_real]
    nlinarith [sq_nonneg (u - (t - 1))]
  have hbdd : ∀ t ∈ Ioo (0 : ℝ) 1, ∀ y ∈ (Set.univ : Set ℝ),
      BddBelow ((fun u ↦ Dynamics.pontryaginHamiltonian f L t y (p t) u) '' Ω) :=
    fun t _ y _ ↦ ⟨y - (1 - t) ^ 2 / 2, by
      rintro _ ⟨u, _, rfl⟩
      simp only [Dynamics.pontryaginHamiltonian_apply, L, f, p, RCLike.inner_apply,
        RCLike.conj_to_real]
      nlinarith [sq_nonneg (u + (1 - t))]⟩
  refine ⟨hadm_star, hcost, fun x u hadm ↦ ?_⟩
  refine bolzaCost_le_of_arrow_free_endpoint zero_le_one hadm_star
    hp_ac intervalIntegrable_const
    (Eventually.of_forall fun t ↦ by
      simpa [p, p'] using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t))
    hmin hbdd
    (fun t ht y _ ↦ by
      have hmin_at_y : Dynamics.minimizedHamiltonian f L Ω t y (p t) =
          Dynamics.pontryaginHamiltonian f L t y (p t) (t - 1) :=
        Dynamics.eq_minimizedHamiltonian_of_isMinOn (Set.mem_univ (t - 1)) fun v _ ↦ by
          rw [Set.mem_ofPred_eq]
          simp only [Dynamics.pontryaginHamiltonian_apply, L, f, p, RCLike.inner_apply,
            RCLike.conj_to_real]
          nlinarith [sq_nonneg (v - (t - 1))]
      have hmin_at_x : Dynamics.minimizedHamiltonian f L Ω t (x_star t) (p t) =
          Dynamics.pontryaginHamiltonian f L t (x_star t) (p t) (u_star t) :=
        Dynamics.eq_minimizedHamiltonian_of_isMinOn (Set.mem_univ (u_star t))
          fun v _ ↦ hmin t ht v (Set.mem_univ v)
      rw [hmin_at_y, hmin_at_x]
      simp only [Dynamics.pontryaginHamiltonian_apply, L, f, p, u_star, RCLike.inner_apply,
        RCLike.conj_to_real]
      linarith)
    (fun y ↦ by norm_num [p, Φ])
    hadm (fun _ _ ↦ Set.mem_univ _)

/-- **Sharpness (Carathéodory uniqueness fails without Lipschitz)**: for `f(x) = 2 * √|x|`,
both `x₁ ≡ 0` and `x₂(t) = t ^ 2` are `IsAdmissibleTrajectory` solutions from `0` on `[0, 1]`
with `x₁ 1 ≠ x₂ 1`, ruling out any `ODE.IsCaratheodoryLipschitzOn` bound on `[0, 1]`. -/
theorem sharpness_nonLipschitz_nonUniqueness :
    let Ω : Set ℝ := Set.univ
    let f : ℝ → ℝ → ℝ → ℝ := fun _ x _ ↦ 2 * Real.sqrt |x|
    let L : ℝ → ℝ → ℝ → ℝ := fun _ _ _ ↦ 0
    let x₁ : ℝ → ℝ := fun _ ↦ 0
    let x₂ : ℝ → ℝ := fun t ↦ t ^ 2
    IsAdmissibleTrajectory Ω f L 0 1 0 x₁ (fun _ ↦ 0) ∧
      IsAdmissibleTrajectory Ω f L 0 1 0 x₂ (fun _ ↦ 0) ∧
      x₁ 1 ≠ x₂ 1 ∧ ¬ ∃ k : ℝ → ℝ, ODE.IsCaratheodoryLipschitzOn (fun t x ↦ f t x 0) 0 1 k := by
  intro Ω f L x₁ x₂
  have hx₁ : IsAdmissibleTrajectory Ω f L 0 1 0 x₁ (fun _ ↦ 0) := by
    have hfx₁ : (fun t ↦ f t (x₁ t) 0) = fun _ ↦ 0 := by ext; simp [f, x₁]
    exact isAdmissibleTrajectory_iff.mpr
      ⟨⟨aestronglyMeasurable_const, fun _ _ ↦ Set.mem_univ _⟩, rfl,
        (LipschitzWith.const 0).lipschitzOnWith.absolutelyContinuousOnInterval,
        hfx₁.symm ▸ intervalIntegrable_const, intervalIntegrable_const,
        Eventually.of_forall fun t ↦ by simpa [f, x₁] using hasDerivAt_const t (0 : ℝ)⟩
  have hx₂_deriv : ∀ᵐ t ∂volume.restrict (Icc (0 : ℝ) 1), HasDerivAt x₂ (f t (x₂ t) 0) t := by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    have heq : f t (x₂ t) 0 = 2 * t := by
      dsimp only [f, x₂]
      rw [abs_of_nonneg (sq_nonneg t), Real.sqrt_sq ht.1]
    rw [heq]
    simpa [x₂] using hasDerivAt_pow 2 t
  have hx₂_int : IntervalIntegrable (fun t ↦ f t (x₂ t) 0) volume 0 1 := by
    have hcont : Continuous (fun t : ℝ ↦ f t (x₂ t) 0) := by
      dsimp only [f, x₂]; continuity
    exact hcont.intervalIntegrable 0 1
  have hx₂ : IsAdmissibleTrajectory Ω f L 0 1 0 x₂ (fun _ ↦ 0) :=
    isAdmissibleTrajectory_iff.mpr
      ⟨⟨aestronglyMeasurable_const, fun _ _ ↦ Set.mem_univ _⟩, by norm_num [x₂],
        ((contDiff_id.pow 2).contDiffOn).absolutelyContinuousOnInterval,
        hx₂_int, intervalIntegrable_const, hx₂_deriv⟩
  refine ⟨hx₁, hx₂, by norm_num [x₁, x₂], ?_⟩
  rintro ⟨k, hk⟩
  have h1 := (existsUnique_caratheodoryTrajectory zero_le_one
    (IsAdmissibleControl.const Ω 0 1 (Set.mem_univ 0)) hk 0
    (by simp [L])).2 x₁ hx₁ (right_mem_Icc.mpr zero_le_one)
  have h2 := (existsUnique_caratheodoryTrajectory zero_le_one
    (IsAdmissibleControl.const Ω 0 1 (Set.mem_univ 0)) hk 0
    (by simp [L])).2 x₂ hx₂ (right_mem_Icc.mpr zero_le_one)
  have heq : x₁ 1 = x₂ 1 := h1.trans h2.symm
  norm_num [x₁, x₂] at heq

end WitnessesAndSharpness

end Optimization
