/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Dynamics.Random.RandomAttractor.Basic

/-!
# Random Dynamical Systems, Stochastic Flows, and Random Periodic Solutions

This module formalizes the foundational predicates, structural bridges, and concrete
non-degenerate witnesses for random dynamical systems (RDS), stochastic flows, and random periodic
solutions over metric dynamical systems (`PaperLib.Dynamics.IsParametricFlow`,
`PaperLib.Dynamics.IsMeasurableParametricFlow` from
`PaperLib.Dynamics.Random.RandomAttractor.Basic`), proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Measurable random dynamical systems (`PaperLib.Dynamics.IsMeasurableRDS`)**: jointly
   measurable cocycles `Φ : ℝ → Ω → X → X` over `θ` satisfying `Φ 0 ω = id` and
   `Φ (t + s) ω = Φ t (θ s ω) ∘ Φ s ω`.
2. **Random periodic solutions for RDS (`PaperLib.Dynamics.IsRDSRandomPeriodicSolution`)**:
   jointly measurable maps `Y : ℝ → Ω → X` satisfying `Φ t (θ s ω) (Y s ω) = Y (t + s) ω` and
   `Y (s + T) ω = Y s (θ T ω)` almost surely for all `t, s : ℝ`.
3. **Forward and two-sided stochastic flows (`PaperLib.Dynamics.IsForwardStochasticFlow`,
   `PaperLib.Dynamics.IsTwoSidedStochasticFlow`,
   `PaperLib.Dynamics.IsStochasticFlowOfHomeomorphisms`)** and **random periodic solutions for
   forward stochastic flows (`PaperLib.Dynamics.IsFlowRandomPeriodicSolution`)**:
   two-parameter flows `φ : ℝ → ℝ → Ω → X → X` satisfying the forward flow property on `s ≤ t`,
   shift periodicity `φ (t + T) (s + T) ω = φ t s (θ T ω)`, and invariance
   `φ t s ω (Y s ω) = Y t ω` along `Y (s + T) ω = Y s (θ T ω)`.
4. **Deterministic and cocycle bridges (`PaperLib.Dynamics.IsDeterministicPeriodicSolution`,
   `PaperLib.Dynamics.toForwardStochasticFlow`,
   `PaperLib.Dynamics.isFlowRandomPeriodicSolution_of_rds`)**: reduction of deterministic
   non-autonomous periodic solutions and the canonical correspondence between autonomous RDS
   cocycles and periodic forward stochastic flows.
5. **Non-degenerate concrete witnesses**: a deterministic `2 * Real.pi`-periodic sine evolution
   witness and a `1`-periodic sine forcing cocycle over the Lebesgue translation flow on `ℝ`.

## Main definitions

- `PaperLib.Dynamics.IsMeasurableRDS`: jointly measurable cocycle over a parametric flow.
- `PaperLib.Dynamics.IsRDSRandomPeriodicSolution`: random periodic solution of period `T > 0` for
  an RDS.
- `PaperLib.Dynamics.IsForwardStochasticFlow`, `PaperLib.Dynamics.IsTwoSidedStochasticFlow`,
  `PaperLib.Dynamics.IsStochasticFlowOfHomeomorphisms`: forward, two-sided, and homeomorphism
  stochastic flows.
- `PaperLib.Dynamics.IsFlowRandomPeriodicSolution`: random periodic solution of period `T > 0` for
  a forward stochastic flow.
- `PaperLib.Dynamics.IsDeterministicPeriodicSolution`: deterministic periodic solution for a
  two-parameter evolution family.
- `PaperLib.Dynamics.toForwardStochasticFlow`: two-parameter flow
  `φ t s ω x = Φ (t - s) (θ s ω) x` induced by a cocycle `Φ` over `θ`.
- `PaperLib.Dynamics.periodicSinCocycle`: concrete `1`-periodic sine forcing cocycle on `ℝ`.

## Main results

- **Definitional characterizations**: `PaperLib.Dynamics.isMeasurableRDS_iff`,
  `PaperLib.Dynamics.isRDSRandomPeriodicSolution_iff`,
  `PaperLib.Dynamics.isForwardStochasticFlow_iff`,
  `PaperLib.Dynamics.isTwoSidedStochasticFlow_iff`,
  `PaperLib.Dynamics.isStochasticFlowOfHomeomorphisms_iff`,
  `PaperLib.Dynamics.isFlowRandomPeriodicSolution_iff`,
  `PaperLib.Dynamics.isDeterministicPeriodicSolution_iff`,
  `PaperLib.Dynamics.toForwardStochasticFlow_apply`, `PaperLib.Dynamics.periodicSinCocycle_apply`.
- **Cocycle-to-flow bridge**: `PaperLib.Dynamics.isFlowRandomPeriodicSolution_of_rds`.
- **Concrete non-degenerate witnesses**:
  `PaperLib.Dynamics.isDeterministicPeriodicSolution_sinShift`,
  `PaperLib.Dynamics.sinShiftEvolution_nonconst`,
  `PaperLib.Dynamics.isMeasurableParametricFlow_addRight_volume`,
  `PaperLib.Dynamics.isMeasurableRDS_periodicSinCocycle`,
  `PaperLib.Dynamics.isRDSRandomPeriodicSolution_periodicSinCocycle`,
  `PaperLib.Dynamics.isForwardStochasticFlow_periodicSinCocycle`,
  `PaperLib.Dynamics.isTwoSidedStochasticFlow_periodicSinCocycle`,
  `PaperLib.Dynamics.isStochasticFlowOfHomeomorphisms_periodicSinCocycle`,
  `PaperLib.Dynamics.isFlowRandomPeriodicSolution_periodicSinCocycle`,
  `PaperLib.Dynamics.periodicSinSolution_nontrivial`.

## References

- L. Arnold, *Random Dynamical Systems*, Springer Monographs in Mathematics, Springer-Verlag,
  Berlin, 1998, `doi:10.1007/978-3-662-12878-7`.
- H. Zhao and Z.-H. Zheng, *Random periodic solutions of random dynamical systems*, Journal of
  Differential Equations **246** (2009), no. 5, 2020–2038, `doi:10.1016/j.jde.2008.10.011`.
-/

public section

namespace PaperLib.Dynamics

section RDS

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]

/-- A measurable random dynamical system (RDS) on `(X, ℬ(X))` over `(Ω, ℱ, P, (θ_t)_{t ∈ ℝ})` is
a jointly measurable map `Φ : ℝ → Ω → X → X` satisfying the cocycle property over `θ`. -/
@[expose] def IsMeasurableRDS (θ : ℝ → Ω → Ω) (Φ : ℝ → Ω → X → X) : Prop :=
  Measurable (fun p : (ℝ × Ω) × X ↦ Φ p.1.1 p.1.2 p.2) ∧
  (∀ (ω : Ω) (x : X), Φ 0 ω x = x) ∧
  (∀ (s t : ℝ) (ω : Ω) (x : X), Φ (t + s) ω x = Φ t (θ s ω) (Φ s ω x))

theorem isMeasurableRDS_iff (θ : ℝ → Ω → Ω) (Φ : ℝ → Ω → X → X) :
    IsMeasurableRDS θ Φ ↔
      Measurable (fun p : (ℝ × Ω) × X ↦ Φ p.1.1 p.1.2 p.2) ∧
      (∀ (ω : Ω) (x : X), Φ 0 ω x = x) ∧
      (∀ (s t : ℝ) (ω : Ω) (x : X), Φ (t + s) ω x = Φ t (θ s ω) (Φ s ω x)) :=
  Iff.rfl

/-- A random periodic solution of period `T > 0` for a random dynamical system `Φ` over
`(Ω, ℱ, P, θ)` is a jointly measurable map `Y : ℝ → Ω → X` satisfying the cocycle invariance and
shift periodicity laws `P`-almost surely for all `t, s : ℝ`. -/
@[expose] def IsRDSRandomPeriodicSolution (θ : ℝ → Ω → Ω) (Φ : ℝ → Ω → X → X)
    (P : MeasureTheory.Measure Ω) (T : ℝ) (Y : ℝ → Ω → X) : Prop :=
  0 < T ∧
  Measurable (Function.uncurry Y) ∧
  ∀ᵐ ω ∂P, ∀ t s : ℝ, Φ t (θ s ω) (Y s ω) = Y (t + s) ω ∧ Y (s + T) ω = Y s (θ T ω)

theorem isRDSRandomPeriodicSolution_iff (θ : ℝ → Ω → Ω) (Φ : ℝ → Ω → X → X)
    (P : MeasureTheory.Measure Ω) (T : ℝ) (Y : ℝ → Ω → X) :
    IsRDSRandomPeriodicSolution θ Φ P T Y ↔
      0 < T ∧ Measurable (Function.uncurry Y) ∧
      ∀ᵐ ω ∂P, ∀ t s : ℝ, Φ t (θ s ω) (Y s ω) = Y (t + s) ω ∧ Y (s + T) ω = Y s (θ T ω) :=
  Iff.rfl

end RDS

section StochasticFlow

variable {Ω X : Type*} [MeasurableSpace Ω] [TopologicalSpace X] [MeasurableSpace X]

/-- A forward stochastic flow of period `T > 0` over `(Ω, ℱ, P, θ)` is a two-parameter random
field `φ t s ω : X → X` (`s ≤ t`) that is measurable, continuous in the state variable, satisfies
the forward two-parameter flow law `φ t s ω = φ t r ω ∘ φ r s ω` (`s ≤ r ≤ t`) and
`φ s s ω = id`, and transforms periodically under `θ T`. -/
@[expose] def IsForwardStochasticFlow (θ : ℝ → Ω → Ω) (P : MeasureTheory.Measure Ω)
    (T : ℝ) (φ : ℝ → ℝ → Ω → X → X) : Prop :=
  0 < T ∧
  (∀ s t : ℝ, s ≤ t → ∀ x : X, Measurable (fun ω ↦ φ t s ω x)) ∧
  ∀ᵐ ω ∂P,
    (∀ s t : ℝ, s ≤ t → Continuous (φ t s ω)) ∧
    (∀ (s : ℝ) (x : X), φ s s ω x = x) ∧
    (∀ (s r t : ℝ) (x : X), s ≤ r → r ≤ t → φ t s ω x = φ t r ω (φ r s ω x)) ∧
    (∀ (s t : ℝ) (x : X), s ≤ t → φ (t + T) (s + T) ω x = φ t s (θ T ω) x)

theorem isForwardStochasticFlow_iff (θ : ℝ → Ω → Ω) (P : MeasureTheory.Measure Ω)
    (T : ℝ) (φ : ℝ → ℝ → Ω → X → X) :
    IsForwardStochasticFlow θ P T φ ↔
      0 < T ∧
      (∀ s t : ℝ, s ≤ t → ∀ x : X, Measurable (fun ω ↦ φ t s ω x)) ∧
      ∀ᵐ ω ∂P,
        (∀ s t : ℝ, s ≤ t → Continuous (φ t s ω)) ∧
        (∀ (s : ℝ) (x : X), φ s s ω x = x) ∧
        (∀ (s r t : ℝ) (x : X), s ≤ r → r ≤ t → φ t s ω x = φ t r ω (φ r s ω x)) ∧
        (∀ (s t : ℝ) (x : X), s ≤ t → φ (t + T) (s + T) ω x = φ t s (θ T ω) x) :=
  Iff.rfl

/-- A two-sided stochastic flow on `X` over `(Ω, ℱ, P)` satisfies the two-parameter flow and
continuity properties for all `s, t, u : ℝ` outside a common `P`-null set. -/
@[expose] def IsTwoSidedStochasticFlow (P : MeasureTheory.Measure Ω)
    (φ : ℝ → ℝ → Ω → X → X) : Prop :=
  ∀ᵐ ω ∂P,
    (∀ s t : ℝ, Continuous (φ t s ω)) ∧
    (∀ (s : ℝ) (x : X), φ s s ω x = x) ∧
    (∀ (s t u : ℝ) (x : X), φ u s ω x = φ u t ω (φ t s ω x))

omit [MeasurableSpace X] in
theorem isTwoSidedStochasticFlow_iff (P : MeasureTheory.Measure Ω)
    (φ : ℝ → ℝ → Ω → X → X) :
    IsTwoSidedStochasticFlow P φ ↔
      ∀ᵐ ω ∂P,
        (∀ s t : ℝ, Continuous (φ t s ω)) ∧
        (∀ (s : ℝ) (x : X), φ s s ω x = x) ∧
        (∀ (s t u : ℝ) (x : X), φ u s ω x = φ u t ω (φ t s ω x)) :=
  Iff.rfl

/-- A stochastic flow of homeomorphisms is a two-sided stochastic flow for which `φ t s ω` is
a homeomorphism for all `s, t : ℝ` outside a common `P`-null set. -/
@[expose] def IsStochasticFlowOfHomeomorphisms (P : MeasureTheory.Measure Ω)
    (φ : ℝ → ℝ → Ω → X → X) : Prop :=
  IsTwoSidedStochasticFlow P φ ∧
  ∀ᵐ ω ∂P, ∀ s t : ℝ, ∃ e : X ≃ₜ X, ∀ x : X, e x = φ t s ω x

omit [MeasurableSpace X] in
theorem isStochasticFlowOfHomeomorphisms_iff (P : MeasureTheory.Measure Ω)
    (φ : ℝ → ℝ → Ω → X → X) :
    IsStochasticFlowOfHomeomorphisms P φ ↔
      IsTwoSidedStochasticFlow P φ ∧
      ∀ᵐ ω ∂P, ∀ s t : ℝ, ∃ e : X ≃ₜ X, ∀ x : X, e x = φ t s ω x :=
  Iff.rfl

end StochasticFlow

section FlowPeriodic

/-- A random periodic solution of period `T > 0` for a forward stochastic flow `φ` over
`(Ω, ℱ, P, θ)` is a jointly measurable map `Y : ℝ → Ω → X` satisfying `φ t s ω (Y s ω) = Y t ω`
and `Y (s + T) ω = Y s (θ T ω)` almost surely for all `s ≤ t`. -/
@[expose] def IsFlowRandomPeriodicSolution {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (θ : ℝ → Ω → Ω) (φ : ℝ → ℝ → Ω → X → X)
    (P : MeasureTheory.Measure Ω) (T : ℝ) (Y : ℝ → Ω → X) : Prop :=
  0 < T ∧
  Measurable (Function.uncurry Y) ∧
  ∀ᵐ ω ∂P, ∀ s t : ℝ, s ≤ t → φ t s ω (Y s ω) = Y t ω ∧ Y (s + T) ω = Y s (θ T ω)

theorem isFlowRandomPeriodicSolution_iff {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (θ : ℝ → Ω → Ω) (φ : ℝ → ℝ → Ω → X → X)
    (P : MeasureTheory.Measure Ω) (T : ℝ) (Y : ℝ → Ω → X) :
    IsFlowRandomPeriodicSolution θ φ P T Y ↔
      0 < T ∧ Measurable (Function.uncurry Y) ∧
      ∀ᵐ ω ∂P, ∀ s t : ℝ, s ≤ t → φ t s ω (Y s ω) = Y t ω ∧ Y (s + T) ω = Y s (θ T ω) :=
  Iff.rfl

/-- A deterministic periodic solution of period `T > 0` for a two-parameter deterministic
evolution family `u t s : X → X` (`s ≤ t`) is a periodic curve `y : ℝ → X` satisfying
`u t s (y s) = y t` and `y (s + T) = y s` for all `s ≤ t`. -/
@[expose] def IsDeterministicPeriodicSolution {X : Type*} (u : ℝ → ℝ → X → X) (T : ℝ)
    (y : ℝ → X) : Prop :=
  0 < T ∧ ∀ s t : ℝ, s ≤ t → u t s (y s) = y t ∧ y (s + T) = y s

theorem isDeterministicPeriodicSolution_iff {X : Type*}
    (u : ℝ → ℝ → X → X) (T : ℝ) (y : ℝ → X) :
    IsDeterministicPeriodicSolution u T y ↔
      0 < T ∧ ∀ s t : ℝ, s ≤ t → u t s (y s) = y t ∧ y (s + T) = y s :=
  Iff.rfl

/-- Two-parameter flow `φ t s ω x = Φ (t - s) (θ s ω) x` induced by a cocycle `Φ` over `θ`. -/
@[expose] def toForwardStochasticFlow {Ω X : Type*} (θ : ℝ → Ω → Ω) (Φ : ℝ → Ω → X → X)
    (t s : ℝ) (ω : Ω) (x : X) : X :=
  Φ (t - s) (θ s ω) x

@[simp]
theorem toForwardStochasticFlow_apply {Ω X : Type*} (θ : ℝ → Ω → Ω) (Φ : ℝ → Ω → X → X)
    (t s : ℝ) (ω : Ω) (x : X) :
    toForwardStochasticFlow θ Φ t s ω x = Φ (t - s) (θ s ω) x :=
  rfl

/-- An RDS random periodic solution `Y` of period `T > 0` is automatically a random periodic
solution of the induced forward stochastic flow `φ t s ω x = Φ (t - s) (θ s ω) x`. -/
theorem isFlowRandomPeriodicSolution_of_rds
    {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {θ : ℝ → Ω → Ω} {Φ : ℝ → Ω → X → X} {P : MeasureTheory.Measure Ω} {T : ℝ}
    {Y : ℝ → Ω → X} (hY : IsRDSRandomPeriodicSolution θ Φ P T Y) :
    IsFlowRandomPeriodicSolution θ (toForwardStochasticFlow θ Φ) P T Y := by
  refine ⟨hY.1, hY.2.1, ?_⟩
  filter_upwards [hY.2.2] with ω hω s t _hst
  obtain ⟨h1, h2⟩ := hω (t - s) s
  rw [sub_add_cancel] at h1
  exact ⟨h1, h2⟩

end FlowPeriodic

section Witnesses

/-- Periodic sine cocycle `Φ t ω x = x + sin (2π (ω + t)) - sin (2π ω)` over `ℝ`. -/
@[expose] noncomputable def periodicSinCocycle (t ω x : ℝ) : ℝ :=
  x + Real.sin (2 * Real.pi * (ω + t)) - Real.sin (2 * Real.pi * ω)

@[simp]
theorem periodicSinCocycle_apply (t ω x : ℝ) :
    periodicSinCocycle t ω x =
      x + Real.sin (2 * Real.pi * (ω + t)) - Real.sin (2 * Real.pi * ω) :=
  rfl

/-- Deterministic `2 * Real.pi`-periodic witness: the two-parameter sine-shift evolution
`u t s x = x + Real.sin t - Real.sin s` admits the periodic solution `y s = Real.sin s`. -/
theorem isDeterministicPeriodicSolution_sinShift :
    IsDeterministicPeriodicSolution
      (fun (t s x : ℝ) ↦ x + Real.sin t - Real.sin s) (2 * Real.pi) Real.sin := by
  refine ⟨Real.two_pi_pos, fun s t _hst ↦ ⟨?_, Real.sin_add_two_pi s⟩⟩
  ring

/-- Non-degeneracy of the deterministic sine-shift witness: both the curve `Real.sin` and the
two-parameter evolution map are non-constant. -/
theorem sinShiftEvolution_nonconst :
    Real.sin (Real.pi / 2) ≠ Real.sin 0 ∧
      (fun (t s x : ℝ) ↦ x + Real.sin t - Real.sin s) (Real.pi / 2) 0 0 ≠ 0 := by
  simp

/-- Non-degenerate metric dynamical system witness: right translation `θ t ω = ω + t` on `ℝ`
equipped with Lebesgue measure `MeasureTheory.volume` is a measurable measure-preserving
parametric flow. -/
theorem isMeasurableParametricFlow_addRight_volume :
    IsMeasurableParametricFlow (fun (t ω : ℝ) ↦ ω + t)
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
  ⟨⟨funext fun ω ↦ add_zero ω, fun s t ω ↦ (add_assoc ω s t).symm⟩,
    (continuous_snd.add continuous_fst).measurable,
    fun t ↦ MeasureTheory.measurePreserving_add_right MeasureTheory.volume t⟩

/-- Non-degenerate RDS witness: `Φ t ω x = x + sin (2π (ω + t)) - sin (2π ω)` is a jointly
measurable random dynamical system over the translation flow `θ t ω = ω + t`. -/
theorem isMeasurableRDS_periodicSinCocycle :
    IsMeasurableRDS (fun (t ω : ℝ) ↦ ω + t) periodicSinCocycle := by
  refine ⟨?_, fun ω x ↦ by simp [periodicSinCocycle_apply], fun s t ω x ↦ ?_⟩
  · exact Continuous.measurable (by unfold periodicSinCocycle; fun_prop)
  · simp only [periodicSinCocycle_apply]
    rw [show ω + (t + s) = ω + s + t by ring]
    ring

/-- Non-degenerate RDS random periodic solution witness: `Y s ω = sin (2π (ω + s))` is a
`1`-periodic random periodic solution for `periodicSinCocycle` over `(ℝ, volume, θ)`. -/
theorem isRDSRandomPeriodicSolution_periodicSinCocycle :
    IsRDSRandomPeriodicSolution (fun (t ω : ℝ) ↦ ω + t) periodicSinCocycle
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) 1
      (fun s ω ↦ Real.sin (2 * Real.pi * (ω + s))) := by
  refine ⟨zero_lt_one, ?_, Filter.Eventually.of_forall fun ω t s ↦ ⟨?_, ?_⟩⟩
  · exact Continuous.measurable (by change Continuous (fun p : ℝ × ℝ ↦ _); fun_prop)
  · simp only [periodicSinCocycle_apply]
    rw [show ω + s + t = ω + (t + s) by ring]
    ring
  · dsimp only
    congr 1
    ring

/-- Non-degenerate two-sided stochastic flow witness: `toForwardStochasticFlow θ Φ` induced by
`periodicSinCocycle` is a two-sided stochastic flow over `(ℝ, volume)`. -/
theorem isTwoSidedStochasticFlow_periodicSinCocycle :
    IsTwoSidedStochasticFlow (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      (toForwardStochasticFlow (fun (t ω : ℝ) ↦ ω + t) periodicSinCocycle) := by
  refine Filter.Eventually.of_forall fun ω ↦ ⟨?_, ?_, ?_⟩
  · intro s t
    unfold toForwardStochasticFlow periodicSinCocycle
    fun_prop
  · intro s x
    simp [toForwardStochasticFlow_apply, periodicSinCocycle_apply]
  · intro s t u x
    simp only [toForwardStochasticFlow_apply, periodicSinCocycle_apply]
    rw [show ω + s + (u - s) = ω + t + (u - t) by ring, show ω + s + (t - s) = ω + t by ring]
    ring

/-- Non-degenerate forward stochastic flow witness: `toForwardStochasticFlow θ Φ` induced by
`periodicSinCocycle` is a `1`-periodic forward stochastic flow over `(ℝ, volume, θ)`. -/
theorem isForwardStochasticFlow_periodicSinCocycle :
    IsForwardStochasticFlow (fun (t ω : ℝ) ↦ ω + t)
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) 1
      (toForwardStochasticFlow (fun (t ω : ℝ) ↦ ω + t) periodicSinCocycle) := by
  refine ⟨zero_lt_one, fun s t _hst x ↦ ?_, ?_⟩
  · exact Continuous.measurable (by unfold toForwardStochasticFlow periodicSinCocycle; fun_prop)
  · filter_upwards [isTwoSidedStochasticFlow_periodicSinCocycle] with ω ⟨hcont, hid, hcomp⟩
    refine ⟨fun s t _hst ↦ hcont s t, hid, fun s r t x _hsr _hrt ↦ hcomp s r t x, ?_⟩
    intro s t x _hst
    simp only [toForwardStochasticFlow_apply, periodicSinCocycle_apply]
    rw [show ω + (s + 1) + (t + 1 - (s + 1)) = ω + 1 + s + (t - s) by ring,
      show ω + (s + 1) = ω + 1 + s by ring]

/-- Non-degenerate stochastic flow of homeomorphisms witness: each map `φ t s ω` induced by
`periodicSinCocycle` is realized by the translation homeomorphism `Homeomorph.addRight`. -/
theorem isStochasticFlowOfHomeomorphisms_periodicSinCocycle :
    IsStochasticFlowOfHomeomorphisms (MeasureTheory.volume : MeasureTheory.Measure ℝ)
      (toForwardStochasticFlow (fun (t ω : ℝ) ↦ ω + t) periodicSinCocycle) := by
  refine ⟨isTwoSidedStochasticFlow_periodicSinCocycle, Filter.Eventually.of_forall fun ω s t ↦ ?_⟩
  refine ⟨Homeomorph.addRight
      (Real.sin (2 * Real.pi * (ω + s + (t - s))) - Real.sin (2 * Real.pi * (ω + s))),
    fun x ↦ ?_⟩
  simp only [Homeomorph.coe_addRight, toForwardStochasticFlow_apply, periodicSinCocycle_apply]
  ring

/-- Non-degenerate flow random periodic solution witness: `Y s ω = sin (2π (ω + s))` is a
`1`-periodic random periodic solution of `toForwardStochasticFlow θ Φ` via
`isFlowRandomPeriodicSolution_of_rds`. -/
theorem isFlowRandomPeriodicSolution_periodicSinCocycle :
    IsFlowRandomPeriodicSolution (fun (t ω : ℝ) ↦ ω + t)
      (toForwardStochasticFlow (fun (t ω : ℝ) ↦ ω + t) periodicSinCocycle)
      (MeasureTheory.volume : MeasureTheory.Measure ℝ) 1
      (fun s ω ↦ Real.sin (2 * Real.pi * (ω + s))) :=
  isFlowRandomPeriodicSolution_of_rds isRDSRandomPeriodicSolution_periodicSinCocycle

/-- Non-degeneracy of the periodic sine cocycle witness: `Y` and `Φ` depend nontrivially on both
`t`/`s` and `ω`. -/
theorem periodicSinSolution_nontrivial :
    (fun s ω : ℝ ↦ Real.sin (2 * Real.pi * (ω + s))) (1 / 4) 0 ≠
      (fun s ω : ℝ ↦ Real.sin (2 * Real.pi * (ω + s))) 0 0 ∧
    (fun s ω : ℝ ↦ Real.sin (2 * Real.pi * (ω + s))) 0 (1 / 4) ≠
      (fun s ω : ℝ ↦ Real.sin (2 * Real.pi * (ω + s))) 0 0 ∧
    periodicSinCocycle (1 / 4) 0 0 ≠ periodicSinCocycle 0 0 0 ∧
    periodicSinCocycle (1 / 4) (1 / 2) 0 ≠ periodicSinCocycle (1 / 4) 0 0 := by
  have h3pi2 : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show (3 : ℝ) * Real.pi / 2 = Real.pi / 2 + Real.pi by ring,
      Real.sin_add_pi, Real.sin_pi_div_two]
  simp only [periodicSinCocycle_apply]
  have e1 : (2 : ℝ) * Real.pi * ((0 : ℝ) + 1 / 4) = Real.pi / 2 := by ring
  have e2 : (2 : ℝ) * Real.pi * ((1 / 4 : ℝ) + 0) = Real.pi / 2 := by ring
  have e3 : (2 : ℝ) * Real.pi * ((1 / 2 : ℝ) + 1 / 4) = 3 * Real.pi / 2 := by ring
  have e4 : (2 : ℝ) * Real.pi * (1 / 2 : ℝ) = Real.pi := by ring
  have e5 : (2 : ℝ) * Real.pi * ((0 : ℝ) + 0) = 0 := by ring
  have e6 : (2 : ℝ) * Real.pi * (0 : ℝ) = 0 := by ring
  rw [e1, e2, e3, e4, e5, e6, Real.sin_pi_div_two, h3pi2, Real.sin_pi, Real.sin_zero]
  norm_num

end Witnesses

end PaperLib.Dynamics
