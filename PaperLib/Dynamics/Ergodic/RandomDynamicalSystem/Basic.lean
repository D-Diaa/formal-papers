module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Independence.Basic
public import Mathlib.Probability.Kernel.Invariance
public import PaperLib.Probability.Kernel.WeakFeller

import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Random Dynamical Systems: Cocycles, Transition Kernels, Stationarity, and Empirical Measures

This module develops the foundational definitions and ergodic-theoretic primitives for
discrete-time random dynamical systems (RDS) on compact metric Borel spaces:

1. **Random cocycles and i.i.d. continuous / uniformly contracting RDS**:
   `Dynamics.IsRandomCocycle`, `Dynamics.IsIIDContinuousRDS`, and
   `Dynamics.IsUniformContractionRDS`, together with `_def` / `@[simp, grind =]` `_iff`
   characterizations, measurable evaluation, and exponential contraction bounds along iterates.
2. **Induced transition kernel, weak Feller continuity, and stationarity**:
   `Dynamics.rdsTransitionKernel`, Markov and weak Feller (`ProbabilityTheory.IsWeakFellerKernel`)
   properties, kernel-measure duality, marginal stationarity (`Dynamics.map_rds_eq_of_invariant`),
   and skew-product measure preservation (`Dynamics.measurePreserving_skewProd_of_invariant` and
   its $t$-step iterate).
3. **Discrete-time empirical probability measures**:
   `Dynamics.discreteEmpiricalProbMeasure` and its evaluation, Bochner integration, and
   bounded-continuous-function integration API.

## Main declarations

- `Dynamics.IsRandomCocycle`, `Dynamics.isRandomCocycle_def`, `Dynamics.isRandomCocycle_iff`:
  measurable cocycle condition over a base transformation $\theta$.
- `Dynamics.rdsStepMap`, `Dynamics.rdsStepMap_apply`, `Dynamics.measurable_rdsStepMap`:
  one-step random continuous map $\omega \mapsto \varphi(1, \theta^t \omega, \cdot) \in C(M, M)$.
- `Dynamics.IsIIDContinuousRDS`, `Dynamics.isIIDContinuousRDS_def`,
  `Dynamics.isIIDContinuousRDS_iff`: i.i.d. continuous random dynamical systems.
- `Dynamics.IsUniformContractionRDS`, `Dynamics.isUniformContractionRDS_def`,
  `Dynamics.isUniformContractionRDS_iff`, `Dynamics.IsUniformContractionRDS.dist_le`:
  uniformly contracting i.i.d. random dynamical systems and $r^t$ iterate contraction bounds.
- `Dynamics.rdsTransitionKernel`, `Dynamics.rdsTransitionKernel_apply`,
  `Dynamics.isWeakFellerKernel_rdsTransitionKernel`,
  `Dynamics.integral_comp_rdsTransitionKernel`,
  `Dynamics.map_rds_eq_of_invariant`, `Dynamics.measurePreserving_skewProd_of_invariant`,
  `Dynamics.measurePreserving_skewProd_iterate_of_invariant`: induced Markov kernel, weak Feller
  continuity, duality, marginal stationarity, and skew-product invariance.
- `Dynamics.discreteEmpiricalProbMeasure`, `Dynamics.toMeasure_discreteEmpiricalProbMeasure`,
  `Dynamics.integral_discreteEmpiricalProbMeasure`,
  `Dynamics.integral_bcf_discreteEmpiricalProbMeasure`: discrete-time empirical probability
  measures along sequences.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal

namespace Dynamics

/-! ### 1. Random Cocycles and I.I.D. Continuous / Uniformly Contracting RDS -/

section CocycleDefinitions

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]

/-- A discrete-time random cocycle $\varphi : \mathbb{N} \times \Omega \times M \to M$ over a
base transformation $\theta : \Omega \to \Omega$ satisfies joint measurability at every time step
$t \in \mathbb{N}$, the identity law $\varphi(0, \omega, x) = x$, and the cocycle law
$\varphi(t + s, \omega, x) = \varphi(t, \theta^s \omega, \varphi(s, \omega, x))$. -/
def IsRandomCocycle (θ : Ω → Ω) (φ : ℕ → Ω → M → M) : Prop :=
  (∀ t : ℕ, Measurable fun p : Ω × M ↦ φ t p.1 p.2) ∧
    (∀ ω x, φ 0 ω x = x) ∧
    (∀ t s ω x, φ (t + s) ω x = φ t (θ^[s] ω) (φ s ω x))

/-- Explicit equational unfolding of `Dynamics.IsRandomCocycle`. -/
lemma isRandomCocycle_def (θ : Ω → Ω) (φ : ℕ → Ω → M → M) :
    IsRandomCocycle θ φ =
      ((∀ t : ℕ, Measurable fun p : Ω × M ↦ φ t p.1 p.2) ∧
        (∀ ω x, φ 0 ω x = x) ∧
        (∀ t s ω x, φ (t + s) ω x = φ t (θ^[s] ω) (φ s ω x))) :=
  rfl

/-- Definitional characterization of `Dynamics.IsRandomCocycle`. -/
@[simp, grind =]
lemma isRandomCocycle_iff {θ : Ω → Ω} {φ : ℕ → Ω → M → M} :
    IsRandomCocycle θ φ ↔
      (∀ t : ℕ, Measurable fun p : Ω × M ↦ φ t p.1 p.2) ∧
        (∀ ω x, φ 0 ω x = x) ∧
        (∀ t s ω x, φ (t + s) ω x = φ t (θ^[s] ω) (φ s ω x)) :=
  Iff.rfl

/-- Joint measurability of $(ω, x) \mapsto \varphi(t, ω, x)$ for a random cocycle. -/
lemma IsRandomCocycle.measurable {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsRandomCocycle θ φ) (t : ℕ) :
    Measurable fun p : Ω × M ↦ φ t p.1 p.2 :=
  h.1 t

/-- Identity law $\varphi(0, \omega, x) = x$ for a random cocycle. -/
lemma IsRandomCocycle.apply_zero {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsRandomCocycle θ φ) (ω : Ω) (x : M) :
    φ 0 ω x = x :=
  h.2.1 ω x

/-- Cocycle composition law
$\varphi(t + s, \omega, x) = \varphi(t, \theta^s \omega, \varphi(s, \omega, x))$. -/
lemma IsRandomCocycle.apply_add {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsRandomCocycle θ φ) (t s : ℕ) (ω : Ω) (x : M) :
    φ (t + s) ω x = φ t (θ^[s] ω) (φ s ω x) :=
  h.2.2 t s ω x

/-- One-step recursion
$\varphi(t + 1, \omega, x) = \varphi(1, \theta^t \omega, \varphi(t, \omega, x))$ for a random
cocycle. -/
lemma IsRandomCocycle.apply_succ {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsRandomCocycle θ φ) (t : ℕ) (ω : Ω) (x : M) :
    φ (t + 1) ω x = φ 1 (θ^[t] ω) (φ t ω x) := by
  simpa [Nat.add_comm] using h.apply_add 1 t ω x

/-- Forward-shift decomposition
$\varphi(t + 1, \omega, x) = \varphi(t, \theta \omega, \varphi(1, \omega, x))$ for a random
cocycle. -/
lemma IsRandomCocycle.apply_succ_left {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsRandomCocycle θ φ) (t : ℕ) (ω : Ω) (x : M) :
    φ (t + 1) ω x = φ t (θ ω) (φ 1 ω x) := by
  simpa using h.apply_add t 1 ω x

/-- For a fixed point $x \in M$, $\omega \mapsto \varphi(t, \omega, x)$ is measurable. -/
lemma IsRandomCocycle.measurable_eval {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsRandomCocycle θ φ) (t : ℕ) (x : M) :
    Measurable fun ω ↦ φ t ω x :=
  (h.measurable t).comp (measurable_id.prodMk measurable_const)

/-- Iterate of the skew-product map: for a random cocycle $\varphi$, the $t$-th iterate of
$(\omega, x) \mapsto (\theta \omega, \varphi(1, \omega, x))$ equals
$(\omega, x) \mapsto (\theta^t \omega, \varphi(t, \omega, x))$. -/
lemma skewProd_iterate_eq {θ : Ω → Ω} {φ : ℕ → Ω → M → M} (h : IsRandomCocycle θ φ) (t : ℕ) :
    (fun p : Ω × M ↦ (θ p.1, φ 1 p.1 p.2))^[t] = fun p : Ω × M ↦ (θ^[t] p.1, φ t p.1 p.2) := by
  induction t with
  | zero =>
    ext ⟨ω, x⟩ <;> simp [h.apply_zero]
  | succ t ih =>
    ext ⟨ω, x⟩
    · simp only [Function.iterate_succ_apply', ih]
    · simp only [Function.iterate_succ_apply', ih]
      exact (h.apply_succ t ω x).symm

end CocycleDefinitions

section StepMapDefinitions

variable {Ω M : Type*} [TopologicalSpace M]

/-- The bundled one-step continuous map
$\omega \mapsto \varphi(1, \theta^t \omega, \cdot) \in C(M, M)$ at time $t \in \mathbb{N}$
associated with a family of continuous one-step maps. -/
def rdsStepMap (θ : Ω → Ω) (φ : ℕ → Ω → M → M)
    (hcont : ∀ ω, Continuous (φ 1 ω)) (t : ℕ) (ω : Ω) : C(M, M) :=
  ⟨φ 1 (θ^[t] ω), hcont (θ^[t] ω)⟩

/-- Explicit equational unfolding of `Dynamics.rdsStepMap`. -/
lemma rdsStepMap_def (θ : Ω → Ω) (φ : ℕ → Ω → M → M)
    (hcont : ∀ ω, Continuous (φ 1 ω)) (t : ℕ) (ω : Ω) :
    rdsStepMap θ φ hcont t ω = ⟨φ 1 (θ^[t] ω), hcont (θ^[t] ω)⟩ :=
  rfl

/-- Evaluation of `Dynamics.rdsStepMap` at a point $x \in M$. -/
@[simp, grind =]
lemma rdsStepMap_apply (θ : Ω → Ω) (φ : ℕ → Ω → M → M)
    (hcont : ∀ ω, Continuous (φ 1 ω)) (t : ℕ) (ω : Ω) (x : M) :
    rdsStepMap θ φ hcont t ω x = φ 1 (θ^[t] ω) x :=
  rfl

end StepMapDefinitions

section IIDContinuousRDS

variable {Ω M : Type*} [MeasurableSpace Ω] [MetricSpace M] [MeasurableSpace M]

/-- Measurability of the bundled one-step continuous map
$\omega \mapsto \varphi(1, \theta^t \omega, \cdot)$ into $C(M, M)$ equipped with the Borel
$\sigma$-algebra of the compact-open topology on a compact metric Borel space $M$. -/
lemma measurable_rdsStepMap [CompactSpace M] [BorelSpace M] {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (hθ : Measurable θ) (hmeas : Measurable fun p : Ω × M ↦ φ 1 p.1 p.2)
    (hcont : ∀ ω, Continuous (φ 1 ω)) (t : ℕ) :
    Measurable (rdsStepMap θ φ hcont t) := by
  rw [ContinuousMap.measurable_iff_eval]
  intro x
  have h1 : Measurable fun ω ↦ φ 1 ω x :=
    hmeas.comp (measurable_id.prodMk measurable_const)
  exact h1.comp (hθ.iterate t)

/-- An i.i.d. continuous random dynamical system over $(\Omega, P, \theta)$ on a metric Borel space
$M$ consists of a measure-preserving base map $\theta$, a random cocycle $\varphi$ whose one-step
maps $\varphi(1, \omega, \cdot)$ are continuous, and mutual independence of the sequence of
one-step continuous maps $t \mapsto \varphi(1, \theta^t \omega, \cdot)$ under $P$. -/
def IsIIDContinuousRDS (P : Measure Ω) (θ : Ω → Ω) (φ : ℕ → Ω → M → M) : Prop :=
  MeasurePreserving θ P P ∧
    IsRandomCocycle θ φ ∧
    ∃ hcont : ∀ ω, Continuous (φ 1 ω), iIndepFun (rdsStepMap θ φ hcont) P

/-- Explicit equational unfolding of `Dynamics.IsIIDContinuousRDS`. -/
lemma isIIDContinuousRDS_def (P : Measure Ω) (θ : Ω → Ω) (φ : ℕ → Ω → M → M) :
    IsIIDContinuousRDS P θ φ =
      (MeasurePreserving θ P P ∧
        IsRandomCocycle θ φ ∧
        ∃ hcont : ∀ ω, Continuous (φ 1 ω), iIndepFun (rdsStepMap θ φ hcont) P) :=
  rfl

/-- Definitional characterization of `Dynamics.IsIIDContinuousRDS`. -/
@[simp, grind =]
lemma isIIDContinuousRDS_iff {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M} :
    IsIIDContinuousRDS P θ φ ↔
      MeasurePreserving θ P P ∧
        IsRandomCocycle θ φ ∧
        ∃ hcont : ∀ ω, Continuous (φ 1 ω), iIndepFun (rdsStepMap θ φ hcont) P :=
  Iff.rfl

/-- The base transformation of an i.i.d. continuous RDS preserves $P$. -/
lemma IsIIDContinuousRDS.measurePreserving {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsIIDContinuousRDS P θ φ) : MeasurePreserving θ P P :=
  h.1

/-- Every i.i.d. continuous RDS is a random cocycle. -/
lemma IsIIDContinuousRDS.isRandomCocycle {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsIIDContinuousRDS P θ φ) : IsRandomCocycle θ φ :=
  h.2.1

/-- One-step maps of an i.i.d. continuous RDS are continuous for every $\omega \in \Omega$. -/
lemma IsIIDContinuousRDS.continuous_one {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsIIDContinuousRDS P θ φ) (ω : Ω) : Continuous (φ 1 ω) :=
  h.2.2.choose ω

/-- Mutual independence of the sequence of one-step continuous maps of an i.i.d. continuous RDS. -/
lemma IsIIDContinuousRDS.iIndepFun_stepMap {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsIIDContinuousRDS P θ φ) :
    iIndepFun (rdsStepMap θ φ h.continuous_one) P :=
  h.2.2.choose_spec

/-- Every iterate $x \mapsto \varphi(t, \omega, x)$ of an i.i.d. continuous RDS is continuous. -/
lemma IsIIDContinuousRDS.continuous {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsIIDContinuousRDS P θ φ) (t : ℕ) (ω : Ω) : Continuous (φ t ω) := by
  induction t with
  | zero =>
    have heq : φ 0 ω = id := funext (h.isRandomCocycle.apply_zero ω)
    rw [heq]
    exact continuous_id
  | succ t ih =>
    have heq : φ (t + 1) ω = φ 1 (θ^[t] ω) ∘ φ t ω :=
      funext (h.isRandomCocycle.apply_succ t ω)
    rw [heq]
    exact (h.continuous_one (θ^[t] ω)).comp ih

/-- Identical distribution of the one-step continuous maps
$t \mapsto \varphi(1, \theta^t \omega, \cdot)$ under $P$, following from measure preservation of
$\theta$. -/
lemma IsIIDContinuousRDS.map_rdsStepMap [CompactSpace M] [BorelSpace M]
    {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    (h : IsIIDContinuousRDS P θ φ) (t : ℕ) :
    P.map (rdsStepMap θ φ h.continuous_one t) = P.map (rdsStepMap θ φ h.continuous_one 0) := by
  have hcomp : rdsStepMap θ φ h.continuous_one t =
      rdsStepMap θ φ h.continuous_one 0 ∘ θ^[t] := by
    ext ω x
    simp [rdsStepMap_apply]
  have hm0 : Measurable (rdsStepMap θ φ h.continuous_one 0) :=
    measurable_rdsStepMap h.measurePreserving.measurable (h.isRandomCocycle.measurable 1)
      h.continuous_one 0
  rw [hcomp, ← Measure.map_map hm0 (h.measurePreserving.measurable.iterate t),
    (h.measurePreserving.iterate t).map_eq]

/-- A uniformly contracting i.i.d. random dynamical system with contraction rate $r \in [0, 1)$ is
an i.i.d. continuous RDS whose one-step maps satisfy
$d(\varphi(1, \omega, x), \varphi(1, \omega, y)) \le r \, d(x, y)$ uniformly in $\omega, x, y$. -/
def IsUniformContractionRDS (P : Measure Ω) (θ : Ω → Ω) (φ : ℕ → Ω → M → M) (r : ℝ) : Prop :=
  IsIIDContinuousRDS P θ φ ∧
    0 ≤ r ∧ r < 1 ∧
    ∀ ω x y, dist (φ 1 ω x) (φ 1 ω y) ≤ r * dist x y

/-- Explicit equational unfolding of `Dynamics.IsUniformContractionRDS`. -/
lemma isUniformContractionRDS_def (P : Measure Ω) (θ : Ω → Ω) (φ : ℕ → Ω → M → M) (r : ℝ) :
    IsUniformContractionRDS P θ φ r =
      (IsIIDContinuousRDS P θ φ ∧
        0 ≤ r ∧ r < 1 ∧
        ∀ ω x y, dist (φ 1 ω x) (φ 1 ω y) ≤ r * dist x y) :=
  rfl

/-- Definitional characterization of `Dynamics.IsUniformContractionRDS`. -/
@[simp, grind =]
lemma isUniformContractionRDS_iff {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M} {r : ℝ} :
    IsUniformContractionRDS P θ φ r ↔
      IsIIDContinuousRDS P θ φ ∧
        0 ≤ r ∧ r < 1 ∧
        ∀ ω x y, dist (φ 1 ω x) (φ 1 ω y) ≤ r * dist x y :=
  Iff.rfl

/-- Underlying i.i.d. continuous RDS property of a uniform contraction RDS. -/
lemma IsUniformContractionRDS.isIIDContinuousRDS {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    {r : ℝ} (h : IsUniformContractionRDS P θ φ r) : IsIIDContinuousRDS P θ φ :=
  h.1

/-- Nonnegativity of the contraction rate $r \ge 0$. -/
lemma IsUniformContractionRDS.rate_nonneg {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    {r : ℝ} (h : IsUniformContractionRDS P θ φ r) : 0 ≤ r :=
  h.2.1

/-- Strict sub-unity of the contraction rate $r < 1$. -/
lemma IsUniformContractionRDS.rate_lt_one {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    {r : ℝ} (h : IsUniformContractionRDS P θ φ r) : r < 1 :=
  h.2.2.1

/-- One-step contraction inequality
$d(\varphi(1, \omega, x), \varphi(1, \omega, y)) \le r \, d(x, y)$. -/
lemma IsUniformContractionRDS.dist_one_le {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    {r : ℝ} (h : IsUniformContractionRDS P θ φ r) (ω : Ω) (x y : M) :
    dist (φ 1 ω x) (φ 1 ω y) ≤ r * dist x y :=
  h.2.2.2 ω x y

/-- Exponential contraction along $t$-step iterates:
$d(\varphi(t, \omega, x), \varphi(t, \omega, y)) \le r^t \, d(x, y)$ for all $t \in \mathbb{N}$,
$\omega \in \Omega$, and $x, y \in M$. -/
theorem IsUniformContractionRDS.dist_le {P : Measure Ω} {θ : Ω → Ω} {φ : ℕ → Ω → M → M}
    {r : ℝ} (h : IsUniformContractionRDS P θ φ r) (t : ℕ) (ω : Ω) (x y : M) :
    dist (φ t ω x) (φ t ω y) ≤ r ^ t * dist x y := by
  induction t with
  | zero =>
    simp [h.isIIDContinuousRDS.isRandomCocycle.apply_zero]
  | succ t ih =>
    rw [h.isIIDContinuousRDS.isRandomCocycle.apply_succ t ω x,
      h.isIIDContinuousRDS.isRandomCocycle.apply_succ t ω y, pow_succ', mul_assoc]
    exact (h.dist_one_le (θ^[t] ω) (φ t ω x) (φ t ω y)).trans
      (mul_le_mul_of_nonneg_left ih h.rate_nonneg)

end IIDContinuousRDS

/-! ### 2. Induced Transition Kernel, Weak Feller Continuity, and Skew-Product Invariance -/

section TransitionKernelCore

variable {Ω M : Type*} [MeasurableSpace Ω] [MeasurableSpace M]

/-- The one-step transition kernel $K(x, \cdot) = (\omega \mapsto \varphi(1, \omega, x))_* P$
induced by a random dynamical system $\varphi$ over a probability space $(\Omega, P)$. -/
noncomputable def rdsTransitionKernel (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : ℕ → Ω → M → M) (hmeas : Measurable fun p : Ω × M ↦ φ 1 p.1 p.2) :
    Kernel M M where
  toFun x := P.map (fun ω ↦ φ 1 ω x)
  measurable' := by
    refine Measure.measurable_of_measurable_coe _ fun s hs ↦ ?_
    have h1 : ∀ x : M, P.map (fun ω ↦ φ 1 ω x) s =
        ∫⁻ ω, s.indicator 1 (φ 1 ω x) ∂P := by
      intro x
      have hx : Measurable fun ω ↦ φ 1 ω x :=
        hmeas.comp (measurable_id.prodMk measurable_const)
      rw [Measure.map_apply hx hs, ← lintegral_indicator_one (hx hs)]
      rfl
    simp_rw [h1]
    have hind : Measurable fun p : M × Ω ↦ s.indicator (1 : M → ℝ≥0∞) (φ 1 p.2 p.1) :=
      (measurable_const.indicator hs).comp (hmeas.comp measurable_swap)
    exact hind.lintegral_prod_right'

/-- Explicit equational unfolding of `Dynamics.rdsTransitionKernel`. -/
lemma rdsTransitionKernel_def (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : ℕ → Ω → M → M) (hmeas : Measurable fun p : Ω × M ↦ φ 1 p.1 p.2) (x : M) :
    rdsTransitionKernel P φ hmeas x = P.map (fun ω ↦ φ 1 ω x) :=
  rfl

/-- Evaluation of `Dynamics.rdsTransitionKernel` at a state $x \in M$. -/
@[simp, grind =]
lemma rdsTransitionKernel_apply (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : ℕ → Ω → M → M) (hmeas : Measurable fun p : Ω × M ↦ φ 1 p.1 p.2) (x : M) :
    rdsTransitionKernel P φ hmeas x = P.map (fun ω ↦ φ 1 ω x) :=
  rfl

/-- The induced transition kernel of a random dynamical system over a probability space is a
Markov kernel. -/
instance instIsMarkovKernelRdsTransitionKernel (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : ℕ → Ω → M → M) (hmeas : Measurable fun p : Ω × M ↦ φ 1 p.1 p.2) :
    IsMarkovKernel (rdsTransitionKernel P φ hmeas) where
  isProbabilityMeasure x := by
    rw [rdsTransitionKernel_apply]
    infer_instance

/-- Identification of `(rdsTransitionKernel P φ hmeas) ∘ₘ μ` with the pushforward of `P.prod μ`
under `(ω, x) ↦ φ 1 ω x`. -/
theorem comp_rdsTransitionKernel_eq_map_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → M → M} (hmeas : Measurable fun p : Ω × M ↦ φ 1 p.1 p.2)
    (μ : Measure M) [IsFiniteMeasure μ] :
    (rdsTransitionKernel P φ hmeas) ∘ₘ μ = (P.prod μ).map (fun p : Ω × M ↦ φ 1 p.1 p.2) := by
  ext s hs
  rw [Measure.bind_apply hs (Kernel.aemeasurable _), Measure.map_apply hmeas hs]
  have hprod : (P.prod μ) ((fun p : Ω × M ↦ φ 1 p.1 p.2) ⁻¹' s) =
      ∫⁻ x, ∫⁻ ω, ((fun p : Ω × M ↦ φ 1 p.1 p.2) ⁻¹' s).indicator 1 (ω, x) ∂P ∂μ := by
    rw [Measure.prod_apply_symm (hmeas hs)]
    refine lintegral_congr fun x ↦ ?_
    rw [← lintegral_indicator_one (measurable_prodMk_right (hmeas hs))]
    rfl
  rw [hprod]
  refine lintegral_congr fun x ↦ ?_
  have hx : Measurable fun ω ↦ φ 1 ω x := hmeas.comp (measurable_id.prodMk measurable_const)
  rw [rdsTransitionKernel_apply, Measure.map_apply hx hs, ← lintegral_indicator_one (hx hs)]
  rfl

end TransitionKernelCore

section TransitionKernelWeakFeller

variable {Ω M : Type*} [MeasurableSpace Ω] [MetricSpace M] [CompactSpace M]
  [MeasurableSpace M] [BorelSpace M]

omit [CompactSpace M] in
/-- Evaluation of the Bochner integral of a continuous function against `rdsTransitionKernel`. -/
lemma integral_rdsTransitionKernel {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → M → M} (hmeas : Measurable fun p : Ω × M ↦ φ 1 p.1 p.2)
    (g : M → ℝ) (hg : Continuous g) (x : M) :
    ∫ y, g y ∂(rdsTransitionKernel P φ hmeas x) = ∫ ω, g (φ 1 ω x) ∂P := by
  rw [rdsTransitionKernel_apply]
  have hx : Measurable fun ω ↦ φ 1 ω x :=
    hmeas.comp (measurable_id.prodMk measurable_const)
  exact integral_map hx.aemeasurable hg.aestronglyMeasurable

omit [CompactSpace M] in
/-- The induced transition kernel of a random dynamical system with continuous one-step maps is
weakly Feller (`ProbabilityTheory.IsWeakFellerKernel`). -/
theorem isWeakFellerKernel_rdsTransitionKernel {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → M → M} (hmeas : Measurable fun p : Ω × M ↦ φ 1 p.1 p.2)
    (hcont : ∀ ω, Continuous (φ 1 ω)) :
    IsWeakFellerKernel (rdsTransitionKernel P φ hmeas) := by
  rw [isWeakFellerKernel_iff_forall_continuous]
  intro f
  have heq : (fun x : M ↦ ∫ y, f y ∂(rdsTransitionKernel P φ hmeas x)) =
      fun x : M ↦ ∫ ω, f (φ 1 ω x) ∂P :=
    funext fun x ↦ integral_rdsTransitionKernel hmeas f f.continuous x
  rw [heq]
  refine continuous_of_dominated
    (F := fun x ω ↦ f (φ 1 ω x)) (bound := fun _ ↦ ‖f‖) ?_ ?_ (integrable_const _) ?_
  · intro x
    have hx : Measurable fun ω ↦ φ 1 ω x :=
      hmeas.comp (measurable_id.prodMk measurable_const)
    exact (f.continuous.measurable.comp hx).aestronglyMeasurable
  · intro x
    exact Filter.Eventually.of_forall fun ω ↦ f.norm_coe_le_norm (φ 1 ω x)
  · exact Filter.Eventually.of_forall fun ω ↦ f.continuous.comp (hcont ω)

omit [CompactSpace M] in
/-- Duality between the action of `rdsTransitionKernel` on finite measures and on bounded
continuous functions:
$\int_M g \, d(K \circ_m \mu) = \int_M \left(\int_M g(y) \, K(x, dy)\right) d\mu(x)$. -/
theorem integral_comp_rdsTransitionKernel {P : Measure Ω} [IsProbabilityMeasure P]
    {φ : ℕ → Ω → M → M} (hmeas : Measurable fun p : Ω × M ↦ φ 1 p.1 p.2)
    (μ : Measure M) [IsFiniteMeasure μ] (g : BoundedContinuousFunction M ℝ) :
    ∫ y, g y ∂((rdsTransitionKernel P φ hmeas) ∘ₘ μ) =
      ∫ x, ∫ y, g y ∂(rdsTransitionKernel P φ hmeas x) ∂μ := by
  rw [Measure.comp_eq_comp_const_apply]
  have hint : Integrable g ((rdsTransitionKernel P φ hmeas ∘ₖ Kernel.const Unit μ) ()) := by
    rw [← Measure.comp_eq_comp_const_apply]
    exact g.integrable _
  simpa [Kernel.const_apply] using Kernel.integral_comp hint

omit [CompactSpace M] in
/-- Characterization of stationarity (`Kernel.Invariant`) of a finite Borel measure $\mu$ for
`rdsTransitionKernel` via testing against all bounded continuous functions. -/
theorem invariant_rdsTransitionKernel_iff_forall_integral_eq {P : Measure Ω}
    [IsProbabilityMeasure P] {φ : ℕ → Ω → M → M}
    (hmeas : Measurable fun p : Ω × M ↦ φ 1 p.1 p.2)
    {μ : Measure M} [IsFiniteMeasure μ] :
    (rdsTransitionKernel P φ hmeas).Invariant μ ↔
      ∀ g : BoundedContinuousFunction M ℝ,
        ∫ x, ∫ y, g y ∂(rdsTransitionKernel P φ hmeas x) ∂μ = ∫ x, g x ∂μ := by
  constructor
  · intro hinv g
    rw [← integral_comp_rdsTransitionKernel hmeas μ g, hinv.def]
  · intro h
    change (rdsTransitionKernel P φ hmeas) ∘ₘ μ = μ
    refine ext_of_forall_integral_eq_of_IsFiniteMeasure fun g ↦ ?_
    rw [integral_comp_rdsTransitionKernel hmeas μ g, h g]

/-- Helper: independence of `rdsStepMap θ φ hcont t` from the $t$-step state
`p ↦ φ t p.1 p.2` under `P.prod m`. -/
private lemma indepFun_stepMap_rds_prod {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M} (h : IsIIDContinuousRDS P θ φ)
    (m : Measure M) [IsProbabilityMeasure m] (t : ℕ) :
    IndepFun (fun p : Ω × M ↦ rdsStepMap θ φ h.continuous_one t p.1)
      (fun p : Ω × M ↦ φ t p.1 p.2) (P.prod m) := by
  have hm_step : ∀ k : ℕ, Measurable (rdsStepMap θ φ h.continuous_one k) :=
    fun k ↦ measurable_rdsStepMap h.measurePreserving.measurable
      (h.isRandomCocycle.measurable 1) h.continuous_one k
  -- Express `φ t ω x` as a measurable function of `((rdsStepMap k ω)_{k < t}, x)`.
  let evalIter : ∀ n : ℕ, (Finset.range n → C(M, M)) × M → M :=
    fun n ↦ Nat.recOn n (fun q ↦ q.2) fun k rec q ↦
      q.1 ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩
        (rec (fun i ↦ q.1 ⟨i.1, Finset.mem_range.mpr
          (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩, q.2))
  have heval_meas : ∀ n : ℕ, Measurable (evalIter n) := by
    intro n
    induction n with
    | zero => exact measurable_snd
    | succ k ih =>
      have h1 : Measurable fun q : (Finset.range (k + 1) → C(M, M)) × M ↦
          q.1 ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k)⟩ :=
        (measurable_pi_apply _).comp measurable_fst
      have h2 : Measurable fun q : (Finset.range (k + 1) → C(M, M)) × M ↦
          ((fun i : Finset.range k ↦ q.1 ⟨i.1, Finset.mem_range.mpr
            (Nat.lt_succ_of_lt (Finset.mem_range.mp i.2))⟩), q.2) :=
        (Measurable.of_eval fun i ↦ (measurable_pi_apply _).comp measurable_fst).prodMk
          measurable_snd
      exact continuous_eval.measurable.comp (h1.prodMk (ih.comp h2))
  have heval_eq : ∀ n ω x,
      evalIter n (fun i : Finset.range n ↦ rdsStepMap θ φ h.continuous_one i.1 ω, x) = φ n ω x := by
    intro n
    induction n with
    | zero =>
      intro ω x
      exact (h.isRandomCocycle.apply_zero ω x).symm
    | succ k ih =>
      intro ω x
      change rdsStepMap θ φ h.continuous_one k ω
        (evalIter k (fun i : Finset.range k ↦ rdsStepMap θ φ h.continuous_one i.1 ω, x)) =
        φ (k + 1) ω x
      rw [ih ω x, rdsStepMap_apply, ← h.isRandomCocycle.apply_succ k ω x]
  have hdisj : Disjoint ({t} : Finset ℕ) (Finset.range t) := by simp
  have hind_finset : IndepFun
      (fun ω (i : ({t} : Finset ℕ)) ↦ rdsStepMap θ φ h.continuous_one i.1 ω)
      (fun ω (i : Finset.range t) ↦ rdsStepMap θ φ h.continuous_one i.1 ω) P :=
    h.iIndepFun_stepMap.indepFun_finset {t} (Finset.range t) hdisj hm_step
  have hind_ω : IndepFun (rdsStepMap θ φ h.continuous_one t)
      (fun ω (i : Finset.range t) ↦ rdsStepMap θ φ h.continuous_one i.1 ω) P := by
    have hev : Measurable
        (fun g : ({t} : Finset ℕ) → C(M, M) ↦ g ⟨t, Finset.mem_singleton_self t⟩) :=
      measurable_pi_apply _
    exact hind_finset.comp hev measurable_id
  have hm_hist : Measurable fun ω (i : Finset.range t) ↦ rdsStepMap θ φ h.continuous_one i.1 ω :=
    Measurable.of_eval fun i ↦ hm_step i.1
  have hind_prod : IndepFun (fun p : Ω × M ↦ rdsStepMap θ φ h.continuous_one t p.1)
      (fun p : Ω × M ↦ ((fun i : Finset.range t ↦ rdsStepMap θ φ h.continuous_one i.1 p.1), p.2))
      (P.prod m) := by
    have hmf1 : Measurable fun p : Ω × M ↦ rdsStepMap θ φ h.continuous_one t p.1 :=
      (hm_step t).comp measurable_fst
    have hmf2 : Measurable fun p : Ω × M ↦
        ((fun i : Finset.range t ↦ rdsStepMap θ φ h.continuous_one i.1 p.1), p.2) :=
      (hm_hist.comp measurable_fst).prodMk measurable_snd
    rw [indepFun_iff_map_prod_eq_prod_map_map hmf1.aemeasurable hmf2.aemeasurable]
    have h1 : (P.prod m).map (fun p : Ω × M ↦
        (rdsStepMap θ φ h.continuous_one t p.1,
          ((fun i : Finset.range t ↦ rdsStepMap θ φ h.continuous_one i.1 p.1), p.2))) =
        ((P.map (fun ω ↦ (rdsStepMap θ φ h.continuous_one t ω,
          fun i : Finset.range t ↦ rdsStepMap θ φ h.continuous_one i.1 ω))).prod m).map
          (fun q ↦ (q.1.1, (q.1.2, q.2))) := by
      have hmp : (P.prod m).map (Prod.map
          (fun ω ↦ (rdsStepMap θ φ h.continuous_one t ω,
            fun i : Finset.range t ↦ rdsStepMap θ φ h.continuous_one i.1 ω)) id) =
          (P.map (fun ω ↦ (rdsStepMap θ φ h.continuous_one t ω,
            fun i : Finset.range t ↦ rdsStepMap θ φ h.continuous_one i.1 ω))).prod (m.map id) :=
        (Measure.map_prod_map P m ((hm_step t).prodMk hm_hist) measurable_id).symm
      rw [Measure.map_id] at hmp
      rw [← hmp, Measure.map_map (by fun_prop) (((hm_step t).prodMk hm_hist).prodMap measurable_id)]
      rfl
    have h2 : (P.prod m).map (fun p : Ω × M ↦ rdsStepMap θ φ h.continuous_one t p.1) =
        P.map (rdsStepMap θ φ h.continuous_one t) := by
      have : (fun p : Ω × M ↦ rdsStepMap θ φ h.continuous_one t p.1) =
          rdsStepMap θ φ h.continuous_one t ∘ Prod.fst := rfl
      rw [this, ← Measure.map_map (hm_step t) measurable_fst, Measure.map_fst_prod, measure_univ,
        one_smul]
    have h3 : (P.prod m).map (fun p : Ω × M ↦
        ((fun i : Finset.range t ↦ rdsStepMap θ φ h.continuous_one i.1 p.1), p.2)) =
        (P.map (fun ω (i : Finset.range t) ↦ rdsStepMap θ φ h.continuous_one i.1 ω)).prod m := by
      have heq : (fun p : Ω × M ↦
          ((fun i : Finset.range t ↦ rdsStepMap θ φ h.continuous_one i.1 p.1), p.2)) =
          Prod.map (fun ω (i : Finset.range t) ↦ rdsStepMap θ φ h.continuous_one i.1 ω) id := rfl
      rw [heq, ← Measure.map_prod_map P m hm_hist measurable_id, Measure.map_id]
    rw [h1, h2, h3,
      hind_ω.map_prod_eq_prod_map_map (hm_step t).aemeasurable hm_hist.aemeasurable]
    exact Measure.prodAssoc_prod
  have hcomp : (fun p : Ω × M ↦ φ t p.1 p.2) =
      evalIter t ∘ fun p : Ω × M ↦
        ((fun i : Finset.range t ↦ rdsStepMap θ φ h.continuous_one i.1 p.1), p.2) := by
    ext ⟨ω, x⟩
    exact (heval_eq t ω x).symm
  rw [hcomp]
  exact hind_prod.comp measurable_id (heval_meas t)

/-- **Marginal stationarity**: if $m$ is a stationary probability measure for the transition kernel
of an i.i.d. continuous RDS $\varphi$, then the pushforward of $P \otimes m$ under
$(\omega, x) \mapsto \varphi(t, \omega, x)$ equals $m$ for every $t \in \mathbb{N}$. -/
theorem map_rds_eq_of_invariant {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M} (h : IsIIDContinuousRDS P θ φ)
    {m : Measure M} [IsProbabilityMeasure m]
    (hinv : (rdsTransitionKernel P φ (h.isRandomCocycle.measurable 1)).Invariant m) (t : ℕ) :
    (P.prod m).map (fun p : Ω × M ↦ φ t p.1 p.2) = m := by
  induction t with
  | zero =>
    have h0 : (fun p : Ω × M ↦ φ 0 p.1 p.2) = Prod.snd := by
      ext ⟨ω, x⟩
      exact h.isRandomCocycle.apply_zero ω x
    rw [h0, Measure.map_snd_prod, measure_univ, one_smul]
  | succ t ih =>
    have hsucc : (fun p : Ω × M ↦ φ (t + 1) p.1 p.2) =
        (fun q : C(M, M) × M ↦ q.1 q.2) ∘
          (fun p : Ω × M ↦ (rdsStepMap θ φ h.continuous_one t p.1, φ t p.1 p.2)) := by
      ext ⟨ω, x⟩
      exact h.isRandomCocycle.apply_succ t ω x
    have hm_step_t : Measurable fun p : Ω × M ↦ rdsStepMap θ φ h.continuous_one t p.1 :=
      (measurable_rdsStepMap h.measurePreserving.measurable (h.isRandomCocycle.measurable 1)
        h.continuous_one t).comp measurable_fst
    have hm_φt : Measurable fun p : Ω × M ↦ φ t p.1 p.2 := h.isRandomCocycle.measurable t
    have hind := indepFun_stepMap_rds_prod h m t
    have hmap_step : (P.prod m).map (fun p : Ω × M ↦ rdsStepMap θ φ h.continuous_one t p.1) =
        P.map (rdsStepMap θ φ h.continuous_one 0) := by
      have : (fun p : Ω × M ↦ rdsStepMap θ φ h.continuous_one t p.1) =
          rdsStepMap θ φ h.continuous_one t ∘ Prod.fst := rfl
      rw [this, ← Measure.map_map
        (measurable_rdsStepMap h.measurePreserving.measurable (h.isRandomCocycle.measurable 1)
          h.continuous_one t) measurable_fst,
        Measure.map_fst_prod, measure_univ, one_smul, h.map_rdsStepMap t]
    rw [hsucc, ← Measure.map_map continuous_eval.measurable (hm_step_t.prodMk hm_φt),
      hind.map_prod_eq_prod_map_map hm_step_t.aemeasurable hm_φt.aemeasurable, hmap_step, ih]
    have hm0 : Measurable (rdsStepMap θ φ h.continuous_one 0) :=
      measurable_rdsStepMap h.measurePreserving.measurable (h.isRandomCocycle.measurable 1)
        h.continuous_one 0
    have hprod_map : (P.map (rdsStepMap θ φ h.continuous_one 0)).prod m =
        (P.prod m).map (Prod.map (rdsStepMap θ φ h.continuous_one 0) id) := by
      simpa [Measure.map_id] using Measure.map_prod_map P m hm0 measurable_id
    rw [hprod_map, Measure.map_map continuous_eval.measurable (hm0.prodMap measurable_id)]
    have heval0 : (fun q : C(M, M) × M ↦ q.1 q.2) ∘
        Prod.map (rdsStepMap θ φ h.continuous_one 0) id =
        fun p : Ω × M ↦ φ 1 p.1 p.2 := by
      ext ⟨ω, x⟩
      simp [rdsStepMap_apply]
    rw [heval0, ← comp_rdsTransitionKernel_eq_map_prod (h.isRandomCocycle.measurable 1) m]
    exact hinv.def

/-- **Skew-product invariance**: if $m$ is a stationary probability measure for an i.i.d. continuous
RDS and $\theta$ is independent of the time-0 one-step map
$\omega \mapsto \varphi(1, \omega, \cdot)$ under $P$ (as holds for any one-sided Bernoulli shift),
then the skew-product map $(\omega, x) \mapsto (\theta \omega, \varphi(1, \omega, x))$ preserves
$P \otimes m$. -/
theorem measurePreserving_skewProd_of_invariant {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M} (h : IsIIDContinuousRDS P θ φ)
    {m : Measure M} [IsProbabilityMeasure m]
    (hinv : (rdsTransitionKernel P φ (h.isRandomCocycle.measurable 1)).Invariant m)
    (hind : IndepFun θ (rdsStepMap θ φ h.continuous_one 0) P) :
    MeasurePreserving (fun p : Ω × M ↦ (θ p.1, φ 1 p.1 p.2)) (P.prod m) (P.prod m) := by
  have hm_skew : Measurable fun p : Ω × M ↦ (θ p.1, φ 1 p.1 p.2) :=
    (h.measurePreserving.measurable.comp measurable_fst).prodMk (h.isRandomCocycle.measurable 1)
  refine ⟨hm_skew, ?_⟩
  have hm0 : Measurable (rdsStepMap θ φ h.continuous_one 0) :=
    measurable_rdsStepMap h.measurePreserving.measurable (h.isRandomCocycle.measurable 1)
      h.continuous_one 0
  have hfactor : (fun p : Ω × M ↦ (θ p.1, φ 1 p.1 p.2)) =
      (fun q : (Ω × C(M, M)) × M ↦ (q.1.1, q.1.2 q.2)) ∘
        Prod.map (fun ω ↦ (θ ω, rdsStepMap θ φ h.continuous_one 0 ω)) id := by
    ext ⟨ω, x⟩
    · rfl
    · simp [rdsStepMap_apply]
  have hm_g : Measurable fun q : (Ω × C(M, M)) × M ↦ (q.1.1, q.1.2 q.2) :=
    (measurable_fst.comp measurable_fst).prodMk
      (continuous_eval.measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd))
  have hmp_prod : (P.prod m).map
      (Prod.map (fun ω ↦ (θ ω, rdsStepMap θ φ h.continuous_one 0 ω)) id) =
      (P.map (fun ω ↦ (θ ω, rdsStepMap θ φ h.continuous_one 0 ω))).prod m := by
    simpa [Measure.map_id] using
      (Measure.map_prod_map P m (h.measurePreserving.measurable.prodMk hm0) measurable_id).symm
  rw [hfactor, ← Measure.map_map hm_g
    ((h.measurePreserving.measurable.prodMk hm0).prodMap measurable_id), hmp_prod,
    hind.map_prod_eq_prod_map_map h.measurePreserving.measurable.aemeasurable hm0.aemeasurable,
    h.measurePreserving.map_eq]
  have hassoc : ((P.prod (P.map (rdsStepMap θ φ h.continuous_one 0))).prod m).map
      (fun q : (Ω × C(M, M)) × M ↦ (q.1.1, q.1.2 q.2)) =
      (P.prod ((P.map (rdsStepMap θ φ h.continuous_one 0)).prod m)).map
        (Prod.map id (fun r : C(M, M) × M ↦ r.1 r.2)) := by
    rw [← Measure.prodAssoc_prod,
      Measure.map_map (measurable_id.prodMap continuous_eval.measurable)
        MeasurableEquiv.prodAssoc.measurable]
    rfl
  rw [hassoc, ← Measure.map_prod_map P ((P.map (rdsStepMap θ φ h.continuous_one 0)).prod m)
    measurable_id continuous_eval.measurable, Measure.map_id]
  congr 1
  have hprod_map : (P.map (rdsStepMap θ φ h.continuous_one 0)).prod m =
      (P.prod m).map (Prod.map (rdsStepMap θ φ h.continuous_one 0) id) := by
    simpa [Measure.map_id] using Measure.map_prod_map P m hm0 measurable_id
  rw [hprod_map, Measure.map_map continuous_eval.measurable (hm0.prodMap measurable_id)]
  have heval0 : (fun r : C(M, M) × M ↦ r.1 r.2) ∘
      Prod.map (rdsStepMap θ φ h.continuous_one 0) id = fun p : Ω × M ↦ φ 1 p.1 p.2 := by
    ext ⟨ω, x⟩
    simp [rdsStepMap_apply]
  rw [heval0, ← comp_rdsTransitionKernel_eq_map_prod (h.isRandomCocycle.measurable 1) m]
  exact hinv.def

/-- **Iterated skew-product invariance**: under the hypotheses of
`measurePreserving_skewProd_of_invariant`, the $t$-step skew-product
$(\omega, x) \mapsto (\theta^t \omega, \varphi(t, \omega, x))$ preserves $P \otimes m$ for every
$t \in \mathbb{N}$. -/
theorem measurePreserving_skewProd_iterate_of_invariant {P : Measure Ω} [IsProbabilityMeasure P]
    {θ : Ω → Ω} {φ : ℕ → Ω → M → M} (h : IsIIDContinuousRDS P θ φ)
    {m : Measure M} [IsProbabilityMeasure m]
    (hinv : (rdsTransitionKernel P φ (h.isRandomCocycle.measurable 1)).Invariant m)
    (hind : IndepFun θ (rdsStepMap θ φ h.continuous_one 0) P) (t : ℕ) :
    MeasurePreserving (fun p : Ω × M ↦ (θ^[t] p.1, φ t p.1 p.2)) (P.prod m) (P.prod m) := by
  rw [← skewProd_iterate_eq h.isRandomCocycle t]
  exact (measurePreserving_skewProd_of_invariant h hinv hind).iterate t

end TransitionKernelWeakFeller

/-! ### 3. Discrete-Time Empirical Probability Measures -/

section DiscreteEmpiricalMeasure

variable {M : Type*} [MeasurableSpace M]

/-- The discrete-time empirical probability measure of a sequence $u : \mathbb{N} \to M$ over
horizon $T \in \mathbb{N}$, defined as $T^{-1} \sum_{t=0}^{T-1} \delta_{u(t)}$ for $T \ne 0$ and
$\delta_{u(0)}$ for $T = 0$. -/
noncomputable def discreteEmpiricalProbMeasure (u : ℕ → M) (T : ℕ) : ProbabilityMeasure M :=
  if hT : T = 0 then
    ⟨Measure.dirac (u 0), inferInstance⟩
  else
    ⟨((T : ℝ≥0∞)⁻¹) • ∑ t ∈ Finset.range T, Measure.dirac (u t), ⟨by
      simp [ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr hT) (ENNReal.natCast_ne_top T)]⟩⟩

/-- Explicit equational unfolding of `Dynamics.discreteEmpiricalProbMeasure` for $T \ne 0$. -/
lemma discreteEmpiricalProbMeasure_def_of_ne_zero (u : ℕ → M) {T : ℕ} (hT : T ≠ 0) :
    (discreteEmpiricalProbMeasure u T : Measure M) =
      ((T : ℝ≥0∞)⁻¹) • ∑ t ∈ Finset.range T, Measure.dirac (u t) := by
  simp [discreteEmpiricalProbMeasure, hT]

/-- Underlying measure of `Dynamics.discreteEmpiricalProbMeasure` at $T = 0$. -/
@[simp, grind =]
lemma toMeasure_discreteEmpiricalProbMeasure_zero (u : ℕ → M) :
    (discreteEmpiricalProbMeasure u 0 : Measure M) = Measure.dirac (u 0) := by
  simp [discreteEmpiricalProbMeasure]

/-- Underlying measure of `Dynamics.discreteEmpiricalProbMeasure` for $1 \le T$. -/
lemma toMeasure_discreteEmpiricalProbMeasure (u : ℕ → M) {T : ℕ} (hT : 1 ≤ T) :
    (discreteEmpiricalProbMeasure u T : Measure M) =
      ((T : ℝ≥0∞)⁻¹) • ∑ t ∈ Finset.range T, Measure.dirac (u t) :=
  discreteEmpiricalProbMeasure_def_of_ne_zero u (by omega)

/-- Integration of a strongly measurable real function against
`Dynamics.discreteEmpiricalProbMeasure` for $1 \le T$. -/
@[simp, grind =]
lemma integral_discreteEmpiricalProbMeasure (u : ℕ → M) {T : ℕ} (hT : 1 ≤ T)
    {g : M → ℝ} (hg : StronglyMeasurable g) :
    ∫ y, g y ∂(discreteEmpiricalProbMeasure u T : Measure M) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, g (u t) := by
  rw [toMeasure_discreteEmpiricalProbMeasure u hT, integral_smul_measure, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, smul_eq_mul, integral_finsetSum_measure]
  · congr 1
    exact Finset.sum_congr rfl fun t _ ↦ integral_dirac' g (u t) hg
  · intro t _
    exact integrable_dirac' hg (by simp)

/-- Integration of a bounded continuous function against `Dynamics.discreteEmpiricalProbMeasure`
for $1 \le T$. -/
@[simp, grind =]
lemma integral_bcf_discreteEmpiricalProbMeasure [TopologicalSpace M] [OpensMeasurableSpace M]
    (u : ℕ → M) {T : ℕ} (hT : 1 ≤ T) (g : BoundedContinuousFunction M ℝ) :
    ∫ y, g y ∂(discreteEmpiricalProbMeasure u T : Measure M) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, g (u t) :=
  integral_discreteEmpiricalProbMeasure u hT g.continuous.stronglyMeasurable

end DiscreteEmpiricalMeasure

end Dynamics
