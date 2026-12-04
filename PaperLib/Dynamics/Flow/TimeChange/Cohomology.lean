module

public import PaperLib.Dynamics.Flow.TimeChange.Cocycle
public import Mathlib.MeasureTheory.Function.LpSpace.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Flow Derivatives, Cohomological Equations, and Transfer Conjugacies

This module develops orbitwise differentiation along one-parameter flows, integral and
infinitesimal cohomological equations, measurable / $L^1$ / $L^2$ / orbit-differentiable
cohomology equivalence relations, shift cohomology along the flow, and the correspondence between
cohomologous time-change roof functions and orbitwise transfer conjugacies.

## Main declarations

- `PaperLib.Dynamics.flowDeriv`, `PaperLib.Dynamics.flowDeriv_def`,
  `PaperLib.Dynamics.HasFlowDerivAt`, `PaperLib.Dynamics.hasFlowDerivAt_def`,
  `PaperLib.Dynamics.hasFlowDerivAt_iff`, `PaperLib.Dynamics.HasFlowDerivAt.flowDeriv_eq`,
  `PaperLib.Dynamics.hasFlowDerivAt_add`, `PaperLib.Dynamics.hasFlowDerivAt_const_mul`,
  `PaperLib.Dynamics.hasFlowDerivAt_shift`, `PaperLib.Dynamics.integral_eq_sub_of_hasFlowDerivAt`,
  `PaperLib.Dynamics.hasFlowDerivAt_of_integral_eq_sub`: orbitwise flow derivative, algebraic and
  shift rules, and FTC equivalence with integral coboundaries.
- `PaperLib.Dynamics.IsCohomologousVia`, `PaperLib.Dynamics.isCohomologousVia_def`,
  `PaperLib.Dynamics.isCohomologousVia_iff`, `PaperLib.Dynamics.IsAECohomologousVia`,
  `PaperLib.Dynamics.isAECohomologousVia_def`, `PaperLib.Dynamics.isAECohomologousVia_iff`,
  `PaperLib.Dynamics.IsMeasurablyCohomologous`, `PaperLib.Dynamics.isMeasurablyCohomologous_def`,
  `PaperLib.Dynamics.isMeasurablyCohomologous_iff`, `PaperLib.Dynamics.IsL1Cohomologous`,
  `PaperLib.Dynamics.isL1Cohomologous_def`, `PaperLib.Dynamics.isL1Cohomologous_iff`,
  `PaperLib.Dynamics.IsL2Cohomologous`, `PaperLib.Dynamics.isL2Cohomologous_def`,
  `PaperLib.Dynamics.isL2Cohomologous_iff`, `PaperLib.Dynamics.IsOrbitDiffCohomologous`,
  `PaperLib.Dynamics.isOrbitDiffCohomologous_def`, `PaperLib.Dynamics.isOrbitDiffCohomologous_iff`:
  cohomology relations, equivalence relations, hierarchy $L^2 \Rightarrow L^1 \Rightarrow
  \text{measurable}$, constant-shift invariance, and invariance of expectation $\int
  \tau_1\,\mathrm{d}\mu = \int \tau_2\,\mathrm{d}\mu$ under $L^1$-cohomology.
- `PaperLib.Dynamics.isCohomologousVia_flow_shift`, `PaperLib.Dynamics.isL1Cohomologous_flow_shift`,
  `PaperLib.Dynamics.isMeasurablyCohomologous_flow_shift`: automatic cohomology between $\tau$ and
  $\tau \circ \varphi_s$ via the finite-horizon cocycle transfer function.
- `PaperLib.Dynamics.transferConjugacy`, `PaperLib.Dynamics.transferConjugacy_def`,
  `PaperLib.Dynamics.transferConjugacy_apply`,
  `PaperLib.Dynamics.transferConjugacy_timeChangedFlow`,
  `PaperLib.Dynamics.timeChangeConjugacy_reparam_cocycle`,
  `PaperLib.Dynamics.isCohomologousVia_of_conjugacy_shift`: orbitwise transfer conjugacy $\psi_f(x)
  = \varphi_{f(x)}(x)$ conjugating time-changed flows and the converse cocycle alignment identity
  for conjugacies between time-changed flows.
- `PaperLib.Dynamics.exists_nontrivial_isL1Cohomologous`,
  `PaperLib.Dynamics.exists_nontrivial_not_isL1Cohomologous`,
  `PaperLib.Dynamics.exists_nontrivial_isMeasurablyCohomologous`,
  `PaperLib.Dynamics.exists_nontrivial_not_isMeasurablyCohomologous`: `[Nontrivial]` positive and
  negative witnesses.
-/

public section

open Filter Function MeasureTheory Set
open scoped Topology

namespace PaperLib.Dynamics

section FlowDerivative

variable {X : Type*}

/-- The infinitesimal derivative of an observable $f : X \to \mathbb{R}$ along a flow $\varphi$
at $x \in X$: $(U f)(x) = \left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0} f(\varphi_t(x))$. -/
noncomputable def flowDeriv (φ : ℝ → X → X) (f : X → ℝ) (x : X) : ℝ :=
  deriv (fun t : ℝ ↦ f (φ t x)) 0

/-- Definitional equality for `PaperLib.Dynamics.flowDeriv`. -/
lemma flowDeriv_def (φ : ℝ → X → X) (f : X → ℝ) (x : X) :
    flowDeriv φ f x = deriv (fun t : ℝ ↦ f (φ t x)) 0 := by
  rfl

/-- Orbitwise differentiability predicate at $x \in X$: $f$ has flow derivative $g(x)$ along
$\varphi$ at $x$ if $t \mapsto f(\varphi_t(x))$ has derivative $g(x)$ at $t = 0$. -/
def HasFlowDerivAt (φ : ℝ → X → X) (f g : X → ℝ) (x : X) : Prop :=
  HasDerivAt (fun t : ℝ ↦ f (φ t x)) (g x) 0

/-- Definitional equality for `PaperLib.Dynamics.HasFlowDerivAt`. -/
lemma hasFlowDerivAt_def (φ : ℝ → X → X) (f g : X → ℝ) (x : X) :
    HasFlowDerivAt φ f g x = HasDerivAt (fun t : ℝ ↦ f (φ t x)) (g x) 0 := by
  rfl

/-- Characterization of `PaperLib.Dynamics.HasFlowDerivAt`. -/
@[simp, grind =]
lemma hasFlowDerivAt_iff {φ : ℝ → X → X} {f g : X → ℝ} {x : X} :
    HasFlowDerivAt φ f g x ↔ HasDerivAt (fun t : ℝ ↦ f (φ t x)) (g x) 0 := by
  rfl

lemma HasFlowDerivAt.flowDeriv_eq {φ : ℝ → X → X} {f g : X → ℝ} {x : X}
    (h : HasFlowDerivAt φ f g x) : flowDeriv φ f x = g x :=
  h.deriv

lemma hasFlowDerivAt_add {φ : ℝ → X → X} {f₁ f₂ g₁ g₂ : X → ℝ} {x : X}
    (h₁ : HasFlowDerivAt φ f₁ g₁ x) (h₂ : HasFlowDerivAt φ f₂ g₂ x) :
    HasFlowDerivAt φ (fun y ↦ f₁ y + f₂ y) (fun y ↦ g₁ y + g₂ y) x :=
  h₁.add h₂

lemma hasFlowDerivAt_sub {φ : ℝ → X → X} {f₁ f₂ g₁ g₂ : X → ℝ} {x : X}
    (h₁ : HasFlowDerivAt φ f₁ g₁ x) (h₂ : HasFlowDerivAt φ f₂ g₂ x) :
    HasFlowDerivAt φ (fun y ↦ f₁ y - f₂ y) (fun y ↦ g₁ y - g₂ y) x :=
  h₁.sub h₂

lemma hasFlowDerivAt_const_mul {φ : ℝ → X → X} {f g : X → ℝ} {x : X} (c : ℝ)
    (h : HasFlowDerivAt φ f g x) :
    HasFlowDerivAt φ (fun y ↦ c * f y) (fun y ↦ c * g y) x :=
  h.const_mul c

/-- Shift rule along orbits: if $f$ has flow derivative $g$ at $\varphi_s(x)$, then
$t \mapsto f(\varphi_t(x))$ has derivative $g(\varphi_s(x))$ at $t = s$. -/
theorem hasFlowDerivAt_shift {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) {f g : X → ℝ} {x : X}
    (s : ℝ) (h : HasFlowDerivAt φ f g (φ s x)) :
    HasDerivAt (fun t : ℝ ↦ f (φ t x)) (g (φ s x)) s := by
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (φ (t - s) (φ s x))) (g (φ s x)) s := by
    have h' : HasDerivAt (fun u : ℝ ↦ f (φ u (φ s x))) (g (φ s x)) (s - s) := by
      simpa [sub_self] using (hasFlowDerivAt_iff.1 h)
    exact h'.comp_sub_const s s
  refine hcomp.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)
  dsimp only
  rw [← hφ.map_add, sub_add_cancel]

/-- Fundamental theorem of calculus along an orbit: if $f$ has continuous flow derivative $g$
along the orbit of $x$, then $\int_0^t g(\varphi_s(x))\,\mathrm{d}s = f(\varphi_t(x)) - f(x)$. -/
theorem integral_eq_sub_of_hasFlowDerivAt {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) {f g : X → ℝ}
    {x : X} (hderiv : ∀ s : ℝ, HasFlowDerivAt φ f g (φ s x))
    (hcont : Continuous fun s : ℝ ↦ g (φ s x)) (t : ℝ) :
    timeChangeCocycle φ g x t = f (φ t x) - f x := by
  rw [timeChangeCocycle_def]
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s : ℝ ↦ f (φ s x)) (f' := fun s : ℝ ↦ g (φ s x))
    (fun s _ ↦ hasFlowDerivAt_shift hφ s (hderiv s)) (hcont.intervalIntegrable 0 t)
  simpa [hφ.map_zero] using h

/-- Converse FTC: if $t \mapsto g(\varphi_t(x))$ is continuous and
$\int_0^t g(\varphi_s(x))\,\mathrm{d}s = f(\varphi_t(x)) - f(x)$ for all $t$, then $f$ has
flow derivative $g$ at $x$. -/
theorem hasFlowDerivAt_of_integral_eq_sub {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) {f g : X → ℝ}
    {x : X} (hcont : Continuous fun s : ℝ ↦ g (φ s x))
    (hint : ∀ t : ℝ, timeChangeCocycle φ g x t = f (φ t x) - f x) :
    HasFlowDerivAt φ f g x := by
  have h1 := hasDerivAt_timeChangeCocycle φ g x hcont 0
  rw [hφ.map_zero] at h1
  have heq : (fun t : ℝ ↦ f (φ t x)) = fun t : ℝ ↦ timeChangeCocycle φ g x t + f x := by
    ext t
    linarith [hint t]
  rw [hasFlowDerivAt_iff, heq]
  simpa using h1.add_const (f x)

/-- Nontrivial positive witness for `HasFlowDerivAt`: the identity function on $\mathbb{R}$ under
the translation flow has flow derivative $1$. -/
theorem exists_nontrivial_hasFlowDerivAt :
    ∃ (X : Type) (_ : Nontrivial X) (φ : ℝ → X → X) (f g : X → ℝ) (x : X),
      HasFlowDerivAt φ f g x := by
  refine ⟨ℝ, inferInstance, fun t x ↦ t + x, id, fun _ ↦ 1, 0, ?_⟩
  rw [hasFlowDerivAt_iff]
  simpa using (hasDerivAt_id (0 : ℝ)).add_const (0 : ℝ)

/-- Nontrivial negative witness for `HasFlowDerivAt`: the identity function on $\mathbb{R}$ under
the translation flow does not have flow derivative $0$. -/
theorem exists_nontrivial_not_hasFlowDerivAt :
    ∃ (X : Type) (_ : Nontrivial X) (φ : ℝ → X → X) (f g : X → ℝ) (x : X),
      ¬ HasFlowDerivAt φ f g x := by
  refine ⟨ℝ, inferInstance, fun t x ↦ t + x, id, fun _ ↦ 0, 0, fun h ↦ ?_⟩
  have h1 : HasDerivAt (fun t : ℝ ↦ t + 0) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const 0
  have heq : (0 : ℝ) = 1 := h.unique h1
  norm_num at heq

end FlowDerivative

section CohomologyRelations

variable {X : Type*}

/-- Pointwise cocycle cohomology via a transfer function $f : X \to \mathbb{R}$: for all
$t \in \mathbb{R}$ and $x \in X$,
$\int_0^t (\tau_1(\varphi_s(x)) - \tau_2(\varphi_s(x)))\,\mathrm{d}s = f(\varphi_t(x)) - f(x)$. -/
def IsCohomologousVia (φ : ℝ → X → X) (τ₁ τ₂ f : X → ℝ) : Prop :=
  ∀ (t : ℝ) (x : X), timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ y) x t = f (φ t x) - f x

/-- Definitional equality for `PaperLib.Dynamics.IsCohomologousVia`. -/
lemma isCohomologousVia_def (φ : ℝ → X → X) (τ₁ τ₂ f : X → ℝ) :
    IsCohomologousVia φ τ₁ τ₂ f =
      ∀ (t : ℝ) (x : X), timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ y) x t = f (φ t x) - f x := by
  rfl

/-- Characterization of `PaperLib.Dynamics.IsCohomologousVia`. -/
@[grind =]
lemma isCohomologousVia_iff {φ : ℝ → X → X} {τ₁ τ₂ f : X → ℝ} :
    IsCohomologousVia φ τ₁ τ₂ f ↔
      ∀ (t : ℝ) (x : X), timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ y) x t = f (φ t x) - f x := by
  rfl

/-- Almost-everywhere cocycle cohomology with respect to a measure $\mu$ via a transfer function
$f : X \to \mathbb{R}$: for all $t \in \mathbb{R}$ and $\mu$-a.e. $x \in X$,
$\int_0^t (\tau_1(\varphi_s(x)) - \tau_2(\varphi_s(x)))\,\mathrm{d}s = f(\varphi_t(x)) - f(x)$. -/
def IsAECohomologousVia [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X)
    (τ₁ τ₂ f : X → ℝ) : Prop :=
  ∀ t : ℝ, ∀ᵐ x ∂μ, timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ y) x t = f (φ t x) - f x

/-- Definitional equality for `PaperLib.Dynamics.IsAECohomologousVia`. -/
lemma isAECohomologousVia_def [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X)
    (τ₁ τ₂ f : X → ℝ) :
    IsAECohomologousVia φ μ τ₁ τ₂ f =
      ∀ t : ℝ, ∀ᵐ x ∂μ, timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ y) x t = f (φ t x) - f x := by
  rfl

/-- Characterization of `PaperLib.Dynamics.IsAECohomologousVia`. -/
@[grind =]
lemma isAECohomologousVia_iff [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ f : X → ℝ} :
    IsAECohomologousVia φ μ τ₁ τ₂ f ↔
      ∀ t : ℝ, ∀ᵐ x ∂μ, timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ y) x t = f (φ t x) - f x := by
  rfl

lemma IsCohomologousVia.to_isAECohomologousVia [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ f : X → ℝ} (h : IsCohomologousVia φ τ₁ τ₂ f) :
    IsAECohomologousVia φ μ τ₁ τ₂ f :=
  fun t ↦ Filter.Eventually.of_forall (h t)

/-- Measurable cohomology over $(\varphi, \mu)$: there exists a measurable transfer function $f$
witnessing `IsAECohomologousVia φ μ τ₁ τ₂ f`. -/
def IsMeasurablyCohomologous [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X)
    (τ₁ τ₂ : X → ℝ) : Prop :=
  ∃ f : X → ℝ, Measurable f ∧ IsAECohomologousVia φ μ τ₁ τ₂ f

/-- Definitional equality for `PaperLib.Dynamics.IsMeasurablyCohomologous`. -/
lemma isMeasurablyCohomologous_def [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X)
    (τ₁ τ₂ : X → ℝ) :
    IsMeasurablyCohomologous φ μ τ₁ τ₂ =
      ∃ f : X → ℝ, Measurable f ∧ IsAECohomologousVia φ μ τ₁ τ₂ f := by
  rfl

/-- Characterization of `PaperLib.Dynamics.IsMeasurablyCohomologous`. -/
@[grind =]
lemma isMeasurablyCohomologous_iff [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ : X → ℝ} :
    IsMeasurablyCohomologous φ μ τ₁ τ₂ ↔
      ∃ f : X → ℝ, Measurable f ∧ IsAECohomologousVia φ μ τ₁ τ₂ f := by
  rfl

/-- $L^1$-cohomology over $(\varphi, \mu)$: there exists an integrable measurable transfer
function $f$ witnessing `IsAECohomologousVia φ μ τ₁ τ₂ f`. -/
def IsL1Cohomologous [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X)
    (τ₁ τ₂ : X → ℝ) : Prop :=
  ∃ f : X → ℝ, Measurable f ∧ Integrable f μ ∧ IsAECohomologousVia φ μ τ₁ τ₂ f

/-- Definitional equality for `PaperLib.Dynamics.IsL1Cohomologous`. -/
lemma isL1Cohomologous_def [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X)
    (τ₁ τ₂ : X → ℝ) :
    IsL1Cohomologous φ μ τ₁ τ₂ =
      ∃ f : X → ℝ, Measurable f ∧ Integrable f μ ∧ IsAECohomologousVia φ μ τ₁ τ₂ f := by
  rfl

/-- Characterization of `PaperLib.Dynamics.IsL1Cohomologous`. -/
@[grind =]
lemma isL1Cohomologous_iff [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ : X → ℝ} :
    IsL1Cohomologous φ μ τ₁ τ₂ ↔
      ∃ f : X → ℝ, Measurable f ∧ Integrable f μ ∧ IsAECohomologousVia φ μ τ₁ τ₂ f := by
  rfl

/-- $L^2$-cohomology over $(\varphi, \mu)$: there exists a measurable $L^2(\mu)$ transfer
function $f$ witnessing `IsAECohomologousVia φ μ τ₁ τ₂ f`. -/
def IsL2Cohomologous [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X)
    (τ₁ τ₂ : X → ℝ) : Prop :=
  ∃ f : X → ℝ, Measurable f ∧ MemLp f 2 μ ∧ IsAECohomologousVia φ μ τ₁ τ₂ f

/-- Definitional equality for `PaperLib.Dynamics.IsL2Cohomologous`. -/
lemma isL2Cohomologous_def [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X)
    (τ₁ τ₂ : X → ℝ) :
    IsL2Cohomologous φ μ τ₁ τ₂ =
      ∃ f : X → ℝ, Measurable f ∧ MemLp f 2 μ ∧ IsAECohomologousVia φ μ τ₁ τ₂ f := by
  rfl

/-- Characterization of `PaperLib.Dynamics.IsL2Cohomologous`. -/
@[grind =]
lemma isL2Cohomologous_iff [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ : X → ℝ} :
    IsL2Cohomologous φ μ τ₁ τ₂ ↔
      ∃ f : X → ℝ, Measurable f ∧ MemLp f 2 μ ∧ IsAECohomologousVia φ μ τ₁ τ₂ f := by
  rfl

/-- Orbit-differentiable cohomology over $\varphi$: there exists a transfer function $f$ whose
orbitwise derivative equals $\tau_1 - \tau_2$ everywhere. -/
def IsOrbitDiffCohomologous (φ : ℝ → X → X) (τ₁ τ₂ : X → ℝ) : Prop :=
  ∃ f : X → ℝ, ∀ x : X, HasFlowDerivAt φ f (fun y ↦ τ₁ y - τ₂ y) x

/-- Definitional equality for `PaperLib.Dynamics.IsOrbitDiffCohomologous`. -/
lemma isOrbitDiffCohomologous_def (φ : ℝ → X → X) (τ₁ τ₂ : X → ℝ) :
    IsOrbitDiffCohomologous φ τ₁ τ₂ =
      ∃ f : X → ℝ, ∀ x : X, HasFlowDerivAt φ f (fun y ↦ τ₁ y - τ₂ y) x := by
  rfl

/-- Characterization of `PaperLib.Dynamics.IsOrbitDiffCohomologous`. -/
@[grind =]
lemma isOrbitDiffCohomologous_iff {φ : ℝ → X → X} {τ₁ τ₂ : X → ℝ} :
    IsOrbitDiffCohomologous φ τ₁ τ₂ ↔
      ∃ f : X → ℝ, ∀ x : X, HasFlowDerivAt φ f (fun y ↦ τ₁ y - τ₂ y) x := by
  rfl

/-- Equivalence between pointwise integral cohomology and the infinitesimal coboundary equation
$\tau_1 - \tau_2 = U f$ for orbit-continuous $\tau_1, \tau_2$. -/
theorem isCohomologousVia_iff_forall_hasFlowDerivAt {φ : ℝ → X → X} (hφ : IsOneParamFlow φ)
    {τ₁ τ₂ f : X → ℝ} (hcont : ∀ x, Continuous fun s ↦ τ₁ (φ s x) - τ₂ (φ s x)) :
    IsCohomologousVia φ τ₁ τ₂ f ↔ ∀ x : X, HasFlowDerivAt φ f (fun y ↦ τ₁ y - τ₂ y) x := by
  constructor
  · intro h x
    exact hasFlowDerivAt_of_integral_eq_sub hφ (hcont x) (fun t ↦ h t x)
  · intro h t x
    exact integral_eq_sub_of_hasFlowDerivAt hφ (fun s ↦ h (φ s x)) (hcont x) t

/-- Hierarchy: $L^1$-cohomology implies measurable cohomology. -/
theorem IsL1Cohomologous.to_isMeasurablyCohomologous [MeasurableSpace X] {φ : ℝ → X → X}
    {μ : Measure X} {τ₁ τ₂ : X → ℝ} (h : IsL1Cohomologous φ μ τ₁ τ₂) :
    IsMeasurablyCohomologous φ μ τ₁ τ₂ := by
  rcases h with ⟨f, hf_meas, _, hf_coh⟩
  exact ⟨f, hf_meas, hf_coh⟩

/-- Hierarchy: on a finite measure space, $L^2$-cohomology implies $L^1$-cohomology. -/
theorem IsL2Cohomologous.to_isL1Cohomologous [MeasurableSpace X] {φ : ℝ → X → X}
    {μ : Measure X} [IsFiniteMeasure μ] {τ₁ τ₂ : X → ℝ} (h : IsL2Cohomologous φ μ τ₁ τ₂) :
    IsL1Cohomologous φ μ τ₁ τ₂ := by
  rcases h with ⟨f, hf_meas, hf_l2, hf_coh⟩
  exact ⟨f, hf_meas, hf_l2.integrable one_le_two, hf_coh⟩

/-- Reflexivity of `IsAECohomologousVia` via the zero transfer function. -/
theorem isAECohomologousVia_refl [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X)
    (τ : X → ℝ) : IsAECohomologousVia φ μ τ τ (fun _ ↦ 0) := by
  intro t
  refine Filter.Eventually.of_forall fun x ↦ ?_
  simp [timeChangeCocycle_def]

/-- Symmetry of `IsAECohomologousVia` by negating the transfer function. -/
theorem IsAECohomologousVia.symm [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ f : X → ℝ} (h : IsAECohomologousVia φ μ τ₁ τ₂ f) :
    IsAECohomologousVia φ μ τ₂ τ₁ (fun x ↦ -f x) := by
  intro t
  filter_upwards [h t] with x hx
  have hneg : timeChangeCocycle φ (fun y ↦ τ₂ y - τ₁ y) x t =
      -timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ y) x t := by
    rw [timeChangeCocycle_def, timeChangeCocycle_def, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hneg, hx]
  ring

/-- Transitivity of `IsAECohomologousVia` by adding transfer functions, assuming orbitwise
interval integrability of $\tau_1 - \tau_2$ and $\tau_2 - \tau_3$. -/
theorem IsAECohomologousVia.trans [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ τ₃ f g : X → ℝ}
    (h12 : IsAECohomologousVia φ μ τ₁ τ₂ f) (h23 : IsAECohomologousVia φ μ τ₂ τ₃ g)
    (hint12 : ∀ t, ∀ᵐ x ∂μ, IntervalIntegrable (fun s ↦ τ₁ (φ s x) - τ₂ (φ s x)) volume 0 t)
    (hint23 : ∀ t, ∀ᵐ x ∂μ, IntervalIntegrable (fun s ↦ τ₂ (φ s x) - τ₃ (φ s x)) volume 0 t) :
    IsAECohomologousVia φ μ τ₁ τ₃ (fun x ↦ f x + g x) := by
  intro t
  filter_upwards [h12 t, h23 t, hint12 t, hint23 t] with x hx12 hx23 hi12 hi23
  have hsum : timeChangeCocycle φ (fun y ↦ τ₁ y - τ₃ y) x t =
      timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ y) x t +
        timeChangeCocycle φ (fun y ↦ τ₂ y - τ₃ y) x t := by
    rw [timeChangeCocycle_def, timeChangeCocycle_def, timeChangeCocycle_def,
      ← intervalIntegral.integral_add hi12 hi23]
    refine intervalIntegral.integral_congr fun s _ ↦ by ring
  rw [hsum, hx12, hx23]
  ring

/-- `IsMeasurablyCohomologous` is reflexive. -/
theorem isMeasurablyCohomologous_refl [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X)
    (τ : X → ℝ) : IsMeasurablyCohomologous φ μ τ τ :=
  ⟨fun _ ↦ 0, measurable_const, isAECohomologousVia_refl φ μ τ⟩

/-- `IsMeasurablyCohomologous` is symmetric. -/
theorem IsMeasurablyCohomologous.symm [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ : X → ℝ} (h : IsMeasurablyCohomologous φ μ τ₁ τ₂) :
    IsMeasurablyCohomologous φ μ τ₂ τ₁ := by
  rcases h with ⟨f, hf_meas, hf_coh⟩
  exact ⟨fun x ↦ -f x, hf_meas.neg, hf_coh.symm⟩

/-- `IsMeasurablyCohomologous` is transitive on orbit-integrable observables. -/
theorem IsMeasurablyCohomologous.trans [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ τ₃ : X → ℝ}
    (h12 : IsMeasurablyCohomologous φ μ τ₁ τ₂) (h23 : IsMeasurablyCohomologous φ μ τ₂ τ₃)
    (hint12 : ∀ t, ∀ᵐ x ∂μ, IntervalIntegrable (fun s ↦ τ₁ (φ s x) - τ₂ (φ s x)) volume 0 t)
    (hint23 : ∀ t, ∀ᵐ x ∂μ, IntervalIntegrable (fun s ↦ τ₂ (φ s x) - τ₃ (φ s x)) volume 0 t) :
    IsMeasurablyCohomologous φ μ τ₁ τ₃ := by
  rcases h12 with ⟨f, hf_meas, hf_coh⟩
  rcases h23 with ⟨g, hg_meas, hg_coh⟩
  exact ⟨fun x ↦ f x + g x, hf_meas.add hg_meas, hf_coh.trans hg_coh hint12 hint23⟩

/-- `IsL1Cohomologous` is reflexive. -/
theorem isL1Cohomologous_refl [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X)
    (τ : X → ℝ) : IsL1Cohomologous φ μ τ τ :=
  ⟨fun _ ↦ 0, measurable_const, integrable_zero X ℝ μ, isAECohomologousVia_refl φ μ τ⟩

/-- `IsL1Cohomologous` is symmetric. -/
theorem IsL1Cohomologous.symm [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ : X → ℝ} (h : IsL1Cohomologous φ μ τ₁ τ₂) :
    IsL1Cohomologous φ μ τ₂ τ₁ := by
  rcases h with ⟨f, hf_meas, hf_int, hf_coh⟩
  exact ⟨fun x ↦ -f x, hf_meas.neg, hf_int.neg, hf_coh.symm⟩

/-- `IsL1Cohomologous` is transitive on orbit-integrable observables. -/
theorem IsL1Cohomologous.trans [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ τ₃ : X → ℝ}
    (h12 : IsL1Cohomologous φ μ τ₁ τ₂) (h23 : IsL1Cohomologous φ μ τ₂ τ₃)
    (hint12 : ∀ t, ∀ᵐ x ∂μ, IntervalIntegrable (fun s ↦ τ₁ (φ s x) - τ₂ (φ s x)) volume 0 t)
    (hint23 : ∀ t, ∀ᵐ x ∂μ, IntervalIntegrable (fun s ↦ τ₂ (φ s x) - τ₃ (φ s x)) volume 0 t) :
    IsL1Cohomologous φ μ τ₁ τ₃ := by
  rcases h12 with ⟨f, hf_meas, hf_int, hf_coh⟩
  rcases h23 with ⟨g, hg_meas, hg_int, hg_coh⟩
  exact ⟨fun x ↦ f x + g x, hf_meas.add hg_meas, hf_int.add hg_int,
    hf_coh.trans hg_coh hint12 hint23⟩

/-- `IsL2Cohomologous` is reflexive. -/
theorem isL2Cohomologous_refl [MeasurableSpace X] (φ : ℝ → X → X) (μ : Measure X)
    (τ : X → ℝ) : IsL2Cohomologous φ μ τ τ :=
  ⟨fun _ ↦ 0, measurable_const, MemLp.zero, isAECohomologousVia_refl φ μ τ⟩

/-- `IsL2Cohomologous` is symmetric. -/
theorem IsL2Cohomologous.symm [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ : X → ℝ} (h : IsL2Cohomologous φ μ τ₁ τ₂) :
    IsL2Cohomologous φ μ τ₂ τ₁ := by
  rcases h with ⟨f, hf_meas, hf_l2, hf_coh⟩
  exact ⟨fun x ↦ -f x, hf_meas.neg, hf_l2.neg, hf_coh.symm⟩

/-- `IsL2Cohomologous` is transitive on orbit-integrable observables. -/
theorem IsL2Cohomologous.trans [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ τ₃ : X → ℝ}
    (h12 : IsL2Cohomologous φ μ τ₁ τ₂) (h23 : IsL2Cohomologous φ μ τ₂ τ₃)
    (hint12 : ∀ t, ∀ᵐ x ∂μ, IntervalIntegrable (fun s ↦ τ₁ (φ s x) - τ₂ (φ s x)) volume 0 t)
    (hint23 : ∀ t, ∀ᵐ x ∂μ, IntervalIntegrable (fun s ↦ τ₂ (φ s x) - τ₃ (φ s x)) volume 0 t) :
    IsL2Cohomologous φ μ τ₁ τ₃ := by
  rcases h12 with ⟨f, hf_meas, hf_l2, hf_coh⟩
  rcases h23 with ⟨g, hg_meas, hg_l2, hg_coh⟩
  exact ⟨fun x ↦ f x + g x, hf_meas.add hg_meas, hf_l2.add hg_l2,
    hf_coh.trans hg_coh hint12 hint23⟩

/-- Translation invariance of cohomology: adding the same constant $c$ to both observables does
not change `IsAECohomologousVia`. -/
theorem isAECohomologousVia_const_add_iff [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    {τ₁ τ₂ f : X → ℝ} (c : ℝ) :
    IsAECohomologousVia φ μ (fun x ↦ c + τ₁ x) (fun x ↦ c + τ₂ x) f ↔
      IsAECohomologousVia φ μ τ₁ τ₂ f := by
  simp [isAECohomologousVia_iff]

/-- Translation invariance of `IsMeasurablyCohomologous`. -/
theorem isMeasurablyCohomologous_const_add_iff [MeasurableSpace X] {φ : ℝ → X → X}
    {μ : Measure X} {τ₁ τ₂ : X → ℝ} (c : ℝ) :
    IsMeasurablyCohomologous φ μ (fun x ↦ c + τ₁ x) (fun x ↦ c + τ₂ x) ↔
      IsMeasurablyCohomologous φ μ τ₁ τ₂ := by
  simp [isMeasurablyCohomologous_iff, isAECohomologousVia_const_add_iff]

/-- Translation invariance of `IsL1Cohomologous`. -/
theorem isL1Cohomologous_const_add_iff [MeasurableSpace X] {φ : ℝ → X → X}
    {μ : Measure X} {τ₁ τ₂ : X → ℝ} (c : ℝ) :
    IsL1Cohomologous φ μ (fun x ↦ c + τ₁ x) (fun x ↦ c + τ₂ x) ↔
      IsL1Cohomologous φ μ τ₁ τ₂ := by
  simp [isL1Cohomologous_iff, isAECohomologousVia_const_add_iff]

/-- Translation invariance of `IsL2Cohomologous`. -/
theorem isL2Cohomologous_const_add_iff [MeasurableSpace X] {φ : ℝ → X → X}
    {μ : Measure X} {τ₁ τ₂ : X → ℝ} (c : ℝ) :
    IsL2Cohomologous φ μ (fun x ↦ c + τ₁ x) (fun x ↦ c + τ₂ x) ↔
      IsL2Cohomologous φ μ τ₁ τ₂ := by
  simp [isL2Cohomologous_iff, isAECohomologousVia_const_add_iff]

/-- Invariance of expectation under $L^1$-cohomology: if $\mu$ is a $\varphi$-invariant
$\sigma$-finite measure, $\tau_1, \tau_2 \in L^1(\mu)$ satisfy joint integrability over
$X \times (0, 1]$, and $\tau_1, \tau_2$ are $L^1$-cohomologous over $(\varphi, \mu)$, then
$\int_X \tau_1\,\mathrm{d}\mu = \int_X \tau_2\,\mathrm{d}\mu$. -/
theorem integral_eq_of_isL1Cohomologous [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    [SigmaFinite μ] (hφ_mp : ∀ s : ℝ, MeasurePreserving (φ s) μ μ)
    {τ₁ τ₂ : X → ℝ} (hτ₁ : Integrable τ₁ μ) (hτ₂ : Integrable τ₂ μ)
    (hjoint : Integrable (fun p : X × ℝ ↦ τ₁ (φ p.2 p.1) - τ₂ (φ p.2 p.1))
      (μ.prod (volume.restrict (Set.Ioc (0 : ℝ) 1))))
    (hcoh : IsL1Cohomologous φ μ τ₁ τ₂) :
    ∫ x, τ₁ x ∂μ = ∫ x, τ₂ x ∂μ := by
  rcases hcoh with ⟨f, _, hf_int, hf_coh⟩
  have h1 : ∫ x, timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ y) x 1 ∂μ =
      ∫ x, (f (φ 1 x) - f x) ∂μ := integral_congr_ae (hf_coh 1)
  have hRHS : ∫ x, (f (φ 1 x) - f x) ∂μ = 0 := by
    have hcomp_int : Integrable (fun x ↦ f (φ 1 x)) μ :=
      (hφ_mp 1).integrable_comp_of_integrable hf_int
    have hmp_int : ∫ x, f (φ 1 x) ∂μ = ∫ x, f x ∂μ := by
      have h := integral_map (hφ_mp 1).measurable.aemeasurable
        ((hφ_mp 1).map_eq.symm ▸ hf_int.aestronglyMeasurable)
      rw [(hφ_mp 1).map_eq] at h
      exact h.symm
    rw [integral_sub hcomp_int hf_int, hmp_int, sub_self]
  have hLHS : ∫ x, timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ y) x 1 ∂μ =
      ∫ x, τ₁ x ∂μ - ∫ x, τ₂ x ∂μ := by
    have hcoc_eq : (fun x ↦ timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ y) x 1) =
        fun x ↦ ∫ s in Set.Ioc (0 : ℝ) 1, (τ₁ (φ s x) - τ₂ (φ s x)) := by
      ext x
      rw [timeChangeCocycle_def, intervalIntegral.integral_of_le zero_le_one]
    rw [hcoc_eq, integral_integral_swap hjoint]
    have hinner : ∀ s : ℝ, ∫ x, (τ₁ (φ s x) - τ₂ (φ s x)) ∂μ =
        ∫ x, τ₁ x ∂μ - ∫ x, τ₂ x ∂μ := by
      intro s
      have hi1 : Integrable (fun x ↦ τ₁ (φ s x)) μ :=
        (hφ_mp s).integrable_comp_of_integrable hτ₁
      have hi2 : Integrable (fun x ↦ τ₂ (φ s x)) μ :=
        (hφ_mp s).integrable_comp_of_integrable hτ₂
      have hm1 : ∫ x, τ₁ (φ s x) ∂μ = ∫ x, τ₁ x ∂μ := by
        have h := integral_map (hφ_mp s).measurable.aemeasurable
          ((hφ_mp s).map_eq.symm ▸ hτ₁.aestronglyMeasurable)
        rw [(hφ_mp s).map_eq] at h
        exact h.symm
      have hm2 : ∫ x, τ₂ (φ s x) ∂μ = ∫ x, τ₂ x ∂μ := by
        have h := integral_map (hφ_mp s).measurable.aemeasurable
          ((hφ_mp s).map_eq.symm ▸ hτ₂.aestronglyMeasurable)
        rw [(hφ_mp s).map_eq] at h
        exact h.symm
      rw [integral_sub hi1 hi2, hm1, hm2]
    simp_rw [hinner]
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Ioc_of_le zero_le_one]
    ring
  linarith

end CohomologyRelations

section ShiftCohomologyAndTransferConjugacy

variable {X : Type*}

/-- Flow-shift cohomology: for any fixed $s_0 \in \mathbb{R}$, $\tau \circ \varphi_{s_0}$ and
$\tau$ are pointwise cohomologous via the finite-horizon cocycle transfer function
$x \mapsto \xi(x, s_0) = \int_0^{s_0} \tau(\varphi_u(x))\,\mathrm{d}u$. -/
theorem isCohomologousVia_flow_shift {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) {τ : X → ℝ}
    (hcont : ∀ x, Continuous fun u ↦ τ (φ u x)) (s₀ : ℝ) :
    IsCohomologousVia φ (fun x ↦ τ (φ s₀ x)) τ (fun x ↦ timeChangeCocycle φ τ x s₀) := by
  intro t x
  have hcont_shift : Continuous fun u ↦ τ (φ s₀ (φ u x)) := by
    refine (hcont (φ s₀ x)).congr fun u ↦ ?_
    rw [← hφ.map_add, add_comm u s₀, hφ.map_add]
  have hsub : timeChangeCocycle φ (fun y ↦ τ (φ s₀ y) - τ y) x t =
      timeChangeCocycle φ (fun y ↦ τ (φ s₀ y)) x t - timeChangeCocycle φ τ x t := by
    rw [timeChangeCocycle_def, timeChangeCocycle_def, timeChangeCocycle_def,
      ← intervalIntegral.integral_sub (hcont_shift.intervalIntegrable 0 t)
        ((hcont x).intervalIntegrable 0 t)]
  have hshift : timeChangeCocycle φ (fun y ↦ τ (φ s₀ y)) x t =
      timeChangeCocycle φ τ (φ s₀ x) t := by
    rw [timeChangeCocycle_def, timeChangeCocycle_def]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [← hφ.map_add, add_comm s₀ u, hφ.map_add]
  have hadd1 := timeChangeCocycle_add hφ τ x s₀ t
    ((hcont x).intervalIntegrable 0 s₀) ((hcont x).intervalIntegrable s₀ (s₀ + t))
  have hadd2 := timeChangeCocycle_add hφ τ x t s₀
    ((hcont x).intervalIntegrable 0 t) ((hcont x).intervalIntegrable t (t + s₀))
  rw [add_comm t s₀] at hadd2
  linarith

/-- Measurable shift cohomology: $\tau \circ \varphi_{s_0}$ and $\tau$ are measurably cohomologous
whenever $(s, x) \mapsto \varphi_s(x)$ and $\tau$ are measurable and $\tau$ is orbit-continuous. -/
theorem isMeasurablyCohomologous_flow_shift [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    (hφ : IsOneParamFlow φ) (hφ_meas : Measurable (Function.uncurry φ)) {τ : X → ℝ}
    (hτ_meas : Measurable τ) (hcont : ∀ x, Continuous fun u ↦ τ (φ u x)) (s₀ : ℝ) :
    IsMeasurablyCohomologous φ μ (fun x ↦ τ (φ s₀ x)) τ :=
  ⟨fun x ↦ timeChangeCocycle φ τ x s₀, measurable_timeChangeCocycle hφ_meas hτ_meas s₀,
    (isCohomologousVia_flow_shift hφ hcont s₀).to_isAECohomologousVia⟩

/-- $L^1$ shift cohomology on a finite measure space for a bounded orbit-continuous measurable
roof function $\tau$. -/
theorem isL1Cohomologous_flow_shift [MeasurableSpace X] {φ : ℝ → X → X} {μ : Measure X}
    [IsFiniteMeasure μ] (hφ : IsOneParamFlow φ) (hφ_meas : Measurable (Function.uncurry φ))
    {τ : X → ℝ} {M : ℝ} (hτ_meas : Measurable τ) (hcont : ∀ x, Continuous fun u ↦ τ (φ u x))
    (hbd : ∀ x, |τ x| ≤ M) (s₀ : ℝ) :
    IsL1Cohomologous φ μ (fun x ↦ τ (φ s₀ x)) τ := by
  refine ⟨fun x ↦ timeChangeCocycle φ τ x s₀, measurable_timeChangeCocycle hφ_meas hτ_meas s₀,
    ?_, (isCohomologousVia_flow_shift hφ hcont s₀).to_isAECohomologousVia⟩
  refine Integrable.of_bound (measurable_timeChangeCocycle hφ_meas hτ_meas s₀).aestronglyMeasurable
    (M * |s₀|) (Filter.Eventually.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, timeChangeCocycle_def]
  rcases le_total 0 s₀ with hs | hs
  · have hmono := intervalIntegral.integral_mono_on hs
      ((hcont x).abs.intervalIntegrable 0 s₀) (intervalIntegrable_const (μ := volume))
      (fun u _ ↦ hbd (φ u x))
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_comm] at hmono
    rw [abs_of_nonneg hs]
    exact (intervalIntegral.abs_integral_le_integral_abs hs).trans hmono
  · rw [intervalIntegral.integral_symm, abs_neg, abs_of_nonpos hs]
    have hmono := intervalIntegral.integral_mono_on hs
      ((hcont x).abs.intervalIntegrable s₀ 0) (intervalIntegrable_const (μ := volume))
      (fun u _ ↦ hbd (φ u x))
    rw [intervalIntegral.integral_const, zero_sub, smul_eq_mul, mul_comm] at hmono
    exact (intervalIntegral.abs_integral_le_integral_abs hs).trans hmono

/-- The orbitwise transfer conjugacy $\psi_f(x) = \varphi_{f(x)}(x)$ induced by a real-valued
orbit-shift function $f : X \to \mathbb{R}$. -/
def transferConjugacy (φ : ℝ → X → X) (f : X → ℝ) (x : X) : X :=
  φ (f x) x

/-- Definitional equality for `PaperLib.Dynamics.transferConjugacy`. -/
lemma transferConjugacy_def (φ : ℝ → X → X) (f : X → ℝ) (x : X) :
    transferConjugacy φ f x = φ (f x) x := by
  rfl

@[simp, grind =]
lemma transferConjugacy_apply (φ : ℝ → X → X) (f : X → ℝ) (x : X) :
    transferConjugacy φ f x = φ (f x) x := by
  rfl

/-- Transfer conjugacy for cohomologous time-changes (general two-roof form): if
$\tau_1, \tau_2$ are bounded positive orbit-continuous roofs cohomologous via $f$, and we set
$z_f(x) = z_{\tau_2}(x, f(x))$ (so that $\xi_{\tau_2}(x, z_f(x)) = f(x)$), then
$\psi(x) = \varphi_{z_f(x)}(x)$ conjugates $\varphi^{\tau_1}_t$ to $\varphi^{\tau_2}_t$:
$\psi(\varphi^{\tau_1}_t(x)) = \varphi^{\tau_2}_t(\psi(x))$. -/
theorem transferConjugacy_timeChangedFlow {φ : ℝ → X → X} (hφ : IsOneParamFlow φ)
    {τ₁ τ₂ f : X → ℝ} {c₁ c₂ d₁ d₂ : ℝ} (hc₁ : 0 < c₁) (hd₁ : 0 < d₁)
    (hlow₁ : ∀ y, c₁ ≤ τ₁ y) (hhigh₁ : ∀ y, τ₁ y ≤ c₂)
    (hlow₂ : ∀ y, d₁ ≤ τ₂ y) (hhigh₂ : ∀ y, τ₂ y ≤ d₂)
    (hcont₁ : ∀ y, Continuous fun u ↦ τ₁ (φ u y))
    (hcont₂ : ∀ y, Continuous fun u ↦ τ₂ (φ u y))
    (hcoh : IsCohomologousVia φ τ₁ τ₂ f) (t : ℝ) (x : X) :
    transferConjugacy φ (fun y ↦ reparamCocycle φ τ₂ y (f y)) (timeChangedFlow φ τ₁ t x) =
      timeChangedFlow φ τ₂ t (transferConjugacy φ (fun y ↦ reparamCocycle φ τ₂ y (f y)) x) := by
  set z₁ := reparamCocycle φ τ₁ x t
  set zf_x := reparamCocycle φ τ₂ x (f x)
  set zf_y := reparamCocycle φ τ₂ (φ z₁ x) (f (φ z₁ x))
  set z₂ := reparamCocycle φ τ₂ (φ zf_x x) t
  rw [transferConjugacy_apply, transferConjugacy_apply, timeChangedFlow_def, timeChangedFlow_def,
    ← hφ.map_add, ← hφ.map_add]
  congr 1
  apply (strictMono_timeChangeCocycle φ hd₁ hlow₂ x (hcont₂ x)).injective
  change timeChangeCocycle φ τ₂ x (zf_y + z₁) = timeChangeCocycle φ τ₂ x (z₂ + zf_x)
  have hLHS : timeChangeCocycle φ τ₂ x (zf_y + z₁) = t + f x := by
    rw [add_comm zf_y z₁,
      timeChangeCocycle_add hφ τ₂ x z₁ zf_y
        ((hcont₂ x).intervalIntegrable 0 z₁) ((hcont₂ x).intervalIntegrable z₁ (z₁ + zf_y)),
      timeChangeCocycle_reparamCocycle φ hd₁ hlow₂ hhigh₂ (φ z₁ x) (hcont₂ (φ z₁ x)) (f (φ z₁ x))]
    have hdiff := hcoh z₁ x
    have hsub : timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ y) x z₁ =
        timeChangeCocycle φ τ₁ x z₁ - timeChangeCocycle φ τ₂ x z₁ := by
      rw [timeChangeCocycle_def, timeChangeCocycle_def, timeChangeCocycle_def,
        intervalIntegral.integral_sub ((hcont₁ x).intervalIntegrable 0 z₁)
          ((hcont₂ x).intervalIntegrable 0 z₁)]
    rw [hsub, timeChangeCocycle_reparamCocycle φ hc₁ hlow₁ hhigh₁ x (hcont₁ x) t] at hdiff
    linarith
  have hRHS : timeChangeCocycle φ τ₂ x (z₂ + zf_x) = t + f x := by
    rw [add_comm z₂ zf_x,
      timeChangeCocycle_add hφ τ₂ x zf_x z₂
        ((hcont₂ x).intervalIntegrable 0 zf_x) ((hcont₂ x).intervalIntegrable zf_x (zf_x + z₂)),
      timeChangeCocycle_reparamCocycle φ hd₁ hlow₂ hhigh₂ x (hcont₂ x) (f x),
      timeChangeCocycle_reparamCocycle φ hd₁ hlow₂ hhigh₂ (φ zf_x x) (hcont₂ (φ zf_x x)) t,
      add_comm]
  rw [hLHS, hRHS]

/-- Specialization of `transferConjugacy_timeChangedFlow` when $\tau_2 \equiv 1$: if $\tau_1$ and
$1$ are cohomologous via $f$, then $\psi_f(x) = \varphi_{f(x)}(x)$ conjugates $\varphi^{\tau_1}_t$
to $\varphi_t$. -/
theorem transferConjugacy_timeChangedFlow_const_one {φ : ℝ → X → X} (hφ : IsOneParamFlow φ)
    {τ f : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂)
    (hcont : ∀ y, Continuous fun u ↦ τ (φ u y))
    (hcoh : IsCohomologousVia φ τ (fun _ ↦ 1) f) (t : ℝ) (x : X) :
    transferConjugacy φ f (timeChangedFlow φ τ t x) = φ t (transferConjugacy φ f x) := by
  have h := transferConjugacy_timeChangedFlow hφ hc₁ zero_lt_one hlow hhigh
    (fun _ ↦ le_rfl) (fun _ ↦ le_rfl) hcont (fun _ ↦ continuous_const) hcoh t x
  simpa [reparamCocycle_const_one, timeChangedFlow_const_one] using h

/-- Cocycle alignment identity for a general conjugacy $\psi$ satisfying
$\psi(\varphi^{\tau_1}_t(x)) = \varphi^{\tau_2}_t(\psi(x))$: expanding the definition of the
time-changed flow yields
$\psi(\varphi_{z_{\tau_1}(x, t)}(x)) = \varphi_{z_{\tau_2}(\psi(x), t)}(\psi(x))$. -/
theorem timeChangeConjugacy_reparam_cocycle {φ : ℝ → X → X} {τ₁ τ₂ : X → ℝ} {ψ : X → X}
    {x : X} {t : ℝ} (hconj : ψ (timeChangedFlow φ τ₁ t x) = timeChangedFlow φ τ₂ t (ψ x)) :
    ψ (φ (reparamCocycle φ τ₁ x t) x) = φ (reparamCocycle φ τ₂ (ψ x) t) (ψ x) := by
  simpa only [timeChangedFlow_def] using hconj

/-- Converse cohomology transfer identity: if an orbit-shift function $a : X \to \mathbb{R}$ and a
$\varphi$-equivariant map $\Phi : X \to X$ satisfy the aligned reparametrization equation
$a(x) + z_{\tau_2}(\varphi_{a(x)}(\Phi(x)), t) = z_{\tau_1}(x, t) +
a(\varphi_{z_{\tau_1}(x, t)}(x))$ for all $t, x$, then $\tau_1$ and $\tau_2 \circ \Phi$ are
cohomologous via $f(x) = \int_0^{a(x)} \tau_2(\varphi_s(\Phi(x)))\,\mathrm{d}s$. -/
theorem isCohomologousVia_of_conjugacy_shift {φ : ℝ → X → X} (hφ : IsOneParamFlow φ)
    {τ₁ τ₂ : X → ℝ} {c₁ d₁ d₂ : ℝ} (hc₁ : 0 < c₁) (hd₁ : 0 < d₁)
    (hlow₁ : ∀ y, c₁ ≤ τ₁ y)
    (hlow₂ : ∀ y, d₁ ≤ τ₂ y) (hhigh₂ : ∀ y, τ₂ y ≤ d₂)
    (hcont₁ : ∀ y, Continuous fun u ↦ τ₁ (φ u y))
    (hcont₂ : ∀ y, Continuous fun u ↦ τ₂ (φ u y))
    {Φ : X → X} (hΦ : ∀ s x, Φ (φ s x) = φ s (Φ x)) {a : X → ℝ}
    (halign : ∀ (t : ℝ) (x : X),
      a x + reparamCocycle φ τ₂ (φ (a x) (Φ x)) t =
        reparamCocycle φ τ₁ x t + a (φ (reparamCocycle φ τ₁ x t) x)) :
    IsCohomologousVia φ τ₁ (fun x ↦ τ₂ (Φ x))
      (fun x ↦ timeChangeCocycle φ τ₂ (Φ x) (a x)) := by
  intro s x
  set t := timeChangeCocycle φ τ₁ x s
  have hz₁ : reparamCocycle φ τ₁ x t = s :=
    reparamCocycle_timeChangeCocycle φ hc₁ hlow₁ x (hcont₁ x) s
  have hal := halign t x
  rw [hz₁] at hal
  set z₂ := reparamCocycle φ τ₂ (φ (a x) (Φ x)) t
  have hsub : timeChangeCocycle φ (fun y ↦ τ₁ y - τ₂ (Φ y)) x s =
      timeChangeCocycle φ τ₁ x s - timeChangeCocycle φ τ₂ (Φ x) s := by
    rw [timeChangeCocycle_def, timeChangeCocycle_def, timeChangeCocycle_def,
      intervalIntegral.integral_sub ((hcont₁ x).intervalIntegrable 0 s)
        (((hcont₂ (Φ x)).congr fun u ↦ by rw [hΦ u x]).intervalIntegrable 0 s)]
    congr 1
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    rw [hΦ u x]
  have h1 : timeChangeCocycle φ τ₂ (Φ x) (a x + z₂) =
      timeChangeCocycle φ τ₂ (Φ x) (a x) + t := by
    rw [timeChangeCocycle_add hφ τ₂ (Φ x) (a x) z₂
      ((hcont₂ (Φ x)).intervalIntegrable 0 (a x))
      ((hcont₂ (Φ x)).intervalIntegrable (a x) (a x + z₂)),
      timeChangeCocycle_reparamCocycle φ hd₁ hlow₂ hhigh₂ (φ (a x) (Φ x))
        (hcont₂ (φ (a x) (Φ x))) t]
  have h2 : timeChangeCocycle φ τ₂ (Φ x) (s + a (φ s x)) =
      timeChangeCocycle φ τ₂ (Φ x) s + timeChangeCocycle φ τ₂ (Φ (φ s x)) (a (φ s x)) := by
    rw [timeChangeCocycle_add hφ τ₂ (Φ x) s (a (φ s x))
      ((hcont₂ (Φ x)).intervalIntegrable 0 s)
      ((hcont₂ (Φ x)).intervalIntegrable s (s + a (φ s x))), hΦ s x]
  rw [hal] at h1
  rw [hsub]
  linarith

end ShiftCohomologyAndTransferConjugacy

section Witnesses

/-- Nontrivial positive witness for `IsL1Cohomologous` and `IsMeasurablyCohomologous`: any
observable is $L^1$-cohomologous to itself on `ℝ` with `Measure.dirac 0`. -/
theorem exists_nontrivial_isL1Cohomologous :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (φ : ℝ → X → X) (μ : Measure X)
      (τ₁ τ₂ : X → ℝ), IsProbabilityMeasure μ ∧ IsL1Cohomologous φ μ τ₁ τ₂ :=
  ⟨ℝ, inferInstance, inferInstance, fun _ x ↦ x, Measure.dirac 0, fun _ ↦ 1, fun _ ↦ 1,
    inferInstance, isL1Cohomologous_refl _ _ _⟩

/-- Nontrivial positive witness for `IsMeasurablyCohomologous`. -/
theorem exists_nontrivial_isMeasurablyCohomologous :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (φ : ℝ → X → X) (μ : Measure X)
      (τ₁ τ₂ : X → ℝ), IsProbabilityMeasure μ ∧ IsMeasurablyCohomologous φ μ τ₁ τ₂ := by
  obtain ⟨X, hnt, hm, φ, μ, τ₁, τ₂, hprob, hL1⟩ := exists_nontrivial_isL1Cohomologous
  exact ⟨X, hnt, hm, φ, μ, τ₁, τ₂, hprob, hL1.to_isMeasurablyCohomologous⟩

/-- Nontrivial negative witness for `IsMeasurablyCohomologous`: under the trivial flow on `ℝ`
equipped with `Measure.dirac 0`, the constant functions $1$ and $0$ are not measurably
cohomologous (and hence not $L^1$-cohomologous). -/
theorem exists_nontrivial_not_isMeasurablyCohomologous :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (φ : ℝ → X → X) (μ : Measure X)
      (τ₁ τ₂ : X → ℝ), IsProbabilityMeasure μ ∧ ¬ IsMeasurablyCohomologous φ μ τ₁ τ₂ := by
  refine ⟨ℝ, inferInstance, inferInstance, fun _ x ↦ x, Measure.dirac 0,
    fun _ ↦ 1, fun _ ↦ 0, inferInstance, fun h ↦ ?_⟩
  rcases h with ⟨f, hf_meas, hf_coh⟩
  have h1 := hf_coh 1
  have hm : MeasurableSet {x : ℝ | timeChangeCocycle (fun _ y ↦ y) (fun _ ↦ (1 : ℝ) - 0) x 1 =
      f x - f x} := by
    have hconst : Measurable fun x : ℝ ↦
        timeChangeCocycle (fun _ y ↦ y) (fun _ ↦ (1 : ℝ) - 0) x 1 := by
      simp [timeChangeCocycle_const]
    exact measurableSet_eq_fun hconst (hf_meas.sub hf_meas)
  rw [ae_dirac_iff hm] at h1
  simp [timeChangeCocycle_const] at h1

/-- Nontrivial negative witness for `IsL1Cohomologous`. -/
theorem exists_nontrivial_not_isL1Cohomologous :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (φ : ℝ → X → X) (μ : Measure X)
      (τ₁ τ₂ : X → ℝ), IsProbabilityMeasure μ ∧ ¬ IsL1Cohomologous φ μ τ₁ τ₂ := by
  obtain ⟨X, hnt, hm, φ, μ, τ₁, τ₂, hprob, hnot⟩ := exists_nontrivial_not_isMeasurablyCohomologous
  exact ⟨X, hnt, hm, φ, μ, τ₁, τ₂, hprob, fun hL1 ↦ hnot hL1.to_isMeasurablyCohomologous⟩

/-- Nontrivial positive witness for `IsL2Cohomologous`. -/
theorem exists_nontrivial_isL2Cohomologous :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (φ : ℝ → X → X) (μ : Measure X)
      (τ₁ τ₂ : X → ℝ), IsProbabilityMeasure μ ∧ IsL2Cohomologous φ μ τ₁ τ₂ :=
  ⟨ℝ, inferInstance, inferInstance, fun _ x ↦ x, Measure.dirac 0, fun _ ↦ 1, fun _ ↦ 1,
    inferInstance, isL2Cohomologous_refl _ _ _⟩

/-- Nontrivial negative witness for `IsL2Cohomologous`. -/
theorem exists_nontrivial_not_isL2Cohomologous :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (φ : ℝ → X → X) (μ : Measure X)
      (τ₁ τ₂ : X → ℝ), IsProbabilityMeasure μ ∧ ¬ IsL2Cohomologous φ μ τ₁ τ₂ := by
  obtain ⟨X, hnt, hm, φ, μ, τ₁, τ₂, hprob, hnot⟩ := exists_nontrivial_not_isL1Cohomologous
  exact ⟨X, hnt, hm, φ, μ, τ₁, τ₂, hprob, fun hL2 ↦ hnot hL2.to_isL1Cohomologous⟩

/-- Nontrivial positive witness for `IsCohomologousVia`. -/
theorem exists_nontrivial_isCohomologousVia :
    ∃ (X : Type) (_ : Nontrivial X) (φ : ℝ → X → X) (τ₁ τ₂ f : X → ℝ),
      IsCohomologousVia φ τ₁ τ₂ f :=
  ⟨ℝ, inferInstance, fun _ x ↦ x, fun _ ↦ 0, fun _ ↦ 0, fun _ ↦ 0,
    fun _ _ ↦ by simp [timeChangeCocycle_def]⟩

/-- Nontrivial negative witness for `IsCohomologousVia`. -/
theorem exists_nontrivial_not_isCohomologousVia :
    ∃ (X : Type) (_ : Nontrivial X) (φ : ℝ → X → X) (τ₁ τ₂ f : X → ℝ),
      ¬ IsCohomologousVia φ τ₁ τ₂ f := by
  refine ⟨ℝ, inferInstance, fun _ x ↦ x, fun _ ↦ 1, fun _ ↦ 0, fun _ ↦ 0, fun h ↦ ?_⟩
  have h1 := h 1 0
  simp [timeChangeCocycle_const] at h1

/-- Nontrivial positive witness for `IsAECohomologousVia`. -/
theorem exists_nontrivial_isAECohomologousVia :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (φ : ℝ → X → X) (μ : Measure X)
      (τ₁ τ₂ f : X → ℝ), IsProbabilityMeasure μ ∧ IsAECohomologousVia φ μ τ₁ τ₂ f :=
  ⟨ℝ, inferInstance, inferInstance, fun _ x ↦ x, Measure.dirac 0, fun _ ↦ 0, fun _ ↦ 0,
    fun _ ↦ 0, inferInstance,
    fun _ ↦ Filter.Eventually.of_forall fun _ ↦ by simp [timeChangeCocycle_def]⟩

/-- Nontrivial negative witness for `IsAECohomologousVia`. -/
theorem exists_nontrivial_not_isAECohomologousVia :
    ∃ (X : Type) (_ : Nontrivial X) (_ : MeasurableSpace X) (φ : ℝ → X → X) (μ : Measure X)
      (τ₁ τ₂ f : X → ℝ), IsProbabilityMeasure μ ∧ ¬ IsAECohomologousVia φ μ τ₁ τ₂ f := by
  refine ⟨ℝ, inferInstance, inferInstance, fun _ x ↦ x, Measure.dirac 0, fun _ ↦ 1, fun _ ↦ 0,
    fun _ ↦ 0, inferInstance, fun h ↦ ?_⟩
  have h1 := h 1
  have hm : MeasurableSet {x : ℝ | timeChangeCocycle (fun _ y ↦ y) (fun _ ↦ (1 : ℝ) - 0) x 1 =
      (0 : ℝ) - 0} := by
    simp [timeChangeCocycle_const]
  rw [ae_dirac_iff hm] at h1
  simp [timeChangeCocycle_const] at h1

/-- Nontrivial positive witness for `IsOrbitDiffCohomologous`. -/
theorem exists_nontrivial_isOrbitDiffCohomologous :
    ∃ (X : Type) (_ : Nontrivial X) (φ : ℝ → X → X) (τ₁ τ₂ : X → ℝ),
      IsOrbitDiffCohomologous φ τ₁ τ₂ :=
  ⟨ℝ, inferInstance, fun _ x ↦ x, fun _ ↦ 0, fun _ ↦ 0,
    ⟨fun _ ↦ 0, fun _ ↦ by simpa [hasFlowDerivAt_iff] using hasDerivAt_const (0 : ℝ) (0 : ℝ)⟩⟩

/-- Nontrivial negative witness for `IsOrbitDiffCohomologous`. -/
theorem exists_nontrivial_not_isOrbitDiffCohomologous :
    ∃ (X : Type) (_ : Nontrivial X) (φ : ℝ → X → X) (τ₁ τ₂ : X → ℝ),
      ¬ IsOrbitDiffCohomologous φ τ₁ τ₂ := by
  refine ⟨ℝ, inferInstance, fun _ x ↦ x, fun _ ↦ 1, fun _ ↦ 0, fun ⟨f, hf⟩ ↦ ?_⟩
  have h0 : HasDerivAt (fun _ : ℝ ↦ f 0) ((1 : ℝ) - 0) 0 := (hasFlowDerivAt_iff.1 (hf 0))
  have h1 : (1 : ℝ) - 0 = 0 := h0.unique (hasDerivAt_const (0 : ℝ) (f 0))
  norm_num at h1

end Witnesses

end PaperLib.Dynamics
