module

public import PaperLib.Dynamics.PeriodicPts.FlowPeriod
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Circle Orbit Homeomorphisms and Trajectory Averaging

This module establishes the canonical circle orbit quotient map, bijection, and homeomorphism
$\mathbb{R} / T \mathbb{Z} \simeq_t \mathcal{O}(x)$ for periodic $\mathbb{R}$-flows, Bochner
interval-integral trajectory averaging along periodic orbits, and Epstein reparametrized circle
actions.

## Main declarations
- `Dynamics.leafCircleQuotientMap`, `Dynamics.leafCircleEquiv`, `Dynamics.leafCircleHomeomorph`:
  descended circle quotient map, canonical bijection, and canonical homeomorphism onto a periodic
  flow orbit.
- `Dynamics.trajDeriv`, `Dynamics.averageTrajectory`, `Dynamics.averageTrajectory_flow`,
  `Dynamics.trajDeriv_averageTrajectory`: directional derivative along a flow and Bochner
  trajectory averaging over variable periods.
- `Dynamics.reparamFlow`, `Dynamics.reparamCircleAct`, `Dynamics.reparamCircleAct_zero`,
  `Dynamics.reparamCircleAct_add`,
  `Dynamics.isMinimalPeriod_of_reparamCircleAct_trivial_stabilizer`: Epstein reparametrized circle
  action and minimal-period criterion from trivial circle stabilizer.

## Source correspondence
- Section `\label{sec:periodic_flow_circle_orbit}`: `Dynamics.leafCircleHomeomorph`,
  `Dynamics.averageTrajectory`, `Dynamics.reparamCircleAct`
- Theorem `\label{thm:circle_orbit_homeomorphism}`: `Dynamics.compactSpace_addCircle_of_pos`,
  `Dynamics.leafCircleQuotientMap`, `Dynamics.leafCircleQuotientMap_coe`,
  `Dynamics.leafCircleQuotientMap_def`, `Dynamics.continuous_leafCircleQuotientMap`,
  `Dynamics.leafCircleQuotientMap_bijective`, `Dynamics.leafCircleEquiv`,
  `Dynamics.leafCircleEquiv_apply`, `Dynamics.leafCircleEquiv_def`,
  `Dynamics.leafCircleEquiv_coe`, `Dynamics.leafCircleEquiv_symm_apply`,
  `Dynamics.leafCircleHomeomorph`, `Dynamics.leafCircleHomeomorph_apply`,
  `Dynamics.leafCircleHomeomorph_def`, `Dynamics.leafCircleHomeomorph_toEquiv`,
  `Dynamics.leafCircleHomeomorph_coe`, `Dynamics.leafCircleHomeomorph_symm_apply`,
  `Dynamics.nonempty_homeomorph_flowOrbit_addCircleTranslationFlow`
- Theorem `\label{thm:bochner_orbit_averaging_and_epstein_circle_action}`: `Dynamics.trajDeriv`,
  `Dynamics.trajDeriv_apply`, `Dynamics.trajDeriv_def`,
  `Dynamics.hasDerivAt_of_flow_invariant`, `Dynamics.trajDeriv_eq_zero_of_flow_invariant`,
  `Dynamics.averageTrajectory`, `Dynamics.averageTrajectory_apply`,
  `Dynamics.averageTrajectory_def`, `Dynamics.averageTrajectory_of_eq_zero`,
  `Dynamics.averageTrajectory_flow`, `Dynamics.hasDerivAt_averageTrajectory_flow`,
  `Dynamics.trajDeriv_averageTrajectory`, `Dynamics.averageTrajectory_pos`,
  `Dynamics.averageTrajectory_const`, `Dynamics.reparamFlow`, `Dynamics.reparamFlow_apply`,
  `Dynamics.reparamFlow_def`, `Dynamics.periodic_reparamFlow`, `Dynamics.reparamCircleAct`,
  `Dynamics.reparamCircleAct_coe`, `Dynamics.reparamCircleAct_def`,
  `Dynamics.reparamCircleAct_zero`, `Dynamics.reparamCircleAct_add`,
  `Dynamics.isMinimalPeriod_of_reparamCircleAct_trivial_stabilizer`,
  `Dynamics.addCircleTranslationFlow_zero`, `Dynamics.addCircleTranslationFlow_add`,
  `Dynamics.continuous_addCircleTranslationFlow`,
  `Dynamics.averageTrajectory_pos_addCircleTranslationFlow`,
  `Dynamics.reparamCircleAct_addCircleTranslationFlow`
-/

@[expose] public section

section CircleOrbit

namespace Dynamics

open Set MeasureTheory intervalIntegral

variable {α : Type*}

/-- For any positive period $p > 0$, the additive circle $\mathbb{R} / p \mathbb{Z}$ is a compact
topological space. -/
theorem compactSpace_addCircle_of_pos {p : ℝ} (hp : 0 < p) : CompactSpace (AddCircle p) := by
  have : Fact (0 < p) := Fact.mk hp
  infer_instance

/-- The canonical quotient map $\mathbb{R} / T \mathbb{Z} \to \mathcal{O}(x)$ descended from the
$T$-periodic orbit-valued trajectory $t \mapsto \varphi_t(x)$ when $T$ is a period of $x$ under an
additive $\mathbb{R}$-action $\varphi$. -/
noncomputable def leafCircleQuotientMap {flow : ℝ → α → α}
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ} (h : IsPeriod flow x T) :
    AddCircle T → ↥(flowOrbit flow x) :=
  (h.periodic_flowOrbitTrajectory hadd).lift

/-- Evaluating `Dynamics.leafCircleQuotientMap` on the coset $[t] \in \mathbb{R} / T \mathbb{Z}$
returns the orbit-valued trajectory point $\varphi_t(x) \in \mathcal{O}(x)$. -/
@[simp, grind =]
lemma leafCircleQuotientMap_coe {flow : ℝ → α → α}
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ} (h : IsPeriod flow x T)
    (t : ℝ) : leafCircleQuotientMap hadd h (t : AddCircle T) = flowOrbitTrajectory flow x t :=
  (h.periodic_flowOrbitTrajectory hadd).lift_coe t

/-- Definitional equality for `Dynamics.leafCircleQuotientMap`. -/
lemma leafCircleQuotientMap_def {flow : ℝ → α → α}
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ} (h : IsPeriod flow x T) :
    leafCircleQuotientMap hadd h = (h.periodic_flowOrbitTrajectory hadd).lift := rfl

/-- Continuity of the descended circle quotient map $\mathbb{R} / T \mathbb{Z} \to \mathcal{O}(x)$
whenever $t \mapsto \varphi_t(x)$ is continuous. -/
theorem continuous_leafCircleQuotientMap [TopologicalSpace α] {flow : ℝ → α → α}
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ} (h : IsPeriod flow x T)
    (hcont : Continuous (fun t : ℝ ↦ flow t x)) : Continuous (leafCircleQuotientMap hadd h) :=
  continuous_coinduced_dom.mpr (hcont.subtype_mk (fun t ↦ ⟨t, rfl⟩))

/-- Bijectivity of the descended circle quotient map $\mathbb{R} / T \mathbb{Z} \to \mathcal{O}(x)$
when $T$ is the minimal positive period of $x$. -/
theorem leafCircleQuotientMap_bijective {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ}
    (hmin : IsMinimalPeriod flow x T) :
    Function.Bijective (leafCircleQuotientMap hadd hmin.isPeriod) := by
  refine ⟨fun θ₁ θ₂ hθ ↦ ?_, fun ⟨_, t, rfl⟩ ↦ ⟨(t : AddCircle T),
    leafCircleQuotientMap_coe hadd hmin.isPeriod t⟩⟩
  induction θ₁ using QuotientAddGroup.induction_on with | _ s =>
  induction θ₂ using QuotientAddGroup.induction_on with | _ t =>
  obtain ⟨k, hk⟩ := (hmin.flow_eq_flow_iff hzero hadd s t).mp
    (by simpa only [leafCircleQuotientMap_coe, Subtype.ext_iff, flowOrbitTrajectory_apply] using hθ)
  refine (QuotientAddGroup.eq.trans AddSubgroup.mem_zmultiples_iff).mpr ⟨-k, ?_⟩
  rw [zsmul_eq_mul, Int.cast_neg]
  linarith

/-- Canonical bijection $\mathbb{R} / T \mathbb{Z} \simeq \mathcal{O}(x)$ onto the orbit of $x$
when $T$ is the minimal positive period of $x$ under $\varphi$. -/
noncomputable def leafCircleEquiv {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ}
    (hmin : IsMinimalPeriod flow x T) : AddCircle T ≃ ↥(flowOrbit flow x) :=
  Equiv.ofBijective (leafCircleQuotientMap hadd hmin.isPeriod)
    (leafCircleQuotientMap_bijective hzero hadd hmin)

/-- Pointwise evaluation of `Dynamics.leafCircleEquiv` as `Dynamics.leafCircleQuotientMap`. -/
@[simp, grind =]
lemma leafCircleEquiv_apply {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ}
    (hmin : IsMinimalPeriod flow x T) (θ : AddCircle T) :
    leafCircleEquiv hzero hadd hmin θ = leafCircleQuotientMap hadd hmin.isPeriod θ := rfl

/-- Definitional equality for `Dynamics.leafCircleEquiv`. -/
lemma leafCircleEquiv_def {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ}
    (hmin : IsMinimalPeriod flow x T) :
    leafCircleEquiv hzero hadd hmin =
      Equiv.ofBijective (leafCircleQuotientMap hadd hmin.isPeriod)
        (leafCircleQuotientMap_bijective hzero hadd hmin) := rfl

/-- Evaluation of the canonical bijection $\mathbb{R} / T \mathbb{Z} \simeq \mathcal{O}(x)$ on the
coset $[t]$ of $t \in \mathbb{R}$. -/
lemma leafCircleEquiv_coe {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ}
    (hmin : IsMinimalPeriod flow x T) (t : ℝ) :
    leafCircleEquiv hzero hadd hmin (t : AddCircle T) = flowOrbitTrajectory flow x t := by
  simp

/-- Inverse evaluation of the canonical bijection $\mathbb{R} / T \mathbb{Z} \simeq \mathcal{O}(x)$
sending $\varphi_t(x) \in \mathcal{O}(x)$ to $[t] \in \mathbb{R} / T \mathbb{Z}$. -/
@[simp, grind =]
lemma leafCircleEquiv_symm_apply {flow : ℝ → α → α} (hzero : ∀ x, flow 0 x = x)
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α} {T : ℝ}
    (hmin : IsMinimalPeriod flow x T) (t : ℝ) :
    (leafCircleEquiv hzero hadd hmin).symm (flowOrbitTrajectory flow x t) = (t : AddCircle T) :=
  (leafCircleEquiv hzero hadd hmin).symm_apply_eq.mpr (leafCircleEquiv_coe hzero hadd hmin t).symm

/-- Canonical homeomorphism $\mathbb{R} / T \mathbb{Z} \simeq_t \mathcal{O}(x)$ onto a periodic
orbit in a Hausdorff topological space when $T$ is the minimal positive period of $x$ and
$t \mapsto \varphi_t(x)$ is continuous. -/
noncomputable def leafCircleHomeomorph [TopologicalSpace α] [T2Space α] {flow : ℝ → α → α}
    (hzero : ∀ x, flow 0 x = x) (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x))
    {x : α} {T : ℝ} (hmin : IsMinimalPeriod flow x T) (hcont : Continuous (fun t : ℝ ↦ flow t x)) :
    AddCircle T ≃ₜ ↥(flowOrbit flow x) :=
  have : CompactSpace (AddCircle T) := compactSpace_addCircle_of_pos hmin.pos
  (continuous_leafCircleQuotientMap hadd hmin.isPeriod hcont).homeoOfEquivCompactToT2
    (f := leafCircleEquiv hzero hadd hmin)

/-- Pointwise evaluation of `Dynamics.leafCircleHomeomorph` as `Dynamics.leafCircleQuotientMap`. -/
@[simp, grind =]
lemma leafCircleHomeomorph_apply [TopologicalSpace α] [T2Space α] {flow : ℝ → α → α}
    (hzero : ∀ x, flow 0 x = x) (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α}
    {T : ℝ} (hmin : IsMinimalPeriod flow x T) (hcont : Continuous (fun t : ℝ ↦ flow t x))
    (θ : AddCircle T) : leafCircleHomeomorph hzero hadd hmin hcont θ =
      leafCircleQuotientMap hadd hmin.isPeriod θ := rfl

/-- Definitional equality for `Dynamics.leafCircleHomeomorph`. -/
lemma leafCircleHomeomorph_def [TopologicalSpace α] [T2Space α] {flow : ℝ → α → α}
    (hzero : ∀ x, flow 0 x = x) (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α}
    {T : ℝ} (hmin : IsMinimalPeriod flow x T) (hcont : Continuous (fun t : ℝ ↦ flow t x)) :
    leafCircleHomeomorph hzero hadd hmin hcont =
      have : CompactSpace (AddCircle T) := compactSpace_addCircle_of_pos hmin.pos
      (continuous_leafCircleQuotientMap hadd hmin.isPeriod hcont).homeoOfEquivCompactToT2
        (f := leafCircleEquiv hzero hadd hmin) := rfl

/-- The underlying bijection of `Dynamics.leafCircleHomeomorph` is `Dynamics.leafCircleEquiv`. -/
@[simp, grind =]
lemma leafCircleHomeomorph_toEquiv [TopologicalSpace α] [T2Space α] {flow : ℝ → α → α}
    (hzero : ∀ x, flow 0 x = x) (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α}
    {T : ℝ} (hmin : IsMinimalPeriod flow x T) (hcont : Continuous (fun t : ℝ ↦ flow t x)) :
    (leafCircleHomeomorph hzero hadd hmin hcont).toEquiv = leafCircleEquiv hzero hadd hmin := rfl

/-- Evaluation of the canonical homeomorphism $\mathbb{R} / T \mathbb{Z} \simeq_t \mathcal{O}(x)$
on the coset $[t]$ of $t \in \mathbb{R}$. -/
lemma leafCircleHomeomorph_coe [TopologicalSpace α] [T2Space α] {flow : ℝ → α → α}
    (hzero : ∀ x, flow 0 x = x) (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α}
    {T : ℝ} (hmin : IsMinimalPeriod flow x T) (hcont : Continuous (fun t : ℝ ↦ flow t x))
    (t : ℝ) :
    leafCircleHomeomorph hzero hadd hmin hcont (t : AddCircle T) =
      flowOrbitTrajectory flow x t := by
  simp

/-- Inverse evaluation of the canonical homeomorphism
$\mathbb{R} / T \mathbb{Z} \simeq_t \mathcal{O}(x)$ sending $\varphi_t(x) \in \mathcal{O}(x)$ to
$[t] \in \mathbb{R} / T \mathbb{Z}$. -/
@[simp, grind =]
lemma leafCircleHomeomorph_symm_apply [TopologicalSpace α] [T2Space α] {flow : ℝ → α → α}
    (hzero : ∀ x, flow 0 x = x) (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {x : α}
    {T : ℝ} (hmin : IsMinimalPeriod flow x T) (hcont : Continuous (fun t : ℝ ↦ flow t x))
    (t : ℝ) :
    (leafCircleHomeomorph hzero hadd hmin hcont).symm (flowOrbitTrajectory flow x t) =
      (t : AddCircle T) :=
  (leafCircleHomeomorph hzero hadd hmin hcont).symm_apply_eq.mpr
    (leafCircleHomeomorph_coe hzero hadd hmin hcont t).symm

/-- The directional derivative $\left.\frac{d}{dt}\right|_{t=0} f(\varphi_t(x))$ of
$f : \alpha \to \mathbb{R}$ along $\varphi$ at $x \in \alpha$. -/
noncomputable def trajDeriv (flow : ℝ → α → α) (f : α → ℝ) (x : α) : ℝ :=
  deriv (fun t : ℝ ↦ f (flow t x)) 0

/-- Pointwise evaluation of `Dynamics.trajDeriv`. -/
@[simp, grind =]
lemma trajDeriv_apply (flow : ℝ → α → α) (f : α → ℝ) (x : α) :
    trajDeriv flow f x = deriv (fun t : ℝ ↦ f (flow t x)) 0 := rfl

/-- Definitional equality for `Dynamics.trajDeriv`. -/
lemma trajDeriv_def (flow : ℝ → α → α) (f : α → ℝ) :
    trajDeriv flow f = fun x ↦ deriv (fun t : ℝ ↦ f (flow t x)) 0 := rfl

/-- Differentiability at $0$ with derivative $0$ for a function constant along the trajectory of
$x$. -/
theorem hasDerivAt_of_flow_invariant {flow : ℝ → α → α} {f : α → ℝ} {x : α}
    (hinv : ∀ t : ℝ, f (flow t x) = f x) :
    HasDerivAt (fun t : ℝ ↦ f (flow t x)) 0 0 := by
  rw [funext hinv]
  exact hasDerivAt_const 0 (f x)

/-- Vanishing directional derivative along $\varphi$ at $x$ for a function constant along the
trajectory of $x$. -/
theorem trajDeriv_eq_zero_of_flow_invariant {flow : ℝ → α → α} {f : α → ℝ} {x : α}
    (hinv : ∀ t : ℝ, f (flow t x) = f x) : trajDeriv flow f x = 0 :=
  (hasDerivAt_of_flow_invariant hinv).deriv

/-- Bochner interval-integral trajectory average
$\mathcal{A}_T f(x) = T(x)^{-1} \int_0^{T(x)} f(\varphi_t(x))\,dt$ of $f : \alpha \to \mathbb{R}$
along $\varphi$ over $[0, T(x)]$. -/
noncomputable def averageTrajectory (flow : ℝ → α → α) (T : α → ℝ) (f : α → ℝ) (x : α) : ℝ :=
  (T x)⁻¹ * ∫ t in (0 : ℝ)..(T x), f (flow t x)

/-- Pointwise evaluation of `Dynamics.averageTrajectory`. -/
@[simp, grind =]
lemma averageTrajectory_apply (flow : ℝ → α → α) (T : α → ℝ) (f : α → ℝ) (x : α) :
    averageTrajectory flow T f x = (T x)⁻¹ * ∫ t in (0 : ℝ)..(T x), f (flow t x) := rfl

/-- Definitional equality for `Dynamics.averageTrajectory`. -/
lemma averageTrajectory_def (flow : ℝ → α → α) (T : α → ℝ) (f : α → ℝ) :
    averageTrajectory flow T f = fun x ↦ (T x)⁻¹ * ∫ t in (0 : ℝ)..(T x), f (flow t x) := rfl

/-- When $T(x) = 0$, the Bochner trajectory average `Dynamics.averageTrajectory` at $x$ vanishes. -/
theorem averageTrajectory_of_eq_zero {flow : ℝ → α → α} {T : α → ℝ} (f : α → ℝ) {x : α}
    (hT : T x = 0) : averageTrajectory flow T f x = 0 := by
  simp [hT]

/-- Flow invariance of the Bochner trajectory average when $\varphi_{T(x)}(x) = x$ and
$T(\varphi_s(x)) = T(x)$ along the flow. -/
theorem averageTrajectory_flow {flow : ℝ → α → α}
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {T : α → ℝ}
    (hper : ∀ x, flow (T x) x = x) (hT_flow : ∀ (s : ℝ) (x : α), T (flow s x) = T x)
    (f : α → ℝ) (x : α) (s : ℝ) :
    averageTrajectory flow T f (flow s x) = averageTrajectory flow T f x := by
  have hper_f : Function.Periodic (fun t : ℝ ↦ f (flow t x)) (T x) :=
    ((isPeriod_iff.mpr (hper x)).periodic hadd).comp f
  have hshift : (∫ t in (0 : ℝ)..(T x), f (flow t (flow s x))) =
      ∫ t in s..(s + T x), f (flow t x) := by
    simp_rw [← hadd, integral_comp_add_right (fun t : ℝ ↦ f (flow t x)) s, zero_add,
      add_comm (T x) s]
  simpa only [averageTrajectory_apply, hT_flow s x, hshift, zero_add] using
    congrArg ((T x)⁻¹ * ·) (hper_f.intervalIntegral_add_eq s 0)

/-- Differentiability at $0$ with derivative $0$ of the Bochner trajectory average along the
flow. -/
theorem hasDerivAt_averageTrajectory_flow {flow : ℝ → α → α}
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {T : α → ℝ}
    (hper : ∀ x, flow (T x) x = x) (hT_flow : ∀ (s : ℝ) (x : α), T (flow s x) = T x)
    (f : α → ℝ) (x : α) :
    HasDerivAt (fun s : ℝ ↦ averageTrajectory flow T f (flow s x)) 0 0 :=
  hasDerivAt_of_flow_invariant (averageTrajectory_flow hadd hper hT_flow f x)

/-- Vanishing of the directional derivative of the Bochner trajectory average along the flow. -/
theorem trajDeriv_averageTrajectory {flow : ℝ → α → α}
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {T : α → ℝ}
    (hper : ∀ x, flow (T x) x = x) (hT_flow : ∀ (s : ℝ) (x : α), T (flow s x) = T x)
    (f : α → ℝ) (x : α) :
    trajDeriv flow (averageTrajectory flow T f) x = 0 :=
  trajDeriv_eq_zero_of_flow_invariant (averageTrajectory_flow hadd hper hT_flow f x)

/-- Positivity of the Bochner trajectory average of a function that is continuous and strictly
positive along the trajectory of $x$ over a positive period $T(x) > 0$. -/
theorem averageTrajectory_pos {flow : ℝ → α → α} {T : α → ℝ} {f : α → ℝ} {x : α} (hT : 0 < T x)
    (hcont : Continuous (fun t : ℝ ↦ f (flow t x))) (hpos : ∀ t : ℝ, 0 < f (flow t x)) :
    0 < averageTrajectory flow T f x :=
  mul_pos (inv_pos.mpr hT) (intervalIntegral.integral_pos hT hcont.continuousOn
    (fun t _ ↦ (hpos t).le) ⟨0, left_mem_Icc.mpr hT.le, hpos 0⟩)

/-- Averaging a constant function $f \equiv c$ over a nonzero period $T(x) \neq 0$ returns $c$. -/
theorem averageTrajectory_const {flow : ℝ → α → α} {T : α → ℝ} {x : α} (hT : T x ≠ 0) (c : ℝ) :
    averageTrajectory flow T (fun _ ↦ c) x = c := by
  rw [averageTrajectory_apply, intervalIntegral.integral_const, sub_zero, smul_eq_mul,
    inv_mul_cancel_left₀ hT]

/-- The Epstein reparametrized map $\psi_s(x) = \varphi_{(s / T_0) T(x)}(x)$. -/
noncomputable def reparamFlow (flow : ℝ → α → α) (T : α → ℝ) (T₀ : ℝ) (s : ℝ) (x : α) : α :=
  flow ((s / T₀) * T x) x

/-- Pointwise evaluation of `Dynamics.reparamFlow`. -/
@[simp, grind =]
lemma reparamFlow_apply (flow : ℝ → α → α) (T : α → ℝ) (T₀ : ℝ) (s : ℝ) (x : α) :
    reparamFlow flow T T₀ s x = flow ((s / T₀) * T x) x := rfl

/-- Definitional equality for `Dynamics.reparamFlow`. -/
lemma reparamFlow_def (flow : ℝ → α → α) (T : α → ℝ) (T₀ : ℝ) :
    reparamFlow flow T T₀ = fun s x ↦ flow ((s / T₀) * T x) x := rfl

/-- For any nonzero reference period $T_0 \neq 0$, the Epstein reparametrized map
$\psi_s(x) = \varphi_{(s / T_0) T(x)}(x)$ is $T_0$-periodic in $s$ whenever
$\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$ and $\varphi_{T(y)}(y) = y$. -/
lemma periodic_reparamFlow {flow : ℝ → α → α} (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x))
    {T : α → ℝ} (hper : ∀ x, flow (T x) x = x) {T₀ : ℝ} (hT₀ : T₀ ≠ 0) (x : α) :
    Function.Periodic (fun s : ℝ ↦ reparamFlow flow T T₀ s x) T₀ := fun s ↦ by
  simp only [reparamFlow_apply]
  rw [add_div, add_mul, hadd, div_self hT₀, one_mul, hper]

/-- The descended circle action $(\mathbb{R} / T_0 \mathbb{Z}) \times \alpha \to \alpha$ obtained
from the Epstein reparametrized map $\psi_s(x) = \varphi_{(s / T_0) T(x)}(x)$ for $T_0 \neq 0$. -/
noncomputable def reparamCircleAct {flow : ℝ → α → α}
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {T : α → ℝ} (hper : ∀ x, flow (T x) x = x)
    {T₀ : ℝ} (hT₀ : T₀ ≠ 0) (θ : AddCircle T₀) (x : α) : α :=
  (periodic_reparamFlow hadd hper hT₀ x).lift θ

/-- Evaluating `Dynamics.reparamCircleAct` on the coset $[s] \in \mathbb{R} / T_0 \mathbb{Z}$
equals `Dynamics.reparamFlow` at time $s$. -/
@[simp, grind =]
lemma reparamCircleAct_coe {flow : ℝ → α → α} (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x))
    {T : α → ℝ} (hper : ∀ x, flow (T x) x = x) {T₀ : ℝ} (hT₀ : T₀ ≠ 0) (s : ℝ) (x : α) :
    reparamCircleAct hadd hper hT₀ (s : AddCircle T₀) x = reparamFlow flow T T₀ s x :=
  (periodic_reparamFlow hadd hper hT₀ x).lift_coe s

/-- Definitional equality for `Dynamics.reparamCircleAct`. -/
lemma reparamCircleAct_def {flow : ℝ → α → α}
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {T : α → ℝ} (hper : ∀ x, flow (T x) x = x)
    {T₀ : ℝ} (hT₀ : T₀ ≠ 0) (θ : AddCircle T₀) (x : α) :
    reparamCircleAct hadd hper hT₀ θ x = (periodic_reparamFlow hadd hper hT₀ x).lift θ := rfl

/-- Zero-identity law for `Dynamics.reparamCircleAct`: if $\varphi_0(x) = x$, then
$0 \in \mathbb{R} / T_0 \mathbb{Z}$ fixes $x$. -/
@[simp, grind =]
theorem reparamCircleAct_zero {flow : ℝ → α → α}
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {T : α → ℝ} (hper : ∀ x, flow (T x) x = x)
    {T₀ : ℝ} (hT₀ : T₀ ≠ 0) {x : α} (hzero : flow 0 x = x) :
    reparamCircleAct hadd hper hT₀ 0 x = x := by
  rw [← QuotientAddGroup.mk_zero, reparamCircleAct_coe, reparamFlow_apply, zero_div, zero_mul,
    hzero]

/-- Additive circle-action law for `Dynamics.reparamCircleAct`: if $T(\varphi_s(x)) = T(x)$ for
all $s \in \mathbb{R}$, then $\Psi(\theta_1 + \theta_2, x) = \Psi(\theta_1, \Psi(\theta_2, x))$
for all $\theta_1, \theta_2 \in \mathbb{R} / T_0 \mathbb{Z}$. -/
@[grind =]
theorem reparamCircleAct_add {flow : ℝ → α → α}
    (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x)) {T : α → ℝ} (hper : ∀ x, flow (T x) x = x)
    {T₀ : ℝ} (hT₀ : T₀ ≠ 0) {x : α} (hT_flow : ∀ s : ℝ, T (flow s x) = T x)
    (θ₁ θ₂ : AddCircle T₀) :
    reparamCircleAct hadd hper hT₀ (θ₁ + θ₂) x =
      reparamCircleAct hadd hper hT₀ θ₁ (reparamCircleAct hadd hper hT₀ θ₂ x) := by
  induction θ₁ using QuotientAddGroup.induction_on with | _ s₁ =>
  induction θ₂ using QuotientAddGroup.induction_on with | _ s₂ =>
  rw [← QuotientAddGroup.mk_add, reparamCircleAct_coe, reparamCircleAct_coe, reparamCircleAct_coe]
  simp only [reparamFlow_apply, add_div, add_mul, hadd, hT_flow]

/-- Let $\varphi : \mathbb{R} \to \alpha \to \alpha$ satisfy $\varphi_0(y) = y$ and
$\varphi_{s + t}(y) = \varphi_s(\varphi_t(y))$, let $T : \alpha \to \mathbb{R}$ satisfy
$\varphi_{T(y)}(y) = y$ for all $y \in \alpha$, and let $T_0 > 0$. If $x \in \alpha$ satisfies
$T(x) > 0$, admits a minimal positive period under $\varphi$, and has trivial stabilizer in
$\mathbb{R} / T_0 \mathbb{Z}$ under `Dynamics.reparamCircleAct`, then $T(x)$ is the minimal
positive period of $x$. -/
theorem isMinimalPeriod_of_reparamCircleAct_trivial_stabilizer {flow : ℝ → α → α}
    (hzero : ∀ x, flow 0 x = x) (hadd : ∀ s t x, flow (s + t) x = flow s (flow t x))
    {T : α → ℝ} (hper : ∀ x, flow (T x) x = x) {T₀ : ℝ} (hT₀ : 0 < T₀) {x : α}
    (hT_pos : 0 < T x) (hx : HasMinimalPeriod flow x)
    (htriv : ∀ θ : AddCircle T₀, reparamCircleAct hadd hper hT₀.ne' θ x = x → θ = 0) :
    IsMinimalPeriod flow x (T x) := by
  obtain ⟨T_min, hmin⟩ := hasMinimalPeriod_iff.mp hx
  refine hmin.isMinimalPeriod_of_isFlowPeriod_of_forall_div_ne hzero hadd ⟨hT_pos, hper x⟩
    fun m hm hflow ↦ coe_addCircle_ne_zero_of_pos_of_lt (s := T₀ / (m : ℝ))
      (div_pos hT₀ (by positivity)) (div_lt_self hT₀ (Nat.one_lt_cast.mpr (by omega))) (htriv _ ?_)
  rwa [reparamCircleAct_coe, reparamFlow_apply, div_right_comm, div_self hT₀.ne',
    one_div_mul_eq_div]

/-- Zero-time identity for `Dynamics.addCircleTranslationFlow`: translating by $0 \in \mathbb{R}$
fixes every $\theta \in \mathbb{R} / T_0 \mathbb{Z}$. -/
@[grind =]
theorem addCircleTranslationFlow_zero (T₀ : ℝ) (θ : AddCircle T₀) :
    addCircleTranslationFlow T₀ 0 θ = θ := by
  simp

/-- Additive flow law for `Dynamics.addCircleTranslationFlow`: translating by $s + t$ equals
translating by $t$ followed by $s$. -/
theorem addCircleTranslationFlow_add (T₀ s t : ℝ) (θ : AddCircle T₀) :
    addCircleTranslationFlow T₀ (s + t) θ =
      addCircleTranslationFlow T₀ s (addCircleTranslationFlow T₀ t θ) := by
  simp [add_assoc]

/-- Continuity of the trajectory $t \mapsto [t] + \theta$ of `Dynamics.addCircleTranslationFlow`
on $\mathbb{R} / T_0 \mathbb{Z}$. -/
theorem continuous_addCircleTranslationFlow (T₀ : ℝ) (θ : AddCircle T₀) :
    Continuous (fun t : ℝ ↦ addCircleTranslationFlow T₀ t θ) := by
  simp only [addCircleTranslationFlow_apply]
  fun_prop

/-- On the nontrivial circle $\mathbb{R} / T_0 \mathbb{Z}$ ($T_0 > 0$), every orbit of
`Dynamics.addCircleTranslationFlow` is homeomorphic to $\mathbb{R} / T_0 \mathbb{Z}$ via
`Dynamics.leafCircleHomeomorph`. -/
theorem nonempty_homeomorph_flowOrbit_addCircleTranslationFlow {T₀ : ℝ} (hT₀ : 0 < T₀)
    (θ : AddCircle T₀) :
    Nonempty (AddCircle T₀ ≃ₜ ↥(flowOrbit (addCircleTranslationFlow T₀) θ)) :=
  have : Fact (0 < T₀) := Fact.mk hT₀
  ⟨leafCircleHomeomorph (addCircleTranslationFlow_zero T₀) (addCircleTranslationFlow_add T₀)
    (isMinimalPeriod_addCircleTranslationFlow hT₀ θ)
    (continuous_addCircleTranslationFlow T₀ θ)⟩

/-- Positivity witness on the nontrivial circle $\mathbb{R} / T_0 \mathbb{Z}$ ($T_0 > 0$):
averaging a positive constant $c > 0$ along `Dynamics.addCircleTranslationFlow` yields a strictly
positive trajectory average. -/
theorem averageTrajectory_pos_addCircleTranslationFlow {T₀ c : ℝ} (hT₀ : 0 < T₀) (hc : 0 < c)
    (θ : AddCircle T₀) :
    0 < averageTrajectory (addCircleTranslationFlow T₀) (fun _ ↦ T₀) (fun _ ↦ c) θ :=
  averageTrajectory_pos hT₀ continuous_const (fun _ ↦ hc)

/-- On $\mathbb{R} / T_0 \mathbb{Z}$ ($T_0 \neq 0$), the Epstein reparametrized circle action of
`Dynamics.addCircleTranslationFlow` with constant period $T_0$ is group addition
$(\phi, \theta) \mapsto \phi + \theta$. -/
theorem reparamCircleAct_addCircleTranslationFlow {T₀ : ℝ} (hT₀ : T₀ ≠ 0)
    (ϕ θ : AddCircle T₀) :
    reparamCircleAct (addCircleTranslationFlow_add T₀)
      (fun ψ : AddCircle T₀ ↦ by simp : ∀ ψ : AddCircle T₀,
        addCircleTranslationFlow T₀ T₀ ψ = ψ)
      hT₀ ϕ θ = ϕ + θ := by
  induction ϕ using QuotientAddGroup.induction_on with | _ s =>
  rw [reparamCircleAct_coe, reparamFlow_apply, div_mul_cancel₀ s hT₀,
    addCircleTranslationFlow_apply]

end Dynamics

end CircleOrbit
