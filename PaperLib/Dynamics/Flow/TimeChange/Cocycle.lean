module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Dynamics.Flow
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Topology.Order.IntermediateValue

/-!
# Time-Change Cocycles, Reparametrizations, and Invariant Density Measures

This module develops the general theory of time-changes of one-parameter flows on arbitrary phase
spaces: one-parameter flow actions (`IsOneParamFlow`), time-change integral cocycles
$\xi(x, t) = \int_0^t \tau(\varphi_s(x))\,\mathrm{d}s$, inverse reparametrization cocycles
$z(x, t)$ characterized by $\xi(x, z(x, t)) = t$, time-changed flows
$\varphi^\tau_t(x) = \varphi_{z(x, t)}(x)$, and normalized invariant density measures
$\mathrm{d}\mu_\tau = \tau\,\mathrm{d}\mu$.

## Main declarations

- `PaperLib.Dynamics.IsOneParamFlow`, `PaperLib.Dynamics.isOneParamFlow_def`,
  `PaperLib.Dynamics.isOneParamFlow_iff`, `PaperLib.Dynamics.isOneParamFlow_of_addAction`,
  `PaperLib.Dynamics.isOneParamFlow_of_flow`, `PaperLib.Dynamics.exists_nontrivial_isOneParamFlow`,
  `PaperLib.Dynamics.exists_nontrivial_not_isOneParamFlow`: one-parameter flow predicate, bridges to
  `AddAction ℝ X` and `Flow ℝ X`, and nontrivial witnesses.
- `PaperLib.Dynamics.timeChangeCocycle`, `PaperLib.Dynamics.timeChangeCocycle_def`,
  `PaperLib.Dynamics.timeChangeCocycle_zero`, `PaperLib.Dynamics.timeChangeCocycle_add`,
  `PaperLib.Dynamics.hasDerivAt_timeChangeCocycle`,
  `PaperLib.Dynamics.strictMono_timeChangeCocycle`, `PaperLib.Dynamics.bijective_timeChangeCocycle`:
  additive cocycle law, orbit differentiability, linear growth bounds, strict monotonicity, and
  bijectivity.
- `PaperLib.Dynamics.reparamCocycle`, `PaperLib.Dynamics.reparamCocycle_def`,
  `PaperLib.Dynamics.timeChangeCocycle_reparamCocycle`,
  `PaperLib.Dynamics.reparamCocycle_timeChangeCocycle`, `PaperLib.Dynamics.reparamCocycle_zero`,
  `PaperLib.Dynamics.reparamCocycle_add`, `PaperLib.Dynamics.reparamCocycle_lipschitz_bounds`,
  `PaperLib.Dynamics.measurable_reparamCocycle`: inverse reparametrization cocycle, cocycle law,
  two-sided Lipschitz bounds, and measurability.
- `PaperLib.Dynamics.timeChangedFlow`, `PaperLib.Dynamics.timeChangedFlow_def`,
  `PaperLib.Dynamics.timeChangedFlow_zero`, `PaperLib.Dynamics.isOneParamFlow_timeChangedFlow`,
  `PaperLib.Dynamics.measurable_timeChangedFlow`: time-changed one-parameter flow and its group law.
- `PaperLib.Dynamics.timeChangeMeasure`, `PaperLib.Dynamics.timeChangeMeasure_def`,
  `PaperLib.Dynamics.isProbabilityMeasure_timeChangeMeasure`,
  `PaperLib.Dynamics.timeChangeMeasure_eq_zero_iff`,
  `PaperLib.Dynamics.measurePreserving_timeChangedFlow_timeChangeMeasure`: density measure
  $\mathrm{d}\mu_\tau = \tau\,\mathrm{d}\mu$, null-set equivalence, and invariance under the
  time-changed flow.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal Topology

namespace PaperLib.Dynamics

section OneParamFlow

variable {X : Type*}

/-- A map $\varphi : \mathbb{R} \to X \to X$ is a one-parameter flow if $\varphi_0 = \mathrm{id}$
and $\varphi_{s + t}(x) = \varphi_s(\varphi_t(x))$ for all $s, t \in \mathbb{R}$ and $x \in X$. -/
def IsOneParamFlow (φ : ℝ → X → X) : Prop :=
  (∀ x : X, φ 0 x = x) ∧ ∀ (s t : ℝ) (x : X), φ (s + t) x = φ s (φ t x)

/-- Definitional equality for `PaperLib.Dynamics.IsOneParamFlow`. -/
lemma isOneParamFlow_def (φ : ℝ → X → X) :
    IsOneParamFlow φ =
      ((∀ x : X, φ 0 x = x) ∧ ∀ (s t : ℝ) (x : X), φ (s + t) x = φ s (φ t x)) := by
  rfl

/-- Characterization of `PaperLib.Dynamics.IsOneParamFlow`. -/
@[grind =]
lemma isOneParamFlow_iff {φ : ℝ → X → X} :
    IsOneParamFlow φ ↔
      (∀ x : X, φ 0 x = x) ∧ ∀ (s t : ℝ) (x : X), φ (s + t) x = φ s (φ t x) := by
  rfl

lemma IsOneParamFlow.map_zero {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) (x : X) :
    φ 0 x = x :=
  hφ.1 x

lemma IsOneParamFlow.map_add {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) (s t : ℝ) (x : X) :
    φ (s + t) x = φ s (φ t x) :=
  hφ.2 s t x

lemma IsOneParamFlow.map_neg_cancel_left {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) (t : ℝ) (x : X) :
    φ (-t) (φ t x) = x := by
  rw [← hφ.map_add, neg_add_cancel, hφ.map_zero]

lemma IsOneParamFlow.map_neg_cancel_right {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) (t : ℝ)
    (x : X) : φ t (φ (-t) x) = x := by
  rw [← hφ.map_add, add_neg_cancel, hφ.map_zero]

lemma IsOneParamFlow.bijective {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) (t : ℝ) :
    Bijective (φ t) :=
  ⟨Function.LeftInverse.injective (hφ.map_neg_cancel_left t),
    Function.RightInverse.surjective (hφ.map_neg_cancel_right t)⟩

/-- Any additive action `[AddAction ℝ X]` defines a one-parameter flow via `(t, x) ↦ t +ᵥ x`. -/
theorem isOneParamFlow_of_addAction [AddAction ℝ X] :
    IsOneParamFlow (fun (t : ℝ) (x : X) ↦ t +ᵥ x) :=
  ⟨fun x ↦ zero_vadd ℝ x, fun s t x ↦ add_vadd s t x⟩

/-- Any topological flow `ϕ : Flow ℝ X` defines a one-parameter flow. -/
theorem isOneParamFlow_of_flow [TopologicalSpace X] (ϕ : Flow ℝ X) :
    IsOneParamFlow (fun t x ↦ ϕ t x) :=
  ⟨fun x ↦ by simp, fun s t x ↦ ϕ.map_add s t x⟩

/-- The translation action $(t, x) \mapsto t + x$ on $\mathbb{R}$ witnesses `IsOneParamFlow` on a
nontrivial carrier. -/
theorem exists_nontrivial_isOneParamFlow :
    ∃ (X : Type) (_ : Nontrivial X) (φ : ℝ → X → X), IsOneParamFlow φ :=
  ⟨ℝ, inferInstance, fun t x ↦ t + x,
    ⟨fun x ↦ zero_add x, fun s t x ↦ add_assoc s t x⟩⟩

/-- The constant map $(t, x) \mapsto 0$ on $\mathbb{R}$ witnesses `¬ IsOneParamFlow` on a
nontrivial carrier. -/
theorem exists_nontrivial_not_isOneParamFlow :
    ∃ (X : Type) (_ : Nontrivial X) (φ : ℝ → X → X), ¬ IsOneParamFlow φ := by
  refine ⟨ℝ, inferInstance, fun _ _ ↦ (0 : ℝ), fun h ↦ ?_⟩
  have h1 := h.map_zero (1 : ℝ)
  norm_num at h1

end OneParamFlow

section TimeChangeCocycle

variable {X : Type*}

/-- The time-change cocycle $\xi(x, t) = \int_0^t \tau(\varphi_s(x))\,\mathrm{d}s$ associated to a
one-parameter flow $\varphi$ and roof function $\tau : X \to \mathbb{R}$. -/
noncomputable def timeChangeCocycle (φ : ℝ → X → X) (τ : X → ℝ) (x : X) (t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, τ (φ s x)

/-- Definitional equality for `PaperLib.Dynamics.timeChangeCocycle`. -/
lemma timeChangeCocycle_def (φ : ℝ → X → X) (τ : X → ℝ) (x : X) (t : ℝ) :
    timeChangeCocycle φ τ x t = ∫ s in (0 : ℝ)..t, τ (φ s x) := by
  rfl

@[simp, grind =]
lemma timeChangeCocycle_zero (φ : ℝ → X → X) (τ : X → ℝ) (x : X) :
    timeChangeCocycle φ τ x 0 = 0 := by
  simp [timeChangeCocycle_def]

@[simp]
lemma timeChangeCocycle_const (φ : ℝ → X → X) (c : ℝ) (x : X) (t : ℝ) :
    timeChangeCocycle φ (fun _ ↦ c) x t = t * c := by
  simp [timeChangeCocycle_def, intervalIntegral.integral_const, smul_eq_mul]

/-- Additive cocycle identity $\xi(x, s + t) = \xi(x, s) + \xi(\varphi_s(x), t)$ under interval
integrability along the orbit. -/
theorem timeChangeCocycle_add {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) (τ : X → ℝ) (x : X)
    (s t : ℝ) (hs : IntervalIntegrable (fun u ↦ τ (φ u x)) volume 0 s)
    (ht : IntervalIntegrable (fun u ↦ τ (φ u x)) volume s (s + t)) :
    timeChangeCocycle φ τ x (s + t) =
      timeChangeCocycle φ τ x s + timeChangeCocycle φ τ (φ s x) t := by
  rw [timeChangeCocycle_def, timeChangeCocycle_def, timeChangeCocycle_def,
    ← intervalIntegral.integral_add_adjacent_intervals hs ht]
  congr 1
  have hshift : ∫ u in s..(s + t), τ (φ u x) = ∫ u in (0 : ℝ)..t, τ (φ (u + s) x) := by
    have h := intervalIntegral.integral_comp_add_right (fun u ↦ τ (φ u x)) s (a := (0 : ℝ))
      (b := t)
    simpa [zero_add, add_comm] using h.symm
  rw [hshift]
  refine intervalIntegral.integral_congr fun u _ ↦ ?_
  rw [hφ.map_add u s x]

/-- Negation identity for the time-change cocycle:
$\xi(\varphi_t(x), -t) = -\xi(x, t)$. -/
theorem timeChangeCocycle_neg_apply {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) (τ : X → ℝ) (x : X)
    (t : ℝ) (ht : IntervalIntegrable (fun u ↦ τ (φ u x)) volume 0 t) :
    timeChangeCocycle φ τ (φ t x) (-t) = -timeChangeCocycle φ τ x t := by
  have hadd := timeChangeCocycle_add hφ τ x t (-t) ht (by simpa [add_neg_cancel] using ht.symm)
  rw [add_neg_cancel, timeChangeCocycle_zero] at hadd
  linarith

/-- Orbitwise derivative of the time-change cocycle:
$\frac{\mathrm{d}}{\mathrm{d}t}\xi(x, t) = \tau(\varphi_t(x))$ when $s \mapsto \tau(\varphi_s(x))$
is continuous. -/
theorem hasDerivAt_timeChangeCocycle (φ : ℝ → X → X) (τ : X → ℝ) (x : X)
    (hcont : Continuous fun s ↦ τ (φ s x)) (t : ℝ) :
    HasDerivAt (fun s ↦ timeChangeCocycle φ τ x s) (τ (φ t x)) t := by
  simpa only [timeChangeCocycle_def] using
    intervalIntegral.integral_hasDerivAt_right
      (hcont.intervalIntegrable 0 t)
      (hcont.stronglyMeasurableAtFilter volume (𝓝 t))
      hcont.continuousAt

/-- Continuity of $t \mapsto \xi(x, t)$ when $s \mapsto \tau(\varphi_s(x))$ is continuous. -/
theorem continuous_timeChangeCocycle (φ : ℝ → X → X) (τ : X → ℝ) (x : X)
    (hcont : Continuous fun s ↦ τ (φ s x)) :
    Continuous fun t ↦ timeChangeCocycle φ τ x t :=
  continuous_iff_continuousAt.mpr fun t ↦ (hasDerivAt_timeChangeCocycle φ τ x hcont t).continuousAt

/-- Two-sided increment bounds $c_1(b - a) \le \xi(x, b) - \xi(x, a) \le c_2(b - a)$ for
$a \le b$ when $c_1 \le \tau \le c_2$ and $\tau$ is interval-integrable along the orbit. -/
theorem timeChangeCocycle_sub_bounds (φ : ℝ → X → X) {τ : X → ℝ} {c₁ c₂ : ℝ}
    (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂) (x : X) {a b : ℝ} (hab : a ≤ b)
    (h0a : IntervalIntegrable (fun s ↦ τ (φ s x)) volume 0 a)
    (hab_int : IntervalIntegrable (fun s ↦ τ (φ s x)) volume a b) :
    c₁ * (b - a) ≤ timeChangeCocycle φ τ x b - timeChangeCocycle φ τ x a ∧
      timeChangeCocycle φ τ x b - timeChangeCocycle φ τ x a ≤ c₂ * (b - a) := by
  have hdiff : timeChangeCocycle φ τ x b - timeChangeCocycle φ τ x a =
      ∫ s in a..b, τ (φ s x) := by
    rw [timeChangeCocycle_def, timeChangeCocycle_def,
      ← intervalIntegral.integral_add_adjacent_intervals h0a hab_int]
    ring
  rw [hdiff]
  constructor
  · have h := intervalIntegral.integral_mono_on hab intervalIntegrable_const hab_int
      (fun s _ ↦ hlow (φ s x))
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h
  · have h := intervalIntegral.integral_mono_on hab hab_int intervalIntegrable_const
      (fun s _ ↦ hhigh (φ s x))
    simpa [intervalIntegral.integral_const, smul_eq_mul, mul_comm] using h

/-- Linear growth bounds $c_1 t \le \xi(x, t) \le c_2 t$ for $t \ge 0$. -/
theorem timeChangeCocycle_bounds_of_nonneg (φ : ℝ → X → X) {τ : X → ℝ} {c₁ c₂ : ℝ}
    (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂) (x : X) {t : ℝ} (ht : 0 ≤ t)
    (hint : IntervalIntegrable (fun s ↦ τ (φ s x)) volume 0 t) :
    c₁ * t ≤ timeChangeCocycle φ τ x t ∧ timeChangeCocycle φ τ x t ≤ c₂ * t := by
  have h := timeChangeCocycle_sub_bounds φ hlow hhigh x ht IntervalIntegrable.refl hint
  simpa [timeChangeCocycle_zero] using h

/-- Strict monotonicity of $t \mapsto \xi(x, t)$ when $\tau$ is bounded below by $c_1 > 0$ and
orbit-continuous. -/
theorem strictMono_timeChangeCocycle (φ : ℝ → X → X) {τ : X → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ y, c₁ ≤ τ y) (x : X) (hcont : Continuous fun s ↦ τ (φ s x)) :
    StrictMono fun t ↦ timeChangeCocycle φ τ x t := by
  refine strictMono_of_deriv_pos fun t ↦ ?_
  rw [(hasDerivAt_timeChangeCocycle φ τ x hcont t).deriv]
  exact lt_of_lt_of_le hc₁ (hlow (φ t x))

/-- Bijectivity of $t \mapsto \xi(x, t)$ onto $\mathbb{R}$ when $0 < c_1 \le \tau \le c_2$ and
$s \mapsto \tau(\varphi_s(x))$ is continuous. -/
theorem bijective_timeChangeCocycle (φ : ℝ → X → X) {τ : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂) (x : X)
    (hcont : Continuous fun s ↦ τ (φ s x)) :
    Bijective fun t ↦ timeChangeCocycle φ τ x t := by
  have hsm := strictMono_timeChangeCocycle φ hc₁ hlow x hcont
  refine ⟨hsm.injective, fun r ↦ ?_⟩
  have hcont_xi := continuous_timeChangeCocycle φ τ x hcont
  let M : ℝ := (|r| + 1) / c₁
  have hM_pos : 0 < M := div_pos (by positivity) hc₁
  have hle_neg : timeChangeCocycle φ τ x (-M) ≤ r := by
    have hbd := (timeChangeCocycle_sub_bounds φ hlow hhigh x (a := -M) (b := 0)
      (by linarith) (hcont.intervalIntegrable 0 (-M)) (hcont.intervalIntegrable (-M) 0)).1
    rw [timeChangeCocycle_zero] at hbd
    have hmul : c₁ * M = |r| + 1 := mul_div_cancel₀ _ hc₁.ne'
    have hneg : -|r| ≤ r := neg_abs_le r
    linarith
  have hge_pos : r ≤ timeChangeCocycle φ τ x M := by
    have hbd := (timeChangeCocycle_bounds_of_nonneg φ hlow hhigh x hM_pos.le
      (hcont.intervalIntegrable 0 M)).1
    have hmul : c₁ * M = |r| + 1 := mul_div_cancel₀ _ hc₁.ne'
    have habs : r ≤ |r| := le_abs_self r
    linarith
  obtain ⟨t, -, ht⟩ := intermediate_value_Icc (by linarith : -M ≤ M)
    hcont_xi.continuousOn ⟨hle_neg, hge_pos⟩
  exact ⟨t, ht⟩

end TimeChangeCocycle

section ReparamCocycle

variable {X : Type*}

/-- The inverse reparametrization cocycle $z(x, t)$ characterized by $\xi(x, z(x, t)) = t$
whenever $s \mapsto \xi(x, s)$ is bijective. -/
noncomputable def reparamCocycle (φ : ℝ → X → X) (τ : X → ℝ) (x : X) (t : ℝ) : ℝ :=
  Function.invFun (fun s ↦ timeChangeCocycle φ τ x s) t

/-- Definitional equality for `PaperLib.Dynamics.reparamCocycle`. -/
lemma reparamCocycle_def (φ : ℝ → X → X) (τ : X → ℝ) (x : X) (t : ℝ) :
    reparamCocycle φ τ x t = Function.invFun (fun s ↦ timeChangeCocycle φ τ x s) t := by
  rfl

/-- Right-inverse characterization $\xi(x, z(x, t)) = t$ under bounded positive continuous roof. -/
theorem timeChangeCocycle_reparamCocycle (φ : ℝ → X → X) {τ : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂) (x : X)
    (hcont : Continuous fun s ↦ τ (φ s x)) (t : ℝ) :
    timeChangeCocycle φ τ x (reparamCocycle φ τ x t) = t :=
  Function.invFun_eq ((bijective_timeChangeCocycle φ hc₁ hlow hhigh x hcont).2 t)

/-- Left-inverse characterization $z(x, \xi(x, s)) = s$. -/
theorem reparamCocycle_timeChangeCocycle (φ : ℝ → X → X) {τ : X → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ y, c₁ ≤ τ y) (x : X) (hcont : Continuous fun u ↦ τ (φ u x)) (s : ℝ) :
    reparamCocycle φ τ x (timeChangeCocycle φ τ x s) = s :=
  Function.leftInverse_invFun (strictMono_timeChangeCocycle φ hc₁ hlow x hcont).injective s

/-- Uniqueness characterization: $z(x, t) = s \iff \xi(x, s) = t$. -/
theorem reparamCocycle_eq_iff (φ : ℝ → X → X) {τ : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂) (x : X)
    (hcont : Continuous fun u ↦ τ (φ u x)) (t s : ℝ) :
    reparamCocycle φ τ x t = s ↔ timeChangeCocycle φ τ x s = t := by
  constructor
  · rintro rfl
    exact timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh x hcont t
  · rintro rfl
    exact reparamCocycle_timeChangeCocycle φ hc₁ hlow x hcont s

/-- Evaluation at time zero: $z(x, 0) = 0$. -/
theorem reparamCocycle_zero (φ : ℝ → X → X) {τ : X → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ y, c₁ ≤ τ y) (x : X) (hcont : Continuous fun u ↦ τ (φ u x)) :
    reparamCocycle φ τ x 0 = 0 := by
  simpa [timeChangeCocycle_zero] using
    reparamCocycle_timeChangeCocycle φ hc₁ hlow x hcont 0

/-- For the constant roof $\tau \equiv 1$, the inverse reparametrization is the identity
$z(x, t) = t$. -/
theorem reparamCocycle_const_one (φ : ℝ → X → X) (x : X) (t : ℝ) :
    reparamCocycle φ (fun _ ↦ 1) x t = t := by
  refine (reparamCocycle_eq_iff φ (c₁ := 1) (c₂ := 1) zero_lt_one (fun _ ↦ le_rfl)
    (fun _ ↦ le_rfl) x continuous_const t t).2 ?_
  simp

/-- Additive cocycle identity for the inverse reparametrization:
$z(x, s + t) = z(x, s) + z(\varphi_{z(x, s)}(x), t)$. -/
theorem reparamCocycle_add {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) {τ : X → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂)
    (hcont : ∀ y, Continuous fun u ↦ τ (φ u y)) (x : X) (s t : ℝ) :
    reparamCocycle φ τ x (s + t) =
      reparamCocycle φ τ x s + reparamCocycle φ τ (φ (reparamCocycle φ τ x s) x) t := by
  rw [reparamCocycle_eq_iff φ hc₁ hlow hhigh x (hcont x)]
  set a := reparamCocycle φ τ x s
  set b := reparamCocycle φ τ (φ a x) t
  rw [timeChangeCocycle_add hφ τ x a b ((hcont x).intervalIntegrable 0 a)
    ((hcont x).intervalIntegrable a (a + b)),
    timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh x (hcont x) s,
    timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh (φ a x) (hcont (φ a x)) t]

/-- Strict monotonicity of $t \mapsto z(x, t)$. -/
theorem strictMono_reparamCocycle (φ : ℝ → X → X) {τ : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂) (x : X)
    (hcont : Continuous fun u ↦ τ (φ u x)) :
    StrictMono fun t ↦ reparamCocycle φ τ x t := by
  intro s t hst
  by_contra hnot
  have hle : reparamCocycle φ τ x t ≤ reparamCocycle φ τ x s := not_lt.mp hnot
  have hxi := (strictMono_timeChangeCocycle φ hc₁ hlow x hcont).monotone hle
  rw [timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh x hcont t,
    timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh x hcont s] at hxi
  exact not_lt_of_ge hxi hst

/-- Two-sided Lipschitz increment bounds
$(t - s) / c_2 \le z(x, t) - z(x, s) \le (t - s) / c_1$ for $s \le t$. -/
theorem reparamCocycle_lipschitz_bounds (φ : ℝ → X → X) {τ : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂) (x : X)
    (hcont : Continuous fun u ↦ τ (φ u x)) {s t : ℝ} (hst : s ≤ t) :
    (t - s) / c₂ ≤ reparamCocycle φ τ x t - reparamCocycle φ τ x s ∧
      reparamCocycle φ τ x t - reparamCocycle φ τ x s ≤ (t - s) / c₁ := by
  have hc₂ : 0 < c₂ := lt_of_lt_of_le hc₁ ((hlow x).trans (hhigh x))
  set a := reparamCocycle φ τ x s
  set b := reparamCocycle φ τ x t
  have hab : a ≤ b := (strictMono_reparamCocycle φ hc₁ hlow hhigh x hcont).monotone hst
  have hbd := timeChangeCocycle_sub_bounds φ hlow hhigh x hab
    (hcont.intervalIntegrable 0 a) (hcont.intervalIntegrable a b)
  rw [timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh x hcont t,
    timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh x hcont s] at hbd
  exact ⟨(div_le_iff₀' hc₂).2 hbd.2, (le_div_iff₀' hc₁).2 hbd.1⟩

/-- Continuity of $t \mapsto z(x, t)$. -/
theorem continuous_reparamCocycle (φ : ℝ → X → X) {τ : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂) (x : X)
    (hcont : Continuous fun u ↦ τ (φ u x)) :
    Continuous fun t ↦ reparamCocycle φ τ x t := by
  refine Metric.continuous_iff.mpr fun t ε hε ↦ ⟨c₁ * ε, mul_pos hc₁ hε, fun s hs ↦ ?_⟩
  rw [Real.dist_eq] at hs ⊢
  rcases le_total s t with hst | hts
  · have h := reparamCocycle_lipschitz_bounds φ hc₁ hlow hhigh x hcont hst
    have hnonneg : 0 ≤ reparamCocycle φ τ x t - reparamCocycle φ τ x s :=
      sub_nonneg.mpr ((strictMono_reparamCocycle φ hc₁ hlow hhigh x hcont).monotone hst)
    rw [abs_sub_comm, abs_of_nonneg hnonneg]
    have h1 : t - s < c₁ * ε := by
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)] at hs
      exact hs
    calc reparamCocycle φ τ x t - reparamCocycle φ τ x s
        ≤ (t - s) / c₁ := h.2
      _ < (c₁ * ε) / c₁ := div_lt_div_of_pos_right h1 hc₁
      _ = ε := mul_div_cancel_left₀ ε hc₁.ne'
  · have h := reparamCocycle_lipschitz_bounds φ hc₁ hlow hhigh x hcont hts
    have hnonneg : 0 ≤ reparamCocycle φ τ x s - reparamCocycle φ τ x t :=
      sub_nonneg.mpr ((strictMono_reparamCocycle φ hc₁ hlow hhigh x hcont).monotone hts)
    rw [abs_of_nonneg hnonneg]
    have h1 : s - t < c₁ * ε := by
      rw [abs_of_nonneg (sub_nonneg.mpr hts)] at hs
      exact hs
    calc reparamCocycle φ τ x s - reparamCocycle φ τ x t
        ≤ (s - t) / c₁ := h.2
      _ < (c₁ * ε) / c₁ := div_lt_div_of_pos_right h1 hc₁
      _ = ε := mul_div_cancel_left₀ ε hc₁.ne'

/-- Orbitwise derivative of $z(x, t)$: $\frac{\mathrm{d}}{\mathrm{d}t} z(x, t) =
1 / \tau(\varphi_{z(x, t)}(x))$. -/
theorem hasDerivAt_reparamCocycle (φ : ℝ → X → X) {τ : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂) (x : X)
    (hcont : Continuous fun u ↦ τ (φ u x)) (t : ℝ) :
    HasDerivAt (fun u ↦ reparamCocycle φ τ x u)
      (τ (φ (reparamCocycle φ τ x t) x))⁻¹ t := by
  have hderiv := hasDerivAt_timeChangeCocycle φ τ x hcont (reparamCocycle φ τ x t)
  have hne : τ (φ (reparamCocycle φ τ x t) x) ≠ 0 :=
    (lt_of_lt_of_le hc₁ (hlow _)).ne'
  have hloc : ∀ u, timeChangeCocycle φ τ x (reparamCocycle φ τ x u) = u :=
    timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh x hcont
  have hcont_z := continuous_reparamCocycle φ hc₁ hlow hhigh x hcont
  exact HasDerivAt.of_local_left_inverse hcont_z.continuousAt hderiv hne
    (Filter.Eventually.of_forall hloc)

/-- Measurability of $x \mapsto \xi(x, s)$ for each fixed $s \in \mathbb{R}$. -/
theorem measurable_timeChangeCocycle [MeasurableSpace X] {φ : ℝ → X → X} {τ : X → ℝ}
    (hφ_meas : Measurable (Function.uncurry φ)) (hτ_meas : Measurable τ) (s : ℝ) :
    Measurable fun x ↦ timeChangeCocycle φ τ x s := by
  have hcomp : Measurable fun p : X × ℝ ↦ τ (φ p.2 p.1) :=
    hτ_meas.comp (hφ_meas.comp measurable_swap)
  have hsm : StronglyMeasurable fun p : X × ℝ ↦ τ (φ p.2 p.1) := hcomp.stronglyMeasurable
  have h1 : Measurable fun x : X ↦ ∫ u in Set.Ioc 0 s, τ (φ u x) :=
    (hsm.integral_prod_right' (ν := volume.restrict (Set.Ioc 0 s))).measurable
  have h2 : Measurable fun x : X ↦ ∫ u in Set.Ioc s 0, τ (φ u x) :=
    (hsm.integral_prod_right' (ν := volume.restrict (Set.Ioc s 0))).measurable
  have heq : (fun x ↦ timeChangeCocycle φ τ x s) =
      fun x ↦ (∫ u in Set.Ioc 0 s, τ (φ u x)) - ∫ u in Set.Ioc s 0, τ (φ u x) := by
    ext x
    rw [timeChangeCocycle_def, intervalIntegral.intervalIntegral_eq_integral_uIoc]
    rcases le_total 0 s with hs | hs
    · rw [Set.uIoc_of_le hs, Set.Ioc_eq_empty_of_le hs]
      simp [hs]
    · rw [Set.uIoc_of_ge hs, Set.Ioc_eq_empty_of_le hs]
      rcases lt_or_eq_of_le hs with hlt | rfl
      · simp [not_le_of_gt hlt]
      · simp
  rw [heq]
  exact h1.sub h2

/-- Measurability of $x \mapsto z(x, t)$ for each fixed $t \in \mathbb{R}$ when $(s, x) \mapsto
\varphi_s(x)$ and $\tau$ are measurable and $0 < c_1 \le \tau \le c_2$ is orbit-continuous. -/
theorem measurable_reparamCocycle [MeasurableSpace X] {φ : ℝ → X → X} {τ : X → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂)
    (hcont : ∀ y, Continuous fun u ↦ τ (φ u y))
    (hφ_meas : Measurable (Function.uncurry φ)) (hτ_meas : Measurable τ) (t : ℝ) :
    Measurable fun x ↦ reparamCocycle φ τ x t := by
  refine measurable_of_Iic fun r ↦ ?_
  have hpre : (fun x ↦ reparamCocycle φ τ x t) ⁻¹' Set.Iic r =
      (fun x ↦ timeChangeCocycle φ τ x r) ⁻¹' Set.Ici t := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
    have hsm := strictMono_timeChangeCocycle φ hc₁ hlow x (hcont x)
    have hinv := timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh x (hcont x) t
    constructor
    · intro hle
      simpa [hinv] using hsm.monotone hle
    · intro hge
      by_contra hlt
      have hlt' : r < reparamCocycle φ τ x t := lt_of_not_ge hlt
      have hstrict : timeChangeCocycle φ τ x r <
          timeChangeCocycle φ τ x (reparamCocycle φ τ x t) := hsm hlt'
      rw [hinv] at hstrict
      exact not_lt_of_ge hge hstrict
  rw [hpre]
  exact measurable_timeChangeCocycle hφ_meas hτ_meas r measurableSet_Ici

end ReparamCocycle

section TimeChangedFlowAndMeasure

variable {X : Type*}

/-- The time-changed flow $\varphi^\tau_t(x) = \varphi_{z(x, t)}(x)$. -/
noncomputable def timeChangedFlow (φ : ℝ → X → X) (τ : X → ℝ) (t : ℝ) (x : X) : X :=
  φ (reparamCocycle φ τ x t) x

/-- Definitional equality for `PaperLib.Dynamics.timeChangedFlow`. -/
lemma timeChangedFlow_def (φ : ℝ → X → X) (τ : X → ℝ) (t : ℝ) (x : X) :
    timeChangedFlow φ τ t x = φ (reparamCocycle φ τ x t) x := by
  rfl

/-- Evaluation of the time-changed flow at time zero. -/
theorem timeChangedFlow_zero {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) {τ : X → ℝ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hlow : ∀ y, c₁ ≤ τ y) (x : X) (hcont : Continuous fun u ↦ τ (φ u x)) :
    timeChangedFlow φ τ 0 x = x := by
  rw [timeChangedFlow_def, reparamCocycle_zero φ hc₁ hlow x hcont, hφ.map_zero]

/-- Defining relation $\varphi^\tau_{\xi(x, s)}(x) = \varphi_s(x)$. -/
theorem timeChangedFlow_timeChangeCocycle (φ : ℝ → X → X) {τ : X → ℝ} {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hlow : ∀ y, c₁ ≤ τ y) (x : X) (hcont : Continuous fun u ↦ τ (φ u x)) (s : ℝ) :
    timeChangedFlow φ τ (timeChangeCocycle φ τ x s) x = φ s x := by
  rw [timeChangedFlow_def, reparamCocycle_timeChangeCocycle φ hc₁ hlow x hcont s]

/-- For the constant roof $\tau \equiv 1$, the time-changed flow coincides with $\varphi$. -/
@[simp, grind =]
theorem timeChangedFlow_const_one (φ : ℝ → X → X) (t : ℝ) (x : X) :
    timeChangedFlow φ (fun _ ↦ 1) t x = φ t x := by
  rw [timeChangedFlow_def, reparamCocycle_const_one]

/-- Group law: the time-changed flow $\varphi^\tau$ is a one-parameter flow. -/
theorem isOneParamFlow_timeChangedFlow {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) {τ : X → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂)
    (hcont : ∀ y, Continuous fun u ↦ τ (φ u y)) :
    IsOneParamFlow (timeChangedFlow φ τ) := by
  refine ⟨fun x ↦ timeChangedFlow_zero hφ hc₁ hlow x (hcont x), fun s t x ↦ ?_⟩
  rw [timeChangedFlow_def, timeChangedFlow_def, timeChangedFlow_def, add_comm s t,
    reparamCocycle_add hφ hc₁ hlow hhigh hcont x t s, add_comm (reparamCocycle φ τ x t),
    hφ.map_add]

/-- Measurability of $x \mapsto \varphi^\tau_t(x)$ for each fixed $t \in \mathbb{R}$. -/
theorem measurable_timeChangedFlow [MeasurableSpace X] {φ : ℝ → X → X} {τ : X → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂)
    (hcont : ∀ y, Continuous fun u ↦ τ (φ u y))
    (hφ_meas : Measurable (Function.uncurry φ)) (hτ_meas : Measurable τ) (t : ℝ) :
    Measurable (timeChangedFlow φ τ t) :=
  hφ_meas.comp ((measurable_reparamCocycle hc₁ hlow hhigh hcont hφ_meas hτ_meas t).prodMk
    measurable_id)

/-- The density measure $\mathrm{d}\mu_\tau = \tau\,\mathrm{d}\mu$ associated to a nonnegative roof
function $\tau : X \to \mathbb{R}$. -/
noncomputable def timeChangeMeasure [MeasurableSpace X] (μ : Measure X) (τ : X → ℝ) :
    Measure X :=
  μ.withDensity (fun x ↦ ENNReal.ofReal (τ x))

/-- Definitional equality for `PaperLib.Dynamics.timeChangeMeasure`. -/
lemma timeChangeMeasure_def [MeasurableSpace X] (μ : Measure X) (τ : X → ℝ) :
    timeChangeMeasure μ τ = μ.withDensity (fun x ↦ ENNReal.ofReal (τ x)) := by
  rfl

@[simp, grind =]
lemma timeChangeMeasure_apply [MeasurableSpace X] (μ : Measure X) (τ : X → ℝ) {s : Set X}
    (hs : MeasurableSet s) :
    timeChangeMeasure μ τ s = ∫⁻ x in s, ENNReal.ofReal (τ x) ∂μ := by
  rw [timeChangeMeasure_def, withDensity_apply _ hs]

/-- When $\tau \ge 0$ is integrable with $\int_X \tau\,\mathrm{d}\mu = 1$, `timeChangeMeasure μ τ`
is a probability measure. -/
theorem isProbabilityMeasure_timeChangeMeasure [MeasurableSpace X] {μ : Measure X} {τ : X → ℝ}
    (hτ_nonneg : ∀ x, 0 ≤ τ x) (hτ_int : Integrable τ μ) (hτ_one : ∫ x, τ x ∂μ = 1) :
    IsProbabilityMeasure (timeChangeMeasure μ τ) := by
  refine ⟨?_⟩
  rw [timeChangeMeasure_apply μ τ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hτ_int (Filter.Eventually.of_forall hτ_nonneg),
    hτ_one, ENNReal.ofReal_one]

/-- When $0 < c_1 \le \tau$ and $\tau$ is measurable, $\mu_\tau$ and $\mu$ have the same null
sets: $\mu_\tau(s) = 0 \iff \mu(s) = 0$. -/
theorem timeChangeMeasure_eq_zero_iff [MeasurableSpace X] {μ : Measure X} {τ : X → ℝ} {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hlow : ∀ y, c₁ ≤ τ y) (hτ_meas : Measurable τ) (s : Set X) :
    timeChangeMeasure μ τ s = 0 ↔ μ s = 0 := by
  rw [timeChangeMeasure_def, withDensity_apply_eq_zero hτ_meas.ennreal_ofReal]
  have hpos : ∀ x, ENNReal.ofReal (τ x) ≠ 0 := fun x ↦
    (ENNReal.ofReal_pos.mpr (lt_of_lt_of_le hc₁ (hlow x))).ne'
  simp [hpos]

/-- Shift identity along an orbit: $z(\varphi_s(x), t) + s = z(x, t + \xi(x, s))$. -/
private lemma reparamCocycle_flow_add_eq {φ : ℝ → X → X} (hφ : IsOneParamFlow φ) {τ : X → ℝ}
    {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂)
    (hcont : ∀ y, Continuous fun u ↦ τ (φ u y)) (x : X) (s t : ℝ) :
    reparamCocycle φ τ (φ s x) t + s =
      reparamCocycle φ τ x (t + timeChangeCocycle φ τ x s) := by
  symm
  rw [reparamCocycle_eq_iff φ hc₁ hlow hhigh x (hcont x),
    add_comm (reparamCocycle φ τ (φ s x) t) s,
    timeChangeCocycle_add hφ τ x s (reparamCocycle φ τ (φ s x) t)
      ((hcont x).intervalIntegrable 0 s)
      ((hcont x).intervalIntegrable s (s + reparamCocycle φ τ (φ s x) t)),
    timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh (φ s x) (hcont (φ s x)) t, add_comm]

/-- Finite-window change of variables along an orbit: the `Ioc 0 R` integral of
$\tau(\varphi_s(x)) g(\varphi^\tau_t(\varphi_s(x)))$ equals the integral of
$g(\varphi_{z(x, u)}(x))$ over `Ioc t (t + ξ(x, R))`. -/
private lemma orbit_lintegral_Ioc_timeChangedFlow_eq {φ : ℝ → X → X} (hφ : IsOneParamFlow φ)
    {τ : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂)
    (hcont : ∀ y, Continuous fun u ↦ τ (φ u y)) (x : X) (t R : ℝ)
    (g : X → ℝ≥0∞) :
    ∫⁻ s in Set.Ioc 0 R, ENNReal.ofReal (τ (φ s x)) * g (timeChangedFlow φ τ t (φ s x)) =
      ∫⁻ u in Set.Ioc t (t + timeChangeCocycle φ τ x R), g (φ (reparamCocycle φ τ x u) x) := by
  have hxi_sm := strictMono_timeChangeCocycle φ hc₁ hlow x (hcont x)
  have hxi_deriv : ∀ s ∈ Set.Ioc 0 R,
      HasDerivWithinAt (fun u ↦ timeChangeCocycle φ τ x u) (τ (φ s x)) (Set.Ioc 0 R) s :=
    fun s _ ↦ (hasDerivAt_timeChangeCocycle φ τ x (hcont x) s).hasDerivWithinAt
  have himage : (fun s ↦ timeChangeCocycle φ τ x s) '' Set.Ioc 0 R =
      Set.Ioc 0 (timeChangeCocycle φ τ x R) := by
    ext v
    simp only [Set.mem_image, Set.mem_Ioc]
    constructor
    · rintro ⟨s, ⟨hs0, hsR⟩, rfl⟩
      exact ⟨by simpa [timeChangeCocycle_zero] using hxi_sm hs0, hxi_sm.monotone hsR⟩
    · rintro ⟨hv0, hvR⟩
      refine ⟨reparamCocycle φ τ x v, ⟨?_, ?_⟩,
        timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh x (hcont x) v⟩
      · have hsmz := strictMono_reparamCocycle φ hc₁ hlow hhigh x (hcont x)
        simpa [reparamCocycle_zero φ hc₁ hlow x (hcont x)] using hsmz hv0
      · have hsmz := strictMono_reparamCocycle φ hc₁ hlow hhigh x (hcont x)
        simpa [reparamCocycle_timeChangeCocycle φ hc₁ hlow x (hcont x) R] using hsmz.monotone hvR
  have hch := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioc hxi_deriv
    (hxi_sm.monotone.monotoneOn _) (fun u ↦ g (φ (reparamCocycle φ τ x (t + u)) x))
  rw [himage] at hch
  have hstep1 :
      ∫⁻ s in Set.Ioc 0 R, ENNReal.ofReal (τ (φ s x)) * g (timeChangedFlow φ τ t (φ s x)) =
        ∫⁻ u in Set.Ioc 0 (timeChangeCocycle φ τ x R),
          g (φ (reparamCocycle φ τ x (t + u)) x) := by
    rw [hch]
    refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
    congr 2
    rw [timeChangedFlow_def, ← hφ.map_add, reparamCocycle_flow_add_eq hφ hc₁ hlow hhigh hcont]
  rw [hstep1]
  have hshift :
      ∫⁻ u in Set.Ioc t (t + timeChangeCocycle φ τ x R), g (φ (reparamCocycle φ τ x u) x) =
        ∫⁻ u in Set.Ioc 0 (timeChangeCocycle φ τ x R),
          g (φ (reparamCocycle φ τ x (t + u)) x) := by
    have hpre : (fun u ↦ t + u) ⁻¹' Set.Ioc t (t + timeChangeCocycle φ τ x R) =
        Set.Ioc 0 (timeChangeCocycle φ τ x R) := by
      ext u
      simp [Set.mem_Ioc]
    have hmp : MeasurePreserving (fun u : ℝ ↦ t + u) volume volume := measurePreserving_add_left _ t
    rw [← hpre, ← hmp.setLIntegral_comp_preimage_emb (measurableEmbedding_addLeft t)]
  rw [hshift]

/-- One-sided inequality $\mu_\tau((\varphi^\tau_t)^{-1} A) \le \mu_\tau(A)$ for finite-measure
sets $A$, proved by averaging `orbit_lintegral_Ioc_timeChangedFlow_eq` over $s \in (0, R]$ and
letting $R \to \infty$. -/
private lemma timeChangeMeasure_preimage_le_of_lt_top [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {φ : ℝ → X → X} (hφ : IsOneParamFlow φ)
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ s : ℝ, MeasurePreserving (φ s) μ μ)
    {τ : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂)
    (hcont : ∀ y, Continuous fun u ↦ τ (φ u y)) (hτ_meas : Measurable τ)
    (t : ℝ) {A : Set X} (hA : MeasurableSet A) (hμA : μ A < ∞) :
    timeChangeMeasure μ τ (timeChangedFlow φ τ t ⁻¹' A) ≤ timeChangeMeasure μ τ A := by
  have hft_meas := measurable_timeChangedFlow hc₁ hlow hhigh hcont hφ_meas hτ_meas t
  have hbound : ∀ R : ℝ, 0 < R →
      ENNReal.ofReal R * timeChangeMeasure μ τ (timeChangedFlow φ τ t ⁻¹' A) ≤
        ENNReal.ofReal (R + |t| / c₁) * timeChangeMeasure μ τ A := by
    intro R hR
    let F : X → ℝ → ℝ≥0∞ := fun x s ↦
      ENNReal.ofReal (τ (φ s x)) *
        A.indicator (1 : X → ℝ≥0∞) (timeChangedFlow φ τ t (φ s x))
    have hF_meas : Measurable (Function.uncurry F) :=
      (hτ_meas.comp (hφ_meas.comp measurable_swap)).ennreal_ofReal.mul
        ((measurable_const.indicator hA).comp (hft_meas.comp (hφ_meas.comp measurable_swap)))
    have hLHS_fub :
        ENNReal.ofReal R * timeChangeMeasure μ τ (timeChangedFlow φ τ t ⁻¹' A) =
          ∫⁻ x, (∫⁻ s in Set.Ioc 0 R, F x s) ∂μ := by
      have hswap := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioc 0 R))
        (f := F) hF_meas.aemeasurable
      rw [hswap]
      have hinner : ∀ s : ℝ, ∫⁻ x, F x s ∂μ =
          timeChangeMeasure μ τ (timeChangedFlow φ τ t ⁻¹' A) := by
        intro s
        have hcomp := (hφ_mp s).lintegral_comp
          (f := fun y ↦ ENNReal.ofReal (τ y) * A.indicator (1 : X → ℝ≥0∞) (timeChangedFlow φ τ t y))
          (hτ_meas.ennreal_ofReal.mul
            ((measurable_const (a := (1 : ℝ≥0∞)).indicator hA).comp hft_meas))
        change ∫⁻ x, ENNReal.ofReal (τ (φ s x)) *
          A.indicator (1 : X → ℝ≥0∞) (timeChangedFlow φ τ t (φ s x)) ∂μ = _
        rw [hcomp, timeChangeMeasure_apply μ τ (hft_meas hA), ← lintegral_indicator (hft_meas hA)]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : timeChangedFlow φ τ t y ∈ A <;> simp [Set.mem_preimage, hy]
      simp_rw [hinner]
      rw [setLIntegral_const, Real.volume_Ioc, sub_zero, mul_comm]
    have hRHS_fub : ∀ a b : ℝ, a ≤ b →
        ENNReal.ofReal (b - a) * timeChangeMeasure μ τ A =
          ∫⁻ x, (∫⁻ s in Set.Ioc a b,
            ENNReal.ofReal (τ (φ s x)) * A.indicator (1 : X → ℝ≥0∞) (φ s x)) ∂μ := by
      intro a b _
      let G : X → ℝ → ℝ≥0∞ := fun x s ↦
        ENNReal.ofReal (τ (φ s x)) * A.indicator (1 : X → ℝ≥0∞) (φ s x)
      have hG_meas : Measurable (Function.uncurry G) :=
        (hτ_meas.comp (hφ_meas.comp measurable_swap)).ennreal_ofReal.mul
          ((measurable_const.indicator hA).comp (hφ_meas.comp measurable_swap))
      have hswap := lintegral_lintegral_swap (μ := μ) (ν := volume.restrict (Set.Ioc a b))
        (f := G) hG_meas.aemeasurable
      change ENNReal.ofReal (b - a) * timeChangeMeasure μ τ A =
        ∫⁻ x, (∫⁻ s in Set.Ioc a b, G x s) ∂μ
      rw [hswap]
      have hinner : ∀ s : ℝ, ∫⁻ x, G x s ∂μ = timeChangeMeasure μ τ A := by
        intro s
        have hcomp := (hφ_mp s).lintegral_comp
          (f := fun y ↦ ENNReal.ofReal (τ y) * A.indicator (1 : X → ℝ≥0∞) y)
          (hτ_meas.ennreal_ofReal.mul (measurable_const (a := (1 : ℝ≥0∞)).indicator hA))
        change ∫⁻ x, ENNReal.ofReal (τ (φ s x)) * A.indicator (1 : X → ℝ≥0∞) (φ s x) ∂μ = _
        rw [hcomp, timeChangeMeasure_apply μ τ hA, ← lintegral_indicator hA]
        refine lintegral_congr fun y ↦ ?_
        by_cases hy : y ∈ A <;> simp [hy]
      simp_rw [hinner]
      rw [setLIntegral_const, Real.volume_Ioc, mul_comm]
    rw [hLHS_fub]
    have hsub_len : (R + |t| / c₁) = (R + max t 0 / c₁) - (min t 0 / c₁) := by
      rcases le_total 0 t with ht | ht
      · rw [abs_of_nonneg ht, max_eq_left ht, min_eq_right ht]; ring
      · rw [abs_of_nonpos ht, max_eq_right ht, min_eq_left ht]; ring
    rw [hsub_len, hRHS_fub (min t 0 / c₁) (R + max t 0 / c₁)
      (by
        have h1 : min t 0 / c₁ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (min_le_right t 0) hc₁.le
        have h2 : 0 ≤ max t 0 / c₁ := div_nonneg (le_max_right t 0) hc₁.le
        linarith)]
    refine lintegral_mono fun x ↦ ?_
    change ∫⁻ s in Set.Ioc 0 R,
        ENNReal.ofReal (τ (φ s x)) *
          A.indicator (1 : X → ℝ≥0∞) (timeChangedFlow φ τ t (φ s x)) ≤ _
    rw [orbit_lintegral_Ioc_timeChangedFlow_eq hφ hc₁ hlow hhigh hcont x t R]
    set a := min t 0 / c₁
    set b := R + max t 0 / c₁
    have hxi_sm := strictMono_timeChangeCocycle φ hc₁ hlow x (hcont x)
    have hxi_deriv : ∀ s ∈ Set.Ioc a b,
        HasDerivWithinAt (fun u ↦ timeChangeCocycle φ τ x u) (τ (φ s x)) (Set.Ioc a b) s :=
      fun s _ ↦ (hasDerivAt_timeChangeCocycle φ τ x (hcont x) s).hasDerivWithinAt
    have himage : (fun s ↦ timeChangeCocycle φ τ x s) '' Set.Ioc a b =
        Set.Ioc (timeChangeCocycle φ τ x a) (timeChangeCocycle φ τ x b) := by
      ext v
      simp only [Set.mem_image, Set.mem_Ioc]
      constructor
      · rintro ⟨s, ⟨hsa, hsb⟩, rfl⟩
        exact ⟨hxi_sm hsa, hxi_sm.monotone hsb⟩
      · rintro ⟨hva, hvb⟩
        refine ⟨reparamCocycle φ τ x v, ⟨?_, ?_⟩,
          timeChangeCocycle_reparamCocycle φ hc₁ hlow hhigh x (hcont x) v⟩
        · have hsmz := strictMono_reparamCocycle φ hc₁ hlow hhigh x (hcont x)
          simpa [reparamCocycle_timeChangeCocycle φ hc₁ hlow x (hcont x) a] using hsmz hva
        · have hsmz := strictMono_reparamCocycle φ hc₁ hlow hhigh x (hcont x)
          simpa [reparamCocycle_timeChangeCocycle φ hc₁ hlow x (hcont x) b] using hsmz.monotone hvb
    have hch := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioc hxi_deriv
      (hxi_sm.monotone.monotoneOn _)
      (fun u ↦ A.indicator (1 : X → ℝ≥0∞) (φ (reparamCocycle φ τ x u) x))
    rw [himage] at hch
    have hRHS_eq :
        ∫⁻ s in Set.Ioc a b, ENNReal.ofReal (τ (φ s x)) * A.indicator (1 : X → ℝ≥0∞) (φ s x) =
          ∫⁻ u in Set.Ioc (timeChangeCocycle φ τ x a) (timeChangeCocycle φ τ x b),
            A.indicator (1 : X → ℝ≥0∞) (φ (reparamCocycle φ τ x u) x) := by
      rw [hch]
      refine setLIntegral_congr_fun measurableSet_Ioc fun s _ ↦ ?_
      rw [reparamCocycle_timeChangeCocycle φ hc₁ hlow x (hcont x) s]
    rw [hRHS_eq]
    refine lintegral_mono_set (Set.Ioc_subset_Ioc ?_ ?_)
    · have ha0 : a ≤ 0 := div_nonpos_of_nonpos_of_nonneg (min_le_right t 0) hc₁.le
      have hbd := (timeChangeCocycle_sub_bounds φ hlow hhigh x ha0
        ((hcont x).intervalIntegrable 0 a) ((hcont x).intervalIntegrable a 0)).1
      rw [timeChangeCocycle_zero] at hbd
      have hmul : c₁ * a = min t 0 := mul_div_cancel₀ _ hc₁.ne'
      have hmin : min t 0 ≤ t := min_le_left t 0
      linarith
    · have hRb : R ≤ b := by
        have h2 : 0 ≤ max t 0 / c₁ := div_nonneg (le_max_right t 0) hc₁.le
        linarith
      have hbd := (timeChangeCocycle_sub_bounds φ hlow hhigh x hRb
        ((hcont x).intervalIntegrable 0 R) ((hcont x).intervalIntegrable R b)).1
      have hsub : b - R = max t 0 / c₁ := by simp [b]
      rw [hsub, mul_div_cancel₀ _ hc₁.ne'] at hbd
      have hmax : t ≤ max t 0 := le_max_left t 0
      linarith
  have hμτA_lt : timeChangeMeasure μ τ A < ∞ := by
    rw [timeChangeMeasure_apply μ τ hA]
    calc ∫⁻ x in A, ENNReal.ofReal (τ x) ∂μ
        ≤ ∫⁻ _ in A, ENNReal.ofReal c₂ ∂μ :=
          setLIntegral_mono_ae (by fun_prop) (Filter.Eventually.of_forall fun x _ ↦
            ENNReal.ofReal_le_ofReal (hhigh x))
      _ = ENNReal.ofReal c₂ * μ A := setLIntegral_const _ _
      _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμA
  by_contra hgt
  push Not at hgt
  -- Since `μ_τ(A) < ∞` and `μ_τ(preimage) > μ_τ(A)`, pick `R` large enough to contradict `hbound`.
  set L := timeChangeMeasure μ τ (timeChangedFlow φ τ t ⁻¹' A)
  set M := timeChangeMeasure μ τ A
  have hM_ne : M ≠ ∞ := hμτA_lt.ne
  -- Case split on `L = ∞` vs `L < ∞`.
  by_cases hL_top : L = ∞
  · have h1 := hbound 1 zero_lt_one
    rw [hL_top, ENNReal.ofReal_one, one_mul] at h1
    have hfin : ENNReal.ofReal (1 + |t| / c₁) * M < ∞ :=
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top hμτA_lt
    exact (not_le_of_gt hfin) h1
  · have hL_toReal : M.toReal < L.toReal :=
      (ENNReal.toReal_lt_toReal hM_ne hL_top).2 hgt
    have hdiff_pos : 0 < L.toReal - M.toReal := sub_pos.mpr hL_toReal
    let R : ℝ := ((|t| / c₁) * M.toReal + 1) / (L.toReal - M.toReal)
    have hR_pos : 0 < R := div_pos (by positivity) hdiff_pos
    have h1 := hbound R hR_pos
    have h1_real : (ENNReal.ofReal R * L).toReal ≤ (ENNReal.ofReal (R + |t| / c₁) * M).toReal :=
      ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hM_ne) h1
    rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hR_pos.le,
      ENNReal.toReal_ofReal (by positivity)] at h1_real
    have hR_mul : R * (L.toReal - M.toReal) = (|t| / c₁) * M.toReal + 1 :=
      div_mul_cancel₀ _ hdiff_pos.ne'
    linarith

/-- Invariance of the density measure $\mathrm{d}\mu_\tau = \tau\,\mathrm{d}\mu$ under the
time-changed flow $\varphi^\tau_t$: if $\mu$ is $\sigma$-finite and $\varphi$-invariant, and
$0 < c_1 \le \tau \le c_2$ is measurable and orbit-continuous, then $\varphi^\tau_t$ preserves
$\mu_\tau$ for every $t \in \mathbb{R}$. -/
theorem measurePreserving_timeChangedFlow_timeChangeMeasure [MeasurableSpace X] {μ : Measure X}
    [SigmaFinite μ] {φ : ℝ → X → X} (hφ : IsOneParamFlow φ)
    (hφ_meas : Measurable (Function.uncurry φ))
    (hφ_mp : ∀ s : ℝ, MeasurePreserving (φ s) μ μ)
    {τ : X → ℝ} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁) (hlow : ∀ y, c₁ ≤ τ y) (hhigh : ∀ y, τ y ≤ c₂)
    (hcont : ∀ y, Continuous fun u ↦ τ (φ u y)) (hτ_meas : Measurable τ) (t : ℝ) :
    MeasurePreserving (timeChangedFlow φ τ t) (timeChangeMeasure μ τ) (timeChangeMeasure μ τ) := by
  have hflow := isOneParamFlow_timeChangedFlow hφ hc₁ hlow hhigh hcont
  have hft_meas := measurable_timeChangedFlow hc₁ hlow hhigh hcont hφ_meas hτ_meas t
  have hle_all : ∀ (s : ℝ) (A : Set X), MeasurableSet A →
      timeChangeMeasure μ τ (timeChangedFlow φ τ s ⁻¹' A) ≤ timeChangeMeasure μ τ A := by
    intro s A hA
    -- Use `spanningSets μ` to write `A = ⋃ n, A ∩ spanningSets μ n`, each of finite `μ`-measure.
    have hmono : Monotone fun n : ℕ ↦ A ∩ spanningSets μ n :=
      fun _ _ h ↦ Set.inter_subset_inter_right A (monotone_spanningSets μ h)
    have hunion : A = ⋃ n : ℕ, A ∩ spanningSets μ n := by
      rw [← Set.inter_iUnion, iUnion_spanningSets, Set.inter_univ]
    have hpre_union : timeChangedFlow φ τ s ⁻¹' A =
        ⋃ n : ℕ, timeChangedFlow φ τ s ⁻¹' (A ∩ spanningSets μ n) := by
      rw [← Set.preimage_iUnion, ← hunion]
    have hpre_mono : Monotone fun n : ℕ ↦ timeChangedFlow φ τ s ⁻¹' (A ∩ spanningSets μ n) :=
      fun _ _ h ↦ Set.preimage_mono (hmono h)
    rw [hpre_union, hpre_mono.measure_iUnion]
    conv_rhs => rw [hunion, hmono.measure_iUnion]
    refine iSup_mono fun n ↦ ?_
    exact timeChangeMeasure_preimage_le_of_lt_top hφ hφ_meas hφ_mp hc₁ hlow hhigh hcont hτ_meas s
      (hA.inter (measurableSet_spanningSets μ n))
      (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (measure_spanningSets_lt_top μ n))
  refine ⟨hft_meas, ?_⟩
  ext A hA
  rw [Measure.map_apply hft_meas hA]
  refine le_antisymm (hle_all t A hA) ?_
  have hpre_inv : timeChangedFlow φ τ (-t) ⁻¹' (timeChangedFlow φ τ t ⁻¹' A) = A := by
    ext x
    simp only [Set.mem_preimage]
    rw [hflow.map_neg_cancel_right t x]
  calc timeChangeMeasure μ τ A
      = timeChangeMeasure μ τ (timeChangedFlow φ τ (-t) ⁻¹' (timeChangedFlow φ τ t ⁻¹' A)) := by
        rw [hpre_inv]
    _ ≤ timeChangeMeasure μ τ (timeChangedFlow φ τ t ⁻¹' A) :=
        hle_all (-t) (timeChangedFlow φ τ t ⁻¹' A) (hft_meas hA)

end TimeChangedFlowAndMeasure

end PaperLib.Dynamics
