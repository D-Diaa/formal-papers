module

public import PaperLib.Analysis.ODE.LinearScalar
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Order.Filter.Basic
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.Monotone.Basic
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Nesterov Acceleration Ordinary Differential Equations and Energy Decay

Reusable mathematical theory for the continuous-time Nesterov accelerated gradient ordinary
differential equation
`y''(t) + (α / t) * y'(t) + μ * y(t) = 0`
with friction parameter `α : ℝ` and curvature parameter `μ : ℝ`:

1. **Differential operator and solution predicates**: pointwise second-order operator
   `ODE.nesterovODEOp`, linearity and bridge to `ODE.secondOrderLinearOp`, first-order
   state-velocity system predicate `ODE.IsNesterovODEPairOn`, and classical `C²` solution
   predicate `ODE.IsNesterovODESolOn`.
2. **Su–Boyd–Candès global `O(1/t²)` Lyapunov functional (`α ≥ 2`, `μ ≥ 0`)**: the weighted
   energy `ODE.nesterovLyapunov`, its dissipation identity along trajectories, monotonicity on
   `(0, ∞)` and `[t₀, ∞)`, `O(1/t²)` decay from positive initial time `t₀ > 0`, and the
   `μ`-independent `O(1/t²)` objective bound `((α - 1)^2 * y₀^2) / (2 * t^2)` from limits at
   `0⁺` or right-continuity at `0`.
3. **Liouville amplitude envelope decay (`O(t^(-α/2))`)**: the Liouville-transformed envelope
   `ODE.nesterovEnvelope`, reduced potential `ODE.nesterovReducedPotential`, and reduced energy
   `ODE.nesterovReducedEnergy`, its negative-semidefinite derivative identity, monotonicity on
   `[t₀, ∞)`, and explicit `O(t^(-α/2))` amplitude decay when `α * (α - 2) < 4 * μ * t₀^2`.
4. **Concrete active and sharpness witnesses**: the spherical Bessel solution
   `ODE.sphericalBesselZero` (`sin t / t`) at `(α, μ) = (2, 1)` saturating the `O(1/t²)` bound,
   and the undamped cosine solution `cos t` at `(α, μ) = (0, 1)` demonstrating sharpness of the
   threshold `α ≥ 2`.

## Main declarations

* Operator and solution predicates: `ODE.nesterovODEOp`, `ODE.nesterovODEOp_def`,
  `ODE.nesterovODEOp_apply`, `ODE.nesterovODEOp_zero`, `ODE.nesterovODEOp_add`,
  `ODE.nesterovODEOp_smul`, `ODE.nesterovODEOp_sub`,
  `ODE.nesterovODEOp_eq_secondOrderLinearOp`, `ODE.IsNesterovODEPairOn`,
  `ODE.isNesterovODEPairOn_def`, `ODE.isNesterovODEPairOn_iff`, `ODE.isNesterovODEPairOn_zero`,
  `ODE.IsNesterovODEPairOn.zero`, `ODE.IsNesterovODEPairOn.mono`,
  `ODE.IsNesterovODEPairOn.add`, `ODE.IsNesterovODEPairOn.smul`,
  `ODE.IsNesterovODEPairOn.sub`, `ODE.IsNesterovODESolOn`, `ODE.isNesterovODESolOn_def`,
  `ODE.isNesterovODESolOn_iff`, `ODE.IsNesterovODESolOn.isNesterovODEPairOn`,
  `ODE.IsNesterovODESolOn.mono`, `ODE.isNesterovODESolOn_zero`, `ODE.IsNesterovODESolOn.zero`,
  `ODE.IsNesterovODESolOn.add`, `ODE.IsNesterovODESolOn.smul`, `ODE.IsNesterovODESolOn.sub`.
* Su–Boyd–Candès Lyapunov decay: `ODE.nesterovLyapunov`, `ODE.nesterovLyapunov_def`,
  `ODE.nesterovLyapunov_apply`, `ODE.nesterovLyapunov_nonneg`,
  `ODE.half_mul_sq_mul_le_nesterovLyapunov`, `ODE.hasDerivWithinAt_nesterovLyapunov`,
  `ODE.antitoneOn_nesterovLyapunov_of_convex`, `ODE.antitoneOn_nesterovLyapunov_Ioo`,
  `ODE.antitoneOn_nesterovLyapunov_Ioi`, `ODE.antitoneOn_nesterovLyapunov`,
  `ODE.nesterov_objective_decay_on_Ici`, `ODE.tendsto_nesterovLyapunov_nhdsGT_zero`,
  `ODE.nesterov_objective_decay_of_tendsto_zero`,
  `ODE.nesterov_objective_decay_Ioi_of_continuousWithinAt`,
  `ODE.nesterov_objective_decay_sol_on_Ici`,
  `ODE.nesterov_objective_decay_sol_of_tendsto_zero`,
  `ODE.nesterov_objective_decay_sol_Ioi_of_continuousWithinAt`.
* Liouville amplitude envelope decay: `ODE.nesterovEnvelope`, `ODE.nesterovEnvelope_def`,
  `ODE.nesterovEnvelope_apply`, `ODE.abs_eq_rpow_neg_mul_nesterovEnvelope`,
  `ODE.nesterovReducedPotential`, `ODE.nesterovReducedPotential_def`,
  `ODE.nesterovReducedPotential_apply`, `ODE.nesterovReducedPotential_pos_iff`,
  `ODE.nesterovReducedPotential_pos_of_gt`, `ODE.nesterovReducedEnergy`,
  `ODE.nesterovReducedEnergy_def`, `ODE.nesterovReducedEnergy_apply`,
  `ODE.nesterovReducedEnergy_nonneg`, `ODE.half_mul_nesterovEnvelope_sq_le`,
  `ODE.hasDerivWithinAt_nesterovReducedEnergy`, `ODE.antitoneOn_nesterovReducedEnergy`,
  `ODE.nesterov_amplitude_decay_on_Ici`, `ODE.exists_amplitude_decay_on_Ici`,
  `ODE.nesterov_amplitude_decay_sol_on_Ici`.
* Active and sharpness witnesses: `ODE.sphericalBesselZero`, `ODE.sphericalBesselZero_def`,
  `ODE.sphericalBesselZero_apply`, `ODE.isNesterovODEPairOn_sphericalBesselZero`,
  `ODE.isNesterovODESolOn_sphericalBesselZero`, `ODE.tendsto_sphericalBesselZero_nhdsGT_zero`,
  `ODE.tendsto_mul_deriv_sphericalBesselZero_nhdsGT_zero`,
  `ODE.sphericalBesselZero_objective_decay`, `ODE.isNesterovODESolOn_cos_zero_one`,
  `ODE.cos_zero_one_objective_at_two_pi_mul`, `ODE.not_objective_decay_cos_zero_one`.
-/

open Filter Set
open scoped Topology

namespace ODE

/-! ### 1. Differential Operator and Solution Predicates -/

section OperatorAndPredicates

/-- Second-order Nesterov accelerated gradient differential operator
`y''(t) + (α / t) * y'(t) + μ * y(t)`. -/
@[expose]
public noncomputable def nesterovODEOp (α μ : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  iteratedDeriv 2 y t + (α / t) * deriv y t + μ * y t

/-- Explicit defining formula for `ODE.nesterovODEOp`. -/
public theorem nesterovODEOp_def (α μ : ℝ) (y : ℝ → ℝ) :
    nesterovODEOp α μ y = fun t ↦ iteratedDeriv 2 y t + (α / t) * deriv y t + μ * y t := rfl

@[simp, grind =]
public theorem nesterovODEOp_apply (α μ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    nesterovODEOp α μ y t = iteratedDeriv 2 y t + (α / t) * deriv y t + μ * y t := rfl

/-- `ODE.nesterovODEOp` annihilates the zero function. -/
public theorem nesterovODEOp_zero (α μ t : ℝ) : nesterovODEOp α μ 0 t = 0 := by
  simp [nesterovODEOp_apply]

/-- Pointwise additivity of `ODE.nesterovODEOp` for `C²` functions at `t`. -/
public theorem nesterovODEOp_add (α μ : ℝ) {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hy₁ : ContDiffAt ℝ 2 y₁ t) (hy₂ : ContDiffAt ℝ 2 y₂ t) :
    nesterovODEOp α μ (y₁ + y₂) t = nesterovODEOp α μ y₁ t + nesterovODEOp α μ y₂ t := by
  have hd₁ : DifferentiableAt ℝ y₁ t := hy₁.differentiableAt (by norm_num)
  have hd₂ : DifferentiableAt ℝ y₂ t := hy₂.differentiableAt (by norm_num)
  simp only [nesterovODEOp_apply, Pi.add_apply, iteratedDeriv_add hy₁ hy₂, deriv_add hd₁ hd₂]
  ring

/-- Pointwise real-scalar homogeneity of `ODE.nesterovODEOp`. -/
public theorem nesterovODEOp_smul (α μ c : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    nesterovODEOp α μ (c • y) t = c * nesterovODEOp α μ y t := by
  have hd : deriv (c • y) t = c * deriv y t := by
    simpa [smul_eq_mul] using (deriv_const_smul_field c (f := y) (x := t))
  simp only [nesterovODEOp_apply, Pi.smul_apply, smul_eq_mul,
    iteratedDeriv_const_smul_field, hd]
  ring

/-- Pointwise subtractivity of `ODE.nesterovODEOp` for `C²` functions at `t`. -/
public theorem nesterovODEOp_sub (α μ : ℝ) {y₁ y₂ : ℝ → ℝ} {t : ℝ}
    (hy₁ : ContDiffAt ℝ 2 y₁ t) (hy₂ : ContDiffAt ℝ 2 y₂ t) :
    nesterovODEOp α μ (y₁ - y₂) t = nesterovODEOp α μ y₁ t - nesterovODEOp α μ y₂ t := by
  have hneg : ContDiffAt ℝ 2 (-y₂) t := hy₂.neg
  have hsmul : nesterovODEOp α μ (-y₂) t = -nesterovODEOp α μ y₂ t := by
    simpa only [neg_one_smul, neg_one_mul] using nesterovODEOp_smul α μ (-1) y₂ t
  rw [sub_eq_add_neg, nesterovODEOp_add α μ hy₁ hneg, hsmul, sub_eq_add_neg]

/-- Bridge identifying `ODE.nesterovODEOp α μ` with `ODE.secondOrderLinearOp`. -/
theorem nesterovODEOp_eq_secondOrderLinearOp (α μ : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    nesterovODEOp α μ y t =
      secondOrderLinearOp (fun _ ↦ 1) (fun s ↦ α / s) (fun _ ↦ μ) y t := by
  simp [nesterovODEOp_apply, secondOrderLinearOp_apply]

/-- First-order state-velocity solution predicate on `S ⊆ ℝ` for the Nesterov acceleration
ODE `y''(t) + (α / t) * y'(t) + μ * y(t) = 0`. -/
def IsNesterovODEPairOn (α μ : ℝ) (y y' : ℝ → ℝ) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, HasDerivWithinAt y (y' t) S t) ∧
    (∀ t ∈ S, HasDerivWithinAt y' (-((α / t) * y' t + μ * y t)) S t)

/-- Explicit defining formula for `ODE.IsNesterovODEPairOn`. -/
theorem isNesterovODEPairOn_def (α μ : ℝ) (y y' : ℝ → ℝ) (S : Set ℝ) :
    IsNesterovODEPairOn α μ y y' S =
      ((∀ t ∈ S, HasDerivWithinAt y (y' t) S t) ∧
        (∀ t ∈ S, HasDerivWithinAt y' (-((α / t) * y' t + μ * y t)) S t)) := rfl

@[simp, grind =]
theorem isNesterovODEPairOn_iff (α μ : ℝ) (y y' : ℝ → ℝ) (S : Set ℝ) :
    IsNesterovODEPairOn α μ y y' S ↔
      (∀ t ∈ S, HasDerivWithinAt y (y' t) S t) ∧
        (∀ t ∈ S, HasDerivWithinAt y' (-((α / t) * y' t + μ * y t)) S t) := Iff.rfl

/-- The zero pair `(0, 0)` solves the Nesterov first-order system on any subset `S ⊆ ℝ`. -/
theorem isNesterovODEPairOn_zero (α μ : ℝ) (S : Set ℝ) :
    IsNesterovODEPairOn α μ 0 0 S := by
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [Pi.zero_def]; exact hasDerivWithinAt_const t S (0 : ℝ)
  · rw [Pi.zero_def]; simpa using hasDerivWithinAt_const t S (0 : ℝ)

/-- Dot-notation alias for `ODE.isNesterovODEPairOn_zero`. -/
theorem IsNesterovODEPairOn.zero (α μ : ℝ) (S : Set ℝ) :
    IsNesterovODEPairOn α μ 0 0 S :=
  isNesterovODEPairOn_zero α μ S

/-- Restriction of a Nesterov ODE pair solution to a subset `S₁ ⊆ S₂`. -/
theorem IsNesterovODEPairOn.mono {α μ : ℝ} {y y' : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (h : IsNesterovODEPairOn α μ y y' S₂) (hsub : S₁ ⊆ S₂) :
    IsNesterovODEPairOn α μ y y' S₁ :=
  ⟨fun t ht ↦ (h.1 t (hsub ht)).mono hsub, fun t ht ↦ (h.2 t (hsub ht)).mono hsub⟩

/-- Sum of two Nesterov ODE pair solutions on `S`. -/
theorem IsNesterovODEPairOn.add {α μ : ℝ} {y₁ y₁' y₂ y₂' : ℝ → ℝ} {S : Set ℝ}
    (h₁ : IsNesterovODEPairOn α μ y₁ y₁' S) (h₂ : IsNesterovODEPairOn α μ y₂ y₂' S) :
    IsNesterovODEPairOn α μ (y₁ + y₂) (y₁' + y₂') S := by
  refine ⟨fun t ht ↦ (h₁.1 t ht).add (h₂.1 t ht), fun t ht ↦ ?_⟩
  refine ((h₁.2 t ht).add (h₂.2 t ht)).congr_deriv ?_
  simp only [Pi.add_apply]
  ring

/-- Scalar multiple of a Nesterov ODE pair solution on `S`. -/
theorem IsNesterovODEPairOn.smul {α μ : ℝ} (c : ℝ) {y y' : ℝ → ℝ} {S : Set ℝ}
    (h : IsNesterovODEPairOn α μ y y' S) :
    IsNesterovODEPairOn α μ (c • y) (c • y') S := by
  refine ⟨fun t ht ↦ (h.1 t ht).const_smul c, fun t ht ↦ ?_⟩
  refine ((h.2 t ht).const_smul c).congr_deriv ?_
  simp only [Pi.smul_apply, smul_eq_mul]
  ring

/-- Difference of two Nesterov ODE pair solutions on `S`. -/
theorem IsNesterovODEPairOn.sub {α μ : ℝ} {y₁ y₁' y₂ y₂' : ℝ → ℝ} {S : Set ℝ}
    (h₁ : IsNesterovODEPairOn α μ y₁ y₁' S) (h₂ : IsNesterovODEPairOn α μ y₂ y₂' S) :
    IsNesterovODEPairOn α μ (y₁ - y₂) (y₁' - y₂') S := by
  refine ⟨fun t ht ↦ (h₁.1 t ht).sub (h₂.1 t ht), fun t ht ↦ ?_⟩
  refine ((h₁.2 t ht).sub (h₂.2 t ht)).congr_deriv ?_
  simp only [Pi.sub_apply]
  ring

/-- Classical twice-differentiable solution predicate on `S ⊆ ℝ` for the Nesterov
acceleration ODE `y''(t) + (α / t) * y'(t) + μ * y(t) = 0`. -/
def IsNesterovODESolOn (α μ : ℝ) (y : ℝ → ℝ) (S : Set ℝ) : Prop :=
  (∀ t ∈ S, HasDerivWithinAt y (deriv y t) S t) ∧
    (∀ t ∈ S, HasDerivWithinAt (deriv y) (iteratedDeriv 2 y t) S t) ∧
    (∀ t ∈ S, nesterovODEOp α μ y t = 0)

/-- Explicit defining formula for `ODE.IsNesterovODESolOn`. -/
theorem isNesterovODESolOn_def (α μ : ℝ) (y : ℝ → ℝ) (S : Set ℝ) :
    IsNesterovODESolOn α μ y S =
      ((∀ t ∈ S, HasDerivWithinAt y (deriv y t) S t) ∧
        (∀ t ∈ S, HasDerivWithinAt (deriv y) (iteratedDeriv 2 y t) S t) ∧
        (∀ t ∈ S, nesterovODEOp α μ y t = 0)) := rfl

@[simp, grind =]
theorem isNesterovODESolOn_iff (α μ : ℝ) (y : ℝ → ℝ) (S : Set ℝ) :
    IsNesterovODESolOn α μ y S ↔
      (∀ t ∈ S, HasDerivWithinAt y (deriv y t) S t) ∧
        (∀ t ∈ S, HasDerivWithinAt (deriv y) (iteratedDeriv 2 y t) S t) ∧
        (∀ t ∈ S, nesterovODEOp α μ y t = 0) := Iff.rfl

/-- Every classical Nesterov ODE solution `y` on `S` yields a first-order state-velocity
pair `(y, deriv y)` on `S`. -/
theorem IsNesterovODESolOn.isNesterovODEPairOn {α μ : ℝ} {y : ℝ → ℝ} {S : Set ℝ}
    (h : IsNesterovODESolOn α μ y S) :
    IsNesterovODEPairOn α μ y (deriv y) S := by
  refine ⟨h.1, fun t ht ↦ (h.2.1 t ht).congr_deriv ?_⟩
  have hop := h.2.2 t ht
  rw [nesterovODEOp_apply] at hop
  linarith

/-- Restriction of a classical Nesterov ODE solution to a subset `S₁ ⊆ S₂`. -/
theorem IsNesterovODESolOn.mono {α μ : ℝ} {y : ℝ → ℝ} {S₁ S₂ : Set ℝ}
    (h : IsNesterovODESolOn α μ y S₂) (hsub : S₁ ⊆ S₂) :
    IsNesterovODESolOn α μ y S₁ :=
  ⟨fun t ht ↦ (h.1 t (hsub ht)).mono hsub,
    fun t ht ↦ (h.2.1 t (hsub ht)).mono hsub,
    fun t ht ↦ h.2.2 t (hsub ht)⟩

/-- The zero function solves the Nesterov ODE on any subset `S ⊆ ℝ`. -/
theorem isNesterovODESolOn_zero (α μ : ℝ) (S : Set ℝ) :
    IsNesterovODESolOn α μ 0 S := by
  have hd : deriv (0 : ℝ → ℝ) = fun _ ↦ 0 := funext fun _ ↦ deriv_const _ _
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ nesterovODEOp_zero α μ t⟩
  · rw [hd, Pi.zero_def]; exact hasDerivWithinAt_const t S (0 : ℝ)
  · rw [hd]; simpa using hasDerivWithinAt_const t S (0 : ℝ)

/-- Dot-notation alias for `ODE.isNesterovODESolOn_zero`. -/
theorem IsNesterovODESolOn.zero (α μ : ℝ) (S : Set ℝ) :
    IsNesterovODESolOn α μ 0 S :=
  isNesterovODESolOn_zero α μ S

/-- Sum of two classical Nesterov ODE solutions on an open set `S ⊆ ℝ`. -/
theorem IsNesterovODESolOn.add {α μ : ℝ} {y₁ y₂ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (h₁ : IsNesterovODESolOn α μ y₁ S) (h₂ : IsNesterovODESolOn α μ y₂ S) :
    IsNesterovODESolOn α μ (y₁ + y₂) S := by
  have hderiv_eq : ∀ s ∈ S, deriv (y₁ + y₂) s = deriv y₁ s + deriv y₂ s := by
    intro s hs
    have hd₁ : DifferentiableAt ℝ y₁ s :=
      ((h₁.1 s hs).hasDerivAt (hS.mem_nhds hs)).differentiableAt
    have hd₂ : DifferentiableAt ℝ y₂ s :=
      ((h₂.1 s hs).hasDerivAt (hS.mem_nhds hs)).differentiableAt
    exact deriv_add hd₁ hd₂
  have hderiv2_eq : ∀ t ∈ S,
      HasDerivAt (deriv (y₁ + y₂)) (iteratedDeriv 2 y₁ t + iteratedDeriv 2 y₂ t) t ∧
        iteratedDeriv 2 (y₁ + y₂) t = iteratedDeriv 2 y₁ t + iteratedDeriv 2 y₂ t := by
    intro t ht
    have hd₁' : HasDerivAt (deriv y₁) (iteratedDeriv 2 y₁ t) t :=
      (h₁.2.1 t ht).hasDerivAt (hS.mem_nhds ht)
    have hd₂' : HasDerivAt (deriv y₂) (iteratedDeriv 2 y₂ t) t :=
      (h₂.2.1 t ht).hasDerivAt (hS.mem_nhds ht)
    have hev : deriv (y₁ + y₂) =ᶠ[𝓝 t] fun s ↦ deriv y₁ s + deriv y₂ s :=
      Filter.mem_of_superset (hS.mem_nhds ht) fun s hs ↦ hderiv_eq s hs
    have hsum : HasDerivAt (deriv (y₁ + y₂)) (iteratedDeriv 2 y₁ t + iteratedDeriv 2 y₂ t) t :=
      (hd₁'.add hd₂').congr_of_eventuallyEq hev
    refine ⟨hsum, ?_⟩
    rw [iteratedDeriv_succ', iteratedDeriv_one]
    exact hsum.deriv
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · have hd₁ : HasDerivAt y₁ (deriv y₁ t) t := (h₁.1 t ht).hasDerivAt (hS.mem_nhds ht)
    have hd₂ : HasDerivAt y₂ (deriv y₂ t) t := (h₂.1 t ht).hasDerivAt (hS.mem_nhds ht)
    rw [hderiv_eq t ht]
    exact (hd₁.add hd₂).hasDerivWithinAt
  · obtain ⟨hsum, hid2⟩ := hderiv2_eq t ht
    rw [hid2]
    exact hsum.hasDerivWithinAt
  · obtain ⟨_, hid2⟩ := hderiv2_eq t ht
    have hop₁ := h₁.2.2 t ht
    have hop₂ := h₂.2.2 t ht
    rw [nesterovODEOp_apply] at hop₁ hop₂ ⊢
    rw [hid2, hderiv_eq t ht, Pi.add_apply]
    linarith

/-- Scalar multiple of a classical Nesterov ODE solution on `S`. -/
theorem IsNesterovODESolOn.smul {α μ : ℝ} (c : ℝ) {y : ℝ → ℝ} {S : Set ℝ}
    (h : IsNesterovODESolOn α μ y S) :
    IsNesterovODESolOn α μ (c • y) S := by
  have hd : deriv (c • y) = fun s ↦ c * deriv y s := funext fun s ↦ by
    simpa [smul_eq_mul] using (deriv_const_smul_field c (f := y) (x := s))
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hd]
    simpa [smul_eq_mul] using (h.1 t ht).const_smul c
  · rw [hd, iteratedDeriv_const_smul_field, smul_eq_mul]
    exact (h.2.1 t ht).const_mul c
  · rw [nesterovODEOp_smul, h.2.2 t ht, mul_zero]

/-- Difference of two classical Nesterov ODE solutions on an open set `S ⊆ ℝ`. -/
theorem IsNesterovODESolOn.sub {α μ : ℝ} {y₁ y₂ : ℝ → ℝ} {S : Set ℝ} (hS : IsOpen S)
    (h₁ : IsNesterovODESolOn α μ y₁ S) (h₂ : IsNesterovODESolOn α μ y₂ S) :
    IsNesterovODESolOn α μ (y₁ - y₂) S := by
  rw [sub_eq_add_neg]
  exact h₁.add hS (by simpa only [neg_one_smul] using h₂.smul (-1))

end OperatorAndPredicates

/-! ### 2. Su–Boyd–Candès Global `O(1/t²)` Lyapunov Functional and Objective Decay -/

section LyapunovDecay

/-- Su–Boyd–Candès global Lyapunov functional for the Nesterov acceleration ODE:
`E(t) = (1 / 2) * μ * t ^ 2 * y t ^ 2 + (1 / 2) * ((α - 1) * y t + t * y' t) ^ 2`. -/
noncomputable def nesterovLyapunov (α μ : ℝ) (y y' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * μ * t ^ 2 * y t ^ 2 + (1 / 2) * ((α - 1) * y t + t * y' t) ^ 2

/-- Explicit defining formula for `ODE.nesterovLyapunov`. -/
theorem nesterovLyapunov_def (α μ : ℝ) (y y' : ℝ → ℝ) :
    nesterovLyapunov α μ y y' =
      fun t ↦ (1 / 2) * μ * t ^ 2 * y t ^ 2 + (1 / 2) * ((α - 1) * y t + t * y' t) ^ 2 := rfl

@[simp, grind =]
theorem nesterovLyapunov_apply (α μ : ℝ) (y y' : ℝ → ℝ) (t : ℝ) :
    nesterovLyapunov α μ y y' t =
      (1 / 2) * μ * t ^ 2 * y t ^ 2 + (1 / 2) * ((α - 1) * y t + t * y' t) ^ 2 := rfl

/-- Nonnegativity of `ODE.nesterovLyapunov` whenever `0 ≤ μ`. -/
theorem nesterovLyapunov_nonneg (α : ℝ) {μ : ℝ} (hμ : 0 ≤ μ) (y y' : ℝ → ℝ) (t : ℝ) :
    0 ≤ nesterovLyapunov α μ y y' t := by
  rw [nesterovLyapunov_apply]
  positivity

/-- Unconditional quadratic potential lower bound
`(1 / 2) * μ * t ^ 2 * y t ^ 2 ≤ nesterovLyapunov α μ y y' t` for all `α μ : ℝ`. -/
theorem half_mul_sq_mul_le_nesterovLyapunov (α μ : ℝ)
    (y y' : ℝ → ℝ) (t : ℝ) :
    (1 / 2) * μ * t ^ 2 * y t ^ 2 ≤ nesterovLyapunov α μ y y' t := by
  rw [nesterovLyapunov_apply]
  exact le_add_of_nonneg_right (by positivity)

/-- Dissipation derivative identity for `ODE.nesterovLyapunov` along any Nesterov ODE pair
solution on `S` at `t ∈ S` with `t ≠ 0`:
`d/dt E(t) = -μ * (α - 2) * t * y(t)^2`. -/
theorem hasDerivWithinAt_nesterovLyapunov {α μ : ℝ} {y y' : ℝ → ℝ} {S : Set ℝ}
    (h : IsNesterovODEPairOn α μ y y' S) {t : ℝ} (ht : t ∈ S) (ht0 : t ≠ 0) :
    HasDerivWithinAt (nesterovLyapunov α μ y y') (-μ * (α - 2) * t * y t ^ 2) S t := by
  have hy : HasDerivWithinAt y (y' t) S t := h.1 t ht
  have hy' : HasDerivWithinAt y' (-((α / t) * y' t + μ * y t)) S t := h.2 t ht
  have hid : HasDerivWithinAt (fun s : ℝ ↦ s) 1 S t := hasDerivWithinAt_id t S
  have hterm1 :
      HasDerivWithinAt (fun s : ℝ ↦ (1 / 2) * μ * s ^ 2 * y s ^ 2)
        ((1 / 2) * μ * (2 * t ^ 1 * 1) * y t ^ 2 +
          (1 / 2) * μ * t ^ 2 * (2 * y t ^ 1 * y' t)) S t :=
    (((hid.pow 2).const_mul ((1 / 2) * μ)).mul (hy.pow 2))
  have hinside :
      HasDerivWithinAt (fun s : ℝ ↦ (α - 1) * y s + s * y' s)
        ((α - 1) * y' t + (1 * y' t + t * (-((α / t) * y' t + μ * y t)))) S t :=
    (hy.const_mul (α - 1)).add (hid.mul hy')
  have hterm2 :
      HasDerivWithinAt (fun s : ℝ ↦ (1 / 2) * ((α - 1) * y s + s * y' s) ^ 2)
        ((1 / 2) * (2 * ((α - 1) * y t + t * y' t) ^ 1 *
          ((α - 1) * y' t + (1 * y' t + t * (-((α / t) * y' t + μ * y t)))))) S t :=
    (hinside.pow 2).const_mul (1 / 2)
  refine (hterm1.add hterm2).congr_deriv ?_
  field_simp [ht0]
  ring

/-- Monotonicity of `ODE.nesterovLyapunov` on any convex set `S ⊆ (0, ∞)` when `2 ≤ α` and
`0 ≤ μ`. -/
theorem antitoneOn_nesterovLyapunov_of_convex {α μ : ℝ} (hα : 2 ≤ α) (hμ : 0 ≤ μ)
    {S : Set ℝ} (hS : Convex ℝ S) (hpos : ∀ t ∈ S, 0 < t) {y y' : ℝ → ℝ}
    (h : IsNesterovODEPairOn α μ y y' S) :
    AntitoneOn (nesterovLyapunov α μ y y') S := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos hS
    (fun t ht ↦ (hasDerivWithinAt_nesterovLyapunov h ht (hpos t ht).ne').continuousWithinAt)
    (fun t ht ↦ (hasDerivWithinAt_nesterovLyapunov h (interior_subset ht)
      (hpos t (interior_subset ht)).ne').mono interior_subset)
    (fun t ht ↦ ?_)
  have ht_pos : 0 < t := hpos t (interior_subset ht)
  have hα2 : 0 ≤ α - 2 := sub_nonneg.mpr hα
  have hnonneg : 0 ≤ μ * (α - 2) * t * y t ^ 2 := by positivity
  linarith

/-- Monotonicity of `ODE.nesterovLyapunov` on `Set.Ioo a b` for `0 ≤ a`, `2 ≤ α`, `0 ≤ μ`. -/
theorem antitoneOn_nesterovLyapunov_Ioo {α μ a b : ℝ} (hα : 2 ≤ α) (hμ : 0 ≤ μ)
    (ha : 0 ≤ a) {y y' : ℝ → ℝ} (h : IsNesterovODEPairOn α μ y y' (Ioo a b)) :
    AntitoneOn (nesterovLyapunov α μ y y') (Ioo a b) :=
  antitoneOn_nesterovLyapunov_of_convex hα hμ (convex_Ioo a b)
    (fun _ ht ↦ lt_of_le_of_lt ha ht.1) h

/-- Monotonicity of `ODE.nesterovLyapunov` on `Set.Ioi 0` for `2 ≤ α` and `0 ≤ μ`. -/
theorem antitoneOn_nesterovLyapunov_Ioi {α μ : ℝ} (hα : 2 ≤ α) (hμ : 0 ≤ μ)
    {y y' : ℝ → ℝ} (h : IsNesterovODEPairOn α μ y y' (Ioi 0)) :
    AntitoneOn (nesterovLyapunov α μ y y') (Ioi 0) :=
  antitoneOn_nesterovLyapunov_of_convex hα hμ (convex_Ioi 0) (fun _ ht ↦ ht) h

/-- Monotonicity of `ODE.nesterovLyapunov` on `Set.Ici t₀` for `0 < t₀`, `2 ≤ α`, `0 ≤ μ`. -/
theorem antitoneOn_nesterovLyapunov {α μ t₀ : ℝ} (hα : 2 ≤ α) (hμ : 0 ≤ μ)
    (ht₀ : 0 < t₀) {y y' : ℝ → ℝ} (h : IsNesterovODEPairOn α μ y y' (Ici t₀)) :
    AntitoneOn (nesterovLyapunov α μ y y') (Ici t₀) :=
  antitoneOn_nesterovLyapunov_of_convex hα hμ (convex_Ici t₀)
    (fun _ ht ↦ lt_of_lt_of_le ht₀ ht) h

/-- Global `O(1/t²)` objective decay from positive initial time `t₀ > 0`:
if `2 ≤ α`, `0 ≤ μ`, and `(y, y')` solves the Nesterov ODE pair system on `[t₀, ∞)`, then
`(1 / 2) * μ * y t ^ 2 ≤ nesterovLyapunov α μ y y' t₀ / t ^ 2` for all `t ≥ t₀`. -/
theorem nesterov_objective_decay_on_Ici {α μ t₀ : ℝ} (hα : 2 ≤ α) (hμ : 0 ≤ μ)
    (ht₀ : 0 < t₀) {y y' : ℝ → ℝ} (h : IsNesterovODEPairOn α μ y y' (Ici t₀))
    {t : ℝ} (ht : t₀ ≤ t) :
    (1 / 2) * μ * y t ^ 2 ≤ nesterovLyapunov α μ y y' t₀ / t ^ 2 := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hanti := antitoneOn_nesterovLyapunov hα hμ ht₀ h self_mem_Ici ht ht
  have hlb := half_mul_sq_mul_le_nesterovLyapunov α μ y y' t
  rw [le_div_iff₀ (sq_pos_of_pos ht_pos)]
  calc
    (1 / 2) * μ * y t ^ 2 * t ^ 2 = (1 / 2) * μ * t ^ 2 * y t ^ 2 := by ring
    _ ≤ nesterovLyapunov α μ y y' t := hlb
    _ ≤ nesterovLyapunov α μ y y' t₀ := hanti

/-- Right-hand limit of `ODE.nesterovLyapunov` at `0⁺`:
when `y s → y₀` and `s * y' s → 0` as `s → 0⁺`, `nesterovLyapunov α μ y y' s` converges to
`(1 / 2) * ((α - 1) * y₀) ^ 2`. -/
theorem tendsto_nesterovLyapunov_nhdsGT_zero (α μ y₀ : ℝ) {y y' : ℝ → ℝ}
    (hy : Tendsto y (𝓝[>] 0) (𝓝 y₀))
    (hsy' : Tendsto (fun s ↦ s * y' s) (𝓝[>] 0) (𝓝 0)) :
    Tendsto (nesterovLyapunov α μ y y') (𝓝[>] 0) (𝓝 ((1 / 2) * ((α - 1) * y₀) ^ 2)) := by
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
  have hterm1 : Tendsto (fun s : ℝ ↦ (1 / 2) * μ * s ^ 2 * y s ^ 2) (𝓝[>] 0) (𝓝 0) := by
    have hlim :
        Tendsto (fun s : ℝ ↦ (1 / 2) * μ * s ^ 2 * y s ^ 2) (𝓝[>] 0)
          (𝓝 ((1 / 2) * μ * (0 : ℝ) ^ 2 * y₀ ^ 2)) :=
      (((tendsto_const_nhds.mul (hid.pow 2)).mul (hy.pow 2)))
    simpa using hlim
  have hterm2 :
      Tendsto (fun s : ℝ ↦ (1 / 2) * ((α - 1) * y s + s * y' s) ^ 2) (𝓝[>] 0)
        (𝓝 ((1 / 2) * ((α - 1) * y₀) ^ 2)) := by
    have hlim :
        Tendsto (fun s : ℝ ↦ (1 / 2) * ((α - 1) * y s + s * y' s) ^ 2) (𝓝[>] 0)
          (𝓝 ((1 / 2) * ((α - 1) * y₀ + 0) ^ 2)) :=
      tendsto_const_nhds.mul (((tendsto_const_nhds.mul hy).add hsy').pow 2)
    simpa using hlim
  simpa only [nesterovLyapunov_def, zero_add] using hterm1.add hterm2

/-- `μ`-independent `O(1/t²)` objective decay from right-limits at `0⁺`:
if `2 ≤ α`, `0 ≤ μ`, `IsNesterovODEPairOn α μ y y' (Ioi 0)`, `y s → y₀` as `s → 0⁺`, and
`s * y' s → 0` as `s → 0⁺`, then for all `t > 0`:
`(1 / 2) * μ * y t ^ 2 ≤ ((α - 1) ^ 2 * y₀ ^ 2) / (2 * t ^ 2)`. -/
theorem nesterov_objective_decay_of_tendsto_zero {α μ y₀ : ℝ} (hα : 2 ≤ α) (hμ : 0 ≤ μ)
    {y y' : ℝ → ℝ} (h : IsNesterovODEPairOn α μ y y' (Ioi 0))
    (hy : Tendsto y (𝓝[>] 0) (𝓝 y₀))
    (hsy' : Tendsto (fun s ↦ s * y' s) (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    (1 / 2) * μ * y t ^ 2 ≤ ((α - 1) ^ 2 * y₀ ^ 2) / (2 * t ^ 2) := by
  have hanti := antitoneOn_nesterovLyapunov_Ioi hα hμ h
  have hlim := tendsto_nesterovLyapunov_nhdsGT_zero α μ y₀ hy hsy'
  have hev : ∀ᶠ s in 𝓝[>] 0, nesterovLyapunov α μ y y' t ≤ nesterovLyapunov α μ y y' s := by
    filter_upwards [Ioo_mem_nhdsGT ht] with s hs
    exact hanti hs.1 ht hs.2.le
  have hE : nesterovLyapunov α μ y y' t ≤ (1 / 2) * ((α - 1) * y₀) ^ 2 :=
    ge_of_tendsto hlim hev
  have hlb := half_mul_sq_mul_le_nesterovLyapunov α μ y y' t
  rw [le_div_iff₀ (by positivity)]
  nlinarith [hlb, hE]

/-- Convenience `O(1/t²)` objective decay on `(0, ∞)` when `y` and `y'` are right-continuous
at `0` within `[0, ∞)`. -/
theorem nesterov_objective_decay_Ioi_of_continuousWithinAt {α μ : ℝ} (hα : 2 ≤ α)
    (hμ : 0 ≤ μ) {y y' : ℝ → ℝ} (h : IsNesterovODEPairOn α μ y y' (Ioi 0))
    (hy : ContinuousWithinAt y (Ici 0) 0)
    (hy' : ContinuousWithinAt y' (Ici 0) 0)
    {t : ℝ} (ht : 0 < t) :
    (1 / 2) * μ * y t ^ 2 ≤ ((α - 1) ^ 2 * y 0 ^ 2) / (2 * t ^ 2) := by
  have hy_lim : Tendsto y (𝓝[>] 0) (𝓝 (y 0)) :=
    hy.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hy'_lim : Tendsto y' (𝓝[>] 0) (𝓝 (y' 0)) :=
    hy'.tendsto.mono_left (nhdsWithin_mono 0 Ioi_subset_Ici_self)
  have hid : Tendsto (fun s : ℝ ↦ s) (𝓝[>] 0) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds continuous_id.continuousAt
  have hsy' : Tendsto (fun s ↦ s * y' s) (𝓝[>] 0) (𝓝 0) := by
    simpa using hid.mul hy'_lim
  exact nesterov_objective_decay_of_tendsto_zero hα hμ h hy_lim hsy' ht

/-- `O(1/t²)` objective decay from `t₀ > 0` for classical `C²` solutions
`ODE.IsNesterovODESolOn`. -/
theorem nesterov_objective_decay_sol_on_Ici {α μ t₀ : ℝ} (hα : 2 ≤ α) (hμ : 0 ≤ μ)
    (ht₀ : 0 < t₀) {y : ℝ → ℝ} (h : IsNesterovODESolOn α μ y (Ici t₀))
    {t : ℝ} (ht : t₀ ≤ t) :
    (1 / 2) * μ * y t ^ 2 ≤ nesterovLyapunov α μ y (deriv y) t₀ / t ^ 2 :=
  nesterov_objective_decay_on_Ici hα hμ ht₀ h.isNesterovODEPairOn ht

/-- `μ`-independent `O(1/t²)` objective decay for classical `C²` solutions on `(0, ∞)`
from right-limits at `0⁺`. -/
theorem nesterov_objective_decay_sol_of_tendsto_zero {α μ y₀ : ℝ} (hα : 2 ≤ α) (hμ : 0 ≤ μ)
    {y : ℝ → ℝ} (h : IsNesterovODESolOn α μ y (Ioi 0))
    (hy : Tendsto y (𝓝[>] 0) (𝓝 y₀))
    (hsy' : Tendsto (fun s ↦ s * deriv y s) (𝓝[>] 0) (𝓝 0))
    {t : ℝ} (ht : 0 < t) :
    (1 / 2) * μ * y t ^ 2 ≤ ((α - 1) ^ 2 * y₀ ^ 2) / (2 * t ^ 2) :=
  nesterov_objective_decay_of_tendsto_zero hα hμ h.isNesterovODEPairOn hy hsy' ht

/-- Convenience `O(1/t²)` objective decay for classical `C²` solutions on `(0, ∞)` whose value
and derivative are right-continuous at `0` within `[0, ∞)`. -/
theorem nesterov_objective_decay_sol_Ioi_of_continuousWithinAt {α μ : ℝ} (hα : 2 ≤ α)
    (hμ : 0 ≤ μ) {y : ℝ → ℝ} (h : IsNesterovODESolOn α μ y (Ioi 0))
    (hy : ContinuousWithinAt y (Ici 0) 0)
    (hy' : ContinuousWithinAt (deriv y) (Ici 0) 0)
    {t : ℝ} (ht : 0 < t) :
    (1 / 2) * μ * y t ^ 2 ≤ ((α - 1) ^ 2 * y 0 ^ 2) / (2 * t ^ 2) :=
  nesterov_objective_decay_Ioi_of_continuousWithinAt hα hμ h.isNesterovODEPairOn hy hy' ht

end LyapunovDecay

/-! ### 3. Liouville Amplitude Envelope Decay (`O(t^(-α/2))`) -/

section LiouvilleEnvelope

/-- Liouville amplitude envelope `u(t) = t ^ (α / 2) * y(t)` transforming the Nesterov ODE
into normal form `u''(t) + (μ - α * (α - 2) / (4 * t ^ 2)) * u(t) = 0`. -/
noncomputable def nesterovEnvelope (α : ℝ) (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  t ^ (α / 2) * y t

/-- Explicit defining formula for `ODE.nesterovEnvelope`. -/
theorem nesterovEnvelope_def (α : ℝ) (y : ℝ → ℝ) :
    nesterovEnvelope α y = fun t ↦ t ^ (α / 2) * y t := rfl

@[simp, grind =]
theorem nesterovEnvelope_apply (α : ℝ) (y : ℝ → ℝ) (t : ℝ) :
    nesterovEnvelope α y t = t ^ (α / 2) * y t := rfl

/-- Reconstruction of `|y t|` from `ODE.nesterovEnvelope` for `0 < t`:
`|y t| = t ^ (-α / 2) * |nesterovEnvelope α y t|`. -/
theorem abs_eq_rpow_neg_mul_nesterovEnvelope {α : ℝ} {y : ℝ → ℝ} {t : ℝ} (ht : 0 < t) :
    |y t| = t ^ (-α / 2) * |nesterovEnvelope α y t| := by
  have hrpos : 0 < t ^ (α / 2) := Real.rpow_pos_of_pos ht (α / 2)
  rw [nesterovEnvelope_apply, abs_mul, abs_of_pos hrpos, ← mul_assoc, ← Real.rpow_add ht]
  have hexp : -α / 2 + α / 2 = 0 := by ring
  rw [hexp, Real.rpow_zero, one_mul]

/-- Reduced Liouville potential `ω(t) = μ - α * (α - 2) / (4 * t ^ 2)`. -/
noncomputable def nesterovReducedPotential (α μ : ℝ) (t : ℝ) : ℝ :=
  μ - α * (α - 2) / (4 * t ^ 2)

/-- Explicit defining formula for `ODE.nesterovReducedPotential`. -/
theorem nesterovReducedPotential_def (α μ : ℝ) :
    nesterovReducedPotential α μ = fun t ↦ μ - α * (α - 2) / (4 * t ^ 2) := rfl

@[simp, grind =]
theorem nesterovReducedPotential_apply (α μ : ℝ) (t : ℝ) :
    nesterovReducedPotential α μ t = μ - α * (α - 2) / (4 * t ^ 2) := rfl

/-- Characterization of strict positivity of `ODE.nesterovReducedPotential α μ t` for `t ≠ 0`. -/
theorem nesterovReducedPotential_pos_iff {α μ t : ℝ} (ht : t ≠ 0) :
    0 < nesterovReducedPotential α μ t ↔ α * (α - 2) < 4 * μ * t ^ 2 := by
  have hden : 0 < 4 * t ^ 2 := by positivity
  rw [nesterovReducedPotential_apply, sub_pos, div_lt_iff₀ hden]
  ring_nf

/-- Strict positivity of `ODE.nesterovReducedPotential α μ t` for all `t ≥ t₀` when `0 < μ`,
`0 < t₀`, and `α * (α - 2) < 4 * μ * t₀ ^ 2`. -/
theorem nesterovReducedPotential_pos_of_gt {α μ t₀ t : ℝ} (hμ : 0 < μ) (ht₀ : 0 < t₀)
    (hlt : α * (α - 2) < 4 * μ * t₀ ^ 2) (ht : t₀ ≤ t) :
    0 < nesterovReducedPotential α μ t := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  rw [nesterovReducedPotential_pos_iff ht_pos.ne']
  have hsq : t₀ ^ 2 ≤ t ^ 2 := sq_le_sq' (by linarith) ht
  have hmul : 4 * μ * t₀ ^ 2 ≤ 4 * μ * t ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (by positivity)
  linarith

/-- Reduced Liouville energy functional
`E_red(t) = (1 / 2) * (u'(t)) ^ 2 / ω(t) + (1 / 2) * u(t) ^ 2`
where `u(t) = t ^ (α / 2) * y(t)` and `ω(t) = μ - α * (α - 2) / (4 * t ^ 2)`. -/
noncomputable def nesterovReducedEnergy (α μ : ℝ) (y y' : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * ((α / 2) * t ^ (α / 2 - 1) * y t + t ^ (α / 2) * y' t) ^ 2 /
    nesterovReducedPotential α μ t + (1 / 2) * nesterovEnvelope α y t ^ 2

/-- Explicit defining formula for `ODE.nesterovReducedEnergy`. -/
theorem nesterovReducedEnergy_def (α μ : ℝ) (y y' : ℝ → ℝ) :
    nesterovReducedEnergy α μ y y' =
      fun t ↦ (1 / 2) * ((α / 2) * t ^ (α / 2 - 1) * y t + t ^ (α / 2) * y' t) ^ 2 /
        nesterovReducedPotential α μ t + (1 / 2) * nesterovEnvelope α y t ^ 2 := rfl

@[simp, grind =]
theorem nesterovReducedEnergy_apply (α μ : ℝ) (y y' : ℝ → ℝ) (t : ℝ) :
    nesterovReducedEnergy α μ y y' t =
      (1 / 2) * ((α / 2) * t ^ (α / 2 - 1) * y t + t ^ (α / 2) * y' t) ^ 2 /
        nesterovReducedPotential α μ t + (1 / 2) * nesterovEnvelope α y t ^ 2 := rfl

/-- Nonnegativity of `ODE.nesterovReducedEnergy` where `0 < nesterovReducedPotential α μ t`. -/
theorem nesterovReducedEnergy_nonneg {α μ t : ℝ}
    (hpot : 0 < nesterovReducedPotential α μ t) (y y' : ℝ → ℝ) :
    0 ≤ nesterovReducedEnergy α μ y y' t := by
  rw [nesterovReducedEnergy_apply]
  positivity

/-- Quadratic envelope lower bound `(1 / 2) * nesterovEnvelope α y t ^ 2 ≤ E_red(t)` where
`0 < nesterovReducedPotential α μ t`. -/
theorem half_mul_nesterovEnvelope_sq_le {α μ t : ℝ}
    (hpot : 0 < nesterovReducedPotential α μ t) (y y' : ℝ → ℝ) :
    (1 / 2) * nesterovEnvelope α y t ^ 2 ≤ nesterovReducedEnergy α μ y y' t := by
  rw [nesterovReducedEnergy_apply]
  exact le_add_of_nonneg_left (by positivity)

/-- Derivative identity for `ODE.nesterovReducedEnergy` along any Nesterov ODE pair
solution on `S` at `t ∈ S` with `0 < t` and `nesterovReducedPotential α μ t ≠ 0`:
`d/dt E_red(t) = -(u'(t))^2 * (α * (α - 2) / (2 * t^3)) / (2 * ω(t)^2)`. -/
theorem hasDerivWithinAt_nesterovReducedEnergy {α μ : ℝ} {y y' : ℝ → ℝ} {S : Set ℝ}
    (h : IsNesterovODEPairOn α μ y y' S) {t : ℝ} (ht : t ∈ S) (ht_pos : 0 < t)
    (hpot : nesterovReducedPotential α μ t ≠ 0) :
    HasDerivWithinAt (nesterovReducedEnergy α μ y y')
      (-((α / 2) * t ^ (α / 2 - 1) * y t + t ^ (α / 2) * y' t) ^ 2 *
        (α * (α - 2) / (2 * t ^ 3)) / (2 * nesterovReducedPotential α μ t ^ 2)) S t := by
  have hy : HasDerivWithinAt y (y' t) S t := h.1 t ht
  have hy' : HasDerivWithinAt y' (-((α / t) * y' t + μ * y t)) S t := h.2 t ht
  have hr1 : HasDerivWithinAt (fun s : ℝ ↦ s ^ (α / 2))
      ((α / 2) * t ^ (α / 2 - 1)) S t :=
    (Real.hasStrictDerivAt_rpow_const_of_ne ht_pos.ne' (α / 2)).hasDerivAt.hasDerivWithinAt
  have hr2 : HasDerivWithinAt (fun s : ℝ ↦ s ^ (α / 2 - 1))
      ((α / 2 - 1) * t ^ (α / 2 - 1 - 1)) S t :=
    (Real.hasStrictDerivAt_rpow_const_of_ne ht_pos.ne' (α / 2 - 1)).hasDerivAt.hasDerivWithinAt
  have hu : HasDerivWithinAt (nesterovEnvelope α y)
      ((α / 2) * t ^ (α / 2 - 1) * y t + t ^ (α / 2) * y' t) S t :=
    (hr1.mul hy).congr (fun _ _ ↦ rfl) rfl
  let u' : ℝ → ℝ := fun s ↦ (α / 2) * s ^ (α / 2 - 1) * y s + s ^ (α / 2) * y' s
  have hpow1 : t ^ (α / 2 - 1) = t ^ (α / 2 - 2) * t := by
    calc
      t ^ (α / 2 - 1) = t ^ ((α / 2 - 2) + 1) := by ring_nf
      _ = t ^ (α / 2 - 2) * t ^ (1 : ℝ) := Real.rpow_add ht_pos (α / 2 - 2) 1
      _ = t ^ (α / 2 - 2) * t := by rw [Real.rpow_one]
  have hpow2 : t ^ (α / 2) = t ^ (α / 2 - 2) * t ^ 2 := by
    calc
      t ^ (α / 2) = t ^ ((α / 2 - 2) + 2) := by ring_nf
      _ = t ^ (α / 2 - 2) * t ^ (2 : ℝ) := Real.rpow_add ht_pos (α / 2 - 2) 2
      _ = t ^ (α / 2 - 2) * t ^ 2 := by rw [Real.rpow_two]
  have hpow3 : t ^ (α / 2 - 1 - 1) = t ^ (α / 2 - 2) := by ring_nf
  have hu' : HasDerivWithinAt u'
      (-(nesterovReducedPotential α μ t) * nesterovEnvelope α y t) S t := by
    have hraw := ((hr2.const_mul (α / 2)).mul hy).add (hr1.mul hy')
    refine hraw.congr_deriv ?_
    rw [nesterovReducedPotential_apply, nesterovEnvelope_apply, hpow3, hpow1, hpow2]
    field_simp [ht_pos.ne']
    ring
  have hw : HasDerivWithinAt (nesterovReducedPotential α μ)
      (α * (α - 2) / (2 * t ^ 3)) S t := by
    have hden : HasDerivWithinAt (fun s : ℝ ↦ 4 * s ^ 2) (4 * (2 * t ^ 1 * 1)) S t :=
      ((hasDerivWithinAt_id t S).pow 2).const_mul 4
    have hquot : HasDerivWithinAt (fun s : ℝ ↦ (α * (α - 2)) / (4 * s ^ 2))
        ((0 * (4 * t ^ 2) - (α * (α - 2)) * (4 * (2 * t ^ 1 * 1))) / (4 * t ^ 2) ^ 2) S t :=
      (hasDerivWithinAt_const t S (α * (α - 2))).div hden (by positivity)
    have hsub := (hasDerivWithinAt_const t S μ).sub hquot
    refine hsub.congr_deriv ?_
    field_simp [ht_pos.ne']
    ring
  have henergy : HasDerivWithinAt
      (fun s : ℝ ↦ ((1 / 2) * u' s ^ 2) / nesterovReducedPotential α μ s +
        (1 / 2) * nesterovEnvelope α y s ^ 2)
      (-((α / 2) * t ^ (α / 2 - 1) * y t + t ^ (α / 2) * y' t) ^ 2 *
        (α * (α - 2) / (2 * t ^ 3)) / (2 * nesterovReducedPotential α μ t ^ 2)) S t := by
    have h1 := ((hu'.pow 2).const_mul (1 / 2)).div hw hpot
    have h2 := (hu.pow 2).const_mul (1 / 2)
    refine (h1.add h2).congr_deriv ?_
    simp only [Pi.pow_apply]
    dsimp only [u']
    field_simp [ht_pos.ne', hpot]
    ring
  simpa only [nesterovReducedEnergy_def] using henergy

/-- Monotonicity of `ODE.nesterovReducedEnergy` on `Set.Ici t₀` when `2 ≤ α`, `0 < μ`,
`0 < t₀`, and `α * (α - 2) < 4 * μ * t₀ ^ 2`. -/
theorem antitoneOn_nesterovReducedEnergy {α μ t₀ : ℝ} (hα : 2 ≤ α) (hμ : 0 < μ)
    (ht₀ : 0 < t₀) (hlt : α * (α - 2) < 4 * μ * t₀ ^ 2) {y y' : ℝ → ℝ}
    (h : IsNesterovODEPairOn α μ y y' (Ici t₀)) :
    AntitoneOn (nesterovReducedEnergy α μ y y') (Ici t₀) := by
  have hderiv : ∀ t ∈ Ici t₀,
      HasDerivWithinAt (nesterovReducedEnergy α μ y y')
        (-((α / 2) * t ^ (α / 2 - 1) * y t + t ^ (α / 2) * y' t) ^ 2 *
          (α * (α - 2) / (2 * t ^ 3)) /
          (2 * nesterovReducedPotential α μ t ^ 2)) (Ici t₀) t := by
    intro t ht
    have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
    have hpot : 0 < nesterovReducedPotential α μ t :=
      nesterovReducedPotential_pos_of_gt hμ ht₀ hlt ht
    exact hasDerivWithinAt_nesterovReducedEnergy h ht ht_pos hpot.ne'
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici t₀)
    (fun t ht ↦ (hderiv t ht).continuousWithinAt)
    (fun t ht ↦ (hderiv t (interior_subset ht)).mono interior_subset)
    (fun t ht ↦ ?_)
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ (interior_subset ht)
  have hα0 : 0 ≤ α := by linarith
  have hα2 : 0 ≤ α - 2 := sub_nonneg.mpr hα
  have hnum : 0 ≤ ((α / 2) * t ^ (α / 2 - 1) * y t + t ^ (α / 2) * y' t) ^ 2 *
      (α * (α - 2) / (2 * t ^ 3)) / (2 * nesterovReducedPotential α μ t ^ 2) := by
    positivity
  simp only [neg_mul, neg_div]
  exact neg_nonpos.mpr hnum

/-- Explicit Liouville amplitude decay `O(t ^ (-α / 2))` on `[t₀, ∞)`:
if `2 ≤ α`, `0 < μ`, `0 < t₀`, `α * (α - 2) < 4 * μ * t₀ ^ 2`, and `(y, y')` solves the
Nesterov ODE pair system on `[t₀, ∞)`, then for all `t ≥ t₀`:
`‖y t‖ ≤ Real.sqrt (2 * nesterovReducedEnergy α μ y y' t₀) * t ^ (-α / 2)`. -/
theorem nesterov_amplitude_decay_on_Ici {α μ t₀ : ℝ} (hα : 2 ≤ α) (hμ : 0 < μ)
    (ht₀ : 0 < t₀) (hlt : α * (α - 2) < 4 * μ * t₀ ^ 2) {y y' : ℝ → ℝ}
    (h : IsNesterovODEPairOn α μ y y' (Ici t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    ‖y t‖ ≤ Real.sqrt (2 * nesterovReducedEnergy α μ y y' t₀) * t ^ (-α / 2) := by
  have ht_pos : 0 < t := lt_of_lt_of_le ht₀ ht
  have hpot : 0 < nesterovReducedPotential α μ t :=
    nesterovReducedPotential_pos_of_gt hμ ht₀ hlt ht
  have hlb := half_mul_nesterovEnvelope_sq_le hpot y y'
  have hanti := antitoneOn_nesterovReducedEnergy hα hμ ht₀ hlt h self_mem_Ici ht ht
  have hsq : |nesterovEnvelope α y t| ^ 2 ≤ 2 * nesterovReducedEnergy α μ y y' t₀ := by
    rw [sq_abs]
    linarith
  have habs : |nesterovEnvelope α y t| ≤ Real.sqrt (2 * nesterovReducedEnergy α μ y y' t₀) :=
    Real.le_sqrt_of_sq_le hsq
  rw [Real.norm_eq_abs, abs_eq_rpow_neg_mul_nesterovEnvelope ht_pos, mul_comm]
  exact mul_le_mul_of_nonneg_right habs (Real.rpow_nonneg ht_pos.le (-α / 2))

/-- Existential `O(t ^ (-α / 2))` amplitude decay on `[t₀, ∞)` under the Liouville regime. -/
theorem exists_amplitude_decay_on_Ici {α μ t₀ : ℝ} (hα : 2 ≤ α) (hμ : 0 < μ)
    (ht₀ : 0 < t₀) (hlt : α * (α - 2) < 4 * μ * t₀ ^ 2) {y y' : ℝ → ℝ}
    (h : IsNesterovODEPairOn α μ y y' (Ici t₀)) :
    ∃ C ≥ 0, ∀ t ≥ t₀, ‖y t‖ ≤ C * t ^ (-α / 2) :=
  ⟨Real.sqrt (2 * nesterovReducedEnergy α μ y y' t₀), Real.sqrt_nonneg _,
    fun _ ht ↦ nesterov_amplitude_decay_on_Ici hα hμ ht₀ hlt h ht⟩

/-- Liouville `O(t ^ (-α / 2))` amplitude decay for classical `C²` solutions
`ODE.IsNesterovODESolOn` on `[t₀, ∞)`. -/
theorem nesterov_amplitude_decay_sol_on_Ici {α μ t₀ : ℝ} (hα : 2 ≤ α) (hμ : 0 < μ)
    (ht₀ : 0 < t₀) (hlt : α * (α - 2) < 4 * μ * t₀ ^ 2) {y : ℝ → ℝ}
    (h : IsNesterovODESolOn α μ y (Ici t₀)) {t : ℝ} (ht : t₀ ≤ t) :
    ‖y t‖ ≤ Real.sqrt (2 * nesterovReducedEnergy α μ y (deriv y) t₀) * t ^ (-α / 2) :=
  nesterov_amplitude_decay_on_Ici hα hμ ht₀ hlt h.isNesterovODEPairOn ht

end LiouvilleEnvelope

/-! ### 4. Concrete Active and Sharpness Witnesses -/

section Witnesses

/-- Zeroth spherical Bessel profile `j₀(t) = sin t / t`, solving the critical Nesterov ODE
`y''(t) + (2 / t) * y'(t) + y(t) = 0` on `(0, ∞)`. -/
noncomputable def sphericalBesselZero (t : ℝ) : ℝ := Real.sin t / t

/-- Explicit defining formula for `ODE.sphericalBesselZero`. -/
theorem sphericalBesselZero_def :
    sphericalBesselZero = fun t ↦ Real.sin t / t := rfl

@[simp, grind =]
theorem sphericalBesselZero_apply (t : ℝ) :
    sphericalBesselZero t = Real.sin t / t := rfl

/-- Derivative formula for `ODE.sphericalBesselZero` on `(0, ∞)`. -/
private theorem hasDerivAt_sphericalBesselZero {t : ℝ} (ht : 0 < t) :
    HasDerivAt sphericalBesselZero ((t * Real.cos t - Real.sin t) / t ^ 2) t := by
  have hdiv := (Real.hasDerivAt_sin t).div (hasDerivAt_id t) ht.ne'
  refine hdiv.congr_deriv ?_
  simp only [id_eq]
  ring

/-- Active witness: `(sphericalBesselZero, t ↦ (t * cos t - sin t) / t^2)` solves the critical
Nesterov ODE pair system at `(α, μ) = (2, 1)` on `(0, ∞)`. -/
theorem isNesterovODEPairOn_sphericalBesselZero :
    IsNesterovODEPairOn 2 1 sphericalBesselZero
      (fun t ↦ (t * Real.cos t - Real.sin t) / t ^ 2) (Ioi 0) := by
  refine ⟨fun t ht ↦ (hasDerivAt_sphericalBesselZero ht).hasDerivWithinAt, fun t ht ↦ ?_⟩
  have hnum : HasDerivAt (fun s : ℝ ↦ s * Real.cos s - Real.sin s)
      ((1 * Real.cos t + t * (-Real.sin t)) - Real.cos t) t :=
    ((hasDerivAt_id t).mul (Real.hasDerivAt_cos t)).sub (Real.hasDerivAt_sin t)
  have hden : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t ^ 1 * 1) t :=
    (hasDerivAt_id t).pow 2
  have hdiv := hnum.div hden (sq_pos_of_pos ht).ne'
  refine hdiv.hasDerivWithinAt.congr_deriv ?_
  rw [sphericalBesselZero_apply]
  field_simp [ht.ne']
  ring

/-- Active witness: `ODE.sphericalBesselZero` is a classical `C²` solution of the critical
Nesterov ODE at `(α, μ) = (2, 1)` on `(0, ∞)`. -/
theorem isNesterovODESolOn_sphericalBesselZero :
    IsNesterovODESolOn 2 1 sphericalBesselZero (Ioi 0) := by
  have hp := isNesterovODEPairOn_sphericalBesselZero
  have hderiv_eq : ∀ s ∈ Ioi (0 : ℝ),
      deriv sphericalBesselZero s = (s * Real.cos s - Real.sin s) / s ^ 2 :=
    fun s hs ↦ (hasDerivAt_sphericalBesselZero hs).deriv
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [hderiv_eq t ht]
    exact hp.1 t ht
  · have hev : deriv sphericalBesselZero =ᶠ[𝓝 t]
        fun s ↦ (s * Real.cos s - Real.sin s) / s ^ 2 :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hderiv_eq s hs
    have hd2 : HasDerivAt (deriv sphericalBesselZero)
        (-((2 / t) * ((t * Real.cos t - Real.sin t) / t ^ 2) +
          1 * sphericalBesselZero t)) t :=
      ((hp.2 t ht).hasDerivAt (isOpen_Ioi.mem_nhds ht)).congr_of_eventuallyEq hev
    have hid2 : iteratedDeriv 2 sphericalBesselZero t =
        -((2 / t) * ((t * Real.cos t - Real.sin t) / t ^ 2) +
          1 * sphericalBesselZero t) := by
      rw [iteratedDeriv_succ', iteratedDeriv_one]
      exact hd2.deriv
    rw [hid2]
    exact hd2.hasDerivWithinAt
  · have hev : deriv sphericalBesselZero =ᶠ[𝓝 t]
        fun s ↦ (s * Real.cos s - Real.sin s) / s ^ 2 :=
      Filter.mem_of_superset (isOpen_Ioi.mem_nhds ht) fun s hs ↦ hderiv_eq s hs
    have hd2 : HasDerivAt (deriv sphericalBesselZero)
        (-((2 / t) * ((t * Real.cos t - Real.sin t) / t ^ 2) +
          1 * sphericalBesselZero t)) t :=
      ((hp.2 t ht).hasDerivAt (isOpen_Ioi.mem_nhds ht)).congr_of_eventuallyEq hev
    rw [nesterovODEOp_apply, iteratedDeriv_succ', iteratedDeriv_one, hd2.deriv,
      hderiv_eq t ht]
    ring

/-- Right-hand limit of `ODE.sphericalBesselZero` at `0⁺`: `sin t / t → 1`. -/
theorem tendsto_sphericalBesselZero_nhdsGT_zero :
    Tendsto sphericalBesselZero (𝓝[>] 0) (𝓝 1) := by
  have hsinc : Tendsto Real.sinc (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.sinc_zero] using
      tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_sinc.continuousAt (x := 0))
  refine hsinc.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  rw [Real.sinc_of_ne_zero ht.ne', sphericalBesselZero_apply]

/-- Right-hand limit of `t * sphericalBesselZero'(t)` at `0⁺`:
`t * ((t * cos t - sin t) / t^2) → 0`. -/
theorem tendsto_mul_deriv_sphericalBesselZero_nhdsGT_zero :
    Tendsto (fun t : ℝ ↦ t * ((t * Real.cos t - Real.sin t) / t ^ 2)) (𝓝[>] 0) (𝓝 0) := by
  have hcos : Tendsto Real.cos (𝓝[>] 0) (𝓝 1) := by
    simpa only [Real.cos_zero] using
      tendsto_nhdsWithin_of_tendsto_nhds (Real.continuous_cos.continuousAt (x := 0))
  have hdiff : Tendsto (fun t : ℝ ↦ Real.cos t - sphericalBesselZero t) (𝓝[>] 0) (𝓝 0) := by
    simpa using hcos.sub tendsto_sphericalBesselZero_nhdsGT_zero
  refine hdiff.congr' ?_
  filter_upwards [eventually_mem_nhdsWithin] with t (ht : 0 < t)
  rw [sphericalBesselZero_apply]
  field_simp [ht.ne']

/-- Exact `O(1/t²)` bound for `ODE.sphericalBesselZero` deduced from
`ODE.nesterov_objective_decay_of_tendsto_zero`:
`(1 / 2) * 1 * (sin t / t) ^ 2 ≤ 1 / (2 * t ^ 2)` for all `t > 0`. -/
theorem sphericalBesselZero_objective_decay {t : ℝ} (ht : 0 < t) :
    (1 / 2) * (1 : ℝ) * (Real.sin t / t) ^ 2 ≤ 1 / (2 * t ^ 2) := by
  have hdec := nesterov_objective_decay_of_tendsto_zero
    (le_refl 2) zero_le_one isNesterovODEPairOn_sphericalBesselZero
    tendsto_sphericalBesselZero_nhdsGT_zero
    tendsto_mul_deriv_sphericalBesselZero_nhdsGT_zero ht
  rw [sphericalBesselZero_apply] at hdec
  convert hdec using 1
  ring

/-- Sharpness witness (part 1): `Real.cos` is a global classical `C²` solution of the
zero-friction Nesterov ODE at `(α, μ) = (0, 1)` on `Set.univ`. -/
theorem isNesterovODESolOn_cos_zero_one :
    IsNesterovODESolOn 0 1 Real.cos univ := by
  have hd1 : deriv Real.cos = fun s ↦ -Real.sin s := funext fun s ↦
    (Real.hasDerivAt_cos s).deriv
  have hd2 : ∀ s : ℝ, HasDerivAt (deriv Real.cos) (-Real.cos s) s := fun s ↦ by
    rw [hd1]
    exact (Real.hasDerivAt_sin s).neg
  refine ⟨fun t _ ↦ ?_, fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · rw [hd1]
    exact (Real.hasDerivAt_cos t).hasDerivWithinAt
  · rw [iteratedDeriv_succ', iteratedDeriv_one, (hd2 t).deriv]
    exact (hd2 t).hasDerivWithinAt
  · rw [nesterovODEOp_apply, iteratedDeriv_succ', iteratedDeriv_one, (hd2 t).deriv, hd1]
    ring

/-- Sharpness witness (part 2): at `t = 2 * π * (k + 1)`, the zero-friction solution
`Real.cos` has constant objective value `(1 / 2) * 1 * (cos t)^2 = 1 / 2`. -/
theorem cos_zero_one_objective_at_two_pi_mul (k : ℕ) :
    (1 / 2) * (1 : ℝ) * (Real.cos (2 * Real.pi * ((k : ℝ) + 1))) ^ 2 = 1 / 2 := by
  have hcos : Real.cos (2 * Real.pi * ((k : ℝ) + 1)) = 1 := by
    have hmul : (2 * Real.pi * ((k : ℝ) + 1)) = ↑(k + 1) * (2 * Real.pi) := by
      push_cast
      ring
    rw [hmul, Real.cos_nat_mul_two_pi]
  rw [hcos]
  norm_num

/-- Sharpness witness (part 3): the condition `2 ≤ α` in
`ODE.nesterov_objective_decay_of_tendsto_zero` is sharp; at `α = 0, μ = 1`, `Real.cos`
satisfies `IsNesterovODESolOn 0 1 Real.cos univ` (and `cos 0 = 1`, `t * cos'(t) → 0`), yet
fails any `O(1/t²)` bound `C / (2 * t ^ 2)`. -/
theorem not_objective_decay_cos_zero_one :
    ¬ ∃ C : ℝ, ∀ t > 0, (1 / 2) * (1 : ℝ) * (Real.cos t) ^ 2 ≤ C / (2 * t ^ 2) := by
  rintro ⟨C, hC⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (max C 0)
  have hkC : C < (k : ℝ) := lt_of_le_of_lt (le_max_left C 0) hk
  have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (le_max_right C 0) hk
  let t : ℝ := 2 * Real.pi * ((k : ℝ) + 1)
  have ht_pos : 0 < t := by positivity
  have hbound := hC t ht_pos
  rw [cos_zero_one_objective_at_two_pi_mul k, le_div_iff₀ (by positivity)] at hbound
  have hpi : (2 : ℝ) ≤ Real.pi := Real.two_le_pi
  have h1 : (1 : ℝ) < t := by
    dsimp only [t]
    nlinarith
  have h2 : C < t ^ 2 := by
    have hkt : (k : ℝ) < t := by
      dsimp only [t]
      nlinarith
    have ht_lt_sq : t < t ^ 2 := by nlinarith
    linarith
  linarith

end Witnesses

end ODE
