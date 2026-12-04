module

public import PaperLib.Analysis.ODE.ControlBarrier
public import PaperLib.Optimization.Control.StateRollout
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Strict Dissipativity and Finite-Horizon Turnpike Bounds in Discrete-Time Optimal Control

Coordinate-free foundations for strict dissipativity and finite-horizon turnpike cardinality
estimates in discrete-time nonlinear optimal control on general state and control spaces
(`Type*`):

1. **Controlled equilibria and steady-state invariance**: `Dynamics.IsDiscreteEquilibrium` and
   invariance of `PaperLib.Dynamics.stateRollout` under equilibrium controls.
2. **Strict dissipativity**: `Dynamics.IsStrictlyXUDissipative`, `Dynamics.IsStrictlyXDissipative`,
   and trajectory-level `Dynamics.IsStrictlyXDissipativeAlong`, with product-metric reduction from
   strict $(x, u)$-dissipativity to strict $x$-dissipativity, zero-storage criteria, and
   telescoping dissipation inequalities.
3. **Exponential reachability and finite-horizon turnpike bounds**: `Dynamics.HasExpReachability`,
   `Dynamics.turnpikeVisitSet`, `Dynamics.turnpikeExitSet`, geometric series value bounds, and
   the finite-horizon turnpike cardinality estimates `Dynamics.turnpikeExitSet_card_le` and
   `Dynamics.turnpikeVisitSet_card_ge`.

## Main declarations

- `Dynamics.IsDiscreteEquilibrium`, `Dynamics.stateRollout_eq_of_isDiscreteEquilibrium`.
- `Dynamics.IsStrictlyXUDissipative`, `Dynamics.IsStrictlyXDissipative`,
  `Dynamics.IsStrictlyXDissipativeAlong`,
  `Dynamics.IsStrictlyXUDissipative.isStrictlyXDissipative`,
  `Dynamics.isStrictlyXUDissipative_zeroStorage`,
  `Dynamics.IsStrictlyXDissipative.isStrictlyXDissipativeAlong`,
  `Dynamics.IsStrictlyXDissipativeAlong.sum_le`.
- `Dynamics.HasExpReachability`, `Dynamics.HasExpReachability.exists_sum_stageCost_le`.
- `Dynamics.turnpikeVisitSet`, `Dynamics.turnpikeExitSet`,
  `Dynamics.turnpikeVisitSet_card_add_turnpikeExitSet_card`,
  `Dynamics.turnpikeExitSet_card_le`, `Dynamics.turnpikeVisitSet_card_ge`.
-/

public section

open Finset Set
open scoped BigOperators
open PaperLib.Dynamics (stateRollout stateRollout_succ)

namespace Dynamics

/-! ### 1. Controlled Equilibria and Steady-State Rollout Invariance -/

section Equilibrium
variable {X U : Type*}

/-- A pair `(xBar, uBar)` is a controlled equilibrium of the autonomous discrete-time transition
`f : X → U → X` if `f xBar uBar = xBar`. -/
def IsDiscreteEquilibrium (f : X → U → X) (xBar : X) (uBar : U) : Prop :=
  f xBar uBar = xBar

/-- Definitional unfolding of `Dynamics.IsDiscreteEquilibrium`. -/
theorem isDiscreteEquilibrium_def (f : X → U → X) (xBar : X) (uBar : U) :
    IsDiscreteEquilibrium f xBar uBar = (f xBar uBar = xBar) := by
  unfold IsDiscreteEquilibrium; rfl

/-- Characterization of `Dynamics.IsDiscreteEquilibrium`. -/
@[simp, grind =]
theorem isDiscreteEquilibrium_iff {f : X → U → X} {xBar : X} {uBar : U} :
    IsDiscreteEquilibrium f xBar uBar ↔ f xBar uBar = xBar := by
  unfold IsDiscreteEquilibrium; exact Iff.rfl

/-- An equilibrium state `xBar` remains invariant under `PaperLib.Dynamics.stateRollout`
whenever the applied control equals `uBar` on all prior steps. -/
theorem stateRollout_eq_of_isDiscreteEquilibrium {f : X → U → X} {xBar : X} {uBar : U}
    (heq : IsDiscreteEquilibrium f xBar uBar) {u : ℕ → U} {N : ℕ}
    (hu : ∀ k < N, u k = uBar) {k : ℕ} (hk : k ≤ N) :
    stateRollout (fun _ ↦ f) xBar u k = xBar := by
  rw [isDiscreteEquilibrium_iff] at heq
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [stateRollout_succ, ih (Nat.le_of_succ_le hk), hu k (Nat.lt_of_succ_le hk), heq]

end Equilibrium

/-! ### 2. Strict Dissipativity and Telescoping Inequalities -/

section Dissipativity
variable {X U : Type*}

/-- Strict `(x, u)`-dissipativity of `f : X → U → X` with stage cost `ℓ : X → U → ℝ` at
`(xBar, uBar)` with storage function `lam : X → ℝ` and class-$\mathcal{K}$ rate `α`. -/
def IsStrictlyXUDissipative [PseudoMetricSpace X] [PseudoMetricSpace U]
    (f : X → U → X) (ℓ : X → U → ℝ) (xBar : X) (uBar : U)
    (lam : X → ℝ) (α : ℝ → ℝ) : Prop :=
  ODE.IsClassK α ∧ ∀ x u,
    lam (f x u) - lam x ≤ -α (dist (x, u) (xBar, uBar)) + ℓ x u - ℓ xBar uBar

/-- Definitional unfolding of `Dynamics.IsStrictlyXUDissipative`. -/
theorem isStrictlyXUDissipative_def [PseudoMetricSpace X] [PseudoMetricSpace U]
    (f : X → U → X) (ℓ : X → U → ℝ) (xBar : X) (uBar : U)
    (lam : X → ℝ) (α : ℝ → ℝ) :
    IsStrictlyXUDissipative f ℓ xBar uBar lam α =
      (ODE.IsClassK α ∧ ∀ x u,
        lam (f x u) - lam x ≤ -α (dist (x, u) (xBar, uBar)) + ℓ x u - ℓ xBar uBar) := by
  unfold IsStrictlyXUDissipative; rfl

/-- Characterization of `Dynamics.IsStrictlyXUDissipative`. -/
theorem isStrictlyXUDissipative_iff [PseudoMetricSpace X] [PseudoMetricSpace U]
    {f : X → U → X} {ℓ : X → U → ℝ} {xBar : X} {uBar : U}
    {lam : X → ℝ} {α : ℝ → ℝ} :
    IsStrictlyXUDissipative f ℓ xBar uBar lam α ↔
      ODE.IsClassK α ∧ ∀ x u,
        lam (f x u) - lam x ≤ -α (dist (x, u) (xBar, uBar)) + ℓ x u - ℓ xBar uBar := by
  unfold IsStrictlyXUDissipative; exact Iff.rfl

/-- Strict `x`-dissipativity of `f : X → U → X` with stage cost `ℓ : X → U → ℝ` at `(xBar, uBar)`
with storage function `lam : X → ℝ` and class-$\mathcal{K}$ rate `α`. -/
def IsStrictlyXDissipative [PseudoMetricSpace X]
    (f : X → U → X) (ℓ : X → U → ℝ) (xBar : X) (uBar : U)
    (lam : X → ℝ) (α : ℝ → ℝ) : Prop :=
  ODE.IsClassK α ∧ ∀ x u,
    lam (f x u) - lam x ≤ -α (dist x xBar) + ℓ x u - ℓ xBar uBar

/-- Definitional unfolding of `Dynamics.IsStrictlyXDissipative`. -/
theorem isStrictlyXDissipative_def [PseudoMetricSpace X]
    (f : X → U → X) (ℓ : X → U → ℝ) (xBar : X) (uBar : U)
    (lam : X → ℝ) (α : ℝ → ℝ) :
    IsStrictlyXDissipative f ℓ xBar uBar lam α =
      (ODE.IsClassK α ∧ ∀ x u,
        lam (f x u) - lam x ≤ -α (dist x xBar) + ℓ x u - ℓ xBar uBar) := by
  unfold IsStrictlyXDissipative; rfl

/-- Characterization of `Dynamics.IsStrictlyXDissipative`. -/
theorem isStrictlyXDissipative_iff [PseudoMetricSpace X]
    {f : X → U → X} {ℓ : X → U → ℝ} {xBar : X} {uBar : U}
    {lam : X → ℝ} {α : ℝ → ℝ} :
    IsStrictlyXDissipative f ℓ xBar uBar lam α ↔
      ODE.IsClassK α ∧ ∀ x u,
        lam (f x u) - lam x ≤ -α (dist x xBar) + ℓ x u - ℓ xBar uBar := by
  unfold IsStrictlyXDissipative; exact Iff.rfl

/-- Strict `(x, u)`-dissipativity implies strict `x`-dissipativity in the product metric. -/
theorem IsStrictlyXUDissipative.isStrictlyXDissipative
    [PseudoMetricSpace X] [PseudoMetricSpace U]
    {f : X → U → X} {ℓ : X → U → ℝ} {xBar : X} {uBar : U}
    {lam : X → ℝ} {α : ℝ → ℝ}
    (h : IsStrictlyXUDissipative f ℓ xBar uBar lam α) :
    IsStrictlyXDissipative f ℓ xBar uBar lam α := by
  rw [isStrictlyXUDissipative_iff] at h
  rw [isStrictlyXDissipative_iff]
  refine ⟨h.1, fun x u ↦ ?_⟩
  have hdist : dist x xBar ≤ dist (x, u) (xBar, uBar) := by
    rw [Prod.dist_eq]
    exact le_max_left _ _
  have hle : α (dist x xBar) ≤ α (dist (x, u) (xBar, uBar)) :=
    h.1.monotoneOn dist_nonneg dist_nonneg hdist
  linarith [h.2 x u]

/-- Zero-storage criterion for strict `(x, u)`-dissipativity when `ℓ xBar uBar = 0` and
`α (dist (x, u) (xBar, uBar)) ≤ ℓ x u`. -/
theorem isStrictlyXUDissipative_zeroStorage
    [PseudoMetricSpace X] [PseudoMetricSpace U]
    (f : X → U → X) {ℓ : X → U → ℝ} {xBar : X} {uBar : U} {α : ℝ → ℝ}
    (hα : ODE.IsClassK α) (hzero : ℓ xBar uBar = 0)
    (hbound : ∀ x u, α (dist (x, u) (xBar, uBar)) ≤ ℓ x u) :
    IsStrictlyXUDissipative f ℓ xBar uBar (fun _ ↦ 0) α := by
  rw [isStrictlyXUDissipative_iff]
  refine ⟨hα, fun x u ↦ ?_⟩
  simp only [sub_self, hzero, sub_zero]
  linarith [hbound x u]

/-- Trajectory-wise strict `x`-dissipativity along `(x, u)` over `0 ≤ k < N`. -/
def IsStrictlyXDissipativeAlong [PseudoMetricSpace X]
    (ℓ : X → U → ℝ) (xBar : X) (uBar : U)
    (lam : X → ℝ) (α : ℝ → ℝ) (x : ℕ → X) (u : ℕ → U) (N : ℕ) : Prop :=
  ODE.IsClassK α ∧ ∀ k < N,
    lam (x (k + 1)) - lam (x k) ≤ -α (dist (x k) xBar) + ℓ (x k) (u k) - ℓ xBar uBar

/-- Definitional unfolding of `Dynamics.IsStrictlyXDissipativeAlong`. -/
theorem isStrictlyXDissipativeAlong_def [PseudoMetricSpace X]
    (ℓ : X → U → ℝ) (xBar : X) (uBar : U)
    (lam : X → ℝ) (α : ℝ → ℝ) (x : ℕ → X) (u : ℕ → U) (N : ℕ) :
    IsStrictlyXDissipativeAlong ℓ xBar uBar lam α x u N =
      (ODE.IsClassK α ∧ ∀ k < N,
        lam (x (k + 1)) - lam (x k) ≤ -α (dist (x k) xBar) + ℓ (x k) (u k) - ℓ xBar uBar) := by
  unfold IsStrictlyXDissipativeAlong; rfl

/-- Characterization of `Dynamics.IsStrictlyXDissipativeAlong`. -/
theorem isStrictlyXDissipativeAlong_iff [PseudoMetricSpace X]
    {ℓ : X → U → ℝ} {xBar : X} {uBar : U}
    {lam : X → ℝ} {α : ℝ → ℝ} {x : ℕ → X} {u : ℕ → U} {N : ℕ} :
    IsStrictlyXDissipativeAlong ℓ xBar uBar lam α x u N ↔
      ODE.IsClassK α ∧ ∀ k < N,
        lam (x (k + 1)) - lam (x k) ≤ -α (dist (x k) xBar) + ℓ (x k) (u k) - ℓ xBar uBar := by
  unfold IsStrictlyXDissipativeAlong; exact Iff.rfl

/-- System-wide strict `x`-dissipativity implies trajectory-wise strict `x`-dissipativity along
every rolled-out trajectory. -/
theorem IsStrictlyXDissipative.isStrictlyXDissipativeAlong [PseudoMetricSpace X]
    {f : X → U → X} {ℓ : X → U → ℝ} {xBar : X} {uBar : U}
    {lam : X → ℝ} {α : ℝ → ℝ}
    (h : IsStrictlyXDissipative f ℓ xBar uBar lam α) (x₀ : X) (u : ℕ → U) (N : ℕ) :
    IsStrictlyXDissipativeAlong ℓ xBar uBar lam α (stateRollout (fun _ ↦ f) x₀ u) u N := by
  rw [isStrictlyXDissipative_iff] at h
  rw [isStrictlyXDissipativeAlong_iff]
  exact ⟨h.1, fun k _ ↦ by
    simpa [stateRollout_succ] using h.2 (stateRollout (fun _ ↦ f) x₀ u k) (u k)⟩

/-- Telescoping storage inequality along a strictly `x`-dissipative trajectory over `0 ≤ k < N`. -/
theorem IsStrictlyXDissipativeAlong.sum_le [PseudoMetricSpace X]
    {ℓ : X → U → ℝ} {xBar : X} {uBar : U}
    {lam : X → ℝ} {α : ℝ → ℝ} {x : ℕ → X} {u : ℕ → U} {N : ℕ}
    (h : IsStrictlyXDissipativeAlong ℓ xBar uBar lam α x u N) :
    lam (x N) - lam (x 0) + ∑ k ∈ Finset.range N, α (dist (x k) xBar) ≤
      (∑ k ∈ Finset.range N, ℓ (x k) (u k)) - (N : ℝ) * ℓ xBar uBar := by
  rw [isStrictlyXDissipativeAlong_iff] at h
  induction N with
  | zero => simp
  | succ N ih =>
    have hprev : IsStrictlyXDissipativeAlong ℓ xBar uBar lam α x u N :=
      isStrictlyXDissipativeAlong_iff.mpr ⟨h.1, fun k hk ↦ h.2 k (Nat.lt_succ_of_lt hk)⟩
    have hstep := h.2 N (Nat.lt_succ_self N)
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.cast_add, Nat.cast_one]
    linarith [ih hprev]

end Dissipativity

/-! ### 3. Exponential Reachability and Finite-Horizon Turnpike Cardinality Bounds -/

section Turnpike
variable {X U : Type*}

/-- Exponential reachability of `(xBar, uBar)` from initial set `X₀` with decay parameters
`β > 0`, `0 ≤ ρ < 1`, and class-$\mathcal{K}$ upper comparison function `αHat`, assuming the
stage cost satisfies `ℓ x u ≤ αHat (dist (x, u) (xBar, uBar))` (as for shifted stage costs with
`ℓ xBar uBar = 0`). -/
def HasExpReachability [PseudoMetricSpace X] [PseudoMetricSpace U]
    (f : X → U → X) (ℓ : X → U → ℝ) (xBar : X) (uBar : U)
    (X₀ : Set X) (β ρ : ℝ) (αHat : ℝ → ℝ) : Prop :=
  0 < β ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ODE.IsClassK αHat ∧
    (∀ x u, ℓ x u ≤ αHat (dist (x, u) (xBar, uBar))) ∧
    ∀ x₀ ∈ X₀, ∃ uTil : ℕ → U, ∀ k : ℕ,
      αHat (dist (stateRollout (fun _ ↦ f) x₀ uTil k, uTil k) (xBar, uBar)) ≤ β * ρ ^ k

/-- Definitional unfolding of `Dynamics.HasExpReachability`. -/
theorem hasExpReachability_def [PseudoMetricSpace X] [PseudoMetricSpace U]
    (f : X → U → X) (ℓ : X → U → ℝ) (xBar : X) (uBar : U)
    (X₀ : Set X) (β ρ : ℝ) (αHat : ℝ → ℝ) :
    HasExpReachability f ℓ xBar uBar X₀ β ρ αHat =
      (0 < β ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ODE.IsClassK αHat ∧
        (∀ x u, ℓ x u ≤ αHat (dist (x, u) (xBar, uBar))) ∧
        ∀ x₀ ∈ X₀, ∃ uTil : ℕ → U, ∀ k : ℕ,
          αHat (dist (stateRollout (fun _ ↦ f) x₀ uTil k, uTil k) (xBar, uBar)) ≤ β * ρ ^ k) := by
  unfold HasExpReachability; rfl

/-- Characterization of `Dynamics.HasExpReachability`. -/
theorem hasExpReachability_iff [PseudoMetricSpace X] [PseudoMetricSpace U]
    {f : X → U → X} {ℓ : X → U → ℝ} {xBar : X} {uBar : U}
    {X₀ : Set X} {β ρ : ℝ} {αHat : ℝ → ℝ} :
    HasExpReachability f ℓ xBar uBar X₀ β ρ αHat ↔
      0 < β ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ODE.IsClassK αHat ∧
        (∀ x u, ℓ x u ≤ αHat (dist (x, u) (xBar, uBar))) ∧
        ∀ x₀ ∈ X₀, ∃ uTil : ℕ → U, ∀ k : ℕ,
          αHat (dist (stateRollout (fun _ ↦ f) x₀ uTil k, uTil k) (xBar, uBar)) ≤ β * ρ ^ k := by
  unfold HasExpReachability; exact Iff.rfl

private lemma sum_geom_le_div_one_sub {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) (N : ℕ) :
    (∑ k ∈ Finset.range N, ρ ^ k) ≤ 1 / (1 - ρ) := by
  have h1m : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hne : ρ ≠ 1 := ne_of_lt hρ1
  rw [geom_sum_eq hne]
  have hrew : (ρ ^ N - 1) / (ρ - 1) = (1 - ρ ^ N) / (1 - ρ) := by
    have : ρ - 1 = -(1 - ρ) := by ring
    rw [this, div_neg, neg_div', neg_sub]
  rw [hrew]
  exact div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hρ0 N)) h1m.le

/-- Exponential reachability yields a horizon-uniform geometric upper bound `β / (1 - ρ)` on the
cumulative stage cost of an admissible trajectory starting from any `x₀ ∈ X₀`. -/
theorem HasExpReachability.exists_sum_stageCost_le
    [PseudoMetricSpace X] [PseudoMetricSpace U]
    {f : X → U → X} {ℓ : X → U → ℝ} {xBar : X} {uBar : U}
    {X₀ : Set X} {β ρ : ℝ} {αHat : ℝ → ℝ}
    (hreach : HasExpReachability f ℓ xBar uBar X₀ β ρ αHat)
    {x₀ : X} (hx₀ : x₀ ∈ X₀) (N : ℕ) :
    ∃ uTil : ℕ → U,
      (∑ k ∈ Finset.range N, ℓ (stateRollout (fun _ ↦ f) x₀ uTil k) (uTil k)) ≤
        β / (1 - ρ) := by
  rw [hasExpReachability_iff] at hreach
  rcases hreach with ⟨hβ, hρ0, hρ1, _, hℓ, hex⟩
  obtain ⟨uTil, huTil⟩ := hex x₀ hx₀
  refine ⟨uTil, ?_⟩
  calc
    (∑ k ∈ Finset.range N, ℓ (stateRollout (fun _ ↦ f) x₀ uTil k) (uTil k))
        ≤ ∑ k ∈ Finset.range N, β * ρ ^ k :=
          Finset.sum_le_sum fun k _ ↦ (hℓ _ _).trans (huTil k)
    _ = β * ∑ k ∈ Finset.range N, ρ ^ k := by rw [← Finset.mul_sum]
    _ ≤ β * (1 / (1 - ρ)) :=
          mul_le_mul_of_nonneg_left (sum_geom_le_div_one_sub hρ0 hρ1 N) hβ.le
    _ = β / (1 - ρ) := by ring

/-- Indices `k ∈ {0, ..., N - 1}` where `dist (x k) xBar ≤ ε`. -/
noncomputable def turnpikeVisitSet [PseudoMetricSpace X]
    (xBar : X) (ε : ℝ) (x : ℕ → X) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun k ↦ dist (x k) xBar ≤ ε

/-- Indices `k ∈ {0, ..., N - 1}` where `¬ dist (x k) xBar ≤ ε` (i.e. `ε < dist (x k) xBar`). -/
noncomputable def turnpikeExitSet [PseudoMetricSpace X]
    (xBar : X) (ε : ℝ) (x : ℕ → X) (N : ℕ) : Finset ℕ :=
  (Finset.range N).filter fun k ↦ ¬ dist (x k) xBar ≤ ε

/-- The visit and exit index sets partition `{0, ..., N - 1}`. -/
theorem turnpikeVisitSet_card_add_turnpikeExitSet_card [PseudoMetricSpace X]
    (xBar : X) (ε : ℝ) (x : ℕ → X) (N : ℕ) :
    (turnpikeVisitSet xBar ε x N).card + (turnpikeExitSet xBar ε x N).card = N := by
  unfold turnpikeVisitSet turnpikeExitSet
  rw [Finset.card_filter_add_card_filter_not, Finset.card_range]

/-- **Finite-horizon turnpike exit bound**: along any strictly `x`-dissipative trajectory with
storage variation `lam (x 0) - lam (x N) ≤ Λ` and cumulative relative stage cost `≤ VHat`, the
number of steps outside the `ε`-neighborhood of `xBar` is at most `(Λ + VHat) / α ε`. -/
theorem turnpikeExitSet_card_le [PseudoMetricSpace X]
    {ℓ : X → U → ℝ} {xBar : X} {uBar : U}
    {lam : X → ℝ} {α : ℝ → ℝ} {x : ℕ → X} {u : ℕ → U} {N : ℕ}
    (hdiss : IsStrictlyXDissipativeAlong ℓ xBar uBar lam α x u N)
    {Λ VHat ε : ℝ} (hε : 0 < ε)
    (hlam : lam (x 0) - lam (x N) ≤ Λ)
    (hV : (∑ k ∈ Finset.range N, ℓ (x k) (u k)) - (N : ℝ) * ℓ xBar uBar ≤ VHat) :
    ((turnpikeExitSet xBar ε x N).card : ℝ) ≤ (Λ + VHat) / α ε := by
  have hdiss' := isStrictlyXDissipativeAlong_iff.mp hdiss
  have hαε : 0 < α ε := hdiss'.1.pos hε
  have hsub : turnpikeExitSet xBar ε x N ⊆ Finset.range N := Finset.filter_subset _ _
  have hsum_ge : ((turnpikeExitSet xBar ε x N).card : ℝ) * α ε ≤
      ∑ k ∈ Finset.range N, α (dist (x k) xBar) := by
    calc
      ((turnpikeExitSet xBar ε x N).card : ℝ) * α ε
          = ∑ _k ∈ turnpikeExitSet xBar ε x N, α ε := by
              rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ k ∈ turnpikeExitSet xBar ε x N, α (dist (x k) xBar) := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              unfold turnpikeExitSet at hk
              have hgt : ε < dist (x k) xBar := not_le.mp (Finset.mem_filter.mp hk).2
              exact (hdiss'.1.strictMonoOn hε.le dist_nonneg hgt).le
      _ ≤ ∑ k ∈ Finset.range N, α (dist (x k) xBar) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦ hdiss'.1.nonneg dist_nonneg
  have htele := hdiss.sum_le
  have htot : ((turnpikeExitSet xBar ε x N).card : ℝ) * α ε ≤ Λ + VHat := by linarith
  exact (le_div_iff₀ hαε).mpr htot

/-- **Finite-horizon turnpike visit bound**: under the hypotheses of
`Dynamics.turnpikeExitSet_card_le`, at least `N - (Λ + VHat) / α ε` steps lie in the
`ε`-neighborhood of `xBar`. -/
theorem turnpikeVisitSet_card_ge [PseudoMetricSpace X]
    {ℓ : X → U → ℝ} {xBar : X} {uBar : U}
    {lam : X → ℝ} {α : ℝ → ℝ} {x : ℕ → X} {u : ℕ → U} {N : ℕ}
    (hdiss : IsStrictlyXDissipativeAlong ℓ xBar uBar lam α x u N)
    {Λ VHat ε : ℝ} (hε : 0 < ε)
    (hlam : lam (x 0) - lam (x N) ≤ Λ)
    (hV : (∑ k ∈ Finset.range N, ℓ (x k) (u k)) - (N : ℝ) * ℓ xBar uBar ≤ VHat) :
    (N : ℝ) - (Λ + VHat) / α ε ≤ ((turnpikeVisitSet xBar ε x N).card : ℝ) := by
  have hcard := turnpikeExitSet_card_le hdiss hε hlam hV
  have hpart : ((turnpikeVisitSet xBar ε x N).card : ℝ) +
      ((turnpikeExitSet xBar ε x N).card : ℝ) = (N : ℝ) := by
    exact_mod_cast turnpikeVisitSet_card_add_turnpikeExitSet_card xBar ε x N
  linarith

end Turnpike

end Dynamics
