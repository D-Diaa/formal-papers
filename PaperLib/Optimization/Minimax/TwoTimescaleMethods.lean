module

public import PaperLib.Optimization.GameTheory.VariationalInequality
public import PaperLib.Optimization.FirstOrder.StochasticGradientABC
public import Mathlib.Probability.Independence.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Two-Timescale First-Order Minimax Methods

This module defines and analyzes two-timescale first-order minimax optimization algorithms in real
Hilbert spaces with an unconstrained primal variable `x ∈ X` and a constrained dual variable
`y ∈ C ⊆ Y` (where `C` is nonempty, complete, and convex), together with their stochastic
counterparts and unbiased minibatch gradient oracles under standard Lean axioms:

1. **Unconstrained Hilbert projection**: `Optimization.hilbertProjection_univ` specializes
   `GameTheory.hilbertProjection` to `Set.univ`, recovering the identity map on complete real inner
   product spaces.
2. **Two-timescale projected gradient descent-ascent (GDA)**: `Optimization.twoTimescaleGDAStep`
   and `Optimization.twoTimescaleGDASeq` update the primal coordinate by gradient descent with
   stepsize `ηx` and the dual coordinate by projected gradient ascent with stepsize `ηy`.
3. **Two-timescale projected generalized and standard optimistic GDA (OGDA+ / OGDA)**:
   `Optimization.twoTimescaleGenOGDAStep`, `Optimization.twoTimescaleGenOGDAPairSeq`,
   `Optimization.twoTimescaleGenOGDASeq`, and `Optimization.twoTimescaleOGDASeq` track consecutive
   iterate pairs `(z_k, z_{k-1})` (with `z_{-1} = z_0`), recover the standard `2 * η` vs. `-η`
   optimistic recurrence when `ηx₁ = ηx₂` and `ηy₁ = ηy₂`, and preserve dual feasibility in `C`.
4. **Two-timescale projected extragradient (EG)**: `Optimization.twoTimescaleEGMid`,
   `Optimization.twoTimescaleEGStep`, `Optimization.twoTimescaleEGSeq`, and
   `Optimization.twoTimescaleEGMidSeq` compute the predictor-corrector extragradient iterates with
   separate primal and dual stepsizes.
5. **Past-extragradient (PEG) algebraic reformulation**: `Optimization.pegDualAux` and
   `Optimization.pegPrimalAux` rewrite unconstrained generalized and standard OGDA trajectories in
   past-extragradient form.
6. **Stochastic gradient oracles, minibatch variance reduction, and stochastic sample-path
   iterates**: `Optimization.IsUnbiasedBoundedVarOracle`, `Optimization.minibatchOracle`,
   `Optimization.minibatch_expectation_and_variance_le`, and the sample-path stochastic OGDA+,
   OGDA, and EG recursions with deterministic specialization lemmas.
7. **Bilinear non-vacuity witnesses**: explicit step-1 and step-2 iterates on the canonical
   bilinear saddle problem `f(x, y) = x * y` on `ℝ × ℝ`, together with deterministic oracle
   inhabitation.

## Main declarations

- `Optimization.hilbertProjection_univ`: metric projection onto `Set.univ` is the identity.
- `Optimization.twoTimescaleGDAStep`, `Optimization.twoTimescaleGDASeq`: two-timescale projected
  GDA step and iterate sequence with feasibility and unconstrained simplifications.
- `Optimization.twoTimescaleGenOGDAStep`, `Optimization.twoTimescaleGenOGDAPairSeq`,
  `Optimization.twoTimescaleGenOGDASeq`, `Optimization.twoTimescaleOGDASeq`: two-timescale
  projected OGDA+ and standard OGDA iterates with two-step algebraic forms.
- `Optimization.twoTimescaleEGMid`, `Optimization.twoTimescaleEGStep`,
  `Optimization.twoTimescaleEGSeq`, `Optimization.twoTimescaleEGMidSeq`: two-timescale projected
  extragradient midpoint and iterate sequences.
- `Optimization.pegDualAux`, `Optimization.pegPrimalAux`,
  `Optimization.pegDualAux_succ_of_ogda`, `Optimization.pegPrimalAux_succ_of_ogda`:
  past-extragradient algebraic identities for unconstrained OGDA+ and OGDA.
- `Optimization.IsUnbiasedBoundedVarOracle`, `Optimization.minibatchOracle`,
  `Optimization.minibatch_expectation_and_variance_le`: unbiased bounded-variance stochastic
  minimax oracles and `1 / M` minibatch variance reduction.
- `Optimization.stochTwoTimescaleGenOGDAStep`, `Optimization.stochTwoTimescaleGenOGDAPairSeq`,
  `Optimization.stochTwoTimescaleGenOGDASeq`, `Optimization.stochTwoTimescaleOGDASeq`,
  `Optimization.stochTwoTimescaleEGMid`, `Optimization.stochTwoTimescaleEGStep`,
  `Optimization.stochTwoTimescaleEGSeq`, `Optimization.stochTwoTimescaleEGMidSeq`: stochastic
  sample-path two-timescale OGDA+ / OGDA / EG sequences and their deterministic specializations.
- `Optimization.exists_bilinear_twoTimescale_witness`: concrete non-vacuity witness on
  `f(x, y) = x * y` on `ℝ × ℝ`.
-/

public section

noncomputable section

open Finset MeasureTheory ProbabilityTheory

namespace Optimization

/-! ### 1. Unconstrained Hilbert Projection -/

section UnconstrainedProjection

variable {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]

/-- The Hilbert metric projection onto the full space `Set.univ` is the identity map. -/
theorem hilbertProjection_univ (z : Y) :
    GameTheory.hilbertProjection (Set.univ : Set Y) Set.univ_nonempty isComplete_univ
      convex_univ z = z :=
  GameTheory.hilbertProjection_eq_self Set.univ_nonempty isComplete_univ convex_univ
    (Set.mem_univ z)

end UnconstrainedProjection

/-! ### 2. Two-Timescale Projected Gradient Descent-Ascent (GDA) -/

section TwoTimescaleGDA

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (C : Set Y) (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C)
  (gx : X → Y → X) (gy : X → Y → Y) (ηx ηy : ℝ)

/-- One step of two-timescale projected gradient descent-ascent (GDA) with unconstrained primal
variable in `X` (stepsize `ηx`) and dual variable projected onto `C ⊆ Y` (stepsize `ηy`). -/
def twoTimescaleGDAStep (z : X × Y) : X × Y :=
  (z.1 - ηx • gx z.1 z.2,
    GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • gy z.1 z.2))

/-- Unfolding identity for `Optimization.twoTimescaleGDAStep`. -/
theorem twoTimescaleGDAStep_def :
    twoTimescaleGDAStep C hne hcomp hconv gx gy ηx ηy = fun z ↦
      (z.1 - ηx • gx z.1 z.2,
        GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • gy z.1 z.2)) := by
  rfl

/-- Pointwise evaluation of `Optimization.twoTimescaleGDAStep`. -/
@[simp]
theorem twoTimescaleGDAStep_apply (z : X × Y) :
    twoTimescaleGDAStep C hne hcomp hconv gx gy ηx ηy z =
      (z.1 - ηx • gx z.1 z.2,
        GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • gy z.1 z.2)) := by
  rfl

/-- Dual feasibility after one two-timescale projected GDA step. -/
theorem twoTimescaleGDAStep_snd_mem (z : X × Y) :
    (twoTimescaleGDAStep C hne hcomp hconv gx gy ηx ηy z).2 ∈ C := by
  exact GameTheory.hilbertProjection_mem C hne hcomp hconv _

/-- Iterate sequence of two-timescale projected gradient descent-ascent initialized at `z₀`. -/
def twoTimescaleGDASeq (z₀ : X × Y) : ℕ → X × Y
  | 0 => z₀
  | k + 1 =>
      twoTimescaleGDAStep C hne hcomp hconv gx gy ηx ηy
        (twoTimescaleGDASeq z₀ k)

/-- Unfolding identity for `Optimization.twoTimescaleGDASeq`. -/
theorem twoTimescaleGDASeq_def (z₀ : X × Y) :
    ∀ k : ℕ, twoTimescaleGDASeq C hne hcomp hconv gx gy ηx ηy z₀ k =
      match k with
      | 0 => z₀
      | k + 1 =>
          twoTimescaleGDAStep C hne hcomp hconv gx gy ηx ηy
            (twoTimescaleGDASeq C hne hcomp hconv gx gy ηx ηy z₀ k) := by
  intro k
  cases k <;> rfl

/-- Initial iterate of `Optimization.twoTimescaleGDASeq`. -/
@[simp]
theorem twoTimescaleGDASeq_zero (z₀ : X × Y) :
    twoTimescaleGDASeq C hne hcomp hconv gx gy ηx ηy z₀ 0 = z₀ := by
  rfl

/-- Successor iterate of `Optimization.twoTimescaleGDASeq`. -/
@[simp]
theorem twoTimescaleGDASeq_succ (z₀ : X × Y) (k : ℕ) :
    twoTimescaleGDASeq C hne hcomp hconv gx gy ηx ηy z₀ (k + 1) =
      twoTimescaleGDAStep C hne hcomp hconv gx gy ηx ηy
        (twoTimescaleGDASeq C hne hcomp hconv gx gy ηx ηy z₀ k) := by
  rfl

/-- Primal coordinate recurrence for `Optimization.twoTimescaleGDASeq`. -/
theorem twoTimescaleGDASeq_fst_succ (z₀ : X × Y) (k : ℕ) :
    let z := twoTimescaleGDASeq C hne hcomp hconv gx gy ηx ηy z₀
    (z (k + 1)).1 = (z k).1 - ηx • gx (z k).1 (z k).2 := by
  rfl

/-- Dual coordinate recurrence for `Optimization.twoTimescaleGDASeq`. -/
theorem twoTimescaleGDASeq_snd_succ (z₀ : X × Y) (k : ℕ) :
    let z := twoTimescaleGDASeq C hne hcomp hconv gx gy ηx ηy z₀
    (z (k + 1)).2 = GameTheory.hilbertProjection C hne hcomp hconv
      ((z k).2 + ηy • gy (z k).1 (z k).2) := by
  rfl

/-- Every positive-index dual iterate of `Optimization.twoTimescaleGDASeq` lies in `C`. -/
theorem twoTimescaleGDASeq_snd_mem_of_pos (z₀ : X × Y) {k : ℕ} (hk : 1 ≤ k) :
    (twoTimescaleGDASeq C hne hcomp hconv gx gy ηx ηy z₀ k).2 ∈ C := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk) with ⟨m, rfl⟩
  exact twoTimescaleGDAStep_snd_mem C hne hcomp hconv gx gy ηx ηy _

/-- Every dual iterate of `Optimization.twoTimescaleGDASeq` lies in `C` when `z₀.2 ∈ C`. -/
theorem twoTimescaleGDASeq_snd_mem {z₀ : X × Y} (hz₀ : z₀.2 ∈ C) (k : ℕ) :
    (twoTimescaleGDASeq C hne hcomp hconv gx gy ηx ηy z₀ k).2 ∈ C := by
  cases k with
  | zero => exact hz₀
  | succ m => exact twoTimescaleGDAStep_snd_mem C hne hcomp hconv gx gy ηx ηy _

/-- Unconstrained dual update of `Optimization.twoTimescaleGDASeq` when `C = Set.univ`. -/
theorem twoTimescaleGDASeq_univ_snd_succ [CompleteSpace Y] (z₀ : X × Y) (k : ℕ) :
    let z := twoTimescaleGDASeq (Set.univ : Set Y) Set.univ_nonempty isComplete_univ convex_univ
      gx gy ηx ηy z₀
    (z (k + 1)).2 = (z k).2 + ηy • gy (z k).1 (z k).2 := by
  intro z
  rw [twoTimescaleGDASeq_snd_succ, hilbertProjection_univ]

end TwoTimescaleGDA

/-! ### 3. Two-Timescale Projected Generalized OGDA (OGDA+) and Standard OGDA -/

section TwoTimescaleOGDA

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (C : Set Y) (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C)
  (gx : X → Y → X) (gy : X → Y → Y) (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ)

/-- One step of two-timescale projected generalized optimistic GDA (OGDA+) with primary stepsizes
`ηx₁, ηy₁` and optimistic correction stepsizes `ηx₂, ηy₂`, given current iterate `curr` and
previous iterate `prev`. -/
def twoTimescaleGenOGDAStep (curr prev : X × Y) : X × Y :=
  (curr.1 - ηx₁ • gx curr.1 curr.2 - ηx₂ • (gx curr.1 curr.2 - gx prev.1 prev.2),
    GameTheory.hilbertProjection C hne hcomp hconv
      (curr.2 + ηy₁ • gy curr.1 curr.2 + ηy₂ • (gy curr.1 curr.2 - gy prev.1 prev.2)))

/-- Unfolding identity for `Optimization.twoTimescaleGenOGDAStep`. -/
theorem twoTimescaleGenOGDAStep_def :
    twoTimescaleGenOGDAStep C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ = fun curr prev ↦
      (curr.1 - ηx₁ • gx curr.1 curr.2 - ηx₂ • (gx curr.1 curr.2 - gx prev.1 prev.2),
        GameTheory.hilbertProjection C hne hcomp hconv
          (curr.2 + ηy₁ • gy curr.1 curr.2 + ηy₂ • (gy curr.1 curr.2 - gy prev.1 prev.2))) := by
  rfl

/-- Pointwise evaluation of `Optimization.twoTimescaleGenOGDAStep`. -/
@[simp]
theorem twoTimescaleGenOGDAStep_apply (curr prev : X × Y) :
    twoTimescaleGenOGDAStep C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ curr prev =
      (curr.1 - ηx₁ • gx curr.1 curr.2 - ηx₂ • (gx curr.1 curr.2 - gx prev.1 prev.2),
        GameTheory.hilbertProjection C hne hcomp hconv
          (curr.2 + ηy₁ • gy curr.1 curr.2 + ηy₂ • (gy curr.1 curr.2 - gy prev.1 prev.2))) := by
  rfl

/-- Dual feasibility after one two-timescale projected OGDA+ step. -/
theorem twoTimescaleGenOGDAStep_snd_mem (curr prev : X × Y) :
    (twoTimescaleGenOGDAStep C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ curr prev).2 ∈ C := by
  exact GameTheory.hilbertProjection_mem C hne hcomp hconv _

/-- When `curr = prev`, the optimistic correction vanishes and `twoTimescaleGenOGDAStep` reduces
to `twoTimescaleGDAStep` with stepsizes `(ηx₁, ηy₁)`. -/
theorem twoTimescaleGenOGDAStep_self (z : X × Y) :
    twoTimescaleGenOGDAStep C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z z =
      twoTimescaleGDAStep C hne hcomp hconv gx gy ηx₁ ηy₁ z := by
  simp [twoTimescaleGenOGDAStep_apply, twoTimescaleGDAStep_apply]

/-- Consecutive-pair sequence `(z_k, z_{k-1})` for two-timescale projected OGDA+, initialized at
`(z₀, z₀)` (encoding `z_{-1} = z₀`). -/
def twoTimescaleGenOGDAPairSeq (z₀ : X × Y) : ℕ → (X × Y) × (X × Y)
  | 0 => (z₀, z₀)
  | k + 1 =>
      let p := twoTimescaleGenOGDAPairSeq z₀ k
      (twoTimescaleGenOGDAStep C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ p.1 p.2, p.1)

/-- Unfolding identity for `Optimization.twoTimescaleGenOGDAPairSeq`. -/
theorem twoTimescaleGenOGDAPairSeq_def (z₀ : X × Y) :
    ∀ k : ℕ, twoTimescaleGenOGDAPairSeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ k =
      match k with
      | 0 => (z₀, z₀)
      | k + 1 =>
          let p := twoTimescaleGenOGDAPairSeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ k
          (twoTimescaleGenOGDAStep C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ p.1 p.2, p.1) := by
  intro k
  cases k <;> rfl

/-- Initial pair of `Optimization.twoTimescaleGenOGDAPairSeq`. -/
@[simp]
theorem twoTimescaleGenOGDAPairSeq_zero (z₀ : X × Y) :
    twoTimescaleGenOGDAPairSeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ 0 = (z₀, z₀) := by
  rfl

/-- Successor pair of `Optimization.twoTimescaleGenOGDAPairSeq`. -/
@[simp]
theorem twoTimescaleGenOGDAPairSeq_succ (z₀ : X × Y) (k : ℕ) :
    twoTimescaleGenOGDAPairSeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ (k + 1) =
      let p := twoTimescaleGenOGDAPairSeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ k
      (twoTimescaleGenOGDAStep C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ p.1 p.2, p.1) := by
  rfl

/-- Iterate sequence of two-timescale projected generalized OGDA (OGDA+). -/
def twoTimescaleGenOGDASeq (z₀ : X × Y) (k : ℕ) : X × Y :=
  (twoTimescaleGenOGDAPairSeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ k).1

/-- Unfolding identity for `Optimization.twoTimescaleGenOGDASeq`. -/
theorem twoTimescaleGenOGDASeq_def (z₀ : X × Y) :
    twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ =
      fun k ↦ (twoTimescaleGenOGDAPairSeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ k).1 := by
  rfl

/-- Initial iterate of `Optimization.twoTimescaleGenOGDASeq`. -/
@[simp]
theorem twoTimescaleGenOGDASeq_zero (z₀ : X × Y) :
    twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ 0 = z₀ := by
  rfl

/-- First iterate of `Optimization.twoTimescaleGenOGDASeq`, matching a GDA step at `(ηx₁, ηy₁)`. -/
@[simp]
theorem twoTimescaleGenOGDASeq_one (z₀ : X × Y) :
    twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ 1 =
      twoTimescaleGenOGDAStep C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ z₀ := by
  rfl

/-- Two-step recurrence for `Optimization.twoTimescaleGenOGDASeq`. -/
@[simp]
theorem twoTimescaleGenOGDASeq_succ_succ (z₀ : X × Y) (k : ℕ) :
    twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ (k + 2) =
      twoTimescaleGenOGDAStep C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂
        (twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ (k + 1))
        (twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ k) := by
  rfl

/-- Primal coordinate two-step recurrence for `Optimization.twoTimescaleGenOGDASeq`. -/
theorem twoTimescaleGenOGDASeq_fst_succ_succ (z₀ : X × Y) (k : ℕ) :
    let z := twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀
    (z (k + 2)).1 = (z (k + 1)).1 - ηx₁ • gx (z (k + 1)).1 (z (k + 1)).2 -
      ηx₂ • (gx (z (k + 1)).1 (z (k + 1)).2 - gx (z k).1 (z k).2) := by
  rfl

/-- Dual coordinate two-step recurrence for `Optimization.twoTimescaleGenOGDASeq`. -/
theorem twoTimescaleGenOGDASeq_snd_succ_succ (z₀ : X × Y) (k : ℕ) :
    let z := twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀
    (z (k + 2)).2 = GameTheory.hilbertProjection C hne hcomp hconv
      ((z (k + 1)).2 + ηy₁ • gy (z (k + 1)).1 (z (k + 1)).2 +
        ηy₂ • (gy (z (k + 1)).1 (z (k + 1)).2 - gy (z k).1 (z k).2)) := by
  rfl

/-- Unconstrained dual two-step recurrence for `Optimization.twoTimescaleGenOGDASeq` on
`C = Set.univ`. -/
theorem twoTimescaleGenOGDASeq_univ_snd_succ_succ [CompleteSpace Y] (z₀ : X × Y) (k : ℕ) :
    let z := twoTimescaleGenOGDASeq (Set.univ : Set Y) Set.univ_nonempty isComplete_univ
      convex_univ gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀
    (z (k + 2)).2 = (z (k + 1)).2 + ηy₁ • gy (z (k + 1)).1 (z (k + 1)).2 +
      ηy₂ • (gy (z (k + 1)).1 (z (k + 1)).2 - gy (z k).1 (z k).2) := by
  intro z
  rw [twoTimescaleGenOGDASeq_snd_succ_succ, hilbertProjection_univ]

/-- Every positive-index dual iterate of `Optimization.twoTimescaleGenOGDASeq` lies in `C`. -/
theorem twoTimescaleGenOGDASeq_snd_mem_of_pos (z₀ : X × Y) {k : ℕ} (hk : 1 ≤ k) :
    (twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ k).2 ∈ C := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk) with ⟨m, rfl⟩
  exact twoTimescaleGenOGDAStep_snd_mem C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ _ _

/-- Every dual iterate of `Optimization.twoTimescaleGenOGDASeq` lies in `C` when `z₀.2 ∈ C`. -/
theorem twoTimescaleGenOGDASeq_snd_mem {z₀ : X × Y} (hz₀ : z₀.2 ∈ C) (k : ℕ) :
    (twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ k).2 ∈ C := by
  cases k with
  | zero => exact hz₀
  | succ m => exact twoTimescaleGenOGDAStep_snd_mem C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ _ _

/-- Standard two-timescale projected optimistic GDA (OGDA), obtained from generalized OGDA by
setting `ηx₁ = ηx₂ = ηx` and `ηy₁ = ηy₂ = ηy`. -/
def twoTimescaleOGDASeq (ηx ηy : ℝ) (z₀ : X × Y) (k : ℕ) : X × Y :=
  twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx ηx ηy ηy z₀ k

/-- Unfolding identity for `Optimization.twoTimescaleOGDASeq`. -/
theorem twoTimescaleOGDASeq_def (ηx ηy : ℝ) (z₀ : X × Y) :
    twoTimescaleOGDASeq C hne hcomp hconv gx gy ηx ηy z₀ =
      twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx ηx ηy ηy z₀ := by
  rfl

/-- Initial iterate of `Optimization.twoTimescaleOGDASeq`. -/
@[simp]
theorem twoTimescaleOGDASeq_zero (ηx ηy : ℝ) (z₀ : X × Y) :
    twoTimescaleOGDASeq C hne hcomp hconv gx gy ηx ηy z₀ 0 = z₀ := by
  rfl

/-- First iterate of `Optimization.twoTimescaleOGDASeq`, equal to one GDA step from `z₀`. -/
@[simp]
theorem twoTimescaleOGDASeq_one (ηx ηy : ℝ) (z₀ : X × Y) :
    twoTimescaleOGDASeq C hne hcomp hconv gx gy ηx ηy z₀ 1 =
      twoTimescaleGDAStep C hne hcomp hconv gx gy ηx ηy z₀ := by
  exact twoTimescaleGenOGDAStep_self C hne hcomp hconv gx gy ηx ηx ηy ηy z₀

/-- Two-step recurrence for `Optimization.twoTimescaleOGDASeq`. -/
@[simp]
theorem twoTimescaleOGDASeq_succ_succ (ηx ηy : ℝ) (z₀ : X × Y) (k : ℕ) :
    twoTimescaleOGDASeq C hne hcomp hconv gx gy ηx ηy z₀ (k + 2) =
      twoTimescaleGenOGDAStep C hne hcomp hconv gx gy ηx ηx ηy ηy
        (twoTimescaleOGDASeq C hne hcomp hconv gx gy ηx ηy z₀ (k + 1))
        (twoTimescaleOGDASeq C hne hcomp hconv gx gy ηx ηy z₀ k) := by
  rfl

/-- Explicit primal optimistic recurrence
`x_{k+2} = x_{k+1} - (2 * ηx) • gx_{k+1} + ηx • gx_k` for standard two-timescale OGDA. -/
theorem twoTimescaleOGDASeq_fst_succ_succ (ηx ηy : ℝ) (z₀ : X × Y) (k : ℕ) :
    let z := twoTimescaleOGDASeq C hne hcomp hconv gx gy ηx ηy z₀
    (z (k + 2)).1 = (z (k + 1)).1 - (2 * ηx) • gx (z (k + 1)).1 (z (k + 1)).2 +
      ηx • gx (z k).1 (z k).2 := by
  intro z
  have h := twoTimescaleGenOGDASeq_fst_succ_succ C hne hcomp hconv gx gy ηx ηx ηy ηy z₀ k
  change (z (k + 2)).1 = (z (k + 1)).1 - ηx • gx (z (k + 1)).1 (z (k + 1)).2 -
      ηx • (gx (z (k + 1)).1 (z (k + 1)).2 - gx (z k).1 (z k).2) at h
  rw [h, two_mul, add_smul, smul_sub]
  abel

/-- Explicit dual projected optimistic recurrence
`y_{k+2} = Π_C(y_{k+1} + (2 * ηy) • gy_{k+1} - ηy • gy_k)` for standard two-timescale OGDA. -/
theorem twoTimescaleOGDASeq_snd_succ_succ (ηx ηy : ℝ) (z₀ : X × Y) (k : ℕ) :
    let z := twoTimescaleOGDASeq C hne hcomp hconv gx gy ηx ηy z₀
    (z (k + 2)).2 = GameTheory.hilbertProjection C hne hcomp hconv
      ((z (k + 1)).2 + (2 * ηy) • gy (z (k + 1)).1 (z (k + 1)).2 -
        ηy • gy (z k).1 (z k).2) := by
  intro z
  have h := twoTimescaleGenOGDASeq_snd_succ_succ C hne hcomp hconv gx gy ηx ηx ηy ηy z₀ k
  change (z (k + 2)).2 = GameTheory.hilbertProjection C hne hcomp hconv
      ((z (k + 1)).2 + ηy • gy (z (k + 1)).1 (z (k + 1)).2 +
        ηy • (gy (z (k + 1)).1 (z (k + 1)).2 - gy (z k).1 (z k).2)) at h
  rw [h]
  congr 1
  rw [two_mul, add_smul, smul_sub]
  abel

/-- Unconstrained dual optimistic recurrence for `Optimization.twoTimescaleOGDASeq` on
`C = Set.univ`. -/
theorem twoTimescaleOGDASeq_univ_snd_succ_succ [CompleteSpace Y]
    (ηx ηy : ℝ) (z₀ : X × Y) (k : ℕ) :
    let z := twoTimescaleOGDASeq (Set.univ : Set Y) Set.univ_nonempty isComplete_univ
      convex_univ gx gy ηx ηy z₀
    (z (k + 2)).2 = (z (k + 1)).2 + (2 * ηy) • gy (z (k + 1)).1 (z (k + 1)).2 -
      ηy • gy (z k).1 (z k).2 := by
  intro z
  rw [twoTimescaleOGDASeq_snd_succ_succ, hilbertProjection_univ]

/-- Every positive-index dual iterate of `Optimization.twoTimescaleOGDASeq` lies in `C`. -/
theorem twoTimescaleOGDASeq_snd_mem_of_pos (ηx ηy : ℝ) (z₀ : X × Y) {k : ℕ} (hk : 1 ≤ k) :
    (twoTimescaleOGDASeq C hne hcomp hconv gx gy ηx ηy z₀ k).2 ∈ C := by
  exact twoTimescaleGenOGDASeq_snd_mem_of_pos C hne hcomp hconv gx gy ηx ηx ηy ηy z₀ hk

/-- Every dual iterate of `Optimization.twoTimescaleOGDASeq` lies in `C` when `z₀.2 ∈ C`. -/
theorem twoTimescaleOGDASeq_snd_mem (ηx ηy : ℝ) {z₀ : X × Y} (hz₀ : z₀.2 ∈ C) (k : ℕ) :
    (twoTimescaleOGDASeq C hne hcomp hconv gx gy ηx ηy z₀ k).2 ∈ C := by
  exact twoTimescaleGenOGDASeq_snd_mem C hne hcomp hconv gx gy ηx ηx ηy ηy hz₀ k

end TwoTimescaleOGDA

/-! ### 4. Two-Timescale Projected Extragradient (EG) -/

section TwoTimescaleEG

variable {X Y : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (C : Set Y) (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C)
  (gx : X → Y → X) (gy : X → Y → Y) (ηx ηy : ℝ)

/-- Extrapolation midpoint of two-timescale projected extragradient (EG). -/
def twoTimescaleEGMid (z : X × Y) : X × Y :=
  (z.1 - ηx • gx z.1 z.2,
    GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • gy z.1 z.2))

/-- Unfolding identity for `Optimization.twoTimescaleEGMid`. -/
theorem twoTimescaleEGMid_def :
    twoTimescaleEGMid C hne hcomp hconv gx gy ηx ηy = fun z ↦
      (z.1 - ηx • gx z.1 z.2,
        GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • gy z.1 z.2)) := by
  rfl

/-- Pointwise evaluation of `Optimization.twoTimescaleEGMid`. -/
@[simp]
theorem twoTimescaleEGMid_apply (z : X × Y) :
    twoTimescaleEGMid C hne hcomp hconv gx gy ηx ηy z =
      (z.1 - ηx • gx z.1 z.2,
        GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • gy z.1 z.2)) := by
  rfl

/-- Dual feasibility of the extragradient midpoint. -/
theorem twoTimescaleEGMid_snd_mem (z : X × Y) :
    (twoTimescaleEGMid C hne hcomp hconv gx gy ηx ηy z).2 ∈ C := by
  exact GameTheory.hilbertProjection_mem C hne hcomp hconv _

/-- Unconstrained dual midpoint for `Optimization.twoTimescaleEGMid` on `C = Set.univ`. -/
theorem twoTimescaleEGMid_univ_snd [CompleteSpace Y] (z : X × Y) :
    (twoTimescaleEGMid (Set.univ : Set Y) Set.univ_nonempty isComplete_univ convex_univ
      gx gy ηx ηy z).2 = z.2 + ηy • gy z.1 z.2 := by
  exact hilbertProjection_univ _

/-- One full predictor-corrector step of two-timescale projected extragradient (EG). -/
def twoTimescaleEGStep (z : X × Y) : X × Y :=
  let m := twoTimescaleEGMid C hne hcomp hconv gx gy ηx ηy z
  (z.1 - ηx • gx m.1 m.2,
    GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • gy m.1 m.2))

/-- Unfolding identity for `Optimization.twoTimescaleEGStep`. -/
theorem twoTimescaleEGStep_def :
    twoTimescaleEGStep C hne hcomp hconv gx gy ηx ηy = fun z ↦
      let m := twoTimescaleEGMid C hne hcomp hconv gx gy ηx ηy z
      (z.1 - ηx • gx m.1 m.2,
        GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • gy m.1 m.2)) := by
  rfl

/-- Pointwise evaluation of `Optimization.twoTimescaleEGStep`. -/
@[simp]
theorem twoTimescaleEGStep_apply (z : X × Y) :
    twoTimescaleEGStep C hne hcomp hconv gx gy ηx ηy z =
      let m := twoTimescaleEGMid C hne hcomp hconv gx gy ηx ηy z
      (z.1 - ηx • gx m.1 m.2,
        GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • gy m.1 m.2)) := by
  rfl

/-- Dual feasibility after one two-timescale projected EG step. -/
theorem twoTimescaleEGStep_snd_mem (z : X × Y) :
    (twoTimescaleEGStep C hne hcomp hconv gx gy ηx ηy z).2 ∈ C := by
  exact GameTheory.hilbertProjection_mem C hne hcomp hconv _

/-- Unconstrained dual update for `Optimization.twoTimescaleEGStep` on `C = Set.univ`. -/
theorem twoTimescaleEGStep_univ_snd [CompleteSpace Y] (z : X × Y) :
    let m := twoTimescaleEGMid (Set.univ : Set Y) Set.univ_nonempty isComplete_univ convex_univ
      gx gy ηx ηy z
    (twoTimescaleEGStep (Set.univ : Set Y) Set.univ_nonempty isComplete_univ convex_univ
      gx gy ηx ηy z).2 = z.2 + ηy • gy m.1 m.2 := by
  exact hilbertProjection_univ _

/-- Iterate sequence of two-timescale projected extragradient (EG) initialized at `z₀`. -/
def twoTimescaleEGSeq (z₀ : X × Y) : ℕ → X × Y
  | 0 => z₀
  | k + 1 =>
      twoTimescaleEGStep C hne hcomp hconv gx gy ηx ηy
        (twoTimescaleEGSeq z₀ k)

/-- Unfolding identity for `Optimization.twoTimescaleEGSeq`. -/
theorem twoTimescaleEGSeq_def (z₀ : X × Y) :
    ∀ k : ℕ, twoTimescaleEGSeq C hne hcomp hconv gx gy ηx ηy z₀ k =
      match k with
      | 0 => z₀
      | k + 1 =>
          twoTimescaleEGStep C hne hcomp hconv gx gy ηx ηy
            (twoTimescaleEGSeq C hne hcomp hconv gx gy ηx ηy z₀ k) := by
  intro k
  cases k <;> rfl

/-- Initial iterate of `Optimization.twoTimescaleEGSeq`. -/
@[simp]
theorem twoTimescaleEGSeq_zero (z₀ : X × Y) :
    twoTimescaleEGSeq C hne hcomp hconv gx gy ηx ηy z₀ 0 = z₀ := by
  rfl

/-- Successor iterate of `Optimization.twoTimescaleEGSeq`. -/
@[simp]
theorem twoTimescaleEGSeq_succ (z₀ : X × Y) (k : ℕ) :
    twoTimescaleEGSeq C hne hcomp hconv gx gy ηx ηy z₀ (k + 1) =
      twoTimescaleEGStep C hne hcomp hconv gx gy ηx ηy
        (twoTimescaleEGSeq C hne hcomp hconv gx gy ηx ηy z₀ k) := by
  rfl

/-- Midpoint sequence associated with `Optimization.twoTimescaleEGSeq`. -/
def twoTimescaleEGMidSeq (z₀ : X × Y) (k : ℕ) : X × Y :=
  twoTimescaleEGMid C hne hcomp hconv gx gy ηx ηy
    (twoTimescaleEGSeq C hne hcomp hconv gx gy ηx ηy z₀ k)

/-- Unfolding identity for `Optimization.twoTimescaleEGMidSeq`. -/
theorem twoTimescaleEGMidSeq_def (z₀ : X × Y) :
    twoTimescaleEGMidSeq C hne hcomp hconv gx gy ηx ηy z₀ =
      fun k ↦ twoTimescaleEGMid C hne hcomp hconv gx gy ηx ηy
        (twoTimescaleEGSeq C hne hcomp hconv gx gy ηx ηy z₀ k) := by
  rfl

/-- Pointwise evaluation of `Optimization.twoTimescaleEGMidSeq`. -/
@[simp]
theorem twoTimescaleEGMidSeq_apply (z₀ : X × Y) (k : ℕ) :
    twoTimescaleEGMidSeq C hne hcomp hconv gx gy ηx ηy z₀ k =
      twoTimescaleEGMid C hne hcomp hconv gx gy ηx ηy
        (twoTimescaleEGSeq C hne hcomp hconv gx gy ηx ηy z₀ k) := by
  rfl

/-- Every dual midpoint of `Optimization.twoTimescaleEGMidSeq` lies in `C`. -/
theorem twoTimescaleEGMidSeq_snd_mem (z₀ : X × Y) (k : ℕ) :
    (twoTimescaleEGMidSeq C hne hcomp hconv gx gy ηx ηy z₀ k).2 ∈ C := by
  exact twoTimescaleEGMid_snd_mem C hne hcomp hconv gx gy ηx ηy _

/-- Every positive-index dual iterate of `Optimization.twoTimescaleEGSeq` lies in `C`. -/
theorem twoTimescaleEGSeq_snd_mem_of_pos (z₀ : X × Y) {k : ℕ} (hk : 1 ≤ k) :
    (twoTimescaleEGSeq C hne hcomp hconv gx gy ηx ηy z₀ k).2 ∈ C := by
  rcases Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk) with ⟨m, rfl⟩
  exact twoTimescaleEGStep_snd_mem C hne hcomp hconv gx gy ηx ηy _

/-- Every dual iterate of `Optimization.twoTimescaleEGSeq` lies in `C` when `z₀.2 ∈ C`. -/
theorem twoTimescaleEGSeq_snd_mem {z₀ : X × Y} (hz₀ : z₀.2 ∈ C) (k : ℕ) :
    (twoTimescaleEGSeq C hne hcomp hconv gx gy ηx ηy z₀ k).2 ∈ C := by
  cases k with
  | zero => exact hz₀
  | succ m => exact twoTimescaleEGStep_snd_mem C hne hcomp hconv gx gy ηx ηy _

/-- Unconstrained dual update of `Optimization.twoTimescaleEGSeq` on `C = Set.univ`. -/
theorem twoTimescaleEGSeq_univ_snd_succ [CompleteSpace Y] (z₀ : X × Y) (k : ℕ) :
    let z := twoTimescaleEGSeq (Set.univ : Set Y) Set.univ_nonempty isComplete_univ convex_univ
      gx gy ηx ηy z₀
    let m := twoTimescaleEGMidSeq (Set.univ : Set Y) Set.univ_nonempty isComplete_univ convex_univ
      gx gy ηx ηy z₀
    (z (k + 1)).2 = (z k).2 + ηy • gy (m k).1 (m k).2 := by
  intro z m
  exact twoTimescaleEGStep_univ_snd gx gy ηx ηy (z k)

end TwoTimescaleEG

/-! ### 5. Past-Extragradient (PEG) Algebraic Reformulation -/

section PastExtragradient

variable {X Y : Type*} [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]

/-- Auxiliary dual sequence for the past-extragradient (PEG) reformulation of unconstrained
generalized OGDA: `pegDualAux y gy ηy₂ t = y (t + 1) + ηy₂ • (gy (t + 1) - gy t)`. -/
def pegDualAux (y gy : ℕ → Y) (ηy₂ : ℝ) (t : ℕ) : Y :=
  y (t + 1) + ηy₂ • (gy (t + 1) - gy t)

/-- Unfolding identity for `Optimization.pegDualAux`. -/
theorem pegDualAux_def (y gy : ℕ → Y) (ηy₂ : ℝ) :
    pegDualAux y gy ηy₂ = fun t ↦ y (t + 1) + ηy₂ • (gy (t + 1) - gy t) := by
  rfl

/-- Pointwise evaluation of `Optimization.pegDualAux`. -/
@[simp]
theorem pegDualAux_apply (y gy : ℕ → Y) (ηy₂ : ℝ) (t : ℕ) :
    pegDualAux y gy ηy₂ t = y (t + 1) + ηy₂ • (gy (t + 1) - gy t) := by
  rfl

/-- Extrapolation step of the dual PEG reformulation for any unconstrained generalized OGDA
sequence `y (t + 2) = y (t + 1) + ηy₁ • gy (t + 1) + ηy₂ • (gy (t + 1) - gy t)`. -/
theorem pegDualAux_extrap {y gy : ℕ → Y} {ηy₁ ηy₂ : ℝ}
    (hrec : ∀ t : ℕ, y (t + 2) = y (t + 1) + ηy₁ • gy (t + 1) + ηy₂ • (gy (t + 1) - gy t))
    (t : ℕ) :
    y (t + 2) = pegDualAux y gy ηy₂ t + ηy₁ • gy (t + 1) := by
  rw [hrec t, pegDualAux_apply]
  abel

/-- Auxiliary update of the dual PEG reformulation for general stepsizes `(ηy₁, ηy₂)`. -/
theorem pegDualAux_succ {y gy : ℕ → Y} {ηy₁ ηy₂ : ℝ}
    (hrec : ∀ t : ℕ, y (t + 2) = y (t + 1) + ηy₁ • gy (t + 1) + ηy₂ • (gy (t + 1) - gy t))
    (t : ℕ) :
    pegDualAux y gy ηy₂ (t + 1) =
      pegDualAux y gy ηy₂ t + (ηy₁ - ηy₂) • gy (t + 1) + ηy₂ • gy (t + 2) := by
  rw [pegDualAux_apply, pegDualAux_extrap hrec t, sub_smul, smul_sub]
  abel

/-- Exact past-extragradient update for standard dual OGDA (`ηy₁ = ηy₂ = ηy`):
`pegDualAux y gy ηy (t + 1) = pegDualAux y gy ηy t + ηy • gy (t + 2)`. -/
theorem pegDualAux_succ_of_ogda {y gy : ℕ → Y} {ηy : ℝ}
    (hrec : ∀ t : ℕ, y (t + 2) = y (t + 1) + ηy • gy (t + 1) + ηy • (gy (t + 1) - gy t))
    (t : ℕ) :
    pegDualAux y gy ηy (t + 1) = pegDualAux y gy ηy t + ηy • gy (t + 2) := by
  rw [pegDualAux_succ hrec t, sub_self, zero_smul, add_zero]

/-- Auxiliary primal sequence for the past-extragradient (PEG) reformulation of generalized OGDA:
`pegPrimalAux x gx ηx₂ t = x (t + 1) - ηx₂ • (gx (t + 1) - gx t)`. -/
def pegPrimalAux (x gx : ℕ → X) (ηx₂ : ℝ) (t : ℕ) : X :=
  x (t + 1) - ηx₂ • (gx (t + 1) - gx t)

/-- Unfolding identity for `Optimization.pegPrimalAux`. -/
theorem pegPrimalAux_def (x gx : ℕ → X) (ηx₂ : ℝ) :
    pegPrimalAux x gx ηx₂ = fun t ↦ x (t + 1) - ηx₂ • (gx (t + 1) - gx t) := by
  rfl

/-- Pointwise evaluation of `Optimization.pegPrimalAux`. -/
@[simp]
theorem pegPrimalAux_apply (x gx : ℕ → X) (ηx₂ : ℝ) (t : ℕ) :
    pegPrimalAux x gx ηx₂ t = x (t + 1) - ηx₂ • (gx (t + 1) - gx t) := by
  rfl

/-- Extrapolation step of the primal PEG reformulation for any generalized OGDA sequence
`x (t + 2) = x (t + 1) - ηx₁ • gx (t + 1) - ηx₂ • (gx (t + 1) - gx t)`. -/
theorem pegPrimalAux_extrap {x gx : ℕ → X} {ηx₁ ηx₂ : ℝ}
    (hrec : ∀ t : ℕ, x (t + 2) = x (t + 1) - ηx₁ • gx (t + 1) - ηx₂ • (gx (t + 1) - gx t))
    (t : ℕ) :
    x (t + 2) = pegPrimalAux x gx ηx₂ t - ηx₁ • gx (t + 1) := by
  rw [hrec t, pegPrimalAux_apply]
  abel

/-- Auxiliary update of the primal PEG reformulation for general stepsizes `(ηx₁, ηx₂)`. -/
theorem pegPrimalAux_succ {x gx : ℕ → X} {ηx₁ ηx₂ : ℝ}
    (hrec : ∀ t : ℕ, x (t + 2) = x (t + 1) - ηx₁ • gx (t + 1) - ηx₂ • (gx (t + 1) - gx t))
    (t : ℕ) :
    pegPrimalAux x gx ηx₂ (t + 1) =
      pegPrimalAux x gx ηx₂ t - (ηx₁ - ηx₂) • gx (t + 1) - ηx₂ • gx (t + 2) := by
  rw [pegPrimalAux_apply, pegPrimalAux_extrap hrec t, sub_smul, smul_sub]
  abel

/-- Exact past-extragradient update for standard primal OGDA (`ηx₁ = ηx₂ = ηx`):
`pegPrimalAux x gx ηx (t + 1) = pegPrimalAux x gx ηx t - ηx • gx (t + 2)`. -/
theorem pegPrimalAux_succ_of_ogda {x gx : ℕ → X} {ηx : ℝ}
    (hrec : ∀ t : ℕ, x (t + 2) = x (t + 1) - ηx • gx (t + 1) - ηx • (gx (t + 1) - gx t))
    (t : ℕ) :
    pegPrimalAux x gx ηx (t + 1) = pegPrimalAux x gx ηx t - ηx • gx (t + 2) := by
  rw [pegPrimalAux_succ hrec t, sub_self, zero_smul, sub_zero]

end PastExtragradient

/-! ### 6. Stochastic Oracles, Minibatch Variance Reduction, and Stochastic Iterates -/

section StochasticOracles

variable {X Y E Ω Ωs : Type*}

/-- Unbiased bounded-variance stochastic gradient oracle `G : X → Y → Ωs → E` for a deterministic
vector field `g : X → Y → E` under measure `μ` with variance bound `σ ^ 2`. -/
def IsUnbiasedBoundedVarOracle [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : MeasurableSpace Ωs} (σ : ℝ) (g : X → Y → E) (G : X → Y → Ωs → E)
    (μ : Measure Ωs) : Prop :=
  0 ≤ σ ∧
    (∀ x y, MemLp (G x y) 2 μ) ∧
    (∀ x y, ∫ ξ, G x y ξ ∂μ = g x y) ∧
    (∀ x y, ∫ ξ, ‖G x y ξ - g x y‖ ^ 2 ∂μ ≤ σ ^ 2)

/-- Unfolding identity for `Optimization.IsUnbiasedBoundedVarOracle`. -/
theorem isUnbiasedBoundedVarOracle_def [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : MeasurableSpace Ωs} (σ : ℝ) (g : X → Y → E) (G : X → Y → Ωs → E) (μ : Measure Ωs) :
    IsUnbiasedBoundedVarOracle σ g G μ =
      (0 ≤ σ ∧ (∀ x y, MemLp (G x y) 2 μ) ∧ (∀ x y, ∫ ξ, G x y ξ ∂μ = g x y) ∧
        (∀ x y, ∫ ξ, ‖G x y ξ - g x y‖ ^ 2 ∂μ ≤ σ ^ 2)) := by
  rfl

/-- Equivalence unfolding `Optimization.IsUnbiasedBoundedVarOracle`. -/
@[simp]
theorem isUnbiasedBoundedVarOracle_iff [NormedAddCommGroup E] [NormedSpace ℝ E]
    {m : MeasurableSpace Ωs} {σ : ℝ} {g : X → Y → E} {G : X → Y → Ωs → E} {μ : Measure Ωs} :
    IsUnbiasedBoundedVarOracle σ g G μ ↔
      0 ≤ σ ∧ (∀ x y, MemLp (G x y) 2 μ) ∧ (∀ x y, ∫ ξ, G x y ξ ∂μ = g x y) ∧
        (∀ x y, ∫ ξ, ‖G x y ξ - g x y‖ ^ 2 ∂μ ≤ σ ^ 2) := by
  exact Iff.rfl

namespace IsUnbiasedBoundedVarOracle

variable [NormedAddCommGroup E] [NormedSpace ℝ E] {m : MeasurableSpace Ωs}
  {σ : ℝ} {g : X → Y → E} {G : X → Y → Ωs → E} {μ : Measure Ωs}

/-- Nonnegativity of the standard deviation bound `σ`. -/
theorem nonneg_sigma (h : IsUnbiasedBoundedVarOracle σ g G μ) : 0 ≤ σ := by
  exact h.1

/-- Square-integrability of `G x y` under `μ`. -/
theorem memLp (h : IsUnbiasedBoundedVarOracle σ g G μ) (x : X) (y : Y) :
    MemLp (G x y) 2 μ := by
  exact h.2.1 x y

/-- Unbiasedness of `G x y` under `μ`. -/
theorem integral_eq (h : IsUnbiasedBoundedVarOracle σ g G μ) (x : X) (y : Y) :
    ∫ ξ, G x y ξ ∂μ = g x y := by
  exact h.2.2.1 x y

/-- Bounded variance `∫ ‖G x y ξ - g x y‖ ^ 2 ∂μ ≤ σ ^ 2`. -/
theorem variance_le (h : IsUnbiasedBoundedVarOracle σ g G μ) (x : X) (y : Y) :
    ∫ ξ, ‖G x y ξ - g x y‖ ^ 2 ∂μ ≤ σ ^ 2 := by
  exact h.2.2.2 x y

/-- Monotonicity of `IsUnbiasedBoundedVarOracle` in the noise parameter `σ`. -/
theorem mono (h : IsUnbiasedBoundedVarOracle σ g G μ) {σ' : ℝ} (hσ : σ ≤ σ') :
    IsUnbiasedBoundedVarOracle σ' g G μ := by
  refine ⟨le_trans h.nonneg_sigma hσ, h.memLp, h.integral_eq, fun x y ↦
    le_trans (h.variance_le x y) ?_⟩
  exact sq_le_sq' (by linarith [h.nonneg_sigma]) hσ

end IsUnbiasedBoundedVarOracle

/-- Second-moment bound `E[‖G(x, y, ξ)‖²] ≤ ‖g(x, y)‖² + σ²` for an unbiased bounded-variance
oracle in a real Hilbert space. -/
theorem IsUnbiasedBoundedVarOracle.second_moment_le [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {m : MeasurableSpace Ωs} {σ : ℝ} {g : X → Y → E} {G : X → Y → Ωs → E}
    {μ : Measure Ωs} [IsProbabilityMeasure μ]
    (h : IsUnbiasedBoundedVarOracle σ g G μ) (x : X) (y : Y) :
    ∫ ξ, ‖G x y ξ‖ ^ 2 ∂μ ≤ ‖g x y‖ ^ 2 + σ ^ 2 := by
  rw [integral_norm_sq_eq_norm_integral_sq_add_variance (h.memLp x y), h.integral_eq x y]
  linarith [h.variance_le x y]

/-- A deterministic constant oracle `fun x y _ ↦ g x y` on any probability space is an unbiased
bounded-variance oracle with `σ = 0`. -/
theorem isUnbiasedBoundedVarOracle_deterministic [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : MeasurableSpace Ωs} (g : X → Y → E) (μ : Measure Ωs)
    [IsProbabilityMeasure μ] :
    IsUnbiasedBoundedVarOracle (0 : ℝ) g (fun x y _ ↦ g x y) μ := by
  refine ⟨le_rfl, fun x y ↦ memLp_const (g x y), fun x y ↦ ?_, fun x y ↦ ?_⟩
  · simp [integral_const]
  · simp

/-- Minibatch average of `M` evaluations of a stochastic oracle `G`. -/
def minibatchOracle [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (G : X → Y → Ωs → E) (x : X) (y : Y) (ξ : Fin M → Ωs) : E :=
  (M : ℝ)⁻¹ • ∑ i : Fin M, G x y (ξ i)

/-- Unfolding identity for `Optimization.minibatchOracle`. -/
theorem minibatchOracle_def [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (G : X → Y → Ωs → E) (x : X) (y : Y) :
    minibatchOracle M G x y = fun ξ ↦ (M : ℝ)⁻¹ • ∑ i : Fin M, G x y (ξ i) := by
  rfl

/-- Pointwise evaluation of `Optimization.minibatchOracle`. -/
@[simp]
theorem minibatchOracle_apply [AddCommMonoid E] [Module ℝ E]
    (M : ℕ) (G : X → Y → Ωs → E) (x : X) (y : Y) (ξ : Fin M → Ωs) :
    minibatchOracle M G x y ξ = (M : ℝ)⁻¹ • ∑ i : Fin M, G x y (ξ i) := by
  rfl

/-- Unbiasedness and `1 / M` variance reduction for the minibatch average of `M ≥ 1` pairwise
independent square-integrable Hilbert-space random vectors with common mean `g` and variance at
most `σ ^ 2`. -/
theorem minibatch_expectation_and_variance_le
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {M : ℕ} (hM : 1 ≤ M) {g : E} {σ : ℝ} {V : Fin M → Ω → E}
    (hIndep : Pairwise fun i j ↦ IndepFun (V i) (V j) P)
    (hV : ∀ i : Fin M, MemLp (V i) 2 P)
    (hmean : ∀ i : Fin M, ∫ ω, V i ω ∂P = g)
    (hvar : ∀ i : Fin M, ∫ ω, ‖V i ω - g‖ ^ 2 ∂P ≤ σ ^ 2) :
    (∫ ω, (M : ℝ)⁻¹ • ∑ i : Fin M, V i ω ∂P = g) ∧
      (∫ ω, ‖(M : ℝ)⁻¹ • ∑ i : Fin M, V i ω - g‖ ^ 2 ∂P ≤ σ ^ 2 / (M : ℝ)) := by
  have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hMne : (M : ℝ) ≠ 0 := hMpos.ne'
  have hsum_mean : ∑ i : Fin M, ∫ ω, V i ω ∂P = (M : ℝ) • g := by
    simp [hmean, ← Nat.cast_smul_eq_nsmul ℝ]
  constructor
  · rw [integral_smul, integral_finsetSum _ fun i _ ↦ (hV i).integrable one_le_two, hsum_mean,
      smul_smul, inv_mul_cancel₀ hMne, one_smul]
  · have hrewrite :
        (fun ω ↦ ‖(M : ℝ)⁻¹ • ∑ i : Fin M, V i ω - g‖ ^ 2) =
          fun ω ↦ ((M : ℝ)⁻¹) ^ 2 * ‖(∑ i : Fin M, V i ω) - ∑ i : Fin M, ∫ ω', V i ω' ∂P‖ ^ 2 := by
      ext ω
      have hsub :
          (M : ℝ)⁻¹ • ∑ i : Fin M, V i ω - g =
            (M : ℝ)⁻¹ • ((∑ i : Fin M, V i ω) - ∑ i : Fin M, ∫ ω', V i ω' ∂P) := by
        rw [hsum_mean, smul_sub, smul_smul, inv_mul_cancel₀ hMne, one_smul]
      rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hMpos.le), mul_pow]
    rw [hrewrite, integral_const_mul,
      integral_norm_sum_sq_sub_integral_eq_of_indepFun hIndep hV]
    calc
      ((M : ℝ)⁻¹) ^ 2 * ∑ i : Fin M, ∫ ω, ‖V i ω - ∫ ω', V i ω' ∂P‖ ^ 2 ∂P
          = ((M : ℝ)⁻¹) ^ 2 * ∑ i : Fin M, ∫ ω, ‖V i ω - g‖ ^ 2 ∂P := by
            simp_rw [hmean]
      _ ≤ ((M : ℝ)⁻¹) ^ 2 * ∑ _i : Fin M, σ ^ 2 := by
            exact mul_le_mul_of_nonneg_left
              (Finset.sum_le_sum fun i _ ↦ hvar i) (sq_nonneg _)
      _ = σ ^ 2 / (M : ℝ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [hMne]

end StochasticOracles

/-! ### 7. Stochastic Sample-Path Two-Timescale OGDA+, OGDA, and EG Sequences -/

section StochasticIterates

variable {X Y Ω Ωx Ωy : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
variable (C : Set Y) (hne : C.Nonempty) (hcomp : IsComplete C) (hconv : Convex ℝ C)
  (Gx : X → Y → Ωx → X) (Gy : X → Y → Ωy → Y)

/-- One stochastic step of two-timescale projected generalized OGDA (OGDA+) using current oracle
samples `(sCurr, tCurr)` and previous oracle samples `(sPrev, tPrev)`. -/
def stochTwoTimescaleGenOGDAStep (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (curr prev : X × Y)
    (sCurr sPrev : Ωx) (tCurr tPrev : Ωy) : X × Y :=
  let gxCurr := Gx curr.1 curr.2 sCurr
  let gxPrev := Gx prev.1 prev.2 sPrev
  let gyCurr := Gy curr.1 curr.2 tCurr
  let gyPrev := Gy prev.1 prev.2 tPrev
  (curr.1 - ηx₁ • gxCurr - ηx₂ • (gxCurr - gxPrev),
    GameTheory.hilbertProjection C hne hcomp hconv
      (curr.2 + ηy₁ • gyCurr + ηy₂ • (gyCurr - gyPrev)))

/-- Unfolding identity for `Optimization.stochTwoTimescaleGenOGDAStep`. -/
theorem stochTwoTimescaleGenOGDAStep_def (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) :
    stochTwoTimescaleGenOGDAStep C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ =
      fun curr prev sCurr sPrev tCurr tPrev ↦
        let gxCurr := Gx curr.1 curr.2 sCurr
        let gxPrev := Gx prev.1 prev.2 sPrev
        let gyCurr := Gy curr.1 curr.2 tCurr
        let gyPrev := Gy prev.1 prev.2 tPrev
        (curr.1 - ηx₁ • gxCurr - ηx₂ • (gxCurr - gxPrev),
          GameTheory.hilbertProjection C hne hcomp hconv
            (curr.2 + ηy₁ • gyCurr + ηy₂ • (gyCurr - gyPrev))) := by
  rfl

/-- Pointwise evaluation of `Optimization.stochTwoTimescaleGenOGDAStep`. -/
@[simp]
theorem stochTwoTimescaleGenOGDAStep_apply (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (curr prev : X × Y)
    (sCurr sPrev : Ωx) (tCurr tPrev : Ωy) :
    stochTwoTimescaleGenOGDAStep C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂
        curr prev sCurr sPrev tCurr tPrev =
      let gxCurr := Gx curr.1 curr.2 sCurr
      let gxPrev := Gx prev.1 prev.2 sPrev
      let gyCurr := Gy curr.1 curr.2 tCurr
      let gyPrev := Gy prev.1 prev.2 tPrev
      (curr.1 - ηx₁ • gxCurr - ηx₂ • (gxCurr - gxPrev),
        GameTheory.hilbertProjection C hne hcomp hconv
          (curr.2 + ηy₁ • gyCurr + ηy₂ • (gyCurr - gyPrev))) := by
  rfl

/-- Dual feasibility after one stochastic two-timescale projected OGDA+ step. -/
theorem stochTwoTimescaleGenOGDAStep_snd_mem (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (curr prev : X × Y)
    (sCurr sPrev : Ωx) (tCurr tPrev : Ωy) :
    (stochTwoTimescaleGenOGDAStep C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂
      curr prev sCurr sPrev tCurr tPrev).2 ∈ C := by
  exact GameTheory.hilbertProjection_mem C hne hcomp hconv _

/-- Sample-path consecutive-pair sequence `(z_k(ω), z_{k-1}(ω))` for single-call stochastic
two-timescale projected OGDA+ driven by sample streams `ξx, ξy`. -/
def stochTwoTimescaleGenOGDAPairSeq (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) : ℕ → Ω → (X × Y) × (X × Y)
  | 0, ω => (z₀ ω, z₀ ω)
  | k + 1, ω =>
      let p := stochTwoTimescaleGenOGDAPairSeq ηx₁ ηx₂ ηy₁ ηy₂ z₀ ξx ξy k ω
      (stochTwoTimescaleGenOGDAStep C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂
        p.1 p.2 (ξx k ω) (ξx (k - 1) ω) (ξy k ω) (ξy (k - 1) ω), p.1)

/-- Unfolding identity for `Optimization.stochTwoTimescaleGenOGDAPairSeq`. -/
theorem stochTwoTimescaleGenOGDAPairSeq_def (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) :
    ∀ k ω, stochTwoTimescaleGenOGDAPairSeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀
        ξx ξy k ω =
      match k with
      | 0 => (z₀ ω, z₀ ω)
      | k + 1 =>
          let p := stochTwoTimescaleGenOGDAPairSeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀
            ξx ξy k ω
          (stochTwoTimescaleGenOGDAStep C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂
            p.1 p.2 (ξx k ω) (ξx (k - 1) ω) (ξy k ω) (ξy (k - 1) ω), p.1) := by
  intro k ω
  cases k <;> rfl

/-- Initial pair of `Optimization.stochTwoTimescaleGenOGDAPairSeq`. -/
@[simp]
theorem stochTwoTimescaleGenOGDAPairSeq_zero (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) (ω : Ω) :
    stochTwoTimescaleGenOGDAPairSeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ ξx ξy 0 ω =
      (z₀ ω, z₀ ω) := by
  rfl

/-- Successor pair of `Optimization.stochTwoTimescaleGenOGDAPairSeq`. -/
@[simp]
theorem stochTwoTimescaleGenOGDAPairSeq_succ (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) (k : ℕ) (ω : Ω) :
    stochTwoTimescaleGenOGDAPairSeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀
        ξx ξy (k + 1) ω =
      let p := stochTwoTimescaleGenOGDAPairSeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀
        ξx ξy k ω
      (stochTwoTimescaleGenOGDAStep C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂
        p.1 p.2 (ξx k ω) (ξx (k - 1) ω) (ξy k ω) (ξy (k - 1) ω), p.1) := by
  rfl

/-- Sample-path iterate sequence for stochastic two-timescale projected generalized OGDA (OGDA+). -/
def stochTwoTimescaleGenOGDASeq (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) (k : ℕ) (ω : Ω) : X × Y :=
  (stochTwoTimescaleGenOGDAPairSeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ ξx ξy k ω).1

/-- Unfolding identity for `Optimization.stochTwoTimescaleGenOGDASeq`. -/
theorem stochTwoTimescaleGenOGDASeq_def (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) :
    stochTwoTimescaleGenOGDASeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ ξx ξy =
      fun k ω ↦ (stochTwoTimescaleGenOGDAPairSeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀
        ξx ξy k ω).1 := by
  rfl

/-- Initial iterate of `Optimization.stochTwoTimescaleGenOGDASeq`. -/
@[simp]
theorem stochTwoTimescaleGenOGDASeq_zero (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) (ω : Ω) :
    stochTwoTimescaleGenOGDASeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ ξx ξy 0 ω = z₀ ω := by
  rfl

/-- Successor iterate of `Optimization.stochTwoTimescaleGenOGDASeq`. -/
theorem stochTwoTimescaleGenOGDASeq_succ (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) (k : ℕ) (ω : Ω) :
    let p := stochTwoTimescaleGenOGDAPairSeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ ξx ξy k ω
    stochTwoTimescaleGenOGDASeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ ξx ξy (k + 1) ω =
      stochTwoTimescaleGenOGDAStep C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂
        p.1 p.2 (ξx k ω) (ξx (k - 1) ω) (ξy k ω) (ξy (k - 1) ω) := by
  rfl

/-- Two-step sample-path recurrence for `Optimization.stochTwoTimescaleGenOGDASeq`. -/
@[simp]
theorem stochTwoTimescaleGenOGDASeq_succ_succ (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) (k : ℕ) (ω : Ω) :
    stochTwoTimescaleGenOGDASeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ ξx ξy (k + 2) ω =
      stochTwoTimescaleGenOGDAStep C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂
        (stochTwoTimescaleGenOGDASeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ ξx ξy (k + 1) ω)
        (stochTwoTimescaleGenOGDASeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ ξx ξy k ω)
        (ξx (k + 1) ω) (ξx k ω) (ξy (k + 1) ω) (ξy k ω) := by
  rfl

/-- Every dual iterate of `Optimization.stochTwoTimescaleGenOGDASeq` lies in `C` when
`(z₀ ω).2 ∈ C`. -/
theorem stochTwoTimescaleGenOGDASeq_snd_mem (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) {z₀ : Ω → X × Y}
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) {ω : Ω} (hz₀ : (z₀ ω).2 ∈ C) (k : ℕ) :
    (stochTwoTimescaleGenOGDASeq C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ ξx ξy k ω).2 ∈ C := by
  cases k with
  | zero => exact hz₀
  | succ m =>
      exact stochTwoTimescaleGenOGDAStep_snd_mem C hne hcomp hconv Gx Gy ηx₁ ηx₂ ηy₁ ηy₂
        _ _ _ _ _ _

/-- Sample-path iterate sequence for standard stochastic two-timescale projected OGDA
(`ηx₁ = ηx₂ = ηx`, `ηy₁ = ηy₂ = ηy`). -/
def stochTwoTimescaleOGDASeq (ηx ηy : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) (k : ℕ) (ω : Ω) : X × Y :=
  stochTwoTimescaleGenOGDASeq C hne hcomp hconv Gx Gy ηx ηx ηy ηy z₀ ξx ξy k ω

/-- Unfolding identity for `Optimization.stochTwoTimescaleOGDASeq`. -/
theorem stochTwoTimescaleOGDASeq_def (ηx ηy : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) :
    stochTwoTimescaleOGDASeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξy =
      stochTwoTimescaleGenOGDASeq C hne hcomp hconv Gx Gy ηx ηx ηy ηy z₀ ξx ξy := by
  rfl

/-- Initial iterate of `Optimization.stochTwoTimescaleOGDASeq`. -/
@[simp]
theorem stochTwoTimescaleOGDASeq_zero (ηx ηy : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) (ω : Ω) :
    stochTwoTimescaleOGDASeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξy 0 ω = z₀ ω := by
  rfl

/-- Two-step recurrence for `Optimization.stochTwoTimescaleOGDASeq`. -/
@[simp]
theorem stochTwoTimescaleOGDASeq_succ_succ (ηx ηy : ℝ) (z₀ : Ω → X × Y)
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) (k : ℕ) (ω : Ω) :
    stochTwoTimescaleOGDASeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξy (k + 2) ω =
      stochTwoTimescaleGenOGDAStep C hne hcomp hconv Gx Gy ηx ηx ηy ηy
        (stochTwoTimescaleOGDASeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξy (k + 1) ω)
        (stochTwoTimescaleOGDASeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξy k ω)
        (ξx (k + 1) ω) (ξx k ω) (ξy (k + 1) ω) (ξy k ω) := by
  rfl

/-- Every dual iterate of `Optimization.stochTwoTimescaleOGDASeq` lies in `C` when
`(z₀ ω).2 ∈ C`. -/
theorem stochTwoTimescaleOGDASeq_snd_mem (ηx ηy : ℝ) {z₀ : Ω → X × Y}
    (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) {ω : Ω} (hz₀ : (z₀ ω).2 ∈ C) (k : ℕ) :
    (stochTwoTimescaleOGDASeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξy k ω).2 ∈ C := by
  exact stochTwoTimescaleGenOGDASeq_snd_mem C hne hcomp hconv Gx Gy ηx ηx ηy ηy ξx ξy hz₀ k

/-- Deterministic specialization of `Optimization.stochTwoTimescaleGenOGDAPairSeq` under
constant oracles. -/
theorem stochTwoTimescaleGenOGDAPairSeq_const (gx : X → Y → X) (gy : X → Y → Y)
    (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (z₀ : X × Y) (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy)
    (k : ℕ) (ω : Ω) :
    stochTwoTimescaleGenOGDAPairSeq C hne hcomp hconv
        (fun x y _ ↦ gx x y) (fun x y _ ↦ gy x y) ηx₁ ηx₂ ηy₁ ηy₂ (fun _ ↦ z₀) ξx ξy k ω =
      twoTimescaleGenOGDAPairSeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [stochTwoTimescaleGenOGDAPairSeq_succ, twoTimescaleGenOGDAPairSeq_succ, ih]
      rfl

/-- Deterministic specialization of `Optimization.stochTwoTimescaleGenOGDASeq` under constant
oracles. -/
theorem stochTwoTimescaleGenOGDASeq_const (gx : X → Y → X) (gy : X → Y → Y)
    (ηx₁ ηx₂ ηy₁ ηy₂ : ℝ) (z₀ : X × Y) (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy)
    (k : ℕ) (ω : Ω) :
    stochTwoTimescaleGenOGDASeq C hne hcomp hconv
        (fun x y _ ↦ gx x y) (fun x y _ ↦ gy x y) ηx₁ ηx₂ ηy₁ ηy₂ (fun _ ↦ z₀) ξx ξy k ω =
      twoTimescaleGenOGDASeq C hne hcomp hconv gx gy ηx₁ ηx₂ ηy₁ ηy₂ z₀ k := by
  exact congrArg Prod.fst (stochTwoTimescaleGenOGDAPairSeq_const C hne hcomp hconv gx gy
    ηx₁ ηx₂ ηy₁ ηy₂ z₀ ξx ξy k ω)

/-- Deterministic specialization of `Optimization.stochTwoTimescaleOGDASeq` under constant
oracles. -/
theorem stochTwoTimescaleOGDASeq_const (gx : X → Y → X) (gy : X → Y → Y)
    (ηx ηy : ℝ) (z₀ : X × Y) (ξx : ℕ → Ω → Ωx) (ξy : ℕ → Ω → Ωy) (k : ℕ) (ω : Ω) :
    stochTwoTimescaleOGDASeq C hne hcomp hconv
        (fun x y _ ↦ gx x y) (fun x y _ ↦ gy x y) ηx ηy (fun _ ↦ z₀) ξx ξy k ω =
      twoTimescaleOGDASeq C hne hcomp hconv gx gy ηx ηy z₀ k := by
  exact stochTwoTimescaleGenOGDASeq_const C hne hcomp hconv gx gy ηx ηx ηy ηy z₀ ξx ξy k ω

/-- Stochastic extrapolation midpoint for two-timescale projected extragradient (EG). -/
def stochTwoTimescaleEGMid (ηx ηy : ℝ) (z : X × Y) (sx : Ωx) (sy : Ωy) : X × Y :=
  (z.1 - ηx • Gx z.1 z.2 sx,
    GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • Gy z.1 z.2 sy))

/-- Unfolding identity for `Optimization.stochTwoTimescaleEGMid`. -/
theorem stochTwoTimescaleEGMid_def (ηx ηy : ℝ) :
    stochTwoTimescaleEGMid C hne hcomp hconv Gx Gy ηx ηy = fun z sx sy ↦
      (z.1 - ηx • Gx z.1 z.2 sx,
        GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • Gy z.1 z.2 sy)) := by
  rfl

/-- Pointwise evaluation of `Optimization.stochTwoTimescaleEGMid`. -/
@[simp]
theorem stochTwoTimescaleEGMid_apply (ηx ηy : ℝ) (z : X × Y) (sx : Ωx) (sy : Ωy) :
    stochTwoTimescaleEGMid C hne hcomp hconv Gx Gy ηx ηy z sx sy =
      (z.1 - ηx • Gx z.1 z.2 sx,
        GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • Gy z.1 z.2 sy)) := by
  rfl

/-- One stochastic predictor-corrector step of two-timescale projected extragradient (EG), using
`(sx, sy)` at the current point and `(sxMid, syMid)` at the extrapolated midpoint. -/
def stochTwoTimescaleEGStep (ηx ηy : ℝ) (z : X × Y) (sx sxMid : Ωx) (sy syMid : Ωy) : X × Y :=
  let m := stochTwoTimescaleEGMid C hne hcomp hconv Gx Gy ηx ηy z sx sy
  (z.1 - ηx • Gx m.1 m.2 sxMid,
    GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • Gy m.1 m.2 syMid))

/-- Unfolding identity for `Optimization.stochTwoTimescaleEGStep`. -/
theorem stochTwoTimescaleEGStep_def (ηx ηy : ℝ) :
    stochTwoTimescaleEGStep C hne hcomp hconv Gx Gy ηx ηy = fun z sx sxMid sy syMid ↦
      let m := stochTwoTimescaleEGMid C hne hcomp hconv Gx Gy ηx ηy z sx sy
      (z.1 - ηx • Gx m.1 m.2 sxMid,
        GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • Gy m.1 m.2 syMid)) := by
  rfl

/-- Pointwise evaluation of `Optimization.stochTwoTimescaleEGStep`. -/
@[simp]
theorem stochTwoTimescaleEGStep_apply (ηx ηy : ℝ) (z : X × Y)
    (sx sxMid : Ωx) (sy syMid : Ωy) :
    stochTwoTimescaleEGStep C hne hcomp hconv Gx Gy ηx ηy z sx sxMid sy syMid =
      let m := stochTwoTimescaleEGMid C hne hcomp hconv Gx Gy ηx ηy z sx sy
      (z.1 - ηx • Gx m.1 m.2 sxMid,
        GameTheory.hilbertProjection C hne hcomp hconv (z.2 + ηy • Gy m.1 m.2 syMid)) := by
  rfl

/-- Sample-path iterate sequence for stochastic two-timescale projected extragradient (EG) using
two pairs of sample streams `(ξx, ξy)` for current evaluations and `(ξxMid, ξyMid)` for midpoint
evaluations. -/
def stochTwoTimescaleEGSeq (ηx ηy : ℝ) (z₀ : Ω → X × Y)
    (ξx ξxMid : ℕ → Ω → Ωx) (ξy ξyMid : ℕ → Ω → Ωy) : ℕ → Ω → X × Y
  | 0, ω => z₀ ω
  | k + 1, ω =>
      stochTwoTimescaleEGStep C hne hcomp hconv Gx Gy ηx ηy
        (stochTwoTimescaleEGSeq ηx ηy z₀ ξx ξxMid ξy ξyMid k ω)
        (ξx k ω) (ξxMid k ω) (ξy k ω) (ξyMid k ω)

/-- Unfolding identity for `Optimization.stochTwoTimescaleEGSeq`. -/
theorem stochTwoTimescaleEGSeq_def (ηx ηy : ℝ) (z₀ : Ω → X × Y)
    (ξx ξxMid : ℕ → Ω → Ωx) (ξy ξyMid : ℕ → Ω → Ωy) :
    ∀ k ω, stochTwoTimescaleEGSeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξxMid ξy ξyMid k ω =
      match k with
      | 0 => z₀ ω
      | k + 1 =>
          stochTwoTimescaleEGStep C hne hcomp hconv Gx Gy ηx ηy
            (stochTwoTimescaleEGSeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξxMid ξy ξyMid k ω)
            (ξx k ω) (ξxMid k ω) (ξy k ω) (ξyMid k ω) := by
  intro k ω
  cases k <;> rfl

/-- Initial iterate of `Optimization.stochTwoTimescaleEGSeq`. -/
@[simp]
theorem stochTwoTimescaleEGSeq_zero (ηx ηy : ℝ) (z₀ : Ω → X × Y)
    (ξx ξxMid : ℕ → Ω → Ωx) (ξy ξyMid : ℕ → Ω → Ωy) (ω : Ω) :
    stochTwoTimescaleEGSeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξxMid ξy ξyMid 0 ω = z₀ ω := by
  rfl

/-- Successor iterate of `Optimization.stochTwoTimescaleEGSeq`. -/
@[simp]
theorem stochTwoTimescaleEGSeq_succ (ηx ηy : ℝ) (z₀ : Ω → X × Y)
    (ξx ξxMid : ℕ → Ω → Ωx) (ξy ξyMid : ℕ → Ω → Ωy) (k : ℕ) (ω : Ω) :
    stochTwoTimescaleEGSeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξxMid ξy ξyMid (k + 1) ω =
      stochTwoTimescaleEGStep C hne hcomp hconv Gx Gy ηx ηy
        (stochTwoTimescaleEGSeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξxMid ξy ξyMid k ω)
        (ξx k ω) (ξxMid k ω) (ξy k ω) (ξyMid k ω) := by
  rfl

/-- Sample-path midpoint sequence associated with `Optimization.stochTwoTimescaleEGSeq`. -/
def stochTwoTimescaleEGMidSeq (ηx ηy : ℝ) (z₀ : Ω → X × Y)
    (ξx ξxMid : ℕ → Ω → Ωx) (ξy ξyMid : ℕ → Ω → Ωy) (k : ℕ) (ω : Ω) : X × Y :=
  stochTwoTimescaleEGMid C hne hcomp hconv Gx Gy ηx ηy
    (stochTwoTimescaleEGSeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξxMid ξy ξyMid k ω)
    (ξx k ω) (ξy k ω)

/-- Unfolding identity for `Optimization.stochTwoTimescaleEGMidSeq`. -/
theorem stochTwoTimescaleEGMidSeq_def (ηx ηy : ℝ) (z₀ : Ω → X × Y)
    (ξx ξxMid : ℕ → Ω → Ωx) (ξy ξyMid : ℕ → Ω → Ωy) :
    stochTwoTimescaleEGMidSeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξxMid ξy ξyMid =
      fun k ω ↦ stochTwoTimescaleEGMid C hne hcomp hconv Gx Gy ηx ηy
        (stochTwoTimescaleEGSeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξxMid ξy ξyMid k ω)
        (ξx k ω) (ξy k ω) := by
  rfl

/-- Pointwise evaluation of `Optimization.stochTwoTimescaleEGMidSeq`. -/
@[simp]
theorem stochTwoTimescaleEGMidSeq_apply (ηx ηy : ℝ) (z₀ : Ω → X × Y)
    (ξx ξxMid : ℕ → Ω → Ωx) (ξy ξyMid : ℕ → Ω → Ωy) (k : ℕ) (ω : Ω) :
    stochTwoTimescaleEGMidSeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξxMid ξy ξyMid k ω =
      stochTwoTimescaleEGMid C hne hcomp hconv Gx Gy ηx ηy
        (stochTwoTimescaleEGSeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξxMid ξy ξyMid k ω)
        (ξx k ω) (ξy k ω) := by
  rfl

/-- Every dual midpoint of `Optimization.stochTwoTimescaleEGMidSeq` lies in `C`. -/
theorem stochTwoTimescaleEGMidSeq_snd_mem (ηx ηy : ℝ) (z₀ : Ω → X × Y)
    (ξx ξxMid : ℕ → Ω → Ωx) (ξy ξyMid : ℕ → Ω → Ωy) (k : ℕ) (ω : Ω) :
    (stochTwoTimescaleEGMidSeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξxMid ξy ξyMid k ω).2 ∈ C := by
  exact GameTheory.hilbertProjection_mem C hne hcomp hconv _

/-- Every dual iterate of `Optimization.stochTwoTimescaleEGSeq` lies in `C` when
`(z₀ ω).2 ∈ C`. -/
theorem stochTwoTimescaleEGSeq_snd_mem (ηx ηy : ℝ) {z₀ : Ω → X × Y}
    (ξx ξxMid : ℕ → Ω → Ωx) (ξy ξyMid : ℕ → Ω → Ωy) {ω : Ω} (hz₀ : (z₀ ω).2 ∈ C) (k : ℕ) :
    (stochTwoTimescaleEGSeq C hne hcomp hconv Gx Gy ηx ηy z₀ ξx ξxMid ξy ξyMid k ω).2 ∈ C := by
  cases k with
  | zero => exact hz₀
  | succ m => exact GameTheory.hilbertProjection_mem C hne hcomp hconv _

/-- Deterministic specialization of `Optimization.stochTwoTimescaleEGSeq` under constant
oracles. -/
theorem stochTwoTimescaleEGSeq_const (gx : X → Y → X) (gy : X → Y → Y)
    (ηx ηy : ℝ) (z₀ : X × Y) (ξx ξxMid : ℕ → Ω → Ωx) (ξy ξyMid : ℕ → Ω → Ωy)
    (k : ℕ) (ω : Ω) :
    stochTwoTimescaleEGSeq C hne hcomp hconv
        (fun x y _ ↦ gx x y) (fun x y _ ↦ gy x y) ηx ηy (fun _ ↦ z₀) ξx ξxMid ξy ξyMid k ω =
      twoTimescaleEGSeq C hne hcomp hconv gx gy ηx ηy z₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [stochTwoTimescaleEGSeq_succ, twoTimescaleEGSeq_succ, ih]
      rfl

/-- Deterministic specialization of `Optimization.stochTwoTimescaleEGMidSeq` under constant
oracles. -/
theorem stochTwoTimescaleEGMidSeq_const (gx : X → Y → X) (gy : X → Y → Y)
    (ηx ηy : ℝ) (z₀ : X × Y) (ξx ξxMid : ℕ → Ω → Ωx) (ξy ξyMid : ℕ → Ω → Ωy)
    (k : ℕ) (ω : Ω) :
    stochTwoTimescaleEGMidSeq C hne hcomp hconv
        (fun x y _ ↦ gx x y) (fun x y _ ↦ gy x y) ηx ηy (fun _ ↦ z₀) ξx ξxMid ξy ξyMid k ω =
      twoTimescaleEGMidSeq C hne hcomp hconv gx gy ηx ηy z₀ k := by
  rw [stochTwoTimescaleEGMidSeq_apply, stochTwoTimescaleEGSeq_const]
  rfl

end StochasticIterates

/-! ### 8. Non-Vacuity Witnesses on the Bilinear Saddle Game -/

section BilinearWitness

/-- Concrete non-vacuity witness on the unconstrained bilinear minimax problem `f(x, y) = x * y`
on `ℝ × ℝ` (with gradients `gx(x, y) = y`, `gy(x, y) = x`), verifying explicit iterates of
two-timescale GDA, OGDA (steps 1 and 2), and EG (step 1), as well as deterministic unbiased
bounded-variance oracle inhabitation. -/
theorem exists_bilinear_twoTimescale_witness :
    let gx : ℝ → ℝ → ℝ := fun _ y ↦ y
    let gy : ℝ → ℝ → ℝ := fun x _ ↦ x
    let z₀ : ℝ × ℝ := (1, 0)
    let ηx : ℝ := 1 / 2
    let ηy : ℝ := 1 / 2
    twoTimescaleGDASeq (Set.univ : Set ℝ) Set.univ_nonempty isComplete_univ convex_univ
        gx gy ηx ηy z₀ 1 = (1, 1 / 2) ∧
      twoTimescaleOGDASeq (Set.univ : Set ℝ) Set.univ_nonempty isComplete_univ convex_univ
        gx gy ηx ηy z₀ 1 = (1, 1 / 2) ∧
      twoTimescaleOGDASeq (Set.univ : Set ℝ) Set.univ_nonempty isComplete_univ convex_univ
        gx gy ηx ηy z₀ 2 = (1 / 2, 1) ∧
      twoTimescaleEGSeq (Set.univ : Set ℝ) Set.univ_nonempty isComplete_univ convex_univ
        gx gy ηx ηy z₀ 1 = (3 / 4, 1 / 2) ∧
      IsUnbiasedBoundedVarOracle 0 gx (fun x y (_ : Unit) ↦ gx x y) (Measure.dirac ()) ∧
      IsUnbiasedBoundedVarOracle 0 gy (fun x y (_ : Unit) ↦ gy x y) (Measure.dirac ()) := by
  refine ⟨?_, ?_, ?_, ?_,
    isUnbiasedBoundedVarOracle_deterministic (fun _ y ↦ y) (Measure.dirac ()),
    isUnbiasedBoundedVarOracle_deterministic (fun x _ ↦ x) (Measure.dirac ())⟩
  · simp only [twoTimescaleGDASeq_succ, twoTimescaleGDASeq_zero, twoTimescaleGDAStep_apply,
      hilbertProjection_univ, smul_eq_mul]
    ext <;> norm_num
  · simp only [twoTimescaleOGDASeq_one, twoTimescaleGDAStep_apply, hilbertProjection_univ,
      smul_eq_mul]
    ext <;> norm_num
  · simp only [twoTimescaleOGDASeq_succ_succ, twoTimescaleOGDASeq_zero,
      twoTimescaleGenOGDAStep_apply, hilbertProjection_univ, smul_eq_mul]
    ext <;> norm_num
  · simp only [twoTimescaleEGSeq_succ, twoTimescaleEGSeq_zero, twoTimescaleEGStep_apply,
      twoTimescaleEGMid_apply, hilbertProjection_univ, smul_eq_mul]
    ext <;> norm_num

end BilinearWitness

end Optimization

end
