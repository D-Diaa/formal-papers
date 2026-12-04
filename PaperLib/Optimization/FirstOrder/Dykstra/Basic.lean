module

public import PaperLib.Optimization.TrustRegion.ProjectedGradient

import Mathlib.Analysis.LocallyConvex.WeakSpace
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import TauCeti.Analysis.Normed.Module.Dual.Reflexive.WeakCompact
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact

/-!
# Boyle–Dykstra Alternating Projection Algorithm

Cyclic Dykstra alternating projection algorithm for computing the metric projection onto a finite
intersection of nonempty closed convex sets in a general complete real inner product space `H`,
reusing `Optimization.metricProj` from `PaperLib.Optimization.TrustRegion.ProjectedGradient`.

## Main declarations

- `PaperLib.Optimization.dykstraStep`, `PaperLib.Optimization.dykstraPoint`,
  `PaperLib.Optimization.dykstraIncrements`, `PaperLib.Optimization.dykstraCycleEnd`,
  `PaperLib.Optimization.dykstraIterate`, `PaperLib.Optimization.dykstraIncrement`,
  `PaperLib.Optimization.dykstraStoppingResidual`: linearized step recursion, cyclic iterate and
  increment accessors, and the Birgin–Raydan cycle stopping residual.
- `PaperLib.Optimization.dykstraIterate_zero_eq_metricProj`,
  `PaperLib.Optimization.dykstraIterate_succ_eq_metricProj`,
  `PaperLib.Optimization.dykstraIterate_last_eq_dykstraCycleEnd`,
  `PaperLib.Optimization.dykstraIncrement_succ_zero_eq`,
  `PaperLib.Optimization.dykstraIncrement_succ_succ_eq`,
  `PaperLib.Optimization.dykstraIterate_mem`,
  `PaperLib.Optimization.dykstraStoppingResidual_eq_sum_step_sq`:
  exact cycle-recurrence identities and step-norm representation of the stopping residual.
- `PaperLib.Optimization.dykstraPoint_sub_eq_sum_increments`,
  `PaperLib.Optimization.summable_norm_dykstraPoint_succ_sub_sq`,
  `PaperLib.Optimization.tsum_norm_dykstraPoint_succ_sub_sq_le`,
  `PaperLib.Optimization.tendsto_dykstraStoppingResidual_zero`: telescoping invariant,
  square-summability of step norms, and vanishing of the Birgin–Raydan stopping residual.
- `PaperLib.Optimization.tendsto_dykstraPoint_metricProj_iInter`,
  `PaperLib.Optimization.tendsto_dykstraCycleEnd_metricProj_iInter`,
  `PaperLib.Optimization.tendsto_dykstraIterate_metricProj_iInter`: the Boyle–Dykstra strong
  convergence theorem in an arbitrary complete real inner product space (without separability or
  finite-dimensionality assumptions).
-/

public section

open Filter Topology
open Optimization (metricProj metricProj_mem inner_sub_metricProj_le_zero eq_metricProj_iff)
open scoped InnerProductSpace

namespace PaperLib.Optimization

section Definitions

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Linearized step recursion for Dykstra's cyclic alternating projection algorithm on a finite
family `Ω : Fin p → Set H` starting from `x₀ : H`. At step `n + 1`, with active index
`i = ⟨n % p, _⟩`, it projects `v = x_n - I_n i` onto `Ω i` via `Optimization.metricProj` and
updates the `i`-th increment to `x_{n+1} - v`. -/
@[expose] noncomputable def dykstraStep {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) :
    ℕ → H × (Fin p → H)
  | 0 => (x₀, 0)
  | n + 1 =>
    let prev := dykstraStep Ω x₀ n
    let i : Fin p := ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩
    let v := prev.1 - prev.2 i
    let xNew := metricProj (Ω i) v
    (xNew, Function.update prev.2 i (xNew - v))

/-- Base step of `PaperLib.Optimization.dykstraStep`. -/
@[simp, grind =] theorem dykstraStep_zero {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) :
    dykstraStep Ω x₀ 0 = (x₀, 0) := rfl

/-- Recursive step of `PaperLib.Optimization.dykstraStep`. -/
theorem dykstraStep_succ {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) (n : ℕ) :
    dykstraStep Ω x₀ (n + 1) =
      let prev := dykstraStep Ω x₀ n
      let i : Fin p := ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩
      let v := prev.1 - prev.2 i
      let xNew := metricProj (Ω i) v
      (xNew, Function.update prev.2 i (xNew - v)) := rfl

/-- The `n`-th linearized iterate produced by Dykstra's algorithm. -/
@[expose] noncomputable def dykstraPoint {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (n : ℕ) : H :=
  (dykstraStep Ω x₀ n).1

/-- Definitional unfolding of `PaperLib.Optimization.dykstraPoint`. -/
theorem dykstraPoint_def {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) (n : ℕ) :
    dykstraPoint Ω x₀ n = (dykstraStep Ω x₀ n).1 := rfl

/-- The `n`-th increment vector family produced by Dykstra's algorithm. -/
@[expose] noncomputable def dykstraIncrements {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (n : ℕ) : Fin p → H :=
  (dykstraStep Ω x₀ n).2

/-- Definitional unfolding of `PaperLib.Optimization.dykstraIncrements`. -/
theorem dykstraIncrements_def {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) (n : ℕ) :
    dykstraIncrements Ω x₀ n = (dykstraStep Ω x₀ n).2 := rfl

/-- Initial point of Dykstra's algorithm. -/
@[simp, grind =] theorem dykstraPoint_zero {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) :
    dykstraPoint Ω x₀ 0 = x₀ := rfl

/-- Initial increment family of Dykstra's algorithm. -/
@[simp, grind =] theorem dykstraIncrements_zero {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) :
    dykstraIncrements Ω x₀ 0 = 0 := rfl

/-- Step recurrence for `PaperLib.Optimization.dykstraPoint`. -/
theorem dykstraPoint_succ {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) (n : ℕ) :
    dykstraPoint Ω x₀ (n + 1) =
      metricProj (Ω ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩)
        (dykstraPoint Ω x₀ n -
          dykstraIncrements Ω x₀ n ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩) := rfl

/-- Step recurrence for `PaperLib.Optimization.dykstraIncrements`. -/
theorem dykstraIncrements_succ {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) (n : ℕ) :
    dykstraIncrements Ω x₀ (n + 1) =
      Function.update (dykstraIncrements Ω x₀ n) ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩
        (dykstraPoint Ω x₀ (n + 1) -
          (dykstraPoint Ω x₀ n -
            dykstraIncrements Ω x₀ n ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩)) := rfl

/-- Iterate at the end of cycle `ℓ` (`ℓ = 0` equals `x₀`). -/
@[expose] noncomputable def dykstraCycleEnd {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (ℓ : ℕ) : H :=
  dykstraPoint Ω x₀ (ℓ * p)

/-- Definitional unfolding of `PaperLib.Optimization.dykstraCycleEnd`. -/
theorem dykstraCycleEnd_def {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) (ℓ : ℕ) :
    dykstraCycleEnd Ω x₀ ℓ = dykstraPoint Ω x₀ (ℓ * p) := rfl

/-- At cycle `0`, `PaperLib.Optimization.dykstraCycleEnd` equals `x₀`. -/
@[simp, grind =] theorem dykstraCycleEnd_zero {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) :
    dykstraCycleEnd Ω x₀ 0 = x₀ := by
  simp [dykstraCycleEnd_def]

/-- The `(i + 1)`-th iterate in cycle `ℓ + 1` of Dykstra's algorithm. -/
@[expose] noncomputable def dykstraIterate {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (ℓ : ℕ) (i : Fin p) : H :=
  dykstraPoint Ω x₀ (ℓ * p + i.val + 1)

/-- Definitional unfolding of `PaperLib.Optimization.dykstraIterate`. -/
theorem dykstraIterate_def {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) (ℓ : ℕ) (i : Fin p) :
    dykstraIterate Ω x₀ ℓ i = dykstraPoint Ω x₀ (ℓ * p + i.val + 1) := rfl

/-- The `i`-th increment at the end of cycle `ℓ` (`ℓ = 0` equals `0`). -/
@[expose] noncomputable def dykstraIncrement {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (ℓ : ℕ) (i : Fin p) : H :=
  dykstraIncrements Ω x₀ (ℓ * p) i

/-- Definitional unfolding of `PaperLib.Optimization.dykstraIncrement`. -/
theorem dykstraIncrement_def {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) (ℓ : ℕ) (i : Fin p) :
    dykstraIncrement Ω x₀ ℓ i = dykstraIncrements Ω x₀ (ℓ * p) i := rfl

/-- At cycle `0`, every `PaperLib.Optimization.dykstraIncrement` equals `0`. -/
@[simp, grind =] theorem dykstraIncrement_zero {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (i : Fin p) : dykstraIncrement Ω x₀ 0 i = 0 := by
  simp [dykstraIncrement_def]

/-- Birgin–Raydan cycle stopping residual `∑ i, ‖I_ℓ^i - I_{ℓ+1}^i‖^2`. -/
@[expose] noncomputable def dykstraStoppingResidual {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (ℓ : ℕ) : ℝ :=
  ∑ i : Fin p, ‖dykstraIncrement Ω x₀ ℓ i - dykstraIncrement Ω x₀ (ℓ + 1) i‖ ^ 2

/-- Definitional unfolding of `PaperLib.Optimization.dykstraStoppingResidual`. -/
theorem dykstraStoppingResidual_def {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) (ℓ : ℕ) :
    dykstraStoppingResidual Ω x₀ ℓ =
      ∑ i : Fin p, ‖dykstraIncrement Ω x₀ ℓ i - dykstraIncrement Ω x₀ (ℓ + 1) i‖ ^ 2 := rfl

/-- The Birgin–Raydan stopping residual is nonnegative. -/
theorem dykstraStoppingResidual_nonneg {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) (ℓ : ℕ) :
    0 ≤ dykstraStoppingResidual Ω x₀ ℓ :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

end Definitions

/-! ### Cycle-recurrence identities -/

section CycleRecurrence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma dykstraIncrements_cycle_prefix {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (ℓ : ℕ) (i : Fin p) :
    ∀ k ≤ i.val, dykstraIncrements Ω x₀ (ℓ * p + k) i = dykstraIncrement Ω x₀ ℓ i
  | 0, _ => by simp [dykstraIncrement_def]
  | k + 1, hk => by
    have hk_lt : k < p := lt_of_lt_of_le (Nat.lt_of_succ_le hk) i.isLt.le
    have hne : i ≠ ⟨(ℓ * p + k) % p, Nat.mod_lt _ (NeZero.pos p)⟩ := by
      intro heq
      have hval : i.val = (ℓ * p + k) % p := congrArg Fin.val heq
      have hmod : (ℓ * p + k) % p = k := by
        rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk_lt]
      omega
    rw [show ℓ * p + (k + 1) = (ℓ * p + k) + 1 by omega, dykstraIncrements_succ,
      Function.update_of_ne hne]
    exact dykstraIncrements_cycle_prefix Ω x₀ ℓ i k (Nat.le_of_succ_le hk)

private lemma dykstraIncrements_cycle_suffix {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (ℓ : ℕ) (i : Fin p) :
    ∀ k, i.val + 1 ≤ k → k ≤ p →
      dykstraIncrements Ω x₀ (ℓ * p + k) i = dykstraIncrements Ω x₀ (ℓ * p + i.val + 1) i
  | 0, h1, _ => by omega
  | k + 1, h1, h2 => by
    by_cases heq : k = i.val
    · subst heq; rfl
    · have hk_ge : i.val + 1 ≤ k := by omega
      have hk_lt : k < p := by omega
      have hne : i ≠ ⟨(ℓ * p + k) % p, Nat.mod_lt _ (NeZero.pos p)⟩ := by
        intro hfin
        have hval : i.val = (ℓ * p + k) % p := congrArg Fin.val hfin
        have hmod : (ℓ * p + k) % p = k := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hk_lt]
        omega
      rw [show ℓ * p + (k + 1) = (ℓ * p + k) + 1 by omega, dykstraIncrements_succ,
        Function.update_of_ne hne]
      exact dykstraIncrements_cycle_suffix Ω x₀ ℓ i k hk_ge (Nat.le_of_succ_le h2)

private lemma dykstraIncrement_succ_eq_step {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (ℓ : ℕ) (i : Fin p) :
    dykstraIncrement Ω x₀ (ℓ + 1) i =
      dykstraPoint Ω x₀ (ℓ * p + i.val + 1) -
        (dykstraPoint Ω x₀ (ℓ * p + i.val) - dykstraIncrement Ω x₀ ℓ i) := by
  have hmod : (ℓ * p + i.val) % p = i.val := by
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  have hfin : (⟨(ℓ * p + i.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) = i :=
    Fin.ext hmod
  rw [dykstraIncrement_def, show (ℓ + 1) * p = ℓ * p + p by ring,
    dykstraIncrements_cycle_suffix Ω x₀ ℓ i p (by omega) le_rfl,
    dykstraIncrements_succ, hfin, Function.update_self,
    dykstraIncrements_cycle_prefix Ω x₀ ℓ i i.val le_rfl]

/-- First projection in cycle `ℓ + 1` of Dykstra's algorithm. -/
theorem dykstraIterate_zero_eq_metricProj {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (ℓ : ℕ) :
    dykstraIterate Ω x₀ ℓ ⟨0, NeZero.pos p⟩ =
      metricProj (Ω ⟨0, NeZero.pos p⟩)
        (dykstraCycleEnd Ω x₀ ℓ - dykstraIncrement Ω x₀ ℓ ⟨0, NeZero.pos p⟩) := by
  have hfin : (⟨(ℓ * p) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) = ⟨0, NeZero.pos p⟩ :=
    Fin.ext (Nat.mul_mod_left ℓ p)
  rw [dykstraIterate_def, add_zero, dykstraPoint_succ, hfin, dykstraCycleEnd_def,
    dykstraIncrement_def]

/-- Subsequent projections within cycle `ℓ + 1` of Dykstra's algorithm. -/
theorem dykstraIterate_succ_eq_metricProj {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (ℓ : ℕ) (i : Fin p) (hi : i.val + 1 < p) :
    dykstraIterate Ω x₀ ℓ ⟨i.val + 1, hi⟩ =
      metricProj (Ω ⟨i.val + 1, hi⟩)
        (dykstraIterate Ω x₀ ℓ i - dykstraIncrement Ω x₀ ℓ ⟨i.val + 1, hi⟩) := by
  have hfin : (⟨(ℓ * p + i.val + 1) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) =
      ⟨i.val + 1, hi⟩ := by
    apply Fin.ext
    change (ℓ * p + (i.val + 1)) % p = i.val + 1
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [dykstraIterate_def, dykstraIterate_def,
    show ℓ * p + (i.val + 1) + 1 = (ℓ * p + i.val + 1) + 1 by omega,
    dykstraPoint_succ, hfin]
  have hinc := dykstraIncrements_cycle_prefix Ω x₀ ℓ ⟨i.val + 1, hi⟩ (i.val + 1) le_rfl
  rw [show ℓ * p + i.val + 1 = ℓ * p + (i.val + 1) by omega, hinc]

/-- The final iterate of cycle `ℓ + 1` equals `dykstraCycleEnd Ω x₀ (ℓ + 1)`. -/
theorem dykstraIterate_last_eq_dykstraCycleEnd {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (ℓ : ℕ) :
    dykstraIterate Ω x₀ ℓ ⟨p - 1, Nat.sub_lt (NeZero.pos p) Nat.one_pos⟩ =
      dykstraCycleEnd Ω x₀ (ℓ + 1) := by
  rw [dykstraIterate_def, dykstraCycleEnd_def]
  congr 1
  have hp : 1 ≤ p := NeZero.pos p
  calc ℓ * p + (p - 1) + 1 = ℓ * p + p := by omega
    _ = (ℓ + 1) * p := by ring

/-- Increment update for the first constraint in cycle `ℓ + 1`. -/
theorem dykstraIncrement_succ_zero_eq {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H) (ℓ : ℕ) :
    dykstraIncrement Ω x₀ (ℓ + 1) ⟨0, NeZero.pos p⟩ =
      dykstraIterate Ω x₀ ℓ ⟨0, NeZero.pos p⟩ -
        (dykstraCycleEnd Ω x₀ ℓ - dykstraIncrement Ω x₀ ℓ ⟨0, NeZero.pos p⟩) := by
  simpa [dykstraIterate_def, dykstraCycleEnd_def] using
    dykstraIncrement_succ_eq_step Ω x₀ ℓ ⟨0, NeZero.pos p⟩

/-- Increment update for constraint `i + 1` in cycle `ℓ + 1`. -/
theorem dykstraIncrement_succ_succ_eq {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (ℓ : ℕ) (i : Fin p) (hi : i.val + 1 < p) :
    dykstraIncrement Ω x₀ (ℓ + 1) ⟨i.val + 1, hi⟩ =
      dykstraIterate Ω x₀ ℓ ⟨i.val + 1, hi⟩ -
        (dykstraIterate Ω x₀ ℓ i - dykstraIncrement Ω x₀ ℓ ⟨i.val + 1, hi⟩) := by
  simpa [dykstraIterate_def, add_assoc] using
    dykstraIncrement_succ_eq_step Ω x₀ ℓ ⟨i.val + 1, hi⟩

/-- Every cyclic iterate `dykstraIterate Ω x₀ ℓ i` belongs to `Ω i` whenever each `Ω j` is
nonempty, closed, and convex. -/
theorem dykstraIterate_mem {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j)) (x₀ : H) (ℓ : ℕ) (i : Fin p) :
    dykstraIterate Ω x₀ ℓ i ∈ Ω i := by
  have hfin : (⟨(ℓ * p + i.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩ : Fin p) = i := by
    apply Fin.ext
    change (ℓ * p + i.val) % p = i.val
    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt i.isLt]
  rw [dykstraIterate_def, dykstraPoint_succ, hfin]
  exact metricProj_mem (hΩ i).1 (hΩ i).2.1 (hΩ i).2.2 _

/-- The Birgin–Raydan stopping residual equals the sum of squared step norms across cycle
`ℓ + 1`. -/
theorem dykstraStoppingResidual_eq_sum_step_sq {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (ℓ : ℕ) :
    dykstraStoppingResidual Ω x₀ ℓ =
      ∑ i : Fin p,
        ‖dykstraPoint Ω x₀ (ℓ * p + i.val + 1) - dykstraPoint Ω x₀ (ℓ * p + i.val)‖ ^ 2 := by
  rw [dykstraStoppingResidual_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [dykstraIncrement_succ_eq_step Ω x₀ ℓ i]
  have hsub : dykstraIncrement Ω x₀ ℓ i -
      (dykstraPoint Ω x₀ (ℓ * p + i.val + 1) -
        (dykstraPoint Ω x₀ (ℓ * p + i.val) - dykstraIncrement Ω x₀ ℓ i)) =
      -(dykstraPoint Ω x₀ (ℓ * p + i.val + 1) - dykstraPoint Ω x₀ (ℓ * p + i.val)) := by abel
  rw [hsub, norm_neg]

end CycleRecurrence

/-! ### Telescoping invariant, Lyapunov energy, and Boyle–Dykstra strong convergence -/

section Convergence

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Telescoping invariant: the displacement `dykstraPoint Ω x₀ n - x₀` equals the sum of the
current increments `∑ j, dykstraIncrements Ω x₀ n j`. -/
theorem dykstraPoint_sub_eq_sum_increments {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (n : ℕ) :
    dykstraPoint Ω x₀ n - x₀ = ∑ j : Fin p, dykstraIncrements Ω x₀ n j := by
  induction n with
  | zero => simp
  | succ n ih =>
    let i : Fin p := ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩
    have hsum : ∑ j : Fin p, dykstraIncrements Ω x₀ (n + 1) j =
        (∑ j : Fin p, dykstraIncrements Ω x₀ n j) +
          (dykstraPoint Ω x₀ (n + 1) - dykstraPoint Ω x₀ n) := by
      rw [dykstraIncrements_succ]
      have hupd := Finset.sum_update_of_mem (Finset.mem_univ i)
        (dykstraIncrements Ω x₀ n)
        (dykstraPoint Ω x₀ (n + 1) - (dykstraPoint Ω x₀ n - dykstraIncrements Ω x₀ n i))
      have hadd := Finset.add_sum_erase Finset.univ (dykstraIncrements Ω x₀ n) (Finset.mem_univ i)
      rw [hupd, Finset.sdiff_singleton_eq_erase, ← hadd]
      abel
    rw [hsum, ← ih]
    abel

private def lastUpdate (p n : ℕ) (j : Fin p) : ℕ :=
  if j.val < n then ((n - 1 - j.val) / p) * p + j.val + 1 else 0

private lemma lastUpdate_zero (p : ℕ) (j : Fin p) : lastUpdate p 0 j = 0 := by
  simp [lastUpdate]

private lemma lastUpdate_le {p : ℕ} (n : ℕ) (j : Fin p) :
    lastUpdate p n j ≤ n := by
  unfold lastUpdate
  split_ifs with h
  · have hmul : ((n - 1 - j.val) / p) * p ≤ n - 1 - j.val := Nat.div_mul_le_self _ _
    omega
  · exact Nat.zero_le n

private lemma sub_lastUpdate_lt {p : ℕ} [NeZero p] {n : ℕ} {j : Fin p} (h : j.val < n) :
    n - lastUpdate p n j < p := by
  unfold lastUpdate
  rw [ite_eq_left h]
  have hdiv : (n - 1 - j.val) % p + p * ((n - 1 - j.val) / p) = n - 1 - j.val :=
    Nat.mod_add_div (n - 1 - j.val) p
  have hmod : (n - 1 - j.val) % p < p := Nat.mod_lt _ (NeZero.pos p)
  have hcomm : ((n - 1 - j.val) / p) * p = p * ((n - 1 - j.val) / p) := Nat.mul_comm _ _
  omega

private lemma lastUpdate_succ_self {p : ℕ} [NeZero p] (n : ℕ) :
    lastUpdate p (n + 1) ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩ = n + 1 := by
  unfold lastUpdate
  have hlt : n % p < n + 1 := Nat.lt_succ_of_le (Nat.mod_le n p)
  change (if n % p < n + 1 then ((n + 1 - 1 - n % p) / p) * p + n % p + 1 else 0) = n + 1
  rw [ite_eq_left hlt]
  have hsub : n + 1 - 1 - n % p = p * (n / p) := by
    have := Nat.mod_add_div n p
    omega
  rw [hsub, Nat.mul_div_right _ (NeZero.pos p)]
  have := Nat.div_add_mod n p
  have hcomm : (n / p) * p = p * (n / p) := Nat.mul_comm _ _
  omega

private lemma lastUpdate_succ_of_ne {p : ℕ} [NeZero p] (n : ℕ) {j : Fin p}
    (hne : j ≠ ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩) :
    lastUpdate p (n + 1) j = lastUpdate p n j := by
  have hval_ne : j.val ≠ n % p := fun h ↦ hne (Fin.ext h)
  unfold lastUpdate
  by_cases h : j.val < n
  · rw [ite_eq_left (Nat.lt_succ_of_lt h), ite_eq_left h]
    have hndvd : ¬ p ∣ (n - j.val) := by
      intro hdvd
      rcases hdvd with ⟨q, hq⟩
      have hn : n = p * q + j.val := by omega
      have hmod : n % p = j.val := by
        rw [hn, Nat.mul_add_mod, Nat.mod_eq_of_lt j.isLt]
      exact hval_ne hmod.symm
    set a := n - 1 - j.val
    have ha1 : n + 1 - 1 - j.val = a + 1 := by omega
    have hmod_ne : (a + 1) % p ≠ 0 := by
      rw [← ha1, Nat.add_sub_cancel]
      exact fun hz ↦ hndvd (Nat.dvd_of_mod_eq_zero hz)
    have hmod_lt : a % p + 1 < p := by
      have hltp : a % p < p := Nat.mod_lt a (NeZero.pos p)
      by_contra hge
      have heq : a % p + 1 = p := by omega
      have hdiv := Nat.div_add_mod a p
      have : a + 1 = p * (a / p + 1) := by linarith
      rw [this, Nat.mul_mod_right] at hmod_ne
      exact hmod_ne rfl
    have hdiv_eq : (a + 1) / p = a / p := by
      have h1 := Nat.div_add_mod a p
      have h2 : a + 1 = p * (a / p) + (a % p + 1) := by omega
      rw [h2, Nat.mul_add_div (NeZero.pos p), Nat.div_eq_of_lt hmod_lt, add_zero]
    rw [ha1, hdiv_eq]
  · have hgt : ¬ j.val < n + 1 := by
      intro hlt
      have heq : j.val = n := by omega
      have hmod : n % p = n := Nat.mod_eq_of_lt (heq ▸ j.isLt)
      exact hval_ne (heq.trans hmod.symm)
    rw [ite_eq_right hgt, ite_eq_right h]

private lemma dykstraPoint_lastUpdate_mem {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j)) (x₀ : H) :
    ∀ n (j : Fin p), j.val < n → dykstraPoint Ω x₀ (lastUpdate p n j) ∈ Ω j
  | 0, _, h => by omega
  | n + 1, j, h => by
    let i : Fin p := ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩
    by_cases hij : j = i
    · subst hij
      rw [lastUpdate_succ_self, dykstraPoint_succ]
      exact metricProj_mem (hΩ i).1 (hΩ i).2.1 (hΩ i).2.2 _
    · have hlt : j.val < n := by
        by_contra hge
        have heq : j.val = n := by omega
        have hmod : n % p = n := Nat.mod_eq_of_lt (heq ▸ j.isLt)
        exact hij (Fin.ext (heq.trans hmod.symm))
      rw [lastUpdate_succ_of_ne n hij]
      exact dykstraPoint_lastUpdate_mem hΩ x₀ n j hlt

private lemma inner_dykstraIncrements_lastUpdate_le_zero {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j)) (x₀ : H) :
    ∀ n (j : Fin p) {y : H}, y ∈ Ω j →
      ⟪dykstraIncrements Ω x₀ n j, dykstraPoint Ω x₀ (lastUpdate p n j) - y⟫_ℝ ≤ 0
  | 0, j, _, _ => by simp
  | n + 1, j, y, hy => by
    let i : Fin p := ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩
    by_cases hij : j = i
    · subst hij
      rw [lastUpdate_succ_self, dykstraIncrements_succ, Function.update_self]
      set v := dykstraPoint Ω x₀ n - dykstraIncrements Ω x₀ n i
      have hvi := inner_sub_metricProj_le_zero (hΩ i).1 (hΩ i).2.1 (hΩ i).2.2 v hy
      have hx : dykstraPoint Ω x₀ (n + 1) = metricProj (Ω i) v := rfl
      rw [hx]
      have hrew : ⟪metricProj (Ω i) v - v, metricProj (Ω i) v - y⟫_ℝ =
          ⟪v - metricProj (Ω i) v, y - metricProj (Ω i) v⟫_ℝ := by
        rw [← inner_neg_neg, neg_sub, neg_sub]
      rw [hrew]
      exact hvi
    · rw [dykstraIncrements_succ, Function.update_of_ne hij, lastUpdate_succ_of_ne n hij]
      exact inner_dykstraIncrements_lastUpdate_le_zero hΩ x₀ n j hy

private noncomputable def dykstraEnergy {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ z : H)
    (n : ℕ) : ℝ :=
  ‖dykstraPoint Ω x₀ n - z‖ ^ 2 -
    2 * ∑ j : Fin p, ⟪dykstraIncrements Ω x₀ n j, dykstraPoint Ω x₀ (lastUpdate p n j) - z⟫_ℝ

private lemma dykstraEnergy_zero {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ z : H) :
    dykstraEnergy Ω x₀ z 0 = ‖x₀ - z‖ ^ 2 := by
  simp [dykstraEnergy]

private lemma norm_sub_sq_le_dykstraEnergy {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j)) (x₀ : H)
    {z : H} (hz : z ∈ ⋂ i, Ω i) (n : ℕ) :
    ‖dykstraPoint Ω x₀ n - z‖ ^ 2 ≤ dykstraEnergy Ω x₀ z n := by
  unfold dykstraEnergy
  have hsum : ∑ j : Fin p,
      ⟪dykstraIncrements Ω x₀ n j, dykstraPoint Ω x₀ (lastUpdate p n j) - z⟫_ℝ ≤ 0 :=
    Finset.sum_nonpos fun j _ ↦
      inner_dykstraIncrements_lastUpdate_le_zero hΩ x₀ n j (Set.mem_iInter.mp hz j)
  linarith

private lemma dykstraEnergy_succ_le {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j)) (x₀ z : H) (n : ℕ) :
    dykstraEnergy Ω x₀ z (n + 1) ≤
      dykstraEnergy Ω x₀ z n - ‖dykstraPoint Ω x₀ (n + 1) - dykstraPoint Ω x₀ n‖ ^ 2 := by
  let i : Fin p := ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩
  set x₁ := dykstraPoint Ω x₀ (n + 1)
  set x₀' := dykstraPoint Ω x₀ n
  set I₁ := dykstraIncrements Ω x₀ (n + 1)
  set I₀ := dykstraIncrements Ω x₀ n
  have hsum_diff :
      (∑ j : Fin p, ⟪I₁ j, dykstraPoint Ω x₀ (lastUpdate p (n + 1) j) - z⟫_ℝ) -
        (∑ j : Fin p, ⟪I₀ j, dykstraPoint Ω x₀ (lastUpdate p n j) - z⟫_ℝ) =
      ⟪I₁ i, x₁ - z⟫_ℝ - ⟪I₀ i, dykstraPoint Ω x₀ (lastUpdate p n i) - z⟫_ℝ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_eq_single i]
    · rw [lastUpdate_succ_self]
    · intro j _ hji
      have hI : I₁ j = I₀ j := by
        dsimp only [I₁, I₀]
        rw [dykstraIncrements_succ, Function.update_of_ne hji]
      rw [hI, lastUpdate_succ_of_ne n hji, sub_self]
    · intro h; exact absurd (Finset.mem_univ i) h
  have hstep_inc : x₁ - x₀' = I₁ i - I₀ i := by
    have hupd : I₁ i = x₁ - (x₀' - I₀ i) := by
      dsimp only [I₁, I₀, x₁, x₀']
      rw [dykstraIncrements_succ, Function.update_self]
    rw [hupd]
    abel
  have hnorm_diff : ‖x₁ - z‖ ^ 2 - ‖x₀' - z‖ ^ 2 =
      -‖x₁ - x₀'‖ ^ 2 + 2 * ⟪x₁ - x₀', x₁ - z⟫_ℝ := by
    have hsplit : x₀' - z = (x₁ - z) - (x₁ - x₀') := by abel
    have hsq := norm_sub_sq_real (x₁ - z) (x₁ - x₀')
    rw [← hsplit, real_inner_comm (x₁ - x₀') (x₁ - z)] at hsq
    linarith
  have hinner_id : ⟪x₁ - x₀', x₁ - z⟫_ℝ -
      (⟪I₁ i, x₁ - z⟫_ℝ - ⟪I₀ i, dykstraPoint Ω x₀ (lastUpdate p n i) - z⟫_ℝ) =
      ⟪I₀ i, dykstraPoint Ω x₀ (lastUpdate p n i) - x₁⟫_ℝ := by
    rw [hstep_inc, inner_sub_left]
    have hsub : dykstraPoint Ω x₀ (lastUpdate p n i) - x₁ =
        (dykstraPoint Ω x₀ (lastUpdate p n i) - z) - (x₁ - z) := by abel
    have hr := inner_sub_right (𝕜 := ℝ) (I₀ i) (dykstraPoint Ω x₀ (lastUpdate p n i) - z) (x₁ - z)
    rw [hsub, hr]
    ring
  have hEdiff : dykstraEnergy Ω x₀ z (n + 1) - dykstraEnergy Ω x₀ z n =
      -‖x₁ - x₀'‖ ^ 2 + 2 * ⟪I₀ i, dykstraPoint Ω x₀ (lastUpdate p n i) - x₁⟫_ℝ := by
    have h1 : dykstraEnergy Ω x₀ z (n + 1) - dykstraEnergy Ω x₀ z n =
        (‖x₁ - z‖ ^ 2 - ‖x₀' - z‖ ^ 2) -
          2 * ((∑ j : Fin p, ⟪I₁ j, dykstraPoint Ω x₀ (lastUpdate p (n + 1) j) - z⟫_ℝ) -
            (∑ j : Fin p, ⟪I₀ j, dykstraPoint Ω x₀ (lastUpdate p n j) - z⟫_ℝ)) := by
      unfold dykstraEnergy; ring
    rw [h1, hnorm_diff, hsum_diff]
    linarith [hinner_id]
  have hx₁_mem : x₁ ∈ Ω i := by
    dsimp only [x₁]; rw [dykstraPoint_succ]
    exact metricProj_mem (hΩ i).1 (hΩ i).2.1 (hΩ i).2.2 _
  have hvi : ⟪I₀ i, dykstraPoint Ω x₀ (lastUpdate p n i) - x₁⟫_ℝ ≤ 0 :=
    inner_dykstraIncrements_lastUpdate_le_zero hΩ x₀ n i hx₁_mem
  linarith

private lemma dykstraEnergy_antitone {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j)) (x₀ z : H) :
    Antitone (dykstraEnergy Ω x₀ z) :=
  antitone_nat_of_succ_le fun n ↦ by
    have h := dykstraEnergy_succ_le hΩ x₀ z n
    nlinarith [sq_nonneg ‖dykstraPoint Ω x₀ (n + 1) - dykstraPoint Ω x₀ n‖]

private lemma sum_range_norm_dykstraPoint_sub_sq_le {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j)) (x₀ : H)
    {z : H} (hz : z ∈ ⋂ i, Ω i) (N : ℕ) :
    ∑ n ∈ Finset.range N, ‖dykstraPoint Ω x₀ (n + 1) - dykstraPoint Ω x₀ n‖ ^ 2 ≤ ‖x₀ - z‖ ^ 2 := by
  have htele : ∑ n ∈ Finset.range N, ‖dykstraPoint Ω x₀ (n + 1) - dykstraPoint Ω x₀ n‖ ^ 2 ≤
      dykstraEnergy Ω x₀ z 0 - dykstraEnergy Ω x₀ z N := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ]
      linarith [dykstraEnergy_succ_le hΩ x₀ z N]
  have hnn : 0 ≤ dykstraEnergy Ω x₀ z N :=
    le_trans (sq_nonneg _) (norm_sub_sq_le_dykstraEnergy hΩ x₀ hz N)
  rw [dykstraEnergy_zero] at htele
  linarith

/-- Square-summability of consecutive step norms in Dykstra's algorithm when `⋂ i, Ω i` is
nonempty. -/
theorem summable_norm_dykstraPoint_succ_sub_sq {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j))
    (hinter : (⋂ i, Ω i).Nonempty) (x₀ : H) :
    Summable (fun n ↦ ‖dykstraPoint Ω x₀ (n + 1) - dykstraPoint Ω x₀ n‖ ^ 2) := by
  obtain ⟨z, hz⟩ := hinter
  exact summable_of_sum_range_le (fun _ ↦ sq_nonneg _)
    (sum_range_norm_dykstraPoint_sub_sq_le hΩ x₀ hz)

/-- Quantitative energy bound: for every `z ∈ ⋂ i, Ω i`, the sum of all squared step norms is at
most `‖x₀ - z‖ ^ 2`. -/
theorem tsum_norm_dykstraPoint_succ_sub_sq_le {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j))
    (x₀ : H) {z : H} (hz : z ∈ ⋂ i, Ω i) :
    ∑' n, ‖dykstraPoint Ω x₀ (n + 1) - dykstraPoint Ω x₀ n‖ ^ 2 ≤ ‖x₀ - z‖ ^ 2 :=
  (summable_norm_dykstraPoint_succ_sub_sq hΩ ⟨z, hz⟩ x₀).tsum_le_of_sum_range_le
    (sum_range_norm_dykstraPoint_sub_sq_le hΩ x₀ hz)

/-- The Birgin–Raydan cycle stopping residual converges to `0` when `⋂ i, Ω i` is nonempty. -/
theorem tendsto_dykstraStoppingResidual_zero {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j))
    (hinter : (⋂ i, Ω i).Nonempty) (x₀ : H) :
    Tendsto (dykstraStoppingResidual Ω x₀) atTop (𝓝 0) := by
  have hsum := summable_norm_dykstraPoint_succ_sub_sq hΩ hinter x₀
  have hzero : Tendsto (fun n ↦ ‖dykstraPoint Ω x₀ (n + 1) - dykstraPoint Ω x₀ n‖ ^ 2)
      atTop (𝓝 0) := hsum.tendsto_atTop_zero
  have heq : dykstraStoppingResidual Ω x₀ =
      fun ℓ ↦ ∑ i : Fin p,
        ‖dykstraPoint Ω x₀ (ℓ * p + i.val + 1) - dykstraPoint Ω x₀ (ℓ * p + i.val)‖ ^ 2 :=
    funext (dykstraStoppingResidual_eq_sum_step_sq Ω x₀)
  rw [heq]
  have hterm : ∀ i : Fin p,
      Tendsto (fun ℓ ↦
        ‖dykstraPoint Ω x₀ (ℓ * p + i.val + 1) - dykstraPoint Ω x₀ (ℓ * p + i.val)‖ ^ 2)
        atTop (𝓝 0) := fun i ↦ by
    have hidx : Tendsto (fun ℓ : ℕ ↦ ℓ * p + i.val) atTop atTop := by
      refine tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun ℓ hℓ ↦ ?_⟩
      have hp : 1 ≤ p := NeZero.pos p
      nlinarith
    exact hzero.comp hidx
  suffices ∀ s : Finset (Fin p),
      Tendsto (fun ℓ ↦ ∑ i ∈ s,
        ‖dykstraPoint Ω x₀ (ℓ * p + i.val + 1) - dykstraPoint Ω x₀ (ℓ * p + i.val)‖ ^ 2)
        atTop (𝓝 0) from this Finset.univ
  intro s
  classical
  refine Finset.induction_on s (by simp) fun a t hat ih ↦ ?_
  simpa [Finset.sum_insert hat] using (hterm a).add ih

/-- Boyle–Dykstra real-sequence lemma: if `s_n ≥ 0` and `∑ s_n^2 < ∞`, then
`lim inf (S_m · s_m) = 0` where `S_m = ∑_{k < m} s_k`. -/
private lemma exists_ge_sum_range_mul_lt {s : ℕ → ℝ} (hs : ∀ n, 0 ≤ s n)
    (hsum : Summable (fun n ↦ s n ^ 2)) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ m ≥ N, (∑ k ∈ Finset.range m, s k) * s m < ε := by
  by_contra hcontra
  push Not at hcontra
  let S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range m, s k
  have hS_pos : ∀ m ≥ N, 0 < S m := fun m hm ↦ by
    by_contra hle
    push Not at hle
    have hS0 : S m = 0 := le_antisymm hle (Finset.sum_nonneg fun _ _ ↦ hs _)
    have := hcontra m hm
    change ε ≤ S m * s m at this
    rw [hS0, zero_mul] at this
    linarith
  have hstep : ∀ m ≥ N, Real.log (S (m + 1)) - Real.log (S m) ≤ s m ^ 2 / ε := fun m hm ↦ by
    have hSm : 0 < S m := hS_pos m hm
    have hSm1 : 0 < S (m + 1) := hS_pos (m + 1) (Nat.le_succ_of_le hm)
    have hS_succ : S (m + 1) = S m + s m := Finset.sum_range_succ s m
    have hdiv : S (m + 1) / S m = 1 + s m / S m := by
      rw [hS_succ, add_div, div_self hSm.ne']
    have hlog : Real.log (S (m + 1)) - Real.log (S m) ≤ s m / S m := by
      have hpos : 0 < S (m + 1) / S m := div_pos hSm1 hSm
      have hle := Real.log_le_sub_one_of_pos hpos
      rw [← Real.log_div hSm1.ne' hSm.ne']
      linarith
    have hmul_ge : ε ≤ S m * s m := hcontra m hm
    have hsm_pos : 0 < s m := by
      by_contra hle
      push Not at hle
      have hsm0 : s m = 0 := le_antisymm hle (hs m)
      rw [hsm0, mul_zero] at hmul_ge
      linarith
    have hrat : s m / S m ≤ s m ^ 2 / ε := by
      rw [div_le_div_iff₀ hSm hε]
      nlinarith
    exact hlog.trans hrat
  set B : ℝ := Real.log (S N) + (∑' n, s n ^ 2) / ε
  have hlog_bdd : ∀ m ≥ N, Real.log (S m) ≤ B := fun m hm ↦ by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    have htele : ∀ t : ℕ, Real.log (S (N + t)) - Real.log (S N) =
        ∑ j ∈ Finset.range t, (Real.log (S (N + j + 1)) - Real.log (S (N + j))) := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Finset.sum_range_succ, ← ih, show N + (t + 1) = N + t + 1 by omega]
        ring
    have hle1 : Real.log (S (N + k)) - Real.log (S N) ≤
        ∑ j ∈ Finset.range k, s (N + j) ^ 2 / ε := by
      rw [htele k]
      exact Finset.sum_le_sum fun j _ ↦ hstep (N + j) (Nat.le_add_right N j)
    have hle2 : ∑ j ∈ Finset.range k, s (N + j) ^ 2 ≤ ∑' n, s n ^ 2 := by
      have hsub : ∑ j ∈ Finset.range k, s (N + j) ^ 2 ≤
          ∑ n ∈ Finset.range (N + k), s n ^ 2 := by
        rw [Finset.sum_range_add]
        linarith [Finset.sum_nonneg (s := Finset.range N) fun n _ ↦ sq_nonneg (s n)]
      exact hsub.trans (hsum.sum_le_tsum (Finset.range (N + k)) fun _ _ ↦ sq_nonneg _)
    have hle3 : ∑ j ∈ Finset.range k, s (N + j) ^ 2 / ε ≤ (∑' n, s n ^ 2) / ε := by
      rw [← Finset.sum_div]
      exact div_le_div_of_nonneg_right hle2 hε.le
    dsimp only [B]
    linarith
  have hS_bdd : ∀ m ≥ N, S m ≤ Real.exp B := fun m hm ↦ by
    rw [← Real.exp_log (hS_pos m hm)]
    exact Real.exp_le_exp.mpr (hlog_bdd m hm)
  have hs_zero : Tendsto s atTop (𝓝 0) := by
    have hsq := hsum.tendsto_atTop_zero
    have hsqrt : Tendsto (fun n ↦ Real.sqrt (s n ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (hs n)
  have hprod : Tendsto (fun m ↦ Real.exp B * s m) atTop (𝓝 0) := by
    simpa using hs_zero.const_mul (Real.exp B)
  have hev := (tendsto_order.mp hprod).2 ε hε
  rw [Filter.eventually_atTop] at hev
  obtain ⟨M, hM⟩ := hev
  let m := max N M
  have hmN : N ≤ m := le_max_left N M
  have hmM : M ≤ m := le_max_right N M
  have h1 : ε ≤ S m * s m := hcontra m hmN
  have h2 : S m * s m ≤ Real.exp B * s m := mul_le_mul_of_nonneg_right (hS_bdd m hmN) (hs m)
  linarith [hM m hmM]

private lemma norm_dykstraIncrements_le_sum_range {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    (n : ℕ) (j : Fin p) :
    ‖dykstraIncrements Ω x₀ n j‖ ≤
      ∑ k ∈ Finset.range n, ‖dykstraPoint Ω x₀ (k + 1) - dykstraPoint Ω x₀ k‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, dykstraIncrements_succ]
    let i : Fin p := ⟨n % p, Nat.mod_lt n (NeZero.pos p)⟩
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have hrew : dykstraPoint Ω x₀ (n + 1) -
          (dykstraPoint Ω x₀ n - dykstraIncrements Ω x₀ n i) =
          dykstraIncrements Ω x₀ n i + (dykstraPoint Ω x₀ (n + 1) - dykstraPoint Ω x₀ n) := by
        abel
      rw [hrew]
      exact (norm_add_le _ _).trans (add_le_add_left ih _)
    · rw [Function.update_of_ne hji]
      exact ih.trans (le_add_of_nonneg_right (norm_nonneg _))

private lemma norm_dykstraPoint_sub_le_sum_Ico {p : ℕ} [NeZero p] (Ω : Fin p → Set H) (x₀ : H)
    {a b : ℕ} (hab : a ≤ b) :
    ‖dykstraPoint Ω x₀ b - dykstraPoint Ω x₀ a‖ ≤
      ∑ k ∈ Finset.Ico a b, ‖dykstraPoint Ω x₀ (k + 1) - dykstraPoint Ω x₀ k‖ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction d with
  | zero => simp
  | succ d ih =>
    have hsplit : dykstraPoint Ω x₀ (a + (d + 1)) - dykstraPoint Ω x₀ a =
        (dykstraPoint Ω x₀ (a + d + 1) - dykstraPoint Ω x₀ (a + d)) +
          (dykstraPoint Ω x₀ (a + d) - dykstraPoint Ω x₀ a) := by
      rw [show a + (d + 1) = a + d + 1 by omega]; abel
    have hIco : Finset.Ico a (a + (d + 1)) = insert (a + d) (Finset.Ico a (a + d)) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    have hnotmem : a + d ∉ Finset.Ico a (a + d) := by simp
    rw [hsplit, hIco, Finset.sum_insert hnotmem]
    exact (norm_add_le _ _).trans (add_le_add_right (ih (Nat.le_add_right a d)) _)

/-- Weak sequential compactness of norm-bounded sequences in any complete real inner product space
(with no separability or finite-dimensionality assumption). -/
private lemma exists_subseq_weak_tendsto_hilbert {u : ℕ → H} {R : ℝ} (hbd : ∀ n, ‖u n‖ ≤ R) :
    ∃ (w : H) (τ : ℕ → ℕ), StrictMono τ ∧
      ∀ v : H, Tendsto (fun k ↦ ⟪v, u (τ k)⟫_ℝ) atTop (𝓝 ⟪v, w⟫_ℝ) := by
  have hRefl : Function.Surjective (NormedSpace.inclusionInDoubleDual ℝ H) := by
    intro Φ
    let e : H →L[ℝ] StrongDual ℝ H :=
      (InnerProductSpace.toDual ℝ H).toContinuousLinearEquiv.toContinuousLinearMap
    let x : H := (InnerProductSpace.toDual ℝ H).symm (Φ.comp e)
    refine ⟨x, ?_⟩
    ext f
    let y : H := (InnerProductSpace.toDual ℝ H).symm f
    have hy : (InnerProductSpace.toDual ℝ H) y = f :=
      (InnerProductSpace.toDual ℝ H).apply_symm_apply f
    change f x = Φ f
    rw [← hy]
    change ⟪y, x⟫_ℝ = Φ (e y)
    rw [real_inner_comm]
    have hx : (InnerProductSpace.toDual ℝ H) x = Φ.comp e :=
      (InnerProductSpace.toDual ℝ H).apply_symm_apply (Φ.comp e)
    exact DFunLike.congr_fun hx y
  have hComp : IsCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
    TauCeti.isCompact_toWeakSpace_closedBall hRefl 0 R
  have hSeq : IsSeqCompact (toWeakSpace ℝ H '' Metric.closedBall (0 : H) R) :=
    TauCeti.isSeqCompact_toWeakSpace_of_isCompact hComp
  obtain ⟨w₀, _, τ, hτ_mono, hτ_lim⟩ :=
    hSeq (x := fun n ↦ toWeakSpace ℝ H (u n)) fun n ↦
      Set.mem_image_of_mem _ (by simpa [Metric.mem_closedBall, dist_zero_right] using hbd n)
  let w : H := (toWeakSpace ℝ H).symm w₀
  refine ⟨w, τ, hτ_mono, fun v ↦ ?_⟩
  let f : StrongDual ℝ H := InnerProductSpace.toDual ℝ H v
  have hev := ((WeakBilin.eval_continuous (topDualPairing ℝ H).flip f).tendsto w₀).comp hτ_lim
  exact hev

/-- **Boyle–Dykstra Strong Convergence Theorem (1986)**: if `Ω : Fin p → Set H` is a finite family
of closed convex sets in a complete real inner product space `H` with nonempty intersection
`⋂ i, Ω i`, then for every starting point `x₀ : H`, the linearized Dykstra sequence
`dykstraPoint Ω x₀ n` converges strongly in norm to `metricProj (⋂ i, Ω i) x₀`. -/
theorem tendsto_dykstraPoint_metricProj_iInter {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j))
    (hinter : (⋂ i, Ω i).Nonempty) (x₀ : H) :
    Tendsto (dykstraPoint Ω x₀) atTop (𝓝 (metricProj (⋂ i, Ω i) x₀)) := by
  have hclosed_inter : IsClosed (⋂ i, Ω i) := isClosed_iInter fun i ↦ (hΩ i).2.1
  have hconv_inter : Convex ℝ (⋂ i, Ω i) := convex_iInter fun i ↦ (hΩ i).2.2
  set xStar : H := metricProj (⋂ i, Ω i) x₀
  have hxStar_mem : xStar ∈ ⋂ i, Ω i := metricProj_mem hinter hclosed_inter hconv_inter x₀
  -- Step 1: Square-summability of step norms and windowed sums
  let d : ℕ → ℝ := fun n ↦ ‖dykstraPoint Ω x₀ (n + 1) - dykstraPoint Ω x₀ n‖
  have hd_nn : ∀ n, 0 ≤ d n := fun _ ↦ norm_nonneg _
  have hd_sum : Summable (fun n ↦ d n ^ 2) :=
    summable_norm_dykstraPoint_succ_sub_sq hΩ hinter x₀
  let s : ℕ → ℝ := fun m ↦ ∑ r : Fin p, d (m + r.val)
  have hs_nn : ∀ m, 0 ≤ s m := fun _ ↦ Finset.sum_nonneg fun _ _ ↦ hd_nn _
  have hs_sum : Summable (fun m ↦ s m ^ 2) := by
    have hdom : Summable (fun m ↦ (p : ℝ) * ∑ r : Fin p, d (m + r.val) ^ 2) := by
      refine Summable.mul_left (p : ℝ) (summable_sum fun r _ ↦ ?_)
      exact hd_sum.comp_injective (add_left_injective r.val)
    refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun m ↦ ?_) hdom
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
      (f := fun _ : Fin p ↦ (1 : ℝ)) (g := fun r : Fin p ↦ d (m + r.val))
    simpa [s] using hcs
  have hs_zero : Tendsto s atTop (𝓝 0) := by
    have hsq := hs_sum.tendsto_atTop_zero
    have hsqrt : Tendsto (fun m ↦ Real.sqrt (s m ^ 2)) atTop (𝓝 (Real.sqrt 0)) :=
      (Real.continuous_sqrt.tendsto 0).comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun m ↦ Real.sqrt_sq (hs_nn m)
  -- Step 2: Construct strictly increasing φ with S(φ k) * s(φ k) → 0
  let S : ℕ → ℝ := fun m ↦ ∑ k ∈ Finset.range m, s k
  let nextIdx : ℕ → ℕ → ℕ := fun k N ↦
    (exists_ge_sum_range_mul_lt hs_nn hs_sum
      (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)) N).choose
  have hnext_spec : ∀ k N, N ≤ nextIdx k N ∧ S (nextIdx k N) * s (nextIdx k N) < 1 / (k + 1 : ℝ) :=
    fun k N ↦ (exists_ge_sum_range_mul_lt hs_nn hs_sum
      (by positivity : (0 : ℝ) < 1 / (k + 1 : ℝ)) N).choose_spec
  let φ : ℕ → ℕ := Nat.rec (nextIdx 0 0) (fun k prev ↦ nextIdx (k + 1) (prev + 1))
  have hφ_mono : StrictMono φ :=
    strictMono_nat_of_lt_succ fun k ↦ Nat.lt_of_succ_le (hnext_spec (k + 1) (φ k + 1)).1
  have hφ_prod : Tendsto (fun k ↦ S (φ k) * s (φ k)) atTop (𝓝 0) := by
    refine squeeze_zero (fun k ↦ mul_nonneg (Finset.sum_nonneg fun _ _ ↦ hs_nn _) (hs_nn _))
      (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    cases k with
    | zero => exact (hnext_spec 0 0).2.le
    | succ k => exact (hnext_spec (k + 1) (φ k + 1)).2.le
  -- Step 3: Bounds along n_k = φ k + p
  have hd_le_s : ∀ k, d k ≤ s k := fun k ↦ by
    have h0 : (⟨0, NeZero.pos p⟩ : Fin p) ∈ Finset.univ := Finset.mem_univ _
    simpa [s] using Finset.single_le_sum (f := fun r : Fin p ↦ d (k + r.val))
      (fun _ _ ↦ hd_nn _) h0
  have hinc_bd : ∀ m (j : Fin p), ‖dykstraIncrements Ω x₀ (m + p) j‖ ≤ S m + s m := fun m j ↦ by
    calc ‖dykstraIncrements Ω x₀ (m + p) j‖
        ≤ ∑ k ∈ Finset.range (m + p), d k := norm_dykstraIncrements_le_sum_range Ω x₀ (m + p) j
      _ = (∑ k ∈ Finset.range m, d k) + ∑ r ∈ Finset.range p, d (m + r) :=
          Finset.sum_range_add d m p
      _ ≤ (∑ k ∈ Finset.range m, s k) + ∑ r : Fin p, d (m + r.val) := by
          rw [Fin.sum_univ_eq_sum_range (fun r ↦ d (m + r))]
          exact add_le_add_left (Finset.sum_le_sum fun k _ ↦ hd_le_s k) _
      _ = S m + s m := rfl
  have hlag_bd : ∀ m (j : Fin p),
      ‖dykstraPoint Ω x₀ (m + p) - dykstraPoint Ω x₀ (lastUpdate p (m + p) j)‖ ≤ s m := fun m j ↦ by
    have hj_lt : j.val < m + p := Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left p m)
    have hle : lastUpdate p (m + p) j ≤ m + p := lastUpdate_le (m + p) j
    have hlt : (m + p) - lastUpdate p (m + p) j < p := sub_lastUpdate_lt hj_lt
    have hm_le : m ≤ lastUpdate p (m + p) j := by omega
    calc ‖dykstraPoint Ω x₀ (m + p) - dykstraPoint Ω x₀ (lastUpdate p (m + p) j)‖
        ≤ ∑ k ∈ Finset.Ico (lastUpdate p (m + p) j) (m + p), d k :=
          norm_dykstraPoint_sub_le_sum_Ico Ω x₀ hle
      _ ≤ ∑ k ∈ Finset.Ico m (m + p), d k :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ico_subset_Ico_left hm_le)
            (fun _ _ _ ↦ hd_nn _)
      _ = ∑ r ∈ Finset.range p, d (m + r) := by
          refine Finset.sum_bij (fun k _ ↦ k - m) ?_ ?_ ?_ ?_
          · intro k hk
            simp only [Finset.mem_Ico] at hk
            simp only [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ heq
            simp only [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro r hr
            simp only [Finset.mem_range] at hr
            exact ⟨m + r, by simp only [Finset.mem_Ico]; omega, by omega⟩
          · intro k hk
            simp only [Finset.mem_Ico] at hk
            rw [Nat.add_sub_of_le hk.1]
      _ = s m := (Fin.sum_univ_eq_sum_range (fun r ↦ d (m + r)) p).symm
  -- Step 4: Boundedness of iterates and extraction of a weakly convergent subsequence
  have hx_bd : ∀ n, ‖dykstraPoint Ω x₀ n‖ ≤ ‖xStar‖ + ‖x₀ - xStar‖ := fun n ↦ by
    have hsq : ‖dykstraPoint Ω x₀ n - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 :=
      (norm_sub_sq_le_dykstraEnergy hΩ x₀ hxStar_mem n).trans
        ((dykstraEnergy_antitone hΩ x₀ xStar (Nat.zero_le n)).trans_eq
          (dykstraEnergy_zero Ω x₀ xStar))
    have hdist : ‖dykstraPoint Ω x₀ n - xStar‖ ≤ ‖x₀ - xStar‖ := by
      have := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
    calc ‖dykstraPoint Ω x₀ n‖ = ‖(dykstraPoint Ω x₀ n - xStar) + xStar‖ := by abel_nf
      _ ≤ ‖dykstraPoint Ω x₀ n - xStar‖ + ‖xStar‖ := norm_add_le _ _
      _ ≤ ‖xStar‖ + ‖x₀ - xStar‖ := by linarith
  obtain ⟨w, τ, hτ_mono, hw_weak⟩ :=
    exists_subseq_weak_tendsto_hilbert (u := fun k ↦ dykstraPoint Ω x₀ (φ k + p))
      (fun k ↦ hx_bd (φ k + p))
  let ψ : ℕ → ℕ := fun k ↦ φ (τ k) + p
  have hψ_mono : StrictMono ψ := fun a b hab ↦ Nat.add_lt_add_right (hφ_mono (hτ_mono hab)) p
  have hs_sub_zero : Tendsto (fun k ↦ s (φ (τ k))) atTop (𝓝 0) :=
    hs_zero.comp (hφ_mono.comp hτ_mono).tendsto_atTop
  have hcross_zero : Tendsto (fun k ↦ ∑ j : Fin p,
      ⟪dykstraIncrements Ω x₀ (ψ k) j,
        dykstraPoint Ω x₀ (ψ k) - dykstraPoint Ω x₀ (lastUpdate p (ψ k) j)⟫_ℝ) atTop (𝓝 0) := by
    have hbound : ∀ k,
        |∑ j : Fin p, ⟪dykstraIncrements Ω x₀ (ψ k) j,
          dykstraPoint Ω x₀ (ψ k) - dykstraPoint Ω x₀ (lastUpdate p (ψ k) j)⟫_ℝ| ≤
        (p : ℝ) * (S (φ (τ k)) * s (φ (τ k)) + s (φ (τ k)) ^ 2) := fun k ↦ by
      calc |∑ j : Fin p, ⟪dykstraIncrements Ω x₀ (ψ k) j,
              dykstraPoint Ω x₀ (ψ k) - dykstraPoint Ω x₀ (lastUpdate p (ψ k) j)⟫_ℝ|
          ≤ ∑ j : Fin p, |⟪dykstraIncrements Ω x₀ (ψ k) j,
              dykstraPoint Ω x₀ (ψ k) - dykstraPoint Ω x₀ (lastUpdate p (ψ k) j)⟫_ℝ| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _j : Fin p, (S (φ (τ k)) * s (φ (τ k)) + s (φ (τ k)) ^ 2) := by
            refine Finset.sum_le_sum fun j _ ↦ ?_
            have hcs := abs_real_inner_le_norm (dykstraIncrements Ω x₀ (ψ k) j)
              (dykstraPoint Ω x₀ (ψ k) - dykstraPoint Ω x₀ (lastUpdate p (ψ k) j))
            have h1 := hinc_bd (φ (τ k)) j
            have h2 := hlag_bd (φ (τ k)) j
            have hmul := mul_le_mul h1 h2 (norm_nonneg _)
              (add_nonneg (Finset.sum_nonneg fun _ _ ↦ hs_nn _) (hs_nn _))
            nlinarith
        _ = (p : ℝ) * (S (φ (τ k)) * s (φ (τ k)) + s (φ (τ k)) ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hdom_zero : Tendsto
        (fun k ↦ (p : ℝ) * (S (φ (τ k)) * s (φ (τ k)) + s (φ (τ k)) ^ 2)) atTop (𝓝 0) := by
      have h1 := hφ_prod.comp hτ_mono.tendsto_atTop
      have h2 : Tendsto (fun k ↦ s (φ (τ k)) ^ 2) atTop (𝓝 0) := by
        simpa using hs_sub_zero.pow 2
      simpa using (h1.add h2).const_mul (p : ℝ)
    exact squeeze_zero_norm (fun k ↦ by simpa [Real.norm_eq_abs] using hbound k) hdom_zero
  -- Step 5: Weak limit w belongs to ⋂ i, Ω i
  have hw_mem : w ∈ ⋂ i, Ω i := by
    refine Set.mem_iInter.mpr fun j ↦ ?_
    set q := metricProj (Ω j) w
    have hle_k : ∀ k, ⟪w - q, dykstraPoint Ω x₀ (ψ k) - q⟫_ℝ ≤ ‖w - q‖ * s (φ (τ k)) := fun k ↦ by
      have hj_lt : j.val < ψ k := Nat.lt_of_lt_of_le j.isLt (Nat.le_add_left p _)
      have hmem_t : dykstraPoint Ω x₀ (lastUpdate p (ψ k) j) ∈ Ω j :=
        dykstraPoint_lastUpdate_mem hΩ x₀ (ψ k) j hj_lt
      have hvi := inner_sub_metricProj_le_zero (hΩ j).1 (hΩ j).2.1 (hΩ j).2.2 w hmem_t
      have hsplit : ⟪w - q, dykstraPoint Ω x₀ (ψ k) - q⟫_ℝ =
          ⟪w - q, dykstraPoint Ω x₀ (lastUpdate p (ψ k) j) - q⟫_ℝ +
            ⟪w - q, dykstraPoint Ω x₀ (ψ k) - dykstraPoint Ω x₀ (lastUpdate p (ψ k) j)⟫_ℝ := by
        rw [← inner_add_right]
        congr 1; abel
      have hcs : ⟪w - q, dykstraPoint Ω x₀ (ψ k) - dykstraPoint Ω x₀ (lastUpdate p (ψ k) j)⟫_ℝ ≤
          ‖w - q‖ * ‖dykstraPoint Ω x₀ (ψ k) - dykstraPoint Ω x₀ (lastUpdate p (ψ k) j)‖ :=
        real_inner_le_norm _ _
      have hlag := mul_le_mul_of_nonneg_left (hlag_bd (φ (τ k)) j) (norm_nonneg (w - q))
      linarith
    have hlhs : Tendsto (fun k ↦ ⟪w - q, dykstraPoint Ω x₀ (ψ k) - q⟫_ℝ)
        atTop (𝓝 (‖w - q‖ ^ 2)) := by
      have h1 := (hw_weak (w - q)).sub (tendsto_const_nhds (x := ⟪w - q, q⟫_ℝ))
      have hlim : ⟪w - q, w⟫_ℝ - ⟪w - q, q⟫_ℝ = ‖w - q‖ ^ 2 := by
        rw [← inner_sub_right, real_inner_self_eq_norm_sq]
      rw [hlim] at h1
      exact h1.congr fun k ↦ (inner_sub_right _ _ _).symm
    have hrhs : Tendsto (fun k ↦ ‖w - q‖ * s (φ (τ k))) atTop (𝓝 0) := by
      simpa using hs_sub_zero.const_mul ‖w - q‖
    have hnorm_sq_le : ‖w - q‖ ^ 2 ≤ 0 :=
      le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle_k)
    have hnorm0 : ‖w - q‖ = 0 := by nlinarith [norm_nonneg (w - q)]
    have hwq : w = q := sub_eq_zero.mp (norm_eq_zero.mp hnorm0)
    rw [hwq]
    exact metricProj_mem (hΩ j).1 (hΩ j).2.1 (hΩ j).2.2 w
  -- Step 6: Strong convergence of subsequence x_{ψ k} → xStar
  have hvi_star : ⟪x₀ - xStar, w - xStar⟫_ℝ ≤ 0 :=
    inner_sub_metricProj_le_zero hinter hclosed_inter hconv_inter x₀ hw_mem
  have hnorm_sub_le : ∀ k, ‖dykstraPoint Ω x₀ (ψ k) - xStar‖ ^ 2 ≤
      (∑ j : Fin p, ⟪dykstraIncrements Ω x₀ (ψ k) j,
        dykstraPoint Ω x₀ (ψ k) - dykstraPoint Ω x₀ (lastUpdate p (ψ k) j)⟫_ℝ) +
      ⟪x₀ - xStar, dykstraPoint Ω x₀ (ψ k) - xStar⟫_ℝ := fun k ↦ by
    have h1 : ‖dykstraPoint Ω x₀ (ψ k) - xStar‖ ^ 2 =
        ⟪dykstraPoint Ω x₀ (ψ k) - x₀, dykstraPoint Ω x₀ (ψ k) - xStar⟫_ℝ +
          ⟪x₀ - xStar, dykstraPoint Ω x₀ (ψ k) - xStar⟫_ℝ := by
      rw [← real_inner_self_eq_norm_sq, ← inner_add_left]
      congr 1; abel
    have h2 : ⟪dykstraPoint Ω x₀ (ψ k) - x₀, dykstraPoint Ω x₀ (ψ k) - xStar⟫_ℝ =
        (∑ j : Fin p, ⟪dykstraIncrements Ω x₀ (ψ k) j,
          dykstraPoint Ω x₀ (lastUpdate p (ψ k) j) - xStar⟫_ℝ) +
        (∑ j : Fin p, ⟪dykstraIncrements Ω x₀ (ψ k) j,
          dykstraPoint Ω x₀ (ψ k) - dykstraPoint Ω x₀ (lastUpdate p (ψ k) j)⟫_ℝ) := by
      rw [dykstraPoint_sub_eq_sum_increments, sum_inner, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← inner_add_right]
      congr 1; abel
    have h3 : ∑ j : Fin p, ⟪dykstraIncrements Ω x₀ (ψ k) j,
        dykstraPoint Ω x₀ (lastUpdate p (ψ k) j) - xStar⟫_ℝ ≤ 0 :=
      Finset.sum_nonpos fun j _ ↦
        inner_dykstraIncrements_lastUpdate_le_zero hΩ x₀ (ψ k) j (Set.mem_iInter.mp hxStar_mem j)
    linarith
  have hrhs_tend : Tendsto (fun k ↦
      (∑ j : Fin p, ⟪dykstraIncrements Ω x₀ (ψ k) j,
        dykstraPoint Ω x₀ (ψ k) - dykstraPoint Ω x₀ (lastUpdate p (ψ k) j)⟫_ℝ) +
      ⟪x₀ - xStar, dykstraPoint Ω x₀ (ψ k) - xStar⟫_ℝ)
      atTop (𝓝 (0 + ⟪x₀ - xStar, w - xStar⟫_ℝ)) := by
    refine hcross_zero.add ?_
    have h1 := (hw_weak (x₀ - xStar)).sub (tendsto_const_nhds (x := ⟪x₀ - xStar, xStar⟫_ℝ))
    rw [← inner_sub_right] at h1
    exact h1.congr fun k ↦ (inner_sub_right _ _ _).symm
  have hL_nonneg : 0 ≤ 0 + ⟪x₀ - xStar, w - xStar⟫_ℝ :=
    ge_of_tendsto' hrhs_tend fun k ↦ (sq_nonneg _).trans (hnorm_sub_le k)
  have hL_zero : 0 + ⟪x₀ - xStar, w - xStar⟫_ℝ = 0 := le_antisymm (by linarith) hL_nonneg
  rw [hL_zero] at hrhs_tend
  have hsub_sq_zero : Tendsto (fun k ↦ ‖dykstraPoint Ω x₀ (ψ k) - xStar‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _) hnorm_sub_le hrhs_tend
  have hsub_norm_zero : Tendsto (fun k ↦ ‖dykstraPoint Ω x₀ (ψ k) - xStar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hsub_sq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)
  have hsub_tend : Tendsto (fun k ↦ dykstraPoint Ω x₀ (ψ k)) atTop (𝓝 xStar) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr hsub_norm_zero
  -- Step 7: Energy tends to 0 along ψ k, hence everywhere by monotonicity
  have hE_eq : ∀ n, dykstraEnergy Ω x₀ xStar n =
      ‖dykstraPoint Ω x₀ n - xStar‖ ^ 2 -
        2 * ⟪dykstraPoint Ω x₀ n - x₀, dykstraPoint Ω x₀ n - xStar⟫_ℝ +
        2 * ∑ j : Fin p, ⟪dykstraIncrements Ω x₀ n j,
          dykstraPoint Ω x₀ n - dykstraPoint Ω x₀ (lastUpdate p n j)⟫_ℝ := fun n ↦ by
    unfold dykstraEnergy
    have hsum : ∑ j : Fin p,
        ⟪dykstraIncrements Ω x₀ n j, dykstraPoint Ω x₀ (lastUpdate p n j) - xStar⟫_ℝ =
        ⟪dykstraPoint Ω x₀ n - x₀, dykstraPoint Ω x₀ n - xStar⟫_ℝ -
          ∑ j : Fin p, ⟪dykstraIncrements Ω x₀ n j,
            dykstraPoint Ω x₀ n - dykstraPoint Ω x₀ (lastUpdate p n j)⟫_ℝ := by
      rw [dykstraPoint_sub_eq_sum_increments, sum_inner, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← inner_sub_right]
      congr 1; abel
    rw [hsum]
    ring
  have hE_sub_zero : Tendsto (fun k ↦ dykstraEnergy Ω x₀ xStar (ψ k)) atTop (𝓝 0) := by
    simp_rw [hE_eq]
    have hmid : Tendsto (fun k ↦ ⟪dykstraPoint Ω x₀ (ψ k) - x₀,
        dykstraPoint Ω x₀ (ψ k) - xStar⟫_ℝ) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k ↦ ⟪dykstraPoint Ω x₀ (ψ k) - x₀,
          dykstraPoint Ω x₀ (ψ k) - xStar⟫_ℝ) atTop (𝓝 ⟪xStar - x₀, xStar - xStar⟫_ℝ) :=
        (hsub_tend.sub (tendsto_const_nhds (x := x₀))).inner (𝕜 := ℝ)
          (hsub_tend.sub (tendsto_const_nhds (x := xStar)))
      simpa using h1
    have hcomb := (hsub_sq_zero.sub (hmid.const_mul 2)).add (hcross_zero.const_mul 2)
    simpa using hcomb
  have hE_zero : Tendsto (dykstraEnergy Ω x₀ xStar) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨k, hk⟩ := ((tendsto_order.mp hE_sub_zero).2 ε hε).exists
    refine ⟨ψ k, fun n hn ↦ ?_⟩
    have hnn : 0 ≤ dykstraEnergy Ω x₀ xStar n :=
      (sq_nonneg _).trans (norm_sub_sq_le_dykstraEnergy hΩ x₀ hxStar_mem n)
    have hle : dykstraEnergy Ω x₀ xStar n ≤ dykstraEnergy Ω x₀ xStar (ψ k) :=
      dykstraEnergy_antitone hΩ x₀ xStar hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hnn]
    exact lt_of_le_of_lt hle hk
  have hall_sq_zero : Tendsto (fun n ↦ ‖dykstraPoint Ω x₀ n - xStar‖ ^ 2) atTop (𝓝 0) :=
    squeeze_zero (fun _ ↦ sq_nonneg _)
      (norm_sub_sq_le_dykstraEnergy hΩ x₀ hxStar_mem) hE_zero
  have hall_norm_zero : Tendsto (fun n ↦ ‖dykstraPoint Ω x₀ n - xStar‖) atTop (𝓝 0) := by
    have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hall_sq_zero
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (norm_nonneg _)
  exact tendsto_iff_norm_sub_tendsto_zero.mpr hall_norm_zero

/-- Strong convergence of the cycle-end iterates `dykstraCycleEnd Ω x₀ ℓ` to
`metricProj (⋂ i, Ω i) x₀`. -/
theorem tendsto_dykstraCycleEnd_metricProj_iInter {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j))
    (hinter : (⋂ i, Ω i).Nonempty) (x₀ : H) :
    Tendsto (dykstraCycleEnd Ω x₀) atTop (𝓝 (metricProj (⋂ i, Ω i) x₀)) := by
  have hmain := tendsto_dykstraPoint_metricProj_iInter hΩ hinter x₀
  have hidx : Tendsto (fun ℓ : ℕ ↦ ℓ * p) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun ℓ hℓ ↦ by
      have hp : 1 ≤ p := NeZero.pos p; nlinarith⟩
  exact hmain.comp hidx

/-- Strong convergence of each cyclic sub-iterate sequence `ℓ ↦ dykstraIterate Ω x₀ ℓ i` to
`metricProj (⋂ i, Ω i) x₀`. -/
theorem tendsto_dykstraIterate_metricProj_iInter {p : ℕ} [NeZero p] {Ω : Fin p → Set H}
    (hΩ : ∀ j, (Ω j).Nonempty ∧ IsClosed (Ω j) ∧ Convex ℝ (Ω j))
    (hinter : (⋂ i, Ω i).Nonempty) (x₀ : H) (i : Fin p) :
    Tendsto (fun ℓ ↦ dykstraIterate Ω x₀ ℓ i) atTop (𝓝 (metricProj (⋂ i, Ω i) x₀)) := by
  have hmain := tendsto_dykstraPoint_metricProj_iInter hΩ hinter x₀
  have hidx : Tendsto (fun ℓ : ℕ ↦ ℓ * p + i.val + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun ℓ hℓ ↦ by
      have hp : 1 ≤ p := NeZero.pos p; nlinarith⟩
  exact hmain.comp hidx

end Convergence

/-! ### Concrete witnesses on `EuclideanSpace ℝ (Fin 2)` -/

section Witnesses

/-- Concrete positive witness on `EuclideanSpace ℝ (Fin 2)`: for the two closed convex half-spaces
`Ω 0 = {x | x 0 ≤ 0}` and `Ω 1 = {x | x 0 + x 1 ≤ 0}` and starting point `x₀ = (2, 1)`, Dykstra's
algorithm converges strongly to `0 = metricProj (⋂ i, Ω i) x₀`, whereas uncorrected alternating
projection `metricProj (Ω 1) (metricProj (Ω 0) x₀)` lands immediately at the strictly suboptimal
feasible point `(-1/2, 1/2) ∈ ⋂ i, Ω i` (`≠ 0`). -/
private theorem dykstra_twoHalfspaces_converges_witness :
    ∃ (Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 2))) (x₀ : EuclideanSpace ℝ (Fin 2)),
      (∀ i, (Ω i).Nonempty ∧ IsClosed (Ω i) ∧ Convex ℝ (Ω i)) ∧
      (⋂ i, Ω i).Nonempty ∧
      metricProj (⋂ i, Ω i) x₀ = 0 ∧
      Tendsto (dykstraPoint Ω x₀) atTop (𝓝 0) ∧
      metricProj (Ω 1) (metricProj (Ω 0) x₀) ∈ ⋂ i, Ω i ∧
      metricProj (Ω 1) (metricProj (Ω 0) x₀) ≠ 0 := by
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ 0}
  let Ω₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 + x 1 ≤ 0}
  let Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![Ω₀, Ω₁]
  let x₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 1]
  have hΩ₀ : Ω₀.Nonempty ∧ IsClosed Ω₀ ∧ Convex ℝ Ω₀ := by
    refine ⟨⟨0, by simp [Ω₀]⟩, ?_, ?_⟩
    · exact isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const
    · intro x hx y hy a b ha hb _
      change a * x 0 + b * y 0 ≤ 0
      nlinarith [show x 0 ≤ 0 from hx, show y 0 ≤ 0 from hy]
  have hΩ₁ : Ω₁.Nonempty ∧ IsClosed Ω₁ ∧ Convex ℝ Ω₁ := by
    refine ⟨⟨0, by simp [Ω₁]⟩, ?_, ?_⟩
    · exact isClosed_le
        ((EuclideanSpace.proj (0 : Fin 2)).continuous.add
          (EuclideanSpace.proj (1 : Fin 2)).continuous)
        continuous_const
    · intro x hx y hy a b ha hb _
      change (a * x 0 + b * y 0) + (a * x 1 + b * y 1) ≤ 0
      nlinarith [show x 0 + x 1 ≤ 0 from hx, show y 0 + y 1 ≤ 0 from hy]
  have hΩ : ∀ i : Fin 2, (Ω i).Nonempty ∧ IsClosed (Ω i) ∧ Convex ℝ (Ω i) := by
    intro i; fin_cases i
    · exact hΩ₀
    · exact hΩ₁
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ ⋂ i, Ω i := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    fin_cases i
    · change (0 : EuclideanSpace ℝ (Fin 2)) 0 ≤ 0; simp
    · change (0 : EuclideanSpace ℝ (Fin 2)) 0 + (0 : EuclideanSpace ℝ (Fin 2)) 1 ≤ 0; simp
  have hinter : (⋂ i, Ω i).Nonempty := ⟨0, h0_mem⟩
  have hproj_inter : metricProj (⋂ i, Ω i) x₀ = 0 := by
    symm
    refine (eq_metricProj_iff hinter (isClosed_iInter fun i ↦ (hΩ i).2.1)
      (convex_iInter fun i ↦ (hΩ i).2.2)).mpr ⟨h0_mem, fun y hy ↦ ?_⟩
    have hy0 : y 0 ≤ 0 := Set.mem_iInter.mp hy 0
    have hy1 : y 0 + y 1 ≤ 0 := Set.mem_iInter.mp hy 1
    rw [sub_zero, sub_zero, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change y 0 * 2 + y 1 * 1 ≤ 0
    linarith
  have hconv : Tendsto (dykstraPoint Ω x₀) atTop (𝓝 0) := by
    rw [← hproj_inter]
    exact tendsto_dykstraPoint_metricProj_iInter hΩ hinter x₀
  let p₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have hproj0 : metricProj (Ω 0) x₀ = p₀ := by
    symm
    refine (eq_metricProj_iff (hΩ 0).1 (hΩ 0).2.1 (hΩ 0).2.2).mpr
      ⟨by change p₀ 0 ≤ 0; simp [p₀], fun y hy ↦ ?_⟩
    have hy0 : y 0 ≤ 0 := hy
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change (y 0 - 0) * (2 - 0) + (y 1 - 1) * (1 - 1) ≤ 0
    linarith
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![-1 / 2, 1 / 2]
  have hproj1 : metricProj (Ω 1) p₀ = p₁ := by
    symm
    refine (eq_metricProj_iff (hΩ 1).1 (hΩ 1).2.1 (hΩ 1).2.2).mpr
      ⟨by change p₁ 0 + p₁ 1 ≤ 0; norm_num [p₁], fun y hy ↦ ?_⟩
    have hy1 : y 0 + y 1 ≤ 0 := hy
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    change (y 0 - (-1 / 2)) * (0 - (-1 / 2)) + (y 1 - 1 / 2) * (1 - 1 / 2) ≤ 0
    linarith
  have hp₁_mem : p₁ ∈ ⋂ i, Ω i := by
    refine Set.mem_iInter.mpr fun i ↦ ?_
    fin_cases i
    · change p₁ 0 ≤ 0; norm_num [p₁]
    · change p₁ 0 + p₁ 1 ≤ 0; norm_num [p₁]
  have hp₁_ne : p₁ ≠ 0 := by
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h
    norm_num [p₁] at h0
  exact ⟨Ω, x₀, hΩ, hinter, hproj_inter, hconv, by rw [hproj0, hproj1]; exact hp₁_mem,
    by rw [hproj0, hproj1]; exact hp₁_ne⟩

/-- Concrete sharpness witness on `EuclideanSpace ℝ (Fin 2)`: for the two disjoint closed convex
half-spaces `Ω 0 = {x | x 0 ≤ -1}` and `Ω 1 = {x | 1 ≤ x 0}`, the nonempty-intersection hypothesis
is essential — for every starting point `x₀`, `dykstraPoint Ω x₀` has no limit and
`dykstraStoppingResidual Ω x₀ ℓ ≥ 4` for all `ℓ`, so the stopping residual does not tend to `0`. -/
private theorem dykstra_disjointHalfspaces_diverges_witness :
    ∃ Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)),
      (∀ i, (Ω i).Nonempty ∧ IsClosed (Ω i) ∧ Convex ℝ (Ω i)) ∧
      (⋂ i, Ω i) = ∅ ∧
      ∀ x₀ : EuclideanSpace ℝ (Fin 2),
        (¬ ∃ x, Tendsto (dykstraPoint Ω x₀) atTop (𝓝 x)) ∧
        (∀ ℓ, 4 ≤ dykstraStoppingResidual Ω x₀ ℓ) ∧
        ¬ Tendsto (dykstraStoppingResidual Ω x₀) atTop (𝓝 0) := by
  let Ω₀ : Set (EuclideanSpace ℝ (Fin 2)) := {x | x 0 ≤ -1}
  let Ω₁ : Set (EuclideanSpace ℝ (Fin 2)) := {x | 1 ≤ x 0}
  let Ω : Fin 2 → Set (EuclideanSpace ℝ (Fin 2)) := ![Ω₀, Ω₁]
  have hΩ₀ : Ω₀.Nonempty ∧ IsClosed Ω₀ ∧ Convex ℝ Ω₀ := by
    refine ⟨⟨WithLp.toLp 2 ![-1, 0], by simp [Ω₀]⟩, ?_, ?_⟩
    · exact isClosed_le (EuclideanSpace.proj (0 : Fin 2)).continuous continuous_const
    · intro x hx y hy a b ha hb hab
      change a * x 0 + b * y 0 ≤ -1
      nlinarith [show x 0 ≤ -1 from hx, show y 0 ≤ -1 from hy]
  have hΩ₁ : Ω₁.Nonempty ∧ IsClosed Ω₁ ∧ Convex ℝ Ω₁ := by
    refine ⟨⟨WithLp.toLp 2 ![1, 0], by simp [Ω₁]⟩, ?_, ?_⟩
    · exact isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
    · intro x hx y hy a b ha hb hab
      change 1 ≤ a * x 0 + b * y 0
      nlinarith [show 1 ≤ x 0 from hx, show 1 ≤ y 0 from hy]
  have hΩ : ∀ i : Fin 2, (Ω i).Nonempty ∧ IsClosed (Ω i) ∧ Convex ℝ (Ω i) := by
    intro i; fin_cases i
    · exact hΩ₀
    · exact hΩ₁
  have hempty : (⋂ i, Ω i) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false]
    intro h
    have h0 : x 0 ≤ -1 := h 0
    have h1 : 1 ≤ x 0 := h 1
    linarith
  refine ⟨Ω, hΩ, hempty, fun x₀ ↦ ?_⟩
  have hgap : ∀ ℓ,
      2 ≤ ‖dykstraPoint Ω x₀ (ℓ * 2 + 1 + 1) - dykstraPoint Ω x₀ (ℓ * 2 + 1)‖ := fun ℓ ↦ by
    have hm0 : dykstraPoint Ω x₀ (ℓ * 2 + 1) ∈ Ω₀ := by
      simpa [dykstraIterate_def, Ω] using dykstraIterate_mem hΩ x₀ ℓ 0
    have hm1 : dykstraPoint Ω x₀ (ℓ * 2 + 1 + 1) ∈ Ω₁ := by
      simpa [dykstraIterate_def, Ω] using dykstraIterate_mem hΩ x₀ ℓ 1
    have hx0 : (dykstraPoint Ω x₀ (ℓ * 2 + 1)) 0 ≤ -1 := hm0
    have hx1 : 1 ≤ (dykstraPoint Ω x₀ (ℓ * 2 + 1 + 1)) 0 := hm1
    have hcoord : ‖(dykstraPoint Ω x₀ (ℓ * 2 + 1 + 1) - dykstraPoint Ω x₀ (ℓ * 2 + 1)) 0‖ ≤
        ‖dykstraPoint Ω x₀ (ℓ * 2 + 1 + 1) - dykstraPoint Ω x₀ (ℓ * 2 + 1)‖ :=
      PiLp.norm_apply_le _ (0 : Fin 2)
    have hdiff : (2 : ℝ) ≤ |(dykstraPoint Ω x₀ (ℓ * 2 + 1 + 1)) 0 -
        (dykstraPoint Ω x₀ (ℓ * 2 + 1)) 0| := by
      rw [abs_of_nonneg (by linarith)]
      linarith
    simpa [Real.norm_eq_abs] using hdiff.trans hcoord
  have hres_ge : ∀ ℓ, 4 ≤ dykstraStoppingResidual Ω x₀ ℓ := fun ℓ ↦ by
    rw [dykstraStoppingResidual_eq_sum_step_sq, Fin.sum_univ_two]
    have h1 : (4 : ℝ) ≤
        ‖dykstraPoint Ω x₀ (ℓ * 2 + 1 + 1) - dykstraPoint Ω x₀ (ℓ * 2 + 1)‖ ^ 2 := by
      nlinarith [hgap ℓ]
    have h0 : 0 ≤ ‖dykstraPoint Ω x₀ (ℓ * 2 + 0 + 1) - dykstraPoint Ω x₀ (ℓ * 2 + 0)‖ ^ 2 :=
      sq_nonneg _
    exact le_trans h1 (le_add_of_nonneg_left h0)
  refine ⟨?_, hres_ge, ?_⟩
  · rintro ⟨x, hx⟩
    have h0 : Tendsto (fun ℓ ↦ dykstraPoint Ω x₀ (ℓ * 2 + 1)) atTop (𝓝 x) :=
      hx.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun ℓ hℓ ↦ by omega⟩)
    have h1 : Tendsto (fun ℓ ↦ dykstraPoint Ω x₀ (ℓ * 2 + 1 + 1)) atTop (𝓝 x) :=
      hx.comp (tendsto_atTop_atTop.mpr fun b ↦ ⟨b, fun ℓ hℓ ↦ by omega⟩)
    have hdiff : Tendsto
        (fun ℓ ↦ ‖dykstraPoint Ω x₀ (ℓ * 2 + 1 + 1) - dykstraPoint Ω x₀ (ℓ * 2 + 1)‖)
        atTop (𝓝 0) := by
      simpa using (h1.sub h0).norm
    have hge : (2 : ℝ) ≤ 0 := ge_of_tendsto' hdiff hgap
    norm_num at hge
  · intro hzero
    have hge : (4 : ℝ) ≤ 0 := ge_of_tendsto' hzero hres_ge
    norm_num at hge

end Witnesses

end PaperLib.Optimization
