module

public import PaperLib.Optimization.Control.StateRollout
public import PaperLib.Optimization.Control.Dissipativity.Basic

/-!
# Discrete-Time Dissipativity, Available Storage, and System Indices

Coordinate-free foundations for discrete-time dissipativity theory of nonlinear input–state–output
systems `x (k + 1) = f (x k) (u k)`, `y k = h (x k) (u k)` built directly on
`PaperLib.Dynamics.stateRollout`, `PaperLib.Dynamics.rolledOutOutput`, and the quadratic supply
rates from `PaperLib.Optimization.Control.Dissipativity.Basic`:

1. **Admissible discrete-time trajectories and inputs**:
   `PaperLib.Dynamics.IsDiscreteAdmissibleTrajectory` on a finite horizon `N : ℕ` and
   `PaperLib.Dynamics.IsDiscreteAdmissibleInput` over all `t : ℕ`, with monotonicity, time-shift
   (`shift`), and concatenation (`concat`).
2. **Discrete storage functions, dissipativity, and available storage**:
   `PaperLib.Dynamics.HasDiscreteStorageFunction`, one-step characterizations
   (`hasDiscreteStorageFunction_of_step`, `hasDiscreteStorageFunction_iff_step`,
   `hasDiscreteStorageFunction_univ_iff_step`), `PaperLib.Dynamics.IsDiscreteDissipative`,
   `PaperLib.Dynamics.discreteAvailableStorageSet`, and
   `PaperLib.Dynamics.discreteAvailableStorage` (nonnegativity, storage minimality, and Willems's
   storage-function theorems).
3. **Discrete system indices**:
   `PaperLib.Dynamics.HasDiscreteL2GainStorage`, `PaperLib.Dynamics.HasDiscreteL2Gain`,
   `PaperLib.Dynamics.IsDiscretePassiveStorage`, `PaperLib.Dynamics.IsDiscretePassive`,
   `PaperLib.Dynamics.HasDiscreteIFPStorage`, `PaperLib.Dynamics.HasDiscreteIFP`,
   `PaperLib.Dynamics.IsDiscreteInputStrictlyPassive`, `PaperLib.Dynamics.HasDiscreteOFPStorage`,
   `PaperLib.Dynamics.HasDiscreteOFP`, `PaperLib.Dynamics.IsDiscreteOutputStrictlyPassive`,
   monotonicity, zero-index passivity equivalences, and OFP-to-`L₂`-gain
   (`HasDiscreteL2GainStorage.of_hasDiscreteOFPStorage`, `HasDiscreteL2Gain.of_hasDiscreteOFP`,
   `IsDiscreteOutputStrictlyPassive.exists_hasDiscreteL2Gain`).
4. **Concrete `EuclideanSpace ℝ (Fin 1)` witnesses**:
   positive certificates and negative sharpness bounds for first-order discrete lag and feedthrough
   systems `f x u = (1 / 2 : ℝ) • x + u`.

## Main declarations

- `PaperLib.Dynamics.IsDiscreteAdmissibleTrajectory`,
  `PaperLib.Dynamics.IsDiscreteAdmissibleInput`,
  `PaperLib.Dynamics.IsDiscreteAdmissibleInput.shift`,
  `PaperLib.Dynamics.IsDiscreteAdmissibleInput.concat`.
- `PaperLib.Dynamics.HasDiscreteStorageFunction`,
  `PaperLib.Dynamics.hasDiscreteStorageFunction_of_step`,
  `PaperLib.Dynamics.hasDiscreteStorageFunction_iff_step`,
  `PaperLib.Dynamics.hasDiscreteStorageFunction_univ_iff_step`,
  `PaperLib.Dynamics.IsDiscreteDissipative`,
  `PaperLib.Dynamics.discreteAvailableStorageSet`,
  `PaperLib.Dynamics.discreteAvailableStorage`,
  `PaperLib.Dynamics.zero_mem_discreteAvailableStorageSet`,
  `PaperLib.Dynamics.discreteAvailableStorage_nonneg`,
  `PaperLib.Dynamics.bddAbove_discreteAvailableStorageSet_of_hasDiscreteStorageFunction`,
  `PaperLib.Dynamics.discreteAvailableStorage_le_storage`,
  `PaperLib.Dynamics.hasDiscreteStorageFunction_discreteAvailableStorage`,
  `PaperLib.Dynamics.hasDiscreteStorageFunction_discreteAvailableStorage_of_isDiscreteDissipative`.
- `PaperLib.Dynamics.HasDiscreteL2GainStorage`, `PaperLib.Dynamics.HasDiscreteL2Gain`,
  `PaperLib.Dynamics.hasDiscreteL2Gain_iff_isDiscreteDissipative`,
  `PaperLib.Dynamics.IsDiscretePassiveStorage`, `PaperLib.Dynamics.IsDiscretePassive`,
  `PaperLib.Dynamics.isDiscretePassive_iff_isDiscreteDissipative`,
  `PaperLib.Dynamics.HasDiscreteIFPStorage`, `PaperLib.Dynamics.HasDiscreteIFP`,
  `PaperLib.Dynamics.IsDiscreteInputStrictlyPassive`,
  `PaperLib.Dynamics.hasDiscreteIFP_zero_iff_isDiscretePassive`,
  `PaperLib.Dynamics.HasDiscreteOFPStorage`, `PaperLib.Dynamics.HasDiscreteOFP`,
  `PaperLib.Dynamics.IsDiscreteOutputStrictlyPassive`,
  `PaperLib.Dynamics.hasDiscreteOFP_zero_iff_isDiscretePassive`,
  `PaperLib.Dynamics.HasDiscreteL2GainStorage.of_hasDiscreteOFPStorage`,
  `PaperLib.Dynamics.HasDiscreteL2Gain.of_hasDiscreteOFP`,
  `PaperLib.Dynamics.IsDiscreteOutputStrictlyPassive.exists_hasDiscreteL2Gain`.
- `PaperLib.Dynamics.not_hasDiscreteL2Gain_discreteLag_one`,
  `PaperLib.Dynamics.not_isDiscretePassive_discreteLag`,
  `PaperLib.Dynamics.not_hasDiscreteIFP_discreteFeedthrough_one`,
  `PaperLib.Dynamics.not_hasDiscreteOFP_discreteFeedthrough_one`.
-/

public section

open Set

namespace PaperLib.Dynamics

/-! ### 1. Admissible discrete-time trajectories and inputs -/

section DiscreteTrajectory

variable {X U Y : Type*}

private lemma stateRollout_concat_le (f : X → U → X) (x₀ : X) (u₁ u₂ : ℕ → U) (t₁ t : ℕ)
    (ht : t ≤ t₁) :
    stateRollout (fun _ ↦ f) x₀ (fun k ↦ if k < t₁ then u₁ k else u₂ (k - t₁)) t =
      stateRollout (fun _ ↦ f) x₀ u₁ t :=
  stateRollout_congr_control fun k hk ↦ by simp [hk.trans_le ht]

private lemma stateRollout_concat_add (f : X → U → X) (x₀ : X) (u₁ u₂ : ℕ → U) (t₁ k : ℕ) :
    stateRollout (fun _ ↦ f) x₀ (fun j ↦ if j < t₁ then u₁ j else u₂ (j - t₁)) (t₁ + k) =
      stateRollout (fun _ ↦ f) (stateRollout (fun _ ↦ f) x₀ u₁ t₁) u₂ k := by
  rw [stateRollout_add, stateRollout_concat_le f x₀ u₁ u₂ t₁ t₁ le_rfl]
  refine stateRollout_congr_control fun j _ ↦ ?_
  simp

private lemma rolledOutOutput_concat_lt (f : X → U → X) (h : X → U → Y) (x₀ : X) (u₁ u₂ : ℕ → U)
    (t₁ t : ℕ) (ht : t < t₁) :
    rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀
        (fun k ↦ if k < t₁ then u₁ k else u₂ (k - t₁)) t =
      rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u₁ t := by
  simp [rolledOutOutput_apply, stateRollout_concat_le f x₀ u₁ u₂ t₁ t ht.le, ht]

private lemma rolledOutOutput_concat_add (f : X → U → X) (h : X → U → Y) (x₀ : X) (u₁ u₂ : ℕ → U)
    (t₁ k : ℕ) :
    rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀
        (fun j ↦ if j < t₁ then u₁ j else u₂ (j - t₁)) (t₁ + k) =
      rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) (stateRollout (fun _ ↦ f) x₀ u₁ t₁) u₂ k := by
  simp [rolledOutOutput_apply, stateRollout_concat_add]

/-- `(x₀, u)` is a finite-horizon discrete-time admissible trajectory for `(f, h)` over `N` steps
inside `(Xset, Uset, Yset)` when `stateRollout (fun _ ↦ f) x₀ u t ∈ Xset` for `t ≤ N`, and
`u t ∈ Uset` and `rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t ∈ Yset` for `t < N`. -/
def IsDiscreteAdmissibleTrajectory (f : X → U → X) (h : X → U → Y) (Xset : Set X)
    (Uset : Set U) (Yset : Set Y) (x₀ : X) (u : ℕ → U) (N : ℕ) : Prop :=
  (∀ t ≤ N, stateRollout (fun _ ↦ f) x₀ u t ∈ Xset) ∧
    ∀ t < N, u t ∈ Uset ∧ rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t ∈ Yset

theorem isDiscreteAdmissibleTrajectory_def (f : X → U → X) (h : X → U → Y) (Xset : Set X)
    (Uset : Set U) (Yset : Set Y) (x₀ : X) (u : ℕ → U) (N : ℕ) :
    IsDiscreteAdmissibleTrajectory f h Xset Uset Yset x₀ u N =
      ((∀ t ≤ N, stateRollout (fun _ ↦ f) x₀ u t ∈ Xset) ∧
        ∀ t < N, u t ∈ Uset ∧ rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t ∈ Yset) := by
  rfl

@[grind =]
theorem isDiscreteAdmissibleTrajectory_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {x₀ : X} {u : ℕ → U} {N : ℕ} :
    IsDiscreteAdmissibleTrajectory f h Xset Uset Yset x₀ u N ↔
      (∀ t ≤ N, stateRollout (fun _ ↦ f) x₀ u t ∈ Xset) ∧
        ∀ t < N, u t ∈ Uset ∧ rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t ∈ Yset := by
  rfl

namespace IsDiscreteAdmissibleTrajectory

variable {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U} {Yset : Set Y}
  {x₀ : X} {u : ℕ → U} {N : ℕ}

/-- Restricting a finite-horizon discrete-time admissible trajectory to a shorter horizon
`M ≤ N`. -/
theorem mono (htraj : IsDiscreteAdmissibleTrajectory f h Xset Uset Yset x₀ u N) {M : ℕ}
    (hMN : M ≤ N) :
    IsDiscreteAdmissibleTrajectory f h Xset Uset Yset x₀ u M :=
  ⟨fun t ht ↦ htraj.1 t (ht.trans hMN), fun t ht ↦ htraj.2 t (ht.trans_le hMN)⟩

/-- Time-shifting a finite-horizon discrete-time admissible trajectory by `t₀ ≤ N`. -/
theorem shift (htraj : IsDiscreteAdmissibleTrajectory f h Xset Uset Yset x₀ u N) {t₀ : ℕ}
    (ht₀ : t₀ ≤ N) :
    IsDiscreteAdmissibleTrajectory f h Xset Uset Yset (stateRollout (fun _ ↦ f) x₀ u t₀)
      (fun k ↦ u (t₀ + k)) (N - t₀) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · rw [← stateRollout_add (fun _ ↦ f) x₀ u t₀ k]
    exact htraj.1 (t₀ + k) (by omega)
  · simpa only [rolledOutOutput_add] using htraj.2 (t₀ + k) (by omega)

/-- Concatenating two finite-horizon discrete-time admissible trajectories of lengths `N₁` and
`N₂` matching at `stateRollout (fun _ ↦ f) x₀ u₁ N₁`. -/
theorem concat {u₁ u₂ : ℕ → U} {N₁ N₂ : ℕ}
    (h₁ : IsDiscreteAdmissibleTrajectory f h Xset Uset Yset x₀ u₁ N₁)
    (h₂ : IsDiscreteAdmissibleTrajectory f h Xset Uset Yset
      (stateRollout (fun _ ↦ f) x₀ u₁ N₁) u₂ N₂) :
    IsDiscreteAdmissibleTrajectory f h Xset Uset Yset x₀
      (fun t ↦ if t < N₁ then u₁ t else u₂ (t - N₁)) (N₁ + N₂) := by
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · by_cases hlt : t ≤ N₁
    · rw [stateRollout_concat_le f x₀ u₁ u₂ N₁ t hlt]
      exact h₁.1 t hlt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge hlt)
      rw [stateRollout_concat_add]
      exact h₂.1 k (by omega)
  · by_cases hlt : t < N₁
    · simp only [hlt, ↓reduceIte, rolledOutOutput_concat_lt f h x₀ u₁ u₂ N₁ t hlt]
      exact h₁.2 t hlt
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hlt)
      have hn : ¬ N₁ + k < N₁ := by omega
      simp only [hn, ↓reduceIte, Nat.add_sub_cancel_left, rolledOutOutput_concat_add]
      exact h₂.2 k (by omega)

end IsDiscreteAdmissibleTrajectory

/-- `u : ℕ → U` is a discrete-time admissible input for `(f, h)` starting from `x₀` inside
`(Xset, Uset, Yset)` when `stateRollout (fun _ ↦ f) x₀ u t ∈ Xset`, `u t ∈ Uset`, and
`rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t ∈ Yset` hold for all `t : ℕ`. -/
def IsDiscreteAdmissibleInput (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (x₀ : X) (u : ℕ → U) : Prop :=
  ∀ t : ℕ, stateRollout (fun _ ↦ f) x₀ u t ∈ Xset ∧ u t ∈ Uset ∧
    rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t ∈ Yset

theorem isDiscreteAdmissibleInput_def (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (x₀ : X) (u : ℕ → U) :
    IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u =
      ∀ t : ℕ, stateRollout (fun _ ↦ f) x₀ u t ∈ Xset ∧ u t ∈ Uset ∧
        rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t ∈ Yset := by
  rfl

@[grind =]
theorem isDiscreteAdmissibleInput_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {x₀ : X} {u : ℕ → U} :
    IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u ↔
      ∀ t : ℕ, stateRollout (fun _ ↦ f) x₀ u t ∈ Xset ∧ u t ∈ Uset ∧
        rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t ∈ Yset := by
  rfl

/-- Every input `u : ℕ → U` is admissible when `Xset`, `Uset`, and `Yset` are `univ`. -/
theorem isDiscreteAdmissibleInput_univ (f : X → U → X) (h : X → U → Y) (x₀ : X) (u : ℕ → U) :
    IsDiscreteAdmissibleInput f h univ univ univ x₀ u :=
  fun _ ↦ ⟨mem_univ _, mem_univ _, mem_univ _⟩

/-- A constant input `u₀ ∈ Uset` at an equilibrium `f x₀ u₀ = x₀` inside `Xset` with output
`h x₀ u₀ ∈ Yset` is an admissible discrete-time input. -/
theorem isDiscreteAdmissibleInput_of_eq {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {x₀ : X} {u₀ : U} (hx₀ : x₀ ∈ Xset) (hu₀ : u₀ ∈ Uset)
    (hfix : f x₀ u₀ = x₀) (hy₀ : h x₀ u₀ ∈ Yset) :
    IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ (fun _ ↦ u₀) := by
  have hroll : ∀ t : ℕ, stateRollout (fun _ ↦ f) x₀ (fun _ ↦ u₀) t = x₀ := fun t ↦ by
    induction t with
    | zero => rfl
    | succ t ih => rw [stateRollout_succ, ih, hfix]
  intro t
  refine ⟨?_, hu₀, ?_⟩
  · rw [hroll t]; exact hx₀
  · rw [rolledOutOutput_apply, hroll t]; exact hy₀

namespace IsDiscreteAdmissibleInput

variable {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U} {Yset : Set Y}
  {x₀ : X} {u : ℕ → U}

/-- Every state along an admissible input belongs to `Xset`. -/
theorem state_mem (hu : IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u) (t : ℕ) :
    stateRollout (fun _ ↦ f) x₀ u t ∈ Xset :=
  (hu t).1

/-- Every value of an admissible input belongs to `Uset`. -/
theorem input_mem (hu : IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u) (t : ℕ) :
    u t ∈ Uset :=
  (hu t).2.1

/-- Every rolled-out output along an admissible input belongs to `Yset`. -/
theorem output_mem (hu : IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u) (t : ℕ) :
    rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t ∈ Yset :=
  (hu t).2.2

/-- Restricting an infinite-horizon admissible input to any finite horizon `N : ℕ`. -/
theorem isDiscreteAdmissibleTrajectory (hu : IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u)
    (N : ℕ) :
    IsDiscreteAdmissibleTrajectory f h Xset Uset Yset x₀ u N :=
  ⟨fun t _ ↦ hu.state_mem t, fun t _ ↦ ⟨hu.input_mem t, hu.output_mem t⟩⟩

/-- Time-shifting an admissible input by `t₀ : ℕ` yields an admissible input starting from
`stateRollout (fun _ ↦ f) x₀ u t₀`. -/
theorem shift (hu : IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u) (t₀ : ℕ) :
    IsDiscreteAdmissibleInput f h Xset Uset Yset (stateRollout (fun _ ↦ f) x₀ u t₀)
      (fun k ↦ u (t₀ + k)) := by
  intro k
  rw [← stateRollout_add (fun _ ↦ f) x₀ u t₀ k]
  simpa only [rolledOutOutput_add] using hu (t₀ + k)

/-- Concatenating an admissible prefix up to `t₁` with an admissible continuation `u₂` starting at
`stateRollout (fun _ ↦ f) x₀ u₁ t₁`. -/
theorem concat {u₁ u₂ : ℕ → U} (hu₁ : IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u₁)
    (t₁ : ℕ) (hu₂ : IsDiscreteAdmissibleInput f h Xset Uset Yset
      (stateRollout (fun _ ↦ f) x₀ u₁ t₁) u₂) :
    IsDiscreteAdmissibleInput f h Xset Uset Yset x₀
      (fun t ↦ if t < t₁ then u₁ t else u₂ (t - t₁)) := by
  intro t
  by_cases hlt : t < t₁
  · rw [stateRollout_concat_le f x₀ u₁ u₂ t₁ t hlt.le,
      rolledOutOutput_concat_lt f h x₀ u₁ u₂ t₁ t hlt]
    simpa only [hlt, ↓reduceIte] using hu₁ t
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hlt)
    have hn : ¬ t₁ + k < t₁ := by omega
    rw [stateRollout_concat_add, rolledOutOutput_concat_add]
    simpa only [hn, ↓reduceIte, Nat.add_sub_cancel_left] using hu₂ k

end IsDiscreteAdmissibleInput

end DiscreteTrajectory

/-! ### 2. Discrete storage functions, dissipativity, and available storage -/

section DiscreteDissipativity

variable {X U Y : Type*}

/-- `S : X → ℝ` is a discrete-time storage function for `(f, h)` with respect to supply rate `w`
on `(Xset, Uset, Yset)` if `S ≥ 0` on `Xset` and every admissible input `u` satisfies the finite-sum
dissipation inequality `S (x t₁) - S (x t₀) ≤ ∑ t ∈ Finset.Ico t₀ t₁, w (u t) (y t)` for all
`t₀ ≤ t₁`. -/
def HasDiscreteStorageFunction (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (w : U → Y → ℝ) (S : X → ℝ) : Prop :=
  (∀ x ∈ Xset, 0 ≤ S x) ∧
    ∀ x₀ u, IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u →
      ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ →
        S (stateRollout (fun _ ↦ f) x₀ u t₁) - S (stateRollout (fun _ ↦ f) x₀ u t₀) ≤
          ∑ t ∈ Finset.Ico t₀ t₁, w (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t)

theorem hasDiscreteStorageFunction_def (f : X → U → X) (h : X → U → Y) (Xset : Set X)
    (Uset : Set U) (Yset : Set Y) (w : U → Y → ℝ) (S : X → ℝ) :
    HasDiscreteStorageFunction f h Xset Uset Yset w S =
      ((∀ x ∈ Xset, 0 ≤ S x) ∧
        ∀ x₀ u, IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u →
          ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ →
            S (stateRollout (fun _ ↦ f) x₀ u t₁) - S (stateRollout (fun _ ↦ f) x₀ u t₀) ≤
              ∑ t ∈ Finset.Ico t₀ t₁,
                w (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t)) := by
  rfl

@[grind =]
theorem hasDiscreteStorageFunction_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ} :
    HasDiscreteStorageFunction f h Xset Uset Yset w S ↔
      (∀ x ∈ Xset, 0 ≤ S x) ∧
        ∀ x₀ u, IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u →
          ∀ t₀ t₁ : ℕ, t₀ ≤ t₁ →
            S (stateRollout (fun _ ↦ f) x₀ u t₁) - S (stateRollout (fun _ ↦ f) x₀ u t₀) ≤
              ∑ t ∈ Finset.Ico t₀ t₁, w (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t) := by
  rfl

/-- Finite-horizon telescoping dissipation inequality from the one-step condition. -/
theorem hasDiscreteTrajectory_dissipation_of_step {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ}
    (hstep : ∀ x ∈ Xset, ∀ u ∈ Uset, f x u ∈ Xset → h x u ∈ Yset → S (f x u) - S x ≤ w u (h x u))
    {x₀ : X} {u : ℕ → U} {N : ℕ}
    (htraj : IsDiscreteAdmissibleTrajectory f h Xset Uset Yset x₀ u N)
    {t₀ t₁ : ℕ} (ht₀₁ : t₀ ≤ t₁) (ht₁N : t₁ ≤ N) :
    S (stateRollout (fun _ ↦ f) x₀ u t₁) - S (stateRollout (fun _ ↦ f) x₀ u t₀) ≤
      ∑ t ∈ Finset.Ico t₀ t₁, w (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le ht₀₁
  induction k with
  | zero => simp
  | succ k ih =>
    have hle : t₀ ≤ t₀ + k := by omega
    rw [← Nat.add_assoc, Finset.sum_Ico_succ_top hle]
    have hih := ih (by omega) (by omega)
    have hx_mem : stateRollout (fun _ ↦ f) x₀ u (t₀ + k) ∈ Xset := htraj.1 (t₀ + k) (by omega)
    have hnext_mem : f (stateRollout (fun _ ↦ f) x₀ u (t₀ + k)) (u (t₀ + k)) ∈ Xset := by
      simpa only [← stateRollout_succ] using htraj.1 (t₀ + k + 1) (by omega)
    have huy := htraj.2 (t₀ + k) (by omega)
    have h1 := hstep _ hx_mem _ huy.1 hnext_mem (by simpa [rolledOutOutput_apply] using huy.2)
    rw [stateRollout_succ, rolledOutOutput_apply]
    linarith

/-- One-step sufficient condition for `HasDiscreteStorageFunction`: if `S ≥ 0` on `Xset` and
`S (f x u) - S x ≤ w u (h x u)` on all feasible one-step transitions, then `S` is a discrete
storage function. -/
theorem hasDiscreteStorageFunction_of_step {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ}
    (hSnneg : ∀ x ∈ Xset, 0 ≤ S x)
    (hstep : ∀ x ∈ Xset, ∀ u ∈ Uset, f x u ∈ Xset → h x u ∈ Yset → S (f x u) - S x ≤ w u (h x u)) :
    HasDiscreteStorageFunction f h Xset Uset Yset w S :=
  ⟨hSnneg, fun _ _ hu _ t₁ ht ↦
    hasDiscreteTrajectory_dissipation_of_step hstep (hu.isDiscreteAdmissibleTrajectory t₁) ht
      le_rfl⟩

private lemma exists_admissible_seq_of_viability {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y}
    (hviab : ∀ x ∈ Xset, ∃ u ∈ Uset, f x u ∈ Xset ∧ h x u ∈ Yset)
    {x : X} (hx : x ∈ Xset) {u₀ : U} (hu₀ : u₀ ∈ Uset) (hfx : f x u₀ ∈ Xset)
    (hy : h x u₀ ∈ Yset) :
    ∃ u : ℕ → U, IsDiscreteAdmissibleInput f h Xset Uset Yset x u ∧ u 0 = u₀ := by
  classical
  let pickU : X → U := fun z ↦ if hz : z ∈ Xset then (hviab z hz).choose else u₀
  let stepPair : X × U → X × U := fun p ↦ (f p.1 p.2, pickU (f p.1 p.2))
  let seq : ℕ → X × U := Nat.rec (x, u₀) (fun _ p ↦ stepPair p)
  let u : ℕ → U := fun t ↦ (seq t).2
  have hinv : ∀ t : ℕ, (seq t).1 = stateRollout (fun _ ↦ f) x u t ∧ (seq t).1 ∈ Xset ∧
      u t ∈ Uset ∧ f (seq t).1 (u t) ∈ Xset ∧ h (seq t).1 (u t) ∈ Yset := by
    intro t
    induction t with
    | zero => exact ⟨rfl, hx, hu₀, hfx, hy⟩
    | succ t ih =>
      obtain ⟨hroll, _, _, hnext, _⟩ := ih
      have hstate : (seq (t + 1)).1 = stateRollout (fun _ ↦ f) x u (t + 1) := by
        change f (seq t).1 (seq t).2 = f (stateRollout (fun _ ↦ f) x u t) (u t)
        rw [hroll]
      have hu_eq : u (t + 1) = (hviab _ hnext).choose := by
        change pickU (f (seq t).1 (u t)) = _
        dsimp only [pickU]
        split_ifs
        rfl
      have hspec := (hviab (f (seq t).1 (u t)) hnext).choose_spec
      refine ⟨hstate, hnext, ?_, ?_, ?_⟩
      · rw [hu_eq]; exact hspec.1
      · change f (f (seq t).1 (u t)) (u (t + 1)) ∈ Xset
        rw [hu_eq]; exact hspec.2.1
      · change h (f (seq t).1 (u t)) (u (t + 1)) ∈ Yset
        rw [hu_eq]; exact hspec.2.2
  refine ⟨u, fun t ↦ ?_, rfl⟩
  obtain ⟨hroll, hxm, hum, _, hym⟩ := hinv t
  refine ⟨hroll ▸ hxm, hum, ?_⟩
  rw [rolledOutOutput_apply, ← hroll]
  exact hym

/-- One-step equivalence for `HasDiscreteStorageFunction` under a viability assumption ensuring
every feasible state admits at least one feasible continuation. -/
theorem hasDiscreteStorageFunction_iff_step {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ}
    (hviab : ∀ x ∈ Xset, ∃ u ∈ Uset, f x u ∈ Xset ∧ h x u ∈ Yset) :
    HasDiscreteStorageFunction f h Xset Uset Yset w S ↔
      (∀ x ∈ Xset, 0 ≤ S x) ∧
        ∀ x ∈ Xset, ∀ u ∈ Uset, f x u ∈ Xset → h x u ∈ Yset → S (f x u) - S x ≤ w u (h x u) := by
  refine ⟨fun hS ↦ ⟨hS.1, fun x hx u₀ hu₀ hfx hy ↦ ?_⟩,
    fun ⟨hnneg, hstep⟩ ↦ hasDiscreteStorageFunction_of_step hnneg hstep⟩
  obtain ⟨u, hadm, hu0⟩ := exists_admissible_seq_of_viability hviab hx hu₀ hfx hy
  have h01 := hS.2 x u hadm 0 1 (Nat.zero_le 1)
  simpa [hu0, Nat.Ico_zero_eq_range, Finset.sum_range_one] using h01

/-- Unconditional one-step characterization of `HasDiscreteStorageFunction` on
`(univ, univ, univ)`. -/
theorem hasDiscreteStorageFunction_univ_iff_step {f : X → U → X} {h : X → U → Y} {w : U → Y → ℝ}
    {S : X → ℝ} :
    HasDiscreteStorageFunction f h univ univ univ w S ↔
      (∀ x, 0 ≤ S x) ∧ ∀ x u, S (f x u) - S x ≤ w u (h x u) := by
  refine ⟨fun hS ↦ ⟨fun x ↦ hS.1 x (mem_univ x), fun x u₀ ↦ ?_⟩, fun ⟨hnneg, hstep⟩ ↦
    hasDiscreteStorageFunction_of_step (fun x _ ↦ hnneg x) fun x _ u _ _ _ ↦ hstep x u⟩
  have h01 := hS.2 x (fun _ ↦ u₀) (isDiscreteAdmissibleInput_univ f h x (fun _ ↦ u₀)) 0 1
    (Nat.zero_le 1)
  simpa [Nat.Ico_zero_eq_range, Finset.sum_range_one] using h01

/-- `(f, h)` is discrete-time dissipative with respect to supply rate `w` on `(Xset, Uset, Yset)`
when it admits a discrete storage function. -/
def IsDiscreteDissipative (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (w : U → Y → ℝ) : Prop :=
  ∃ S, HasDiscreteStorageFunction f h Xset Uset Yset w S

theorem isDiscreteDissipative_def (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (w : U → Y → ℝ) :
    IsDiscreteDissipative f h Xset Uset Yset w =
      ∃ S, HasDiscreteStorageFunction f h Xset Uset Yset w S := by
  rfl

@[grind =]
theorem isDiscreteDissipative_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {w : U → Y → ℝ} :
    IsDiscreteDissipative f h Xset Uset Yset w ↔
      ∃ S, HasDiscreteStorageFunction f h Xset Uset Yset w S := by
  rfl

/-- Promote an explicit discrete storage function to `IsDiscreteDissipative`. -/
theorem HasDiscreteStorageFunction.isDiscreteDissipative {f : X → U → X} {h : X → U → Y}
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ}
    (hS : HasDiscreteStorageFunction f h Xset Uset Yset w S) :
    IsDiscreteDissipative f h Xset Uset Yset w :=
  ⟨S, hS⟩

/-- The set of extractable energy values `-∑ t ∈ Finset.Ico 0 t₁, w (u t) (y t)` over all
admissible discrete-time inputs `u` starting at `x₀` and horizons `t₁ : ℕ`. -/
def discreteAvailableStorageSet (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (w : U → Y → ℝ) (x₀ : X) : Set ℝ :=
  {r : ℝ | ∃ u t₁, IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u ∧
    r = -∑ t ∈ Finset.Ico 0 t₁, w (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t)}

theorem discreteAvailableStorageSet_def (f : X → U → X) (h : X → U → Y) (Xset : Set X)
    (Uset : Set U) (Yset : Set Y) (w : U → Y → ℝ) (x₀ : X) :
    discreteAvailableStorageSet f h Xset Uset Yset w x₀ =
      {r : ℝ | ∃ u t₁, IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u ∧
        r = -∑ t ∈ Finset.Ico 0 t₁, w (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t)} := by
  rfl

@[grind =]
theorem mem_discreteAvailableStorageSet_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {x₀ : X} {r : ℝ} :
    r ∈ discreteAvailableStorageSet f h Xset Uset Yset w x₀ ↔
      ∃ u t₁, IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u ∧
        r = -∑ t ∈ Finset.Ico 0 t₁, w (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t) := by
  rfl

/-- Discrete-time available storage `Sₐ(x₀) := sSup (discreteAvailableStorageSet ... x₀)`. -/
noncomputable def discreteAvailableStorage (f : X → U → X) (h : X → U → Y) (Xset : Set X)
    (Uset : Set U) (Yset : Set Y) (w : U → Y → ℝ) (x₀ : X) : ℝ :=
  sSup (discreteAvailableStorageSet f h Xset Uset Yset w x₀)

theorem discreteAvailableStorage_def (f : X → U → X) (h : X → U → Y) (Xset : Set X)
    (Uset : Set U) (Yset : Set Y) (w : U → Y → ℝ) (x₀ : X) :
    discreteAvailableStorage f h Xset Uset Yset w x₀ =
      sSup (discreteAvailableStorageSet f h Xset Uset Yset w x₀) := by
  rfl

/-- Any admissible input `u` starting at `x₀` witnesses `0 ∈ discreteAvailableStorageSet ... x₀`
via horizon `t₁ = 0`. -/
theorem zero_mem_discreteAvailableStorageSet {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} (w : U → Y → ℝ) {x₀ : X}
    (hu : ∃ u, IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u) :
    0 ∈ discreteAvailableStorageSet f h Xset Uset Yset w x₀ := by
  obtain ⟨u, hadm⟩ := hu
  exact ⟨u, 0, hadm, by simp⟩

/-- If `discreteAvailableStorageSet ... x₀` is nonempty, then `0` belongs to it. -/
theorem zero_mem_discreteAvailableStorageSet_of_nonempty {f : X → U → X} {h : X → U → Y}
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {x₀ : X}
    (hne : (discreteAvailableStorageSet f h Xset Uset Yset w x₀).Nonempty) :
    0 ∈ discreteAvailableStorageSet f h Xset Uset Yset w x₀ := by
  obtain ⟨_, u, _, hadm, _⟩ := hne
  exact zero_mem_discreteAvailableStorageSet w ⟨u, hadm⟩

/-- An equilibrium `(x₀, u₀)` inside `(Xset, Uset, Yset)` witnesses
`0 ∈ discreteAvailableStorageSet ... x₀`. -/
theorem zero_mem_discreteAvailableStorageSet_of_eq {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} (w : U → Y → ℝ) {x₀ : X} (hx₀ : x₀ ∈ Xset)
    (hu₀ : ∃ u₀ ∈ Uset, f x₀ u₀ = x₀ ∧ h x₀ u₀ ∈ Yset) :
    0 ∈ discreteAvailableStorageSet f h Xset Uset Yset w x₀ := by
  obtain ⟨u₀, hu₀m, hfix, hy₀m⟩ := hu₀
  exact zero_mem_discreteAvailableStorageSet w
    ⟨fun _ ↦ u₀, isDiscreteAdmissibleInput_of_eq hx₀ hu₀m hfix hy₀m⟩

/-- Discrete available storage is nonnegative whenever `0 ∈ discreteAvailableStorageSet`. -/
theorem discreteAvailableStorage_nonneg_of_zero_mem {f : X → U → X} {h : X → U → Y}
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {x₀ : X}
    (h0 : 0 ∈ discreteAvailableStorageSet f h Xset Uset Yset w x₀) :
    0 ≤ discreteAvailableStorage f h Xset Uset Yset w x₀ := by
  by_cases hbdd : BddAbove (discreteAvailableStorageSet f h Xset Uset Yset w x₀)
  · exact le_csSup hbdd h0
  · exact (Real.sSup_of_not_bddAbove hbdd).ge

/-- Discrete available storage is nonnegative whenever `x₀` admits an admissible input. -/
theorem discreteAvailableStorage_nonneg {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} (w : U → Y → ℝ) {x₀ : X}
    (hu : ∃ u, IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u) :
    0 ≤ discreteAvailableStorage f h Xset Uset Yset w x₀ :=
  discreteAvailableStorage_nonneg_of_zero_mem (zero_mem_discreteAvailableStorageSet w hu)

/-- Every discrete storage function `S` bounds `discreteAvailableStorageSet ... x₀` above. -/
theorem bddAbove_discreteAvailableStorageSet_of_hasDiscreteStorageFunction {f : X → U → X}
    {h : X → U → Y} {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ}
    (hS : HasDiscreteStorageFunction f h Xset Uset Yset w S) {x₀ : X} :
    BddAbove (discreteAvailableStorageSet f h Xset Uset Yset w x₀) := by
  refine ⟨S x₀, fun r hr ↦ ?_⟩
  obtain ⟨u, t₁, hadm, rfl⟩ := hr
  have hS₁ : 0 ≤ S (stateRollout (fun _ ↦ f) x₀ u t₁) := hS.1 _ (hadm.state_mem t₁)
  have hdiss := hS.2 x₀ u hadm 0 t₁ (Nat.zero_le t₁)
  rw [stateRollout_zero] at hdiss
  linarith

/-- Discrete available storage is pointwise bounded above by any storage function `S`. -/
theorem discreteAvailableStorage_le_storage {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {S : X → ℝ}
    (hS : HasDiscreteStorageFunction f h Xset Uset Yset w S) {x₀ : X}
    (hne : (discreteAvailableStorageSet f h Xset Uset Yset w x₀).Nonempty) :
    discreteAvailableStorage f h Xset Uset Yset w x₀ ≤ S x₀ := by
  refine csSup_le hne fun r hr ↦ ?_
  obtain ⟨u, t₁, hadm, rfl⟩ := hr
  have hS₁ : 0 ≤ S (stateRollout (fun _ ↦ f) x₀ u t₁) := hS.1 _ (hadm.state_mem t₁)
  have hdiss := hS.2 x₀ u hadm 0 t₁ (Nat.zero_le t₁)
  rw [stateRollout_zero] at hdiss
  linarith

private lemma discreteAvailableStorage_dissipation_le {f : X → U → X} {h : X → U → Y}
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} {x₀ : X} {u : ℕ → U}
    (hu : IsDiscreteAdmissibleInput f h Xset Uset Yset x₀ u) {t₀ t₁ : ℕ} (ht₀₁ : t₀ ≤ t₁)
    (hne₁ : (discreteAvailableStorageSet f h Xset Uset Yset w
      (stateRollout (fun _ ↦ f) x₀ u t₁)).Nonempty)
    (hbdd₀ : BddAbove (discreteAvailableStorageSet f h Xset Uset Yset w
      (stateRollout (fun _ ↦ f) x₀ u t₀))) :
    discreteAvailableStorage f h Xset Uset Yset w (stateRollout (fun _ ↦ f) x₀ u t₁) -
      discreteAvailableStorage f h Xset Uset Yset w (stateRollout (fun _ ↦ f) x₀ u t₀) ≤
        ∑ t ∈ Finset.Ico t₀ t₁, w (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t) := by
  have hle : discreteAvailableStorage f h Xset Uset Yset w (stateRollout (fun _ ↦ f) x₀ u t₁) ≤
      discreteAvailableStorage f h Xset Uset Yset w (stateRollout (fun _ ↦ f) x₀ u t₀) +
        ∑ t ∈ Finset.Ico t₀ t₁,
          w (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t) := by
    refine csSup_le hne₁ fun r hr ↦ ?_
    obtain ⟨u₂, T, hu₂, rfl⟩ := hr
    let d : ℕ := t₁ - t₀
    let u₁ : ℕ → U := fun k ↦ u (t₀ + k)
    let uCat : ℕ → U := fun k ↦ if k < d then u₁ k else u₂ (k - d)
    let x₀' : X := stateRollout (fun _ ↦ f) x₀ u t₀
    have hu₁ : IsDiscreteAdmissibleInput f h Xset Uset Yset x₀' u₁ := hu.shift t₀
    have hx₁ : stateRollout (fun _ ↦ f) x₀' u₁ d = stateRollout (fun _ ↦ f) x₀ u t₁ := by
      dsimp only [x₀', u₁]
      rw [← stateRollout_add (fun _ ↦ f) x₀ u t₀ d, show t₀ + d = t₁ by omega]
    have huCat : IsDiscreteAdmissibleInput f h Xset Uset Yset x₀' uCat := by
      refine hu₁.concat d ?_
      rw [hx₁]
      exact hu₂
    have hmem : -∑ k ∈ Finset.Ico 0 (d + T),
        w (uCat k) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀' uCat k) ∈
          discreteAvailableStorageSet f h Xset Uset Yset w x₀' :=
      ⟨uCat, d + T, huCat, rfl⟩
    have hsup₀ := le_csSup hbdd₀ hmem
    have hsplit : ∑ k ∈ Finset.Ico 0 (d + T),
        w (uCat k) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀' uCat k) =
        (∑ k ∈ Finset.Ico 0 d, w (uCat k) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀' uCat k)) +
          ∑ j ∈ Finset.Ico 0 T,
            w (uCat (d + j)) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀' uCat (d + j)) := by
      rw [← Finset.sum_Ico_consecutive _ (Nat.zero_le d) (Nat.le_add_right d T)]
      congr 1
      have himage : Finset.Ico d (d + T) = (Finset.Ico 0 T).image (fun j ↦ d + j) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_image]; constructor
        · intro ⟨h1, h2⟩; exact ⟨k - d, ⟨Nat.zero_le _, by omega⟩, by omega⟩
        · rintro ⟨j, ⟨_, h2⟩, rfl⟩; exact ⟨Nat.le_add_right d j, by omega⟩
      rw [himage, Finset.sum_image]
      intro a _ b _ hab
      exact Nat.add_left_cancel hab
    have hsum1 : ∑ k ∈ Finset.Ico 0 d,
        w (uCat k) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀' uCat k) =
        ∑ t ∈ Finset.Ico t₀ t₁, w (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t) := by
      have himage : Finset.Ico t₀ t₁ = (Finset.Ico 0 d).image (fun k ↦ t₀ + k) := by
        ext t; simp only [Finset.mem_Ico, Finset.mem_image]; constructor
        · intro ⟨h1, h2⟩; exact ⟨t - t₀, ⟨Nat.zero_le _, by omega⟩, by omega⟩
        · rintro ⟨k, ⟨_, h2⟩, rfl⟩; exact ⟨Nat.le_add_right t₀ k, by omega⟩
      rw [himage, Finset.sum_image (fun a _ b _ hab ↦ Nat.add_left_cancel hab)]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkd : k < d := (Finset.mem_Ico.mp hk).2
      rw [show uCat k = u (t₀ + k) by simp [uCat, u₁, hkd],
        rolledOutOutput_concat_lt f h x₀' u₁ u₂ d k hkd]
      dsimp only [x₀', u₁]
      rw [rolledOutOutput_apply, rolledOutOutput_apply, ← stateRollout_add (fun _ ↦ f) x₀ u t₀ k]
    have hsum2 : ∑ j ∈ Finset.Ico 0 T,
        w (uCat (d + j)) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀' uCat (d + j)) =
        ∑ j ∈ Finset.Ico 0 T,
          w (u₂ j) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f)
            (stateRollout (fun _ ↦ f) x₀ u t₁) u₂ j) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hn : ¬ d + j < d := by omega
      rw [show uCat (d + j) = u₂ j by simp [uCat, hn],
        rolledOutOutput_concat_add f h x₀' u₁ u₂ d j, hx₁]
    rw [hsplit, hsum1, hsum2] at hsup₀
    simp only [discreteAvailableStorage_def]
    linarith
  linarith

/-- Willems's theorem in discrete time: if `discreteAvailableStorageSet ... x` is nonempty and
bounded above for every `x ∈ Xset`, then `discreteAvailableStorage` is a storage function. -/
theorem hasDiscreteStorageFunction_discreteAvailableStorage {f : X → U → X} {h : X → U → Y}
    {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ}
    (hdom : ∀ x ∈ Xset, (discreteAvailableStorageSet f h Xset Uset Yset w x).Nonempty ∧
      BddAbove (discreteAvailableStorageSet f h Xset Uset Yset w x)) :
    HasDiscreteStorageFunction f h Xset Uset Yset w
      (discreteAvailableStorage f h Xset Uset Yset w) := by
  refine ⟨fun x hx ↦ le_csSup (hdom x hx).2
    (zero_mem_discreteAvailableStorageSet_of_nonempty (hdom x hx).1),
    fun x₀ u hu t₀ t₁ ht₀₁ ↦ ?_⟩
  exact discreteAvailableStorage_dissipation_le hu ht₀₁
    (hdom _ (hu.state_mem t₁)).1 (hdom _ (hu.state_mem t₀)).2

/-- Unconditionally, if `(f, h)` is discrete-time dissipative with respect to `w`, then
`discreteAvailableStorage` is itself a discrete storage function. -/
theorem hasDiscreteStorageFunction_discreteAvailableStorage_of_isDiscreteDissipative
    {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ}
    (hd : IsDiscreteDissipative f h Xset Uset Yset w) :
    HasDiscreteStorageFunction f h Xset Uset Yset w
      (discreteAvailableStorage f h Xset Uset Yset w) := by
  obtain ⟨S₀, hS₀⟩ := hd
  refine ⟨fun x _ ↦ ?_, fun x₀ u hu t₀ t₁ ht₀₁ ↦ ?_⟩
  · by_cases hne : (discreteAvailableStorageSet f h Xset Uset Yset w x).Nonempty
    · exact discreteAvailableStorage_nonneg_of_zero_mem
        (zero_mem_discreteAvailableStorageSet_of_nonempty hne)
    · simp [discreteAvailableStorage_def, Set.not_nonempty_iff_eq_empty.mp hne]
  · exact discreteAvailableStorage_dissipation_le hu ht₀₁
      ⟨0, zero_mem_discreteAvailableStorageSet w ⟨fun k ↦ u (t₁ + k), hu.shift t₁⟩⟩
      (bddAbove_discreteAvailableStorageSet_of_hasDiscreteStorageFunction hS₀)

private lemma exists_discreteStorage_zero_iff_isDiscreteDissipative [Zero X] {f : X → U → X}
    {h : X → U → Y} {Xset : Set X} {Uset : Set U} {Yset : Set Y} {w : U → Y → ℝ} :
    (∃ S, S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset w S) ↔
      IsDiscreteDissipative f h Xset Uset Yset w ∧
        ∀ u t₁, IsDiscreteAdmissibleInput f h Xset Uset Yset 0 u →
          0 ≤ ∑ t ∈ Finset.Ico 0 t₁, w (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) 0 u t) := by
  constructor
  · rintro ⟨S, hS0, hS⟩
    refine ⟨hS.isDiscreteDissipative, fun u t₁ hu ↦ ?_⟩
    have hS₁ : 0 ≤ S (stateRollout (fun _ ↦ f) 0 u t₁) := hS.1 _ (hu.state_mem t₁)
    have hdiss := hS.2 0 u hu 0 t₁ (Nat.zero_le t₁)
    rw [stateRollout_zero, hS0, sub_zero] at hdiss
    exact hS₁.trans hdiss
  · rintro ⟨hd, hzero⟩
    refine ⟨discreteAvailableStorage f h Xset Uset Yset w, ?_,
      hasDiscreteStorageFunction_discreteAvailableStorage_of_isDiscreteDissipative hd⟩
    by_cases hne : (discreteAvailableStorageSet f h Xset Uset Yset w 0).Nonempty
    · refine le_antisymm ?_ (discreteAvailableStorage_nonneg_of_zero_mem
        (zero_mem_discreteAvailableStorageSet_of_nonempty hne))
      refine csSup_le hne fun r hr ↦ ?_
      obtain ⟨u, t₁, hu, rfl⟩ := hr
      exact neg_nonpos.mpr (hzero u t₁ hu)
    · simp [discreteAvailableStorage_def, Set.not_nonempty_iff_eq_empty.mp hne]

end DiscreteDissipativity

/-! ### 3. Discrete system indices -/

section DiscreteSystemIndices

section DiscreteL2Gain

variable {X U Y : Type*} [Zero X] [SeminormedAddCommGroup U] [SeminormedAddCommGroup Y]

/-- `S` certifies discrete-time `L₂`-gain `γ` for `(f, h)` on `(Xset, Uset, Yset)` when
`0 ≤ γ`, `S 0 = 0`, and `S` is a discrete storage function for `l2GainSupplyRate γ`. -/
def HasDiscreteL2GainStorage (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (γ : ℝ) (S : X → ℝ) : Prop :=
  0 ≤ γ ∧ S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset (l2GainSupplyRate γ) S

theorem hasDiscreteL2GainStorage_def (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (γ : ℝ) (S : X → ℝ) :
    HasDiscreteL2GainStorage f h Xset Uset Yset γ S =
      (0 ≤ γ ∧ S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset (l2GainSupplyRate γ) S) := by
  rfl

@[grind =]
theorem hasDiscreteL2GainStorage_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {γ : ℝ} {S : X → ℝ} :
    HasDiscreteL2GainStorage f h Xset Uset Yset γ S ↔
      0 ≤ γ ∧ S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset (l2GainSupplyRate γ) S := by
  rfl

/-- `(f, h)` has discrete-time `L₂`-gain `γ` on `(Xset, Uset, Yset)` when it admits a discrete
`L₂`-gain storage function for `γ`. -/
def HasDiscreteL2Gain (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U) (Yset : Set Y)
    (γ : ℝ) : Prop :=
  ∃ S, HasDiscreteL2GainStorage f h Xset Uset Yset γ S

theorem hasDiscreteL2Gain_def (f : X → U → X) (h : X → U → Y) (Xset : Set X) (Uset : Set U)
    (Yset : Set Y) (γ : ℝ) :
    HasDiscreteL2Gain f h Xset Uset Yset γ =
      ∃ S, HasDiscreteL2GainStorage f h Xset Uset Yset γ S := by
  rfl

@[grind =]
theorem hasDiscreteL2Gain_iff {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {γ : ℝ} :
    HasDiscreteL2Gain f h Xset Uset Yset γ ↔
      ∃ S, HasDiscreteL2GainStorage f h Xset Uset Yset γ S := by
  rfl

/-- Promote an explicit `HasDiscreteL2GainStorage` certificate to `HasDiscreteL2Gain`. -/
theorem HasDiscreteL2GainStorage.hasDiscreteL2Gain {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {γ : ℝ} {S : X → ℝ}
    (hS : HasDiscreteL2GainStorage f h Xset Uset Yset γ S) :
    HasDiscreteL2Gain f h Xset Uset Yset γ :=
  ⟨S, hS⟩

/-- Every discrete system with `L₂`-gain `γ` is dissipative for `l2GainSupplyRate γ`. -/
theorem HasDiscreteL2Gain.isDiscreteDissipative {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {γ : ℝ} (hg : HasDiscreteL2Gain f h Xset Uset Yset γ) :
    IsDiscreteDissipative f h Xset Uset Yset (l2GainSupplyRate γ) :=
  let ⟨S, hS⟩ := hg; ⟨S, hS.2.2⟩

/-- Equivalence between `HasDiscreteL2Gain` and discrete dissipativity for `l2GainSupplyRate γ`
together with `0 ≤ γ` and zero-initial-state supply nonnegativity. -/
theorem hasDiscreteL2Gain_iff_isDiscreteDissipative {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {γ : ℝ} :
    HasDiscreteL2Gain f h Xset Uset Yset γ ↔
      0 ≤ γ ∧ IsDiscreteDissipative f h Xset Uset Yset (l2GainSupplyRate γ) ∧
        ∀ u t₁, IsDiscreteAdmissibleInput f h Xset Uset Yset 0 u →
          0 ≤ ∑ t ∈ Finset.Ico 0 t₁,
            l2GainSupplyRate γ (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) 0 u t) := by
  constructor
  · rintro ⟨S, hγ, hS0, hS⟩
    exact ⟨hγ, exists_discreteStorage_zero_iff_isDiscreteDissipative.mp ⟨S, hS0, hS⟩⟩
  · rintro ⟨hγ, hd, hzero⟩
    obtain ⟨S, hS0, hS⟩ := exists_discreteStorage_zero_iff_isDiscreteDissipative.mpr ⟨hd, hzero⟩
    exact ⟨S, hγ, hS0, hS⟩

/-- Monotonicity of `HasDiscreteL2GainStorage` in `γ` (`γ₁ ≤ γ₂`). -/
theorem HasDiscreteL2GainStorage.mono {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {γ₁ γ₂ : ℝ} {S : X → ℝ}
    (hS : HasDiscreteL2GainStorage f h Xset Uset Yset γ₁ S) (hγ : γ₁ ≤ γ₂) :
    HasDiscreteL2GainStorage f h Xset Uset Yset γ₂ S := by
  refine ⟨hS.1.trans hγ, hS.2.1, hS.2.2.1, fun x₀ u hu t₀ t₁ ht₀₁ ↦ ?_⟩
  refine (hS.2.2.2 x₀ u hu t₀ t₁ ht₀₁).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  exact l2GainSupplyRate_mono hS.1 hγ (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t)

/-- Monotonicity of `HasDiscreteL2Gain` in `γ` (`γ₁ ≤ γ₂`). -/
theorem HasDiscreteL2Gain.mono {f : X → U → X} {h : X → U → Y} {Xset : Set X} {Uset : Set U}
    {Yset : Set Y} {γ₁ γ₂ : ℝ} (hg : HasDiscreteL2Gain f h Xset Uset Yset γ₁) (hγ : γ₁ ≤ γ₂) :
    HasDiscreteL2Gain f h Xset Uset Yset γ₂ :=
  let ⟨S, hS⟩ := hg; ⟨S, hS.mono hγ⟩

/-- One-step sufficient condition for `HasDiscreteL2GainStorage`. -/
theorem hasDiscreteL2GainStorage_of_step {f : X → U → X} {h : X → U → Y} {Xset : Set X}
    {Uset : Set U} {Yset : Set Y} {γ : ℝ} {S : X → ℝ} (hγ : 0 ≤ γ) (hS0 : S 0 = 0)
    (hSnneg : ∀ x ∈ Xset, 0 ≤ S x)
    (hstep : ∀ x ∈ Xset, ∀ u ∈ Uset, f x u ∈ Xset → h x u ∈ Yset →
      S (f x u) - S x ≤ γ ^ 2 * ‖u‖ ^ 2 - ‖h x u‖ ^ 2) :
    HasDiscreteL2GainStorage f h Xset Uset Yset γ S :=
  ⟨hγ, hS0, hasDiscreteStorageFunction_of_step hSnneg fun x hx u hu hfx hy ↦
    by simpa only [l2GainSupplyRate_apply] using hstep x hx u hu hfx hy⟩

end DiscreteL2Gain

section DiscretePassivityIndices

variable {X U : Type*} [Zero X] [SeminormedAddCommGroup U] [InnerProductSpace ℝ U]

/-- `S` certifies discrete-time passivity for `(f, h)` on `(Xset, Uset, Yset)` when `S 0 = 0` and
`S` is a discrete storage function for `passivitySupplyRate`. -/
def IsDiscretePassiveStorage (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U)
    (S : X → ℝ) : Prop :=
  S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset passivitySupplyRate' S

theorem isDiscretePassiveStorage_def (f : X → U → X) (h : X → U → U) (Xset : Set X)
    (Uset Yset : Set U) (S : X → ℝ) :
    IsDiscretePassiveStorage f h Xset Uset Yset S =
      (S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset passivitySupplyRate' S) := by
  rfl

@[simp, grind =]
theorem isDiscretePassiveStorage_iff {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {S : X → ℝ} :
    IsDiscretePassiveStorage f h Xset Uset Yset S ↔
      S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset passivitySupplyRate' S := by
  rfl

/-- `(f, h)` is discrete-time passive on `(Xset, Uset, Yset)` when it admits a discrete passivity
storage function. -/
def IsDiscretePassive (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U) : Prop :=
  ∃ S, IsDiscretePassiveStorage f h Xset Uset Yset S

theorem isDiscretePassive_def (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U) :
    IsDiscretePassive f h Xset Uset Yset = ∃ S, IsDiscretePassiveStorage f h Xset Uset Yset S := by
  rfl

@[grind =]
theorem isDiscretePassive_iff {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} :
    IsDiscretePassive f h Xset Uset Yset ↔ ∃ S, IsDiscretePassiveStorage f h Xset Uset Yset S := by
  rfl

/-- Promote an explicit `IsDiscretePassiveStorage` certificate to `IsDiscretePassive`. -/
theorem IsDiscretePassiveStorage.isDiscretePassive {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {S : X → ℝ} (hS : IsDiscretePassiveStorage f h Xset Uset Yset S) :
    IsDiscretePassive f h Xset Uset Yset :=
  ⟨S, hS⟩

/-- Every discrete passive system is discrete dissipative for `passivitySupplyRate`. -/
theorem IsDiscretePassive.isDiscreteDissipative {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} (hp : IsDiscretePassive f h Xset Uset Yset) :
    IsDiscreteDissipative f h Xset Uset Yset passivitySupplyRate' :=
  let ⟨S, hS⟩ := hp; ⟨S, hS.2⟩

/-- Equivalence between `IsDiscretePassive` and discrete dissipativity for `passivitySupplyRate`
together with zero-initial-state supply nonnegativity. -/
theorem isDiscretePassive_iff_isDiscreteDissipative {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} :
    IsDiscretePassive f h Xset Uset Yset ↔
      IsDiscreteDissipative f h Xset Uset Yset passivitySupplyRate' ∧
        ∀ u t₁, IsDiscreteAdmissibleInput f h Xset Uset Yset 0 u →
          0 ≤ ∑ t ∈ Finset.Ico 0 t₁,
            passivitySupplyRate' (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) 0 u t) :=
  exists_discreteStorage_zero_iff_isDiscreteDissipative

/-- One-step sufficient condition for `IsDiscretePassiveStorage`. -/
theorem isDiscretePassiveStorage_of_step {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {S : X → ℝ} (hS0 : S 0 = 0) (hSnneg : ∀ x ∈ Xset, 0 ≤ S x)
    (hstep : ∀ x ∈ Xset, ∀ u ∈ Uset, f x u ∈ Xset → h x u ∈ Yset →
      S (f x u) - S x ≤ inner ℝ u (h x u)) :
    IsDiscretePassiveStorage f h Xset Uset Yset S :=
  ⟨hS0, hasDiscreteStorageFunction_of_step hSnneg fun x hx u hu hfx hy ↦
    by simpa only [passivitySupplyRate_apply'] using hstep x hx u hu hfx hy⟩

/-- `S` certifies discrete input-feedforward passivity (IFP) with index `ν` when `S 0 = 0` and
`S` is a discrete storage function for `ifpSupplyRate ν`. -/
def HasDiscreteIFPStorage (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U)
    (ν : ℝ) (S : X → ℝ) : Prop :=
  S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset (ifpSupplyRate ν) S

theorem hasDiscreteIFPStorage_def (f : X → U → X) (h : X → U → U) (Xset : Set X)
    (Uset Yset : Set U) (ν : ℝ) (S : X → ℝ) :
    HasDiscreteIFPStorage f h Xset Uset Yset ν S =
      (S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset (ifpSupplyRate ν) S) := by
  rfl

@[simp, grind =]
theorem hasDiscreteIFPStorage_iff {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ν : ℝ} {S : X → ℝ} :
    HasDiscreteIFPStorage f h Xset Uset Yset ν S ↔
      S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset (ifpSupplyRate ν) S := by
  rfl

/-- `(f, h)` has discrete input-feedforward passivity index `ν` on `(Xset, Uset, Yset)`. -/
def HasDiscreteIFP (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U)
    (ν : ℝ) : Prop :=
  ∃ S, HasDiscreteIFPStorage f h Xset Uset Yset ν S

theorem hasDiscreteIFP_def (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U)
    (ν : ℝ) :
    HasDiscreteIFP f h Xset Uset Yset ν = ∃ S, HasDiscreteIFPStorage f h Xset Uset Yset ν S := by
  rfl

@[grind =]
theorem hasDiscreteIFP_iff {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ν : ℝ} :
    HasDiscreteIFP f h Xset Uset Yset ν ↔ ∃ S, HasDiscreteIFPStorage f h Xset Uset Yset ν S := by
  rfl

/-- Promote an explicit `HasDiscreteIFPStorage` certificate to `HasDiscreteIFP`. -/
theorem HasDiscreteIFPStorage.hasDiscreteIFP {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ν : ℝ} {S : X → ℝ} (hS : HasDiscreteIFPStorage f h Xset Uset Yset ν S) :
    HasDiscreteIFP f h Xset Uset Yset ν :=
  ⟨S, hS⟩

/-- Every discrete system with IFP index `ν` is discrete dissipative for `ifpSupplyRate ν`. -/
theorem HasDiscreteIFP.isDiscreteDissipative {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ν : ℝ} (hifp : HasDiscreteIFP f h Xset Uset Yset ν) :
    IsDiscreteDissipative f h Xset Uset Yset (ifpSupplyRate ν) :=
  let ⟨S, hS⟩ := hifp; ⟨S, hS.2⟩

/-- Equivalence between `HasDiscreteIFP` and discrete dissipativity for `ifpSupplyRate ν` together
with zero-initial-state supply nonnegativity. -/
theorem hasDiscreteIFP_iff_isDiscreteDissipative {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ν : ℝ} :
    HasDiscreteIFP f h Xset Uset Yset ν ↔
      IsDiscreteDissipative f h Xset Uset Yset (ifpSupplyRate ν) ∧
        ∀ u t₁, IsDiscreteAdmissibleInput f h Xset Uset Yset 0 u →
          0 ≤ ∑ t ∈ Finset.Ico 0 t₁,
            ifpSupplyRate ν (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) 0 u t) :=
  exists_discreteStorage_zero_iff_isDiscreteDissipative

/-- Monotonicity of `HasDiscreteIFPStorage` in `ν` (`ν₁ ≤ ν₂`). -/
theorem HasDiscreteIFPStorage.mono {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ν₁ ν₂ : ℝ} {S : X → ℝ}
    (hS : HasDiscreteIFPStorage f h Xset Uset Yset ν₂ S) (hν : ν₁ ≤ ν₂) :
    HasDiscreteIFPStorage f h Xset Uset Yset ν₁ S := by
  refine ⟨hS.1, hS.2.1, fun x₀ u hu t₀ t₁ ht₀₁ ↦ ?_⟩
  refine (hS.2.2 x₀ u hu t₀ t₁ ht₀₁).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  exact ifpSupplyRate_mono hν (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t)

/-- Monotonicity of `HasDiscreteIFP` in `ν` (`ν₁ ≤ ν₂`). -/
theorem HasDiscreteIFP.mono {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ν₁ ν₂ : ℝ} (hifp : HasDiscreteIFP f h Xset Uset Yset ν₂) (hν : ν₁ ≤ ν₂) :
    HasDiscreteIFP f h Xset Uset Yset ν₁ :=
  let ⟨S, hS⟩ := hifp; ⟨S, hS.mono hν⟩

/-- Discrete IFP storage with index `0` is equivalent to discrete passivity storage. -/
theorem hasDiscreteIFPStorage_zero_iff_isDiscretePassiveStorage {f : X → U → X} {h : X → U → U}
    {Xset : Set X} {Uset Yset : Set U} {S : X → ℝ} :
    HasDiscreteIFPStorage f h Xset Uset Yset 0 S ↔
      IsDiscretePassiveStorage f h Xset Uset Yset S := by
  simp [HasDiscreteIFPStorage, IsDiscretePassiveStorage, ifpSupplyRate_zero]

/-- `HasDiscreteIFP` with index `0` is equivalent to `IsDiscretePassive`. -/
theorem hasDiscreteIFP_zero_iff_isDiscretePassive {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} :
    HasDiscreteIFP f h Xset Uset Yset 0 ↔ IsDiscretePassive f h Xset Uset Yset := by
  simp [HasDiscreteIFP, IsDiscretePassive, ifpSupplyRate_zero]

/-- One-step sufficient condition for `HasDiscreteIFPStorage`. -/
theorem hasDiscreteIFPStorage_of_step {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ν : ℝ} {S : X → ℝ} (hS0 : S 0 = 0) (hSnneg : ∀ x ∈ Xset, 0 ≤ S x)
    (hstep : ∀ x ∈ Xset, ∀ u ∈ Uset, f x u ∈ Xset → h x u ∈ Yset →
      S (f x u) - S x ≤ inner ℝ u (h x u) - ν * ‖u‖ ^ 2) :
    HasDiscreteIFPStorage f h Xset Uset Yset ν S :=
  ⟨hS0, hasDiscreteStorageFunction_of_step hSnneg fun x hx u hu hfx hy ↦
    by simpa only [ifpSupplyRate_apply] using hstep x hx u hu hfx hy⟩

/-- `(f, h)` is discrete input strictly passive on `(Xset, Uset, Yset)` when it admits a strictly
positive discrete IFP index `ν > 0`. -/
def IsDiscreteInputStrictlyPassive (f : X → U → X) (h : X → U → U) (Xset : Set X)
    (Uset Yset : Set U) : Prop :=
  ∃ ν, 0 < ν ∧ HasDiscreteIFP f h Xset Uset Yset ν

theorem isDiscreteInputStrictlyPassive_def (f : X → U → X) (h : X → U → U) (Xset : Set X)
    (Uset Yset : Set U) :
    IsDiscreteInputStrictlyPassive f h Xset Uset Yset =
      ∃ ν, 0 < ν ∧ HasDiscreteIFP f h Xset Uset Yset ν := by
  rfl

@[grind =]
theorem isDiscreteInputStrictlyPassive_iff {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} :
    IsDiscreteInputStrictlyPassive f h Xset Uset Yset ↔
      ∃ ν, 0 < ν ∧ HasDiscreteIFP f h Xset Uset Yset ν := by
  rfl

/-- Any positive discrete IFP index witnesses `IsDiscreteInputStrictlyPassive`. -/
theorem HasDiscreteIFP.isDiscreteInputStrictlyPassive {f : X → U → X} {h : X → U → U}
    {Xset : Set X} {Uset Yset : Set U} {ν : ℝ}
    (hifp : HasDiscreteIFP f h Xset Uset Yset ν) (hν : 0 < ν) :
    IsDiscreteInputStrictlyPassive f h Xset Uset Yset :=
  ⟨ν, hν, hifp⟩

/-- Every discrete input strictly passive system is discrete passive. -/
theorem IsDiscreteInputStrictlyPassive.isDiscretePassive {f : X → U → X} {h : X → U → U}
    {Xset : Set X} {Uset Yset : Set U}
    (hisp : IsDiscreteInputStrictlyPassive f h Xset Uset Yset) :
    IsDiscretePassive f h Xset Uset Yset :=
  let ⟨_, hν, hifp⟩ := hisp; hasDiscreteIFP_zero_iff_isDiscretePassive.mp (hifp.mono hν.le)

/-- `S` certifies discrete output-feedback passivity (OFP) with index `ρ` when `S 0 = 0` and
`S` is a discrete storage function for `ofpSupplyRate ρ`. -/
def HasDiscreteOFPStorage (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U)
    (ρ : ℝ) (S : X → ℝ) : Prop :=
  S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset (ofpSupplyRate ρ) S

theorem hasDiscreteOFPStorage_def (f : X → U → X) (h : X → U → U) (Xset : Set X)
    (Uset Yset : Set U) (ρ : ℝ) (S : X → ℝ) :
    HasDiscreteOFPStorage f h Xset Uset Yset ρ S =
      (S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset (ofpSupplyRate ρ) S) := by
  rfl

@[simp, grind =]
theorem hasDiscreteOFPStorage_iff {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ρ : ℝ} {S : X → ℝ} :
    HasDiscreteOFPStorage f h Xset Uset Yset ρ S ↔
      S 0 = 0 ∧ HasDiscreteStorageFunction f h Xset Uset Yset (ofpSupplyRate ρ) S := by
  rfl

/-- `(f, h)` has discrete output-feedback passivity index `ρ` on `(Xset, Uset, Yset)`. -/
def HasDiscreteOFP (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U)
    (ρ : ℝ) : Prop :=
  ∃ S, HasDiscreteOFPStorage f h Xset Uset Yset ρ S

theorem hasDiscreteOFP_def (f : X → U → X) (h : X → U → U) (Xset : Set X) (Uset Yset : Set U)
    (ρ : ℝ) :
    HasDiscreteOFP f h Xset Uset Yset ρ = ∃ S, HasDiscreteOFPStorage f h Xset Uset Yset ρ S := by
  rfl

@[grind =]
theorem hasDiscreteOFP_iff {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ρ : ℝ} :
    HasDiscreteOFP f h Xset Uset Yset ρ ↔ ∃ S, HasDiscreteOFPStorage f h Xset Uset Yset ρ S := by
  rfl

/-- Promote an explicit `HasDiscreteOFPStorage` certificate to `HasDiscreteOFP`. -/
theorem HasDiscreteOFPStorage.hasDiscreteOFP {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ρ : ℝ} {S : X → ℝ} (hS : HasDiscreteOFPStorage f h Xset Uset Yset ρ S) :
    HasDiscreteOFP f h Xset Uset Yset ρ :=
  ⟨S, hS⟩

/-- Every discrete system with OFP index `ρ` is discrete dissipative for `ofpSupplyRate ρ`. -/
theorem HasDiscreteOFP.isDiscreteDissipative {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ρ : ℝ} (hofp : HasDiscreteOFP f h Xset Uset Yset ρ) :
    IsDiscreteDissipative f h Xset Uset Yset (ofpSupplyRate ρ) :=
  let ⟨S, hS⟩ := hofp; ⟨S, hS.2⟩

/-- Equivalence between `HasDiscreteOFP` and discrete dissipativity for `ofpSupplyRate ρ` together
with zero-initial-state supply nonnegativity. -/
theorem hasDiscreteOFP_iff_isDiscreteDissipative {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ρ : ℝ} :
    HasDiscreteOFP f h Xset Uset Yset ρ ↔
      IsDiscreteDissipative f h Xset Uset Yset (ofpSupplyRate ρ) ∧
        ∀ u t₁, IsDiscreteAdmissibleInput f h Xset Uset Yset 0 u →
          0 ≤ ∑ t ∈ Finset.Ico 0 t₁,
            ofpSupplyRate ρ (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) 0 u t) :=
  exists_discreteStorage_zero_iff_isDiscreteDissipative

/-- Monotonicity of `HasDiscreteOFPStorage` in `ρ` (`ρ₁ ≤ ρ₂`). -/
theorem HasDiscreteOFPStorage.mono {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ρ₁ ρ₂ : ℝ} {S : X → ℝ}
    (hS : HasDiscreteOFPStorage f h Xset Uset Yset ρ₂ S) (hρ : ρ₁ ≤ ρ₂) :
    HasDiscreteOFPStorage f h Xset Uset Yset ρ₁ S := by
  refine ⟨hS.1, hS.2.1, fun x₀ u hu t₀ t₁ ht₀₁ ↦ ?_⟩
  refine (hS.2.2 x₀ u hu t₀ t₁ ht₀₁).trans (Finset.sum_le_sum fun t _ ↦ ?_)
  exact ofpSupplyRate_mono hρ (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t)

/-- Monotonicity of `HasDiscreteOFP` in `ρ` (`ρ₁ ≤ ρ₂`). -/
theorem HasDiscreteOFP.mono {f : X → U → X} {h : X → U → U} {Xset : Set X} {Uset Yset : Set U}
    {ρ₁ ρ₂ : ℝ} (hofp : HasDiscreteOFP f h Xset Uset Yset ρ₂) (hρ : ρ₁ ≤ ρ₂) :
    HasDiscreteOFP f h Xset Uset Yset ρ₁ :=
  let ⟨S, hS⟩ := hofp; ⟨S, hS.mono hρ⟩

/-- Discrete OFP storage with index `0` is equivalent to discrete passivity storage. -/
theorem hasDiscreteOFPStorage_zero_iff_isDiscretePassiveStorage {f : X → U → X} {h : X → U → U}
    {Xset : Set X} {Uset Yset : Set U} {S : X → ℝ} :
    HasDiscreteOFPStorage f h Xset Uset Yset 0 S ↔
      IsDiscretePassiveStorage f h Xset Uset Yset S := by
  simp [HasDiscreteOFPStorage, IsDiscretePassiveStorage, ofpSupplyRate_zero]

/-- `HasDiscreteOFP` with index `0` is equivalent to `IsDiscretePassive`. -/
theorem hasDiscreteOFP_zero_iff_isDiscretePassive {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} :
    HasDiscreteOFP f h Xset Uset Yset 0 ↔ IsDiscretePassive f h Xset Uset Yset := by
  simp [HasDiscreteOFP, IsDiscretePassive, ofpSupplyRate_zero]

/-- One-step sufficient condition for `HasDiscreteOFPStorage`. -/
theorem hasDiscreteOFPStorage_of_step {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ρ : ℝ} {S : X → ℝ} (hS0 : S 0 = 0) (hSnneg : ∀ x ∈ Xset, 0 ≤ S x)
    (hstep : ∀ x ∈ Xset, ∀ u ∈ Uset, f x u ∈ Xset → h x u ∈ Yset →
      S (f x u) - S x ≤ inner ℝ u (h x u) - ρ * ‖h x u‖ ^ 2) :
    HasDiscreteOFPStorage f h Xset Uset Yset ρ S :=
  ⟨hS0, hasDiscreteStorageFunction_of_step hSnneg fun x hx u hu hfx hy ↦
    by simpa only [ofpSupplyRate_apply] using hstep x hx u hu hfx hy⟩

/-- `(f, h)` is discrete output strictly passive on `(Xset, Uset, Yset)` when it admits a strictly
positive discrete OFP index `ρ > 0`. -/
def IsDiscreteOutputStrictlyPassive (f : X → U → X) (h : X → U → U) (Xset : Set X)
    (Uset Yset : Set U) : Prop :=
  ∃ ρ, 0 < ρ ∧ HasDiscreteOFP f h Xset Uset Yset ρ

theorem isDiscreteOutputStrictlyPassive_def (f : X → U → X) (h : X → U → U) (Xset : Set X)
    (Uset Yset : Set U) :
    IsDiscreteOutputStrictlyPassive f h Xset Uset Yset =
      ∃ ρ, 0 < ρ ∧ HasDiscreteOFP f h Xset Uset Yset ρ := by
  rfl

@[grind =]
theorem isDiscreteOutputStrictlyPassive_iff {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} :
    IsDiscreteOutputStrictlyPassive f h Xset Uset Yset ↔
      ∃ ρ, 0 < ρ ∧ HasDiscreteOFP f h Xset Uset Yset ρ := by
  rfl

/-- Any positive discrete OFP index witnesses `IsDiscreteOutputStrictlyPassive`. -/
theorem HasDiscreteOFP.isDiscreteOutputStrictlyPassive {f : X → U → X} {h : X → U → U}
    {Xset : Set X} {Uset Yset : Set U} {ρ : ℝ}
    (hofp : HasDiscreteOFP f h Xset Uset Yset ρ) (hρ : 0 < ρ) :
    IsDiscreteOutputStrictlyPassive f h Xset Uset Yset :=
  ⟨ρ, hρ, hofp⟩

/-- Every discrete output strictly passive system is discrete passive. -/
theorem IsDiscreteOutputStrictlyPassive.isDiscretePassive {f : X → U → X} {h : X → U → U}
    {Xset : Set X} {Uset Yset : Set U}
    (hosp : IsDiscreteOutputStrictlyPassive f h Xset Uset Yset) :
    IsDiscretePassive f h Xset Uset Yset :=
  let ⟨_, hρ, hofp⟩ := hosp; hasDiscreteOFP_zero_iff_isDiscretePassive.mp (hofp.mono hρ.le)

/-- Discrete output-feedback passivity with index `ρ > 0` and storage `S` implies discrete
`L₂`-gain `1 / ρ` with rescaled storage `(2 / ρ) • S`. -/
theorem HasDiscreteL2GainStorage.of_hasDiscreteOFPStorage {f : X → U → X} {h : X → U → U}
    {Xset : Set X} {Uset Yset : Set U} {ρ : ℝ} {S : X → ℝ} (hρ : 0 < ρ)
    (hS : HasDiscreteOFPStorage f h Xset Uset Yset ρ S) :
    HasDiscreteL2GainStorage f h Xset Uset Yset (1 / ρ) ((2 / ρ) • S) := by
  have hc : 0 ≤ 2 / ρ := by positivity
  refine ⟨by positivity, by simp [hS.1], fun x hx ↦ mul_nonneg hc (hS.2.1 x hx),
    fun x₀ u hu t₀ t₁ ht₀₁ ↦ ?_⟩
  have hofp := hS.2.2 x₀ u hu t₀ t₁ ht₀₁
  have hscaled : ((2 / ρ) • S) (stateRollout (fun _ ↦ f) x₀ u t₁) -
      ((2 / ρ) • S) (stateRollout (fun _ ↦ f) x₀ u t₀) ≤
      ∑ t ∈ Finset.Ico t₀ t₁,
        (2 / ρ) * ofpSupplyRate ρ (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t) := by
    simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    linarith [mul_le_mul_of_nonneg_left hofp hc]
  refine hscaled.trans (Finset.sum_le_sum fun t _ ↦ ?_)
  exact mul_ofpSupplyRate_le_l2GainSupplyRate hρ (u t)
    (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) x₀ u t)

/-- Discrete output-feedback passivity with index `ρ > 0` implies discrete `L₂`-gain `1 / ρ`. -/
theorem HasDiscreteL2Gain.of_hasDiscreteOFP {f : X → U → X} {h : X → U → U} {Xset : Set X}
    {Uset Yset : Set U} {ρ : ℝ} (hρ : 0 < ρ) (hofp : HasDiscreteOFP f h Xset Uset Yset ρ) :
    HasDiscreteL2Gain f h Xset Uset Yset (1 / ρ) :=
  let ⟨S, hS⟩ := hofp; ⟨(2 / ρ) • S, HasDiscreteL2GainStorage.of_hasDiscreteOFPStorage hρ hS⟩

/-- Every discrete output strictly passive system has finite discrete `L₂`-gain `γ > 0`. -/
theorem IsDiscreteOutputStrictlyPassive.exists_hasDiscreteL2Gain {f : X → U → X} {h : X → U → U}
    {Xset : Set X} {Uset Yset : Set U}
    (hosp : IsDiscreteOutputStrictlyPassive f h Xset Uset Yset) :
    ∃ γ > 0, HasDiscreteL2Gain f h Xset Uset Yset γ :=
  let ⟨ρ, hρ, hofp⟩ := hosp
  ⟨1 / ρ, one_div_pos.mpr hρ, HasDiscreteL2Gain.of_hasDiscreteOFP hρ hofp⟩

end DiscretePassivityIndices

end DiscreteSystemIndices

/-! ### 4. Concrete `EuclideanSpace ℝ (Fin 1)` witnesses and sharpness bounds -/

section DiscreteWitnesses

private noncomputable def unitVec1 : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1

private lemma inner_unitVec1 : inner ℝ unitVec1 unitVec1 = 1 := by
  simp [unitVec1]

private lemma norm_unitVec1 : ‖unitVec1‖ = 1 := by
  have hsq : ‖unitVec1‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, inner_unitVec1]
  nlinarith [norm_nonneg unitVec1]

private lemma norm_sq_unitVec1 : ‖unitVec1‖ ^ 2 = 1 := by simp [norm_unitVec1]

/-- Positive `L₂`-gain witness on `EuclideanSpace ℝ (Fin 1)`: the first-order discrete lag system
`f x u = (1 / 2 : ℝ) • x + u`, `h x u = x` has `L₂`-gain `2` with storage `S x = 2 * ‖x‖ ^ 2`. -/
private theorem hasDiscreteL2GainStorage_discreteLag_witness :
    HasDiscreteL2GainStorage (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u)
      (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) univ univ univ 2 (fun x ↦ 2 * ‖x‖ ^ 2) := by
  refine hasDiscreteL2GainStorage_of_step (by norm_num) (by simp)
    (fun x _ ↦ by positivity) fun x _ u _ _ _ ↦ ?_
  have hsq : 0 ≤ ‖x - (2 : ℝ) • u‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
    real_inner_smul_right] at hsq
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
    real_inner_smul_left]
  linarith

/-- Negative sharpness witness: `f x u = (1 / 2 : ℝ) • x + u`, `h x u = x` on
`EuclideanSpace ℝ (Fin 1)` does not have discrete `L₂`-gain `1`. -/
theorem not_hasDiscreteL2Gain_discreteLag_one :
    ¬ HasDiscreteL2Gain (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u)
      (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) univ univ univ 1 := by
  intro hg
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x u ↦ (1 / 2 : ℝ) • x + u
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x _ ↦ x
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ unitVec1
  have hx0 : stateRollout (fun _ ↦ f) 0 u 0 = 0 := rfl
  have hx1 : stateRollout (fun _ ↦ f) 0 u 1 = unitVec1 := by
    simp [stateRollout_succ, f, u]
  have hx2 : stateRollout (fun _ ↦ f) 0 u 2 = (3 / 2 : ℝ) • unitVec1 := by
    rw [stateRollout_succ, hx1]
    dsimp only [f, u]
    rw [← one_smul ℝ unitVec1, smul_smul, ← add_smul]
    norm_num
  have hzero := (hasDiscreteL2Gain_iff_isDiscreteDissipative.mp hg).2.2 u 3
    (isDiscreteAdmissibleInput_univ f h 0 u)
  have hsum : ∑ t ∈ Finset.Ico 0 3,
      l2GainSupplyRate 1 (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) 0 u t) =
      -(1 / 4 : ℝ) := by
    rw [Nat.Ico_zero_eq_range, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [rolledOutOutput_apply, l2GainSupplyRate_apply, h, u, hx0, hx1, hx2, norm_zero,
      norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 3 / 2), norm_unitVec1]
    norm_num
  rw [hsum] at hzero
  linarith

/-- Negative passivity witness: the strictly proper discrete lag `f x u = (1 / 2 : ℝ) • x + u`,
`h x u = x` on `EuclideanSpace ℝ (Fin 1)` is not discrete passive. -/
theorem not_isDiscretePassive_discreteLag :
    ¬ IsDiscretePassive (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u)
      (fun x _ : EuclideanSpace ℝ (Fin 1) ↦ x) univ univ univ := by
  intro hp
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x u ↦ (1 / 2 : ℝ) • x + u
  let h : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x _ ↦ x
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t = 0 then unitVec1 else -unitVec1
  have hx0 : stateRollout (fun _ ↦ f) 0 u 0 = 0 := rfl
  have hx1 : stateRollout (fun _ ↦ f) 0 u 1 = unitVec1 := by
    simp [stateRollout_succ, f, u]
  have hzero := (isDiscretePassive_iff_isDiscreteDissipative.mp hp).2 u 2
    (isDiscreteAdmissibleInput_univ f h 0 u)
  have hsum : ∑ t ∈ Finset.Ico 0 2,
      passivitySupplyRate' (u t) (rolledOutOutput (fun _ ↦ h) (fun _ ↦ f) 0 u t) = -1 := by
    rw [Nat.Ico_zero_eq_range, Finset.sum_range_succ, Finset.sum_range_one]
    rw [rolledOutOutput_apply, rolledOutOutput_apply, hx0, hx1]
    simp only [passivitySupplyRate_apply', h, u, one_ne_zero, ↓reduceIte, inner_zero_right,
        zero_add]
    rw [inner_neg_left, inner_unitVec1]
  rw [hsum] at hzero
  linarith

/-- Positive IFP witness on `EuclideanSpace ℝ (Fin 1)`: `f x u = (1 / 2 : ℝ) • x + u`,
`h x u = (1 / 2 : ℝ) • x + u` has discrete IFP index `1 / 2` with storage `S x = ‖x‖ ^ 2 / 2`. -/
private theorem hasDiscreteIFPStorage_discreteFeedthrough_witness :
    HasDiscreteIFPStorage (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u)
      (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u) univ univ univ (1 / 2)
      (fun x ↦ ‖x‖ ^ 2 / 2) := by
  refine hasDiscreteIFPStorage_of_step (by simp) (fun x _ ↦ by positivity)
    fun x _ u _ _ _ ↦ ?_
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
    real_inner_smul_left, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm u x]
  have hnx : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  linarith

/-- Positive passivity witness on `EuclideanSpace ℝ (Fin 1)`: `f x u = (1 / 2 : ℝ) • x + u`,
`h x u = (1 / 2 : ℝ) • x + u` is discrete passive with storage `S x = ‖x‖ ^ 2 / 2`. -/
private theorem isDiscretePassiveStorage_discreteFeedthrough_witness :
    IsDiscretePassiveStorage (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u)
      (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u) univ univ univ
      (fun x ↦ ‖x‖ ^ 2 / 2) :=
  hasDiscreteIFPStorage_zero_iff_isDiscretePassiveStorage.mp
    (hasDiscreteIFPStorage_discreteFeedthrough_witness.mono (by norm_num))

/-- Positive OFP witness on `EuclideanSpace ℝ (Fin 1)`: `f x u = (1 / 2 : ℝ) • x + u`,
`h x u = (1 / 2 : ℝ) • x + u` has discrete OFP index `1 / 4` with storage `S x = ‖x‖ ^ 2 / 4`. -/
private theorem hasDiscreteOFPStorage_discreteFeedthrough_witness :
    HasDiscreteOFPStorage (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u)
      (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u) univ univ univ (1 / 4)
      (fun x ↦ ‖x‖ ^ 2 / 4) := by
  refine hasDiscreteOFPStorage_of_step (by simp) (fun x _ ↦ by positivity)
    fun x _ u _ _ _ ↦ ?_
  rw [norm_add_sq_real, norm_smul, Real.norm_of_nonneg (by positivity),
    real_inner_smul_left, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq,
    real_inner_comm u x]
  have hnx : 0 ≤ ‖x‖ ^ 2 := sq_nonneg _
  have hnu : 0 ≤ ‖u‖ ^ 2 := sq_nonneg _
  linarith

/-- Negative IFP sharpness witness: `f x u = (1 / 2 : ℝ) • x + u`, `h x u = (1 / 2 : ℝ) • x + u`
on `EuclideanSpace ℝ (Fin 1)` does not have discrete IFP index `1`. -/
theorem not_hasDiscreteIFP_discreteFeedthrough_one :
    ¬ HasDiscreteIFP (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u)
      (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u) univ univ univ 1 := by
  intro hifp
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x u ↦ (1 / 2 : ℝ) • x + u
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t = 0 then unitVec1 else -unitVec1
  have hx0 : stateRollout (fun _ ↦ f) 0 u 0 = 0 := rfl
  have hx1 : stateRollout (fun _ ↦ f) 0 u 1 = unitVec1 := by
    simp [stateRollout_succ, f, u]
  have hzero := (hasDiscreteIFP_iff_isDiscreteDissipative.mp hifp).2 u 2
    (isDiscreteAdmissibleInput_univ f f 0 u)
  have hsum : ∑ t ∈ Finset.Ico 0 2,
      ifpSupplyRate 1 (u t) (rolledOutOutput (fun _ ↦ f) (fun _ ↦ f) 0 u t) = -(1 / 2 : ℝ) := by
    rw [Nat.Ico_zero_eq_range, Finset.sum_range_succ, Finset.sum_range_one]
    rw [rolledOutOutput_apply, rolledOutOutput_apply, hx0, hx1]
    simp only [ifpSupplyRate_apply, f, u, one_ne_zero, ↓reduceIte, smul_zero, zero_add]
    rw [inner_unitVec1, norm_sq_unitVec1, inner_neg_left, inner_add_right, inner_smul_right,
      inner_neg_right, inner_unitVec1, norm_neg, norm_sq_unitVec1]
    norm_num
  rw [hsum] at hzero
  linarith

/-- Negative OFP sharpness witness: `f x u = (1 / 2 : ℝ) • x + u`, `h x u = (1 / 2 : ℝ) • x + u`
on `EuclideanSpace ℝ (Fin 1)` does not have discrete OFP index `1`. -/
theorem not_hasDiscreteOFP_discreteFeedthrough_one :
    ¬ HasDiscreteOFP (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u)
      (fun x u : EuclideanSpace ℝ (Fin 1) ↦ (1 / 2 : ℝ) • x + u) univ univ univ 1 := by
  intro hofp
  let f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) :=
    fun x u ↦ (1 / 2 : ℝ) • x + u
  let u : ℕ → EuclideanSpace ℝ (Fin 1) := fun t ↦ if t = 0 then unitVec1 else 0
  have hx0 : stateRollout (fun _ ↦ f) 0 u 0 = 0 := rfl
  have hx1 : stateRollout (fun _ ↦ f) 0 u 1 = unitVec1 := by
    simp [stateRollout_succ, f, u]
  have hzero := (hasDiscreteOFP_iff_isDiscreteDissipative.mp hofp).2 u 2
    (isDiscreteAdmissibleInput_univ f f 0 u)
  have hsum : ∑ t ∈ Finset.Ico 0 2,
      ofpSupplyRate 1 (u t) (rolledOutOutput (fun _ ↦ f) (fun _ ↦ f) 0 u t) = -(1 / 4 : ℝ) := by
    rw [Nat.Ico_zero_eq_range, Finset.sum_range_succ, Finset.sum_range_one]
    rw [rolledOutOutput_apply, rolledOutOutput_apply, hx0, hx1]
    simp only [ofpSupplyRate_apply, f, u, one_ne_zero, ↓reduceIte, smul_zero, zero_add, add_zero]
    rw [inner_unitVec1, norm_sq_unitVec1, inner_zero_left, norm_smul,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2), norm_unitVec1]
    norm_num
  rw [hsum] at hzero
  linarith

end DiscreteWitnesses

end PaperLib.Dynamics
