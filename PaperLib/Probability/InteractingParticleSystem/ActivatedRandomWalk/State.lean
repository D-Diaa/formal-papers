/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Embedding

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-!
# Activated Random Walk Local State Space, Site Transitions, and Instruction Stacks

Local state space, single-site transitions, local active commutation, monotonicity, and modified
site-wise instruction stacks for activated random walk (ARW) on an arbitrary vertex set `V`.

## Main declarations

- `ARWState` (`zero`, `sleepy`, `active n` for `n + 1` active particles) with `LinearOrder`
  (`0 < s < 1 < 2 < ...`), `Zero`, `Inhabited`, `Countable`, discrete `MeasurableSpace`, and
  `toOrdNat`, `ofNat`, `particleCount`, `activeCount`, `sleepCount`, `isActive`, `IsActive`,
  `addActive`, `subActive`.
- `ARWInstr`, `moveTrans`, `sleepTrans`, `applyInstr`, `outerBoundary`, `restrictConfig`,
  `isActive_applyInstr_of_ne`, `applyInstr_comm_of_ne`, `applyInstr_mono`, `restrictConfig_mono`,
  `restrictConfig_applyInstr_comm_of_mem`.
- `ARWStack`, `arwStackEquiv`, `arwStackMeasurableEquiv`, `measurable_move`, `measurable_sleep`,
  `sleepInd`, `stepCount`, `blockStart`, `blockIndex`, `flatInstr`, `shiftStack`.
- `exists_nontrivial_arwState_comm_witness`: non-vacuity witness on `Fin 2`.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Local state space `ARWState` -/

/-- Local state at a single vertex in activated random walk: empty (`zero`), one sleeping
particle (`sleepy`), or `n + 1` active particles (`active n`). -/
inductive ARWState where
  /-- No particles at the site. -/
  | zero
  /-- One sleeping particle at the site. -/
  | sleepy
  /-- `n + 1` active particles at the site. -/
  | active (n : ℕ)
  deriving DecidableEq, Repr

namespace ARWState

/-- The canonical zero element of `ARWState` is `ARWState.zero`. -/
instance instZero : Zero ARWState := ⟨.zero⟩

/-- The default `ARWState` is `ARWState.zero`. -/
instance instInhabited : Inhabited ARWState := ⟨.zero⟩

/-- Rewrite `(0 : ARWState)` to `ARWState.zero`. -/
@[simp] theorem zero_eq : (0 : ARWState) = .zero := rfl

/-- Order-preserving injection into `ℕ` (`zero ↦ 0`, `sleepy ↦ 1`, `active n ↦ n + 2`). -/
def toOrdNat : ARWState → ℕ
  | .zero => 0 | .sleepy => 1 | .active n => n + 2

/-- `toOrdNat` of `zero` is `0`. -/
@[simp] theorem toOrdNat_zero : toOrdNat .zero = 0 := rfl

/-- `toOrdNat` of `sleepy` is `1`. -/
@[simp] theorem toOrdNat_sleepy : toOrdNat .sleepy = 1 := rfl

/-- `toOrdNat` of `active n` is `n + 2`. -/
@[simp] theorem toOrdNat_active (n : ℕ) : toOrdNat (.active n) = n + 2 := rfl

/-- `toOrdNat` is injective on `ARWState`. -/
theorem toOrdNat_injective : Function.Injective toOrdNat := by
  intro a b h; cases a <;> cases b <;> simp only [toOrdNat] at h <;>
    first | rfl | omega | exact congrArg ARWState.active (by omega)

/-- `ARWState` is countable via `toOrdNat`. -/
instance instCountable : Countable ARWState := toOrdNat_injective.countable

/-- Discrete measurable space on `ARWState`. -/
instance instMeasurableSpace : MeasurableSpace ARWState := ⊤

/-- Every subset of `ARWState` is measurable. -/
instance instDiscreteMeasurableSpace : DiscreteMeasurableSpace ARWState := ⟨fun _ ↦ trivial⟩

/-- Strict linear order on `ARWState` with `zero < sleepy < active 0 < active 1 < ...`. -/
instance instLinearOrder : LinearOrder ARWState where
  le a b := a.toOrdNat ≤ b.toOrdNat
  lt a b := a.toOrdNat < b.toOrdNat
  le_refl _ := le_rfl
  le_trans _ _ _ := Nat.le_trans
  le_antisymm _ _ h₁ h₂ := toOrdNat_injective (Nat.le_antisymm h₁ h₂)
  le_total a b := Nat.le_total a.toOrdNat b.toOrdNat
  lt_iff_le_not_ge _ _ := Nat.lt_iff_le_and_not_ge
  toDecidableLE a b := inferInstanceAs (Decidable (a.toOrdNat ≤ b.toOrdNat))
  toDecidableLT a b := inferInstanceAs (Decidable (a.toOrdNat < b.toOrdNat))
  toDecidableEq := inferInstance

/-- Characterization of `≤` on `ARWState` via `toOrdNat`. -/
theorem le_iff_toOrdNat {a b : ARWState} : a ≤ b ↔ a.toOrdNat ≤ b.toOrdNat := Iff.rfl

/-- Every `ARWState` is above `zero`. -/
@[simp] theorem zero_le (s : ARWState) : ARWState.zero ≤ s := Nat.zero_le _

/-- `zero` is strictly less than `sleepy`. -/
@[simp] theorem zero_lt_sleepy : ARWState.zero < .sleepy := by decide

/-- `sleepy` is strictly less than `active n` for every `n`. -/
@[simp] theorem sleepy_lt_active (n : ℕ) : ARWState.sleepy < .active n := by
  change 1 < n + 2; omega

/-- Order comparison on active states reduces to comparison of indices. -/
@[simp] theorem active_le_active (m n : ℕ) : ARWState.active m ≤ .active n ↔ m ≤ n :=
  Nat.add_le_add_iff_right

/-- Embed `ℕ` as all-active states (`0 ↦ zero`, `n + 1 ↦ active n`). -/
def ofNat : ℕ → ARWState
  | 0 => .zero | n + 1 => .active n

/-- `ofNat 0` is `zero`. -/
@[simp] theorem ofNat_zero : ofNat 0 = .zero := rfl

/-- `ofNat (n + 1)` is `active n`. -/
@[simp] theorem ofNat_succ (n : ℕ) : ofNat (n + 1) = .active n := rfl

/-- `ofNat n` is never `sleepy`. -/
@[simp] theorem ofNat_ne_sleepy (n : ℕ) : ofNat n ≠ .sleepy := by cases n <;> simp

/-- Total number of particles at a site (`zero ↦ 0`, `sleepy ↦ 1`, `active n ↦ n + 1`). -/
def particleCount : ARWState → ℕ
  | .zero => 0 | .sleepy => 1 | .active n => n + 1

/-- `particleCount` of `zero` is `0`. -/
@[simp] theorem particleCount_zero : particleCount .zero = 0 := rfl

/-- `particleCount` of `sleepy` is `1`. -/
@[simp] theorem particleCount_sleepy : particleCount .sleepy = 1 := rfl

/-- `particleCount` of `active n` is `n + 1`. -/
@[simp] theorem particleCount_active (n : ℕ) : particleCount (.active n) = n + 1 := rfl

/-- `particleCount` of `ofNat n` is `n`. -/
@[simp] theorem particleCount_ofNat (n : ℕ) : (ofNat n).particleCount = n := by cases n <;> rfl

/-- Number of active particles at a site (`zero ↦ 0`, `sleepy ↦ 0`, `active n ↦ n + 1`). -/
def activeCount : ARWState → ℕ
  | .zero => 0 | .sleepy => 0 | .active n => n + 1

/-- `activeCount` of `zero` is `0`. -/
@[simp] theorem activeCount_zero : activeCount .zero = 0 := rfl

/-- `activeCount` of `sleepy` is `0`. -/
@[simp] theorem activeCount_sleepy : activeCount .sleepy = 0 := rfl

/-- `activeCount` of `active n` is `n + 1`. -/
@[simp] theorem activeCount_active (n : ℕ) : activeCount (.active n) = n + 1 := rfl

/-- Number of sleeping particles at a site (`sleepy ↦ 1`, otherwise `0`). -/
def sleepCount : ARWState → ℕ
  | .sleepy => 1 | _ => 0

/-- `sleepCount` of `zero` is `0`. -/
@[simp] theorem sleepCount_zero : sleepCount .zero = 0 := rfl

/-- `sleepCount` of `sleepy` is `1`. -/
@[simp] theorem sleepCount_sleepy : sleepCount .sleepy = 1 := rfl

/-- `sleepCount` of `active n` is `0`. -/
@[simp] theorem sleepCount_active (n : ℕ) : sleepCount (.active n) = 0 := rfl

/-- Every site holds at most one sleeping particle. -/
theorem sleepCount_le_one (s : ARWState) : s.sleepCount ≤ 1 := by cases s <;> simp

/-- Total particle count decomposes as active count plus sleeping count. -/
theorem particleCount_eq_activeCount_add_sleepCount (s : ARWState) :
    s.particleCount = s.activeCount + s.sleepCount := by cases s <;> rfl

/-- Boolean indicator of whether a site state is active (`active _`). -/
def isActive : ARWState → Bool
  | .active _ => true | _ => false

/-- `zero` is not active. -/
@[simp] theorem isActive_zero : isActive .zero = false := rfl

/-- `sleepy` is not active. -/
@[simp] theorem isActive_sleepy : isActive .sleepy = false := rfl

/-- `active n` is active. -/
@[simp] theorem isActive_active (n : ℕ) : isActive (.active n) = true := rfl

/-- Proposition asserting that a local state is active (`s ≥ active 0`). -/
def IsActive (s : ARWState) : Prop := s.isActive = true

/-- Decidability of `IsActive`. -/
instance instDecidablePredIsActive : DecidablePred IsActive :=
  fun s ↦ inferInstanceAs (Decidable (s.isActive = true))

/-- `IsActive` unfolds to `isActive = true`. -/
theorem isActive_iff {s : ARWState} : s.IsActive ↔ s.isActive = true := Iff.rfl

/-- `zero` does not satisfy `IsActive`. -/
@[simp] theorem not_isActive_zero : ¬ ARWState.zero.IsActive := by decide

/-- `sleepy` does not satisfy `IsActive`. -/
@[simp] theorem not_isActive_sleepy : ¬ ARWState.sleepy.IsActive := by decide

/-- `active n` satisfies `IsActive`. -/
theorem isActive_active_prop (n : ℕ) : (ARWState.active n).IsActive := rfl

/-- Simplification form of `isActive_active_prop`. -/
@[simp] theorem isActive_active_iff (n : ℕ) : (ARWState.active n).IsActive ↔ True :=
  iff_true_intro (isActive_active_prop n)

/-- A state is active if and only if it is at least `active 0`. -/
theorem isActive_iff_le {s : ARWState} : s.IsActive ↔ .active 0 ≤ s := by
  cases s <;> simp [IsActive, le_iff_toOrdNat]

/-- A state is active if and only if it has the form `active n`. -/
theorem isActive_iff_exists {s : ARWState} : s.IsActive ↔ ∃ n, s = .active n := by
  cases s <;> simp [IsActive]

/-- Activity is upward-closed under the linear order on `ARWState`. -/
theorem IsActive.mono {s₁ s₂ : ARWState} (hs₁ : s₁.IsActive) (h : s₁ ≤ s₂) : s₂.IsActive :=
  isActive_iff_le.mpr (le_trans (isActive_iff_le.mp hs₁) h)

/-- `ofNat n` is active if and only if `0 < n`. -/
@[simp] theorem ofNat_isActive_iff (n : ℕ) : (ofNat n).IsActive ↔ 0 < n := by
  cases n <;> simp [IsActive]

/-- Add one active particle to a local state, waking a sleeping particle (`sleepy ↦ active 1`). -/
def addActive : ARWState → ARWState
  | .zero => .active 0 | .sleepy => .active 1 | .active n => .active (n + 1)

/-- Adding an active particle to `zero` yields `active 0`. -/
@[simp] theorem addActive_zero : addActive .zero = .active 0 := rfl

/-- Adding an active particle to `sleepy` wakes it to `active 1` (two active particles). -/
@[simp] theorem addActive_sleepy : addActive .sleepy = .active 1 := rfl

/-- Adding an active particle to `active n` yields `active (n + 1)`. -/
@[simp] theorem addActive_active (n : ℕ) : addActive (.active n) = .active (n + 1) := rfl

/-- Adding an active particle increases `particleCount` by `1`. -/
@[simp] theorem particleCount_addActive (s : ARWState) :
    s.addActive.particleCount = s.particleCount + 1 := by cases s <;> rfl

/-- Adding an active particle always produces an active state. -/
@[simp] theorem addActive_isActive (s : ARWState) : s.addActive.IsActive := by cases s <;> rfl

/-- `addActive` is monotone with respect to the linear order on `ARWState`. -/
theorem addActive_mono : Monotone addActive := by
  intro a b h; rw [le_iff_toOrdNat] at h ⊢
  cases a <;> cases b <;> simp only [addActive, toOrdNat] at h ⊢ <;> omega

/-- Remove one active particle from a local state, fixing non-active states `zero` and `sleepy`. -/
def subActive : ARWState → ARWState
  | .zero => .zero | .sleepy => .sleepy | .active 0 => .zero | .active (n + 1) => .active n

/-- `subActive` fixes `zero`. -/
@[simp] theorem subActive_zero : subActive .zero = .zero := rfl

/-- `subActive` fixes `sleepy`. -/
@[simp] theorem subActive_sleepy : subActive .sleepy = .sleepy := rfl

/-- `subActive` maps `active 0` to `zero`. -/
@[simp] theorem subActive_active_zero : subActive (.active 0) = .zero := rfl

/-- `subActive` maps `active (n + 1)` to `active n`. -/
@[simp] theorem subActive_active_succ (n : ℕ) : subActive (.active (n + 1)) = .active n := rfl

/-- Removing an active particle from an active state decreases `particleCount` by `1`. -/
theorem particleCount_subActive {s : ARWState} (hs : s.IsActive) :
    s.subActive.particleCount = s.particleCount - 1 := by
  rcases isActive_iff_exists.mp hs with ⟨n, rfl⟩; cases n <;> rfl

/-- `subActive` is monotone on active lower bounds (`hs₁ : s₁.IsActive` is sharp). -/
theorem subActive_mono {s₁ s₂ : ARWState} (hs₁ : s₁.IsActive) (h : s₁ ≤ s₂) :
    s₁.subActive ≤ s₂.subActive := by
  rcases isActive_iff_exists.mp hs₁ with ⟨m, rfl⟩
  rcases isActive_iff_exists.mp (IsActive.mono (isActive_active_prop m) h) with ⟨n, rfl⟩
  rw [active_le_active] at h; cases m with
  | zero => exact zero_le _
  | succ m => cases n with | zero => omega | succ n => exact (active_le_active m n).mpr (by omega)

/-- Sharpness counterexample: `subActive` is not globally monotone (`sleepy ≤ active 0`). -/
theorem not_monotone_subActive : ¬ Monotone subActive := fun h ↦
  absurd (h (show ARWState.sleepy ≤ .active 0 by decide)) (by decide)

/-- `subActive` followed by `addActive` recovers any active state. -/
theorem addActive_subActive_of_isActive {s : ARWState} (hs : s.IsActive) :
    s.subActive.addActive = s := by rcases isActive_iff_exists.mp hs with ⟨n, rfl⟩; cases n <;> rfl

/-- `addActive` followed by `subActive` recovers any non-sleepy state. -/
theorem subActive_addActive {s : ARWState} (hs : s ≠ .sleepy) : s.addActive.subActive = s := by
  cases s with | zero => rfl | sleepy => exact (hs rfl).elim | active _ => rfl

/-- `addActive` and `subActive` commute on every active state. -/
theorem addActive_subActive_comm {s : ARWState} (hs : s.IsActive) :
    s.addActive.subActive = s.subActive.addActive := by
  rcases isActive_iff_exists.mp hs with ⟨n, rfl⟩; cases n <;> rfl

/-- Positive and negative witnesses showing `IsActive` is neither vacuous nor tautological. -/
theorem exists_isActive_and_not_isActive :
    (∃ s : ARWState, s.IsActive) ∧ (∃ s : ARWState, ¬ s.IsActive) :=
  ⟨⟨.active 0, rfl⟩, ⟨.sleepy, not_isActive_sleepy⟩⟩

end ARWState

/-! ### Instructions, site transitions, and local active commutation -/

/-- Instruction executed when firing a site in activated random walk. -/
inductive ARWInstr (V : Type*) where
  /-- Move one active particle to vertex `y`. -/
  | move (y : V)
  /-- Put a lone active particle to sleep. -/
  | sleep
  deriving DecidableEq

section Transitions

variable {V : Type*} [DecidableEq V]

/-- Movement transition `τ_{x, y}(η)`: remove one active particle at `x` and add one at `y`. -/
def moveTrans (x y : V) (η : V → ARWState) : V → ARWState :=
  let η₁ := Function.update η x (η x).subActive; Function.update η₁ y (η₁ y).addActive

/-- Pointwise evaluation of `moveTrans`. -/
theorem moveTrans_apply (x y z : V) (η : V → ARWState) : moveTrans x y η z =
    if z = y then (if y = x then (η x).subActive else η y).addActive
    else if z = x then (η x).subActive else η z := by
  unfold moveTrans; by_cases hzy : z = y
  · subst z; by_cases hyx : y = x <;> simp [Function.update, hyx]
  · by_cases hzx : z = x <;> simp [Function.update, hzy, hzx]

/-- Value of `moveTrans x y η` at the source site `x` when `x ≠ y`. -/
theorem moveTrans_apply_self {x y : V} (h : x ≠ y) (η : V → ARWState) :
    moveTrans x y η x = (η x).subActive := by simp [moveTrans, Function.update_of_ne h]

/-- Value of `moveTrans x y η` at the target site `y` when `x ≠ y`. -/
theorem moveTrans_apply_target {x y : V} (h : x ≠ y) (η : V → ARWState) :
    moveTrans x y η y = (η y).addActive := by simp [moveTrans, Function.update_of_ne h.symm]

/-- Value of `moveTrans x y η` at any site distinct from both `x` and `y`. -/
theorem moveTrans_apply_of_ne {x y z : V} (hx : z ≠ x) (hy : z ≠ y) (η : V → ARWState) :
    moveTrans x y η z = η z := by simp [moveTrans, Function.update_of_ne, hx, hy]

/-- A self-loop movement at an active site `x` fixes the configuration `η`. -/
theorem moveTrans_self_of_isActive {x : V} {η : V → ARWState} (hx : (η x).IsActive) :
    moveTrans x x η = η := by
  ext z; by_cases hzx : z = x
  · subst z; simp [moveTrans, ARWState.addActive_subActive_of_isActive hx]
  · exact moveTrans_apply_of_ne hzx hzx η

/-- Sleep transition `τ_{x, s}(η)`: replace `η x = active 0` with `sleepy`, fixing `η` otherwise. -/
def sleepTrans (x : V) (η : V → ARWState) : V → ARWState :=
  if η x = .active 0 then Function.update η x .sleepy else η

/-- Pointwise evaluation of `sleepTrans`. -/
theorem sleepTrans_apply (x z : V) (η : V → ARWState) :
    sleepTrans x η z = if z = x ∧ η x = .active 0 then .sleepy else η z := by
  unfold sleepTrans; by_cases hx : η x = .active 0 <;> by_cases hz : z = x <;> simp [hx, hz]

/-- `sleepTrans x` fixes sites distinct from `x`. -/
theorem sleepTrans_apply_of_ne {x z : V} (h : z ≠ x) (η : V → ARWState) :
    sleepTrans x η z = η z := by simp [sleepTrans_apply, h]

/-- `sleepTrans x` fixes `η` whenever `η x ≠ active 0`. -/
theorem sleepTrans_of_ne_active_zero {x : V} {η : V → ARWState} (h : η x ≠ .active 0) :
    sleepTrans x η = η := by simp [sleepTrans, h]

/-- `sleepTrans x` fixes `η` whenever at least two particles occupy site `x`. -/
theorem sleepTrans_of_two_le {x : V} {η : V → ARWState} (h : 2 ≤ (η x).particleCount) :
    sleepTrans x η = η := sleepTrans_of_ne_active_zero fun h0 ↦ absurd (h0 ▸ h) (by decide)

/-- `sleepTrans` preserves `particleCount` at every site. -/
@[simp] theorem particleCount_sleepTrans (x z : V) (η : V → ARWState) :
    (sleepTrans x η z).particleCount = (η z).particleCount := by
  rw [sleepTrans_apply]; split_ifs with h
  · rcases h with ⟨rfl, h0⟩; rw [h0]; rfl
  · rfl

/-- Apply a single ARW instruction `ι` at site `x` to configuration `η`. -/
def applyInstr (x : V) (ι : ARWInstr V) (η : V → ARWState) : V → ARWState :=
  match ι with | .move y => moveTrans x y η | .sleep => sleepTrans x η

/-- Applying `.move y` equals `moveTrans x y`. -/
@[simp] theorem applyInstr_move (x y : V) (η : V → ARWState) :
    applyInstr x (.move y) η = moveTrans x y η := rfl

/-- Applying `.sleep` equals `sleepTrans x`. -/
@[simp] theorem applyInstr_sleep (x : V) (η : V → ARWState) :
    applyInstr x .sleep η = sleepTrans x η := rfl

/-- Outer vertex boundary `∂Λ = {z ∉ Λ | ∃ y ∈ Λ, z ∈ adj y}` of a finite subset `Λ`. -/
def outerBoundary (adj : V → Finset V) (Λ : Finset V) : Finset V :=
  (Λ.biUnion adj).filter (· ∉ Λ)

/-- Membership characterization for `outerBoundary`. -/
theorem mem_outerBoundary {adj : V → Finset V} {Λ : Finset V} {z : V} :
    z ∈ outerBoundary adj Λ ↔ z ∉ Λ ∧ ∃ y ∈ Λ, z ∈ adj y := by simp [outerBoundary, and_comm]

/-- Restrict `η` to a finite subset `Λ`, killing particles outside `Λ` to `zero`. -/
def restrictConfig (Λ : Finset V) (η : V → ARWState) : V → ARWState :=
  fun z ↦ if z ∈ Λ then η z else .zero

/-- Pointwise evaluation of `restrictConfig`. -/
@[simp] theorem restrictConfig_apply (Λ : Finset V) (η : V → ARWState) (z : V) :
    restrictConfig Λ η z = if z ∈ Λ then η z else .zero := rfl

/-- Firing any instruction at `x ≠ x'` preserves activity at an active site `x'`. -/
theorem isActive_applyInstr_of_ne {x x' : V} (hne : x ≠ x') {ι : ARWInstr V}
    {η : V → ARWState} (hx' : (η x').IsActive) : (applyInstr x ι η x').IsActive := by
  cases ι with
  | sleep => simpa [sleepTrans_apply_of_ne hne.symm] using hx'
  | move y =>
    by_cases hy : x' = y
    · subst y; rw [applyInstr_move, moveTrans_apply_target hne]; exact ARWState.addActive_isActive _
    · rw [applyInstr_move, moveTrans_apply_of_ne hne.symm hy]; exact hx'

private theorem moveTrans_sleepTrans_comm {x x' y : V} (hne : x ≠ x') {η : V → ARWState}
    (hx' : (η x').IsActive) :
    sleepTrans x' (moveTrans x y η) = moveTrans x y (sleepTrans x' η) := by
  by_cases hy : y = x'
  · subst y; rcases ARWState.isActive_iff_exists.mp hx' with ⟨n, hn⟩
    rw [sleepTrans_of_ne_active_zero (by rw [moveTrans_apply_target hne, hn]; simp)]
    cases n with
    | zero =>
      ext z; simp only [moveTrans_apply, sleepTrans_apply, ite_eq_right hne.symm]
      by_cases hzx' : z = x'
      · subst z; simp [hn]
      · simp [hzx', hne]
    | succ _ => rw [sleepTrans_of_ne_active_zero (by rw [hn]; simp)]
  · ext z; by_cases hzx' : z = x'
    · subst z; simp [sleepTrans_apply, moveTrans_apply_of_ne hne.symm (Ne.symm hy)]
    · rw [sleepTrans_apply_of_ne hzx']
      simp only [moveTrans_apply, sleepTrans_apply_of_ne hne, sleepTrans_apply_of_ne hy,
        sleepTrans_apply_of_ne hzx']

private theorem moveTrans_moveTrans_comm {x x' y₁ y₂ : V} (hne : x ≠ x') {η : V → ARWState}
    (hx : (η x).IsActive) (hx' : (η x').IsActive) :
    moveTrans x' y₂ (moveTrans x y₁ η) = moveTrans x y₁ (moveTrans x' y₂ η) := by
  by_cases h₁ : y₁ = x
  · subst y₁
    have h2 : (moveTrans x' y₂ η x).IsActive :=
      isActive_applyInstr_of_ne hne.symm (ι := .move y₂) hx
    rw [moveTrans_self_of_isActive hx, moveTrans_self_of_isActive h2]
  by_cases h₂ : y₂ = x'
  · subst y₂
    have h1 : (moveTrans x y₁ η x').IsActive :=
      isActive_applyInstr_of_ne hne (ι := .move y₁) hx'
    rw [moveTrans_self_of_isActive hx', moveTrans_self_of_isActive h1]
  have h₁' : x ≠ y₁ := Ne.symm h₁; have h₂' : x' ≠ y₂ := Ne.symm h₂
  ext z; by_cases hzx : z = x
  · subst z; by_cases hy₂ : x = y₂
    · subst y₂; simp [moveTrans_apply_target h₂', moveTrans_apply_self h₁',
        ARWState.addActive_subActive_comm hx]
    · simp [moveTrans_apply_of_ne hne hy₂, moveTrans_apply_self h₁']
  · by_cases hzx' : z = x'
    · subst z; by_cases hy₁ : x' = y₁
      · subst y₁; simp [moveTrans_apply_self h₂', moveTrans_apply_target h₁',
          ARWState.addActive_subActive_comm hx']
      · simp [moveTrans_apply_self h₂', moveTrans_apply_of_ne hne.symm hy₁]
    · by_cases hy₁ : z = y₁
      · subst z; by_cases hy₂ : y₁ = y₂
        · subst y₂; simp [moveTrans_apply_target h₂', moveTrans_apply_target h₁']
        · simp [moveTrans_apply_of_ne hzx' hy₂, moveTrans_apply_target h₁']
      · by_cases hy₂ : z = y₂
        · subst z; simp [moveTrans_apply_target h₂', moveTrans_apply_of_ne hzx hy₁]
        · simp [moveTrans_apply_of_ne hzx' hy₂, moveTrans_apply_of_ne hzx hy₁]

/-- Local active commutation: firing any two instructions at distinct active sites commutes. -/
theorem applyInstr_comm_of_ne {x x' : V} (hne : x ≠ x') (ι₁ ι₂ : ARWInstr V)
    {η : V → ARWState} (hx : (η x).IsActive) (hx' : (η x').IsActive) :
    applyInstr x' ι₂ (applyInstr x ι₁ η) = applyInstr x ι₁ (applyInstr x' ι₂ η) := by
  cases ι₁ with
  | move _ => cases ι₂ with
    | move _ => exact moveTrans_moveTrans_comm hne hx hx'
    | sleep => exact moveTrans_sleepTrans_comm hne hx'
  | sleep => cases ι₂ with
    | move _ => exact (moveTrans_sleepTrans_comm hne.symm hx).symm
    | sleep =>
      ext z; simp only [applyInstr_sleep, sleepTrans_apply]
      by_cases hzx : z = x
      · subst z; simp [hne]
      · by_cases hzx' : z = x' <;> simp [hzx, hzx', hne.symm]

/-- Monotonicity of single-site transitions at an active site. -/
theorem applyInstr_mono {x : V} (ι : ARWInstr V) {η₁ η₂ : V → ARWState}
    (hle : η₁ ≤ η₂) (hx : (η₁ x).IsActive) : applyInstr x ι η₁ ≤ applyInstr x ι η₂ := by
  have hx₂ : (η₂ x).IsActive := ARWState.IsActive.mono hx (hle x)
  cases ι with
  | sleep =>
    intro z; by_cases hzx : z = x
    · subst z; rcases ARWState.isActive_iff_exists.mp hx with ⟨m, hm⟩
      rcases ARWState.isActive_iff_exists.mp hx₂ with ⟨n, hn⟩
      have hmn : m ≤ n := (ARWState.active_le_active m n).mp (by simpa [hm, hn] using hle x)
      cases m with
      | zero =>
        simp only [applyInstr_sleep, sleepTrans_apply, true_and, hm, ↓reduceIte]
        split_ifs
        · exact le_rfl
        · rw [hn]; exact le_of_lt (ARWState.sleepy_lt_active n)
      | succ _ =>
        have h1 : η₁ x ≠ .active 0 := by rw [hm]; simp
        have h2 : η₂ x ≠ .active 0 := by rw [hn]; cases n with | zero => omega | succ _ => simp
        simpa [sleepTrans_of_ne_active_zero h1, sleepTrans_of_ne_active_zero h2] using hle x
    · simp [sleepTrans_apply_of_ne hzx, hle z]
  | move y =>
    by_cases hyx : y = x
    · subst y; simpa [moveTrans_self_of_isActive hx, moveTrans_self_of_isActive hx₂] using hle
    · intro z; simp only [applyInstr_move, moveTrans_apply, ite_eq_right hyx]
      split_ifs
      · exact ARWState.addActive_mono (hle y)
      · exact ARWState.subActive_mono hx (hle x)
      · exact hle z

/-- `restrictConfig` is monotone in both the finite volume `Λ` and the configuration `η`. -/
theorem restrictConfig_mono {Λ₁ Λ₂ : Finset V} (hΛ : Λ₁ ⊆ Λ₂) {η₁ η₂ : V → ARWState}
    (hle : η₁ ≤ η₂) : restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂ := fun z ↦ by
  by_cases hz : z ∈ Λ₁
  · simp [hz, hΛ hz, hle z]
  · simp [hz]

/-- Applying an instruction at `x ∈ Λ` followed by killing outside `Λ` does not depend on values
outside `Λ`. -/
theorem restrictConfig_applyInstr_restrictConfig {Λ : Finset V} {x : V} (hx : x ∈ Λ)
    (ι : ARWInstr V) (η : V → ARWState) :
    restrictConfig Λ (applyInstr x ι (restrictConfig Λ η)) =
      restrictConfig Λ (applyInstr x ι η) := by
  ext z; by_cases hz : z ∈ Λ
  · cases ι with
    | sleep => simp [restrictConfig_apply, sleepTrans_apply, hx, hz]
    | move y =>
      simp only [restrictConfig_apply, hz, ↓reduceIte, applyInstr_move, moveTrans_apply]
      by_cases hzy : z = y
      · subst z; by_cases hyx : y = x <;> simp [hx, hz, hyx]
      · simp [hzy, hx]
  · simp [hz]

/-- Killed single-site transitions on a finite volume `Λ` commute at distinct active interior
sites. -/
theorem restrictConfig_applyInstr_comm_of_mem {Λ : Finset V} {x x' : V} (hxΛ : x ∈ Λ)
    (hx'Λ : x' ∈ Λ) (hne : x ≠ x') (ι₁ ι₂ : ARWInstr V) {η : V → ARWState}
    (hx : (η x).IsActive) (hx' : (η x').IsActive) :
    restrictConfig Λ (applyInstr x' ι₂ (restrictConfig Λ (applyInstr x ι₁ η))) =
      restrictConfig Λ (applyInstr x ι₁ (restrictConfig Λ (applyInstr x' ι₂ η))) := by
  rw [restrictConfig_applyInstr_restrictConfig hx'Λ, restrictConfig_applyInstr_restrictConfig hxΛ,
    applyInstr_comm_of_ne hne ι₁ ι₂ hx hx']

end Transitions

/-! ### Modified site-wise instruction stacks `ARWStack` -/

/-- Modified site-wise instruction stack `ω = (ξ, g)` with movement targets `move x k = ξ_k^x`
and inter-movement sleep counts `sleep x m = g_m^x`. -/
@[ext]
structure ARWStack (V : Type*) where
  /-- Movement targets `ξ(x, k)` for the `k`-th movement from site `x`. -/
  move : V → ℕ → V
  /-- Number of sleep instructions `g(x, m)` preceding the `m`-th movement at site `x`. -/
  sleep : V → ℕ → ℕ

section Stack
variable {V : Type*}
/-- Equivalence between `ARWStack V` and the raw product `(V → ℕ → V) × (V → ℕ → ℕ)`. -/
def arwStackEquiv (V : Type*) : ARWStack V ≃ (V → ℕ → V) × (V → ℕ → ℕ) where
  toFun ω := (ω.move, ω.sleep); invFun p := ⟨p.1, p.2⟩; left_inv _ := rfl; right_inv _ := rfl

/-- Evaluation of `arwStackEquiv`. -/
@[simp] theorem arwStackEquiv_apply (ω : ARWStack V) :
    arwStackEquiv V ω = (ω.move, ω.sleep) := rfl

/-- Evaluation of `(arwStackEquiv V).symm`. -/
@[simp] theorem arwStackEquiv_symm_apply (p : (V → ℕ → V) × (V → ℕ → ℕ)) :
    (arwStackEquiv V).symm p = ⟨p.1, p.2⟩ := rfl

/-- Product measurable space on `ARWStack V`, induced by `arwStackEquiv V`. -/
instance instMeasurableSpaceARWStack [MeasurableSpace V] : MeasurableSpace (ARWStack V) :=
  MeasurableSpace.comap (arwStackEquiv V) inferInstance

/-- Measurable equivalence identifying `ARWStack V` with `(V → ℕ → V) × (V → ℕ → ℕ)`. -/
def arwStackMeasurableEquiv (V : Type*) [MeasurableSpace V] :
    ARWStack V ≃ᵐ (V → ℕ → V) × (V → ℕ → ℕ) where
  toEquiv := arwStackEquiv V
  measurable_toFun := comap_measurable (arwStackEquiv V)
  measurable_invFun := by
    rw [measurable_iff_comap_le]
    let m : MeasurableSpace ((V → ℕ → V) × (V → ℕ → ℕ)) := inferInstance
    change MeasurableSpace.comap (arwStackEquiv V).symm
      (MeasurableSpace.comap (arwStackEquiv V) m) ≤ m
    rw [MeasurableSpace.comap_comp]; exact MeasurableSpace.comap_id.le

/-- Underlying function of `arwStackMeasurableEquiv`. -/
@[simp] theorem arwStackMeasurableEquiv_apply [MeasurableSpace V] (ω : ARWStack V) :
    arwStackMeasurableEquiv V ω = (ω.move, ω.sleep) := rfl

/-- Inverse evaluation of `arwStackMeasurableEquiv`. -/
@[simp] theorem arwStackMeasurableEquiv_symm_apply [MeasurableSpace V]
    (p : (V → ℕ → V) × (V → ℕ → ℕ)) : (arwStackMeasurableEquiv V).symm p = ⟨p.1, p.2⟩ := rfl

/-- The movement projection `ARWStack.move` is measurable. -/
theorem measurable_move [MeasurableSpace V] : Measurable (ARWStack.move (V := V)) :=
  measurable_fst.comp (arwStackMeasurableEquiv V).measurable

/-- The sleep-count projection `ARWStack.sleep` is measurable. -/
theorem measurable_sleep [MeasurableSpace V] : Measurable (ARWStack.sleep (V := V)) :=
  measurable_snd.comp (arwStackMeasurableEquiv V).measurable

/-- Sleep indicator `χ_x(m) = 1_{g(x, m) > 0} ∈ {0, 1}`. -/
def sleepInd (g : V → ℕ → ℕ) (x : V) (m : ℕ) : ℕ := if 0 < g x m then 1 else 0

/-- `sleepInd` is bounded above by `1`. -/
theorem sleepInd_le_one (g : V → ℕ → ℕ) (x : V) (m : ℕ) : sleepInd g x m ≤ 1 := by
  unfold sleepInd; split_ifs <;> decide

/-- `sleepInd g x m = 1` if and only if `0 < g x m`. -/
@[simp] theorem sleepInd_eq_one_iff (g : V → ℕ → ℕ) (x : V) (m : ℕ) :
    sleepInd g x m = 1 ↔ 0 < g x m := by unfold sleepInd; split_ifs with h <;> simp [h]

section StepCount
variable [DecidableEq V]
/-- Step count `n_{x, y}(m) = |{0 ≤ k < m : ξ(x, k) = y}|`. -/
def stepCount (ξ : V → ℕ → V) (x y : V) (m : ℕ) : ℕ :=
  ((Finset.range m).filter (fun k ↦ ξ x k = y)).card

/-- At `m = 0`, `stepCount` vanishes. -/
@[simp] theorem stepCount_zero (ξ : V → ℕ → V) (x y : V) : stepCount ξ x y 0 = 0 := rfl

/-- Step-count recurrence when incrementing `m` by `1`. -/
theorem stepCount_succ (ξ : V → ℕ → V) (x y : V) (m : ℕ) :
    stepCount ξ x y (m + 1) = stepCount ξ x y m + if ξ x m = y then 1 else 0 := by
  unfold stepCount; rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs <;> simp [Finset.card_insert_of_notMem]

/-- `stepCount ξ x y` is monotone in `m`. -/
theorem stepCount_mono (ξ : V → ℕ → V) (x y : V) : Monotone (stepCount ξ x y) := fun _ _ hm ↦
  Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hm))

/-- Summing `stepCount ξ x y m` over a finite set `s` containing the first `m` targets is `m`. -/
theorem sum_stepCount_eq (ξ : V → ℕ → V) (x : V) {m : ℕ} {s : Finset V}
    (hs : ∀ k < m, ξ x k ∈ s) : ∑ y ∈ s, stepCount ξ x y m = m := by
  induction m with
  | zero => simp
  | succ m ih =>
    simp_rw [stepCount_succ, Finset.sum_add_distrib]
    rw [ih (fun k hk ↦ hs k (Nat.lt_succ_of_lt hk)), Finset.sum_ite_eq s (ξ x m),
      ite_eq_left (hs m (Nat.lt_succ_self m))]
end StepCount
end Stack

/-! ### Block boundaries, block index, and flattened instruction streams -/

section Blocks
variable (g₀ : ℕ → ℕ)
/-- Starting index `B(g₀, m) = ∑_{j < m} (g₀ j + 1)` of the `m`-th movement block. -/
def blockStart (m : ℕ) : ℕ := ∑ j ∈ Finset.range m, (g₀ j + 1)

/-- `blockStart g₀ 0 = 0`. -/
@[simp] theorem blockStart_zero : blockStart g₀ 0 = 0 := rfl

/-- Recurrence `blockStart g₀ (m + 1) = blockStart g₀ m + (g₀ m + 1)`. -/
theorem blockStart_succ (m : ℕ) : blockStart g₀ (m + 1) = blockStart g₀ m + (g₀ m + 1) := by
  simpa [blockStart] using Finset.sum_range_succ (fun j ↦ g₀ j + 1) m

/-- `blockStart g₀` is strictly monotone. -/
theorem blockStart_strictMono : StrictMono (blockStart g₀) :=
  strictMono_nat_of_lt_succ fun m ↦ by rw [blockStart_succ]; omega

/-- `blockStart g₀` is bounded below by the identity `m ≤ blockStart g₀ m`. -/
theorem le_blockStart (m : ℕ) : m ≤ blockStart g₀ m := by
  induction m with | zero => exact le_rfl | succ m ih => rw [blockStart_succ]; omega

/-- Computable block index `μ(g₀, t)` giving `blockStart g₀ m ≤ t < blockStart g₀ (m + 1)`. -/
def blockIndex (t : ℕ) : ℕ :=
  ((Finset.range (t + 1)).filter (fun m ↦ blockStart g₀ (m + 1) ≤ t)).card

private theorem blockIndex_eq_of_bounds {g₀ : ℕ → ℕ} {t m : ℕ}
    (h₁ : blockStart g₀ m ≤ t) (h₂ : t < blockStart g₀ (m + 1)) : blockIndex g₀ t = m := by
  have hf : (Finset.range (t + 1)).filter (fun k ↦ blockStart g₀ (k + 1) ≤ t) = Finset.range m := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; constructor
    · intro ⟨_, hk⟩
      exact Nat.lt_of_succ_lt_succ ((blockStart_strictMono g₀).lt_iff_lt.mp (lt_of_le_of_lt hk h₂))
    · intro hk; have hk1 : k + 1 ≤ m := hk
      have hbk : blockStart g₀ (k + 1) ≤ t := le_trans ((blockStart_strictMono g₀).monotone hk1) h₁
      have := le_blockStart g₀ (k + 1); exact ⟨by omega, hbk⟩
  unfold blockIndex; rw [hf, Finset.card_range]

private theorem exists_block_bounds (t : ℕ) :
    ∃ m, blockStart g₀ m ≤ t ∧ t < blockStart g₀ (m + 1) := by
  induction t with
  | zero => exact ⟨0, le_rfl, by rw [blockStart_succ, blockStart_zero]; omega⟩
  | succ t ih =>
    rcases ih with ⟨m, hm₁, hm₂⟩; by_cases hlt : t + 1 < blockStart g₀ (m + 1)
    · exact ⟨m, Nat.le_succ_of_le hm₁, hlt⟩
    · have heq : t + 1 = blockStart g₀ (m + 1) := by omega
      exact ⟨m + 1, heq.ge, by rw [heq, blockStart_succ g₀ (m + 1)]; omega⟩

/-- Lower bound `blockStart g₀ (blockIndex g₀ t) ≤ t`. -/
theorem blockStart_blockIndex_le (t : ℕ) : blockStart g₀ (blockIndex g₀ t) ≤ t := by
  rcases exists_block_bounds g₀ t with ⟨m, h₁, h₂⟩; rwa [blockIndex_eq_of_bounds h₁ h₂]

/-- Strict upper bound `t < blockStart g₀ (blockIndex g₀ t + 1)`. -/
theorem lt_blockStart_blockIndex_succ (t : ℕ) : t < blockStart g₀ (blockIndex g₀ t + 1) := by
  rcases exists_block_bounds g₀ t with ⟨m, h₁, h₂⟩; rwa [blockIndex_eq_of_bounds h₁ h₂]

/-- Characterization of `blockIndex g₀ t = m` by the unique enclosing block interval. -/
theorem blockIndex_eq_iff {g₀ : ℕ → ℕ} {t m : ℕ} :
    blockIndex g₀ t = m ↔ blockStart g₀ m ≤ t ∧ t < blockStart g₀ (m + 1) :=
  ⟨fun h ↦ h ▸ ⟨blockStart_blockIndex_le g₀ t, lt_blockStart_blockIndex_succ g₀ t⟩,
    fun ⟨h₁, h₂⟩ ↦ blockIndex_eq_of_bounds h₁ h₂⟩

/-- `blockIndex g₀` is monotone in `t`. -/
theorem blockIndex_mono : Monotone (blockIndex g₀) := fun t₁ t₂ ht ↦
  Nat.lt_succ_iff.mp ((blockStart_strictMono g₀).lt_iff_lt.mp
    (lt_of_le_of_lt (le_trans (blockStart_blockIndex_le g₀ t₁) ht)
      (lt_blockStart_blockIndex_succ g₀ t₂)))

/-- `blockIndex g₀ 0 = 0`. -/
@[simp] theorem blockIndex_zero : blockIndex g₀ 0 = 0 :=
  blockIndex_eq_of_bounds le_rfl (by rw [blockStart_succ, blockStart_zero]; omega)

/-- `blockIndex g₀` is a left inverse to `blockStart g₀`. -/
@[simp] theorem blockIndex_blockStart (m : ℕ) : blockIndex g₀ (blockStart g₀ m) = m :=
  blockIndex_eq_of_bounds le_rfl (by rw [blockStart_succ]; omega)

/-- Any offset `r ≤ g₀ m` from `blockStart g₀ m` remains in block `m`. -/
theorem blockIndex_blockStart_add {m r : ℕ} (hr : r ≤ g₀ m) :
    blockIndex g₀ (blockStart g₀ m + r) = m :=
  blockIndex_eq_of_bounds (Nat.le_add_right _ _) (by rw [blockStart_succ]; omega)

/-- Strictly inside a sleep run, incrementing `t` keeps `blockIndex` unchanged. -/
theorem blockIndex_succ_eq_of_lt {g₀ : ℕ → ℕ} {t : ℕ}
    (h : t < blockStart g₀ (blockIndex g₀ t) + g₀ (blockIndex g₀ t)) :
    blockIndex g₀ (t + 1) = blockIndex g₀ t :=
  blockIndex_eq_of_bounds (Nat.le_succ_of_le (blockStart_blockIndex_le g₀ t))
    (by rw [blockStart_succ]; omega)

/-- At the movement boundary of a block, incrementing `t` advances `blockIndex` by `1`. -/
theorem blockIndex_succ_eq_succ_of_eq {g₀ : ℕ → ℕ} {t : ℕ}
    (h : t = blockStart g₀ (blockIndex g₀ t) + g₀ (blockIndex g₀ t)) :
    blockIndex g₀ (t + 1) = blockIndex g₀ t + 1 := by
  have heq : t + 1 = blockStart g₀ (blockIndex g₀ t + 1) := by rw [blockStart_succ]; omega
  rw [heq, blockIndex_blockStart]
end Blocks

section FlatAndShift
variable {V : Type*}
/-- Flattened instruction stream `I(ξ₀, g₀)`: `g₀ m` sleep steps followed by `.move (ξ₀ m)`. -/
def flatInstr (ξ₀ : ℕ → V) (g₀ : ℕ → ℕ) (t : ℕ) : ARWInstr V :=
  if t = blockStart g₀ (blockIndex g₀ t) + g₀ (blockIndex g₀ t) then
    .move (ξ₀ (blockIndex g₀ t))
  else .sleep

/-- Characterization of when the flattened instruction stream emits `.move y`. -/
theorem flatInstr_eq_move_iff (ξ₀ : ℕ → V) (g₀ : ℕ → ℕ) (t : ℕ) (y : V) :
    flatInstr ξ₀ g₀ t = .move y ↔
      t = blockStart g₀ (blockIndex g₀ t) + g₀ (blockIndex g₀ t) ∧ ξ₀ (blockIndex g₀ t) = y := by
  unfold flatInstr; split_ifs with h
  · exact ⟨fun h' ↦ ⟨h, ARWInstr.move.inj h'⟩, fun ⟨_, hy⟩ ↦ congrArg ARWInstr.move hy⟩
  · exact ⟨(fun h' ↦ by cases h'), fun ⟨ht, _⟩ ↦ (h ht).elim⟩

/-- Characterization of when the flattened instruction stream emits `.sleep`. -/
theorem flatInstr_eq_sleep_iff (ξ₀ : ℕ → V) (g₀ : ℕ → ℕ) (t : ℕ) :
    flatInstr ξ₀ g₀ t = .sleep ↔ t < blockStart g₀ (blockIndex g₀ t) + g₀ (blockIndex g₀ t) := by
  have hlt := lt_blockStart_blockIndex_succ g₀ t; rw [blockStart_succ] at hlt
  unfold flatInstr; split_ifs with h
  · exact ⟨(fun h' ↦ by cases h'), (fun hlt' ↦ by omega)⟩
  · exact ⟨(fun _ ↦ by omega), (fun _ ↦ rfl)⟩

/-- At offset `r < g₀ m` inside block `m`, `flatInstr` emits `.sleep`. -/
theorem flatInstr_blockStart_add_eq_sleep (ξ₀ : ℕ → V) (g₀ : ℕ → ℕ) {m r : ℕ} (hr : r < g₀ m) :
    flatInstr ξ₀ g₀ (blockStart g₀ m + r) = .sleep := by
  rw [flatInstr_eq_sleep_iff, blockIndex_blockStart_add g₀ (le_of_lt hr)]; omega

/-- At offset `g₀ m` at the end of block `m`, `flatInstr` emits `.move (ξ₀ m)`. -/
theorem flatInstr_blockStart_add_eq_move (ξ₀ : ℕ → V) (g₀ : ℕ → ℕ) (m : ℕ) :
    flatInstr ξ₀ g₀ (blockStart g₀ m + g₀ m) = .move (ξ₀ m) := by
  rw [flatInstr_eq_move_iff, blockIndex_blockStart_add g₀ le_rfl]; exact ⟨rfl, rfl⟩

/-- Executing a movement instruction in `flatInstr` advances `blockIndex` by `1`. -/
theorem blockIndex_succ_of_flatInstr_move {ξ₀ : ℕ → V} {g₀ : ℕ → ℕ} {t : ℕ} {y : V}
    (h : flatInstr ξ₀ g₀ t = .move y) : blockIndex g₀ (t + 1) = blockIndex g₀ t + 1 :=
  blockIndex_succ_eq_succ_of_eq ((flatInstr_eq_move_iff ξ₀ g₀ t y).mp h).1

/-- Executing a sleep instruction in `flatInstr` keeps `blockIndex` unchanged. -/
theorem blockIndex_succ_of_flatInstr_sleep {ξ₀ : ℕ → V} {g₀ : ℕ → ℕ} {t : ℕ}
    (h : flatInstr ξ₀ g₀ t = .sleep) : blockIndex g₀ (t + 1) = blockIndex g₀ t :=
  blockIndex_succ_eq_of_lt ((flatInstr_eq_sleep_iff ξ₀ g₀ t).mp h)

/-- If `flatInstr` emits `.sleep` at flat time `t`, then `0 < g₀ (blockIndex g₀ t)`. -/
theorem sleep_pos_of_flatInstr_eq_sleep {ξ₀ : ℕ → V} {g₀ : ℕ → ℕ} {t : ℕ}
    (h : flatInstr ξ₀ g₀ t = .sleep) : 0 < g₀ (blockIndex g₀ t) := by
  have hlt := (flatInstr_eq_sleep_iff ξ₀ g₀ t).mp h
  have hle := blockStart_blockIndex_le g₀ t; omega

/-- If `flatInstr` emits `.sleep` at flat time `t`, the sleep indicator of the block is `1`. -/
theorem sleepInd_eq_one_of_flatInstr_sleep {ξ₀ : ℕ → V} {g : V → ℕ → ℕ} {x : V} {t : ℕ}
    (h : flatInstr ξ₀ (g x) t = .sleep) : sleepInd g x (blockIndex (g x) t) = 1 :=
  (sleepInd_eq_one_iff g x (blockIndex (g x) t)).mpr (sleep_pos_of_flatInstr_eq_sleep h)

/-- Shift each site `x` of an instruction stack `ω` forward by `m x` movement blocks. -/
def shiftStack (m : V → ℕ) (ω : ARWStack V) : ARWStack V :=
  ⟨fun x k ↦ ω.move x (m x + k), fun x k ↦ ω.sleep x (m x + k)⟩

/-- Movement entry of `shiftStack m ω`. -/
@[simp] theorem shiftStack_move (m : V → ℕ) (ω : ARWStack V) (x : V) (k : ℕ) :
    (shiftStack m ω).move x k = ω.move x (m x + k) := rfl

/-- Sleep-count entry of `shiftStack m ω`. -/
@[simp] theorem shiftStack_sleep (m : V → ℕ) (ω : ARWStack V) (x : V) (k : ℕ) :
    (shiftStack m ω).sleep x k = ω.sleep x (m x + k) := rfl

/-- Block-start additivity under shifting the sleep sequence by `m`. -/
theorem blockStart_shift (g₀ : ℕ → ℕ) (m k : ℕ) :
    blockStart g₀ (m + k) = blockStart g₀ m + blockStart (fun j ↦ g₀ (m + j)) k :=
  Finset.sum_range_add (fun j ↦ g₀ j + 1) m k

/-- Block-index equivariance under shifting by `blockStart g₀ m`. -/
theorem blockIndex_shift (g₀ : ℕ → ℕ) (m t : ℕ) :
    blockIndex g₀ (blockStart g₀ m + t) = m + blockIndex (fun j ↦ g₀ (m + j)) t := by
  have h₁ := blockStart_blockIndex_le (fun j ↦ g₀ (m + j)) t
  have h₂ := lt_blockStart_blockIndex_succ (fun j ↦ g₀ (m + j)) t
  refine blockIndex_eq_of_bounds (by rw [blockStart_shift]; omega)
    (by rw [Nat.add_assoc, blockStart_shift]; omega)

/-- Flattened instruction-stream equivariance under shifting by `m` complete blocks. -/
theorem flatInstr_shift (ξ₀ : ℕ → V) (g₀ : ℕ → ℕ) (m t : ℕ) :
    flatInstr ξ₀ g₀ (blockStart g₀ m + t) =
      flatInstr (fun j ↦ ξ₀ (m + j)) (fun j ↦ g₀ (m + j)) t := by
  have hi := blockIndex_shift g₀ m t; unfold flatInstr; rw [hi, blockStart_shift]
  set k := blockIndex (fun j ↦ g₀ (m + j)) t
  have hc : (blockStart g₀ m + t = blockStart g₀ m + blockStart (fun j ↦ g₀ (m + j)) k +
      g₀ (m + k)) ↔ t = blockStart (fun j ↦ g₀ (m + j)) k + g₀ (m + k) := by omega
  by_cases ht : t = blockStart (fun j ↦ g₀ (m + j)) k + g₀ (m + k)
  · rw [ite_eq_left (hc.mpr ht), ite_eq_left ht]
  · rw [ite_eq_right (fun h ↦ ht (hc.mp h)), ite_eq_right ht]
end FlatAndShift

/-! ### Non-vacuity witness on `Fin 2` -/

/-- Non-vacuity witness on `Fin 2`: moving a lone active particle from `0` to `1` and putting
the lone active particle at `1` to sleep commute on active sites, changing `(active 0, active 0)`
to `(zero, active 1)`. -/
theorem exists_nontrivial_arwState_comm_witness :
    ∃ (η : Fin 2 → ARWState) (x x' : Fin 2) (ι₁ ι₂ : ARWInstr (Fin 2)),
      x ≠ x' ∧ (η x).IsActive ∧ (η x').IsActive ∧
      applyInstr x' ι₂ (applyInstr x ι₁ η) = applyInstr x ι₁ (applyInstr x' ι₂ η) ∧
      applyInstr x' ι₂ (applyInstr x ι₁ η) ≠ η := by
  refine ⟨fun _ ↦ .active 0, 0, 1, .move 1, .sleep, by decide, rfl, rfl,
    applyInstr_comm_of_ne (by decide) (.move 1) .sleep rfl rfl, fun heq ↦ ?_⟩
  have hval : applyInstr (1 : Fin 2) .sleep
      (applyInstr (0 : Fin 2) (.move 1) (fun _ ↦ .active 0)) 0 = .zero := by
    simp [moveTrans, sleepTrans]
  exact absurd (hval ▸ congrFun heq 0) (by decide)

end ProbabilityTheory
