/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.StackMeasure

/-!
# Synchronous Parallel Toppling and Fractional Mass Transport for ARW

Deterministic round-by-round synchronous (parallel) activated random walk (ARW) dynamics on
`Fin d → ℤ` (for all `d : ℕ`) and fractional mass transport `fracMass`, together with the
increment-based stack representation `stackOfDir`, spatial shift equivariance under
`arwLatticeShift`, causal-cone locality, and stabilization constancy.

## Main declarations

In `namespace ProbabilityTheory`:
- **Increment-based stacks & shift**: `stackOfDir`, `stackOfDir_def`, `stackOfDir_move`,
  `stackOfDir_sleep`, `stackOfDir_move_mem_latticeNeighbors`, `stackOfDir_injective`,
  `exists_unique_stackOfDir_of_mem_latticeNeighbors`, `arwLatticeShift_stackOfDir`.
- **Synchronous toppling**: `syncStep`, `syncPair`, `syncFlatOdom`, `syncConfig`, `syncInstr`,
  `syncMoves`, `syncInCount`, `syncMoveOdom`, `syncFlatOdom_def`, `syncConfig_def`,
  `syncInstr_def`, `syncMoves_def`, `syncInCount_def`, `syncMoveOdom_def`,
  `syncMoves_iff_exists_move`, `syncFlatOdom_mono`, `syncFlatOdom_le`, `syncMoveOdom_mono`,
  `syncMoveOdom_le_syncFlatOdom`, `syncMoveOdom_le`, `particleCount_syncConfig_succ`,
  `sync_mass_balance`, `syncConfig_eq_sleepy_iff`, `syncFlatOdom_shift`, `syncConfig_shift`,
  `syncMoveOdom_shift`, `sync_congr_of_move_lt_on_box`, `sync_congr_of_move_lt`,
  `sync_eq_of_eq_on_box`.
- **Fractional mass transport**: `fracMass`, `fracMass_zero`, `fracMass_succ`, `fracMass_nonneg`,
  `fracMass_eq_zero_of_siteInfNorm_sub_gt`, `sum_fracMass_origin`, `sum_fracMass_target`,
  `fracMass_shift`, `fracMass_const_after_stabilize`.
-/

@[expose] public section
open PaperLib.ProbabilityTheory
namespace ProbabilityTheory

/-! ### 1. Increment-Based Stack Representation and Spatial Shift -/

section StackOfDir
variable {d : ℕ}

/-- Build an `ARWStack (Fin d → ℤ)` from increment directions `dir` and sleep counts `sleep`. -/
def stackOfDir (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (sleep : (Fin d → ℤ) → ℕ → ℕ) :
    ARWStack (Fin d → ℤ) :=
  ⟨fun x k ↦ x + latticeSignedBasis d (dir x k), sleep⟩

/-- Definitional expansion of `stackOfDir`. -/
theorem stackOfDir_def (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (sleep : (Fin d → ℤ) → ℕ → ℕ) :
    stackOfDir dir sleep = ⟨fun x k ↦ x + latticeSignedBasis d (dir x k), sleep⟩ := rfl

/-- Movement target entry of `stackOfDir`. -/
@[simp, grind =] theorem stackOfDir_move (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (x : Fin d → ℤ) (k : ℕ) :
    (stackOfDir dir sleep).move x k = x + latticeSignedBasis d (dir x k) := rfl

/-- Sleep-count entry of `stackOfDir`. -/
@[simp, grind =] theorem stackOfDir_sleep (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (x : Fin d → ℤ) (k : ℕ) :
    (stackOfDir dir sleep).sleep x k = sleep x k := rfl

/-- Every movement target of `stackOfDir dir sleep` is a nearest neighbor of its source site. -/
theorem stackOfDir_move_mem_latticeNeighbors (dir : (Fin d → ℤ) → ℕ → Fin d × Bool)
    (sleep : (Fin d → ℤ) → ℕ → ℕ) (x : Fin d → ℤ) (k : ℕ) :
    (stackOfDir dir sleep).move x k ∈ latticeNeighbors d x :=
  add_latticeSignedBasis_mem_latticeNeighbors x (dir x k)

/-- `stackOfDir` is injective in `(dir, sleep)`. -/
theorem stackOfDir_injective {dir₁ dir₂ : (Fin d → ℤ) → ℕ → Fin d × Bool}
    {sleep₁ sleep₂ : (Fin d → ℤ) → ℕ → ℕ}
    (h : stackOfDir dir₁ sleep₁ = stackOfDir dir₂ sleep₂) : dir₁ = dir₂ ∧ sleep₁ = sleep₂ :=
  ⟨funext fun x ↦ funext fun k ↦ latticeSignedBasis_injective d
    (add_left_cancel (congrFun (congrFun (congrArg ARWStack.move h) x) k)),
    congrArg ARWStack.sleep h⟩

/-- Every nearest-neighbor `ARWStack (Fin d → ℤ)` is uniquely `stackOfDir dir ω.sleep`. -/
theorem exists_unique_stackOfDir_of_mem_latticeNeighbors (ω : ARWStack (Fin d → ℤ))
    (hω : ∀ x k, ω.move x k ∈ latticeNeighbors d x) :
    ∃! dir : (Fin d → ℤ) → ℕ → Fin d × Bool, stackOfDir dir ω.sleep = ω := by
  classical
  let dir₀ : (Fin d → ℤ) → ℕ → Fin d × Bool :=
    fun x k ↦ Classical.choose (mem_latticeNeighbors_iff.mp (hω x k))
  have hs : stackOfDir dir₀ ω.sleep = ω := ARWStack.ext (funext fun x ↦ funext fun k ↦
    Classical.choose_spec (mem_latticeNeighbors_iff.mp (hω x k))) rfl
  exact ⟨dir₀, hs, fun _ hd ↦ (stackOfDir_injective (hd.trans hs.symm)).1⟩

/-- Spatial shift of `stackOfDir dir sleep` under `arwLatticeShift` shifts `dir` and `sleep`. -/
@[simp] theorem arwLatticeShift_stackOfDir (h : Fin d → ℤ)
    (dir : (Fin d → ℤ) → ℕ → Fin d × Bool) (sleep : (Fin d → ℤ) → ℕ → ℕ) :
    arwLatticeShift h (stackOfDir dir sleep) =
      stackOfDir (fun x k ↦ dir (x + h) k) (fun x k ↦ sleep (x + h) k) :=
  ARWStack.ext (funext fun x ↦ funext fun k ↦ by
    change x + h + latticeSignedBasis d (dir (x + h) k) - h =
      x + latticeSignedBasis d (dir (x + h) k); abel) rfl

end StackOfDir

/-! ### 2. Synchronous Parallel Toppling -/

section SyncHelpers

/-- Congruence for `blockStart` when sleep-count streams agree below `m`. -/
theorem blockStart_congr {g₁ g₂ : ℕ → ℕ} {m : ℕ} (h : ∀ j < m, g₁ j = g₂ j) :
    blockStart g₁ m = blockStart g₂ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [blockStart_succ, blockStart_succ, ih fun j hj ↦ h j (by omega), h m (by omega)]

private lemma blockIndex_le_self (g₀ : ℕ → ℕ) (u : ℕ) : blockIndex g₀ u ≤ u :=
  le_trans (le_blockStart g₀ _) (blockStart_blockIndex_le g₀ u)

/-- Congruence for `blockIndex` when sleep-count streams agree up to index `u`. -/
theorem blockIndex_congr {g₁ g₂ : ℕ → ℕ} {u : ℕ} (h : ∀ j ≤ u, g₁ j = g₂ j) :
    blockIndex g₁ u = blockIndex g₂ u := by
  set m := blockIndex g₁ u
  have h1 := blockStart_blockIndex_le g₁ u
  have h2 := lt_blockStart_blockIndex_succ g₁ u
  have hm := blockIndex_le_self g₁ u
  exact ((blockIndex_eq_iff (g₀ := g₂) (t := u) (m := m)).mpr
    ⟨by rwa [← blockStart_congr fun j hj ↦ h j (by omega)],
     by rwa [← blockStart_congr fun j hj ↦ h j (by omega)]⟩).symm

/-- Congruence for `flatInstr ... = .sleep` when sleep counts agree up to index `u`. -/
theorem flatInstr_eq_sleep_congr {V : Type*} {ξ₁ ξ₂ : ℕ → V} {g₁ g₂ : ℕ → ℕ} {u : ℕ}
    (hg : ∀ j ≤ u, g₁ j = g₂ j) : flatInstr ξ₁ g₁ u = .sleep ↔ flatInstr ξ₂ g₂ u = .sleep := by
  have hi := blockIndex_congr hg
  have hm := blockIndex_le_self g₁ u
  have hbs : blockStart g₁ (blockIndex g₁ u) = blockStart g₂ (blockIndex g₂ u) := by
    rw [← hi]; exact blockStart_congr fun j hj ↦ hg j (by omega)
  have hgm : g₁ (blockIndex g₁ u) = g₂ (blockIndex g₂ u) := by rw [← hi]; exact hg _ hm
  rw [flatInstr_eq_sleep_iff, flatInstr_eq_sleep_iff, hbs, hgm]

private lemma flatInstr_eq_move_target {V : Type*} {ξ₀ : ℕ → V} {g₀ : ℕ → ℕ} {u : ℕ}
    (h : flatInstr ξ₀ g₀ u ≠ .sleep) : flatInstr ξ₀ g₀ u = .move (ξ₀ (blockIndex g₀ u)) := by
  cases hι : flatInstr ξ₀ g₀ u with
  | sleep => exact (h hι).elim
  | move y => rw [((flatInstr_eq_move_iff ξ₀ g₀ u y).mp hι).2]

private lemma flatInstr_sub_move {d : ℕ} (ξ : ℕ → Fin d → ℤ) (g : ℕ → ℕ)
    (h : Fin d → ℤ) (u : ℕ) :
    flatInstr (fun k ↦ ξ k - h) g u =
      match flatInstr ξ g u with | .move y => .move (y - h) | .sleep => .sleep := by
  cases hι : flatInstr ξ g u with
  | sleep =>
    exact (flatInstr_eq_sleep_congr (ξ₁ := fun k ↦ ξ k - h) (ξ₂ := ξ) fun _ _ ↦ rfl).mpr hι
  | move y =>
    rcases (flatInstr_eq_move_iff ξ g u y).mp hι with ⟨hu, hy⟩
    exact (flatInstr_eq_move_iff (fun k ↦ ξ k - h) g u (y - h)).mpr ⟨hu, by rw [hy]⟩

private lemma particleCount_pos_of_isActive {s : ARWState} (hs : s.IsActive) :
    0 < s.particleCount := by
  rcases ARWState.isActive_iff_exists.mp hs with ⟨_, rfl⟩; simp

private lemma eq_zero_of_particleCount_eq_zero {s : ARWState} (h : s.particleCount = 0) :
    s = .zero := by
  cases s <;> first | rfl | simp at h

end SyncHelpers

section SyncToppling
variable (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))

/-- Single synchronous parallel update step `(u, η) ↦ (u', η')` on `Fin d → ℤ`. -/
def syncStep (d : ℕ) (ω : ARWStack (Fin d → ℤ))
    (p : ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → ARWState)) :
    ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → ARWState) :=
  let instr := fun x ↦ flatInstr (ω.move x) (ω.sleep x) (p.1 x)
  let moves := fun x ↦ (p.2 x).IsActive ∧ instr x ≠ .sleep
  let inC := fun x ↦
    ((latticeNeighbors d x).filter (fun y ↦ (p.2 y).IsActive ∧ instr y = .move x)).card
  (fun x ↦ if (p.2 x).IsActive then p.1 x + 1 else p.1 x,
   fun x ↦
    let cnt := (p.2 x).particleCount - (if moves x then 1 else 0) + inC x
    if cnt = 0 then .zero
    else if cnt = 1 ∧ inC x = 0 ∧ (p.2 x = .sleepy ∨ ((p.2 x).IsActive ∧ instr x = .sleep))
      then .sleepy else ARWState.ofNat cnt)

/-- Recursive pair `(syncFlatOdom, syncConfig)` at round `t : ℕ`. -/
def syncPair : ℕ → ((Fin d → ℤ) → ℕ) × ((Fin d → ℤ) → ARWState)
  | 0 => (fun _ ↦ 0, fun x ↦ ARWState.ofNat (η₀ x))
  | t + 1 => syncStep d ω (syncPair t)

/-- Flat toppling odometer `u_t(x)` of the synchronous parallel ARW dynamics after `t` rounds. -/
def syncFlatOdom (t : ℕ) (x : Fin d → ℤ) : ℕ := (syncPair d η₀ ω t).1 x

/-- Definitional expansion of `syncFlatOdom`. -/
theorem syncFlatOdom_def (t : ℕ) (x : Fin d → ℤ) :
    syncFlatOdom d η₀ ω t x = (syncPair d η₀ ω t).1 x := rfl

/-- Configuration `η_t(x)` of the synchronous parallel ARW dynamics after `t` rounds. -/
def syncConfig (t : ℕ) (x : Fin d → ℤ) : ARWState := (syncPair d η₀ ω t).2 x

/-- Definitional expansion of `syncConfig`. -/
theorem syncConfig_def (t : ℕ) (x : Fin d → ℤ) :
    syncConfig d η₀ ω t x = (syncPair d η₀ ω t).2 x := rfl

/-- The flattened instruction read at site `x` during synchronous round `t`. -/
def syncInstr (t : ℕ) (x : Fin d → ℤ) : ARWInstr (Fin d → ℤ) :=
  flatInstr (ω.move x) (ω.sleep x) (syncFlatOdom d η₀ ω t x)

/-- Definitional expansion of `syncInstr`. -/
theorem syncInstr_def (t : ℕ) (x : Fin d → ℤ) :
    syncInstr d η₀ ω t x = flatInstr (ω.move x) (ω.sleep x) (syncFlatOdom d η₀ ω t x) := rfl

/-- Predicate asserting that site `x` emits a movement instruction in synchronous round `t`. -/
def syncMoves (t : ℕ) (x : Fin d → ℤ) : Prop :=
  (syncConfig d η₀ ω t x).IsActive ∧ syncInstr d η₀ ω t x ≠ .sleep

/-- Definitional expansion of `syncMoves`. -/
theorem syncMoves_def (t : ℕ) (x : Fin d → ℤ) :
    syncMoves d η₀ ω t x ↔
      (syncConfig d η₀ ω t x).IsActive ∧ syncInstr d η₀ ω t x ≠ .sleep := Iff.rfl

/-- Decidability of `syncMoves`. -/
instance instDecidableSyncMoves (t : ℕ) (x : Fin d → ℤ) : Decidable (syncMoves d η₀ ω t x) :=
  inferInstanceAs
    (Decidable ((syncConfig d η₀ ω t x).IsActive ∧ syncInstr d η₀ ω t x ≠ .sleep))

/-- Characterization of `syncMoves` via an existential `.move y` instruction. -/
theorem syncMoves_iff_exists_move (t : ℕ) (x : Fin d → ℤ) :
    syncMoves d η₀ ω t x ↔
      (syncConfig d η₀ ω t x).IsActive ∧ ∃ y, syncInstr d η₀ ω t x = .move y :=
  ⟨fun ⟨ha, hne⟩ ↦ ⟨ha, _, flatInstr_eq_move_target hne⟩,
    fun ⟨ha, _, hy⟩ ↦ ⟨ha, fun hs ↦ by rw [hy] at hs; cases hs⟩⟩

/-- Number of nearest neighbors of `x` sending a particle to `x` during synchronous round `t`. -/
def syncInCount (t : ℕ) (x : Fin d → ℤ) : ℕ :=
  ((latticeNeighbors d x).filter
    (fun y ↦ (syncConfig d η₀ ω t y).IsActive ∧ syncInstr d η₀ ω t y = .move x)).card

/-- Definitional expansion of `syncInCount`. -/
theorem syncInCount_def (t : ℕ) (x : Fin d → ℤ) :
    syncInCount d η₀ ω t x =
      ((latticeNeighbors d x).filter
        (fun y ↦ (syncConfig d η₀ ω t y).IsActive ∧ syncInstr d η₀ ω t y = .move x)).card := rfl

/-- Movement odometer `blockIndex (ω.sleep x) (syncFlatOdom d η₀ ω t x)`. -/
def syncMoveOdom (t : ℕ) (x : Fin d → ℤ) : ℕ :=
  blockIndex (ω.sleep x) (syncFlatOdom d η₀ ω t x)

/-- Definitional expansion of `syncMoveOdom`. -/
theorem syncMoveOdom_def (t : ℕ) (x : Fin d → ℤ) :
    syncMoveOdom d η₀ ω t x = blockIndex (ω.sleep x) (syncFlatOdom d η₀ ω t x) := rfl

/-- Initial flat odometer is identically `0`. -/
@[simp, grind =] theorem syncFlatOdom_zero (x : Fin d → ℤ) : syncFlatOdom d η₀ ω 0 x = 0 := rfl

/-- Initial synchronous configuration embeds `η₀` as all-active states. -/
@[simp, grind =] theorem syncConfig_zero (x : Fin d → ℤ) :
    syncConfig d η₀ ω 0 x = ARWState.ofNat (η₀ x) := rfl

/-- Initial movement odometer is identically `0`. -/
@[simp, grind =] theorem syncMoveOdom_zero (x : Fin d → ℤ) :
    syncMoveOdom d η₀ ω 0 x = 0 := by simp [syncMoveOdom_def]

/-- One-round recurrence for `syncFlatOdom`. -/
theorem syncFlatOdom_succ (t : ℕ) (x : Fin d → ℤ) :
    syncFlatOdom d η₀ ω (t + 1) x =
      if (syncConfig d η₀ ω t x).IsActive then syncFlatOdom d η₀ ω t x + 1
      else syncFlatOdom d η₀ ω t x := rfl

/-- One-round recurrence for `syncConfig`. -/
theorem syncConfig_succ (t : ℕ) (x : Fin d → ℤ) :
    syncConfig d η₀ ω (t + 1) x =
      let cnt := (syncConfig d η₀ ω t x).particleCount -
        (if syncMoves d η₀ ω t x then 1 else 0) + syncInCount d η₀ ω t x
      if cnt = 0 then .zero
      else if cnt = 1 ∧ syncInCount d η₀ ω t x = 0 ∧
        (syncConfig d η₀ ω t x = .sleepy ∨
          ((syncConfig d η₀ ω t x).IsActive ∧ syncInstr d η₀ ω t x = .sleep))
        then .sleepy else ARWState.ofNat cnt := rfl

/-- Exact single-round particle-count update formula. -/
theorem particleCount_syncConfig_succ (t : ℕ) (x : Fin d → ℤ) :
    (syncConfig d η₀ ω (t + 1) x).particleCount = (syncConfig d η₀ ω t x).particleCount -
      (if syncMoves d η₀ ω t x then 1 else 0) + syncInCount d η₀ ω t x := by
  rw [syncConfig_succ]
  set cnt := (syncConfig d η₀ ω t x).particleCount -
    (if syncMoves d η₀ ω t x then 1 else 0) + syncInCount d η₀ ω t x
  change (if cnt = 0 then ARWState.zero else if cnt = 1 ∧ syncInCount d η₀ ω t x = 0 ∧
    (syncConfig d η₀ ω t x = .sleepy ∨ ((syncConfig d η₀ ω t x).IsActive ∧
      syncInstr d η₀ ω t x = .sleep)) then .sleepy else ARWState.ofNat cnt).particleCount = cnt
  split_ifs with h0 h1 <;> simp [*]

/-- `syncFlatOdom` is monotone in the round index `t`. -/
theorem syncFlatOdom_mono (x : Fin d → ℤ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    syncFlatOdom d η₀ ω t₁ x ≤ syncFlatOdom d η₀ ω t₂ x :=
  monotone_nat_of_le_succ (f := fun t ↦ syncFlatOdom d η₀ ω t x)
    (fun t ↦ by rw [syncFlatOdom_succ]; split_ifs <;> omega) h

/-- Each site fires at most once per synchronous round: `syncFlatOdom d η₀ ω t x ≤ t`. -/
theorem syncFlatOdom_le (t : ℕ) (x : Fin d → ℤ) : syncFlatOdom d η₀ ω t x ≤ t := by
  induction t with
  | zero => simp
  | succ t ih => rw [syncFlatOdom_succ]; split_ifs <;> omega

/-- One-round recurrence for the movement odometer `syncMoveOdom`. -/
theorem syncMoveOdom_succ (t : ℕ) (x : Fin d → ℤ) :
    syncMoveOdom d η₀ ω (t + 1) x =
      syncMoveOdom d η₀ ω t x + if syncMoves d η₀ ω t x then 1 else 0 := by
  rw [syncMoveOdom_def, syncMoveOdom_def, syncFlatOdom_succ]
  by_cases ha : (syncConfig d η₀ ω t x).IsActive
  · rw [ite_eq_left ha]
    by_cases hs : syncInstr d η₀ ω t x = .sleep
    · have hm : ¬ syncMoves d η₀ ω t x := fun h ↦ h.2 hs
      rw [ite_eq_right hm, add_zero]; exact blockIndex_succ_of_flatInstr_sleep hs
    · have hm : syncMoves d η₀ ω t x := ⟨ha, hs⟩
      rw [ite_eq_left hm]; exact blockIndex_succ_of_flatInstr_move (flatInstr_eq_move_target hs)
  · have hm : ¬ syncMoves d η₀ ω t x := fun h ↦ ha h.1; simp [ha, hm]

/-- `syncMoveOdom` is monotone in the round index `t`. -/
theorem syncMoveOdom_mono (x : Fin d → ℤ) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) :
    syncMoveOdom d η₀ ω t₁ x ≤ syncMoveOdom d η₀ ω t₂ x :=
  blockIndex_mono (ω.sleep x) (syncFlatOdom_mono d η₀ ω x h)

/-- Movement odometer is bounded above by the flat odometer. -/
theorem syncMoveOdom_le_syncFlatOdom (t : ℕ) (x : Fin d → ℤ) :
    syncMoveOdom d η₀ ω t x ≤ syncFlatOdom d η₀ ω t x :=
  blockIndex_le_self (ω.sleep x) (syncFlatOdom d η₀ ω t x)

/-- Movement odometer after `t` synchronous rounds is at most `t`. -/
theorem syncMoveOdom_le (t : ℕ) (x : Fin d → ℤ) : syncMoveOdom d η₀ ω t x ≤ t :=
  le_trans (syncMoveOdom_le_syncFlatOdom d η₀ ω t x) (syncFlatOdom_le d η₀ ω t x)

/-- Site-wise mass balance for synchronous parallel ARW toppling at every round `t` and site `x`. -/
theorem sync_mass_balance (t : ℕ) (x : Fin d → ℤ) :
    η₀ x + ∑ y ∈ latticeNeighbors d x, stepCount ω.move y x (syncMoveOdom d η₀ ω t y) =
      (syncConfig d η₀ ω t x).particleCount + syncMoveOdom d η₀ ω t x := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hstep : ∀ y, stepCount ω.move y x (syncMoveOdom d η₀ ω (t + 1) y) =
        stepCount ω.move y x (syncMoveOdom d η₀ ω t y) +
          if (syncConfig d η₀ ω t y).IsActive ∧ syncInstr d η₀ ω t y = .move x
            then 1 else 0 := by
      intro y; rw [syncMoveOdom_succ]
      by_cases hm : syncMoves d η₀ ω t y
      · rw [ite_eq_left hm, stepCount_succ]
        have hι : syncInstr d η₀ ω t y = .move (ω.move y (syncMoveOdom d η₀ ω t y)) :=
          flatInstr_eq_move_target hm.2
        have hiff : ω.move y (syncMoveOdom d η₀ ω t y) = x ↔
            (syncConfig d η₀ ω t y).IsActive ∧ syncInstr d η₀ ω t y = .move x := by
          rw [hι]
          exact ⟨fun h ↦ ⟨hm.1, congrArg ARWInstr.move h⟩, fun h ↦ ARWInstr.move.inj h.2⟩
        by_cases hmx : ω.move y (syncMoveOdom d η₀ ω t y) = x
        · rw [ite_eq_left hmx, ite_eq_left (hiff.mp hmx)]
        · rw [ite_eq_right hmx, ite_eq_right fun h ↦ hmx (hiff.mpr h)]
      · rw [ite_eq_right hm, add_zero]
        have hno : ¬ ((syncConfig d η₀ ω t y).IsActive ∧ syncInstr d η₀ ω t y = .move x) :=
          fun ⟨ha, hι⟩ ↦ hm ⟨ha, fun hs ↦ by rw [hι] at hs; cases hs⟩
        simp [hno]
    simp_rw [hstep, Finset.sum_add_distrib]
    rw [show ∑ y ∈ latticeNeighbors d x, (if (syncConfig d η₀ ω t y).IsActive ∧
        syncInstr d η₀ ω t y = .move x then 1 else 0) = syncInCount d η₀ ω t x by
        rw [syncInCount_def, Finset.card_filter],
      particleCount_syncConfig_succ, syncMoveOdom_succ]
    by_cases hm : syncMoves d η₀ ω t x
    · have hpos := particleCount_pos_of_isActive hm.1
      rw [ite_eq_left hm]; omega
    · rw [ite_eq_right hm]; omega

private lemma not_sleep_of_syncConfig_eq_zero (t : ℕ) (x : Fin d → ℤ)
    (h0 : syncConfig d η₀ ω t x = .zero) (hpos : 0 < syncFlatOdom d η₀ ω t x) :
    flatInstr (ω.move x) (ω.sleep x) (syncFlatOdom d η₀ ω t x - 1) ≠ .sleep := by
  induction t with
  | zero => simp at hpos
  | succ t ih =>
    have hcnt : (syncConfig d η₀ ω (t + 1) x).particleCount = 0 := by rw [h0]; rfl
    rw [particleCount_syncConfig_succ] at hcnt
    rw [syncFlatOdom_succ] at hpos ⊢
    by_cases ha : (syncConfig d η₀ ω t x).IsActive
    · rw [ite_eq_left ha, Nat.add_sub_cancel]
      have hpos_pc := particleCount_pos_of_isActive ha
      by_cases hm : syncMoves d η₀ ω t x
      · exact hm.2
      · rw [ite_eq_right hm] at hcnt; omega
    · rw [ite_eq_right ha] at hpos ⊢
      have hm : ¬ syncMoves d η₀ ω t x := fun h ↦ ha h.1
      rw [ite_eq_right hm] at hcnt
      exact ih (eq_zero_of_particleCount_eq_zero (by omega)) hpos

/-- Exact state reconstruction formula for singly occupied sites in synchronous ARW. -/
theorem syncConfig_eq_sleepy_iff (t : ℕ) (x : Fin d → ℤ)
    (h1 : (syncConfig d η₀ ω t x).particleCount = 1) :
    syncConfig d η₀ ω t x = .sleepy ↔ 0 < syncFlatOdom d η₀ ω t x ∧
      flatInstr (ω.move x) (ω.sleep x) (syncFlatOdom d η₀ ω t x - 1) = .sleep := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hcnt : (syncConfig d η₀ ω t x).particleCount -
        (if syncMoves d η₀ ω t x then 1 else 0) + syncInCount d η₀ ω t x = 1 := by
      simpa [particleCount_syncConfig_succ] using h1
    by_cases ha : (syncConfig d η₀ ω t x).IsActive
    · rw [syncFlatOdom_succ, ite_eq_left ha, Nat.add_sub_cancel]
      by_cases hs : syncInstr d η₀ ω t x = .sleep
      · have hnm : ¬ syncMoves d η₀ ω t x := fun h ↦ h.2 hs
        rw [ite_eq_right hnm] at hcnt
        have hpos_pc := particleCount_pos_of_isActive ha
        have hin0 : syncInCount d η₀ ω t x = 0 := by omega
        have hpt1 : (syncConfig d η₀ ω t x).particleCount = 1 := by omega
        exact ⟨fun _ ↦ ⟨Nat.succ_pos _, hs⟩,
          fun _ ↦ by rw [syncConfig_succ]; simp [hnm, hpt1, hin0, ha, hs]⟩
      · have hns : syncConfig d η₀ ω t x ≠ .sleepy := fun h ↦ by
          rw [h] at ha; exact ARWState.not_isActive_sleepy ha
        rw [show syncConfig d η₀ ω (t + 1) x = ARWState.ofNat 1 by
          rw [syncConfig_succ]; simp [hcnt, hns, hs]]
        exact ⟨fun h ↦ absurd h (ARWState.ofNat_ne_sleepy 1), fun h ↦ absurd h.2 hs⟩
    · have hnm : ¬ syncMoves d η₀ ω t x := fun h ↦ ha h.1
      rw [ite_eq_right hnm] at hcnt
      rw [syncFlatOdom_succ, ite_eq_right ha]
      cases hη : syncConfig d η₀ ω t x with
      | zero =>
        rw [hη] at hcnt; simp only [ARWState.particleCount_zero] at hcnt
        have hin1 : syncInCount d η₀ ω t x = 1 := by omega
        rw [show syncConfig d η₀ ω (t + 1) x = ARWState.ofNat 1 by
          rw [syncConfig_succ]; simp [hnm, hη, hin1]]
        exact ⟨fun h ↦ absurd h (ARWState.ofNat_ne_sleepy 1),
          fun ⟨hp, hs⟩ ↦ absurd hs (not_sleep_of_syncConfig_eq_zero d η₀ ω t x hη hp)⟩
      | sleepy =>
        rw [hη] at hcnt; simp only [ARWState.particleCount_sleepy] at hcnt
        have hin0 : syncInCount d η₀ ω t x = 0 := by omega
        rw [show syncConfig d η₀ ω (t + 1) x = .sleepy by
          rw [syncConfig_succ]; simp [hnm, hη, hin0]]
        exact ⟨fun _ ↦ (ih (by rw [hη]; rfl)).mp hη, fun _ ↦ rfl⟩
      | active n => exact (ha (by rw [hη]; exact ARWState.isActive_active_prop n)).elim

private lemma syncPair_shift (h : Fin d → ℤ) (t : ℕ) :
    (∀ x, syncFlatOdom d (fun z ↦ η₀ (z + h)) (arwLatticeShift h ω) t x =
      syncFlatOdom d η₀ ω t (x + h)) ∧
    (∀ x, syncConfig d (fun z ↦ η₀ (z + h)) (arwLatticeShift h ω) t x =
      syncConfig d η₀ ω t (x + h)) := by
  induction t with
  | zero => exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
  | succ t ih =>
    rcases ih with ⟨ihu, ihη⟩
    have hinstr : ∀ y, syncInstr d (fun z ↦ η₀ (z + h)) (arwLatticeShift h ω) t y =
        match syncInstr d η₀ ω t (y + h) with
        | .move z => .move (z - h) | .sleep => .sleep := fun y ↦ by
      have hm : (arwLatticeShift h ω).move y = fun k ↦ ω.move (y + h) k - h :=
        funext fun k ↦ arwLatticeShift_move h ω y k
      have hs : (arwLatticeShift h ω).sleep y = ω.sleep (y + h) :=
        funext fun k ↦ arwLatticeShift_sleep h ω y k
      rw [syncInstr_def, hm, hs, ihu y]
      exact flatInstr_sub_move _ _ h _
    have hs : ∀ y, (syncInstr d (fun z ↦ η₀ (z + h)) (arwLatticeShift h ω) t y = .sleep) ↔
        (syncInstr d η₀ ω t (y + h) = .sleep) := fun y ↦ by
      rw [hinstr y]; cases syncInstr d η₀ ω t (y + h) <;> simp
    have hm : ∀ x, syncMoves d (fun z ↦ η₀ (z + h)) (arwLatticeShift h ω) t x ↔
        syncMoves d η₀ ω t (x + h) := fun x ↦ by
      rw [syncMoves_def, syncMoves_def, ihη x]
      exact and_congr_right fun _ ↦ not_congr (hs x)
    have hin : ∀ x, syncInCount d (fun z ↦ η₀ (z + h)) (arwLatticeShift h ω) t x =
        syncInCount d η₀ ω t (x + h) := fun x ↦ by
      rw [syncInCount_def, syncInCount_def, latticeNeighbors_add, Finset.filter_image,
        Finset.card_image_of_injective _ (add_left_injective h)]
      congr 1; ext y
      simp only [Finset.mem_filter, ihη y, hinstr y]
      refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
      cases syncInstr d η₀ ω t (y + h) with
      | sleep => simp
      | move z =>
        simp only [ARWInstr.move.injEq]
        exact ⟨fun hz ↦ by rw [← hz]; abel, fun hz ↦ by rw [hz]; abel⟩
    exact ⟨fun x ↦ by simp only [syncFlatOdom_succ, ihη x, ihu x],
      fun x ↦ by simp only [syncConfig_succ, ihη x, hin x, hm x, hs x]⟩

/-- Strict spatial shift-equivariance of `syncFlatOdom` under `arwLatticeShift`. -/
theorem syncFlatOdom_shift (h : Fin d → ℤ) (t : ℕ) (x : Fin d → ℤ) :
    syncFlatOdom d (fun z ↦ η₀ (z + h)) (arwLatticeShift h ω) t x =
      syncFlatOdom d η₀ ω t (x + h) := (syncPair_shift d η₀ ω h t).1 x

/-- Strict spatial shift-equivariance of `syncConfig` under `arwLatticeShift`. -/
theorem syncConfig_shift (h : Fin d → ℤ) (t : ℕ) (x : Fin d → ℤ) :
    syncConfig d (fun z ↦ η₀ (z + h)) (arwLatticeShift h ω) t x =
      syncConfig d η₀ ω t (x + h) := (syncPair_shift d η₀ ω h t).2 x

/-- Strict spatial shift-equivariance of `syncMoveOdom` under `arwLatticeShift`. -/
theorem syncMoveOdom_shift (h : Fin d → ℤ) (t : ℕ) (x : Fin d → ℤ) :
    syncMoveOdom d (fun z ↦ η₀ (z + h)) (arwLatticeShift h ω) t x =
      syncMoveOdom d η₀ ω t (x + h) := by
  have hs : (arwLatticeShift h ω).sleep x = ω.sleep (x + h) :=
    funext fun k ↦ arwLatticeShift_sleep h ω x k
  rw [syncMoveOdom_def, hs, syncFlatOdom_shift, syncMoveOdom_def]

end SyncToppling

section SyncLocality

/-- Causal-cone locality under strict `< syncMoveOdom` agreement on `latticeBox d (R + t)`. -/
theorem sync_congr_of_move_lt_on_box {d R t : ℕ}
    {η₁ η₂ : (Fin d → ℤ) → ℕ} {ω₁ ω₂ : ARWStack (Fin d → ℤ)}
    (hη : ∀ y ∈ latticeBox d (R + t), η₁ y = η₂ y)
    (hsleep : ∀ y ∈ latticeBox d (R + t), ∀ k < t, ω₁.sleep y k = ω₂.sleep y k)
    (hmove : ∀ y ∈ latticeBox d (R + t),
      ∀ j < syncMoveOdom d η₁ ω₁ t y, ω₁.move y j = ω₂.move y j) :
    ∀ s ≤ t, ∀ x ∈ latticeBox d (R + (t - s)),
      syncFlatOdom d η₁ ω₁ s x = syncFlatOdom d η₂ ω₂ s x ∧
      syncConfig d η₁ ω₁ s x = syncConfig d η₂ ω₂ s x := by
  intro s hs
  induction s with
  | zero => intro x hx; exact ⟨rfl, by simp [hη x (by simpa using hx)]⟩
  | succ s ih =>
    have hprev := ih (Nat.le_of_succ_le hs); intro x hx
    have hxp : x ∈ latticeBox d (R + (t - s)) := latticeBox_mono (by omega) hx
    have hyi : ∀ y ∈ latticeBox d (R + (t - s)),
        (syncInstr d η₁ ω₁ s y = .sleep ↔ syncInstr d η₂ ω₂ s y = .sleep) ∧
        ((syncConfig d η₁ ω₁ s y).IsActive →
          syncInstr d η₁ ω₁ s y = syncInstr d η₂ ω₂ s y) := by
      intro y hy
      have hyb : y ∈ latticeBox d (R + t) := latticeBox_mono (by omega) hy
      have hu := (hprev y hy).1
      have hsg : ∀ j ≤ syncFlatOdom d η₁ ω₁ s y, ω₁.sleep y j = ω₂.sleep y j := fun j hj ↦
        hsleep y hyb j (lt_of_le_of_lt hj (lt_of_le_of_lt (syncFlatOdom_le d η₁ ω₁ s y) hs))
      have hsi : syncInstr d η₁ ω₁ s y = .sleep ↔ syncInstr d η₂ ω₂ s y = .sleep := by
        rw [syncInstr_def, syncInstr_def, ← hu]; exact flatInstr_eq_sleep_congr hsg
      refine ⟨hsi, fun ha ↦ ?_⟩
      by_cases hsp : syncInstr d η₁ ω₁ s y = .sleep
      · rw [hsp, (hsi.mp hsp).symm]
      · have hsp₂ : syncInstr d η₂ ω₂ s y ≠ .sleep := fun h ↦ hsp (hsi.mpr h)
        have hme : syncMoveOdom d η₁ ω₁ s y = syncMoveOdom d η₂ ω₂ s y := by
          rw [syncMoveOdom_def, syncMoveOdom_def, ← hu]; exact blockIndex_congr hsg
        have hmlt : syncMoveOdom d η₁ ω₁ s y < syncMoveOdom d η₁ ω₁ t y := by
          have hsc := syncMoveOdom_succ d η₁ ω₁ s y
          rw [ite_eq_left ⟨ha, hsp⟩] at hsc
          have hmono := syncMoveOdom_mono d η₁ ω₁ y hs; omega
        rw [syncInstr_def, syncInstr_def,
          flatInstr_eq_move_target hsp, flatInstr_eq_move_target hsp₂,
          ← syncMoveOdom_def, ← syncMoveOdom_def, ← hme, hmove y hyb _ hmlt]
    have hxn : ∀ y ∈ latticeNeighbors d x, y ∈ latticeBox d (R + (t - s)) := fun y hy ↦ by
      rw [mem_latticeBox_iff] at hx ⊢
      have hnorm := siteInfNorm_le_add_one_of_mem_latticeNeighbors hy; omega
    have hpx := hprev x hxp
    have hmv : syncMoves d η₁ ω₁ s x ↔ syncMoves d η₂ ω₂ s x := by
      rw [syncMoves_def, syncMoves_def, hpx.2]
      exact and_congr_right fun _ ↦ not_congr (hyi x hxp).1
    have hin : syncInCount d η₁ ω₁ s x = syncInCount d η₂ ω₂ s x := by
      rw [syncInCount_def, syncInCount_def]; congr 1
      refine Finset.filter_congr fun y hy ↦ ?_
      have hyb := hxn y hy; have hyp := hprev y hyb; rw [hyp.2]
      exact and_congr_right fun ha ↦ by rw [(hyi y hyb).2 (by rwa [hyp.2])]
    exact ⟨by simp only [syncFlatOdom_succ, hpx.1, hpx.2],
      by simp only [syncConfig_succ, hpx.2, hmv, hin, (hyi x hxp).1]⟩

/-- Whole-space strict `< syncMoveOdom` congruence for `s ≤ t`. -/
theorem sync_congr_of_move_lt {d t : ℕ} {η₀ : (Fin d → ℤ) → ℕ} {ω₁ ω₂ : ARWStack (Fin d → ℤ)}
    (hsleep : ω₁.sleep = ω₂.sleep)
    (hmove : ∀ y, ∀ j < syncMoveOdom d η₀ ω₁ t y, ω₁.move y j = ω₂.move y j) :
    ∀ s ≤ t, ∀ x, syncFlatOdom d η₀ ω₁ s x = syncFlatOdom d η₀ ω₂ s x ∧
      syncConfig d η₀ ω₁ s x = syncConfig d η₀ ω₂ s x := fun s hs x ↦
  sync_congr_of_move_lt_on_box (R := siteInfNorm x) (fun _ _ ↦ rfl)
    (fun _ _ _ _ ↦ by rw [hsleep]) (fun y _ j hj ↦ hmove y j hj)
    s hs x (mem_latticeBox_iff.mpr (Nat.le_add_right _ _))

/-- Finite-cone locality: `syncFlatOdom` and `syncConfig` inside `latticeBox d R` up to round `t`
depend only on `η₀`, `ω.sleep`, and `ω.move` inside `latticeBox d (R + t)` at step indices `< t`. -/
theorem sync_eq_of_eq_on_box {d R t : ℕ} {η₁ η₂ : (Fin d → ℤ) → ℕ} {ω₁ ω₂ : ARWStack (Fin d → ℤ)}
    (hη : ∀ y ∈ latticeBox d (R + t), η₁ y = η₂ y)
    (hsleep : ∀ y ∈ latticeBox d (R + t), ∀ k < t, ω₁.sleep y k = ω₂.sleep y k)
    (hmove : ∀ y ∈ latticeBox d (R + t), ∀ j < t, ω₁.move y j = ω₂.move y j) :
    ∀ s ≤ t, ∀ x ∈ latticeBox d R, syncFlatOdom d η₁ ω₁ s x = syncFlatOdom d η₂ ω₂ s x ∧
      syncConfig d η₁ ω₁ s x = syncConfig d η₂ ω₂ s x := fun s hs x hx ↦
  sync_congr_of_move_lt_on_box hη hsleep
    (fun y hy j hj ↦ hmove y hy j (lt_of_lt_of_le hj (syncMoveOdom_le d η₁ ω₁ t y)))
    s hs x (latticeBox_mono (Nat.le_add_right R (t - s)) hx)

end SyncLocality

/-! ### 3. Fractional Mass Transport -/

section FracMass
variable (d : ℕ) (η₀ : (Fin d → ℤ) → ℕ) (ω : ARWStack (Fin d → ℤ))

/-- Fractional mass `fracMass d η₀ ω t x y` transported from origin `x` to site `y` by round `t`. -/
noncomputable def fracMass : ℕ → (Fin d → ℤ) → (Fin d → ℤ) → ℝ
  | 0, x, y => if y = x then (η₀ x : ℝ) else 0
  | t + 1, x, y =>
      (if syncMoves d η₀ ω t y then
          1 - 1 / ((syncConfig d η₀ ω t y).particleCount : ℝ) else 1) * fracMass t x y +
      ∑ z ∈ latticeNeighbors d y,
        if (syncConfig d η₀ ω t z).IsActive ∧ syncInstr d η₀ ω t z = .move y then
          fracMass t x z / ((syncConfig d η₀ ω t z).particleCount : ℝ) else 0

/-- Initial fractional mass at round `0`. -/
@[simp] theorem fracMass_zero (x y : Fin d → ℤ) :
    fracMass d η₀ ω 0 x y = if y = x then (η₀ x : ℝ) else 0 := rfl

/-- One-round recurrence for `fracMass`. -/
theorem fracMass_succ (t : ℕ) (x y : Fin d → ℤ) :
    fracMass d η₀ ω (t + 1) x y =
      (if syncMoves d η₀ ω t y then
          1 - 1 / ((syncConfig d η₀ ω t y).particleCount : ℝ) else 1) *
          fracMass d η₀ ω t x y +
      ∑ z ∈ latticeNeighbors d y,
        if (syncConfig d η₀ ω t z).IsActive ∧ syncInstr d η₀ ω t z = .move y then
          fracMass d η₀ ω t x z / ((syncConfig d η₀ ω t z).particleCount : ℝ) else 0 := rfl

/-- Fractional mass is everywhere nonnegative. -/
theorem fracMass_nonneg (t : ℕ) (x y : Fin d → ℤ) : 0 ≤ fracMass d η₀ ω t x y := by
  induction t generalizing y with
  | zero => rw [fracMass_zero]; split_ifs <;> positivity
  | succ t ih =>
    rw [fracMass_succ]
    refine add_nonneg (mul_nonneg ?_ (ih y)) (Finset.sum_nonneg fun z _ ↦ ?_)
    · split_ifs with hm
      · have h1 : (1 : ℝ) ≤ ((syncConfig d η₀ ω t y).particleCount : ℝ) := by
          exact_mod_cast particleCount_pos_of_isActive hm.1
        linarith [div_le_one_of_le₀ h1 (by linarith)]
      · norm_num
    · split_ifs
      · exact div_nonneg (ih z) (Nat.cast_nonneg _)
      · exact le_rfl

private lemma mem_image_latticeBox_iff {d t : ℕ} {x y : Fin d → ℤ} :
    y ∈ (latticeBox d t).image (· + x) ↔ siteInfNorm (y - x) ≤ t := by
  simp only [Finset.mem_image, mem_latticeBox_iff]
  exact ⟨fun ⟨w, hw, hr⟩ ↦ hr ▸ by simpa using hw, fun h ↦ ⟨y - x, h, sub_add_cancel y x⟩⟩

private lemma image_latticeBox_zero {d : ℕ} (x : Fin d → ℤ) :
    (latticeBox d 0).image (· + x) = {x} := by
  ext y
  rw [mem_image_latticeBox_iff, Nat.le_zero, siteInfNorm_eq_zero_iff, sub_eq_zero,
    Finset.mem_singleton]

private lemma siteInfNorm_sub_le_add_one {d : ℕ} {x y z : Fin d → ℤ}
    (hzy : z ∈ latticeNeighbors d y) : siteInfNorm (y - x) ≤ siteInfNorm (z - x) + 1 :=
  siteInfNorm_le_add_one_of_mem_latticeNeighbors <| by
    rw [latticeNeighbors_sub]; exact Finset.mem_image.mpr ⟨y, latticeNeighbors_symm.mp hzy, rfl⟩

/-- Finite speed of propagation: `fracMass` vanishes outside the `ℓ^∞`-ball of radius `t`. -/
theorem fracMass_eq_zero_of_siteInfNorm_sub_gt (t : ℕ) {x y : Fin d → ℤ}
    (h : t < siteInfNorm (y - x)) : fracMass d η₀ ω t x y = 0 := by
  induction t generalizing y with
  | zero => rw [fracMass_zero, ite_eq_right]; rintro rfl; simp at h
  | succ t ih =>
    rw [fracMass_succ, ih (Nat.lt_of_succ_lt h), mul_zero, zero_add]
    exact Finset.sum_eq_zero fun z hz ↦ by
      have h1 := siteInfNorm_sub_le_add_one (x := x) hz
      have h2 : t < siteInfNorm (z - x) := by omega
      simp [ih h2]

/-- Conservation of outgoing fractional mass from each origin `x` under nearest-neighbor stacks. -/
theorem sum_fracMass_origin (hω : ∀ y k, ω.move y k ∈ latticeNeighbors d y)
    (t : ℕ) (x : Fin d → ℤ) :
    ∑ y ∈ (latticeBox d t).image (· + x), fracMass d η₀ ω t x y = (η₀ x : ℝ) := by
  induction t with
  | zero => rw [image_latticeBox_zero]; simp
  | succ t ih =>
    set Bt := (latticeBox d t).image (· + x)
    set Bt1 := (latticeBox d (t + 1)).image (· + x)
    have hsub : Bt ⊆ Bt1 := fun y hy ↦ mem_image_latticeBox_iff.mpr
      (Nat.le_succ_of_le (mem_image_latticeBox_iff.mp hy))
    have hzero : ∀ y ∉ Bt, fracMass d η₀ ω t x y = 0 := fun y hy ↦
      fracMass_eq_zero_of_siteInfNorm_sub_gt d η₀ ω t
        (lt_of_not_ge fun hle ↦ hy (mem_image_latticeBox_iff.mpr hle))
    simp_rw [fracMass_succ, Finset.sum_add_distrib]
    rw [(Finset.sum_subset hsub fun y _ hy ↦ by rw [hzero y hy, mul_zero]).symm]
    have hinner : ∀ y ∈ Bt1, ∑ z ∈ latticeNeighbors d y,
        (if (syncConfig d η₀ ω t z).IsActive ∧ syncInstr d η₀ ω t z = .move y then
          fracMass d η₀ ω t x z / ((syncConfig d η₀ ω t z).particleCount : ℝ) else 0) =
        ∑ z ∈ Bt, if (syncConfig d η₀ ω t z).IsActive ∧ syncInstr d η₀ ω t z = .move y then
          fracMass d η₀ ω t x z / ((syncConfig d η₀ ω t z).particleCount : ℝ) else 0 :=
      fun y _ ↦
        (Finset.sum_subset_zero_on_sdiff Finset.inter_subset_left (fun z hz ↦ by
          rw [Finset.mem_sdiff, Finset.mem_inter] at hz
          simp [hzero z fun h ↦ hz.2 ⟨hz.1, h⟩])
          fun _ _ ↦ rfl).symm.trans
        (Finset.sum_subset_zero_on_sdiff Finset.inter_subset_right (fun z hz ↦ by
          rw [Finset.mem_sdiff, Finset.mem_inter] at hz
          refine ite_eq_right fun ⟨_, hι⟩ ↦ hz.2 ⟨latticeNeighbors_symm.mp ?_, hz.1⟩
          rw [← ((flatInstr_eq_move_iff _ _ _ _).mp hι).2]; exact hω z _) fun _ _ ↦ rfl)
    have hsec : ∑ y ∈ Bt1, ∑ z ∈ latticeNeighbors d y,
        (if (syncConfig d η₀ ω t z).IsActive ∧ syncInstr d η₀ ω t z = .move y then
          fracMass d η₀ ω t x z / ((syncConfig d η₀ ω t z).particleCount : ℝ) else 0) =
        ∑ z ∈ Bt, if syncMoves d η₀ ω t z then
          fracMass d η₀ ω t x z / ((syncConfig d η₀ ω t z).particleCount : ℝ) else 0 := by
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      by_cases hm : syncMoves d η₀ ω t z
      · have hι : syncInstr d η₀ ω t z = .move (ω.move z (syncMoveOdom d η₀ ω t z)) :=
          flatInstr_eq_move_target hm.2
        set w := ω.move z (syncMoveOdom d η₀ ω t z)
        have hwm : w ∈ Bt1 := mem_image_latticeBox_iff.mpr <| by
          have hz_norm := mem_image_latticeBox_iff.mp hz
          have hw_norm : siteInfNorm (w - x) ≤ siteInfNorm (z - x) + 1 :=
            siteInfNorm_sub_le_add_one (x := x)
              (latticeNeighbors_symm.mp (hω z (syncMoveOdom d η₀ ω t z)))
          exact hw_norm.trans (Nat.add_le_add_right hz_norm 1)
        rw [ite_eq_left hm]
        trans ∑ y ∈ Bt1, if w = y then
          fracMass d η₀ ω t x z / ((syncConfig d η₀ ω t z).particleCount : ℝ) else 0
        · exact Finset.sum_congr rfl fun y _ ↦ by
            simp only [hm.1, true_and, hι, ARWInstr.move.injEq]
        · rw [Finset.sum_ite_eq Bt1 w, ite_eq_left hwm]
      · rw [ite_eq_right hm]
        exact Finset.sum_eq_zero fun _ _ ↦ ite_eq_right fun ⟨ha, hι⟩ ↦
          hm ⟨ha, fun hs ↦ by rw [hι] at hs; cases hs⟩
    rw [hsec, ← Finset.sum_add_distrib]
    exact (Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring).trans ih

/-- Total incoming fractional mass at site `y` equals `(syncConfig d η₀ ω t y).particleCount`. -/
theorem sum_fracMass_target (t : ℕ) (y : Fin d → ℤ) :
    ∑ x ∈ (latticeBox d t).image (· + y), fracMass d η₀ ω t x y =
      ((syncConfig d η₀ ω t y).particleCount : ℝ) := by
  induction t generalizing y with
  | zero => rw [image_latticeBox_zero]; simp
  | succ t ih =>
    set Sy := (latticeBox d (t + 1)).image (· + y)
    have hz0 : ∀ z x, x ∉ (latticeBox d t).image (· + z) → fracMass d η₀ ω t x z = 0 :=
      fun z x hx ↦ fracMass_eq_zero_of_siteInfNorm_sub_gt d η₀ ω t <| by
        rw [← siteInfNorm_neg (z - x), neg_sub]
        exact lt_of_not_ge fun hle ↦ hx (mem_image_latticeBox_iff.mpr hle)
    have hsy : ∑ x ∈ Sy, fracMass d η₀ ω t x y = ((syncConfig d η₀ ω t y).particleCount : ℝ) := by
      have hs : (latticeBox d t).image (· + y) ⊆ Sy := fun x hx ↦
        mem_image_latticeBox_iff.mpr (Nat.le_succ_of_le (mem_image_latticeBox_iff.mp hx))
      rw [← Finset.sum_subset hs (fun x _ hx ↦ hz0 y x hx), ih y]
    have hsz : ∀ z ∈ latticeNeighbors d y,
        ∑ x ∈ Sy, fracMass d η₀ ω t x z = ((syncConfig d η₀ ω t z).particleCount : ℝ) :=
      fun z hz ↦ by
        have hs : (latticeBox d t).image (· + z) ⊆ Sy := fun x hx ↦ by
          rw [mem_image_latticeBox_iff] at hx ⊢
          have htri : siteInfNorm (x - y) ≤ siteInfNorm (x - z) + 1 := by
            rw [← siteInfNorm_neg (x - y), neg_sub, ← siteInfNorm_neg (x - z), neg_sub]
            exact siteInfNorm_sub_le_add_one (x := x) hz
          omega
        rw [← Finset.sum_subset hs (fun x _ hx ↦ hz0 z x hx), ih z]
    simp_rw [fracMass_succ, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [hsy, Finset.sum_comm]
    have h1 : (if syncMoves d η₀ ω t y then
        1 - 1 / ((syncConfig d η₀ ω t y).particleCount : ℝ) else 1) *
        ((syncConfig d η₀ ω t y).particleCount : ℝ) =
        (((syncConfig d η₀ ω t y).particleCount -
          (if syncMoves d η₀ ω t y then 1 else 0) : ℕ) : ℝ) := by
      by_cases hm : syncMoves d η₀ ω t y
      · have hp := particleCount_pos_of_isActive hm.1
        have hne : ((syncConfig d η₀ ω t y).particleCount : ℝ) ≠ 0 :=
          Nat.cast_ne_zero.mpr hp.ne'
        rw [ite_eq_left hm, ite_eq_left hm, Nat.cast_sub hp, Nat.cast_one, sub_mul, one_mul,
          one_div_mul_cancel hne]
      · simp [hm]
    have h2 : ∑ z ∈ latticeNeighbors d y, ∑ x ∈ Sy,
        (if (syncConfig d η₀ ω t z).IsActive ∧ syncInstr d η₀ ω t z = .move y then
          fracMass d η₀ ω t x z / ((syncConfig d η₀ ω t z).particleCount : ℝ) else 0) =
        (syncInCount d η₀ ω t y : ℝ) := by
      have hin : ∀ z ∈ latticeNeighbors d y, ∑ x ∈ Sy,
          (if (syncConfig d η₀ ω t z).IsActive ∧ syncInstr d η₀ ω t z = .move y then
            fracMass d η₀ ω t x z / ((syncConfig d η₀ ω t z).particleCount : ℝ) else 0) =
          if (syncConfig d η₀ ω t z).IsActive ∧ syncInstr d η₀ ω t z = .move y
            then 1 else 0 := by
        intro z hz
        by_cases hc : (syncConfig d η₀ ω t z).IsActive ∧ syncInstr d η₀ ω t z = .move y
        · simp only [ite_eq_left hc, ← Finset.sum_div, hsz z hz]
          exact div_self (Nat.cast_ne_zero.mpr (particleCount_pos_of_isActive hc.1).ne')
        · simp [hc]
      rw [Finset.sum_congr rfl hin, syncInCount_def, Finset.card_filter, Nat.cast_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> simp
    rw [h1, h2, particleCount_syncConfig_succ, Nat.cast_add]

/-- Strict spatial shift-equivariance of `fracMass` under `arwLatticeShift`. -/
theorem fracMass_shift (h : Fin d → ℤ) (t : ℕ) (x y : Fin d → ℤ) :
    fracMass d (fun z ↦ η₀ (z + h)) (arwLatticeShift h ω) t x y =
      fracMass d η₀ ω t (x + h) (y + h) := by
  induction t generalizing y with
  | zero =>
    simp only [fracMass_zero]
    by_cases hxy : y = x
    · subst hxy; simp
    · rw [ite_eq_right hxy, ite_eq_right fun heq ↦ hxy (add_right_cancel heq)]
  | succ t ih =>
    have hinstr : ∀ z, syncInstr d (fun w ↦ η₀ (w + h)) (arwLatticeShift h ω) t z =
        match syncInstr d η₀ ω t (z + h) with
        | .move w => .move (w - h) | .sleep => .sleep := fun z ↦ by
      have hm : (arwLatticeShift h ω).move z = fun k ↦ ω.move (z + h) k - h :=
        funext fun k ↦ arwLatticeShift_move h ω z k
      have hs : (arwLatticeShift h ω).sleep z = ω.sleep (z + h) :=
        funext fun k ↦ arwLatticeShift_sleep h ω z k
      rw [syncInstr_def, hm, hs, syncFlatOdom_shift]
      exact flatInstr_sub_move _ _ h _
    have hm : syncMoves d (fun w ↦ η₀ (w + h)) (arwLatticeShift h ω) t y ↔
        syncMoves d η₀ ω t (y + h) := by
      rw [syncMoves_def, syncMoves_def, syncConfig_shift, hinstr y]
      cases syncInstr d η₀ ω t (y + h) <;> simp
    rw [fracMass_succ, fracMass_succ, ih y, syncConfig_shift]; congr 1
    · by_cases hmy : syncMoves d η₀ ω t (y + h)
      · rw [ite_eq_left (hm.mpr hmy), ite_eq_left hmy]
      · rw [ite_eq_right (fun h' ↦ hmy (hm.mp h')), ite_eq_right hmy]
    · rw [latticeNeighbors_add, Finset.sum_image fun _ _ _ _ heq ↦ add_right_cancel heq]
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [ih z, syncConfig_shift]
      have hcond : ((syncConfig d η₀ ω t (z + h)).IsActive ∧
          syncInstr d (fun w ↦ η₀ (w + h)) (arwLatticeShift h ω) t z = .move y) ↔
          ((syncConfig d η₀ ω t (z + h)).IsActive ∧
            syncInstr d η₀ ω t (z + h) = .move (y + h)) := by
        rw [hinstr z]; refine and_congr_right fun _ ↦ ?_
        cases syncInstr d η₀ ω t (z + h) with
        | sleep => simp
        | move w =>
          simp only [ARWInstr.move.injEq]
          exact ⟨fun hw ↦ by rw [← hw]; abel, fun hw ↦ by rw [hw]; abel⟩
      by_cases hc : (syncConfig d η₀ ω t (z + h)).IsActive ∧
          syncInstr d η₀ ω t (z + h) = .move (y + h)
      · rw [ite_eq_left (hcond.mpr hc), ite_eq_left hc]
      · rw [ite_eq_right (fun h' ↦ hc (hcond.mp h')), ite_eq_right hc]

/-- Once `y` and all its nearest neighbors stop firing after round `t`, `fracMass s x y` remains
constant for all `s ≥ t`. -/
theorem fracMass_const_after_stabilize {t : ℕ} (x y : Fin d → ℤ)
    (hstab : ∀ s ≥ t, ∀ z ∈ insert y (latticeNeighbors d y),
      syncFlatOdom d η₀ ω (s + 1) z = syncFlatOdom d η₀ ω s z) :
    ∀ s ≥ t, fracMass d η₀ ω s x y = fracMass d η₀ ω t x y := by
  intro s hs; obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hs
  induction k with
  | zero => simp
  | succ k ih =>
    have hna : ∀ z ∈ insert y (latticeNeighbors d y),
        ¬ (syncConfig d η₀ ω (t + k) z).IsActive := fun z hz ha ↦ by
      have hst := hstab (t + k) (Nat.le_add_right t k) z hz
      rw [syncFlatOdom_succ, ite_eq_left ha] at hst; omega
    rw [← Nat.add_assoc, fracMass_succ,
      ite_eq_right (fun h ↦ hna y (Finset.mem_insert_self y _) h.1), one_mul,
      Finset.sum_eq_zero fun z hz ↦
        ite_eq_right fun h ↦ hna z (Finset.mem_insert_of_mem hz) h.1,
      add_zero, ih (Nat.le_add_right t k)]

/-- Causal-cone congruence for `fracMass`: if `(η₁, ω₁)` and `(η₂, ω₂)` agree on
`latticeBox d (R + t)` for initial particle counts and stack indices `< t`, then
`fracMass d η₁ ω₁ s x y = fracMass d η₂ ω₂ s x y` for all `s ≤ t` and
`y ∈ latticeBox d (R + (t - s))`. -/
theorem fracMass_eq_of_eq_on_box {R t : ℕ} {η₁ η₂ : (Fin d → ℤ) → ℕ}
    {ω₁ ω₂ : ARWStack (Fin d → ℤ)}
    (hη : ∀ z ∈ latticeBox d (R + t), η₁ z = η₂ z)
    (hsleep : ∀ z ∈ latticeBox d (R + t), ∀ k < t, ω₁.sleep z k = ω₂.sleep z k)
    (hmove : ∀ z ∈ latticeBox d (R + t), ∀ k < t, ω₁.move z k = ω₂.move z k) :
    ∀ s ≤ t, ∀ x, ∀ y ∈ latticeBox d (R + (t - s)),
      fracMass d η₁ ω₁ s x y = fracMass d η₂ ω₂ s x y := by
  have hsync := sync_congr_of_move_lt_on_box (d := d) (R := R) (t := t) hη hsleep
    (fun z hz j hj ↦ hmove z hz j (lt_of_lt_of_le hj (syncMoveOdom_le d η₁ ω₁ t z)))
  intro s hs
  induction s with
  | zero =>
    intro x y hy
    rw [fracMass_zero, fracMass_zero]
    by_cases hyx : y = x
    · subst hyx
      rw [ite_eq_left rfl, ite_eq_left rfl, hη y (latticeBox_mono (by omega) hy)]
    · rw [ite_eq_right hyx, ite_eq_right hyx]
  | succ s ih =>
    have hs_le : s ≤ t := Nat.le_of_succ_le hs
    intro x y hy
    have hyp : y ∈ latticeBox d (R + (t - s)) := latticeBox_mono (by omega) hy
    have hsi : ∀ z ∈ latticeBox d (R + (t - s)),
        (syncInstr d η₁ ω₁ s z = .sleep ↔ syncInstr d η₂ ω₂ s z = .sleep) ∧
        ((syncConfig d η₁ ω₁ s z).IsActive → syncInstr d η₁ ω₁ s z = syncInstr d η₂ ω₂ s z) := by
      intro z hz
      have hzb : z ∈ latticeBox d (R + t) := latticeBox_mono (by omega) hz
      have hu := (hsync s hs_le z hz).1
      have hsg : ∀ j ≤ syncFlatOdom d η₁ ω₁ s z, ω₁.sleep z j = ω₂.sleep z j := fun j hj ↦
        hsleep z hzb j (lt_of_le_of_lt hj (lt_of_le_of_lt (syncFlatOdom_le d η₁ ω₁ s z) hs))
      have hsp_iff : syncInstr d η₁ ω₁ s z = .sleep ↔ syncInstr d η₂ ω₂ s z = .sleep := by
        rw [syncInstr_def, syncInstr_def, ← hu]; exact flatInstr_eq_sleep_congr hsg
      refine ⟨hsp_iff, fun ha ↦ ?_⟩
      by_cases hsp : syncInstr d η₁ ω₁ s z = .sleep
      · rw [hsp, (hsp_iff.mp hsp).symm]
      · have hsp₂ : syncInstr d η₂ ω₂ s z ≠ .sleep := fun h ↦ hsp (hsp_iff.mpr h)
        have hmo : syncMoveOdom d η₁ ω₁ s z = syncMoveOdom d η₂ ω₂ s z := by
          rw [syncMoveOdom_def, syncMoveOdom_def, ← hu]; exact blockIndex_congr hsg
        have hmlt : syncMoveOdom d η₁ ω₁ s z < t := lt_of_le_of_lt (syncMoveOdom_le d η₁ ω₁ s z) hs
        rcases (syncMoves_iff_exists_move d η₁ ω₁ s z).mp
          ((syncMoves_def _ _ _ _ _).mpr ⟨ha, hsp⟩) with ⟨_, w₁, hw₁⟩
        rcases (syncMoves_iff_exists_move d η₂ ω₂ s z).mp
          ((syncMoves_def _ _ _ _ _).mpr ⟨(hsync s hs_le z hz).2 ▸ ha, hsp₂⟩) with ⟨_, w₂, hw₂⟩
        rw [syncInstr_def] at hw₁ hw₂
        have hw1_eq := ((flatInstr_eq_move_iff _ _ _ _).mp hw₁).2
        have hw2_eq := ((flatInstr_eq_move_iff _ _ _ _).mp hw₂).2
        rw [syncInstr_def, syncInstr_def, hw₁, hw₂]; congr 1
        rw [← hw1_eq, ← hw2_eq, ← syncMoveOdom_def, ← syncMoveOdom_def, ← hmo]
        exact hmove z hzb _ hmlt
    have hmv : syncMoves d η₁ ω₁ s y ↔ syncMoves d η₂ ω₂ s y := by
      rw [syncMoves_def, syncMoves_def, (hsync s hs_le y hyp).2]
      exact and_congr_right fun _ ↦ not_congr (hsi y hyp).1
    rw [fracMass_succ, fracMass_succ, (hsync s hs_le y hyp).2, ih hs_le x y hyp]; congr 1
    · by_cases h : syncMoves d η₂ ω₂ s y
      · rw [ite_eq_left (hmv.mpr h), ite_eq_left h]
      · rw [ite_eq_right fun h' ↦ h (hmv.mp h'), ite_eq_right h]
    · refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hzb : z ∈ latticeBox d (R + (t - s)) := by
        rw [mem_latticeBox_iff] at hy ⊢
        have hn := siteInfNorm_le_add_one_of_mem_latticeNeighbors hz; omega
      have hcfg := (hsync s hs_le z hzb).2
      rw [ih hs_le x z hzb, hcfg]
      by_cases hc : (syncConfig d η₂ ω₂ s z).IsActive ∧ syncInstr d η₂ ω₂ s z = .move y
      · rw [ite_eq_left ⟨hc.1, (hsi z hzb).2 (hcfg.symm ▸ hc.1) ▸ hc.2⟩, ite_eq_left hc]
      · have hnc : ¬((syncConfig d η₂ ω₂ s z).IsActive ∧ syncInstr d η₁ ω₁ s z = .move y) :=
          fun h' ↦ hc ⟨h'.1, (hsi z hzb).2 (hcfg.symm ▸ h'.1) ▸ h'.2⟩
        rw [ite_eq_right hnc, ite_eq_right hc]

end FracMass

end ProbabilityTheory
