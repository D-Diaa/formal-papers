/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.State
public import Mathlib.Data.ENat.Lattice

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Activated Random Walk Abelian Least-Action Principle and Mass Balance

Finite-volume killed toppling, local commutation, monotonicity, the Abelian least-action principle,
extended and finite odometers, sleep domination, interior site-wise mass balance, global particle
conservation, and shift-stack invariance for activated random walk (ARW).

## Main declarations

- Toppling: `IsStableOn`, `initConfig`, `wordOdom`, `toppleOnFrom`, `IsLegalSeqFrom`, `toppleOn`,
  `IsLegalSeq`, `IsStabilizingSeq`, `StabilizesOn`, `toppleOn_append`, `isLegalSeq_append`.
- Least action: `isLegalSeq_mono`, `toppleOn_mono`, `toppleOn_eq_of_wordOdom_eq`,
  `wordOdom_le_of_isLegalSeq_of_isStabilizingSeq`, `wordOdom_eq_of_isStabilizingSeq`,
  `toppleOn_eq_of_isStabilizingSeq`.
- Extended odometers: `leastActionFlatOdometer`, `leastActionMoveOdometer`, `stabilizesOn_mono`,
  `stabilizesOn_iff_forall_leastActionFlatOdometer_lt_top`.
- Finite observables: `flatOdometer`, `moveOdometer`, `terminalConfig`, `sleepField`,
  `totalSleepingCount`, `totalSleepingCount_le_card`, `exitCount`.
- Mass balance: `toppleOn_eq_sleepy_iff_of_particleCount_eq_one`, `sleepField_le_sleepInd`,
  `particleCount_toppleOn_mass_balance`, `mass_balance_interior_unfiltered`,
  `mass_balance_interior`, `global_particle_conservation`, `exitCount_le_sum_init`.
- Shift invariance: `toppleOnFrom_blockStart_eq_shiftStack`, `stabilizesOn_iff_shiftStack`,
  `isLegalSeqFrom_blockStart_iff_shiftStack`, `terminalConfig_shiftStack_eq`,
  `sleepField_shiftStack_eq`, `totalSleepingCount_shiftStack_eq`, `flatOdometer_shiftStack_eq`,
  `moveOdometer_shiftStack_eq`.
- Witnesses: `exists_nontrivial_arw_stabilizing_witness`, `exists_not_stabilizesOn_witness`.
-/

@[expose] public section

namespace ProbabilityTheory

/-! ### Stability and all-active initial configurations -/
section BasicConfig
variable {V : Type*}
/-- A configuration `η` is stable on `Λ` if no vertex in `Λ` holds an active particle. -/
def IsStableOn (Λ : Finset V) (η : V → ARWState) : Prop := ∀ x ∈ Λ, ¬ (η x).IsActive

/-- Unfolding characterization of `IsStableOn`. -/
theorem isStableOn_iff (Λ : Finset V) (η : V → ARWState) :
    IsStableOn Λ η ↔ ∀ x ∈ Λ, ¬ (η x).IsActive := Iff.rfl

/-- Restriction to `Λ` preserves stability on `Λ`. -/
@[simp] theorem isStableOn_restrictConfig [DecidableEq V] (Λ : Finset V) (η : V → ARWState) :
    IsStableOn Λ (restrictConfig Λ η) ↔ IsStableOn Λ η := by
  constructor <;> intro h x hx <;> simpa [restrictConfig_apply, hx] using h x hx

/-- On a stable configuration, `particleCount` equals `sleepCount` at every interior site. -/
theorem particleCount_eq_sleepCount_of_isStableOn {Λ : Finset V} {η : V → ARWState}
    (hη : IsStableOn Λ η) {x : V} (hx : x ∈ Λ) : (η x).particleCount = (η x).sleepCount := by
  have hna := hη x hx; cases hs : η x with
  | zero | sleepy => rfl | active n => exact (hna (hs ▸ ARWState.isActive_active_prop n)).elim

/-- Lift a particle-count profile `η₀ : V → ℕ` to an all-active `ARWState` configuration. -/
def initConfig (η₀ : V → ℕ) : V → ARWState := fun x ↦ ARWState.ofNat (η₀ x)
section InitAPI
variable (η₀ : V → ℕ) (x : V)
/-- Pointwise evaluation of `initConfig`. -/
@[simp] theorem initConfig_apply : initConfig η₀ x = ARWState.ofNat (η₀ x) := rfl

/-- The particle count of `initConfig η₀` at `x` is `η₀ x`. -/
theorem particleCount_initConfig : (initConfig η₀ x).particleCount = η₀ x :=
  ARWState.particleCount_ofNat (η₀ x)

/-- `initConfig η₀` has no sleeping particles at any site. -/
theorem initConfig_ne_sleepy : initConfig η₀ x ≠ .sleepy := ARWState.ofNat_ne_sleepy (η₀ x)

/-- The sleeping count of `initConfig η₀` is identically zero. -/
theorem sleepCount_initConfig : (initConfig η₀ x).sleepCount = 0 := by
  cases h : η₀ x <;> simp [initConfig, h]

/-- `initConfig η₀` is active at `x` if and only if `0 < η₀ x`. -/
theorem initConfig_isActive_iff : (initConfig η₀ x).IsActive ↔ 0 < η₀ x :=
  ARWState.ofNat_isActive_iff (η₀ x)
end InitAPI
/-- `initConfig` is monotone with respect to pointwise `≤`. -/
theorem initConfig_mono {η₁ η₂ : V → ℕ} (h : η₁ ≤ η₂) : initConfig η₁ ≤ initConfig η₂ := fun x ↦ by
  have hx : η₁ x ≤ η₂ x := h x
  cases h₁ : η₁ x <;> cases h₂ : η₂ x <;>
    simp [initConfig, ARWState.le_iff_toOrdNat, h₁, h₂] <;> omega

private theorem split_rightmost_mem {x : V} : ∀ {β : List V}, x ∈ β →
    ∃ β₁ β₂ : List V, β = β₁ ++ x :: β₂ ∧ x ∉ β₂
  | [], hx => nomatch hx
  | y :: β, hx => by
    classical
    by_cases hmem : x ∈ β
    · rcases split_rightmost_mem hmem with ⟨β₁, β₂, rfl, hn⟩; exact ⟨y :: β₁, β₂, rfl, hn⟩
    · exact (List.mem_cons.mp hx).elim (· ▸ ⟨[], β, rfl, hmem⟩) (absurd · hmem)
end BasicConfig

/-! ### Finite-volume killed toppling along words -/
section Toppling
variable {V : Type*} [DecidableEq V]
/-- Flat odometer `u_α(x)` of a firing word `α : List V`, counting occurrences of `x` in `α`. -/
def wordOdom (α : List V) (x : V) : ℕ := α.count x

/-- Empty word has zero odometer everywhere. -/
@[simp] theorem wordOdom_nil (x : V) : wordOdom ([] : List V) x = 0 := rfl

/-- Prepending `y` increments `wordOdom` at `y` by `1` and leaves other sites unchanged. -/
@[simp] theorem wordOdom_cons (y : V) (α : List V) (x : V) :
    wordOdom (y :: α) x = wordOdom α x + if y = x then 1 else 0 := by
  by_cases h : y = x <;> simp [wordOdom, h]

/-- Concatenation adds flat odometers pointwise. -/
@[simp] theorem wordOdom_append (β α : List V) (x : V) :
    wordOdom (β ++ α) x = wordOdom β x + wordOdom α x := List.count_append

/-- Prepending `x` increments `wordOdom` at `x` by `1`. -/
theorem wordOdom_cons_self (x : V) (α : List V) : wordOdom (x :: α) x = wordOdom α x + 1 := by simp

/-- Prepending `y ≠ x` leaves `wordOdom` at `x` unchanged. -/
theorem wordOdom_cons_of_ne {y x : V} (h : y ≠ x) (α : List V) :
    wordOdom (y :: α) x = wordOdom α x := by simp [h]

/-- `wordOdom α x > 0` if and only if `x` occurs in `α`. -/
theorem wordOdom_pos_iff (α : List V) (x : V) : 0 < wordOdom α x ↔ x ∈ α := List.count_pos_iff

/-- `wordOdom α x = 0` if and only if `x` does not occur in `α`. -/
theorem wordOdom_eq_zero_iff (α : List V) (x : V) : wordOdom α x = 0 ↔ x ∉ α := List.count_eq_zero

/-- Killed finite-volume toppling from stack offsets `u₀` (right-to-left execution). -/
def toppleOnFrom (Λ : Finset V) (ω : ARWStack V) (u₀ : V → ℕ) (η₀ : V → ARWState) :
    List V → V → ARWState
  | [] => restrictConfig Λ η₀
  | x :: α => restrictConfig Λ (applyInstr x
      (flatInstr (ω.move x) (ω.sleep x) (u₀ x + wordOdom α x)) (toppleOnFrom Λ ω u₀ η₀ α))

/-- Legality predicate for `toppleOnFrom`: each fired site lies in `Λ` and is active. -/
def IsLegalSeqFrom (Λ : Finset V) (ω : ARWStack V) (u₀ : V → ℕ) (η₀ : V → ARWState) :
    List V → Prop
  | [] => True
  | x :: α => IsLegalSeqFrom Λ ω u₀ η₀ α ∧ x ∈ Λ ∧ (toppleOnFrom Λ ω u₀ η₀ α x).IsActive

/-- Finite-volume killed toppling `Φ_Λ(ω, η₀, α)` starting from zero stack offsets. -/
def toppleOn (Λ : Finset V) (ω : ARWStack V) (η₀ : V → ARWState) : List V → V → ARWState
  | [] => restrictConfig Λ η₀
  | x :: α => restrictConfig Λ (applyInstr x
      (flatInstr (ω.move x) (ω.sleep x) (wordOdom α x)) (toppleOn Λ ω η₀ α))

/-- A word `α` is legal on `Λ` from `(ω, η₀)` if each fired site lies in `Λ` and is active. -/
def IsLegalSeq (Λ : Finset V) (ω : ARWStack V) (η₀ : V → ARWState) : List V → Prop
  | [] => True
  | x :: α => IsLegalSeq Λ ω η₀ α ∧ x ∈ Λ ∧ (toppleOn Λ ω η₀ α x).IsActive
section WordAPI
variable (Λ : Finset V) (ω : ARWStack V) (u₀ : V → ℕ) (η₀ : V → ARWState)
/-- Base case of `toppleOnFrom` on the empty word. -/
@[simp] theorem toppleOnFrom_nil : toppleOnFrom Λ ω u₀ η₀ [] = restrictConfig Λ η₀ := rfl

/-- Recursive step of `toppleOnFrom` on `x :: α`. -/
@[simp] theorem toppleOnFrom_cons (x : V) (α : List V) :
    toppleOnFrom Λ ω u₀ η₀ (x :: α) = restrictConfig Λ (applyInstr x
      (flatInstr (ω.move x) (ω.sleep x) (u₀ x + wordOdom α x)) (toppleOnFrom Λ ω u₀ η₀ α)) := rfl

private theorem toppleOnFrom_apply_of_notMem (α : List V) {z : V} (hz : z ∉ Λ) :
    toppleOnFrom Λ ω u₀ η₀ α z = .zero := by cases α <;> simp [restrictConfig_apply, hz]

private theorem restrictConfig_toppleOnFrom (α : List V) :
    restrictConfig Λ (toppleOnFrom Λ ω u₀ η₀ α) = toppleOnFrom Λ ω u₀ η₀ α := by
  ext z; by_cases hz : z ∈ Λ <;> simp [restrictConfig_apply, hz, toppleOnFrom_apply_of_notMem]

private theorem toppleOnFrom_restrictConfig : ∀ α : List V,
    toppleOnFrom Λ ω u₀ (restrictConfig Λ η₀) α = toppleOnFrom Λ ω u₀ η₀ α
  | [] => by ext z; by_cases hz : z ∈ Λ <;> simp [restrictConfig_apply, hz]
  | _ :: α => by simp [toppleOnFrom_restrictConfig α]

/-- Empty word is always legal for `IsLegalSeqFrom`. -/
@[simp] theorem isLegalSeqFrom_nil : IsLegalSeqFrom Λ ω u₀ η₀ [] := trivial

/-- Legality characterization of `x :: α` for `IsLegalSeqFrom`. -/
@[simp] theorem isLegalSeqFrom_cons (x : V) (α : List V) : IsLegalSeqFrom Λ ω u₀ η₀ (x :: α) ↔
    IsLegalSeqFrom Λ ω u₀ η₀ α ∧ x ∈ Λ ∧ (toppleOnFrom Λ ω u₀ η₀ α x).IsActive := Iff.rfl

private theorem isLegalSeqFrom_restrictConfig (α : List V) :
    IsLegalSeqFrom Λ ω u₀ (restrictConfig Λ η₀) α ↔ IsLegalSeqFrom Λ ω u₀ η₀ α := by
  induction α with | nil => simp | cons _ _ ih => simp [ih, toppleOnFrom_restrictConfig]

/-- Composition law for `toppleOnFrom`: executing `α` first and then `β`. -/
theorem toppleOnFrom_append : ∀ β α : List V, toppleOnFrom Λ ω u₀ η₀ (β ++ α) =
    toppleOnFrom Λ ω (fun x ↦ u₀ x + wordOdom α x) (toppleOnFrom Λ ω u₀ η₀ α) β
  | [], α => (restrictConfig_toppleOnFrom Λ ω u₀ η₀ α).symm
  | y :: β, α => by simp only [List.cons_append, toppleOnFrom_cons, toppleOnFrom_append β α,
      wordOdom_append, Nat.add_comm (wordOdom β y), ← Nat.add_assoc]

/-- Composition law for `IsLegalSeqFrom` across word concatenation. -/
theorem isLegalSeqFrom_append (β α : List V) : IsLegalSeqFrom Λ ω u₀ η₀ (β ++ α) ↔
    IsLegalSeqFrom Λ ω u₀ η₀ α ∧
      IsLegalSeqFrom Λ ω (fun x ↦ u₀ x + wordOdom α x) (toppleOnFrom Λ ω u₀ η₀ α) β := by
  induction β with | nil => simp | cons _ _ ih => simp [ih, toppleOnFrom_append]; tauto

/-- Base case of `toppleOn` on the empty word. -/
@[simp] theorem toppleOn_nil : toppleOn Λ ω η₀ [] = restrictConfig Λ η₀ := rfl

/-- Recursive step of `toppleOn` on `x :: α`. -/
@[simp] theorem toppleOn_cons (x : V) (α : List V) : toppleOn Λ ω η₀ (x :: α) =
    restrictConfig Λ (applyInstr x (flatInstr (ω.move x) (ω.sleep x) (wordOdom α x))
      (toppleOn Λ ω η₀ α)) := rfl

/-- `toppleOnFrom` with zero offsets equals `toppleOn`. -/
@[simp] theorem toppleOnFrom_zero (α : List V) : toppleOnFrom Λ ω 0 η₀ α = toppleOn Λ ω η₀ α := by
  induction α with | nil => rfl | cons _ _ ih => simp [ih]

/-- `toppleOn` vanishes outside `Λ`. -/
@[simp] theorem toppleOn_apply_of_notMem (α : List V) {z : V} (hz : z ∉ Λ) :
    toppleOn Λ ω η₀ α z = .zero :=
  toppleOnFrom_zero Λ ω η₀ α ▸ toppleOnFrom_apply_of_notMem Λ ω 0 η₀ α hz

/-- `toppleOn` is already supported on `Λ`. -/
@[simp] theorem restrictConfig_toppleOn (α : List V) :
    restrictConfig Λ (toppleOn Λ ω η₀ α) = toppleOn Λ ω η₀ α :=
  toppleOnFrom_zero Λ ω η₀ α ▸ restrictConfig_toppleOnFrom Λ ω 0 η₀ α

/-- Restricting the initial configuration to `Λ` does not affect `toppleOn`. -/
@[simp] theorem toppleOn_restrictConfig (α : List V) :
    toppleOn Λ ω (restrictConfig Λ η₀) α = toppleOn Λ ω η₀ α := by
  simp only [← toppleOnFrom_zero, toppleOnFrom_restrictConfig]

/-- The empty word is legal. -/
@[simp] theorem isLegalSeq_nil : IsLegalSeq Λ ω η₀ [] := trivial

/-- Legality characterization of `x :: α`. -/
@[simp] theorem isLegalSeq_cons (x : V) (α : List V) : IsLegalSeq Λ ω η₀ (x :: α) ↔
    IsLegalSeq Λ ω η₀ α ∧ x ∈ Λ ∧ (toppleOn Λ ω η₀ α x).IsActive := Iff.rfl

/-- `IsLegalSeqFrom` with zero offsets is equivalent to `IsLegalSeq`. -/
@[simp] theorem isLegalSeqFrom_zero (α : List V) :
    IsLegalSeqFrom Λ ω 0 η₀ α ↔ IsLegalSeq Λ ω η₀ α := by
  induction α with | nil => simp | cons _ _ ih => simp [ih]

/-- Restricting the initial configuration to `Λ` does not affect `IsLegalSeq`. -/
@[simp] theorem isLegalSeq_restrictConfig (α : List V) :
    IsLegalSeq Λ ω (restrictConfig Λ η₀) α ↔ IsLegalSeq Λ ω η₀ α := by
  simp only [← isLegalSeqFrom_zero, isLegalSeqFrom_restrictConfig]

/-- Composition law for `toppleOn`: executing `α` first and then `β`. -/
theorem toppleOn_append (β α : List V) :
    toppleOn Λ ω η₀ (β ++ α) = toppleOnFrom Λ ω (wordOdom α) (toppleOn Λ ω η₀ α) β := by
  rw [← toppleOnFrom_zero, toppleOnFrom_append]
  simp only [Pi.zero_apply, zero_add, toppleOnFrom_zero]

/-- Composition law for `IsLegalSeq` across word concatenation. -/
theorem isLegalSeq_append (β α : List V) : IsLegalSeq Λ ω η₀ (β ++ α) ↔
    IsLegalSeq Λ ω η₀ α ∧ IsLegalSeqFrom Λ ω (wordOdom α) (toppleOn Λ ω η₀ α) β := by
  rw [← isLegalSeqFrom_zero, isLegalSeqFrom_append]
  simp only [Pi.zero_apply, zero_add, toppleOnFrom_zero, isLegalSeqFrom_zero]
end WordAPI
/-- Every site occurring in a legal sequence belongs to `Λ`. -/
theorem mem_of_isLegalSeq {Λ : Finset V} {ω : ARWStack V} {η₀ : V → ARWState} :
    ∀ {α : List V}, IsLegalSeq Λ ω η₀ α → ∀ {x : V}, x ∈ α → x ∈ Λ
  | [], _, _, hx => nomatch hx
  | _ :: _, hα, _, hx => (List.mem_cons.mp hx).elim (· ▸ hα.2.1) (mem_of_isLegalSeq hα.1)

/-- Outside `Λ`, every legal sequence has zero odometer. -/
theorem wordOdom_eq_zero_of_notMem {Λ : Finset V} {ω : ARWStack V} {η₀ : V → ARWState}
    {α : List V} (hα : IsLegalSeq Λ ω η₀ α) {x : V} (hx : x ∉ Λ) : wordOdom α x = 0 :=
  (wordOdom_eq_zero_iff α x).mpr fun hmem ↦ hx (mem_of_isLegalSeq hα hmem)

/-- The length of a legal sequence equals the sum of its odometers over `Λ`. -/
theorem length_eq_sum_wordOdom_of_isLegalSeq {Λ : Finset V} {ω : ARWStack V} {η₀ : V → ARWState}
    {α : List V} (hα : IsLegalSeq Λ ω η₀ α) : α.length = ∑ x ∈ Λ, wordOdom α x := by
  induction α with | nil => simp | cons _ _ ih => simp [Finset.sum_add_distrib, hα.2.1, ih hα.1]

/-- A firing word `α` is stabilizing on `Λ` if it is legal and leaves no active site in `Λ`. -/
def IsStabilizingSeq (Λ : Finset V) (ω : ARWStack V) (η₀ : V → ARWState) (α : List V) : Prop :=
  IsLegalSeq Λ ω η₀ α ∧ IsStableOn Λ (toppleOn Λ ω η₀ α)

/-- Definitional characterization of `IsStabilizingSeq`. -/
@[simp] theorem isStabilizingSeq_iff (Λ : Finset V) (ω : ARWStack V) (η₀ : V → ARWState)
    (α : List V) :
    IsStabilizingSeq Λ ω η₀ α ↔ IsLegalSeq Λ ω η₀ α ∧ IsStableOn Λ (toppleOn Λ ω η₀ α) := Iff.rfl

/-- `(ω, η₀)` stabilizes on `Λ` if there exists a stabilizing legal firing word. -/
def StabilizesOn (Λ : Finset V) (ω : ARWStack V) (η₀ : V → ARWState) : Prop :=
  ∃ α : List V, IsStabilizingSeq Λ ω η₀ α

/-- Definitional characterization of `StabilizesOn`. -/
theorem stabilizesOn_iff (Λ : Finset V) (ω : ARWStack V) (η₀ : V → ARWState) :
    StabilizesOn Λ ω η₀ ↔ ∃ α : List V, IsStabilizingSeq Λ ω η₀ α := Iff.rfl

/-! ### Commutation, monotonicity, and Abelian least-action principle -/
section LeastAction
variable {Λ Λ₁ Λ₂ : Finset V} {u₀ : V → ℕ} {η₀ η₁ η₂ : V → ARWState}
private theorem isActive_toppleOnFrom_of_notMem {ω : ARWStack V} {x : V} (hxΛ : x ∈ Λ)
    (hxact : (restrictConfig Λ η₀ x).IsActive) : ∀ {β : List V}, x ∉ β →
    (toppleOnFrom Λ ω u₀ η₀ β x).IsActive
  | [], _ => by simpa using hxact
  | y :: β, hxβ => by
    rw [toppleOnFrom_cons, restrictConfig_apply, ite_eq_left hxΛ]
    exact isActive_applyInstr_of_ne (fun (h : y = x) ↦ hxβ (h ▸ List.mem_cons_self))
      (isActive_toppleOnFrom_of_notMem hxΛ hxact fun h ↦ hxβ (List.mem_cons_of_mem y h))

private theorem toppleOnFrom_cons_comm_right {ω : ARWStack V} {x : V} (hxΛ : x ∈ Λ)
    (hxact : (restrictConfig Λ η₀ x).IsActive) {β : List V} (hxβ : x ∉ β)
    (hβ : IsLegalSeqFrom Λ ω u₀ η₀ β) :
    toppleOnFrom Λ ω u₀ η₀ (x :: β) = toppleOnFrom Λ ω u₀ η₀ (β ++ [x]) ∧
      IsLegalSeqFrom Λ ω u₀ η₀ (β ++ [x]) := by
  induction β with
  | nil => exact ⟨rfl, ⟨trivial, hxΛ, hxact⟩⟩
  | cons y γ ih =>
    rcases hβ with ⟨hγ, hyΛ, hyact⟩
    have hxy : y ≠ x := fun h ↦ hxβ (h ▸ List.mem_cons_self)
    have hxγ : x ∉ γ := fun h ↦ hxβ (List.mem_cons_of_mem y h)
    rcases ih hxγ hγ with ⟨heqγ, hlegγ⟩
    have hcomm : toppleOnFrom Λ ω u₀ η₀ (x :: y :: γ) = restrictConfig Λ (applyInstr y
        (flatInstr (ω.move y) (ω.sleep y) (u₀ y + wordOdom γ y))
        (toppleOnFrom Λ ω u₀ η₀ (x :: γ))) := by
      simp only [toppleOnFrom_cons, (wordOdom_eq_zero_iff (y :: γ) x).mpr hxβ,
        (wordOdom_eq_zero_iff γ x).mpr hxγ, add_zero]
      exact restrictConfig_applyInstr_comm_of_mem hyΛ hxΛ hxy _ _ hyact
        (isActive_toppleOnFrom_of_notMem hxΛ hxact hxγ)
    have hyact' : (toppleOnFrom Λ ω u₀ η₀ (γ ++ [x]) y).IsActive := by
      rw [← heqγ, toppleOnFrom_cons, restrictConfig_apply, ite_eq_left hyΛ]
      exact isActive_applyInstr_of_ne hxy.symm hyact
    exact ⟨by rw [hcomm, heqγ, List.cons_append, toppleOnFrom_cons,
      show wordOdom (γ ++ [x]) y = wordOdom γ y by simp [wordOdom_append, hxy.symm]],
      ⟨hlegγ, hyΛ, hyact'⟩⟩

private theorem commute_mem_to_end {ω : ARWStack V} {x : V} (hxΛ : x ∈ Λ)
    (hxact : (restrictConfig Λ η₀ x).IsActive) {β : List V}
    (hβ : IsLegalSeqFrom Λ ω u₀ η₀ β) (hxβ : x ∈ β) :
    ∃ γ : List V, IsLegalSeqFrom Λ ω u₀ η₀ (γ ++ [x]) ∧
      toppleOnFrom Λ ω u₀ η₀ (γ ++ [x]) = toppleOnFrom Λ ω u₀ η₀ β ∧
      ∀ z, wordOdom (γ ++ [x]) z = wordOdom β z := by
  rcases split_rightmost_mem hxβ with ⟨β₁, β₂, rfl, hxβ₂⟩
  have hsplit := (isLegalSeqFrom_append Λ ω u₀ η₀ β₁ (x :: β₂)).mp hβ
  rcases toppleOnFrom_cons_comm_right hxΛ hxact hxβ₂ hsplit.1.1 with ⟨heq, hleg_swap⟩
  have hfun : (fun z ↦ u₀ z + wordOdom (x :: β₂) z) = (fun z ↦ u₀ z + wordOdom (β₂ ++ [x]) z) :=
    funext fun z ↦ by simp [wordOdom_append, wordOdom_cons]
  exact ⟨β₁ ++ β₂, by rw [List.append_assoc, isLegalSeqFrom_append]
                      exact ⟨hleg_swap, heq ▸ hfun ▸ hsplit.2⟩,
    by rw [List.append_assoc, toppleOnFrom_append Λ ω u₀ η₀ β₁ (β₂ ++ [x]), ← heq, ← hfun,
        ← toppleOnFrom_append], fun z ↦ by simp [wordOdom_append, wordOdom_cons]⟩

private theorem isLegalSeqFrom_and_toppleOnFrom_mono (hΛ : Λ₁ ⊆ Λ₂) (ω : ARWStack V) (u₀ : V → ℕ)
    (hle : restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂) {α : List V}
    (hα : IsLegalSeqFrom Λ₁ ω u₀ η₁ α) :
    IsLegalSeqFrom Λ₂ ω u₀ η₂ α ∧ toppleOnFrom Λ₁ ω u₀ η₁ α ≤ toppleOnFrom Λ₂ ω u₀ η₂ α := by
  induction α with
  | nil => exact ⟨trivial, hle⟩
  | cons _ _ ih =>
    rcases ih hα.1 with ⟨hα₂, hleα⟩
    exact ⟨⟨hα₂, hΛ hα.2.1, ARWState.IsActive.mono hα.2.2 (hleα _)⟩,
      restrictConfig_mono hΛ (applyInstr_mono _ hleα hα.2.2)⟩

/-- Monotonicity of legality under enlarging the volume and initial configuration. -/
theorem isLegalSeq_mono (hΛ : Λ₁ ⊆ Λ₂) (ω : ARWStack V)
    (hle : restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂) {α : List V}
    (hα : IsLegalSeq Λ₁ ω η₁ α) : IsLegalSeq Λ₂ ω η₂ α :=
  (isLegalSeqFrom_zero Λ₂ ω η₂ α).mp
    (isLegalSeqFrom_and_toppleOnFrom_mono hΛ ω 0 hle ((isLegalSeqFrom_zero Λ₁ ω η₁ α).mpr hα)).1

/-- Volume and initial-state monotonicity of killed toppling configurations along legal words. -/
theorem toppleOn_mono (hΛ : Λ₁ ⊆ Λ₂) (ω : ARWStack V)
    (hle : restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂) {α : List V}
    (hα : IsLegalSeq Λ₁ ω η₁ α) : toppleOn Λ₁ ω η₁ α ≤ toppleOn Λ₂ ω η₂ α := by
  simpa only [toppleOnFrom_zero] using
    (isLegalSeqFrom_and_toppleOnFrom_mono hΛ ω 0 hle ((isLegalSeqFrom_zero Λ₁ ω η₁ α).mpr hα)).2

private theorem wordOdom_le_of_isLegalSeqFrom_of_isStableOn_sub (hΛ : Λ₁ ⊆ Λ₂) (ω : ARWStack V)
    {α : List V} :
    ∀ (u₀ : V → ℕ) (η₁ η₂ : V → ARWState) (β : List V),
      restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂ → IsLegalSeqFrom Λ₁ ω u₀ η₁ α →
      IsLegalSeqFrom Λ₂ ω u₀ η₂ β → IsStableOn Λ₁ (toppleOnFrom Λ₂ ω u₀ η₂ β) →
      ∀ x, wordOdom α x ≤ wordOdom β x := by
  refine List.reverseRecOn α (fun _ _ _ _ _ _ _ _ _ ↦ Nat.zero_le _) fun α' x ih u₀ η₁ η₂ β
      hle hα hβ hstab ↦ ?_
  have hαs := (isLegalSeqFrom_append Λ₁ ω u₀ η₁ α' [x]).mp hα
  have hxΛ₂ := hΛ hαs.1.2.1; have hxact₂ := ARWState.IsActive.mono hαs.1.2.2 (hle x)
  have hxβ : x ∈ β :=
    by_contra fun hnot ↦ hstab x hαs.1.2.1 (isActive_toppleOnFrom_of_notMem hxΛ₂ hxact₂ hnot)
  rcases commute_mem_to_end hxΛ₂ hxact₂ hβ hxβ with ⟨γ, hγleg, hγeq, hγod⟩
  have hγs := (isLegalSeqFrom_append Λ₂ ω u₀ η₂ γ [x]).mp hγleg
  have hrec := ih (fun z ↦ u₀ z + wordOdom [x] z) (toppleOnFrom Λ₁ ω u₀ η₁ [x])
    (toppleOnFrom Λ₂ ω u₀ η₂ [x]) γ
    (by rw [restrictConfig_toppleOnFrom, restrictConfig_toppleOnFrom]
        exact (isLegalSeqFrom_and_toppleOnFrom_mono hΛ ω u₀ hle hαs.1).2)
    hαs.2 hγs.2 (by rw [← toppleOnFrom_append, hγeq]; exact hstab)
  intro z; have h1 := hrec z; have h2 := hγod z; simp only [wordOdom_append] at h2 ⊢; omega

/-- Partial-stability Abelian least-action principle: if `Λ₁ ⊆ Λ₂`, `η₁ ≤ η₂` on `Λ₁ ⊆ Λ₂`, `α` is
legal on `Λ₁`, and `β` is legal on `Λ₂` leaving `Λ₁` stable, then `wordOdom α x ≤ wordOdom β x`
for every `x`. -/
theorem wordOdom_le_of_isLegalSeq_of_isStableOn_sub (hΛ : Λ₁ ⊆ Λ₂) (ω : ARWStack V)
    (hle : restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂) {α β : List V}
    (hα : IsLegalSeq Λ₁ ω η₁ α) (hβ : IsLegalSeq Λ₂ ω η₂ β)
    (hstab : IsStableOn Λ₁ (toppleOn Λ₂ ω η₂ β)) (x : V) :
    wordOdom α x ≤ wordOdom β x :=
  wordOdom_le_of_isLegalSeqFrom_of_isStableOn_sub hΛ ω 0 η₁ η₂ β hle
    ((isLegalSeqFrom_zero Λ₁ ω η₁ α).mpr hα) ((isLegalSeqFrom_zero Λ₂ ω η₂ β).mpr hβ)
    (by simpa only [toppleOnFrom_zero] using hstab) x

/-- Abelian least-action principle: any legal word's odometer is bounded by any stabilizing one. -/
theorem wordOdom_le_of_isLegalSeq_of_isStabilizingSeq (hΛ : Λ₁ ⊆ Λ₂) (ω : ARWStack V)
    (hle : restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂) {α β : List V}
    (hα : IsLegalSeq Λ₁ ω η₁ α) (hβ : IsStabilizingSeq Λ₂ ω η₂ β) (x : V) :
    wordOdom α x ≤ wordOdom β x :=
  wordOdom_le_of_isLegalSeq_of_isStableOn_sub hΛ ω hle hα hβ.1
    (fun z hz ↦ hβ.2 z (hΛ hz)) x

private theorem isActive_of_wordOdom_le_of_wordOdom_eq_from (hΛ : Λ₁ ⊆ Λ₂) (ω : ARWStack V)
    {α : List V} :
    ∀ (u₀ : V → ℕ) (η₁ η₂ : V → ARWState) (β : List V) (x : V),
      restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂ → IsLegalSeqFrom Λ₁ ω u₀ η₁ α →
      IsLegalSeqFrom Λ₂ ω u₀ η₂ β → (∀ z, wordOdom α z ≤ wordOdom β z) →
      x ∈ Λ₁ → wordOdom α x = wordOdom β x →
      (toppleOnFrom Λ₁ ω u₀ η₁ α x).IsActive → (toppleOnFrom Λ₂ ω u₀ η₂ β x).IsActive := by
  refine List.reverseRecOn α (fun u₀ η₁ η₂ β x hle _ _ _ hxΛ₁ hxeq hxact ↦ ?_)
    fun α' y ih u₀ η₁ η₂ β x hle hα hβ hod hxΛ₁ hxeq hxact ↦ ?_
  · have hxnot : x ∉ β := (wordOdom_eq_zero_iff β x).mp (by simpa [wordOdom_nil] using hxeq.symm)
    rw [toppleOnFrom_nil] at hxact
    exact isActive_toppleOnFrom_of_notMem (hΛ hxΛ₁) (ARWState.IsActive.mono hxact (hle x)) hxnot
  · have hαs := (isLegalSeqFrom_append Λ₁ ω u₀ η₁ α' [y]).mp hα
    have hyΛ₂ : y ∈ Λ₂ := hΛ hαs.1.2.1
    have hyact₂ : (restrictConfig Λ₂ η₂ y).IsActive := ARWState.IsActive.mono hαs.1.2.2 (hle y)
    have hyβ : y ∈ β := by
      have hpos : 0 < wordOdom β y := by
        have := hod y; simp only [wordOdom_append, wordOdom_cons, wordOdom_nil, ite_true] at this
        omega
      by_contra hnot
      have := (wordOdom_eq_zero_iff β y).mpr hnot; omega
    rcases commute_mem_to_end hyΛ₂ hyact₂ hβ hyβ with ⟨γ, hγleg, hγeq, hγod⟩
    have hγs := (isLegalSeqFrom_append Λ₂ ω u₀ η₂ γ [y]).mp hγleg
    have hrec := ih (fun z ↦ u₀ z + wordOdom [y] z) (toppleOnFrom Λ₁ ω u₀ η₁ [y])
      (toppleOnFrom Λ₂ ω u₀ η₂ [y]) γ x
      (by rw [restrictConfig_toppleOnFrom, restrictConfig_toppleOnFrom]
          exact (isLegalSeqFrom_and_toppleOnFrom_mono hΛ ω u₀ hle hαs.1).2)
      hαs.2 hγs.2
      (fun z ↦ by have h1 := hod z; have h2 := hγod z; simp only [wordOdom_append] at h1 h2; omega)
      hxΛ₁
      (by have h2 := hγod x; simp only [wordOdom_append] at hxeq h2; omega)
      (by rwa [← toppleOnFrom_append])
    rwa [← toppleOnFrom_append, hγeq] at hrec

/-- Abelian active-site monotonicity: if `Λ₁ ⊆ Λ₂`, `η₁ ≤ η₂` on `Λ₁ ⊆ Λ₂`, `α` is legal on `Λ₁`,
`β` is legal on `Λ₂` with `wordOdom α ≤ wordOdom β`, and `wordOdom α x = wordOdom β x` at an active
site `x ∈ Λ₁` of `toppleOn Λ₁ ω η₁ α`, then `x` is also active in `toppleOn Λ₂ ω η₂ β`. -/
theorem isActive_of_wordOdom_le_of_wordOdom_eq (hΛ : Λ₁ ⊆ Λ₂) (ω : ARWStack V)
    (hle : restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂) {α β : List V}
    (hα : IsLegalSeq Λ₁ ω η₁ α) (hβ : IsLegalSeq Λ₂ ω η₂ β)
    (hod : ∀ z, wordOdom α z ≤ wordOdom β z) {x : V} (hxΛ₁ : x ∈ Λ₁)
    (hxeq : wordOdom α x = wordOdom β x) (hxact : (toppleOn Λ₁ ω η₁ α x).IsActive) :
    (toppleOn Λ₂ ω η₂ β x).IsActive := by
  simpa only [toppleOnFrom_zero] using isActive_of_wordOdom_le_of_wordOdom_eq_from hΛ ω 0 η₁ η₂ β x
    hle ((isLegalSeqFrom_zero Λ₁ ω η₁ α).mpr hα) ((isLegalSeqFrom_zero Λ₂ ω η₂ β).mpr hβ) hod
    hxΛ₁ hxeq (by simpa only [toppleOnFrom_zero] using hxact)

private theorem toppleOnFrom_eq_of_wordOdom_eq_aux (ω : ARWStack V) {α : List V} :
    ∀ (u₀ : V → ℕ) (η₀ : V → ARWState) (β : List V),
      IsLegalSeqFrom Λ ω u₀ η₀ α → IsLegalSeqFrom Λ ω u₀ η₀ β →
      (∀ x, wordOdom α x = wordOdom β x) →
      toppleOnFrom Λ ω u₀ η₀ α = toppleOnFrom Λ ω u₀ η₀ β := by
  refine List.reverseRecOn α (fun _ _ β _ _ hod ↦ ?_) fun α' x ih u₀ η₀ β hα hβ hod ↦ ?_
  · cases β with
    | nil => rfl
    | cons y _ => have h0 := hod y; simp only [wordOdom_nil, wordOdom_cons, ↓reduceIte] at h0; omega
  · have hαs := (isLegalSeqFrom_append Λ ω u₀ η₀ α' [x]).mp hα
    have hxβ : x ∈ β := (wordOdom_pos_iff β x).mp (by
      have hx := hod x; simp only [wordOdom_append, wordOdom_cons, wordOdom_nil, ↓reduceIte] at hx
      omega)
    rcases commute_mem_to_end hαs.1.2.1 hαs.1.2.2 hβ hxβ with ⟨γ, hγleg, hγeq, hγod⟩
    have hγs := (isLegalSeqFrom_append Λ ω u₀ η₀ γ [x]).mp hγleg
    have heq := ih (fun z ↦ u₀ z + wordOdom [x] z) (toppleOnFrom Λ ω u₀ η₀ [x]) γ hαs.2 hγs.2
      fun z ↦ by have h1 := hod z; have h2 := hγod z; simp only [wordOdom_append] at h1 h2; omega
    rw [toppleOnFrom_append, heq, ← toppleOnFrom_append, hγeq]

/-- Abelian confluence: legal firing words with identical odometers yield equal configurations. -/
theorem toppleOn_eq_of_wordOdom_eq {ω : ARWStack V} {α β : List V}
    (hα : IsLegalSeq Λ ω η₀ α) (hβ : IsLegalSeq Λ ω η₀ β)
    (hod : ∀ x, wordOdom α x = wordOdom β x) : toppleOn Λ ω η₀ α = toppleOn Λ ω η₀ β := by
  simpa only [toppleOnFrom_zero] using toppleOnFrom_eq_of_wordOdom_eq_aux ω 0 η₀ β
    ((isLegalSeqFrom_zero Λ ω η₀ α).mpr hα) ((isLegalSeqFrom_zero Λ ω η₀ β).mpr hβ) hod

/-- Any two stabilizing legal sequences on `(Λ, ω, η₀)` have identical flat odometers. -/
theorem wordOdom_eq_of_isStabilizingSeq {ω : ARWStack V} {α β : List V}
    (hα : IsStabilizingSeq Λ ω η₀ α) (hβ : IsStabilizingSeq Λ ω η₀ β) (x : V) :
    wordOdom α x = wordOdom β x := Nat.le_antisymm
  (wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω le_rfl hα.1 hβ x)
  (wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω le_rfl hβ.1 hα x)

/-- Any two stabilizing legal sequences on `(Λ, ω, η₀)` produce the same terminal configuration. -/
theorem toppleOn_eq_of_isStabilizingSeq {ω : ARWStack V} {α β : List V}
    (hα : IsStabilizingSeq Λ ω η₀ α) (hβ : IsStabilizingSeq Λ ω η₀ β) :
    toppleOn Λ ω η₀ α = toppleOn Λ ω η₀ β :=
  toppleOn_eq_of_wordOdom_eq hα.1 hβ.1 (wordOdom_eq_of_isStabilizingSeq hα hβ)
end LeastAction

/-! ### Extended least-action odometers and stabilization criterion -/
section ExtendedOdom
section ExplicitExt
variable (Λ : Finset V) (η₀ : V → ARWState) (ω : ARWStack V)
/-- Extended least-action flat odometer `U_Λ(η₀, ω, x) ∈ ℕ∞`. -/
noncomputable def leastActionFlatOdometer (x : V) : ℕ∞ :=
  ⨆ (α : List V) (_ : IsLegalSeq Λ ω η₀ α), (wordOdom α x : ℕ∞)

/-- Definitional expansion of `leastActionFlatOdometer`. -/
theorem leastActionFlatOdometer_def (x : V) : leastActionFlatOdometer Λ η₀ ω x =
    ⨆ (α : List V) (_ : IsLegalSeq Λ ω η₀ α), (wordOdom α x : ℕ∞) := rfl

/-- Extended least-action movement odometer `M_Λ(η₀, ω, x) ∈ ℕ∞`. -/
noncomputable def leastActionMoveOdometer (x : V) : ℕ∞ :=
  ⨆ (α : List V) (_ : IsLegalSeq Λ ω η₀ α), (blockIndex (ω.sleep x) (wordOdom α x) : ℕ∞)

/-- Definitional expansion of `leastActionMoveOdometer`. -/
theorem leastActionMoveOdometer_def (x : V) : leastActionMoveOdometer Λ η₀ ω x =
    ⨆ (α : List V) (_ : IsLegalSeq Λ ω η₀ α),
      (blockIndex (ω.sleep x) (wordOdom α x) : ℕ∞) := rfl

/-- Outside `Λ`, `leastActionFlatOdometer` vanishes. -/
theorem leastActionFlatOdometer_eq_zero_of_notMem {x : V} (hx : x ∉ Λ) :
    leastActionFlatOdometer Λ η₀ ω x = 0 :=
  le_antisymm (iSup₂_le fun _ hα ↦ by rw [wordOdom_eq_zero_of_notMem hα hx]; exact le_rfl) bot_le

/-- Outside `Λ`, `leastActionMoveOdometer` vanishes. -/
theorem leastActionMoveOdometer_eq_zero_of_notMem {x : V} (hx : x ∉ Λ) :
    leastActionMoveOdometer Λ η₀ ω x = 0 :=
  le_antisymm (iSup₂_le fun _ hα ↦ by
    rw [wordOdom_eq_zero_of_notMem hα hx, blockIndex_zero]; exact le_rfl) bot_le
end ExplicitExt
/-- Monotonicity of `leastActionFlatOdometer` in volume and initial configuration. -/
theorem leastActionFlatOdometer_mono {Λ₁ Λ₂ : Finset V} (hΛ : Λ₁ ⊆ Λ₂) {η₁ η₂ : V → ARWState}
    (hle : restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂) (ω : ARWStack V) (x : V) :
    leastActionFlatOdometer Λ₁ η₁ ω x ≤ leastActionFlatOdometer Λ₂ η₂ ω x :=
  iSup₂_le fun α hα ↦ le_iSup₂ (f := fun α _ ↦ (wordOdom α x : ℕ∞)) α (isLegalSeq_mono hΛ ω hle hα)

/-- Monotonicity of `leastActionMoveOdometer` in volume and initial configuration. -/
theorem leastActionMoveOdometer_mono {Λ₁ Λ₂ : Finset V} (hΛ : Λ₁ ⊆ Λ₂) {η₁ η₂ : V → ARWState}
    (hle : restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂) (ω : ARWStack V) (x : V) :
    leastActionMoveOdometer Λ₁ η₁ ω x ≤ leastActionMoveOdometer Λ₂ η₂ ω x :=
  iSup₂_le fun α hα ↦ le_iSup₂ (f := fun α _ ↦ (blockIndex (ω.sleep x) (wordOdom α x) : ℕ∞)) α
    (isLegalSeq_mono hΛ ω hle hα)
section StabExt
variable {Λ : Finset V} {ω : ARWStack V} {η₀ : V → ARWState} {β : List V}
/-- On a stabilizing sequence `β`, `leastActionFlatOdometer` equals `wordOdom β`. -/
theorem leastActionFlatOdometer_eq_of_isStabilizingSeq (hβ : IsStabilizingSeq Λ ω η₀ β) (x : V) :
    leastActionFlatOdometer Λ η₀ ω x = (wordOdom β x : ℕ∞) :=
  le_antisymm (iSup₂_le fun _ hα ↦ ENat.natCast_le_natCast.mpr
      (wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω le_rfl hα hβ x))
    (le_iSup₂ (f := fun α _ ↦ (wordOdom α x : ℕ∞)) β hβ.1)

/-- On a stabilizing sequence `β`, `leastActionMoveOdometer` equals `blockIndex` of `wordOdom β`. -/
theorem leastActionMoveOdometer_eq_of_isStabilizingSeq (hβ : IsStabilizingSeq Λ ω η₀ β) (x : V) :
    leastActionMoveOdometer Λ η₀ ω x = (blockIndex (ω.sleep x) (wordOdom β x) : ℕ∞) :=
  le_antisymm (iSup₂_le fun _ hα ↦ ENat.natCast_le_natCast.mpr (blockIndex_mono (ω.sleep x)
      (wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω le_rfl hα hβ x)))
    (le_iSup₂ (f := fun α _ ↦ (blockIndex (ω.sleep x) (wordOdom α x) : ℕ∞)) β hβ.1)
end StabExt
/-- Stabilization on `Λ` holds iff `leastActionFlatOdometer` is finite everywhere on `Λ`. -/
theorem stabilizesOn_iff_forall_leastActionFlatOdometer_lt_top (Λ : Finset V) (ω : ARWStack V)
    (η₀ : V → ARWState) : StabilizesOn Λ ω η₀ ↔ ∀ x ∈ Λ, leastActionFlatOdometer Λ η₀ ω x < ⊤ := by
  refine ⟨fun ⟨β, hβ⟩ x _ ↦ by
      rw [leastActionFlatOdometer_eq_of_isStabilizingSeq hβ x]; exact ENat.natCast_lt_top _,
    fun hfin ↦ ?_⟩
  let B : V → ℕ := fun x ↦ (leastActionFlatOdometer Λ η₀ ω x).toNat
  have hbd (α : List V) (hα : IsLegalSeq Λ ω η₀ α) : α.length ≤ ∑ x ∈ Λ, B x := by
    rw [length_eq_sum_wordOdom_of_isLegalSeq hα]
    exact Finset.sum_le_sum fun x hx ↦ ENat.natCast_le_natCast.mp <| by
      rw [ENat.natCast_toNat (ne_of_lt (hfin x hx))]
      exact le_iSup₂ (f := fun γ _ ↦ (wordOdom γ x : ℕ∞)) α hα
  suffices ∀ k α, IsLegalSeq Λ ω η₀ α → (∑ x ∈ Λ, B x) - α.length ≤ k → StabilizesOn Λ ω η₀ from
    this (∑ x ∈ Λ, B x) [] trivial (by simp)
  intro k; induction k with
  | zero => exact fun α hα hle ↦ ⟨α, hα, fun x hx hact ↦ by
      have := hbd (x :: α) ⟨hα, hx, hact⟩; simp only [List.length_cons] at this; omega⟩
  | succ _ ih =>
    intro α hα hle; by_cases hstab : IsStableOn Λ (toppleOn Λ ω η₀ α)
    · exact ⟨α, hα, hstab⟩
    · simp only [IsStableOn] at hstab; push Not at hstab; rcases hstab with ⟨x, hx, hact⟩
      have := hbd (x :: α) ⟨hα, hx, hact⟩
      exact ih (x :: α) ⟨hα, hx, hact⟩ (by simp only [List.length_cons] at this ⊢; omega)

/-- Monotonicity of stabilization under shrinking the volume and initial configuration. -/
theorem stabilizesOn_mono {Λ₁ Λ₂ : Finset V} (hΛ : Λ₁ ⊆ Λ₂) (ω : ARWStack V)
    {η₁ η₂ : V → ARWState} (hle : restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂)
    (hstab : StabilizesOn Λ₂ ω η₂) : StabilizesOn Λ₁ ω η₁ :=
  (stabilizesOn_iff_forall_leastActionFlatOdometer_lt_top Λ₁ ω η₁).mpr fun x hx ↦
    lt_of_le_of_lt (leastActionFlatOdometer_mono hΛ hle ω x)
      ((stabilizesOn_iff_forall_leastActionFlatOdometer_lt_top Λ₂ ω η₂).mp hstab x (hΛ hx))
end ExtendedOdom

/-! ### Finite odometers, terminal configuration, sleeping counts, and exits -/
section FiniteObservables
section ExplicitObs
variable (Λ : Finset V) (η₀ : V → ℕ) (ω : ARWStack V)
/-- Finite part of the least-action flat odometer (`0` when `⊤`). -/
noncomputable def flatOdometer (x : V) : ℕ := (leastActionFlatOdometer Λ (initConfig η₀) ω x).toNat

/-- Definitional expansion of `flatOdometer`. -/
theorem flatOdometer_def (x : V) :
    flatOdometer Λ η₀ ω x = (leastActionFlatOdometer Λ (initConfig η₀) ω x).toNat := rfl

/-- Finite part of the least-action movement odometer (`0` when `⊤`). -/
noncomputable def moveOdometer (x : V) : ℕ := (leastActionMoveOdometer Λ (initConfig η₀) ω x).toNat

/-- Definitional expansion of `moveOdometer`. -/
theorem moveOdometer_def (x : V) :
    moveOdometer Λ η₀ ω x = (leastActionMoveOdometer Λ (initConfig η₀) ω x).toNat := rfl

/-- Common stabilized configuration on `Λ`, defaulting to `restrictConfig Λ (initConfig η₀)`. -/
noncomputable def terminalConfig : V → ARWState :=
  @dite _ (StabilizesOn Λ ω (initConfig η₀)) (Classical.propDecidable _)
    (fun h ↦ toppleOn Λ ω (initConfig η₀) h.choose) (fun _ ↦ restrictConfig Λ (initConfig η₀))

/-- Site-wise sleeping-particle indicator `S_x = 1_{η_Λ^∞(x) = sleepy} ∈ {0, 1}`. -/
noncomputable def sleepField (x : V) : ℕ := (terminalConfig Λ η₀ ω x).sleepCount

/-- Definitional expansion of `sleepField`. -/
theorem sleepField_def (x : V) : sleepField Λ η₀ ω x = (terminalConfig Λ η₀ ω x).sleepCount := rfl

/-- Total number of sleeping particles remaining in `Λ` in `terminalConfig`. -/
noncomputable def totalSleepingCount : ℕ := ∑ x ∈ Λ, sleepField Λ η₀ ω x

/-- Definitional expansion of `totalSleepingCount`. -/
theorem totalSleepingCount_def : totalSleepingCount Λ η₀ ω = ∑ x ∈ Λ, sleepField Λ η₀ ω x := rfl

/-- Total number of particles exiting `Λ` to site `z` (`0` for `z ∈ Λ`). -/
noncomputable def exitCount (z : V) : ℕ :=
  if z ∈ Λ then 0 else ∑ y ∈ Λ, stepCount ω.move y z (moveOdometer Λ η₀ ω y)

/-- Definitional expansion of `exitCount`. -/
theorem exitCount_def (z : V) : exitCount Λ η₀ ω z =
    if z ∈ Λ then 0 else ∑ y ∈ Λ, stepCount ω.move y z (moveOdometer Λ η₀ ω y) := rfl

/-- Outside `Λ`, `flatOdometer` vanishes. -/
theorem flatOdometer_eq_zero_of_notMem {x : V} (hx : x ∉ Λ) : flatOdometer Λ η₀ ω x = 0 := by
  simp [flatOdometer, leastActionFlatOdometer_eq_zero_of_notMem Λ (initConfig η₀) ω hx]

/-- Outside `Λ`, `moveOdometer` vanishes. -/
theorem moveOdometer_eq_zero_of_notMem {x : V} (hx : x ∉ Λ) : moveOdometer Λ η₀ ω x = 0 := by
  simp [moveOdometer, leastActionMoveOdometer_eq_zero_of_notMem Λ (initConfig η₀) ω hx]

/-- `terminalConfig` vanishes outside `Λ`. -/
@[simp] theorem terminalConfig_apply_of_notMem {z : V} (hz : z ∉ Λ) :
    terminalConfig Λ η₀ ω z = .zero := by
  unfold terminalConfig; split_ifs <;>
    [exact toppleOn_apply_of_notMem _ _ _ _ hz; rw [restrictConfig_apply, ite_eq_right hz]]

/-- Every site holds at most one sleeping particle in `terminalConfig`. -/
theorem sleepField_le_one (x : V) : sleepField Λ η₀ ω x ≤ 1 := ARWState.sleepCount_le_one _

/-- Outside `Λ`, `sleepField` vanishes. -/
@[simp] theorem sleepField_eq_zero_of_notMem {x : V} (hx : x ∉ Λ) : sleepField Λ η₀ ω x = 0 := by
  simp [sleepField, terminalConfig_apply_of_notMem Λ η₀ ω hx]

/-- Total sleeping count in `Λ` is bounded above by `Λ.card`. -/
theorem totalSleepingCount_le_card : totalSleepingCount Λ η₀ ω ≤ Λ.card :=
  (Finset.sum_le_sum fun x _ ↦ sleepField_le_one Λ η₀ ω x).trans (by simp)

/-- `exitCount` vanishes on interior sites `z ∈ Λ`. -/
@[simp] theorem exitCount_of_mem {z : V} (hz : z ∈ Λ) : exitCount Λ η₀ ω z = 0 := by
  simp [exitCount, hz]

/-- Evaluation of `exitCount` at exterior sites `z ∉ Λ`. -/
theorem exitCount_of_notMem {z : V} (hz : z ∉ Λ) : exitCount Λ η₀ ω z =
    ∑ y ∈ Λ, stepCount ω.move y z (moveOdometer Λ η₀ ω y) := by simp [exitCount, hz]
end ExplicitObs
section ImplicitObs
variable {Λ : Finset V} {η₀ : V → ℕ} {ω : ARWStack V}
/-- On a stabilizing sequence `β`, `flatOdometer` equals `wordOdom β`. -/
theorem flatOdometer_eq_of_isStabilizingSeq {β : List V}
    (hβ : IsStabilizingSeq Λ ω (initConfig η₀) β) (x : V) : flatOdometer Λ η₀ ω x = wordOdom β x :=
  by simp [flatOdometer, leastActionFlatOdometer_eq_of_isStabilizingSeq hβ x]

/-- On a stabilizing sequence `β`, `moveOdometer` equals `blockIndex` of `wordOdom β`. -/
theorem moveOdometer_eq_of_isStabilizingSeq {β : List V}
    (hβ : IsStabilizingSeq Λ ω (initConfig η₀) β) (x : V) :
    moveOdometer Λ η₀ ω x = blockIndex (ω.sleep x) (wordOdom β x) := by
  simp [moveOdometer, leastActionMoveOdometer_eq_of_isStabilizingSeq hβ x]

/-- Under stabilization, `moveOdometer` equals `blockIndex (ω.sleep x) (flatOdometer Λ η₀ ω x)`. -/
theorem moveOdometer_eq_blockIndex_flatOdometer (hstab : StabilizesOn Λ ω (initConfig η₀))
    (x : V) : moveOdometer Λ η₀ ω x = blockIndex (ω.sleep x) (flatOdometer Λ η₀ ω x) := by
  rcases hstab with ⟨_, hβ⟩
  rw [moveOdometer_eq_of_isStabilizingSeq hβ, flatOdometer_eq_of_isStabilizingSeq hβ]

/-- On any stabilizing sequence `β`, `terminalConfig` equals `toppleOn Λ ω (initConfig η₀) β`. -/
theorem terminalConfig_eq_of_isStabilizingSeq {β : List V}
    (hβ : IsStabilizingSeq Λ ω (initConfig η₀) β) :
    terminalConfig Λ η₀ ω = toppleOn Λ ω (initConfig η₀) β := by
  have h : StabilizesOn Λ ω (initConfig η₀) := ⟨β, hβ⟩
  unfold terminalConfig; rw [dite_eq_left h]; exact toppleOn_eq_of_isStabilizingSeq h.choose_spec hβ

/-- When `(ω, initConfig η₀)` does not stabilize, `terminalConfig` is `restrictConfig`. -/
theorem terminalConfig_of_not_stabilizesOn (h : ¬ StabilizesOn Λ ω (initConfig η₀)) :
    terminalConfig Λ η₀ ω = restrictConfig Λ (initConfig η₀) := by
  unfold terminalConfig; rw [dite_eq_right h]

/-- Under stabilization, `terminalConfig` is stable on `Λ`. -/
theorem isStableOn_terminalConfig (hstab : StabilizesOn Λ ω (initConfig η₀)) :
    IsStableOn Λ (terminalConfig Λ η₀ ω) := by
  rcases hstab with ⟨_, hβ⟩; rw [terminalConfig_eq_of_isStabilizingSeq hβ]; exact hβ.2

/-- On a stabilizing sequence `β`, `sleepField` equals the sleeping count after `β`. -/
theorem sleepField_eq_of_isStabilizingSeq {β : List V}
    (hβ : IsStabilizingSeq Λ ω (initConfig η₀) β) (x : V) :
    sleepField Λ η₀ ω x = (toppleOn Λ ω (initConfig η₀) β x).sleepCount := by
  simp [sleepField, terminalConfig_eq_of_isStabilizingSeq hβ]

/-- If `(ω, initConfig η₀)` does not stabilize on `Λ`, then `sleepField` vanishes everywhere. -/
theorem sleepField_of_not_stabilizesOn (h : ¬ StabilizesOn Λ ω (initConfig η₀)) (x : V) :
    sleepField Λ η₀ ω x = 0 := by
  unfold sleepField; rw [terminalConfig_of_not_stabilizesOn h, restrictConfig_apply]
  split_ifs <;> [exact sleepCount_initConfig η₀ x; rfl]

/-- If `(ω, initConfig η₀)` does not stabilize on `Λ`, `totalSleepingCount` is `0`. -/
theorem totalSleepingCount_of_not_stabilizesOn (h : ¬ StabilizesOn Λ ω (initConfig η₀)) :
    totalSleepingCount Λ η₀ ω = 0 := by simp [totalSleepingCount, sleepField_of_not_stabilizesOn h]
end ImplicitObs
end FiniteObservables

/-! ### State reconstruction, sleep domination, mass balance, and global conservation -/
section MassBalance
variable {Λ : Finset V} {ω : ARWStack V} {η₀ : V → ℕ}
private theorem state_sleep_invariants {α} (hα : IsLegalSeq Λ ω (initConfig η₀) α) (x : V) :
    (toppleOn Λ ω (initConfig η₀) α x = .sleepy →
      0 < wordOdom α x ∧ flatInstr (ω.move x) (ω.sleep x) (wordOdom α x - 1) = .sleep) ∧
    (0 < wordOdom α x ∧ flatInstr (ω.move x) (ω.sleep x) (wordOdom α x - 1) = .sleep →
      toppleOn Λ ω (initConfig η₀) α x = .sleepy ∨
        2 ≤ (toppleOn Λ ω (initConfig η₀) α x).particleCount) := by
  induction α with
  | nil => exact ⟨fun hs ↦ by by_cases hx : x ∈ Λ <;> simp [restrictConfig_apply, hx] at hs,
      fun ⟨h, _⟩ ↦ absurd h (by simp)⟩
  | cons y α ih =>
    rcases hα with ⟨hα', hyΛ, hyact⟩; rcases ih hα' with ⟨ih₁, ih₂⟩; constructor
    · intro hs
      have hxΛ : x ∈ Λ := by_contra fun hn ↦
        absurd (hs ▸ toppleOn_apply_of_notMem Λ ω _ (y :: α) hn) (by decide)
      rw [toppleOn_cons, restrictConfig_apply, ite_eq_left hxΛ] at hs
      cases hι : flatInstr (ω.move y) (ω.sleep y) (wordOdom α y) with
      | sleep =>
        by_cases hyx : y = x
        · subst hyx; simp only [wordOdom_cons_self, Nat.add_sub_cancel]; exact ⟨Nat.succ_pos _, hι⟩
        · rw [wordOdom_cons_of_ne hyx]
          exact ih₁ (by simpa [hι, sleepTrans_apply_of_ne (Ne.symm hyx)] using hs)
      | move w =>
        rw [hι, applyInstr_move] at hs; by_cases hwx : x = w <;> by_cases hyx : y = x
        · subst hwx hyx; rw [moveTrans_self_of_isActive hyact] at hs
          exact (ARWState.not_isActive_sleepy (hs ▸ hyact)).elim
        · subst hwx; rw [moveTrans_apply_target hyx] at hs
          exact (ARWState.not_isActive_sleepy (hs ▸ ARWState.addActive_isActive _)).elim
        · subst hyx; rw [moveTrans_apply_self hwx] at hs
          rcases ARWState.isActive_iff_exists.mp hyact with ⟨_ | _, hn⟩ <;> simp [hn] at hs
        · rw [wordOdom_cons_of_ne hyx]; rw [moveTrans_apply_of_ne (Ne.symm hyx) hwx] at hs
          exact ih₁ hs
    · rintro ⟨hpos, hsleep⟩
      by_cases hyx : y = x
      · subst hyx; simp only [wordOdom_cons_self, Nat.add_sub_cancel] at hsleep
        rw [toppleOn_cons, restrictConfig_apply, ite_eq_left hyΛ, hsleep, applyInstr_sleep]
        rcases ARWState.isActive_iff_exists.mp hyact with ⟨_ | _, hn⟩
        · left; simp [sleepTrans_apply, hn]
        · right; rw [sleepTrans_of_ne_active_zero (by simp [hn]), hn]; simp
      · rw [wordOdom_cons_of_ne hyx] at hpos hsleep
        rw [toppleOn_cons, restrictConfig_apply,
          ite_eq_left (mem_of_isLegalSeq hα' ((wordOdom_pos_iff α x).mp hpos))]
        have hp := ih₂ ⟨hpos, hsleep⟩
        cases flatInstr (ω.move y) (ω.sleep y) (wordOdom α y) with
        | sleep => rw [applyInstr_sleep, sleepTrans_apply_of_ne (Ne.symm hyx)]; exact hp
        | move w =>
          rw [applyInstr_move]; by_cases hwx : x = w
          · subst hwx; rw [moveTrans_apply_target hyx]; right
            rw [ARWState.particleCount_addActive]
            exact hp.elim (fun h ↦ by simp [h]) fun _ ↦ by omega
          · rw [moveTrans_apply_of_ne (Ne.symm hyx) hwx]; exact hp

/-- At `particleCount = 1`, site `x` is `.sleepy` iff its last instruction was `.sleep`. -/
theorem toppleOn_eq_sleepy_iff_of_particleCount_eq_one {α : List V}
    (hα : IsLegalSeq Λ ω (initConfig η₀) α) {x : V}
    (hcnt : (toppleOn Λ ω (initConfig η₀) α x).particleCount = 1) :
    toppleOn Λ ω (initConfig η₀) α x = .sleepy ↔
      0 < wordOdom α x ∧ flatInstr (ω.move x) (ω.sleep x) (wordOdom α x - 1) = .sleep :=
  ⟨(state_sleep_invariants hα x).1,
    fun h ↦ ((state_sleep_invariants hα x).2 h).elim id fun _ ↦ by omega⟩

/-- Unconditional sleep domination: `sleepField` is bounded by `sleepInd` at `moveOdometer`. -/
theorem sleepField_le_sleepInd (Λ : Finset V) (η₀ : V → ℕ) (ω : ARWStack V) (x : V) :
    sleepField Λ η₀ ω x ≤ sleepInd ω.sleep x (moveOdometer Λ η₀ ω x) := by
  classical
  by_cases hs : StabilizesOn Λ ω (initConfig η₀)
  · rcases hs with ⟨β, hβ⟩
    rw [sleepField_eq_of_isStabilizingSeq hβ x, moveOdometer_eq_of_isStabilizingSeq hβ x]
    cases h : toppleOn Λ ω (initConfig η₀) β x with
    | zero | active _ => exact Nat.zero_le _
    | sleepy =>
      rcases (state_sleep_invariants hβ.1 x).1 h with ⟨hpos, hsl⟩
      rw [← Nat.sub_add_cancel hpos, blockIndex_succ_of_flatInstr_sleep hsl,
        sleepInd_eq_one_of_flatInstr_sleep hsl]; exact le_rfl
  · rw [sleepField_of_not_stabilizesOn hs x]; exact Nat.zero_le _

/-- Site-wise mass balance along any legal firing word `α` on `Λ` starting from `initConfig η₀`. -/
theorem particleCount_toppleOn_mass_balance {α : List V} (hα : IsLegalSeq Λ ω (initConfig η₀) α)
    {x : V} (hx : x ∈ Λ) :
    η₀ x + ∑ y ∈ Λ, stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom α y)) =
      (toppleOn Λ ω (initConfig η₀) α x).particleCount + blockIndex (ω.sleep x) (wordOdom α x) := by
  induction α with
  | nil => simp [restrictConfig_apply, hx]
  | cons w α ih =>
    rcases hα with ⟨hα', hwΛ, hwact⟩; have hprev := ih hα'
    cases hι : flatInstr (ω.move w) (ω.sleep w) (wordOdom α w) with
    | sleep =>
      have hbi (y : V) : blockIndex (ω.sleep y) (wordOdom (w :: α) y) =
          blockIndex (ω.sleep y) (wordOdom α y) := if h : w = y then
        h ▸ wordOdom_cons_self w α ▸ blockIndex_succ_of_flatInstr_sleep hι else
        by rw [wordOdom_cons_of_ne h]
      simp_rw [hbi]; rw [toppleOn_cons, restrictConfig_apply, ite_eq_left hx, hι,
        applyInstr_sleep, particleCount_sleepTrans]; exact hprev
    | move v =>
      have hv := ((flatInstr_eq_move_iff (ω.move w) (ω.sleep w) (wordOdom α w) v).mp hι).2
      have hbw : blockIndex (ω.sleep w) (wordOdom (w :: α) w) =
          blockIndex (ω.sleep w) (wordOdom α w) + 1 :=
        wordOdom_cons_self w α ▸ blockIndex_succ_of_flatInstr_move hι
      have hsum : ∑ y ∈ Λ, stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom (w :: α) y)) =
          (∑ y ∈ Λ, stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom α y))) +
            if v = x then 1 else 0 := by
        rw [Finset.sum_congr rfl fun y _ ↦ (by
          by_cases h : y = w
          · subst h; rw [hbw, stepCount_succ, hv, ite_eq_left rfl]
          · rw [wordOdom_cons_of_ne (Ne.symm h), ite_eq_right h, add_zero] :
            stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom (w :: α) y)) =
              stepCount ω.move y x (blockIndex (ω.sleep y) (wordOdom α y)) +
                if y = w then (if v = x then 1 else 0) else 0),
          Finset.sum_add_distrib, Finset.sum_ite_eq']; simp [hwΛ]
      rw [hsum, toppleOn_cons, restrictConfig_apply, ite_eq_left hx, hι, applyInstr_move]
      by_cases hwx : x = w <;> by_cases hvx : v = x
      · subst hwx hvx; rw [hbw, ite_eq_left rfl, moveTrans_self_of_isActive hwact]; omega
      · subst hwx; rw [hbw, ite_eq_right hvx, moveTrans_apply_self (Ne.symm hvx),
          ARWState.particleCount_subActive hwact]
        rcases ARWState.isActive_iff_exists.mp hwact with ⟨n, hn⟩; simp [hn] at hprev ⊢; omega
      · subst hvx; rw [wordOdom_cons_of_ne (Ne.symm hwx), ite_eq_left rfl,
          moveTrans_apply_target (Ne.symm hwx), ARWState.particleCount_addActive]; omega
      · rw [wordOdom_cons_of_ne (Ne.symm hwx), ite_eq_right hvx,
          moveTrans_apply_of_ne hwx (Ne.symm hvx)]; omega

/-- If `ξ y k ≠ x` for all `k < m`, then `stepCount ξ y x m = 0`. -/
theorem stepCount_eq_zero_of_forall_ne (ξ : V → ℕ → V) {y x : V} : ∀ {m : ℕ},
    (∀ k < m, ξ y k ≠ x) → stepCount ξ y x m = 0
  | 0, _ => stepCount_zero ξ y x
  | m + 1, h => by rw [stepCount_succ,
      stepCount_eq_zero_of_forall_ne ξ fun k hk ↦ h k (Nat.lt_succ_of_lt hk),
      ite_eq_right (h m (Nat.lt_succ_self m))]

private theorem sum_stepCount_le (ξ : V → ℕ → V) (y : V) (s : Finset V) :
    ∀ m, ∑ v ∈ s, stepCount ξ y v m ≤ m
  | 0 => by simp
  | m + 1 => by
    have := sum_stepCount_le ξ y s m
    simp_rw [stepCount_succ, Finset.sum_add_distrib, Finset.sum_ite_eq]; split_ifs <;> omega

/-- Unfiltered site-wise mass balance at stabilization for every interior site `x ∈ Λ`. -/
theorem mass_balance_interior_unfiltered (hstab : StabilizesOn Λ ω (initConfig η₀)) {x : V}
    (hx : x ∈ Λ) : η₀ x + ∑ y ∈ Λ, stepCount ω.move y x (moveOdometer Λ η₀ ω y) =
      moveOdometer Λ η₀ ω x + sleepField Λ η₀ ω x := by
  rcases hstab with ⟨β, hβ⟩; have hmb := particleCount_toppleOn_mass_balance hβ.1 hx
  have hpc := particleCount_eq_sleepCount_of_isStableOn hβ.2 hx
  rw [← sleepField_eq_of_isStabilizingSeq hβ x] at hpc
  simp_rw [moveOdometer_eq_of_isStabilizingSeq hβ]; omega

/-- Interior site-wise mass balance under neighbor-restricted moves at stabilization. -/
theorem mass_balance_interior {adj : V → Finset V} (hstab : StabilizesOn Λ ω (initConfig η₀))
    (hadj : ∀ y ∈ Λ, ∀ k, ω.move y k ∈ adj y) {x : V} (hx : x ∈ Λ) :
    η₀ x + ∑ y ∈ Λ.filter (fun y ↦ x ∈ adj y), stepCount ω.move y x (moveOdometer Λ η₀ ω y) =
      moveOdometer Λ η₀ ω x + sleepField Λ η₀ ω x := by
  have hflt : ∑ y ∈ Λ.filter (fun y ↦ x ∈ adj y), stepCount ω.move y x (moveOdometer Λ η₀ ω y) =
      ∑ y ∈ Λ, stepCount ω.move y x (moveOdometer Λ η₀ ω y) :=
    Finset.sum_subset (Finset.filter_subset _ Λ) fun y hyΛ hnot ↦
      stepCount_eq_zero_of_forall_ne ω.move fun k _ heq ↦
        (by simpa [hyΛ] using hnot : x ∉ adj y) (heq ▸ hadj y hyΛ k)
  rw [hflt]; exact mass_balance_interior_unfiltered hstab hx

private theorem sum_mass_balance_interior (hstab : StabilizesOn Λ ω (initConfig η₀)) :
    (∑ x ∈ Λ, η₀ x) + ∑ x ∈ Λ, ∑ y ∈ Λ, stepCount ω.move y x (moveOdometer Λ η₀ ω y) =
      (∑ x ∈ Λ, moveOdometer Λ η₀ ω x) + totalSleepingCount Λ η₀ ω := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x hx ↦
    mass_balance_interior_unfiltered hstab hx, Finset.sum_add_distrib]; rfl

/-- Global particle conservation: sleeping particles plus boundary exits equal initial count. -/
theorem global_particle_conservation {adj : V → Finset V}
    (hstab : StabilizesOn Λ ω (initConfig η₀)) (hadj : ∀ y ∈ Λ, ∀ k, ω.move y k ∈ adj y) :
    totalSleepingCount Λ η₀ ω + ∑ z ∈ outerBoundary adj Λ, exitCount Λ η₀ ω z = ∑ x ∈ Λ, η₀ x := by
  have hsum_mb := sum_mass_balance_interior hstab
  have hstep : (∑ x ∈ Λ, ∑ y ∈ Λ, stepCount ω.move y x (moveOdometer Λ η₀ ω y)) +
      ∑ z ∈ outerBoundary adj Λ, exitCount Λ η₀ ω z = ∑ y ∈ Λ, moveOdometer Λ η₀ ω y := by
    rw [Finset.sum_congr rfl fun z hz ↦ exitCount_of_notMem Λ η₀ ω (mem_outerBoundary.mp hz).1,
      Finset.sum_comm (s := outerBoundary adj Λ), Finset.sum_comm (s := Λ) (t := Λ),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y hyΛ ↦ by
      rw [← Finset.sum_union (Finset.disjoint_left.mpr fun _ h1 h2 ↦
        (mem_outerBoundary.mp h2).1 h1)]
      exact sum_stepCount_eq ω.move y fun k _ ↦ if h : ω.move y k ∈ Λ then
        Finset.mem_union_left _ h else
        Finset.mem_union_right _ (mem_outerBoundary.mpr ⟨h, y, hyΛ, hadj y hyΛ k⟩)
  omega

/-- Under stabilization, particles exiting `Λ` to any site `z` are at most `∑ x ∈ Λ, η₀ x`. -/
theorem exitCount_le_sum_init (hstab : StabilizesOn Λ ω (initConfig η₀)) (z : V) :
    exitCount Λ η₀ ω z ≤ ∑ x ∈ Λ, η₀ x := by
  by_cases hz : z ∈ Λ
  · rw [exitCount_of_mem Λ η₀ ω hz]; exact Nat.zero_le _
  · rw [exitCount_of_notMem Λ η₀ ω hz]; have hsum_mb := sum_mass_balance_interior hstab
    have hbd : (∑ y ∈ Λ, ∑ x ∈ Λ, stepCount ω.move y x (moveOdometer Λ η₀ ω y)) +
        ∑ y ∈ Λ, stepCount ω.move y z (moveOdometer Λ η₀ ω y) ≤ ∑ y ∈ Λ, moveOdometer Λ η₀ ω y := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun y _ ↦ ?_
      have := Finset.sum_insert (f := fun v ↦ stepCount ω.move y v (moveOdometer Λ η₀ ω y)) hz
      have := sum_stepCount_le ω.move y (insert z Λ) (moveOdometer Λ η₀ ω y); omega
    rw [Finset.sum_comm] at hbd; omega
end MassBalance

/-! ### Shift-stack invariance for complete-block prefixes -/
section ShiftStack
section BaseShift
variable (Λ : Finset V) (ω : ARWStack V) (m : V → ℕ) (η : V → ARWState)
/-- Executing `β` from stack offset `blockStart (ω.sleep x) (m x)` equals `shiftStack m ω`. -/
theorem toppleOnFrom_blockStart_eq_shiftStack : ∀ β : List V, toppleOnFrom Λ ω
    (fun x ↦ blockStart (ω.sleep x) (m x)) η β = toppleOn Λ (shiftStack m ω) η β
  | [] => rfl
  | _ :: β => by
    simp only [toppleOnFrom_cons, toppleOn_cons, toppleOnFrom_blockStart_eq_shiftStack β]
    rw [flatInstr_shift]; rfl

/-- Legality from offset `blockStart (ω.sleep x) (m x)` equals legality on `shiftStack m ω`. -/
theorem isLegalSeqFrom_blockStart_iff_shiftStack (β : List V) : IsLegalSeqFrom Λ ω
    (fun x ↦ blockStart (ω.sleep x) (m x)) η β ↔ IsLegalSeq Λ (shiftStack m ω) η β := by
  induction β with | nil => simp | cons _ _ ih => simp [ih, toppleOnFrom_blockStart_eq_shiftStack]
end BaseShift
section Prefix
variable {Λ : Finset V} {ω : ARWStack V} {η₀ η₁ : V → ℕ} {m : V → ℕ} {α : List V}
  (hα : IsLegalSeq Λ ω (initConfig η₀) α) (hm : ∀ x, wordOdom α x = blockStart (ω.sleep x) (m x))
  (hη₁ : toppleOn Λ ω (initConfig η₀) α = restrictConfig Λ (initConfig η₁))
include hα hm hη₁
private theorem append_shiftStack_bridge (β : List V) :
    toppleOn Λ ω (initConfig η₀) (β ++ α) = toppleOn Λ (shiftStack m ω) (initConfig η₁) β ∧
      (IsLegalSeq Λ ω (initConfig η₀) (β ++ α) ↔
        IsLegalSeq Λ (shiftStack m ω) (initConfig η₁) β) := by
  have hfun : wordOdom α = fun x ↦ blockStart (ω.sleep x) (m x) := funext hm
  exact ⟨by rw [toppleOn_append, hfun, hη₁, toppleOnFrom_blockStart_eq_shiftStack,
      toppleOn_restrictConfig],
    by rw [isLegalSeq_append, hfun, hη₁, isLegalSeqFrom_blockStart_iff_shiftStack,
        isLegalSeq_restrictConfig]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨hα, h⟩⟩⟩

/-- Shift-stack invariance of stabilization under a legal complete-block prefix. -/
theorem stabilizesOn_iff_shiftStack :
    StabilizesOn Λ ω (initConfig η₀) ↔ StabilizesOn Λ (shiftStack m ω) (initConfig η₁) := by
  refine ⟨fun ⟨γ, hγ⟩ ↦ ?_, fun ⟨β, hβ⟩ ↦ ?_⟩
  · rw [stabilizesOn_iff_forall_leastActionFlatOdometer_lt_top]
    refine fun x _ ↦ lt_of_le_of_lt (iSup₂_le fun β hβ ↦ ?_) (ENat.natCast_lt_top (wordOdom γ x))
    have hle := wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω le_rfl
      ((append_shiftStack_bridge hα hm hη₁ β).2.mpr hβ) hγ x
    simp only [wordOdom_append] at hle; exact ENat.natCast_le_natCast.mpr (by omega)
  · have hbr := append_shiftStack_bridge hα hm hη₁ β
    exact ⟨β ++ α, hbr.2.mpr hβ.1, by rw [hbr.1]; exact hβ.2⟩

/-- Shift-stack invariance of `terminalConfig` under stabilization. -/
theorem terminalConfig_shiftStack_eq (hstab : StabilizesOn Λ ω (initConfig η₀)) :
    terminalConfig Λ η₀ ω = terminalConfig Λ η₁ (shiftStack m ω) := by
  rcases (stabilizesOn_iff_shiftStack hα hm hη₁).mp hstab with ⟨β, hβ⟩
  have hbr := append_shiftStack_bridge hα hm hη₁ β
  rw [terminalConfig_eq_of_isStabilizingSeq ⟨hbr.2.mpr hβ.1, by rw [hbr.1]; exact hβ.2⟩,
    terminalConfig_eq_of_isStabilizingSeq hβ, hbr.1]

/-- Unconditional shift-stack invariance of `sleepField`. -/
theorem sleepField_shiftStack_eq (x : V) :
    sleepField Λ η₀ ω x = sleepField Λ η₁ (shiftStack m ω) x := by
  classical
  by_cases hs : StabilizesOn Λ ω (initConfig η₀)
  · simp only [sleepField, terminalConfig_shiftStack_eq hα hm hη₁ hs]
  · rw [sleepField_of_not_stabilizesOn hs x,
      sleepField_of_not_stabilizesOn (mt (stabilizesOn_iff_shiftStack hα hm hη₁).mpr hs) x]

/-- Unconditional shift-stack invariance of `totalSleepingCount`. -/
theorem totalSleepingCount_shiftStack_eq :
    totalSleepingCount Λ η₀ ω = totalSleepingCount Λ η₁ (shiftStack m ω) :=
  Finset.sum_congr rfl fun x _ ↦ sleepField_shiftStack_eq hα hm hη₁ x

/-- Shift-stack additivity of `flatOdometer` under stabilization. -/
theorem flatOdometer_shiftStack_eq (hstab : StabilizesOn Λ ω (initConfig η₀)) (x : V) :
    flatOdometer Λ η₀ ω x =
      blockStart (ω.sleep x) (m x) + flatOdometer Λ η₁ (shiftStack m ω) x := by
  rcases (stabilizesOn_iff_shiftStack hα hm hη₁).mp hstab with ⟨β, hβ⟩
  have hbr := append_shiftStack_bridge hα hm hη₁ β
  rw [flatOdometer_eq_of_isStabilizingSeq ⟨hbr.2.mpr hβ.1, by rw [hbr.1]; exact hβ.2⟩ x,
    flatOdometer_eq_of_isStabilizingSeq hβ x, wordOdom_append, hm x, Nat.add_comm]

/-- Shift-stack additivity of `moveOdometer` under stabilization. -/
theorem moveOdometer_shiftStack_eq (hstab : StabilizesOn Λ ω (initConfig η₀)) (x : V) :
    moveOdometer Λ η₀ ω x = m x + moveOdometer Λ η₁ (shiftStack m ω) x := by
  rw [moveOdometer_eq_blockIndex_flatOdometer hstab x,
    flatOdometer_shiftStack_eq hα hm hη₁ hstab x,
    moveOdometer_eq_blockIndex_flatOdometer ((stabilizesOn_iff_shiftStack hα hm hη₁).mp hstab) x]
  exact blockIndex_shift (ω.sleep x) (m x) _
end Prefix
end ShiftStack
end Toppling

/-! ### Non-vacuity witnesses on `Fin 2` -/
/-- Positive witness on `Fin 2`: two particles at `0` in `{0}` yield one exit and one sleep. -/
theorem exists_nontrivial_arw_stabilizing_witness :
    ∃ (Λ : Finset (Fin 2)) (ω : ARWStack (Fin 2)) (η₀ : Fin 2 → ℕ) (β : List (Fin 2)),
      IsStabilizingSeq Λ ω (initConfig η₀) β ∧ flatOdometer Λ η₀ ω 0 = 2 ∧
      moveOdometer Λ η₀ ω 0 = 1 ∧ totalSleepingCount Λ η₀ ω = 1 ∧ exitCount Λ η₀ ω 1 = 1 := by
  let Λ : Finset (Fin 2) := {0}
  let ω : ARWStack (Fin 2) := ⟨fun x _ ↦ if x = 0 then 1 else 0, fun _ k ↦ if k = 0 then 0 else 1⟩
  let η₀ : Fin 2 → ℕ := fun x ↦ if x = 0 then 2 else 0
  have hb1 : blockStart (ω.sleep 0) 1 = 1 := by simp [ω, blockStart_succ]
  have hb2 : blockStart (ω.sleep 0) (1 + 1) = 3 := by
    simpa [ω, hb1] using blockStart_succ (ω.sleep 0) 1
  have hfi0 : flatInstr (ω.move 0) (ω.sleep 0) 0 = .move 1 := by
    simpa [ω, blockStart_zero] using flatInstr_blockStart_add_eq_move (ω.move 0) (ω.sleep 0) 0
  have hfi1 : flatInstr (ω.move 0) (ω.sleep 0) 1 = .sleep := by
    simpa [hb1] using
      flatInstr_blockStart_add_eq_sleep (ω.move 0) (ω.sleep 0) (m := 1) (r := 0) (by simp [ω])
  have ht1 : toppleOn Λ ω (initConfig η₀) [0] 0 = .active 0 := by
    rw [toppleOn_cons, toppleOn_nil, wordOdom_nil, hfi0, restrictConfig_apply,
      ite_eq_left (Finset.mem_singleton_self 0), applyInstr_move, moveTrans_apply_self (by decide)]
    simp [Λ, η₀, restrictConfig_apply]
  have ht2 : toppleOn Λ ω (initConfig η₀) [0, 0] 0 = .sleepy := by
    rw [toppleOn_cons, show wordOdom ([0] : List (Fin 2)) 0 = 1 by decide, hfi1,
      restrictConfig_apply, ite_eq_left (Finset.mem_singleton_self 0), applyInstr_sleep,
      sleepTrans_apply, ht1]; simp
  have hstab : IsStabilizingSeq Λ ω (initConfig η₀) [0, 0] :=
    ⟨⟨⟨trivial, Finset.mem_singleton_self 0, by simp [Λ, η₀, restrictConfig_apply]⟩,
        Finset.mem_singleton_self 0, by rw [ht1]; exact ARWState.isActive_active_prop 0⟩,
      fun x hx ↦ by rw [Finset.mem_singleton.mp hx, ht2]; exact ARWState.not_isActive_sleepy⟩
  have hmo : moveOdometer Λ η₀ ω 0 = 1 := by
    rw [moveOdometer_eq_of_isStabilizingSeq hstab 0,
      show wordOdom ([0, 0] : List (Fin 2)) 0 = 2 by decide, blockIndex_eq_iff]; omega
  refine ⟨Λ, ω, η₀, [0, 0], hstab, by rw [flatOdometer_eq_of_isStabilizingSeq hstab 0]; decide, hmo,
    by simp [totalSleepingCount, Λ, sleepField_eq_of_isStabilizingSeq hstab 0, ht2],
    by rw [exitCount_of_notMem Λ η₀ ω (by decide)]; simp [Λ, hmo, stepCount_succ, ω]⟩

/-- Negative witness on `Fin 2`: a particle bouncing between `0` and `1` without sleeps diverges. -/
theorem exists_not_stabilizesOn_witness :
    ∃ (Λ : Finset (Fin 2)) (ω : ARWStack (Fin 2)) (η₀ : Fin 2 → ARWState),
      ¬ StabilizesOn Λ ω η₀ := by
  let Λ : Finset (Fin 2) := Finset.univ
  let ω : ARWStack (Fin 2) := ⟨fun x _ ↦ if x = 0 then 1 else 0, fun _ _ ↦ 0⟩
  let η₀ : Fin 2 → ARWState := fun x ↦ if x = 0 then .active 0 else .zero
  have hfi (x : Fin 2) (t : ℕ) : flatInstr (ω.move x) (ω.sleep x) t =
      .move (if x = 0 then 1 else 0) := by
    have hbs : ∀ m, blockStart (ω.sleep x) m = m := fun m ↦ by
      induction m with | zero => exact blockStart_zero _ | succ _ ih => rw [blockStart_succ, ih]
    simpa [ω, hbs] using flatInstr_blockStart_add_eq_move (ω.move x) (ω.sleep x) t
  have hloop (n : ℕ) : ∃ α : List (Fin 2),
      IsLegalSeq Λ ω η₀ α ∧ toppleOn Λ ω η₀ α = η₀ ∧ wordOdom α 0 = n := by
    induction n with
    | zero => exact ⟨[], trivial, by ext z; simp [Λ, restrictConfig_apply], rfl⟩
    | succ _ ih =>
      rcases ih with ⟨α, hα, heq, hod⟩
      have ht0 : toppleOn Λ ω η₀ (0 :: α) = fun x ↦ if x = 1 then .active 0 else .zero := by
        ext z; rw [toppleOn_cons, restrictConfig_apply, ite_eq_left (Finset.mem_univ z), hfi,
          applyInstr_move, heq]; match z with | ⟨0, _⟩ | ⟨1, _⟩ => simp [moveTrans_apply, η₀]
      have ht1 : toppleOn Λ ω η₀ (1 :: 0 :: α) = η₀ := by
        ext z; rw [toppleOn_cons, restrictConfig_apply, ite_eq_left (Finset.mem_univ z), hfi,
          applyInstr_move, ht0]; match z with | ⟨0, _⟩ | ⟨1, _⟩ => simp [moveTrans_apply, η₀]
      exact ⟨1 :: 0 :: α, ⟨⟨hα, Finset.mem_univ _, by rw [heq]; simp [η₀]⟩, Finset.mem_univ _,
        by rw [ht0]; simp⟩, ht1, by simp [wordOdom_cons, hod]⟩
  refine ⟨Λ, ω, η₀, fun ⟨β, hβ⟩ ↦ ?_⟩
  rcases hloop (wordOdom β 0 + 1) with ⟨α, hα, _, hod⟩
  have := wordOdom_le_of_isLegalSeq_of_isStabilizingSeq Finset.Subset.rfl ω le_rfl hα hβ 0; omega

end ProbabilityTheory
