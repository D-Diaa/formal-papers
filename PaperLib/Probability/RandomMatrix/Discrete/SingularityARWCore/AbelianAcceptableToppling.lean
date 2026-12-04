/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.State
public import PaperLib.Probability.InteractingParticleSystem.ActivatedRandomWalk.Abelian

/-!
# Acceptable Toppling, Diaconis-Fulton Least-Action Dominance, and Disjoint-Domain Composition

Acceptable (wake-then-topple) transitions and finite-volume toppling sequences for activated
random walk (ARW) on an arbitrary vertex set `V`, where firing a site requires only at least one
particle (`0 < (η x).particleCount`) and automatically wakes a lone sleeping particle before
executing the site's instruction.

## Main declarations

- Wake-up and acceptable single-site transitions: `wakeAt`, `applyAcceptableInstr`,
  `applyAcceptableInstr_of_isActive`, `applyAcceptableInstr_sleep_of_sleepy`,
  `applyAcceptableInstr_move_of_sleepy`, `isActive_applyAcceptableInstr_of_ne`,
  `particleCount_pos_applyAcceptableInstr_of_ne`, `applyAcceptableInstr_mono`,
  `applyInstr_le_applyAcceptableInstr_of_le`, `applyAcceptableInstr_comm`,
  `applyInstr_applyAcceptableInstr_comm`, `restrictConfig_applyAcceptableInstr_comm_of_mem`.
- Finite-volume acceptable toppling: `toppleAcceptableOnFrom`, `IsAcceptableSeqFrom`,
  `toppleAcceptableOn`, `IsAcceptableSeq`, `IsAcceptableStabilizingSeq`,
  `toppleAcceptableOn_eq_toppleOn_of_isLegalSeq`, `IsLegalSeq.isAcceptableSeq`,
  `IsStabilizingSeq.isAcceptableStabilizingSeq`.
- Complete-block execution and shift-stack compatibility:
  `isAcceptableSeqFrom_replicate_block`, `toppleAcceptableOnFrom_replicate_block`,
  `particleCount_toppleAcceptableOnFrom_replicate_block_of_ne`,
  `particleCount_toppleAcceptableOnFrom_replicate_block_self`,
  `particleCount_toppleAcceptableOnFrom_replicate_block_target`,
  `add_wordOdom_replicate_block_self`, `toppleAcceptableOnFrom_blockStart_eq_shiftStack`,
  `isAcceptableSeqFrom_blockStart_iff_shiftStack`.
- Diaconis-Fulton acceptable least-action principle:
  `wordOdom_le_of_isLegalSeqFrom_of_isAcceptableStableOn_sub`,
  `wordOdom_le_of_isLegalSeq_of_isAcceptableStabilizingSeq`,
  `leastActionFlatOdometer_le_wordOdom_of_isAcceptableStabilizingSeq`,
  `leastActionMoveOdometer_le_of_isAcceptableStabilizingSeq`,
  `stabilizesOn_of_isAcceptableStabilizingSeq`,
  `flatOdometer_le_wordOdom_of_isAcceptableStabilizingSeq`,
  `moveOdometer_le_of_isAcceptableStabilizingSeq`.
- Disjoint-domain composition of acceptable stabilizing sequences:
  `isAcceptableSeqFrom_embed_of_no_exit`, `toppleAcceptableOnFrom_embed_of_no_exit`,
  `isAcceptableStabilizingSeq_disjoint_union`.

## References

* P. Diaconis and W. Fulton, *A growth model, a game, an algebra, Lagrange inversion, and
  characteristic classes*, Rend. Sem. Mat. Univ. Politec. Torino 49 (1991), 95–119.
* L. T. Rolla and V. Sidoravicius, *Absorbing-state phase transition for driven-dissipative
  stochastic dynamics on `ℤ`*, Invent. Math. 188 (2012), 127–150.
-/

public section

open ProbabilityTheory

namespace PaperLib.ProbabilityTheory

/-! ### Wake-up and acceptable single-site transitions -/

section AcceptableStep

variable {V : Type*} [DecidableEq V]

private theorem particleCount_pos_of_isActive {s : ARWState} (hs : s.IsActive) :
    0 < s.particleCount := by
  rcases ARWState.isActive_iff_exists.mp hs with ⟨n, rfl⟩
  exact Nat.succ_pos n

omit [DecidableEq V] in
private theorem split_rightmost_mem_aux {x : V} : ∀ {β : List V}, x ∈ β →
    ∃ β₁ β₂ : List V, β = β₁ ++ x :: β₂ ∧ x ∉ β₂
  | [], hx => nomatch hx
  | y :: β, hx => by
    classical
    by_cases hmem : x ∈ β
    · rcases split_rightmost_mem_aux hmem with ⟨β₁, β₂, rfl, hn⟩
      exact ⟨y :: β₁, β₂, rfl, hn⟩
    · exact (List.mem_cons.mp hx).elim (· ▸ ⟨[], β, rfl, hmem⟩) (absurd · hmem)

/-- Wake a sleeping particle at site `x`, leaving empty and already-active states unchanged. -/
def wakeAt (x : V) (η : V → ARWState) : V → ARWState :=
  Function.update η x (if η x = .sleepy then .active 0 else η x)

/-- Pointwise evaluation of `wakeAt`. -/
theorem wakeAt_apply (x z : V) (η : V → ARWState) :
    wakeAt x η z = if z = x ∧ η x = .sleepy then .active 0 else η z := by
  unfold wakeAt
  by_cases hzx : z = x
  · subst z; by_cases hx : η x = .sleepy <;> simp [hx]
  · simp [hzx]

/-- `wakeAt x` leaves all sites distinct from `x` unchanged. -/
@[simp] theorem wakeAt_apply_of_ne {x z : V} (h : z ≠ x) (η : V → ARWState) :
    wakeAt x η z = η z := by
  simp [wakeAt_apply, h]

/-- `wakeAt x` wakes a sleeping particle at `x` to `active 0`. -/
@[simp] theorem wakeAt_apply_self_of_sleepy {x : V} {η : V → ARWState} (h : η x = .sleepy) :
    wakeAt x η x = .active 0 := by
  simp [wakeAt_apply, h]

/-- `wakeAt x` fixes `η` whenever `η x ≠ sleepy`. -/
@[simp] theorem wakeAt_of_ne_sleepy {x : V} {η : V → ARWState} (h : η x ≠ .sleepy) :
    wakeAt x η = η := by
  ext z; simp [wakeAt_apply, h]

/-- `wakeAt x` fixes `η` whenever site `x` is already active. -/
@[simp] theorem wakeAt_of_isActive {x : V} {η : V → ARWState} (h : (η x).IsActive) :
    wakeAt x η = η := by
  refine wakeAt_of_ne_sleepy fun hs ↦ ?_
  rw [hs] at h
  exact ARWState.not_isActive_sleepy h

/-- Waking a site never decreases a configuration pointwise. -/
theorem le_wakeAt (x : V) (η : V → ARWState) : η ≤ wakeAt x η := fun z ↦ by
  rw [wakeAt_apply]
  split_ifs with h
  · rw [h.1, h.2]; exact le_of_lt (ARWState.sleepy_lt_active 0)
  · exact le_rfl

/-- `wakeAt x` is globally monotone with respect to pointwise `≤`. -/
theorem wakeAt_mono (x : V) : Monotone (wakeAt x) := fun η₁ η₂ hle z ↦ by
  by_cases hzx : z = x
  · subst z
    have hx := hle x
    rw [wakeAt_apply, wakeAt_apply]
    cases h₁ : η₁ x <;> cases h₂ : η₂ x <;>
      simp only [h₁, h₂, ARWState.le_iff_toOrdNat, ARWState.toOrdNat_zero,
        ARWState.toOrdNat_sleepy, ARWState.toOrdNat_active, true_and, reduceCtorEq,
        ↓reduceIte] at hx ⊢ <;> omega
  · simp [wakeAt_apply_of_ne hzx, hle z]

/-- `wakeAt` preserves `particleCount` at every site. -/
@[simp] theorem particleCount_wakeAt (x z : V) (η : V → ARWState) :
    (wakeAt x η z).particleCount = (η z).particleCount := by
  rw [wakeAt_apply]
  split_ifs with h
  · rw [h.1, h.2]; rfl
  · rfl

/-- If site `x` holds at least one particle, then `wakeAt x η` is active at `x`. -/
theorem isActive_wakeAt_of_particleCount_pos {x : V} {η : V → ARWState}
    (hx : 0 < (η x).particleCount) : (wakeAt x η x).IsActive := by
  cases hs : η x with
  | zero => rw [hs] at hx; simp at hx
  | sleepy => simp [hs]
  | active n => simp [hs]

/-- Waking two sites commutes. -/
theorem wakeAt_comm (x y : V) (η : V → ARWState) :
    wakeAt y (wakeAt x η) = wakeAt x (wakeAt y η) := by
  ext z
  by_cases hxy : x = y
  · subst y; rfl
  · by_cases hzx : z = x
    · subst z; simp [wakeAt_apply, hxy]
    · by_cases hzy : z = y
      · subst z; simp [wakeAt_apply, Ne.symm hxy]
      · simp [hzx, hzy]

private theorem addActive_wakeAt_val (s : ARWState) :
    (if s = .sleepy then ARWState.active 0 else s).addActive = s.addActive := by
  cases s <;> rfl

/-- Waking site `y` commutes with executing any instruction at a distinct site `x ≠ y`. -/
theorem wakeAt_applyInstr_comm {x y : V} (hne : x ≠ y) (ι : ARWInstr V) (η : V → ARWState) :
    wakeAt y (applyInstr x ι η) = applyInstr x ι (wakeAt y η) := by
  cases ι with
  | sleep =>
    ext z
    by_cases hzy : z = y
    · subst z
      simp [applyInstr_sleep, wakeAt_apply, sleepTrans_apply_of_ne hne.symm]
    · rw [wakeAt_apply_of_ne hzy, applyInstr_sleep, applyInstr_sleep]
      by_cases hzx : z = x
      · subst z; simp [sleepTrans_apply, wakeAt_apply_of_ne hne]
      · simp [sleepTrans_apply_of_ne hzx, wakeAt_apply_of_ne hzy]
  | move w =>
    ext z
    by_cases hwy : w = y
    · subst w
      by_cases hzy : z = y
      · subst z
        rw [applyInstr_move, applyInstr_move, moveTrans_apply_target hne, wakeAt_apply,
          moveTrans_apply_target hne]
        have hact : ((η y).addActive).IsActive := ARWState.addActive_isActive _
        have hns : (η y).addActive ≠ .sleepy := fun hs ↦ by
          rw [hs] at hact; exact ARWState.not_isActive_sleepy hact
        rw [ite_eq_right_iff.mpr (fun h ↦ (hns h.2).elim), wakeAt_apply]
        simpa using (addActive_wakeAt_val (η y)).symm
      · rw [wakeAt_apply_of_ne hzy, applyInstr_move, applyInstr_move]
        simp only [moveTrans_apply, hzy, ↓reduceIte, wakeAt_apply_of_ne hne,
          wakeAt_apply_of_ne hzy]
    · by_cases hzy : z = y
      · subst z
        rw [applyInstr_move, applyInstr_move, moveTrans_apply_of_ne hne.symm (Ne.symm hwy),
          wakeAt_apply, moveTrans_apply_of_ne hne.symm (Ne.symm hwy), wakeAt_apply]
      · rw [wakeAt_apply_of_ne hzy, applyInstr_move, applyInstr_move]
        by_cases hzw : z = w
        · subst z
          simp only [moveTrans_apply, ↓reduceIte, wakeAt_apply_of_ne hne,
            wakeAt_apply_of_ne hwy]
        · simp only [moveTrans_apply, hzw, ↓reduceIte, wakeAt_apply_of_ne hne,
            wakeAt_apply_of_ne hzy]

/-- Waking an interior site `x ∈ Λ` commutes with `restrictConfig Λ`. -/
theorem wakeAt_restrictConfig_of_mem {Λ : Finset V} {x : V} (hx : x ∈ Λ) (η : V → ARWState) :
    wakeAt x (restrictConfig Λ η) = restrictConfig Λ (wakeAt x η) := by
  ext z
  by_cases hzx : z = x
  · subst z; simp [wakeAt_apply, restrictConfig_apply, hx]
  · simp [wakeAt_apply_of_ne hzx, restrictConfig_apply]

/-- Acceptable single-site transition: wake a sleeping particle at `x`, then apply `ι`. -/
def applyAcceptableInstr (x : V) (ι : ARWInstr V) (η : V → ARWState) : V → ARWState :=
  applyInstr x ι (wakeAt x η)

/-- Definitional expansion of `applyAcceptableInstr`. -/
theorem applyAcceptableInstr_def (x : V) (ι : ARWInstr V) (η : V → ARWState) :
    applyAcceptableInstr x ι η = applyInstr x ι (wakeAt x η) := by
  unfold applyAcceptableInstr; rfl

/-- On an active site, `applyAcceptableInstr` agrees with `applyInstr`. -/
@[simp] theorem applyAcceptableInstr_of_isActive {x : V} {η : V → ARWState} (hx : (η x).IsActive)
    (ι : ARWInstr V) : applyAcceptableInstr x ι η = applyInstr x ι η := by
  rw [applyAcceptableInstr_def, wakeAt_of_isActive hx]

/-- Applying a sleep instruction acceptably to a sleeping site leaves the configuration fixed. -/
@[simp] theorem applyAcceptableInstr_sleep_of_sleepy {x : V} {η : V → ARWState}
    (hx : η x = .sleepy) : applyAcceptableInstr x .sleep η = η := by
  ext z
  rw [applyAcceptableInstr_def, applyInstr_sleep, sleepTrans_apply]
  by_cases hzx : z = x
  · subst z; simp [hx]
  · simp [hzx]

/-- Applying a move instruction acceptably to a sleeping site wakes and moves it to `y`. -/
theorem applyAcceptableInstr_move_of_sleepy {x y : V} {η : V → ARWState} (hx : η x = .sleepy) :
    applyAcceptableInstr x (.move y) η =
      if y = x then Function.update η x (.active 0)
      else Function.update (Function.update η x .zero) y (η y).addActive := by
  rw [applyAcceptableInstr_def, applyInstr_move]
  by_cases hyx : y = x
  · subst y
    rw [ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]
    rw [moveTrans_self_of_isActive (by rw [wakeAt_apply_self_of_sleepy hx]; exact rfl)]
    ext z; by_cases hzx : z = x
    · subst z; simp [wakeAt_apply_self_of_sleepy hx]
    · simp [hzx]
  · rw [ite_eq_right_iff.mpr (fun h ↦ (hyx h).elim)]
    have hxy : x ≠ y := Ne.symm hyx
    ext z
    by_cases hzy : z = y
    · subst z; simp [moveTrans_apply_target hxy, wakeAt_apply_of_ne hyx]
    · by_cases hzx : z = x
      · subst z
        simp [moveTrans_apply_self hxy, wakeAt_apply_self_of_sleepy hx,
          Function.update_of_ne hxy]
      · simp [moveTrans_apply_of_ne hzx hzy, wakeAt_apply_of_ne hzx,
          Function.update_of_ne hzy, Function.update_of_ne hzx]

/-- Applying a non-loop move acceptably to a sleeping site vacates `x` and adds to `y`. -/
theorem applyAcceptableInstr_move_of_sleepy_of_ne {x y : V} (hne : x ≠ y) {η : V → ARWState}
    (hx : η x = .sleepy) :
    applyAcceptableInstr x (.move y) η =
      Function.update (Function.update η x .zero) y (η y).addActive := by
  rw [applyAcceptableInstr_move_of_sleepy hx, ite_eq_right_iff.mpr (fun h ↦ (hne h.symm).elim)]

/-- Applying a self-loop move acceptably to a sleeping site wakes it to `active 0`. -/
@[simp] theorem applyAcceptableInstr_move_self_of_sleepy {x : V} {η : V → ARWState}
    (hx : η x = .sleepy) :
    applyAcceptableInstr x (.move x) η = Function.update η x (.active 0) := by
  rw [applyAcceptableInstr_move_of_sleepy hx, ite_eq_left_iff.mpr (fun h ↦ (h rfl).elim)]

/-- An acceptable sleep transition preserves `particleCount` at every site. -/
@[simp] theorem particleCount_applyAcceptableInstr_sleep (x z : V) (η : V → ARWState) :
    (applyAcceptableInstr x .sleep η z).particleCount = (η z).particleCount := by
  rw [applyAcceptableInstr_def, applyInstr_sleep, particleCount_sleepTrans, particleCount_wakeAt]

/-- Firing any instruction acceptably at `x ≠ z` preserves activity at site `z`. -/
theorem isActive_applyAcceptableInstr_of_ne {x z : V} (hne : x ≠ z) {ι : ARWInstr V}
    {η : V → ARWState} (hz : (η z).IsActive) : (applyAcceptableInstr x ι η z).IsActive := by
  rw [applyAcceptableInstr_def]
  exact isActive_applyInstr_of_ne hne (by simpa [wakeAt_apply_of_ne hne.symm] using hz)

/-- Firing any instruction acceptably at `x ≠ z` preserves `0 < particleCount` at site `z`. -/
theorem particleCount_pos_applyAcceptableInstr_of_ne {x z : V} (hne : x ≠ z) {ι : ARWInstr V}
    {η : V → ARWState} (hz : 0 < (η z).particleCount) :
    0 < (applyAcceptableInstr x ι η z).particleCount := by
  cases ι with
  | sleep => simpa using hz
  | move y =>
    rw [applyAcceptableInstr_def, applyInstr_move]
    by_cases hzy : z = y
    · subst y
      rw [moveTrans_apply_target hne, ARWState.particleCount_addActive]
      exact Nat.succ_pos _
    · rw [moveTrans_apply_of_ne hne.symm hzy, particleCount_wakeAt]
      exact hz

/-- Monotonicity of `applyAcceptableInstr` whenever `η₁ ≤ η₂` and `η₁` has a particle at `x`. -/
theorem applyAcceptableInstr_mono {x : V} (ι : ARWInstr V) {η₁ η₂ : V → ARWState}
    (hle : η₁ ≤ η₂) (hx : 0 < (η₁ x).particleCount) :
    applyAcceptableInstr x ι η₁ ≤ applyAcceptableInstr x ι η₂ :=
  applyInstr_mono ι (wakeAt_mono x hle) (isActive_wakeAt_of_particleCount_pos hx)

/-- Monotonicity comparing a legal transition on `η₁` against an acceptable one on `η₂ ≥ η₁`. -/
theorem applyInstr_le_applyAcceptableInstr_of_le {x : V} (ι : ARWInstr V) {η₁ η₂ : V → ARWState}
    (hle : η₁ ≤ η₂) (hx : (η₁ x).IsActive) :
    applyInstr x ι η₁ ≤ applyAcceptableInstr x ι η₂ := by
  rw [← applyAcceptableInstr_of_isActive hx ι]
  exact applyAcceptableInstr_mono ι hle (particleCount_pos_of_isActive hx)

/-- Exact local commutation for acceptable transitions at distinct occupied sites. -/
theorem applyAcceptableInstr_comm {x y : V} (hne : x ≠ y) (ι₁ ι₂ : ARWInstr V)
    {η : V → ARWState} (hx : 0 < (η x).particleCount) (hy : 0 < (η y).particleCount) :
    applyAcceptableInstr y ι₂ (applyAcceptableInstr x ι₁ η) =
      applyAcceptableInstr x ι₁ (applyAcceptableInstr y ι₂ η) := by
  rw [applyAcceptableInstr_def, applyAcceptableInstr_def, applyAcceptableInstr_def,
    applyAcceptableInstr_def, wakeAt_applyInstr_comm hne, wakeAt_applyInstr_comm hne.symm]
  have hx' : (wakeAt y (wakeAt x η) x).IsActive := by
    rw [wakeAt_apply_of_ne hne]; exact isActive_wakeAt_of_particleCount_pos hx
  have hy' : (wakeAt y (wakeAt x η) y).IsActive := by
    refine isActive_wakeAt_of_particleCount_pos ?_
    rw [particleCount_wakeAt]; exact hy
  rw [applyInstr_comm_of_ne hne ι₁ ι₂ hx' hy', wakeAt_comm]

/-- Exact local commutation between a legal transition at `x` and an acceptable one at `y ≠ x`. -/
theorem applyInstr_applyAcceptableInstr_comm {x y : V} (hne : x ≠ y) (ι₁ ι₂ : ARWInstr V)
    {η : V → ARWState} (hx : (η x).IsActive) (hy : 0 < (η y).particleCount) :
    applyAcceptableInstr y ι₂ (applyInstr x ι₁ η) =
      applyInstr x ι₁ (applyAcceptableInstr y ι₂ η) := by
  rw [← applyAcceptableInstr_of_isActive hx ι₁,
    ← applyAcceptableInstr_of_isActive (isActive_applyAcceptableInstr_of_ne hne.symm hx) ι₁]
  exact applyAcceptableInstr_comm hne ι₁ ι₂ (particleCount_pos_of_isActive hx) hy

/-- Applying an acceptable instruction at `x ∈ Λ` followed by killing outside `Λ` does not depend
on values outside `Λ`. -/
theorem restrictConfig_applyAcceptableInstr_restrictConfig {Λ : Finset V} {x : V} (hx : x ∈ Λ)
    (ι : ARWInstr V) (η : V → ARWState) :
    restrictConfig Λ (applyAcceptableInstr x ι (restrictConfig Λ η)) =
      restrictConfig Λ (applyAcceptableInstr x ι η) := by
  rw [applyAcceptableInstr_def, applyAcceptableInstr_def, wakeAt_restrictConfig_of_mem hx,
    restrictConfig_applyInstr_restrictConfig hx]

/-- Killed acceptable transitions on `Λ` commute at distinct occupied interior sites. -/
theorem restrictConfig_applyAcceptableInstr_comm_of_mem {Λ : Finset V} {x y : V} (hxΛ : x ∈ Λ)
    (hyΛ : y ∈ Λ) (hne : x ≠ y) (ι₁ ι₂ : ARWInstr V) {η : V → ARWState}
    (hx : 0 < (η x).particleCount) (hy : 0 < (η y).particleCount) :
    restrictConfig Λ (applyAcceptableInstr y ι₂
        (restrictConfig Λ (applyAcceptableInstr x ι₁ η))) =
      restrictConfig Λ (applyAcceptableInstr x ι₁
        (restrictConfig Λ (applyAcceptableInstr y ι₂ η))) := by
  rw [restrictConfig_applyAcceptableInstr_restrictConfig hyΛ,
    restrictConfig_applyAcceptableInstr_restrictConfig hxΛ,
    applyAcceptableInstr_comm hne ι₁ ι₂ hx hy]

end AcceptableStep

/-! ### Finite-volume acceptable toppling along words -/

section AcceptableToppling

variable {V : Type*} [DecidableEq V]

/-- Killed finite-volume acceptable toppling from stack offsets `u₀` (right-to-left execution). -/
def toppleAcceptableOnFrom (Λ : Finset V) (ω : ARWStack V) (u₀ : V → ℕ)
    (η₀ : V → ARWState) : List V → V → ARWState
  | [] => restrictConfig Λ η₀
  | x :: α => restrictConfig Λ (applyAcceptableInstr x
      (flatInstr (ω.move x) (ω.sleep x) (u₀ x + wordOdom α x))
      (toppleAcceptableOnFrom Λ ω u₀ η₀ α))

/-- Acceptability predicate for `toppleAcceptableOnFrom`: each fired site lies in `Λ` and holds
at least one particle. -/
def IsAcceptableSeqFrom (Λ : Finset V) (ω : ARWStack V) (u₀ : V → ℕ)
    (η₀ : V → ARWState) : List V → Prop
  | [] => True
  | x :: α => IsAcceptableSeqFrom Λ ω u₀ η₀ α ∧ x ∈ Λ ∧
      0 < (toppleAcceptableOnFrom Λ ω u₀ η₀ α x).particleCount

/-- Killed finite-volume acceptable toppling starting from zero stack offsets. -/
def toppleAcceptableOn (Λ : Finset V) (ω : ARWStack V) (η₀ : V → ARWState) :
    List V → V → ARWState
  | [] => restrictConfig Λ η₀
  | x :: α => restrictConfig Λ (applyAcceptableInstr x
      (flatInstr (ω.move x) (ω.sleep x) (wordOdom α x))
      (toppleAcceptableOn Λ ω η₀ α))

/-- A word `α` is acceptable on `Λ` from `(ω, η₀)` if each fired site lies in `Λ` and holds at
least one particle. -/
def IsAcceptableSeq (Λ : Finset V) (ω : ARWStack V) (η₀ : V → ARWState) : List V → Prop
  | [] => True
  | x :: α => IsAcceptableSeq Λ ω η₀ α ∧ x ∈ Λ ∧
      0 < (toppleAcceptableOn Λ ω η₀ α x).particleCount

/-- A firing word `α` is acceptable-stabilizing on `Λ` if it is acceptable and leaves no active
site in `Λ`. -/
def IsAcceptableStabilizingSeq (Λ : Finset V) (ω : ARWStack V) (η₀ : V → ARWState)
    (α : List V) : Prop :=
  IsAcceptableSeq Λ ω η₀ α ∧ IsStableOn Λ (toppleAcceptableOn Λ ω η₀ α)

section WordAPI

variable (Λ : Finset V) (ω : ARWStack V) (u₀ : V → ℕ) (η₀ : V → ARWState)

/-- Base case of `toppleAcceptableOnFrom` on the empty word. -/
@[simp] theorem toppleAcceptableOnFrom_nil :
    toppleAcceptableOnFrom Λ ω u₀ η₀ [] = restrictConfig Λ η₀ := by
  unfold toppleAcceptableOnFrom; rfl

/-- Recursive step of `toppleAcceptableOnFrom` on `x :: α`. -/
@[simp] theorem toppleAcceptableOnFrom_cons (x : V) (α : List V) :
    toppleAcceptableOnFrom Λ ω u₀ η₀ (x :: α) = restrictConfig Λ (applyAcceptableInstr x
      (flatInstr (ω.move x) (ω.sleep x) (u₀ x + wordOdom α x))
      (toppleAcceptableOnFrom Λ ω u₀ η₀ α)) := by
  conv_lhs => unfold toppleAcceptableOnFrom

/-- `toppleAcceptableOnFrom` vanishes outside `Λ`. -/
@[simp] theorem toppleAcceptableOnFrom_apply_of_notMem (α : List V) {z : V} (hz : z ∉ Λ) :
    toppleAcceptableOnFrom Λ ω u₀ η₀ α z = .zero := by
  cases α <;> simp [restrictConfig_apply, hz]

/-- `toppleAcceptableOnFrom` is already supported on `Λ`. -/
@[simp] theorem restrictConfig_toppleAcceptableOnFrom (α : List V) :
    restrictConfig Λ (toppleAcceptableOnFrom Λ ω u₀ η₀ α) =
      toppleAcceptableOnFrom Λ ω u₀ η₀ α := by
  ext z
  by_cases hz : z ∈ Λ <;> simp [restrictConfig_apply, hz]

/-- Restricting the initial configuration to `Λ` does not affect `toppleAcceptableOnFrom`. -/
@[simp] theorem toppleAcceptableOnFrom_restrictConfig : ∀ α : List V,
    toppleAcceptableOnFrom Λ ω u₀ (restrictConfig Λ η₀) α =
      toppleAcceptableOnFrom Λ ω u₀ η₀ α
  | [] => by ext z; by_cases hz : z ∈ Λ <;> simp [restrictConfig_apply, hz]
  | _ :: α => by simp [toppleAcceptableOnFrom_restrictConfig α]

/-- Empty word is always acceptable for `IsAcceptableSeqFrom`. -/
@[simp] theorem isAcceptableSeqFrom_nil : IsAcceptableSeqFrom Λ ω u₀ η₀ [] := trivial

/-- Acceptability characterization of `x :: α` for `IsAcceptableSeqFrom`. -/
@[simp] theorem isAcceptableSeqFrom_cons (x : V) (α : List V) :
    IsAcceptableSeqFrom Λ ω u₀ η₀ (x :: α) ↔
      IsAcceptableSeqFrom Λ ω u₀ η₀ α ∧ x ∈ Λ ∧
        0 < (toppleAcceptableOnFrom Λ ω u₀ η₀ α x).particleCount := Iff.rfl

/-- Restricting the initial configuration to `Λ` does not affect `IsAcceptableSeqFrom`. -/
@[simp] theorem isAcceptableSeqFrom_restrictConfig (α : List V) :
    IsAcceptableSeqFrom Λ ω u₀ (restrictConfig Λ η₀) α ↔
      IsAcceptableSeqFrom Λ ω u₀ η₀ α := by
  induction α with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Composition law for `toppleAcceptableOnFrom`: executing `α` first and then `β`. -/
theorem toppleAcceptableOnFrom_append : ∀ β α : List V,
    toppleAcceptableOnFrom Λ ω u₀ η₀ (β ++ α) =
      toppleAcceptableOnFrom Λ ω (fun x ↦ u₀ x + wordOdom α x)
        (toppleAcceptableOnFrom Λ ω u₀ η₀ α) β
  | [], α => (restrictConfig_toppleAcceptableOnFrom Λ ω u₀ η₀ α).symm
  | y :: β, α => by
    simp only [List.cons_append, toppleAcceptableOnFrom_cons,
      toppleAcceptableOnFrom_append β α, wordOdom_append, Nat.add_comm (wordOdom β y),
      ← Nat.add_assoc]

/-- Composition law for `IsAcceptableSeqFrom` across word concatenation. -/
theorem isAcceptableSeqFrom_append (β α : List V) :
    IsAcceptableSeqFrom Λ ω u₀ η₀ (β ++ α) ↔
      IsAcceptableSeqFrom Λ ω u₀ η₀ α ∧
        IsAcceptableSeqFrom Λ ω (fun x ↦ u₀ x + wordOdom α x)
          (toppleAcceptableOnFrom Λ ω u₀ η₀ α) β := by
  induction β with
  | nil => simp
  | cons _ _ ih => simp [ih, toppleAcceptableOnFrom_append]; tauto

/-- Base case of `toppleAcceptableOn` on the empty word. -/
@[simp] theorem toppleAcceptableOn_nil :
    toppleAcceptableOn Λ ω η₀ [] = restrictConfig Λ η₀ := by
  unfold toppleAcceptableOn; rfl

/-- Recursive step of `toppleAcceptableOn` on `x :: α`. -/
@[simp] theorem toppleAcceptableOn_cons (x : V) (α : List V) :
    toppleAcceptableOn Λ ω η₀ (x :: α) = restrictConfig Λ (applyAcceptableInstr x
      (flatInstr (ω.move x) (ω.sleep x) (wordOdom α x))
      (toppleAcceptableOn Λ ω η₀ α)) := by
  conv_lhs => unfold toppleAcceptableOn

/-- `toppleAcceptableOnFrom` with zero offsets equals `toppleAcceptableOn`. -/
@[simp] theorem toppleAcceptableOnFrom_zero (α : List V) :
    toppleAcceptableOnFrom Λ ω 0 η₀ α = toppleAcceptableOn Λ ω η₀ α := by
  induction α with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- `toppleAcceptableOn` vanishes outside `Λ`. -/
@[simp] theorem toppleAcceptableOn_apply_of_notMem (α : List V) {z : V} (hz : z ∉ Λ) :
    toppleAcceptableOn Λ ω η₀ α z = .zero :=
  toppleAcceptableOnFrom_zero Λ ω η₀ α ▸
    toppleAcceptableOnFrom_apply_of_notMem Λ ω 0 η₀ α hz

/-- `toppleAcceptableOn` is already supported on `Λ`. -/
@[simp] theorem restrictConfig_toppleAcceptableOn (α : List V) :
    restrictConfig Λ (toppleAcceptableOn Λ ω η₀ α) = toppleAcceptableOn Λ ω η₀ α :=
  toppleAcceptableOnFrom_zero Λ ω η₀ α ▸
    restrictConfig_toppleAcceptableOnFrom Λ ω 0 η₀ α

/-- Restricting the initial configuration to `Λ` does not affect `toppleAcceptableOn`. -/
@[simp] theorem toppleAcceptableOn_restrictConfig (α : List V) :
    toppleAcceptableOn Λ ω (restrictConfig Λ η₀) α = toppleAcceptableOn Λ ω η₀ α := by
  simp only [← toppleAcceptableOnFrom_zero, toppleAcceptableOnFrom_restrictConfig]

/-- The empty word is acceptable. -/
@[simp] theorem isAcceptableSeq_nil : IsAcceptableSeq Λ ω η₀ [] := trivial

/-- Acceptability characterization of `x :: α`. -/
@[simp] theorem isAcceptableSeq_cons (x : V) (α : List V) :
    IsAcceptableSeq Λ ω η₀ (x :: α) ↔
      IsAcceptableSeq Λ ω η₀ α ∧ x ∈ Λ ∧
        0 < (toppleAcceptableOn Λ ω η₀ α x).particleCount := Iff.rfl

/-- `IsAcceptableSeqFrom` with zero offsets is equivalent to `IsAcceptableSeq`. -/
@[simp] theorem isAcceptableSeqFrom_zero (α : List V) :
    IsAcceptableSeqFrom Λ ω 0 η₀ α ↔ IsAcceptableSeq Λ ω η₀ α := by
  induction α with
  | nil => simp
  | cons _ _ ih => simp [ih]

/-- Restricting the initial configuration to `Λ` does not affect `IsAcceptableSeq`. -/
@[simp] theorem isAcceptableSeq_restrictConfig (α : List V) :
    IsAcceptableSeq Λ ω (restrictConfig Λ η₀) α ↔ IsAcceptableSeq Λ ω η₀ α := by
  simp only [← isAcceptableSeqFrom_zero, isAcceptableSeqFrom_restrictConfig]

/-- Composition law for `toppleAcceptableOn`: executing `α` first and then `β`. -/
theorem toppleAcceptableOn_append (β α : List V) :
    toppleAcceptableOn Λ ω η₀ (β ++ α) =
      toppleAcceptableOnFrom Λ ω (wordOdom α) (toppleAcceptableOn Λ ω η₀ α) β := by
  rw [← toppleAcceptableOnFrom_zero, toppleAcceptableOnFrom_append]
  simp only [Pi.zero_apply, zero_add, toppleAcceptableOnFrom_zero]

/-- Composition law for `IsAcceptableSeq` across word concatenation. -/
theorem isAcceptableSeq_append (β α : List V) :
    IsAcceptableSeq Λ ω η₀ (β ++ α) ↔
      IsAcceptableSeq Λ ω η₀ α ∧
        IsAcceptableSeqFrom Λ ω (wordOdom α) (toppleAcceptableOn Λ ω η₀ α) β := by
  rw [← isAcceptableSeqFrom_zero, isAcceptableSeqFrom_append]
  simp only [Pi.zero_apply, zero_add, toppleAcceptableOnFrom_zero, isAcceptableSeqFrom_zero]

/-- Definitional characterization of `IsAcceptableStabilizingSeq`. -/
theorem isAcceptableStabilizingSeq_iff (α : List V) :
    IsAcceptableStabilizingSeq Λ ω η₀ α ↔
      IsAcceptableSeq Λ ω η₀ α ∧ IsStableOn Λ (toppleAcceptableOn Λ ω η₀ α) := Iff.rfl

end WordAPI

section LegalToAcceptable

variable {Λ : Finset V} {ω : ARWStack V} {u₀ : V → ℕ} {η₀ : V → ARWState}

/-- Every site occurring in an acceptable sequence from offset `u₀` belongs to `Λ`. -/
theorem mem_of_isAcceptableSeqFrom :
    ∀ {α : List V}, IsAcceptableSeqFrom Λ ω u₀ η₀ α → ∀ {x : V}, x ∈ α → x ∈ Λ
  | [], _, _, hx => nomatch hx
  | _ :: _, hα, _, hx => (List.mem_cons.mp hx).elim (· ▸ hα.2.1) (mem_of_isAcceptableSeqFrom hα.1)

/-- Every site occurring in an acceptable sequence belongs to `Λ`. -/
theorem mem_of_isAcceptableSeq {α : List V} (hα : IsAcceptableSeq Λ ω η₀ α) {x : V} (hx : x ∈ α) :
    x ∈ Λ :=
  mem_of_isAcceptableSeqFrom ((isAcceptableSeqFrom_zero Λ ω η₀ α).mpr hα) hx

/-- Outside `Λ`, every acceptable sequence has zero odometer. -/
theorem wordOdom_eq_zero_of_notMem_of_isAcceptableSeq {α : List V}
    (hα : IsAcceptableSeq Λ ω η₀ α) {x : V} (hx : x ∉ Λ) : wordOdom α x = 0 :=
  (wordOdom_eq_zero_iff α x).mpr fun hmem ↦ hx (mem_of_isAcceptableSeq hα hmem)

/-- On any legal sequence from offset `u₀`, acceptable toppling agrees with legal toppling. -/
theorem toppleAcceptableOnFrom_eq_toppleOnFrom_of_isLegalSeqFrom :
    ∀ {α : List V}, IsLegalSeqFrom Λ ω u₀ η₀ α →
      toppleAcceptableOnFrom Λ ω u₀ η₀ α = toppleOnFrom Λ ω u₀ η₀ α
  | [], _ => rfl
  | x :: α, hα => by
    have ih := toppleAcceptableOnFrom_eq_toppleOnFrom_of_isLegalSeqFrom hα.1
    rw [toppleAcceptableOnFrom_cons, toppleOnFrom_cons, ih,
      applyAcceptableInstr_of_isActive hα.2.2]

/-- Every legal sequence from offset `u₀` is acceptable. -/
theorem IsLegalSeqFrom.isAcceptableSeqFrom :
    ∀ {α : List V}, IsLegalSeqFrom Λ ω u₀ η₀ α → IsAcceptableSeqFrom Λ ω u₀ η₀ α
  | [], _ => trivial
  | _ :: _, hα =>
    ⟨IsLegalSeqFrom.isAcceptableSeqFrom hα.1, hα.2.1, by
      rw [toppleAcceptableOnFrom_eq_toppleOnFrom_of_isLegalSeqFrom hα.1]
      exact particleCount_pos_of_isActive hα.2.2⟩

/-- On any legal sequence, acceptable toppling agrees with legal toppling. -/
theorem toppleAcceptableOn_eq_toppleOn_of_isLegalSeq {α : List V}
    (hα : IsLegalSeq Λ ω η₀ α) :
    toppleAcceptableOn Λ ω η₀ α = toppleOn Λ ω η₀ α := by
  simpa only [toppleAcceptableOnFrom_zero, toppleOnFrom_zero] using
    toppleAcceptableOnFrom_eq_toppleOnFrom_of_isLegalSeqFrom
      ((isLegalSeqFrom_zero Λ ω η₀ α).mpr hα)

/-- Every legal sequence is acceptable. -/
theorem IsLegalSeq.isAcceptableSeq {α : List V} (hα : IsLegalSeq Λ ω η₀ α) :
    IsAcceptableSeq Λ ω η₀ α :=
  (isAcceptableSeqFrom_zero Λ ω η₀ α).mp
    (IsLegalSeqFrom.isAcceptableSeqFrom ((isLegalSeqFrom_zero Λ ω η₀ α).mpr hα))

/-- Every legal stabilizing sequence is acceptable-stabilizing. -/
theorem IsStabilizingSeq.isAcceptableStabilizingSeq {α : List V}
    (hα : IsStabilizingSeq Λ ω η₀ α) : IsAcceptableStabilizingSeq Λ ω η₀ α :=
  ⟨IsLegalSeq.isAcceptableSeq hα.1, by
    rw [toppleAcceptableOn_eq_toppleOn_of_isLegalSeq hα.1]; exact hα.2⟩

end LegalToAcceptable

/-! ### Complete-block execution and shift-stack compatibility -/

section BlockAndShift

private theorem wordOdom_replicate_self (r : ℕ) (x : V) :
    wordOdom (List.replicate r x) x = r := by
  induction r with
  | zero => simp
  | succ r ih => simp [List.replicate_succ, ih]

/-- A complete move block at `x` has zero odometer at every site `z ≠ x`. -/
theorem wordOdom_replicate_block_of_ne (ω : ARWStack V) {x z : V} (k : ℕ) (hne : z ≠ x) :
    wordOdom (List.replicate (ω.sleep x k + 1) x) z = 0 := by
  have h : ∀ r : ℕ, wordOdom (List.replicate r x) z = 0 := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => simp [List.replicate_succ, Ne.symm hne, ih]
  exact h (ω.sleep x k + 1)

private theorem wakeAt_applyAcceptableInstr_sleep (x : V) (η : V → ARWState) :
    wakeAt x (applyAcceptableInstr x .sleep η) = wakeAt x η := by
  ext z
  by_cases hzx : z = x
  · subst z
    rw [applyAcceptableInstr_def, applyInstr_sleep]
    cases hs : η x with
    | zero =>
      simp [wakeAt_apply, hs, sleepTrans_apply]
    | sleepy =>
      simp [hs, sleepTrans_apply]
    | active n =>
      cases n with
      | zero => simp [wakeAt_apply, hs, sleepTrans_apply]
      | succ m => simp [wakeAt_apply, hs, sleepTrans_apply]
  · simp [applyAcceptableInstr_def, applyInstr_sleep, sleepTrans_apply_of_ne hzx,
      wakeAt_apply_of_ne hzx]

private theorem sleep_prefix_replicate {Λ : Finset V} {ω : ARWStack V} {u₀ : V → ℕ}
    {η₀ : V → ARWState} {x : V} {k : ℕ} (hxΛ : x ∈ Λ) (hxpos : 0 < (η₀ x).particleCount)
    (hu : u₀ x = blockStart (ω.sleep x) k) :
    ∀ r ≤ ω.sleep x k,
      IsAcceptableSeqFrom Λ ω u₀ η₀ (List.replicate r x) ∧
        wakeAt x (toppleAcceptableOnFrom Λ ω u₀ η₀ (List.replicate r x)) =
          wakeAt x (restrictConfig Λ η₀) ∧
        (toppleAcceptableOnFrom Λ ω u₀ η₀ (List.replicate r x) x).particleCount =
          (η₀ x).particleCount := by
  intro r
  induction r with
  | zero =>
    intro _
    exact ⟨trivial, rfl, by simp [restrictConfig_apply, hxΛ]⟩
  | succ r ih =>
    intro hr
    rcases ih (Nat.le_of_succ_le hr) with ⟨hacc, hwake, hcnt⟩
    have hfi : flatInstr (ω.move x) (ω.sleep x) (u₀ x + wordOdom (List.replicate r x) x) =
        .sleep := by
      rw [hu, wordOdom_replicate_self]
      exact flatInstr_blockStart_add_eq_sleep (ω.move x) (ω.sleep x) hr
    have hstep : toppleAcceptableOnFrom Λ ω u₀ η₀ (List.replicate (r + 1) x) =
        restrictConfig Λ (applyAcceptableInstr x .sleep
          (toppleAcceptableOnFrom Λ ω u₀ η₀ (List.replicate r x))) := by
      rw [List.replicate_succ, toppleAcceptableOnFrom_cons, hfi]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.replicate_succ, isAcceptableSeqFrom_cons]
      exact ⟨hacc, hxΛ, by rw [hcnt]; exact hxpos⟩
    · rw [hstep, wakeAt_restrictConfig_of_mem hxΛ, wakeAt_applyAcceptableInstr_sleep, hwake,
        wakeAt_restrictConfig_of_mem hxΛ]
      ext z; by_cases hz : z ∈ Λ <;> simp [restrictConfig_apply, hz]
    · rw [hstep, restrictConfig_apply, ite_eq_left_iff.mpr (fun h ↦ (h hxΛ).elim),
        particleCount_applyAcceptableInstr_sleep, hcnt]

/-- Executing a complete move block (`ω.sleep x k` sleeps followed by one move) at an occupied
site `x ∈ Λ` starting at `blockStart (ω.sleep x) k` is an acceptable sequence. -/
theorem isAcceptableSeqFrom_replicate_block {Λ : Finset V} {ω : ARWStack V} {u₀ : V → ℕ}
    {η₀ : V → ARWState} {x : V} {k : ℕ} (hxΛ : x ∈ Λ) (hxpos : 0 < (η₀ x).particleCount)
    (hu : u₀ x = blockStart (ω.sleep x) k) :
    IsAcceptableSeqFrom Λ ω u₀ η₀ (List.replicate (ω.sleep x k + 1) x) := by
  rcases sleep_prefix_replicate hxΛ hxpos hu (ω.sleep x k) le_rfl with ⟨hacc, _, hcnt⟩
  rw [List.replicate_succ, isAcceptableSeqFrom_cons]
  exact ⟨hacc, hxΛ, by rw [hcnt]; exact hxpos⟩

/-- Executing a complete move block at `x ∈ Λ` starting at `blockStart (ω.sleep x) k` yields the
exact same configuration as applying the single move `.move (ω.move x k)` acceptably to `η₀`. -/
theorem toppleAcceptableOnFrom_replicate_block {Λ : Finset V} {ω : ARWStack V} {u₀ : V → ℕ}
    {η₀ : V → ARWState} {x : V} {k : ℕ} (hxΛ : x ∈ Λ) (hxpos : 0 < (η₀ x).particleCount)
    (hu : u₀ x = blockStart (ω.sleep x) k) :
    toppleAcceptableOnFrom Λ ω u₀ η₀ (List.replicate (ω.sleep x k + 1) x) =
      restrictConfig Λ (applyAcceptableInstr x (.move (ω.move x k)) η₀) := by
  rcases sleep_prefix_replicate hxΛ hxpos hu (ω.sleep x k) le_rfl with ⟨_, hwake, _⟩
  rw [List.replicate_succ, toppleAcceptableOnFrom_cons, hu, wordOdom_replicate_self,
    flatInstr_blockStart_add_eq_move, applyAcceptableInstr_def, hwake,
    wakeAt_restrictConfig_of_mem hxΛ, restrictConfig_applyInstr_restrictConfig hxΛ,
    applyAcceptableInstr_def]

/-- Executing a complete move block at `x ∈ Λ` preserves `particleCount` outside `{x, ω.move x k}`
within `Λ`. -/
theorem particleCount_toppleAcceptableOnFrom_replicate_block_of_ne {Λ : Finset V} {ω : ARWStack V}
    {u₀ : V → ℕ} {η₀ : V → ARWState} {x z : V} {k : ℕ} (hxΛ : x ∈ Λ)
    (hxpos : 0 < (η₀ x).particleCount) (hu : u₀ x = blockStart (ω.sleep x) k)
    (hzx : z ≠ x) (hzy : z ≠ ω.move x k) :
    (toppleAcceptableOnFrom Λ ω u₀ η₀ (List.replicate (ω.sleep x k + 1) x) z).particleCount =
      (restrictConfig Λ η₀ z).particleCount := by
  rw [toppleAcceptableOnFrom_replicate_block hxΛ hxpos hu, restrictConfig_apply,
    restrictConfig_apply]
  split_ifs
  · rw [applyAcceptableInstr_def, applyInstr_move, moveTrans_apply_of_ne hzx hzy,
      particleCount_wakeAt]
  · rfl

/-- Executing a non-loop complete move block at `x ∈ Λ` decreases `particleCount` at `x` by `1`. -/
theorem particleCount_toppleAcceptableOnFrom_replicate_block_self {Λ : Finset V} {ω : ARWStack V}
    {u₀ : V → ℕ} {η₀ : V → ARWState} {x : V} {k : ℕ} (hxΛ : x ∈ Λ)
    (hxpos : 0 < (η₀ x).particleCount) (hu : u₀ x = blockStart (ω.sleep x) k)
    (hne : x ≠ ω.move x k) :
    (toppleAcceptableOnFrom Λ ω u₀ η₀ (List.replicate (ω.sleep x k + 1) x) x).particleCount =
      (η₀ x).particleCount - 1 := by
  rw [toppleAcceptableOnFrom_replicate_block hxΛ hxpos hu, restrictConfig_apply,
    ite_eq_left_iff.mpr (fun h ↦ (h hxΛ).elim), applyAcceptableInstr_def, applyInstr_move,
    moveTrans_apply_self hne, ARWState.particleCount_subActive
      (isActive_wakeAt_of_particleCount_pos hxpos), particleCount_wakeAt]

/-- Executing a non-loop complete move block at `x ∈ Λ` with target `ω.move x k ∈ Λ` increases
`particleCount` at the target by `1`. -/
theorem particleCount_toppleAcceptableOnFrom_replicate_block_target {Λ : Finset V} {ω : ARWStack V}
    {u₀ : V → ℕ} {η₀ : V → ARWState} {x : V} {k : ℕ} (hxΛ : x ∈ Λ)
    (hyΛ : ω.move x k ∈ Λ) (hxpos : 0 < (η₀ x).particleCount)
    (hu : u₀ x = blockStart (ω.sleep x) k) (hne : x ≠ ω.move x k) :
    (toppleAcceptableOnFrom Λ ω u₀ η₀ (List.replicate (ω.sleep x k + 1) x)
        (ω.move x k)).particleCount =
      (η₀ (ω.move x k)).particleCount + 1 := by
  rw [toppleAcceptableOnFrom_replicate_block hxΛ hxpos hu, restrictConfig_apply,
    ite_eq_left_iff.mpr (fun h ↦ (h hyΛ).elim), applyAcceptableInstr_def, applyInstr_move,
    moveTrans_apply_target hne, ARWState.particleCount_addActive, particleCount_wakeAt]

/-- A complete move block at `x` advances the flat odometer at `x` from `blockStart (ω.sleep x) k`
to `blockStart (ω.sleep x) (k + 1)`. -/
theorem add_wordOdom_replicate_block_self (ω : ARWStack V) (x : V) (k : ℕ) :
    blockStart (ω.sleep x) k + wordOdom (List.replicate (ω.sleep x k + 1) x) x =
      blockStart (ω.sleep x) (k + 1) := by
  rw [wordOdom_replicate_self, blockStart_succ]

/-- Executing `β` acceptably from stack offset `blockStart (ω.sleep x) (m x)` equals executing
`β` acceptably on `shiftStack m ω`. -/
theorem toppleAcceptableOnFrom_blockStart_eq_shiftStack (Λ : Finset V) (ω : ARWStack V)
    (m : V → ℕ) (η : V → ARWState) :
    ∀ β : List V,
      toppleAcceptableOnFrom Λ ω (fun x ↦ blockStart (ω.sleep x) (m x)) η β =
        toppleAcceptableOn Λ (shiftStack m ω) η β
  | [] => rfl
  | _ :: β => by
    simp only [toppleAcceptableOnFrom_cons, toppleAcceptableOn_cons,
      toppleAcceptableOnFrom_blockStart_eq_shiftStack Λ ω m η β]
    rw [flatInstr_shift]; rfl

/-- Acceptability from offset `blockStart (ω.sleep x) (m x)` equals acceptability on
`shiftStack m ω`. -/
theorem isAcceptableSeqFrom_blockStart_iff_shiftStack (Λ : Finset V) (ω : ARWStack V)
    (m : V → ℕ) (η : V → ARWState) (β : List V) :
    IsAcceptableSeqFrom Λ ω (fun x ↦ blockStart (ω.sleep x) (m x)) η β ↔
      IsAcceptableSeq Λ (shiftStack m ω) η β := by
  induction β with
  | nil => simp
  | cons _ _ ih => simp [ih, toppleAcceptableOnFrom_blockStart_eq_shiftStack]

end BlockAndShift

/-! ### Diaconis-Fulton acceptable least-action principle -/

section AcceptableLeastAction

variable {Λ Λ₁ Λ₂ : Finset V} {u₀ : V → ℕ} {η₀ η₁ η₂ : V → ARWState}

private theorem isActive_toppleAcceptableOnFrom_of_notMem {ω : ARWStack V} {x : V} (hxΛ : x ∈ Λ)
    (hxact : (restrictConfig Λ η₀ x).IsActive) : ∀ {β : List V}, x ∉ β →
    (toppleAcceptableOnFrom Λ ω u₀ η₀ β x).IsActive
  | [], _ => by simpa using hxact
  | y :: β, hxβ => by
    rw [toppleAcceptableOnFrom_cons, restrictConfig_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h hxΛ).elim)]
    exact isActive_applyAcceptableInstr_of_ne
      (fun (h : y = x) ↦ hxβ (h ▸ List.mem_cons_self))
      (isActive_toppleAcceptableOnFrom_of_notMem hxΛ hxact fun h ↦ hxβ (List.mem_cons_of_mem y h))

private theorem particleCount_pos_toppleAcceptableOnFrom_of_notMem {ω : ARWStack V} {x : V}
    (hxΛ : x ∈ Λ) (hxpos : 0 < (restrictConfig Λ η₀ x).particleCount) : ∀ {β : List V}, x ∉ β →
    0 < (toppleAcceptableOnFrom Λ ω u₀ η₀ β x).particleCount
  | [], _ => by simpa using hxpos
  | y :: β, hxβ => by
    rw [toppleAcceptableOnFrom_cons, restrictConfig_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h hxΛ).elim)]
    exact particleCount_pos_applyAcceptableInstr_of_ne
      (fun (h : y = x) ↦ hxβ (h ▸ List.mem_cons_self))
      (particleCount_pos_toppleAcceptableOnFrom_of_notMem hxΛ hxpos
        fun h ↦ hxβ (List.mem_cons_of_mem y h))

private theorem toppleAcceptableOnFrom_cons_comm_right {ω : ARWStack V} {x : V} (hxΛ : x ∈ Λ)
    (hxpos : 0 < (restrictConfig Λ η₀ x).particleCount) {β : List V} (hxβ : x ∉ β)
    (hβ : IsAcceptableSeqFrom Λ ω u₀ η₀ β) :
    toppleAcceptableOnFrom Λ ω u₀ η₀ (x :: β) =
        toppleAcceptableOnFrom Λ ω u₀ η₀ (β ++ [x]) ∧
      IsAcceptableSeqFrom Λ ω u₀ η₀ (β ++ [x]) := by
  induction β with
  | nil => exact ⟨rfl, ⟨trivial, hxΛ, hxpos⟩⟩
  | cons y γ ih =>
    rcases hβ with ⟨hγ, hyΛ, hypos⟩
    have hxy : y ≠ x := fun h ↦ hxβ (h ▸ List.mem_cons_self)
    have hxγ : x ∉ γ := fun h ↦ hxβ (List.mem_cons_of_mem y h)
    rcases ih hxγ hγ with ⟨heqγ, haccγ⟩
    have hcomm : toppleAcceptableOnFrom Λ ω u₀ η₀ (x :: y :: γ) =
        restrictConfig Λ (applyAcceptableInstr y
          (flatInstr (ω.move y) (ω.sleep y) (u₀ y + wordOdom γ y))
          (toppleAcceptableOnFrom Λ ω u₀ η₀ (x :: γ))) := by
      simp only [toppleAcceptableOnFrom_cons, (wordOdom_eq_zero_iff (y :: γ) x).mpr hxβ,
        (wordOdom_eq_zero_iff γ x).mpr hxγ, add_zero]
      exact restrictConfig_applyAcceptableInstr_comm_of_mem hyΛ hxΛ hxy _ _ hypos
        (particleCount_pos_toppleAcceptableOnFrom_of_notMem hxΛ hxpos hxγ)
    have hypos' : 0 < (toppleAcceptableOnFrom Λ ω u₀ η₀ (γ ++ [x]) y).particleCount := by
      rw [← heqγ, toppleAcceptableOnFrom_cons, restrictConfig_apply,
        ite_eq_left_iff.mpr (fun h ↦ (h hyΛ).elim)]
      exact particleCount_pos_applyAcceptableInstr_of_ne hxy.symm hypos
    exact ⟨by
        rw [hcomm, heqγ, List.cons_append, toppleAcceptableOnFrom_cons,
          show wordOdom (γ ++ [x]) y = wordOdom γ y by simp [wordOdom_append, hxy.symm]],
      ⟨haccγ, hyΛ, hypos'⟩⟩

private theorem commute_mem_to_end_acceptable {ω : ARWStack V} {x : V} (hxΛ : x ∈ Λ)
    (hxpos : 0 < (restrictConfig Λ η₀ x).particleCount) {α : List V}
    (hα : IsAcceptableSeqFrom Λ ω u₀ η₀ α) (hxα : x ∈ α) :
    ∃ γ : List V, IsAcceptableSeqFrom Λ ω u₀ η₀ (γ ++ [x]) ∧
      toppleAcceptableOnFrom Λ ω u₀ η₀ (γ ++ [x]) = toppleAcceptableOnFrom Λ ω u₀ η₀ α ∧
      ∀ z, wordOdom (γ ++ [x]) z = wordOdom α z := by
  rcases split_rightmost_mem_aux hxα with ⟨α₁, α₂, rfl, hxα₂⟩
  have hsplit := (isAcceptableSeqFrom_append Λ ω u₀ η₀ α₁ (x :: α₂)).mp hα
  rcases toppleAcceptableOnFrom_cons_comm_right hxΛ hxpos hxα₂ hsplit.1.1 with ⟨heq, hacc_swap⟩
  have hfun : (fun z ↦ u₀ z + wordOdom (x :: α₂) z) =
      (fun z ↦ u₀ z + wordOdom (α₂ ++ [x]) z) :=
    funext fun z ↦ by simp [wordOdom_append, wordOdom_cons]
  exact ⟨α₁ ++ α₂,
    by rw [List.append_assoc, isAcceptableSeqFrom_append]
       exact ⟨hacc_swap, heq ▸ hfun ▸ hsplit.2⟩,
    by rw [List.append_assoc, toppleAcceptableOnFrom_append Λ ω u₀ η₀ α₁ (α₂ ++ [x]),
         ← heq, ← hfun, ← toppleAcceptableOnFrom_append],
    fun z ↦ by simp [wordOdom_append, wordOdom_cons]⟩

/-- Generalized Diaconis-Fulton acceptable least-action dominance across nested volumes
`Λ₁ ⊆ Λ₂`: any legal word on `Λ₁` has flat odometer bounded pointwise by any acceptable word on
`Λ₂` that stabilizes `Λ₁`. -/
theorem wordOdom_le_of_isLegalSeqFrom_of_isAcceptableStableOn_sub (hΛ : Λ₁ ⊆ Λ₂)
    (ω : ARWStack V) {β : List V} :
    ∀ (u₀ : V → ℕ) (η₁ η₂ : V → ARWState) (α : List V),
      restrictConfig Λ₁ η₁ ≤ restrictConfig Λ₂ η₂ →
      IsLegalSeqFrom Λ₁ ω u₀ η₁ β →
      IsAcceptableSeqFrom Λ₂ ω u₀ η₂ α →
      IsStableOn Λ₁ (toppleAcceptableOnFrom Λ₂ ω u₀ η₂ α) →
      ∀ z, wordOdom β z ≤ wordOdom α z := by
  refine List.reverseRecOn β (fun _ _ _ _ _ _ _ _ _ ↦ Nat.zero_le _)
    fun β' x ih u₀ η₁ η₂ α hle hβ hα hstab ↦ ?_
  have hβs := (isLegalSeqFrom_append Λ₁ ω u₀ η₁ β' [x]).mp hβ
  have hxΛ₂ : x ∈ Λ₂ := hΛ hβs.1.2.1
  have hxact₂ : (restrictConfig Λ₂ η₂ x).IsActive := ARWState.IsActive.mono hβs.1.2.2 (hle x)
  have hxα : x ∈ α :=
    by_contra fun hnot ↦
      hstab x hβs.1.2.1 (isActive_toppleAcceptableOnFrom_of_notMem hxΛ₂ hxact₂ hnot)
  rcases commute_mem_to_end_acceptable hxΛ₂ (particleCount_pos_of_isActive hxact₂) hα hxα with
    ⟨γ, hγacc, hγeq, hγod⟩
  have hγs := (isAcceptableSeqFrom_append Λ₂ ω u₀ η₂ γ [x]).mp hγacc
  have hstep_le : restrictConfig Λ₁ (toppleOnFrom Λ₁ ω u₀ η₁ [x]) ≤
      restrictConfig Λ₂ (toppleAcceptableOnFrom Λ₂ ω u₀ η₂ [x]) := by
    rw [restrictConfig_toppleAcceptableOnFrom]
    have hres₁ : restrictConfig Λ₁ (toppleOnFrom Λ₁ ω u₀ η₁ [x]) =
        toppleOnFrom Λ₁ ω u₀ η₁ [x] := by
      ext z; by_cases hz : z ∈ Λ₁ <;> simp [restrictConfig_apply, hz]
    rw [hres₁, toppleOnFrom_cons, toppleOnFrom_nil, toppleAcceptableOnFrom_cons,
      toppleAcceptableOnFrom_nil]
    exact restrictConfig_mono hΛ (applyInstr_le_applyAcceptableInstr_of_le _ hle hβs.1.2.2)
  have hrec := ih (fun z ↦ u₀ z + wordOdom [x] z) (toppleOnFrom Λ₁ ω u₀ η₁ [x])
    (toppleAcceptableOnFrom Λ₂ ω u₀ η₂ [x]) γ hstep_le hβs.2 hγs.2
    (by rw [← toppleAcceptableOnFrom_append, hγeq]; exact hstab)
  intro z
  have h1 := hrec z
  have h2 := hγod z
  simp only [wordOdom_append] at h2 ⊢
  omega

/-- Diaconis-Fulton acceptable least-action principle: if `η₁ ≤ η₂`, `β` is legal from `(u₀, η₁)`,
and `α` is acceptable from `(u₀, η₂)` leaving `Λ` stable, then `wordOdom β z ≤ wordOdom α z`
everywhere. -/
theorem wordOdom_le_of_isLegalSeq_of_isAcceptableStabilizingSeq {ω : ARWStack V}
    (hle : η₁ ≤ η₂) {β α : List V} (hβ : IsLegalSeqFrom Λ ω u₀ η₁ β)
    (hα : IsAcceptableSeqFrom Λ ω u₀ η₂ α)
    (hstab : IsStableOn Λ (toppleAcceptableOnFrom Λ ω u₀ η₂ α)) (z : V) :
    wordOdom β z ≤ wordOdom α z :=
  wordOdom_le_of_isLegalSeqFrom_of_isAcceptableStableOn_sub Finset.Subset.rfl ω u₀ η₁ η₂ α
    (restrictConfig_mono Finset.Subset.rfl hle) hβ hα hstab z

/-- Every acceptable stabilizing sequence upper-bounds `leastActionFlatOdometer` pointwise. -/
theorem leastActionFlatOdometer_le_wordOdom_of_isAcceptableStabilizingSeq {ω : ARWStack V}
    {α : List V} (hα : IsAcceptableStabilizingSeq Λ ω η₀ α) (z : V) :
    leastActionFlatOdometer Λ η₀ ω z ≤ (wordOdom α z : ℕ∞) := by
  rw [leastActionFlatOdometer_def]
  refine iSup₂_le fun β hβ ↦ ENat.natCast_le_natCast.mpr ?_
  exact wordOdom_le_of_isLegalSeq_of_isAcceptableStabilizingSeq le_rfl
    ((isLegalSeqFrom_zero Λ ω η₀ β).mpr hβ)
    ((isAcceptableSeqFrom_zero Λ ω η₀ α).mpr hα.1)
    (by simpa only [toppleAcceptableOnFrom_zero] using hα.2) z

/-- Every acceptable stabilizing sequence upper-bounds `leastActionMoveOdometer` pointwise. -/
theorem leastActionMoveOdometer_le_of_isAcceptableStabilizingSeq {ω : ARWStack V}
    {α : List V} (hα : IsAcceptableStabilizingSeq Λ ω η₀ α) (z : V) :
    leastActionMoveOdometer Λ η₀ ω z ≤ (blockIndex (ω.sleep z) (wordOdom α z) : ℕ∞) := by
  rw [leastActionMoveOdometer_def]
  refine iSup₂_le fun β hβ ↦ ENat.natCast_le_natCast.mpr (blockIndex_mono (ω.sleep z) ?_)
  exact wordOdom_le_of_isLegalSeq_of_isAcceptableStabilizingSeq le_rfl
    ((isLegalSeqFrom_zero Λ ω η₀ β).mpr hβ)
    ((isAcceptableSeqFrom_zero Λ ω η₀ α).mpr hα.1)
    (by simpa only [toppleAcceptableOnFrom_zero] using hα.2) z

/-- Existence of an acceptable stabilizing sequence implies legal stabilization on `Λ`. -/
theorem stabilizesOn_of_isAcceptableStabilizingSeq {ω : ARWStack V}
    (h : ∃ α : List V, IsAcceptableStabilizingSeq Λ ω η₀ α) :
    StabilizesOn Λ ω η₀ := by
  rcases h with ⟨α, hα⟩
  rw [stabilizesOn_iff_forall_leastActionFlatOdometer_lt_top]
  intro x _
  exact lt_of_le_of_lt
    (leastActionFlatOdometer_le_wordOdom_of_isAcceptableStabilizingSeq hα x)
    (ENat.natCast_lt_top _)

/-- Finite flat odometer bound from an acceptable stabilizing sequence for `initConfig η₀`. -/
theorem flatOdometer_le_wordOdom_of_isAcceptableStabilizingSeq {ω : ARWStack V}
    {η₀ : V → ℕ} {α : List V} (hα : IsAcceptableStabilizingSeq Λ ω (initConfig η₀) α) (z : V) :
    flatOdometer Λ η₀ ω z ≤ wordOdom α z := by
  rw [flatOdometer_def]
  exact ENat.toNat_le_of_le_natCast
    (leastActionFlatOdometer_le_wordOdom_of_isAcceptableStabilizingSeq hα z)

/-- Finite move odometer bound from an acceptable stabilizing sequence for `initConfig η₀`. -/
theorem moveOdometer_le_of_isAcceptableStabilizingSeq {ω : ARWStack V}
    {η₀ : V → ℕ} {α : List V} (hα : IsAcceptableStabilizingSeq Λ ω (initConfig η₀) α) (z : V) :
    moveOdometer Λ η₀ ω z ≤ blockIndex (ω.sleep z) (wordOdom α z) := by
  rw [moveOdometer_def]
  exact ENat.toNat_le_of_le_natCast
    (leastActionMoveOdometer_le_of_isAcceptableStabilizingSeq hα z)

end AcceptableLeastAction

/-! ### Disjoint-domain composition of acceptable stabilizing sequences -/

section DisjointUnion

variable {Λ Λ₁ Λ₂ : Finset V} {ω : ARWStack V} {u₀ : V → ℕ} {η₀ η₁ η₂ : V → ARWState}

private theorem toppleAcceptableOnFrom_congr_u₀ {u₁ u₂ : V → ℕ} {η : V → ARWState} :
    ∀ {α : List V}, (∀ x ∈ α, u₁ x = u₂ x) →
      toppleAcceptableOnFrom Λ ω u₁ η α = toppleAcceptableOnFrom Λ ω u₂ η α
  | [], _ => rfl
  | x :: α, h => by
    have hx : u₁ x = u₂ x := h x List.mem_cons_self
    have ih := toppleAcceptableOnFrom_congr_u₀ (η := η) (α := α)
      fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    simp only [toppleAcceptableOnFrom_cons, hx, ih]

private theorem isAcceptableSeqFrom_congr_u₀ {u₁ u₂ : V → ℕ} {η : V → ARWState} :
    ∀ {α : List V}, (∀ x ∈ α, u₁ x = u₂ x) →
      (IsAcceptableSeqFrom Λ ω u₁ η α ↔ IsAcceptableSeqFrom Λ ω u₂ η α)
  | [], _ => Iff.rfl
  | x :: α, h => by
    have hsub : ∀ y ∈ α, u₁ y = u₂ y := fun y hy ↦ h y (List.mem_cons_of_mem x hy)
    simp only [isAcceptableSeqFrom_cons, isAcceptableSeqFrom_congr_u₀ hsub,
      toppleAcceptableOnFrom_congr_u₀ hsub]

omit [DecidableEq V] in
private theorem flatInstr_move_implies_blockIndex_lt {ξ₀ : ℕ → V} {g₀ : ℕ → ℕ} {t m : ℕ} {y : V}
    (ht : t < m) (hfi : flatInstr ξ₀ g₀ t = .move y) :
    blockIndex g₀ t < blockIndex g₀ m ∧ ξ₀ (blockIndex g₀ t) = y := by
  rcases (flatInstr_eq_move_iff ξ₀ g₀ t y).mp hfi with ⟨hteq, hy⟩
  refine ⟨?_, hy⟩
  have hsucc : blockIndex g₀ (t + 1) = blockIndex g₀ t + 1 := blockIndex_succ_eq_succ_of_eq hteq
  have hle : blockIndex g₀ (t + 1) ≤ blockIndex g₀ m := blockIndex_mono g₀ ht
  omega

private theorem embed_of_no_exit_aux (hΛ₁ : Λ₁ ⊆ Λ) (hagree : ∀ z ∈ Λ₁, η₀ z = η₁ z) :
    ∀ {α : List V}, IsAcceptableSeqFrom Λ₁ ω u₀ η₁ α →
      (∀ x ∈ Λ₁, ∀ t < wordOdom α x, ∀ y,
        flatInstr (ω.move x) (ω.sleep x) (u₀ x + t) = .move y → y ∈ Λ → y ∈ Λ₁) →
      IsAcceptableSeqFrom Λ ω u₀ η₀ α ∧
        (∀ z ∈ Λ₁, toppleAcceptableOnFrom Λ ω u₀ η₀ α z =
          toppleAcceptableOnFrom Λ₁ ω u₀ η₁ α z) ∧
        (∀ z, z ∉ Λ₁ → toppleAcceptableOnFrom Λ ω u₀ η₀ α z = restrictConfig Λ η₀ z)
  | [], _, _ =>
    ⟨trivial,
      fun z hz ↦ by simp [restrictConfig_apply, hz, hΛ₁ hz, hagree z hz],
      fun _ _ ↦ rfl⟩
  | x :: β, hα, hno => by
    rcases hα with ⟨hβ, hxΛ₁, hxpos⟩
    have hnoβ : ∀ v ∈ Λ₁, ∀ t < wordOdom β v, ∀ y,
        flatInstr (ω.move v) (ω.sleep v) (u₀ v + t) = .move y → y ∈ Λ → y ∈ Λ₁ :=
      fun v hv t ht y hfi hy ↦
        hno v hv t (lt_of_lt_of_le ht (by simp [wordOdom_cons])) y hfi hy
    rcases embed_of_no_exit_aux hΛ₁ hagree hβ hnoβ with ⟨hβΛ, hin, hout⟩
    have hxΛ : x ∈ Λ := hΛ₁ hxΛ₁
    have hxposΛ : 0 < (toppleAcceptableOnFrom Λ ω u₀ η₀ β x).particleCount := by
      rwa [hin x hxΛ₁]
    refine ⟨⟨hβΛ, hxΛ, hxposΛ⟩, ?_, ?_⟩
    · intro z hzΛ₁
      have hzΛ : z ∈ Λ := hΛ₁ hzΛ₁
      simp only [toppleAcceptableOnFrom_cons, restrictConfig_apply, hzΛ, hzΛ₁, ↓reduceIte,
        applyAcceptableInstr_def]
      cases hι : flatInstr (ω.move x) (ω.sleep x) (u₀ x + wordOdom β x) with
      | sleep =>
        simp only [applyInstr_sleep, sleepTrans_apply, wakeAt_apply, hin x hxΛ₁, hin z hzΛ₁]
      | move y =>
        simp only [applyInstr_move, moveTrans_apply]
        by_cases hzy : z = y
        · subst z
          by_cases hyx : y = x
          · subst y; simp [wakeAt_apply, hin x hxΛ₁]
          · simp [hin y hzΛ₁, hyx]
        · simp [hzy, wakeAt_apply, hin x hxΛ₁, hin z hzΛ₁]
    · intro z hzΛ₁
      by_cases hzΛ : z ∈ Λ
      · have hzx : z ≠ x := fun h ↦ hzΛ₁ (h ▸ hxΛ₁)
        simp only [toppleAcceptableOnFrom_cons, restrictConfig_apply, hzΛ, ↓reduceIte,
          applyAcceptableInstr_def]
        cases hι : flatInstr (ω.move x) (ω.sleep x) (u₀ x + wordOdom β x) with
        | sleep =>
          rw [applyInstr_sleep, sleepTrans_apply_of_ne hzx, wakeAt_apply_of_ne hzx,
            hout z hzΛ₁, restrictConfig_apply, ite_eq_left_iff.mpr (fun h ↦ (h hzΛ).elim)]
        | move y =>
          have hlt : wordOdom β x < wordOdom (x :: β) x := by simp [wordOdom_cons]
          have hy_in : y ∈ Λ → y ∈ Λ₁ := hno x hxΛ₁ (wordOdom β x) hlt y hι
          have hzy : z ≠ y := fun h ↦ by subst h; exact hzΛ₁ (hy_in hzΛ)
          rw [applyInstr_move, moveTrans_apply_of_ne hzx hzy, wakeAt_apply_of_ne hzx,
            hout z hzΛ₁, restrictConfig_apply, ite_eq_left_iff.mpr (fun h ↦ (h hzΛ).elim)]
      · simp [toppleAcceptableOnFrom_apply_of_notMem, restrictConfig_apply, hzΛ]

/-- Embedding an acceptable sequence from a subdomain `Λ₁ ⊆ Λ` into `Λ` whenever none of its
executed moves land in `Λ \ Λ₁`. -/
theorem isAcceptableSeqFrom_embed_of_no_exit (hΛ₁ : Λ₁ ⊆ Λ)
    (hagree : ∀ z ∈ Λ₁, η₀ z = η₁ z) {α : List V} (hα : IsAcceptableSeqFrom Λ₁ ω u₀ η₁ α)
    (hno : ∀ x ∈ Λ₁, ∀ t < wordOdom α x, ∀ y,
      flatInstr (ω.move x) (ω.sleep x) (u₀ x + t) = .move y → y ∈ Λ → y ∈ Λ₁) :
    IsAcceptableSeqFrom Λ ω u₀ η₀ α :=
  (embed_of_no_exit_aux hΛ₁ hagree hα hno).1

/-- Pointwise agreement of an embedded acceptable sequence on `Λ₁` and preservation outside `Λ₁`
whenever no executed move lands in `Λ \ Λ₁`. -/
theorem toppleAcceptableOnFrom_embed_of_no_exit (hΛ₁ : Λ₁ ⊆ Λ)
    (hagree : ∀ z ∈ Λ₁, η₀ z = η₁ z) {α : List V} (hα : IsAcceptableSeqFrom Λ₁ ω u₀ η₁ α)
    (hno : ∀ x ∈ Λ₁, ∀ t < wordOdom α x, ∀ y,
      flatInstr (ω.move x) (ω.sleep x) (u₀ x + t) = .move y → y ∈ Λ → y ∈ Λ₁) :
    (∀ z ∈ Λ₁, toppleAcceptableOnFrom Λ ω u₀ η₀ α z =
        toppleAcceptableOnFrom Λ₁ ω u₀ η₁ α z) ∧
      (∀ z, z ∉ Λ₁ → toppleAcceptableOnFrom Λ ω u₀ η₀ α z = restrictConfig Λ η₀ z) :=
  (embed_of_no_exit_aux hΛ₁ hagree hα hno).2

/-- Disjoint-domain composition of acceptable stabilizing sequences: if `Λ₁, Λ₂ ⊆ Λ` are disjoint,
`α₁` is acceptable-stabilizing on `Λ₁` for `η₁` without moving particles into `Λ \ Λ₁`, `α₂` is
acceptable-stabilizing on `Λ₂` for `η₂` without moving particles into `Λ \ Λ₂`, and `η₀` agrees
with `η₁` on `Λ₁`, `η₂` on `Λ₂`, and `.zero` on `Λ \ (Λ₁ ∪ Λ₂)`, then `α₂ ++ α₁` is an acceptable
stabilizing sequence on `Λ` for `η₀` with zero odometer outside `Λ₁ ∪ Λ₂`. -/
theorem isAcceptableStabilizingSeq_disjoint_union (hΛ₁ : Λ₁ ⊆ Λ) (hΛ₂ : Λ₂ ⊆ Λ)
    (hdisj : Disjoint Λ₁ Λ₂) {α₁ α₂ : List V}
    (hα₁ : IsAcceptableStabilizingSeq Λ₁ ω η₁ α₁)
    (hα₂ : IsAcceptableStabilizingSeq Λ₂ ω η₂ α₂)
    (hno₁ : ∀ x ∈ Λ₁, ∀ k < blockIndex (ω.sleep x) (wordOdom α₁ x),
      ω.move x k ∈ Λ → ω.move x k ∈ Λ₁)
    (hno₂ : ∀ x ∈ Λ₂, ∀ k < blockIndex (ω.sleep x) (wordOdom α₂ x),
      ω.move x k ∈ Λ → ω.move x k ∈ Λ₂)
    (hη₁ : ∀ z ∈ Λ₁, η₀ z = η₁ z) (hη₂ : ∀ z ∈ Λ₂, η₀ z = η₂ z)
    (hη_rest : ∀ z ∈ Λ, z ∉ Λ₁ → z ∉ Λ₂ → η₀ z = .zero) :
    IsAcceptableStabilizingSeq Λ ω η₀ (α₂ ++ α₁) ∧
      ∀ z, z ∉ Λ₁ → z ∉ Λ₂ → wordOdom (α₂ ++ α₁) z = 0 := by
  have hno₁' : ∀ x ∈ Λ₁, ∀ t < wordOdom α₁ x, ∀ y,
      flatInstr (ω.move x) (ω.sleep x) ((0 : V → ℕ) x + t) = .move y → y ∈ Λ → y ∈ Λ₁ := by
    intro x hx t ht y hfi hy
    simp only [Pi.zero_apply, zero_add] at hfi
    rcases flatInstr_move_implies_blockIndex_lt ht hfi with ⟨hk, rfl⟩
    exact hno₁ x hx _ hk hy
  have hno₂' : ∀ x ∈ Λ₂, ∀ t < wordOdom α₂ x, ∀ y,
      flatInstr (ω.move x) (ω.sleep x) ((0 : V → ℕ) x + t) = .move y → y ∈ Λ → y ∈ Λ₂ := by
    intro x hx t ht y hfi hy
    simp only [Pi.zero_apply, zero_add] at hfi
    rcases flatInstr_move_implies_blockIndex_lt ht hfi with ⟨hk, rfl⟩
    exact hno₂ x hx _ hk hy
  have hemb₁ := embed_of_no_exit_aux hΛ₁ hη₁ ((isAcceptableSeqFrom_zero Λ₁ ω η₁ α₁).mpr hα₁.1) hno₁'
  rcases hemb₁ with ⟨hα₁Λ_from, hin₁_from, hout₁_from⟩
  have hα₁Λ : IsAcceptableSeq Λ ω η₀ α₁ := (isAcceptableSeqFrom_zero Λ ω η₀ α₁).mp hα₁Λ_from
  set η' := toppleAcceptableOn Λ ω η₀ α₁
  have hin₁ : ∀ z ∈ Λ₁, η' z = toppleAcceptableOn Λ₁ ω η₁ α₁ z := fun z hz ↦ by
    simpa only [toppleAcceptableOnFrom_zero] using hin₁_from z hz
  have hout₁ : ∀ z, z ∉ Λ₁ → η' z = restrictConfig Λ η₀ z := fun z hz ↦ by
    simpa only [toppleAcceptableOnFrom_zero] using hout₁_from z hz
  have hagree₂ : ∀ z ∈ Λ₂, η' z = η₂ z := fun z hz ↦ by
    have hz1 : z ∉ Λ₁ := Finset.disjoint_right.mp hdisj hz
    rw [hout₁ z hz1, restrictConfig_apply, ite_eq_left_iff.mpr (fun h ↦ (h (hΛ₂ hz)).elim)]
    exact hη₂ z hz
  have hemb₂ := embed_of_no_exit_aux hΛ₂ hagree₂ ((isAcceptableSeqFrom_zero Λ₂ ω η₂ α₂).mpr hα₂.1)
    hno₂'
  rcases hemb₂ with ⟨hα₂Λ_from, hin₂_from, hout₂_from⟩
  have hu_zero : ∀ x ∈ α₂, wordOdom α₁ x = (0 : V → ℕ) x := fun x hx ↦ by
    have hx2 : x ∈ Λ₂ := mem_of_isAcceptableSeq hα₂.1 hx
    have hx1 : x ∉ Λ₁ := Finset.disjoint_right.mp hdisj hx2
    exact wordOdom_eq_zero_of_notMem_of_isAcceptableSeq hα₁.1 hx1
  have hα₂_shift : IsAcceptableSeqFrom Λ ω (wordOdom α₁) η' α₂ :=
    (isAcceptableSeqFrom_congr_u₀ hu_zero).mpr hα₂Λ_from
  have htop_eq : toppleAcceptableOn Λ ω η₀ (α₂ ++ α₁) =
      toppleAcceptableOnFrom Λ ω 0 η' α₂ := by
    rw [toppleAcceptableOn_append]
    exact toppleAcceptableOnFrom_congr_u₀ hu_zero
  refine ⟨⟨(isAcceptableSeq_append Λ ω η₀ α₂ α₁).mpr ⟨hα₁Λ, hα₂_shift⟩, ?_⟩, ?_⟩
  · intro z hzΛ
    rw [htop_eq]
    by_cases hz₂ : z ∈ Λ₂
    · rw [hin₂_from z hz₂, toppleAcceptableOnFrom_zero]
      exact hα₂.2 z hz₂
    · rw [hout₂_from z hz₂, restrictConfig_apply, ite_eq_left_iff.mpr (fun h ↦ (h hzΛ).elim)]
      by_cases hz₁ : z ∈ Λ₁
      · rw [hin₁ z hz₁]; exact hα₁.2 z hz₁
      · rw [hout₁ z hz₁, restrictConfig_apply, ite_eq_left_iff.mpr (fun h ↦ (h hzΛ).elim),
          hη_rest z hzΛ hz₁ hz₂]
        exact ARWState.not_isActive_zero
  · intro z hz₁ hz₂
    rw [wordOdom_append, wordOdom_eq_zero_of_notMem_of_isAcceptableSeq hα₂.1 hz₂,
      wordOdom_eq_zero_of_notMem_of_isAcceptableSeq hα₁.1 hz₁]

end DisjointUnion

end AcceptableToppling

/-! ### Non-degenerate positive and negative witnesses on `Fin 2` -/

/-- Positive witness on `Fin 2`: firing a sleeping site `0` before stabilizing an active site `1`
produces an acceptable-stabilizing word `[1, 0]` that is not legal, confirming strict inclusion
`IsLegalSeq ⊂ IsAcceptableSeq` and strict least-action dominance `0 < 1` at site `0`. -/
private theorem exists_acceptableStabilizing_not_legal_witness :
    ∃ (Λ : Finset (Fin 2)) (ω : ARWStack (Fin 2)) (η₀ : Fin 2 → ARWState) (α β : List (Fin 2)),
      IsAcceptableStabilizingSeq Λ ω η₀ α ∧ ¬ IsLegalSeq Λ ω η₀ α ∧
      IsStabilizingSeq Λ ω η₀ β ∧
      leastActionFlatOdometer Λ η₀ ω 0 < (wordOdom α 0 : ℕ∞) ∧
      leastActionFlatOdometer Λ η₀ ω 1 = (wordOdom α 1 : ℕ∞) := by
  let Λ : Finset (Fin 2) := Finset.univ
  let ω : ARWStack (Fin 2) := ⟨fun x _ ↦ if x = 0 then 1 else 0, fun _ _ ↦ 1⟩
  let η₀ : Fin 2 → ARWState := fun x ↦ if x = 0 then .sleepy else .active 0
  have hfi (x : Fin 2) : flatInstr (ω.move x) (ω.sleep x) 0 = .sleep := by
    simpa [ω, blockStart_zero] using
      flatInstr_blockStart_add_eq_sleep (ω.move x) (ω.sleep x) (m := 0) (r := 0) (by simp [ω])
  have ht0 : toppleAcceptableOn Λ ω η₀ [0] = η₀ := by
    ext z
    rw [toppleAcceptableOn_cons, toppleAcceptableOn_nil, wordOdom_nil, hfi 0,
      restrictConfig_apply, ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_univ z)).elim),
      applyAcceptableInstr_sleep_of_sleepy (by simp [Λ, η₀, restrictConfig_apply])]
    simp [Λ, restrictConfig_apply]
  have ht10 : toppleAcceptableOn Λ ω η₀ [1, 0] = fun _ ↦ .sleepy := by
    ext z
    rw [toppleAcceptableOn_cons, show wordOdom ([0] : List (Fin 2)) 1 = 0 by decide, hfi 1, ht0,
      restrictConfig_apply, ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_univ z)).elim),
      applyAcceptableInstr_of_isActive (by simp [η₀]), applyInstr_sleep, sleepTrans_apply]
    match z with
    | ⟨0, _⟩ => simp [η₀]
    | ⟨1, _⟩ => simp [η₀]
  have hacc : IsAcceptableStabilizingSeq Λ ω η₀ [1, 0] := by
    refine ⟨⟨⟨trivial, Finset.mem_univ 0, by simp [Λ, η₀, restrictConfig_apply]⟩,
        Finset.mem_univ 1, by rw [ht0]; simp [η₀]⟩, fun x _ ↦ ?_⟩
    rw [ht10]; exact ARWState.not_isActive_sleepy
  have hnotleg : ¬ IsLegalSeq Λ ω η₀ [1, 0] := by
    intro h
    have h0 : (restrictConfig Λ η₀ 0).IsActive := h.1.2.2
    simp [Λ, η₀, restrictConfig_apply] at h0
  have htβ : toppleOn Λ ω η₀ [1] = fun _ ↦ .sleepy := by
    ext z
    rw [toppleOn_cons, toppleOn_nil, wordOdom_nil, hfi 1, restrictConfig_apply,
      ite_eq_left_iff.mpr (fun h ↦ (h (Finset.mem_univ z)).elim), applyInstr_sleep,
      sleepTrans_apply]
    match z with
    | ⟨0, _⟩ => simp [Λ, η₀, restrictConfig_apply]
    | ⟨1, _⟩ => simp [Λ, η₀, restrictConfig_apply]
  have hstab : IsStabilizingSeq Λ ω η₀ [1] :=
    ⟨⟨trivial, Finset.mem_univ 1, by simp [Λ, η₀, restrictConfig_apply]⟩,
      fun x _ ↦ by rw [htβ]; exact ARWState.not_isActive_sleepy⟩
  refine ⟨Λ, ω, η₀, [1, 0], [1], hacc, hnotleg, hstab, ?_, ?_⟩
  · rw [leastActionFlatOdometer_eq_of_isStabilizingSeq hstab 0]
    have h0 : wordOdom ([1] : List (Fin 2)) 0 = 0 := by decide
    have h1 : wordOdom ([1, 0] : List (Fin 2)) 0 = 1 := by decide
    rw [h0, h1]; exact ENat.natCast_lt_natCast.mpr Nat.zero_lt_one
  · rw [leastActionFlatOdometer_eq_of_isStabilizingSeq hstab 1]
    have h0 : wordOdom ([1] : List (Fin 2)) 1 = 1 := by decide
    have h1 : wordOdom ([1, 0] : List (Fin 2)) 1 = 1 := by decide
    rw [h0, h1]

/-- Negative witness on `Fin 2`: firing an empty site is not acceptable. -/
private theorem exists_not_isAcceptableSeq_witness :
    ∃ (Λ : Finset (Fin 2)) (ω : ARWStack (Fin 2)) (η₀ : Fin 2 → ARWState) (α : List (Fin 2)),
      ¬ IsAcceptableSeq Λ ω η₀ α := by
  refine ⟨Finset.univ, ⟨fun _ _ ↦ 0, fun _ _ ↦ 0⟩, fun _ ↦ .zero, [0], fun h ↦ ?_⟩
  have h0 : 0 < (restrictConfig (Finset.univ : Finset (Fin 2)) (fun _ ↦ .zero) 0).particleCount :=
    h.2.2
  simp [restrictConfig_apply] at h0

end PaperLib.ProbabilityTheory
