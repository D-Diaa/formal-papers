module

public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.List.FinRange
public import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.FinCases

/-!
# Combinatorial Track Routing and Clique-Minor Move Schedules

This module provides the pure combinatorial routing engine used to construct finite clique minors
$K_m$ inside a grid of $K = (2m + 1) \cdot W$ vertex-disjoint rays with either repeated local
crosses or repeated jumps from the middle column $b^* = m$ to a fixed column $c^* \in \{m+1, \dots,
2m\}$:

1. **Move permutation (`moveSrc`, `moveDst`)**: for a jump offset $\ell < m$ and active slot
   $j$ with $j + 1 < m$, moving slot $j$ to slot $t = \max(j + 1, \ell)$ while shifting slots
   $j + 1, \dots, t$ left by $1$.
2. **Universal pairwise-connecting schedule (`exists_moveSchedule`)**: within a fixed budget
   `routeBudget m = 2 * m * (m * m)` independent of $\ell$, a sequence of moves brings every
   unordered pair of distinct track labels $\{u, v\} \subseteq \mathrm{Fin}\, m$ into adjacent
   active slots $(j_k, j_k + 1)$ at some step $k$.
3. **Strict-monotone column assignments (`moveInRay`, `moveExitRay`)**: assigning the $m$ active
   tracks into pairwise distinct columns so that both the entry rays and the post-move permuted
   exit rays are strictly increasing.
4. **Collision-free $2m$-layer horizontal shift (`shiftPos`)**: routing any strictly increasing
   tuple `a : Fin m → Fin K` to any strictly increasing tuple `b : Fin m → Fin K` in $2m$
   single-track horizontal moves where the active track's closed interval never intersects any
   other track.

## Main declarations

* `SimpleGraph.moveSrc`
* `SimpleGraph.routeBudget`
* `SimpleGraph.exists_moveSchedule`
* `SimpleGraph.shiftPos`
* `SimpleGraph.shiftPos_disjoint_interval`
-/

@[expose] public section

namespace SimpleGraph

section MovePermutations

/-- Fixed move-count budget sufficient to make every pair of distinct labels in `Fin m` adjacent
in active slots `(j, j + 1)`, independently of the jump offset `ℓ < m`. -/
def routeBudget (m : ℕ) : ℕ := 2 * m * (m * m)

/-- Underlying function of `moveSrc`: maps a post-move slot `s` to the pre-move slot whose track
lands in slot `s` after moving slot `j` up to `t = max (j + 1) ℓ`. -/
def moveSrcFun (m ℓ j : ℕ) (hℓ : ℓ < m) (hj : j + 1 < m) (s : Fin m) : Fin m :=
  let t := max (j + 1) ℓ
  if s.1 < j then s
  else if hlt : s.1 < t then ⟨s.1 + 1, by omega⟩
  else if s.1 = t then ⟨j, by omega⟩
  else s

/-- Underlying function of the inverse `moveDst`: maps a pre-move slot `r` to its post-move slot
after moving slot `j` up to `t = max (j + 1) ℓ`. -/
def moveDstFun (m ℓ j : ℕ) (hℓ : ℓ < m) (hj : j + 1 < m) (r : Fin m) : Fin m :=
  let t := max (j + 1) ℓ
  if r.1 < j then r
  else if r.1 = j then ⟨t, by omega⟩
  else if r.1 ≤ t then ⟨r.1 - 1, by omega⟩
  else r

lemma moveDstFun_moveSrcFun (m ℓ j : ℕ) (hℓ : ℓ < m) (hj : j + 1 < m) (s : Fin m) :
    moveDstFun m ℓ j hℓ hj (moveSrcFun m ℓ j hℓ hj s) = s := by
  ext
  dsimp only [moveSrcFun, moveDstFun]
  split_ifs <;> dsimp only at * <;> omega

lemma moveSrcFun_moveDstFun (m ℓ j : ℕ) (hℓ : ℓ < m) (hj : j + 1 < m) (r : Fin m) :
    moveSrcFun m ℓ j hℓ hj (moveDstFun m ℓ j hℓ hj r) = r := by
  ext
  by_cases h1 : r.1 < j
  · simp [moveDstFun, moveSrcFun, h1]
  · by_cases h2 : r.1 = j
    · have hlt1 : ¬ max (j + 1) ℓ < j := by omega
      simp [moveDstFun, moveSrcFun, h2, hlt1]
    · by_cases h3 : r.1 ≤ max (j + 1) ℓ
      · have hlt1 : ¬ r.1 - 1 < j := by omega
        have hlt2 : r.1 - 1 < max (j + 1) ℓ := by omega
        simp [moveDstFun, moveSrcFun, h1, h2, h3, hlt1, hlt2]
        omega
      · have hlt1 : ¬ r.1 < max (j + 1) ℓ := by omega
        have hne : r.1 ≠ max (j + 1) ℓ := by omega
        simp [moveDstFun, moveSrcFun, h1, h2, h3, hlt1, hne]

/-- Permutation mapping each post-move slot to the pre-move slot supplying its track during move
`M_j` with jump offset `ℓ`. -/
def moveSrc (m ℓ j : ℕ) (hℓ : ℓ < m) (hj : j + 1 < m) : Equiv.Perm (Fin m) where
  toFun := moveSrcFun m ℓ j hℓ hj
  invFun := moveDstFun m ℓ j hℓ hj
  left_inv := moveDstFun_moveSrcFun m ℓ j hℓ hj
  right_inv := moveSrcFun_moveDstFun m ℓ j hℓ hj

@[simp]
lemma moveSrc_apply_lt {m ℓ j : ℕ} (hℓ : ℓ < m) (hj : j + 1 < m) {s : Fin m} (hs : s.1 < j) :
    moveSrc m ℓ j hℓ hj s = s := by
  ext; dsimp [moveSrc, moveSrcFun]; rw [ite_eq_left hs]

lemma moveSrc_apply_mid {m ℓ j : ℕ} (hℓ : ℓ < m) (hj : j + 1 < m) {s : Fin m}
    (hs₁ : j ≤ s.1) (hs₂ : s.1 < max (j + 1) ℓ) :
    (moveSrc m ℓ j hℓ hj s).1 = s.1 + 1 := by
  dsimp [moveSrc, moveSrcFun]
  rw [ite_eq_right (by omega), dite_eq_left hs₂]

lemma moveSrc_apply_target {m ℓ j : ℕ} (hℓ : ℓ < m) (hj : j + 1 < m) {s : Fin m}
    (hs : s.1 = max (j + 1) ℓ) :
    (moveSrc m ℓ j hℓ hj s).1 = j := by
  dsimp [moveSrc, moveSrcFun]
  rw [ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_left hs]

lemma moveSrc_apply_gt {m ℓ j : ℕ} (hℓ : ℓ < m) (hj : j + 1 < m) {s : Fin m}
    (hs : max (j + 1) ℓ < s.1) :
    moveSrc m ℓ j hℓ hj s = s := by
  ext; dsimp [moveSrc, moveSrcFun]
  rw [ite_eq_right (by omega), dite_eq_right (by omega), ite_eq_right (by omega)]

lemma moveSrc_symm_apply_eq {m ℓ j : ℕ} (hℓ : ℓ < m) (hj : j + 1 < m) {r : Fin m}
    (hr : r.1 = j) :
    ((moveSrc m ℓ j hℓ hj).symm r).1 = max (j + 1) ℓ := by
  dsimp [moveSrc, moveDstFun]
  rw [ite_eq_right (by omega), ite_eq_left hr]

lemma moveSrc_symm_apply_gt {m ℓ j : ℕ} (hℓ : ℓ < m) (hj : j + 1 < m) {r : Fin m}
    (hr : max (j + 1) ℓ < r.1) :
    (moveSrc m ℓ j hℓ hj).symm r = r := by
  ext; dsimp [moveSrc, moveDstFun]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]

lemma moveSrc_symm_apply_mid {m ℓ j : ℕ} (hℓ : ℓ < m) (hj : j + 1 < m) {r : Fin m}
    (hr₁ : j < r.1) (hr₂ : r.1 ≤ max (j + 1) ℓ) :
    ((moveSrc m ℓ j hℓ hj).symm r).1 = r.1 - 1 := by
  dsimp [moveSrc, moveDstFun]
  rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hr₂]

/-- Apply a list of moves to a slot-to-label permutation `σ` (where `σ s` is the label in slot
`s`). -/
def applyMoveList {m ℓ : ℕ} (hℓ : ℓ < m) (σ : Equiv.Perm (Fin m)) :
    List {j : ℕ // j + 1 < m} → Equiv.Perm (Fin m)
  | [] => σ
  | j :: L => applyMoveList hℓ ((moveSrc m ℓ j.1 hℓ j.2).trans σ) L

@[simp]
lemma applyMoveList_nil {m ℓ : ℕ} (hℓ : ℓ < m) (σ : Equiv.Perm (Fin m)) :
    applyMoveList hℓ σ [] = σ := rfl

@[simp]
lemma applyMoveList_append {m ℓ : ℕ} (hℓ : ℓ < m) (σ : Equiv.Perm (Fin m))
    (L₁ L₂ : List {j : ℕ // j + 1 < m}) :
    applyMoveList hℓ σ (L₁ ++ L₂) = applyMoveList hℓ (applyMoveList hℓ σ L₁) L₂ := by
  induction L₁ generalizing σ with
  | nil => rfl
  | cons j L ih => exact ih _

/-- Predicate asserting that executing the move list `L` from `σ` visits some step where labels
`u` and `v` occupy the active adjacent slots `(j, j + 1)` in either order. -/
def MoveListConnects {m ℓ : ℕ} (hℓ : ℓ < m) (σ : Equiv.Perm (Fin m))
    (L : List {j : ℕ // j + 1 < m}) (u v : Fin m) : Prop :=
  match L with
  | [] => False
  | j :: L' =>
    ((σ ⟨j.1, by omega⟩ = u ∧ σ ⟨j.1 + 1, j.2⟩ = v) ∨
      (σ ⟨j.1, by omega⟩ = v ∧ σ ⟨j.1 + 1, j.2⟩ = u)) ∨
    MoveListConnects hℓ ((moveSrc m ℓ j.1 hℓ j.2).trans σ) L' u v

lemma moveListConnects_append_left {m ℓ : ℕ} (hℓ : ℓ < m) {σ : Equiv.Perm (Fin m)}
    {L₁ L₂ : List {j : ℕ // j + 1 < m}} {u v : Fin m}
    (h : MoveListConnects hℓ σ L₁ u v) : MoveListConnects hℓ σ (L₁ ++ L₂) u v := by
  induction L₁ generalizing σ with
  | nil => exact h.elim
  | cons j L ih =>
    rcases h with hnow | htail
    · exact .inl hnow
    · exact .inr (ih htail)

lemma moveListConnects_append_right {m ℓ : ℕ} (hℓ : ℓ < m) {σ : Equiv.Perm (Fin m)}
    {L₁ L₂ : List {j : ℕ // j + 1 < m}} {u v : Fin m}
    (h : MoveListConnects hℓ (applyMoveList hℓ σ L₁) L₂ u v) :
    MoveListConnects hℓ σ (L₁ ++ L₂) u v := by
  induction L₁ generalizing σ with
  | nil => exact h
  | cons j L ih => exact .inr (ih h)

/-- Move label `u` from any starting slot up to the rightmost slot `m - 1` in at most
`m - 1 - (σ.symm u).1` moves. -/
private lemma exists_move_to_last {m ℓ : ℕ} (hℓ : ℓ < m) (σ : Equiv.Perm (Fin m)) (u : Fin m) :
    ∃ L : List {j : ℕ // j + 1 < m},
      L.length ≤ m - 1 - (σ.symm u).1 ∧
      ((applyMoveList hℓ σ L).symm u).1 = m - 1 := by
  suffices ∀ d : ℕ, ∀ σ : Equiv.Perm (Fin m), m - 1 - (σ.symm u).1 = d →
      ∃ L : List {j : ℕ // j + 1 < m},
        L.length ≤ d ∧ ((applyMoveList hℓ σ L).symm u).1 = m - 1 from
    this _ σ rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro σ hd
    by_cases hlast : (σ.symm u).1 = m - 1
    · exact ⟨[], Nat.zero_le _, hlast⟩
    · have hj : (σ.symm u).1 + 1 < m := by have := (σ.symm u).2; omega
      let step : {j : ℕ // j + 1 < m} := ⟨(σ.symm u).1, hj⟩
      have hstep_val : step.1 = (σ.symm u).1 := rfl
      let σ' : Equiv.Perm (Fin m) := (moveSrc m ℓ step.1 hℓ step.2).trans σ
      have hpos' : (σ'.symm u).1 = max (step.1 + 1) ℓ := by
        change ((moveSrc m ℓ step.1 hℓ step.2).symm (σ.symm u)).1 = _
        exact moveSrc_symm_apply_eq hℓ step.2 rfl
      have hlt : m - 1 - (σ'.symm u).1 < d := by omega
      obtain ⟨L', hlen', hdone'⟩ := ih _ hlt σ' rfl
      refine ⟨step :: L', ?_, hdone'⟩
      simp only [List.length_cons]
      omega

/-- When `ℓ < m - 1` and label `u` is already in slot `m - 1`, move a distinct label `v` up to
slot `m - 2` in at most `m - 2 - (σ.symm v).1` moves without moving `u` from slot `m - 1`. -/
private lemma exists_move_to_penult {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : ℓ < m) (hℓ' : ℓ < m - 1)
    (σ : Equiv.Perm (Fin m)) (u v : Fin m) (huv : u ≠ v) (hu : (σ.symm u).1 = m - 1) :
    ∃ L : List {j : ℕ // j + 1 < m},
      L.length ≤ m - 2 - (σ.symm v).1 ∧
      ((applyMoveList hℓ σ L).symm u).1 = m - 1 ∧
      ((applyMoveList hℓ σ L).symm v).1 = m - 2 := by
  suffices ∀ d : ℕ, ∀ σ : Equiv.Perm (Fin m),
      (σ.symm u).1 = m - 1 → m - 2 - (σ.symm v).1 = d →
      ∃ L : List {j : ℕ // j + 1 < m},
        L.length ≤ d ∧
        ((applyMoveList hℓ σ L).symm u).1 = m - 1 ∧
        ((applyMoveList hℓ σ L).symm v).1 = m - 2 from
    this _ σ hu rfl
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro σ hu hd
    have hv_ne_last : (σ.symm v).1 ≠ m - 1 := fun h ↦
      huv (σ.symm.injective (Fin.ext (hu.trans h.symm)))
    have hv_le : (σ.symm v).1 ≤ m - 2 := by have := (σ.symm v).2; omega
    by_cases hpen : (σ.symm v).1 = m - 2
    · exact ⟨[], Nat.zero_le _, hu, hpen⟩
    · have hj : (σ.symm v).1 + 1 < m := by omega
      let step : {j : ℕ // j + 1 < m} := ⟨(σ.symm v).1, hj⟩
      have hstep_val : step.1 = (σ.symm v).1 := rfl
      let σ' : Equiv.Perm (Fin m) := (moveSrc m ℓ step.1 hℓ step.2).trans σ
      have hmax_lt : max (step.1 + 1) ℓ < (σ.symm u).1 := by omega
      have hu' : (σ'.symm u).1 = m - 1 := by
        change ((moveSrc m ℓ step.1 hℓ step.2).symm (σ.symm u)).1 = m - 1
        rw [moveSrc_symm_apply_gt hℓ step.2 hmax_lt, hu]
      have hv' : (σ'.symm v).1 = max (step.1 + 1) ℓ := by
        change ((moveSrc m ℓ step.1 hℓ step.2).symm (σ.symm v)).1 = _
        exact moveSrc_symm_apply_eq hℓ step.2 rfl
      have hlt : m - 2 - (σ'.symm v).1 < d := by omega
      obtain ⟨L', hlen', hu_fin, hv_fin⟩ := ih _ hlt σ' hu' rfl
      refine ⟨step :: L', ?_, hu_fin, hv_fin⟩
      simp only [List.length_cons]
      omega

/-- From any starting permutation `σ` and any two distinct labels `u ≠ v`, a move sequence of
length at most `2 * m` connects `{u, v}` in active adjacent slots `(m - 2, m - 1)`. -/
lemma exists_moveList_pair {m ℓ : ℕ} (hm : 2 ≤ m) (hℓ : ℓ < m)
    (σ : Equiv.Perm (Fin m)) (u v : Fin m) (huv : u ≠ v) :
    ∃ L : List {j : ℕ // j + 1 < m}, L.length ≤ 2 * m ∧ MoveListConnects hℓ σ L u v := by
  have hfin_step : (m - 2) + 1 < m := by omega
  let finMove : {j : ℕ // j + 1 < m} := ⟨m - 2, hfin_step⟩
  by_cases hℓ' : ℓ < m - 1
  · obtain ⟨L₁, hlen₁, hu₁⟩ := exists_move_to_last hℓ σ u
    let σ₁ := applyMoveList hℓ σ L₁
    obtain ⟨L₂, hlen₂, hu₂, hv₂⟩ := exists_move_to_penult hm hℓ hℓ' σ₁ u v huv hu₁
    let σ₂ := applyMoveList hℓ σ₁ L₂
    have hu₂' : (σ₂.symm u).1 = m - 1 := hu₂
    have hv₂' : (σ₂.symm v).1 = m - 2 := hv₂
    refine ⟨(L₁ ++ L₂) ++ [finMove], ?_, ?_⟩
    · simp only [List.length_append, List.length_singleton]; omega
    · refine moveListConnects_append_right hℓ ?_
      rw [applyMoveList_append]
      refine .inl (.inr ⟨?_, ?_⟩)
      · exact (σ₂.eq_symm_apply).mp (Fin.ext hv₂'.symm)
      · exact (σ₂.eq_symm_apply).mp (Fin.ext (by change (m - 2) + 1 = (σ₂.symm u).1; omega))
  · have hℓ_eq : ℓ = m - 1 := by omega
    obtain ⟨L₁, hlen₁, hu₁⟩ :
        ∃ L₁ : List {j : ℕ // j + 1 < m},
          L₁.length ≤ 1 ∧ ((applyMoveList hℓ σ L₁).symm u).1 = m - 1 := by
      by_cases hu0 : (σ.symm u).1 = m - 1
      · exact ⟨[], by simp, hu0⟩
      · have hj : (σ.symm u).1 + 1 < m := by have := (σ.symm u).2; omega
        refine ⟨[⟨(σ.symm u).1, hj⟩], by simp, ?_⟩
        change ((moveSrc m ℓ (σ.symm u).1 hℓ hj).symm (σ.symm u)).1 = m - 1
        rw [moveSrc_symm_apply_eq hℓ hj rfl]
        omega
    let σ₁ := applyMoveList hℓ σ L₁
    have hu₁' : (σ₁.symm u).1 = m - 1 := hu₁
    have hv₁_ne : (σ₁.symm v).1 ≠ m - 1 := fun h ↦
      huv (σ₁.symm.injective (Fin.ext (hu₁'.trans h.symm)))
    by_cases hv₁ : (σ₁.symm v).1 = m - 2
    · refine ⟨L₁ ++ [finMove], ?_, ?_⟩
      · simp only [List.length_append, List.length_singleton]; omega
      · refine moveListConnects_append_right hℓ (.inl (.inr ⟨?_, ?_⟩))
        · exact (σ₁.eq_symm_apply).mp (Fin.ext hv₁.symm)
        · exact (σ₁.eq_symm_apply).mp (Fin.ext (by change (m - 2) + 1 = (σ₁.symm u).1; omega))
    · have hjv : (σ₁.symm v).1 + 1 < m := by have := (σ₁.symm v).2; omega
      let stepV : {j : ℕ // j + 1 < m} := ⟨(σ₁.symm v).1, hjv⟩
      have hstepV_val : stepV.1 = (σ₁.symm v).1 := rfl
      let σ₂ : Equiv.Perm (Fin m) := (moveSrc m ℓ stepV.1 hℓ stepV.2).trans σ₁
      have hv₂ : (σ₂.symm v).1 = m - 1 := by
        change ((moveSrc m ℓ stepV.1 hℓ stepV.2).symm (σ₁.symm v)).1 = m - 1
        rw [moveSrc_symm_apply_eq hℓ stepV.2 rfl]
        omega
      have hu₂ : (σ₂.symm u).1 = m - 2 := by
        change ((moveSrc m ℓ stepV.1 hℓ stepV.2).symm (σ₁.symm u)).1 = m - 2
        have hlt1 : stepV.1 < (σ₁.symm u).1 := by omega
        have hle2 : (σ₁.symm u).1 ≤ max (stepV.1 + 1) ℓ := by omega
        rw [moveSrc_symm_apply_mid hℓ stepV.2 hlt1 hle2]
        omega
      refine ⟨L₁ ++ [stepV, finMove], ?_, ?_⟩
      · simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · refine moveListConnects_append_right hℓ (.inr (.inl (.inl ⟨?_, ?_⟩)))
        · exact (σ₂.eq_symm_apply).mp (Fin.ext hu₂.symm)
        · exact (σ₂.eq_symm_apply).mp (Fin.ext (by change (m - 2) + 1 = (σ₂.symm v).1; omega))

/-- Sequential states generated by a fixed-length move schedule `moves : Fin N → {j // j + 1 < m}`.
`moveState hℓ moves k` is the slot-to-label permutation just before step `k`. -/
def moveState {m ℓ N : ℕ} (hℓ : ℓ < m) (moves : Fin N → {j : ℕ // j + 1 < m}) :
    Fin (N + 1) → Equiv.Perm (Fin m) :=
  Fin.induction (Equiv.refl _) fun k σ ↦ (moveSrc m ℓ (moves k).1 hℓ (moves k).2).trans σ

@[simp]
lemma moveState_zero {m ℓ N : ℕ} (hℓ : ℓ < m) (moves : Fin N → {j : ℕ // j + 1 < m}) :
    moveState hℓ moves 0 = Equiv.refl _ :=
  Fin.induction_zero _ _

@[simp]
lemma moveState_succ {m ℓ N : ℕ} (hℓ : ℓ < m) (moves : Fin N → {j : ℕ // j + 1 < m})
    (k : Fin N) :
    moveState hℓ moves k.succ =
      (moveSrc m ℓ (moves k).1 hℓ (moves k).2).trans (moveState hℓ moves k.castSucc) :=
  Fin.induction_succ _ _ k

private lemma moveState_eq_applyMoveList_take {m ℓ N : ℕ} (hℓ : ℓ < m)
    (moves : Fin N → {j : ℕ // j + 1 < m}) (L : List {j : ℕ // j + 1 < m})
    (hL : L.length = N) (hget : ∀ k : Fin N, moves k = L.get (Fin.cast hL.symm k)) :
    ∀ k : Fin (N + 1), moveState hℓ moves k = applyMoveList hℓ (Equiv.refl _) (L.take k.1) := by
  intro k
  induction k using Fin.induction with
  | zero => simp
  | succ k ih =>
    rw [moveState_succ, ih]
    have htake : L.take (k.1 + 1) = L.take k.1 ++ [L.get (Fin.cast hL.symm k)] := by
      have hk : k.1 < L.length := by omega
      rw [List.take_add_one]
      simp [List.getElem?_eq_getElem hk]
    rw [Fin.val_succ, htake, applyMoveList_append, ← hget k]
    rfl

private lemma moveListConnects_iff_exists_idx {m ℓ : ℕ} (hℓ : ℓ < m)
    (σ : Equiv.Perm (Fin m)) (L : List {j : ℕ // j + 1 < m}) (u v : Fin m) :
    MoveListConnects hℓ σ L u v ↔
      ∃ k : Fin L.length,
        let τ := applyMoveList hℓ σ (L.take k.1)
        let j := L.get k
        (τ ⟨j.1, by omega⟩ = u ∧ τ ⟨j.1 + 1, j.2⟩ = v) ∨
        (τ ⟨j.1, by omega⟩ = v ∧ τ ⟨j.1 + 1, j.2⟩ = u) := by
  induction L generalizing σ with
  | nil => simp [MoveListConnects]
  | cons a L ih =>
    constructor
    · rintro (hnow | htail)
      · exact ⟨⟨0, by simp⟩, hnow⟩
      · obtain ⟨k, hk⟩ := (ih _).mp htail
        exact ⟨k.succ, hk⟩
    · rintro ⟨k, hk⟩
      cases k using Fin.cases with
      | zero => exact .inl hk
      | succ k => exact .inr ((ih _).mpr ⟨k, hk⟩)

/-- **Universal Move Schedule**: for every `m ≥ 2` and jump offset `ℓ < m`, there is a fixed-length
move schedule of length `routeBudget m = 2 * m * (m * m)` (independent of `ℓ`) such that every
unordered pair of distinct track labels `{u, v}` meets in active adjacent slots `(j_k, j_k + 1)`
at some step `k`. -/
theorem exists_moveSchedule (m ℓ : ℕ) (hm : 2 ≤ m) (hℓ : ℓ < m) :
    ∃ moves : Fin (routeBudget m) → {j : ℕ // j + 1 < m},
      ∀ u v : Fin m, u ≠ v →
        ∃ k : Fin (routeBudget m),
          let σ := moveState hℓ moves k.castSucc
          (σ ⟨(moves k).1, Nat.lt_of_succ_lt (moves k).2⟩ = u ∧
            σ ⟨(moves k).1 + 1, (moves k).2⟩ = v) ∨
          (σ ⟨(moves k).1, Nat.lt_of_succ_lt (moves k).2⟩ = v ∧
            σ ⟨(moves k).1 + 1, (moves k).2⟩ = u) := by
  have hbuild : ∀ (ps : List (Fin m × Fin m)) (σ : Equiv.Perm (Fin m)),
      ∃ L : List {j : ℕ // j + 1 < m},
        L.length ≤ 2 * m * ps.length ∧
        ∀ p ∈ ps, p.1 ≠ p.2 → MoveListConnects hℓ σ L p.1 p.2 := by
    intro ps
    induction ps with
    | nil => intro σ; exact ⟨[], by simp, fun _ hp ↦ (List.not_mem_nil hp).elim⟩
    | cons p ps ih =>
      intro σ
      have hmul : 2 * m * (ps.length + 1) = 2 * m * ps.length + 2 * m := Nat.mul_succ _ _
      by_cases hne : p.1 ≠ p.2
      · obtain ⟨L₁, hlen₁, hconn₁⟩ := exists_moveList_pair hm hℓ σ p.1 p.2 hne
        obtain ⟨L₂, hlen₂, hconn₂⟩ := ih (applyMoveList hℓ σ L₁)
        refine ⟨L₁ ++ L₂, ?_, ?_⟩
        · simp only [List.length_append, List.length_cons]; omega
        · intro q hq hqne
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact moveListConnects_append_left hℓ hconn₁
          · exact moveListConnects_append_right hℓ (hconn₂ q hq' hqne)
      · obtain ⟨L₂, hlen₂, hconn₂⟩ := ih σ
        refine ⟨L₂, ?_, ?_⟩
        · simp only [List.length_cons]; omega
        · intro q hq hqne
          rcases List.mem_cons.mp hq with rfl | hq'
          · exact (hne hqne).elim
          · exact hconn₂ q hq' hqne
  let allPairs : List (Fin m × Fin m) :=
    (List.finRange m).flatMap fun u ↦ (List.finRange m).map fun v ↦ (u, v)
  obtain ⟨L₀, hlen₀, hconn₀⟩ := hbuild allPairs (Equiv.refl _)
  have hcard_pairs : allPairs.length = m * m := by
    simp [allPairs, List.length_flatMap, List.length_map, List.length_finRange]
  have hle_budget : L₀.length ≤ routeBudget m := by
    rw [hcard_pairs] at hlen₀; exact hlen₀
  let pad : List {j : ℕ // j + 1 < m} := List.replicate (routeBudget m - L₀.length) ⟨0, by omega⟩
  let L : List {j : ℕ // j + 1 < m} := L₀ ++ pad
  have hL_len : L.length = routeBudget m := by
    simp only [L, pad, List.length_append, List.length_replicate]; omega
  let moves : Fin (routeBudget m) → {j : ℕ // j + 1 < m} := fun k ↦ L.get (Fin.cast hL_len.symm k)
  refine ⟨moves, fun u v huv ↦ ?_⟩
  have hmem : (u, v) ∈ allPairs :=
    List.mem_flatMap.mpr ⟨u, List.mem_finRange u,
      List.mem_map.mpr ⟨v, List.mem_finRange v, rfl⟩⟩
  have hconnL : MoveListConnects hℓ (Equiv.refl _) L u v :=
    moveListConnects_append_left hℓ (hconn₀ (u, v) hmem huv)
  obtain ⟨idx, hidx⟩ := (moveListConnects_iff_exists_idx hℓ (Equiv.refl _) L u v).mp hconnL
  let k : Fin (routeBudget m) := Fin.cast hL_len idx
  refine ⟨k, ?_⟩
  have hst := moveState_eq_applyMoveList_take hℓ moves L hL_len (fun _ ↦ rfl) k.castSucc
  have hmv : moves k = L.get idx := by
    dsimp only [moves, k]; congr 1
  have hk_val : k.castSucc.1 = idx.1 := rfl
  dsimp only
  rw [hst, hk_val, hmv]
  exact hidx

end MovePermutations

section ColumnAssignment

/-- Right-side column index for a passive track `s` (`j + 2 ≤ s < m`) during move `M_j` with jump
offset `ℓ < m`: avoids column `m` and the jump target column `m + 1 + ℓ` (when `ℓ` represents a
jump to `c* = m + 1 + ℓ`), while staying in `{m + 1, ..., 2 * m}`. -/
def rightTrackCol (m ℓ s : ℕ) : ℕ :=
  if s - 1 < ℓ then m + s else m + 1 + s

lemma rightTrackCol_lt (m ℓ s : ℕ) (hs : s < m) : rightTrackCol m ℓ s < 2 * m + 1 := by
  dsimp [rightTrackCol]; split_ifs <;> omega

lemma rightTrackCol_gt_mid (m ℓ s : ℕ) (hs : 2 ≤ s) : m < rightTrackCol m ℓ s := by
  dsimp [rightTrackCol]; split_ifs <;> omega

lemma rightTrackCol_ne_target (m ℓ s : ℕ) (hs : 1 ≤ s) :
    rightTrackCol m ℓ s ≠ m + 1 + ℓ := by
  dsimp [rightTrackCol]; split_ifs <;> omega

lemma rightTrackCol_strictMono {m ℓ s₁ s₂ : ℕ} (h : s₁ < s₂) :
    rightTrackCol m ℓ s₁ < rightTrackCol m ℓ s₂ := by
  dsimp [rightTrackCol]; split_ifs <;> omega

/-- Ray index in `Fin ((2 * m + 1) * W)` for column `c < 2 * m + 1` and intra-column offset
`o < W`. -/
def colRay {m W : ℕ} (c : ℕ) (hc : c < 2 * m + 1) (o : ℕ) (ho : o < W) :
    Fin ((2 * m + 1) * W) :=
  ⟨c * W + o, by
    have h1 : (c + 1) * W ≤ (2 * m + 1) * W := Nat.mul_le_mul_right W hc
    rw [Nat.add_mul, Nat.one_mul] at h1
    omega⟩

lemma colRay_lt_of_col_lt {m W : ℕ} {c₁ c₂ o₁ o₂ : ℕ}
    (hc₁ : c₁ < 2 * m + 1) (hc₂ : c₂ < 2 * m + 1) (ho₁ : o₁ < W) (ho₂ : o₂ < W)
    (hlt : c₁ < c₂) :
    colRay (m := m) c₁ hc₁ o₁ ho₁ < colRay (m := m) c₂ hc₂ o₂ ho₂ := by
  change c₁ * W + o₁ < c₂ * W + o₂
  have h1 : (c₁ + 1) * W ≤ c₂ * W := Nat.mul_le_mul_right W hlt
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

lemma colRay_lt_of_offset_lt {m W : ℕ} {c o₁ o₂ : ℕ}
    (hc : c < 2 * m + 1) (ho₁ : o₁ < W) (ho₂ : o₂ < W) (hlt : o₁ < o₂) :
    colRay (m := m) c hc o₁ ho₁ < colRay (m := m) c hc o₂ ho₂ := by
  change c * W + o₁ < c * W + o₂
  omega

/-- Entry ray of track slot `s : Fin m` into stage move `M_j`:
- slots `< j` use offset `oMid` in columns `0, ..., j - 1`,
- slot `j` enters the West port `oWest` of middle column `m`,
- slot `j + 1` enters the North/center port `oMid` of middle column `m`,
- slots `≥ j + 2` use offset `oMid` in `rightTrackCol m ℓ s`. -/
def moveInRay {m W : ℕ} (ℓ j oWest oMid : ℕ)
    (hoW : oWest < W) (hoM : oMid < W) (s : Fin m) : Fin ((2 * m + 1) * W) :=
  if s.1 < j then
    colRay (m := m) s.1 (by omega) oMid hoM
  else if s.1 = j then
    colRay (m := m) m (by omega) oWest hoW
  else if s.1 = j + 1 then
    colRay (m := m) m (by omega) oMid hoM
  else
    colRay (m := m) (rightTrackCol m ℓ s.1) (rightTrackCol_lt m ℓ s.1 s.2) oMid hoM

lemma moveInRay_strictMono {m W : ℕ} (ℓ j oWest oMid : ℕ)
    (hoW : oWest < W) (hoM : oMid < W) (hWM : oWest < oMid) :
    StrictMono (moveInRay (m := m) (W := W) ℓ j oWest oMid hoW hoM) := by
  intro s₁ s₂ hlt
  have h12 : s₁.1 < s₂.1 := hlt
  dsimp only [moveInRay]
  split_ifs with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12'
  · exact colRay_lt_of_col_lt _ _ _ _ h12
  · exact colRay_lt_of_col_lt _ _ _ _ (by omega)
  · exact colRay_lt_of_col_lt _ _ _ _ (by omega)
  · exact colRay_lt_of_col_lt _ _ _ _ (by have := rightTrackCol_gt_mid m ℓ s₂.1 (by omega); omega)
  · omega
  · omega
  · exact colRay_lt_of_offset_lt _ _ _ hWM
  · exact colRay_lt_of_col_lt _ _ _ _ (rightTrackCol_gt_mid m ℓ s₂.1 (by omega))
  · omega
  · omega
  · omega
  · exact colRay_lt_of_col_lt _ _ _ _ (rightTrackCol_gt_mid m ℓ s₂.1 (by omega))
  · omega
  · omega
  · omega
  · exact colRay_lt_of_col_lt _ _ _ _ (rightTrackCol_strictMono h12)

/-- Exit ray of pre-move track slot `s : Fin m` after stage move `M_j`, where slot `j` exits at
`(cExit, oExit)` (either `(m, oEast)` for a local cross with `ℓ = 0` and `oMid < oEast`, or
`(m + 1 + ℓ, oLand)` for a jump into column `m + 1 + ℓ`). -/
def moveExitRay {m W : ℕ} (ℓ j cExit oMid oExit : ℕ) (hcExit : cExit < 2 * m + 1)
    (hoM : oMid < W) (hoE : oExit < W) (s : Fin m) : Fin ((2 * m + 1) * W) :=
  if s.1 < j then
    colRay (m := m) s.1 (by omega) oMid hoM
  else if s.1 = j then
    colRay (m := m) cExit hcExit oExit hoE
  else if s.1 = j + 1 then
    colRay (m := m) m (by omega) oMid hoM
  else
    colRay (m := m) (rightTrackCol m ℓ s.1) (rightTrackCol_lt m ℓ s.1 s.2) oMid hoM

/-- After applying `moveSrc m ℓ j hℓ hj` to reindex tracks into their post-move slot order, the
exit rays are strictly increasing for BOTH the local-cross case (`ℓ = 0, cExit = m, oMid < oExit`)
and the jump case (`cExit = m + 1 + ℓ`). -/
lemma moveExitRay_comp_moveSrc_strictMono {m W : ℕ} (ℓ j cExit oMid oExit : ℕ)
    (hℓ : ℓ < m) (hj : j + 1 < m) (hcExit : cExit < 2 * m + 1)
    (hoM : oMid < W) (hoE : oExit < W)
    (hcase : (ℓ = 0 ∧ cExit = m ∧ oMid < oExit) ∨ cExit = m + 1 + ℓ) :
    StrictMono (fun s : Fin m ↦
      moveExitRay (W := W) ℓ j cExit oMid oExit hcExit hoM hoE (moveSrc m ℓ j hℓ hj s)) := by
  intro s₁ s₂ hlt
  dsimp only
  have h12 : s₁.1 < s₂.1 := hlt
  let t := max (j + 1) ℓ
  have hval : ∀ s : Fin m,
      (s.1 < j →
        moveExitRay (W := W) ℓ j cExit oMid oExit hcExit hoM hoE (moveSrc m ℓ j hℓ hj s) =
          colRay (m := m) s.1 (by omega) oMid hoM) ∧
      (s.1 = j →
        moveExitRay (W := W) ℓ j cExit oMid oExit hcExit hoM hoE (moveSrc m ℓ j hℓ hj s) =
          colRay (m := m) m (by omega) oMid hoM) ∧
      (j < s.1 → s.1 < t →
        moveExitRay (W := W) ℓ j cExit oMid oExit hcExit hoM hoE (moveSrc m ℓ j hℓ hj s) =
          colRay (m := m) (m + (s.1 + 1)) (by omega) oMid hoM) ∧
      (s.1 = t →
        moveExitRay (W := W) ℓ j cExit oMid oExit hcExit hoM hoE (moveSrc m ℓ j hℓ hj s) =
          colRay (m := m) cExit hcExit oExit hoE) ∧
      (t < s.1 →
        moveExitRay (W := W) ℓ j cExit oMid oExit hcExit hoM hoE (moveSrc m ℓ j hℓ hj s) =
          colRay (m := m) (m + 1 + s.1) (by omega) oMid hoM) := by
    intro s
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro hs
      rw [moveSrc_apply_lt hℓ hj hs]
      dsimp only [moveExitRay]; rw [ite_eq_left hs]
    · intro hs
      have hsrc : (moveSrc m ℓ j hℓ hj s).1 = j + 1 := by
        have := moveSrc_apply_mid hℓ hj (s := s) (by omega) (by omega); omega
      dsimp only [moveExitRay]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left hsrc]
    · intro hs1 hs2
      have hsrc : (moveSrc m ℓ j hℓ hj s).1 = s.1 + 1 :=
        moveSrc_apply_mid hℓ hj (by omega) hs2
      dsimp only [moveExitRay]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hrc : rightTrackCol m ℓ (moveSrc m ℓ j hℓ hj s).1 = m + (s.1 + 1) := by
        rw [hsrc]; dsimp only [rightTrackCol]; rw [ite_eq_left (by omega)]
      simp only [colRay, hrc]
    · intro hs
      have hsrc : (moveSrc m ℓ j hℓ hj s).1 = j := moveSrc_apply_target hℓ hj hs
      dsimp only [moveExitRay]
      rw [ite_eq_right (by omega), ite_eq_left hsrc]
    · intro hs
      rw [moveSrc_apply_gt hℓ hj hs]
      dsimp only [moveExitRay]
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have hrc : rightTrackCol m ℓ s.1 = m + 1 + s.1 := by
        dsimp only [rightTrackCol]; rw [ite_eq_right (by omega)]
      simp only [colRay, hrc]
  obtain ⟨a1, a2, a3, a4, a5⟩ := hval s₁
  obtain ⟨b1, b2, b3, b4, b5⟩ := hval s₂
  have hc_ge_m : m ≤ cExit := by rcases hcase with ⟨_, rfl, _⟩ | rfl <;> omega
  by_cases h1 : s₁.1 < j
  · rw [a1 h1]
    by_cases h2 : s₂.1 < j
    · rw [b1 h2]; exact colRay_lt_of_col_lt _ _ _ _ h12
    · by_cases h2' : s₂.1 = j
      · rw [b2 h2']; exact colRay_lt_of_col_lt _ _ _ _ (by omega)
      · by_cases h2'' : s₂.1 < t
        · rw [b3 (by omega) h2'']; exact colRay_lt_of_col_lt _ _ _ _ (by omega)
        · by_cases h2''' : s₂.1 = t
          · rw [b4 h2''']; exact colRay_lt_of_col_lt _ _ _ _ (by omega)
          · rw [b5 (by omega)]; exact colRay_lt_of_col_lt _ _ _ _ (by omega)
  · by_cases h1' : s₁.1 = j
    · rw [a2 h1']
      by_cases h2'' : s₂.1 < t
      · rw [b3 (by omega) h2'']; exact colRay_lt_of_col_lt _ _ _ _ (by omega)
      · by_cases h2''' : s₂.1 = t
        · rw [b4 h2''']
          rcases hcase with ⟨_, rfl, hME⟩ | rfl
          · exact colRay_lt_of_offset_lt _ _ _ hME
          · exact colRay_lt_of_col_lt _ _ _ _ (by omega)
        · rw [b5 (by omega)]; exact colRay_lt_of_col_lt _ _ _ _ (by omega)
    · by_cases h1'' : s₁.1 < t
      · rw [a3 (by omega) h1'']
        have hc_eq : cExit = m + 1 + ℓ := by
          rcases hcase with ⟨h0, _, _⟩ | hc
          · omega
          · exact hc
        by_cases h2'' : s₂.1 < t
        · rw [b3 (by omega) h2'']; exact colRay_lt_of_col_lt _ _ _ _ (by omega)
        · by_cases h2''' : s₂.1 = t
          · rw [b4 h2''']; exact colRay_lt_of_col_lt _ _ _ _ (by omega)
          · rw [b5 (by omega)]; exact colRay_lt_of_col_lt _ _ _ _ (by omega)
      · by_cases h1''' : s₁.1 = t
        · rw [a4 h1''', b5 (by omega)]
          rcases hcase with ⟨rfl, rfl, _⟩ | rfl
          · exact colRay_lt_of_col_lt _ _ _ _ (by omega)
          · exact colRay_lt_of_col_lt _ _ _ _ (by omega)
        · rw [a5 (by omega), b5 (by omega)]
          exact colRay_lt_of_col_lt _ _ _ _ (by omega)

end ColumnAssignment

section HorizontalShift

/-- Intermediate ray positions at step `step ∈ {0, ..., 2 * m}` when routing `m` tracks from a
strictly increasing tuple `a` to a strictly increasing tuple `b` in `2 * m` single-track horizontal
moves:
- steps `0, ..., m - 1` move left-movers (`b i < a i`) in increasing order `i = 0, ..., m - 1`,
- steps `m, ..., 2 * m - 1` move right-movers (`a i < b i`) in decreasing order
  `i = m - 1, ..., 0`. -/
def shiftPos {m K : ℕ} (a b : Fin m → Fin K) (step : ℕ) (i : Fin m) : Fin K :=
  if step ≤ m then
    if i.1 < step ∧ b i < a i then b i else a i
  else
    if b i < a i ∨ (2 * m - step) ≤ i.1 then b i else a i

@[simp]
lemma shiftPos_zero {m K : ℕ} (a b : Fin m → Fin K) (i : Fin m) :
    shiftPos a b 0 i = a i := by
  simp [shiftPos]

@[simp]
lemma shiftPos_end {m K : ℕ} (a b : Fin m → Fin K) (i : Fin m) :
    shiftPos a b (2 * m) i = b i := by
  by_cases hm : m = 0
  · exact Fin.elim0 (hm ▸ i)
  · simp only [shiftPos, show ¬ (2 * m ≤ m) by omega, ↓reduceIte, Nat.sub_self, Nat.zero_le,
      or_true]

/-- The single track allowed to move horizontally during step `s < 2 * m`. -/
def shiftActiveIdx {m : ℕ} (s : ℕ) (hs : s < 2 * m) : Fin m :=
  if h : s < m then ⟨s, h⟩ else ⟨2 * m - 1 - s, by omega⟩

/-- Every track other than `shiftActiveIdx s hs` stays stationary during step `s → s + 1`. -/
lemma shiftPos_step_eq_of_ne {m K : ℕ} (a b : Fin m → Fin K) {s : ℕ} (hs : s < 2 * m)
    {k : Fin m} (hk : k ≠ shiftActiveIdx s hs) :
    shiftPos a b (s + 1) k = shiftPos a b s k := by
  have hval : k.1 ≠ (shiftActiveIdx s hs).1 := fun h ↦ hk (Fin.ext h)
  dsimp only [shiftActiveIdx] at hval
  dsimp only [shiftPos]
  by_cases hsm : s < m
  · rw [dite_eq_left hsm] at hval
    have hkne : k.1 ≠ s := hval
    rw [ite_eq_left (show s + 1 ≤ m by omega), ite_eq_left (show s ≤ m by omega)]
    by_cases hlt : k.1 < s ∧ b k < a k
    · rw [ite_eq_left (show k.1 < s + 1 ∧ b k < a k from ⟨by omega, hlt.2⟩), ite_eq_left hlt]
    · rw [ite_eq_right (show ¬ (k.1 < s + 1 ∧ b k < a k) from fun h ↦ hlt ⟨by omega, h.2⟩),
        ite_eq_right hlt]
  · rw [dite_eq_right hsm] at hval
    have hkne : k.1 ≠ 2 * m - 1 - s := hval
    by_cases hseq : s = m
    · rw [hseq, ite_eq_right (show ¬ (m + 1 ≤ m) by omega), ite_eq_left (le_refl m)]
      have h1 : k.1 < m := k.2
      have h2 : ¬ (2 * m - (m + 1) ≤ k.1) := by omega
      simp only [h1, true_and, h2, or_false]
    · rw [ite_eq_right (show ¬ (s + 1 ≤ m) by omega), ite_eq_right (show ¬ (s ≤ m) by omega)]
      by_cases hor : b k < a k ∨ 2 * m - s ≤ k.1
      · have hor' : b k < a k ∨ 2 * m - (s + 1) ≤ k.1 := hor.imp id (by omega)
        rw [ite_eq_left hor', ite_eq_left hor]
      · have hor' : ¬ (b k < a k ∨ 2 * m - (s + 1) ≤ k.1) := by
          rintro (h1 | h2)
          · exact hor (.inl h1)
          · exact hor (.inr (by omega))
        rw [ite_eq_right hor', ite_eq_right hor]

/-- **Collision-Free Horizontal Shift**: when `a` and `b` are strictly increasing, at every step
`s < 2 * m` the active track `i = shiftActiveIdx s hs` moves from `p := shiftPos a b s i` to
`q := shiftPos a b (s + 1) i` across the closed interval `[min p q, max p q]` without touching
any other track `k ≠ i` (which stays at `shiftPos a b s k = shiftPos a b (s + 1) k`). -/
theorem shiftPos_disjoint_interval {m K : ℕ} {a b : Fin m → Fin K}
    (ha : StrictMono a) (hb : StrictMono b) {s : ℕ} (hs : s < 2 * m)
    {k : Fin m} (hk : k ≠ shiftActiveIdx s hs) :
    let i := shiftActiveIdx s hs
    shiftPos a b s k < min (shiftPos a b s i) (shiftPos a b (s + 1) i) ∨
      max (shiftPos a b s i) (shiftPos a b (s + 1) i) < shiftPos a b s k := by
  intro i
  have hval : k.1 ≠ i.1 := fun h ↦ hk (Fin.ext h)
  by_cases hsm : s < m
  · have hi_val : i.1 = s := by dsimp [i, shiftActiveIdx]; rw [dite_eq_left hsm]
    have hsi : shiftPos a b s i = a i := by
      dsimp [shiftPos]; rw [ite_eq_left (by omega), ite_eq_right (by omega)]
    have hs1i : shiftPos a b (s + 1) i = if b i < a i then b i else a i := by
      dsimp [shiftPos]; rw [ite_eq_left (by omega)]
      simp only [show i.1 < s + 1 by omega, true_and]
    have hsk : shiftPos a b s k = if k.1 < s ∧ b k < a k then b k else a k := by
      dsimp [shiftPos]; rw [ite_eq_left (by omega)]
    rw [hsi, hs1i, hsk]
    rcases lt_or_gt_of_ne hval with hki | hik
    · left
      have hlt_a : a k < a i := ha hki
      have hlt_b : b k < b i := hb hki
      by_cases hbk : b k < a k
      · rw [ite_eq_left ⟨by omega, hbk⟩]
        by_cases hbi : b i < a i
        · rw [ite_eq_left hbi]; exact lt_min (lt_trans hlt_b hbi) hlt_b
        · rw [ite_eq_right hbi]; exact lt_min (lt_trans hbk hlt_a) (lt_trans hbk hlt_a)
      · rw [ite_eq_right (fun h ↦ hbk h.2)]
        have hak_le : a k ≤ b k := le_of_not_gt hbk
        by_cases hbi : b i < a i
        · rw [ite_eq_left hbi]; exact lt_min hlt_a (lt_of_le_of_lt hak_le hlt_b)
        · rw [ite_eq_right hbi]; exact lt_min hlt_a hlt_a
    · right
      have hlt_a : a i < a k := ha hik
      rw [ite_eq_right (show ¬ (k.1 < s ∧ b k < a k) by omega)]
      by_cases hbi : b i < a i
      · rw [ite_eq_left hbi]; exact max_lt hlt_a (lt_trans hbi hlt_a)
      · rw [ite_eq_right hbi]; exact max_lt hlt_a hlt_a
  · have hi_val : i.1 = 2 * m - 1 - s := by dsimp [i, shiftActiveIdx]; rw [dite_eq_right hsm]
    have hsi : shiftPos a b s i = if b i < a i then b i else a i := by
      dsimp [shiftPos]
      by_cases hseq : s = m
      · rw [hseq, ite_eq_left (le_refl m)]; simp only [i.2, true_and]
      · rw [ite_eq_right (by omega)]; simp only [show ¬ (2 * m - s ≤ i.1) by omega, or_false]
    have hs1i : shiftPos a b (s + 1) i = b i := by
      dsimp [shiftPos]; rw [ite_eq_right (by omega)]
      rw [ite_eq_left (Or.inr (by omega))]
    have hsk : shiftPos a b s k = if b k < a k ∨ 2 * m - s ≤ k.1 then b k else a k := by
      dsimp [shiftPos]
      by_cases hseq : s = m
      · rw [hseq, ite_eq_left (le_refl m)]
        simp only [k.2, true_and, show ¬ (2 * m - m ≤ k.1) by have := k.2; omega, or_false]
      · rw [ite_eq_right (by omega)]
    rw [hsi, hs1i, hsk]
    rcases lt_or_gt_of_ne hval with hki | hik
    · left
      have hlt_a : a k < a i := ha hki
      have hlt_b : b k < b i := hb hki
      have hnot : ¬ (2 * m - s ≤ k.1) := by omega
      simp only [hnot, or_false]
      by_cases hbk : b k < a k
      · rw [ite_eq_left hbk]
        by_cases hbi : b i < a i
        · rw [ite_eq_left hbi]; exact lt_min hlt_b hlt_b
        · rw [ite_eq_right hbi]; exact lt_min (lt_trans hbk hlt_a) hlt_b
      · rw [ite_eq_right hbk]
        have hak_le : a k ≤ b k := le_of_not_gt hbk
        by_cases hbi : b i < a i
        · rw [ite_eq_left hbi]; exact lt_min (lt_of_le_of_lt hak_le hlt_b)
            (lt_of_le_of_lt hak_le hlt_b)
        · rw [ite_eq_right hbi]; exact lt_min hlt_a (lt_of_le_of_lt hak_le hlt_b)
    · right
      have hlt_b : b i < b k := hb hik
      have hge : 2 * m - s ≤ k.1 := by omega
      rw [ite_eq_left (Or.inr hge)]
      by_cases hbi : b i < a i
      · rw [ite_eq_left hbi]; exact max_lt hlt_b hlt_b
      · rw [ite_eq_right hbi]; exact max_lt (lt_of_le_of_lt (le_of_not_gt hbi) hlt_b) hlt_b

end HorizontalShift

end SimpleGraph
