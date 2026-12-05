module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.Convex.Basic

/-!
# Discrete-Time Minimum Up-Time and Down-Time Constraints

Discrete-time start-up/shut-down transition balance, canonical binary transition indicators,
backward sliding-window sums, minimum up-time and down-time inequalities, persistence and
active-duration lower bounds, contiguous-block schedules, and polyhedral convexity over `Fin T`.

## Main definitions

- `PaperLib.UnitCommitment.IsStartShutConsistent`, `PaperLib.UnitCommitment.IsStartShutExclusive`:
  start-up/shut-down transition balance and mutual exclusivity.
- `PaperLib.UnitCommitment.startUpVec`, `PaperLib.UnitCommitment.shutDownVec`: canonical binary
  transition indicators.
- `PaperLib.UnitCommitment.backwardWindow`, `PaperLib.UnitCommitment.windowSum`: backward `m`-period
  window filter and aggregated window sum.
- `PaperLib.UnitCommitment.IsMinUpWindow`, `PaperLib.UnitCommitment.IsMinDownWindow`: minimum
  up-time and down-time window constraints.
- `PaperLib.UnitCommitment.blockIndicator`: contiguous active-block indicator on `[a, b)`.

## Main results

- `PaperLib.UnitCommitment.IsStartShutConsistent.eq_initial_add_sum`: prefix telescoping identity.
- `PaperLib.UnitCommitment.startUpVec_shutDownVec_consistent`,
  `PaperLib.UnitCommitment.eq_startUpVec_and_shutDownVec`,
  `PaperLib.UnitCommitment.eq_startUpVec_and_shutDownVec_of_exclusive`: consistency and uniqueness
  of canonical binary transition indicators under mutual exclusivity.
- `PaperLib.UnitCommitment.IsMinUpWindow.eq_one_of_startUp_eq_one`,
  `PaperLib.UnitCommitment.IsMinDownWindow.eq_zero_of_shutDown_eq_one`,
  `PaperLib.UnitCommitment.IsMinUpWindow.sum_ge_min_of_startUp_eq_one`,
  `PaperLib.UnitCommitment.IsMinUpWindow.sum_ge_of_interior_startUp`,
  `PaperLib.UnitCommitment.IsMinUpWindow.mono`, `PaperLib.UnitCommitment.IsMinDownWindow.mono`:
  minimum up/down-time persistence, active-duration bounds, and monotonicity.
- `PaperLib.UnitCommitment.blockIndicator_isMinUpWindow`,
  `PaperLib.UnitCommitment.blockIndicator_isMinDownWindow`,
  `PaperLib.UnitCommitment.convex_isStartShutConsistent`,
  `PaperLib.UnitCommitment.convex_isMinUpWindow`,
  `PaperLib.UnitCommitment.convex_isMinDownWindow`: contiguous-block feasibility and convexity of
  the continuous relaxation.

## References

- J. Lee, J. Leung, and F. Margot, "Min-up/min-down polytopes," *Discrete Optimization* 1 (2004),
  77–85, `doi:10.1016/j.disopt.2003.12.001`.
- A. Frangioni, C. Gentile, and F. Lacalandra, "Tighter Approximated MILP Formulations for Unit
  Commitment Problems," *IEEE Transactions on Power Systems*, 2008,
  `doi:10.1109/tpwrs.2008.2004744`.
- B. Knueven, J. Ostrowski, and J.-P. Watson, "On Mixed-Integer Programming Formulations for the
  Unit Commitment Problem," *INFORMS Journal on Computing*, 2020, `doi:10.1287/ijoc.2019.0944`.
- M. Conforti, G. Cornuéjols, and G. Zambelli, *Integer Programming*, Springer, 2014,
  `doi:10.1007/978-3-319-11008-0`.
- G. L. Nemhauser and L. A. Wolsey, *Integer and Combinatorial Optimization*, Wiley, 1988,
  `doi:10.1002/9781118627372`.
-/

public section

namespace PaperLib.UnitCommitment

/-! ### Start-up and shut-down transition equations -/

section Transitions
variable {T : ℕ} {R : Type*}

/-- Start-up and shut-down transition consistency: transitions vanish at `t = 0` and satisfy
`u (t + 1) - u t = v (t + 1) - w (t + 1)` at every step. -/
@[expose] def IsStartShutConsistent [AddGroup R] (u v w : Fin T → R) : Prop :=
  (∀ (h : 0 < T), v ⟨0, h⟩ = 0 ∧ w ⟨0, h⟩ = 0) ∧
    (∀ (t : Fin T) (h : t.val + 1 < T),
      u ⟨t.val + 1, h⟩ - u t = v ⟨t.val + 1, h⟩ - w ⟨t.val + 1, h⟩)

theorem isStartShutConsistent_def [AddGroup R] (u v w : Fin T → R) :
    IsStartShutConsistent u v w ↔
      (∀ (h : 0 < T), v ⟨0, h⟩ = 0 ∧ w ⟨0, h⟩ = 0) ∧
        (∀ (t : Fin T) (h : t.val + 1 < T),
          u ⟨t.val + 1, h⟩ - u t = v ⟨t.val + 1, h⟩ - w ⟨t.val + 1, h⟩) := Iff.rfl

@[grind =] theorem isStartShutConsistent_iff [AddGroup R] {u v w : Fin T → R} :
    IsStartShutConsistent u v w ↔
      (∀ (h : 0 < T), v ⟨0, h⟩ = 0 ∧ w ⟨0, h⟩ = 0) ∧
        (∀ (t : Fin T) (h : t.val + 1 < T),
          u ⟨t.val + 1, h⟩ - u t = v ⟨t.val + 1, h⟩ - w ⟨t.val + 1, h⟩) := Iff.rfl

/-- Mutual exclusivity of start-up and shut-down transitions: `v t + w t ≤ 1` at every period. -/
@[expose] def IsStartShutExclusive [One R] [Add R] [LE R] (v w : Fin T → R) : Prop :=
  ∀ t : Fin T, v t + w t ≤ 1

theorem isStartShutExclusive_def [One R] [Add R] [LE R] (v w : Fin T → R) :
    IsStartShutExclusive v w ↔ ∀ t : Fin T, v t + w t ≤ 1 := Iff.rfl

@[grind =] theorem isStartShutExclusive_iff [One R] [Add R] [LE R]
    {v w : Fin T → R} : IsStartShutExclusive v w ↔ ∀ t : Fin T, v t + w t ≤ 1 := Iff.rfl

theorem isStartShutConsistent_const [AddGroup R] (c : R) :
    IsStartShutConsistent (fun _ : Fin T ↦ c) 0 0 := ⟨fun _ ↦ ⟨rfl, rfl⟩, fun _ _ ↦ by simp⟩

/-- **Telescoping transition identity**: under `IsStartShutConsistent u v w`, `u t` equals the
initial status `u 0` plus the cumulative net start-ups over `0 < s ≤ t`. -/
theorem IsStartShutConsistent.eq_initial_add_sum [AddCommGroup R] {u v w : Fin T → R}
    (h : IsStartShutConsistent u v w) (h0 : 0 < T) (t : Fin T) :
    u t = u ⟨0, h0⟩ +
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ 0 < s.val ∧ s.val ≤ t.val), (v s - w s) := by
  obtain ⟨k, hk⟩ := t
  induction k with
  | zero =>
    have hempty : Finset.univ.filter (fun s : Fin T ↦ 0 < s.val ∧ s.val ≤ 0) = ∅ := by
      ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false]; omega
    change u ⟨0, hk⟩ = u ⟨0, h0⟩ +
      ∑ s ∈ Finset.univ.filter (fun s : Fin T ↦ 0 < s.val ∧ s.val ≤ 0), (v s - w s)
    rw [hempty, Finset.sum_empty, add_zero]
  | succ k ih =>
    have hk' : k < T := Nat.lt_of_succ_lt hk
    let sPrev : Finset (Fin T) := Finset.univ.filter fun s : Fin T ↦ 0 < s.val ∧ s.val ≤ k
    let sCurr : Finset (Fin T) := Finset.univ.filter fun s : Fin T ↦ 0 < s.val ∧ s.val ≤ k + 1
    have hnot : (⟨k + 1, hk⟩ : Fin T) ∉ sPrev := by
      simp only [sPrev, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hset : sCurr = insert ⟨k + 1, hk⟩ sPrev := by
      ext s; simp only [sCurr, sPrev, Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_insert, Fin.ext_iff]; omega
    have hstep : u ⟨k + 1, hk⟩ - u ⟨k, hk'⟩ = v ⟨k + 1, hk⟩ - w ⟨k + 1, hk⟩ := h.2 ⟨k, hk'⟩ hk
    have hprev : u ⟨k, hk'⟩ = u ⟨0, h0⟩ + ∑ s ∈ sPrev, (v s - w s) := ih hk'
    calc u ⟨k + 1, hk⟩ = u ⟨k, hk'⟩ + (u ⟨k + 1, hk⟩ - u ⟨k, hk'⟩) := by abel
      _ = (u ⟨0, h0⟩ + ∑ s ∈ sPrev, (v s - w s)) + (v ⟨k + 1, hk⟩ - w ⟨k + 1, hk⟩) := by
          rw [hstep, hprev]
      _ = u ⟨0, h0⟩ + ((v ⟨k + 1, hk⟩ - w ⟨k + 1, hk⟩) + ∑ s ∈ sPrev, (v s - w s)) := by abel
      _ = u ⟨0, h0⟩ + ∑ s ∈ sCurr, (v s - w s) := by rw [hset, Finset.sum_insert hnot]
end Transitions

/-! ### Canonical binary start-up and shut-down indicators -/

section Indicators
variable {T : ℕ} {R : Type*}

section Basic
variable [Zero R] [One R] [DecidableEq R]

/-- Canonical binary start-up indicator of `u`: equals `1` at `t > 0` when `u t = 1` and
`u (t - 1) = 0`, and `0` otherwise. -/
@[expose] def startUpVec (u : Fin T → R) : Fin T → R :=
  fun t ↦ if h : 0 < t.val then
    if u t = 1 ∧ u ⟨t.val - 1, by omega⟩ = 0 then 1 else 0 else 0

theorem startUpVec_def (u : Fin T → R) (t : Fin T) :
    startUpVec u t = if h : 0 < t.val then
      if u t = 1 ∧ u ⟨t.val - 1, by omega⟩ = 0 then 1 else 0 else 0 := rfl

/-- Canonical binary shut-down indicator of `u`: equals `1` at `t > 0` when `u t = 0` and
`u (t - 1) = 1`, and `0` otherwise. -/
@[expose] def shutDownVec (u : Fin T → R) : Fin T → R :=
  fun t ↦ if h : 0 < t.val then
    if u t = 0 ∧ u ⟨t.val - 1, by omega⟩ = 1 then 1 else 0 else 0

theorem shutDownVec_def (u : Fin T → R) (t : Fin T) :
    shutDownVec u t = if h : 0 < t.val then
      if u t = 0 ∧ u ⟨t.val - 1, by omega⟩ = 1 then 1 else 0 else 0 := rfl

@[simp, grind =] theorem startUpVec_zero (u : Fin T → R) (h : 0 < T) :
    startUpVec u ⟨0, h⟩ = 0 := by simp [startUpVec]

@[simp, grind =] theorem shutDownVec_zero (u : Fin T → R) (h : 0 < T) :
    shutDownVec u ⟨0, h⟩ = 0 := by simp [shutDownVec]

@[simp, grind =] theorem startUpVec_succ (u : Fin T → R) {k : ℕ} (hk : k + 1 < T) :
    startUpVec u ⟨k + 1, hk⟩ =
      if u ⟨k + 1, hk⟩ = 1 ∧ u ⟨k, Nat.lt_of_succ_lt hk⟩ = 0 then 1 else 0 := by simp [startUpVec]

@[simp, grind =] theorem shutDownVec_succ (u : Fin T → R) {k : ℕ} (hk : k + 1 < T) :
    shutDownVec u ⟨k + 1, hk⟩ =
      if u ⟨k + 1, hk⟩ = 0 ∧ u ⟨k, Nat.lt_of_succ_lt hk⟩ = 1 then 1 else 0 := by simp [shutDownVec]

theorem startUpVec_binary (u : Fin T → R) (t : Fin T) :
    startUpVec u t = 0 ∨ startUpVec u t = 1 := by unfold startUpVec; split_ifs <;> simp

theorem shutDownVec_binary (u : Fin T → R) (t : Fin T) :
    shutDownVec u t = 0 ∨ shutDownVec u t = 1 := by unfold shutDownVec; split_ifs <;> simp

theorem startUpVec_nonneg [Preorder R] [ZeroLEOneClass R] (u : Fin T → R) (t : Fin T) :
    0 ≤ startUpVec u t := by rcases startUpVec_binary u t with h | h <;> simp [h]

theorem shutDownVec_nonneg [Preorder R] [ZeroLEOneClass R] (u : Fin T → R) (t : Fin T) :
    0 ≤ shutDownVec u t := by rcases shutDownVec_binary u t with h | h <;> simp [h]
end Basic

/-- Canonical start-up and shut-down indicators have zero pointwise product. -/
@[simp] theorem startUpVec_mul_shutDownVec [Semiring R] [Nontrivial R] [DecidableEq R]
    (u : Fin T → R) (t : Fin T) : startUpVec u t * shutDownVec u t = 0 := by
  unfold startUpVec shutDownVec
  split_ifs with h1 h2 h3
  · exact absurd (h2.1.symm.trans h3.1) one_ne_zero
  all_goals simp

/-- Canonical start-up and shut-down indicators satisfy `startUpVec u t + shutDownVec u t ≤ 1`. -/
theorem startUpVec_add_shutDownVec_le_one [Semiring R] [Preorder R] [ZeroLEOneClass R]
    [Nontrivial R] [DecidableEq R] (u : Fin T → R) (t : Fin T) :
    startUpVec u t + shutDownVec u t ≤ 1 := by
  unfold startUpVec shutDownVec
  split_ifs with h1 h2 h3
  · exact absurd (h2.1.symm.trans h3.1) one_ne_zero
  all_goals simp

/-- Canonical start-up and shut-down indicators satisfy `IsStartShutExclusive`. -/
theorem startUpVec_shutDownVec_exclusive [Semiring R] [Preorder R] [ZeroLEOneClass R]
    [Nontrivial R] [DecidableEq R] (u : Fin T → R) :
    IsStartShutExclusive (startUpVec u) (shutDownVec u) := startUpVec_add_shutDownVec_le_one u

/-- For any binary trajectory `u`, `(startUpVec u, shutDownVec u)` is start-up/shut-down
consistent with `u`. -/
theorem startUpVec_shutDownVec_consistent [Ring R] [Nontrivial R] [DecidableEq R]
    {u : Fin T → R} (hu : ∀ t, u t = 0 ∨ u t = 1) :
    IsStartShutConsistent u (startUpVec u) (shutDownVec u) := by
  refine ⟨fun h ↦ ⟨startUpVec_zero u h, shutDownVec_zero u h⟩, fun ⟨k, hk⟩ ht ↦ ?_⟩
  rw [startUpVec_succ u ht, shutDownVec_succ u ht]
  rcases hu ⟨k + 1, ht⟩ with h1 | h1 <;> rcases hu ⟨k, hk⟩ with h0 | h0 <;> simp [h1, h0]

private lemma binary_step_unique [Ring R] [Nontrivial R] [NeZero (2 : R)] [DecidableEq R]
    {a b c d : R} (ha : a = 0 ∨ a = 1) (hb : b = 0 ∨ b = 1) (hc : c = 0 ∨ c = 1)
    (hd : d = 0 ∨ d = 1) (heq : a - b = c - d) (hne : ¬(c = 1 ∧ d = 1)) :
    c = (if a = 1 ∧ b = 0 then 1 else 0) ∧ d = (if a = 0 ∧ b = 1 then 1 else 0) := by
  have hneg1 : (-1 : R) ≠ 1 := fun h ↦ NeZero.ne (2 : R) <| calc
    (2 : R) = 1 + 1 := one_add_one_eq_two.symm
    _ = 1 + (-1) := congrArg (1 + ·) h.symm
    _ = 0 := add_neg_cancel 1
  rcases hc with rfl | rfl <;> rcases hd with rfl | rfl
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp at heq ⊢
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hneg1.symm] at heq ⊢
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hneg1] at heq ⊢
  · exact absurd ⟨rfl, rfl⟩ hne

/-- **Uniqueness of binary start-up and shut-down transitions**: if `u, v, w` are binary over a
nontrivial ring with `2 ≠ 0`, satisfy `IsStartShutConsistent u v w`, and never simultaneously
equal `1`, then `v = startUpVec u` and `w = shutDownVec u`. -/
theorem eq_startUpVec_and_shutDownVec [Ring R] [Nontrivial R] [NeZero (2 : R)] [DecidableEq R]
    {u v w : Fin T → R} (hu : ∀ t, u t = 0 ∨ u t = 1)
    (hv : ∀ t, v t = 0 ∨ v t = 1) (hw : ∀ t, w t = 0 ∨ w t = 1)
    (hcons : IsStartShutConsistent u v w) (hexcl : ∀ t, ¬(v t = 1 ∧ w t = 1)) :
    v = startUpVec u ∧ w = shutDownVec u := by
  have hpoint : ∀ t : Fin T, v t = startUpVec u t ∧ w t = shutDownVec u t := fun ⟨k, hk⟩ ↦ by
    cases k with
    | zero => simp [(hcons.1 hk).1, (hcons.1 hk).2]
    | succ k =>
      have hprev : k < T := Nat.lt_of_succ_lt hk
      rw [startUpVec_succ u hk, shutDownVec_succ u hk]
      exact binary_step_unique (hu ⟨k + 1, hk⟩) (hu ⟨k, hprev⟩) (hv ⟨k + 1, hk⟩) (hw ⟨k + 1, hk⟩)
        (hcons.2 ⟨k, hprev⟩ hk) (hexcl ⟨k + 1, hk⟩)
  exact ⟨funext fun t ↦ (hpoint t).1, funext fun t ↦ (hpoint t).2⟩

/-- **Uniqueness under `IsStartShutExclusive`**: over a strictly ordered ring, `v t + w t ≤ 1`
prevents simultaneous `v t = 1` and `w t = 1`, so any binary consistent pair `(v, w)` equals
`(startUpVec u, shutDownVec u)`. -/
theorem eq_startUpVec_and_shutDownVec_of_exclusive [Ring R] [PartialOrder R]
    [IsStrictOrderedRing R] [DecidableEq R] {u v w : Fin T → R}
    (hu : ∀ t, u t = 0 ∨ u t = 1) (hv : ∀ t, v t = 0 ∨ v t = 1) (hw : ∀ t, w t = 0 ∨ w t = 1)
    (hcons : IsStartShutConsistent u v w) (hexcl : IsStartShutExclusive v w) :
    v = startUpVec u ∧ w = shutDownVec u := by
  have h2ne : NeZero (2 : R) := ⟨ne_of_gt (by
    rw [← one_add_one_eq_two]; exact add_pos zero_lt_one zero_lt_one)⟩
  refine eq_startUpVec_and_shutDownVec hu hv hw hcons fun t ⟨hvt, hwt⟩ ↦ ?_
  have hle := hexcl t; rw [hvt, hwt] at hle
  exact not_lt_of_ge hle (lt_add_of_pos_right 1 zero_lt_one)
end Indicators

/-! ### Backward sliding windows and window sums -/

section Windows
variable {T : ℕ} {R : Type*}

/-- Backward window of length `m` ending at `t : Fin T`, encoded additively as
`{h : Fin T | t.val + 1 ≤ h.val + m ∧ h.val ≤ t.val}`. -/
@[expose] def backwardWindow (T m : ℕ) (t : Fin T) : Finset (Fin T) :=
  Finset.univ.filter fun h : Fin T ↦ t.val + 1 ≤ h.val + m ∧ h.val ≤ t.val

theorem backwardWindow_def (T m : ℕ) (t : Fin T) :
    backwardWindow T m t =
      Finset.univ.filter fun h : Fin T ↦ t.val + 1 ≤ h.val + m ∧ h.val ≤ t.val := rfl

@[simp, grind =] theorem mem_backwardWindow {m : ℕ} {t h : Fin T} :
    h ∈ backwardWindow T m t ↔ t.val + 1 ≤ h.val + m ∧ h.val ≤ t.val := by simp [backwardWindow]

@[simp, grind =] theorem backwardWindow_zero (t : Fin T) : backwardWindow T 0 t = ∅ := by
  ext h; simp only [mem_backwardWindow, Finset.notMem_empty, iff_false]; omega

@[simp, grind =] theorem backwardWindow_one (t : Fin T) : backwardWindow T 1 t = {t} := by
  ext h; simp only [mem_backwardWindow, Finset.mem_singleton, Fin.ext_iff]; omega

theorem backwardWindow_mono {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) (t : Fin T) :
    backwardWindow T m₁ t ⊆ backwardWindow T m₂ t := fun h hh ↦ by
  rw [mem_backwardWindow] at hh ⊢; omega

theorem self_mem_backwardWindow {m : ℕ} (hm : 0 < m) (t : Fin T) :
    t ∈ backwardWindow T m t := by rw [mem_backwardWindow]; omega

section WindowSum
variable [AddCommMonoid R]

/-- Sum of `x` over the backward window of length `m` ending at `t`. -/
@[expose] def windowSum (m : ℕ) (x : Fin T → R) (t : Fin T) : R :=
  ∑ h ∈ backwardWindow T m t, x h

theorem windowSum_def (m : ℕ) (x : Fin T → R) (t : Fin T) :
    windowSum m x t = ∑ h ∈ backwardWindow T m t, x h := rfl

@[simp, grind =] theorem windowSum_zero_len (x : Fin T → R) (t : Fin T) :
    windowSum 0 x t = 0 := by simp [windowSum]

@[simp, grind =] theorem windowSum_one_len (x : Fin T → R) (t : Fin T) :
    windowSum 1 x t = x t := by simp [windowSum]

@[simp, grind =] theorem windowSum_zero (m : ℕ) (t : Fin T) :
    windowSum m (0 : Fin T → R) t = 0 := by simp [windowSum]

@[simp, grind =] theorem windowSum_add (m : ℕ) (x y : Fin T → R) (t : Fin T) :
    windowSum m (x + y) t = windowSum m x t + windowSum m y t := by
  simp [windowSum, Finset.sum_add_distrib]

@[simp, grind =] theorem windowSum_smul {S : Type*} [DistribSMul S R] (m : ℕ) (c : S)
    (x : Fin T → R) (t : Fin T) : windowSum m (c • x) t = c • windowSum m x t := by
  simp [windowSum, Finset.smul_sum]

theorem windowSum_nonneg [PartialOrder R] [IsOrderedAddMonoid R] {m : ℕ} {x : Fin T → R}
    (hx : ∀ h, 0 ≤ x h) (t : Fin T) : 0 ≤ windowSum m x t := Finset.sum_nonneg fun h _ ↦ hx h

theorem windowSum_mono_len [PartialOrder R] [IsOrderedAddMonoid R] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂)
    {x : Fin T → R} (hx : ∀ h, 0 ≤ x h) (t : Fin T) : windowSum m₁ x t ≤ windowSum m₂ x t :=
  Finset.sum_le_sum_of_subset_of_nonneg (backwardWindow_mono hm t) fun h _ _ ↦ hx h

theorem windowSum_mono_val [PartialOrder R] [IsOrderedAddMonoid R] {m : ℕ} {x y : Fin T → R}
    (hxy : ∀ h, x h ≤ y h) (t : Fin T) : windowSum m x t ≤ windowSum m y t :=
  Finset.sum_le_sum fun h _ ↦ hxy h
end WindowSum
end Windows

/-! ### Minimum up-time and minimum down-time window constraints -/

section MinUpDown
variable {T : ℕ} {R : Type*}

/-- Minimum up-time window constraint of length `mUp`: `windowSum mUp v t ≤ u t` at every `t`. -/
@[expose] def IsMinUpWindow [AddCommMonoid R] [LE R] (mUp : ℕ) (u v : Fin T → R) : Prop :=
  ∀ t : Fin T, windowSum mUp v t ≤ u t

theorem isMinUpWindow_def [AddCommMonoid R] [LE R] (mUp : ℕ) (u v : Fin T → R) :
    IsMinUpWindow mUp u v ↔ ∀ t : Fin T, windowSum mUp v t ≤ u t := Iff.rfl

@[grind =] theorem isMinUpWindow_iff [AddCommMonoid R] [LE R] {mUp : ℕ} {u v : Fin T → R} :
    IsMinUpWindow mUp u v ↔ ∀ t : Fin T, windowSum mUp v t ≤ u t := Iff.rfl

/-- Minimum down-time window constraint of length `mDown`:
`windowSum mDown w t ≤ 1 - u t` at every `t`. -/
@[expose] def IsMinDownWindow [AddCommMonoid R] [One R] [Sub R] [LE R] (mDown : ℕ)
    (u w : Fin T → R) : Prop := ∀ t : Fin T, windowSum mDown w t ≤ 1 - u t

theorem isMinDownWindow_def [AddCommMonoid R] [One R] [Sub R] [LE R] (mDown : ℕ)
    (u w : Fin T → R) :
    IsMinDownWindow mDown u w ↔ ∀ t : Fin T, windowSum mDown w t ≤ 1 - u t := Iff.rfl

@[grind =] theorem isMinDownWindow_iff [AddCommMonoid R] [One R] [Sub R] [LE R] {mDown : ℕ}
    {u w : Fin T → R} :
    IsMinDownWindow mDown u w ↔ ∀ t : Fin T, windowSum mDown w t ≤ 1 - u t := Iff.rfl

/-- **Minimum up-time persistence**: if `IsMinUpWindow mUp u v` holds with `0 ≤ v`, `u ≤ 1`, and
`v t₀ = 1`, then `u t = 1` for every `t` with `t₀ ≤ t < t₀ + mUp`. -/
theorem IsMinUpWindow.eq_one_of_startUp_eq_one [AddCommMonoid R] [One R] [PartialOrder R]
    [IsOrderedAddMonoid R] {mUp : ℕ} {u v : Fin T → R} (hup : IsMinUpWindow mUp u v)
    (hv : ∀ h, 0 ≤ v h) (hu : ∀ t, u t ≤ 1) {t₀ t : Fin T} (hv0 : v t₀ = 1)
    (ht_lo : t₀.val ≤ t.val) (ht_hi : t.val < t₀.val + mUp) : u t = 1 := by
  have hmem : t₀ ∈ backwardWindow T mUp t := by rw [mem_backwardWindow]; omega
  have hle : v t₀ ≤ windowSum mUp v t := Finset.single_le_sum (fun h _ ↦ hv h) hmem
  exact le_antisymm (hu t) (by simpa [hv0] using hle.trans (hup t))

/-- **Minimum down-time persistence**: if `IsMinDownWindow mDown u w` holds with `0 ≤ w`, `0 ≤ u`,
and `w t₀ = 1`, then `u t = 0` for every `t` with `t₀ ≤ t < t₀ + mDown`. -/
theorem IsMinDownWindow.eq_zero_of_shutDown_eq_one [AddCommGroup R] [One R] [PartialOrder R]
    [IsOrderedAddMonoid R] {mDown : ℕ} {u w : Fin T → R} (hdown : IsMinDownWindow mDown u w)
    (hw : ∀ h, 0 ≤ w h) (hu : ∀ t, 0 ≤ u t) {t₀ t : Fin T} (hw0 : w t₀ = 1)
    (ht_lo : t₀.val ≤ t.val) (ht_hi : t.val < t₀.val + mDown) : u t = 0 := by
  have hmem : t₀ ∈ backwardWindow T mDown t := by rw [mem_backwardWindow]; omega
  have hle : w t₀ ≤ windowSum mDown w t := Finset.single_le_sum (fun h _ ↦ hw h) hmem
  have h1 : (1 : R) ≤ 1 - u t := by simpa [hw0] using hle.trans (hdown t)
  have hu0 : u t ≤ 0 := by simpa [add_sub_cancel] using add_le_add_left h1 (u t)
  exact le_antisymm hu0 (hu t)

/-- **Cumulative active-duration lower bound**: starting up at `t₀` under `IsMinUpWindow mUp u v`
guarantees total active time at least `min mUp (T - t₀)`. -/
theorem IsMinUpWindow.sum_ge_min_of_startUp_eq_one [Semiring R] [PartialOrder R]
    [IsOrderedAddMonoid R] {mUp : ℕ} {u v : Fin T → R} (hup : IsMinUpWindow mUp u v)
    (hv : ∀ h, 0 ≤ v h) (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1) {t₀ : Fin T}
    (hv0 : v t₀ = 1) : ((min mUp (T - t₀.val) : ℕ) : R) ≤ ∑ t : Fin T, u t := by
  let S : Finset (Fin T) :=
    Finset.univ.filter fun t : Fin T ↦ t₀.val ≤ t.val ∧ t.val < t₀.val + mUp
  have hS_val : ∀ t ∈ S, u t = 1 := fun t ht ↦ by
    rw [Finset.mem_filter] at ht; exact hup.eq_one_of_startUp_eq_one hv hu1 hv0 ht.2.1 ht.2.2
  have hS_card : S.card = min mUp (T - t₀.val) := by
    have hinj : (Finset.range (min mUp (T - t₀.val))).card = S.card :=
      Finset.card_bij (fun k hk ↦ ⟨t₀.val + k, by rw [Finset.mem_range] at hk; omega⟩)
        (fun k hk ↦ by
          rw [Finset.mem_range] at hk
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]; omega)
        (fun _ _ _ _ heq ↦ by simpa [Fin.ext_iff] using heq)
        (fun t ht ↦ by
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at ht
          exact ⟨t.val - t₀.val, by rw [Finset.mem_range]; omega, by ext; dsimp; omega⟩)
    rw [← hinj, Finset.card_range]
  have hsum_S : ∑ t ∈ S, u t = (S.card : R) := by
    calc ∑ t ∈ S, u t = ∑ _t ∈ S, (1 : R) := Finset.sum_congr rfl hS_val
      _ = (S.card : R) := by simp
  simpa [hsum_S, hS_card] using Finset.sum_le_univ_sum_of_nonneg hu0 (s := S)

/-- **Interior active-duration lower bound**: when `t₀ + mUp ≤ T`, a start-up at `t₀` under
`IsMinUpWindow mUp u v` guarantees total active time at least `mUp`. -/
theorem IsMinUpWindow.sum_ge_of_interior_startUp [Semiring R] [PartialOrder R]
    [IsOrderedAddMonoid R] {mUp : ℕ} {u v : Fin T → R} (hup : IsMinUpWindow mUp u v)
    (hv : ∀ h, 0 ≤ v h) (hu0 : ∀ t, 0 ≤ u t) (hu1 : ∀ t, u t ≤ 1) {t₀ : Fin T}
    (hv0 : v t₀ = 1) (hint : t₀.val + mUp ≤ T) : (mUp : R) ≤ ∑ t : Fin T, u t := by
  simpa [Nat.min_eq_left (show mUp ≤ T - t₀.val by omega)] using
    hup.sum_ge_min_of_startUp_eq_one hv hu0 hu1 hv0

/-- Window packing for start-ups: `IsMinUpWindow mUp u v` and `u ≤ 1` imply
`windowSum mUp v t ≤ 1`. -/
theorem IsMinUpWindow.windowSum_le_one [AddCommMonoid R] [One R] [Preorder R]
    {mUp : ℕ} {u v : Fin T → R} (hup : IsMinUpWindow mUp u v) (hu : ∀ t, u t ≤ 1) (t : Fin T) :
    windowSum mUp v t ≤ 1 := (hup t).trans (hu t)

/-- Window packing for shut-downs: `IsMinDownWindow mDown u w` and `0 ≤ u` imply
`windowSum mDown w t ≤ 1`. -/
theorem IsMinDownWindow.windowSum_le_one [AddCommGroup R] [One R] [Preorder R]
    [IsOrderedAddMonoid R] {mDown : ℕ} {u w : Fin T → R} (hdown : IsMinDownWindow mDown u w)
    (hu : ∀ t, 0 ≤ u t) (t : Fin T) : windowSum mDown w t ≤ 1 :=
  (hdown t).trans (sub_le_self 1 (hu t))

/-- **Monotonicity of minimum up-time constraints**: `m₁ ≤ m₂` relaxes `IsMinUpWindow` for
nonnegative start-up vectors. -/
theorem IsMinUpWindow.mono [AddCommMonoid R] [PartialOrder R] [IsOrderedAddMonoid R]
    {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {u v : Fin T → R} (hup : IsMinUpWindow m₂ u v)
    (hv : ∀ h, 0 ≤ v h) : IsMinUpWindow m₁ u v := fun t ↦ (windowSum_mono_len hm hv t).trans (hup t)

/-- **Monotonicity of minimum down-time constraints**: `m₁ ≤ m₂` relaxes `IsMinDownWindow` for
nonnegative shut-down vectors. -/
theorem IsMinDownWindow.mono [AddCommMonoid R] [One R] [Sub R] [PartialOrder R]
    [IsOrderedAddMonoid R] {m₁ m₂ : ℕ} (hm : m₁ ≤ m₂) {u w : Fin T → R}
    (hdown : IsMinDownWindow m₂ u w) (hw : ∀ h, 0 ≤ w h) : IsMinDownWindow m₁ u w :=
  fun t ↦ (windowSum_mono_len hm hw t).trans (hdown t)

theorem isMinUpWindow_zero [AddCommMonoid R] [Preorder R] (mUp : ℕ) :
    IsMinUpWindow mUp (0 : Fin T → R) 0 := fun _ ↦ by simp

theorem isMinDownWindow_zero [AddCommGroup R] [One R] [Preorder R] [ZeroLEOneClass R]
    (mDown : ℕ) : IsMinDownWindow mDown (0 : Fin T → R) 0 := fun _ ↦ by simp

theorem isMinUpWindow_one [AddCommMonoid R] [One R] [Preorder R] [ZeroLEOneClass R]
    (mUp : ℕ) : IsMinUpWindow mUp (fun _ : Fin T ↦ (1 : R)) 0 := fun _ ↦ by simp

theorem isMinDownWindow_one [AddCommGroup R] [One R] [Preorder R] (mDown : ℕ) :
    IsMinDownWindow mDown (fun _ : Fin T ↦ (1 : R)) 0 := fun _ ↦ by simp
end MinUpDown

/-! ### Contiguous block schedules -/

section BlockIndicator
variable {T : ℕ} {R : Type*}

/-- Contiguous active-block indicator on `[a, b)`: equals `1` for `a ≤ t.val < b` and `0`
otherwise. -/
@[expose] def blockIndicator [Zero R] [One R] (a b : ℕ) : Fin T → R :=
  fun t ↦ if a ≤ t.val ∧ t.val < b then 1 else 0

theorem blockIndicator_def [Zero R] [One R] (a b : ℕ) :
    (blockIndicator a b : Fin T → R) = fun t ↦ if a ≤ t.val ∧ t.val < b then 1 else 0 := rfl

@[simp, grind =] theorem blockIndicator_apply [Zero R] [One R] (a b : ℕ) (t : Fin T) :
    (blockIndicator a b t : R) = if a ≤ t.val ∧ t.val < b then 1 else 0 := rfl

theorem blockIndicator_binary [Zero R] [One R] (a b : ℕ) (t : Fin T) :
    (blockIndicator a b t : R) = 0 ∨ (blockIndicator a b t : R) = 1 := by
  unfold blockIndicator; split_ifs <;> simp

theorem blockIndicator_nonneg [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] (a b : ℕ)
    (t : Fin T) : (0 : R) ≤ blockIndicator a b t := by rw [blockIndicator_apply]; split_ifs <;> simp

theorem blockIndicator_le_one [Zero R] [One R] [Preorder R] [ZeroLEOneClass R] (a b : ℕ)
    (t : Fin T) : (blockIndicator a b t : R) ≤ 1 := by rw [blockIndicator_apply]; split_ifs <;> simp

/-- Canonical start-up vector of `blockIndicator a b`: equals `1` only at `t.val = a` when
`0 < a < b`. -/
@[simp, grind =] theorem startUpVec_blockIndicator [Zero R] [One R] [NeZero (1 : R)] [DecidableEq R]
    (a b : ℕ) (t : Fin T) : startUpVec (blockIndicator (T := T) (R := R) a b) t =
      if 0 < a ∧ t.val = a ∧ a < b then 1 else 0 := by
  have h10 : (1 : R) ≠ 0 := NeZero.ne 1
  rcases t with ⟨k, hk⟩
  cases k with
  | zero => rw [startUpVec_zero]; simp [show ¬(0 < a ∧ (0 : ℕ) = a ∧ a < b) by omega]
  | succ k =>
    rw [startUpVec_succ]; simp only [blockIndicator_apply]
    by_cases hcond : 0 < a ∧ k + 1 = a ∧ a < b
    · simp [hcond, show ¬(a ≤ k ∧ k < b) by omega]
    · by_cases h1 : a ≤ k + 1 ∧ k + 1 < b
      · simp [hcond, h1, show a ≤ k ∧ k < b by omega, h10]
      · simp [hcond, h1, h10.symm]

/-- Canonical shut-down vector of `blockIndicator a b`: equals `1` only at `t.val = b` when
`a < b`. -/
@[simp, grind =] theorem shutDownVec_blockIndicator [Zero R] [One R] [NeZero (1 : R)]
    [DecidableEq R] (a b : ℕ) (t : Fin T) : shutDownVec (blockIndicator (T := T) (R := R) a b) t =
      if a < b ∧ t.val = b then 1 else 0 := by
  have h10 : (1 : R) ≠ 0 := NeZero.ne 1
  rcases t with ⟨k, hk⟩
  cases k with
  | zero => rw [shutDownVec_zero]; simp [show ¬(a < b ∧ (0 : ℕ) = b) by omega]
  | succ k =>
    rw [shutDownVec_succ]; simp only [blockIndicator_apply]
    by_cases hcond : a < b ∧ k + 1 = b
    · simp [hcond, show a ≤ k ∧ k < b by omega]
    · by_cases h0 : a ≤ k ∧ k < b
      · simp [hcond, show a ≤ k + 1 ∧ k + 1 < b by omega, h0, h10]
      · simp [hcond, h0, h10.symm]

private lemma sum_indicator_eq_ite [AddCommMonoid R] [One R] (S : Finset (Fin T))
    (p : Fin T → Prop) [DecidablePred p] (c : Fin T) (hp : ∀ x, p x ↔ x = c) :
    (∑ x ∈ S, if p x then (1 : R) else 0) = if c ∈ S then 1 else 0 := by
  have heq : (∑ x ∈ S, if p x then (1 : R) else 0) = ∑ x ∈ S, if x = c then (1 : R) else 0 :=
    Finset.sum_congr rfl fun x _ ↦ by simp [hp x]
  rw [heq, Finset.sum_ite_eq']

/-- A contiguous block `[a, b)` satisfies `IsMinUpWindow mUp` with its canonical start-up vector
whenever `a = 0`, `b ≤ a`, `a + mUp ≤ b`, or `T ≤ b`. -/
theorem blockIndicator_isMinUpWindow [Semiring R] [PartialOrder R]
    [ZeroLEOneClass R] [Nontrivial R] [DecidableEq R] {a b mUp : ℕ}
    (h : a = 0 ∨ b ≤ a ∨ a + mUp ≤ b ∨ T ≤ b) :
    IsMinUpWindow mUp (blockIndicator (T := T) (R := R) a b)
      (startUpVec (blockIndicator (T := T) (R := R) a b)) := by
  intro t; rw [windowSum_def]; simp only [startUpVec_blockIndicator]
  by_cases ha : 0 < a ∧ a < b ∧ a < T
  · rcases ha with ⟨ha0, hab, haT⟩; let tA : Fin T := ⟨a, haT⟩
    rw [sum_indicator_eq_ite _ _ tA fun x ↦ by simp [tA, Fin.ext_iff, ha0, hab]]
    split_ifs with hmem
    · rw [mem_backwardWindow] at hmem
      have hmem1 : t.val + 1 ≤ a + mUp := hmem.1; have hmem2 : a ≤ t.val := hmem.2
      have ht_in : a ≤ t.val ∧ t.val < b := by
        rcases h with rfl | hba | hlen | hT
        · omega
        · omega
        · exact ⟨hmem2, by omega⟩
        · exact ⟨hmem2, lt_of_lt_of_le t.isLt hT⟩
      simp [blockIndicator_apply, ht_in]
    · exact blockIndicator_nonneg a b t
  · have hzero :
        ∑ x ∈ backwardWindow T mUp t, (if 0 < a ∧ x.val = a ∧ a < b then (1 : R) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        simp [show ¬(0 < a ∧ x.val = a ∧ a < b) from fun hc ↦ ha ⟨hc.1, hc.2.2, hc.2.1 ▸ x.isLt⟩]
    rw [hzero]; exact blockIndicator_nonneg a b t

/-- Every single contiguous block `[a, b)` satisfies `IsMinDownWindow mDown` with its canonical
shut-down vector for every `mDown : ℕ`, since the unit never restarts after shutting down at `b`. -/
theorem blockIndicator_isMinDownWindow [Ring R] [PartialOrder R] [IsOrderedAddMonoid R]
    [ZeroLEOneClass R] [Nontrivial R] [DecidableEq R] (a b mDown : ℕ) :
    IsMinDownWindow mDown (blockIndicator (T := T) (R := R) a b)
      (shutDownVec (blockIndicator (T := T) (R := R) a b)) := by
  intro t; rw [windowSum_def]; simp only [shutDownVec_blockIndicator]
  by_cases hb : a < b ∧ b < T
  · rcases hb with ⟨hab, hbT⟩; let tB : Fin T := ⟨b, hbT⟩
    rw [sum_indicator_eq_ite _ _ tB fun x ↦ by simp [tB, Fin.ext_iff, hab]]
    split_ifs with hmem
    · rw [mem_backwardWindow] at hmem; have hmem2 : b ≤ t.val := hmem.2
      simp [blockIndicator_apply, show ¬(a ≤ t.val ∧ t.val < b) by omega]
    · exact sub_nonneg.mpr (blockIndicator_le_one a b t)
  · have hzero :
        ∑ x ∈ backwardWindow T mDown t, (if a < b ∧ x.val = b then (1 : R) else 0) = 0 :=
      Finset.sum_eq_zero fun x _ ↦ by
        simp [show ¬(a < b ∧ x.val = b) from fun hc ↦ hb ⟨hc.1, hc.2 ▸ x.isLt⟩]
    rw [hzero]; exact sub_nonneg.mpr (blockIndicator_le_one a b t)
end BlockIndicator

/-! ### Polyhedral convexity of the continuous relaxation -/

section Convexity
variable {T : ℕ} {𝕜 R : Type*}

/-- The set of transition-consistent triples `(u, v, w)` is convex over any ordered semiring acting
linearly on `R`. -/
theorem convex_isStartShutConsistent [Semiring 𝕜] [PartialOrder 𝕜] [AddCommGroup R] [Module 𝕜 R] :
    Convex 𝕜
      {p : (Fin T → R) × (Fin T → R) × (Fin T → R) | IsStartShutConsistent p.1 p.2.1 p.2.2} := by
  rintro ⟨u₁, v₁, w₁⟩ h₁ ⟨u₂, v₂, w₂⟩ h₂ a b _ _ _
  change IsStartShutConsistent u₁ v₁ w₁ at h₁; change IsStartShutConsistent u₂ v₂ w₂ at h₂
  refine ⟨fun h0 ↦ ⟨?_, ?_⟩, fun t ht ↦ ?_⟩
  · change a • v₁ ⟨0, h0⟩ + b • v₂ ⟨0, h0⟩ = 0
    rw [(h₁.1 h0).1, (h₂.1 h0).1, smul_zero, smul_zero, add_zero]
  · change a • w₁ ⟨0, h0⟩ + b • w₂ ⟨0, h0⟩ = 0
    rw [(h₁.1 h0).2, (h₂.1 h0).2, smul_zero, smul_zero, add_zero]
  · change (a • u₁ ⟨t.val + 1, ht⟩ + b • u₂ ⟨t.val + 1, ht⟩) - (a • u₁ t + b • u₂ t) =
      (a • v₁ ⟨t.val + 1, ht⟩ + b • v₂ ⟨t.val + 1, ht⟩) -
        (a • w₁ ⟨t.val + 1, ht⟩ + b • w₂ ⟨t.val + 1, ht⟩)
    calc (a • u₁ ⟨t.val + 1, ht⟩ + b • u₂ ⟨t.val + 1, ht⟩) - (a • u₁ t + b • u₂ t)
        = a • (u₁ ⟨t.val + 1, ht⟩ - u₁ t) + b • (u₂ ⟨t.val + 1, ht⟩ - u₂ t) := by
            rw [smul_sub, smul_sub]; abel
      _ = a • (v₁ ⟨t.val + 1, ht⟩ - w₁ ⟨t.val + 1, ht⟩) +
            b • (v₂ ⟨t.val + 1, ht⟩ - w₂ ⟨t.val + 1, ht⟩) := by rw [h₁.2 t ht, h₂.2 t ht]
      _ = (a • v₁ ⟨t.val + 1, ht⟩ + b • v₂ ⟨t.val + 1, ht⟩) -
            (a • w₁ ⟨t.val + 1, ht⟩ + b • w₂ ⟨t.val + 1, ht⟩) := by rw [smul_sub, smul_sub]; abel

/-- The set of pairs `(u, v)` satisfying `IsMinUpWindow mUp u v` is convex. -/
theorem convex_isMinUpWindow [Semiring 𝕜] [PartialOrder 𝕜] [AddCommMonoid R] [PartialOrder R]
    [IsOrderedAddMonoid R] [Module 𝕜 R] [PosSMulMono 𝕜 R] (mUp : ℕ) :
    Convex 𝕜 {p : (Fin T → R) × (Fin T → R) | IsMinUpWindow mUp p.1 p.2} := by
  rintro ⟨u₁, v₁⟩ h₁ ⟨u₂, v₂⟩ h₂ a b ha hb _ t
  change windowSum mUp (a • v₁ + b • v₂) t ≤ a • u₁ t + b • u₂ t
  rw [windowSum_add, windowSum_smul, windowSum_smul]
  exact add_le_add (smul_le_smul_of_nonneg_left (h₁ t) ha) (smul_le_smul_of_nonneg_left (h₂ t) hb)

/-- The set of pairs `(u, w)` satisfying `IsMinDownWindow mDown u w` is convex. -/
theorem convex_isMinDownWindow [Semiring 𝕜] [PartialOrder 𝕜] [AddCommGroup R] [One R]
    [PartialOrder R] [IsOrderedAddMonoid R] [Module 𝕜 R] [PosSMulMono 𝕜 R] (mDown : ℕ) :
    Convex 𝕜 {p : (Fin T → R) × (Fin T → R) | IsMinDownWindow mDown p.1 p.2} := by
  rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ a b ha hb hab t
  change windowSum mDown (a • w₁ + b • w₂) t ≤ 1 - (a • u₁ t + b • u₂ t)
  rw [windowSum_add, windowSum_smul, windowSum_smul]
  calc a • windowSum mDown w₁ t + b • windowSum mDown w₂ t
      ≤ a • (1 - u₁ t) + b • (1 - u₂ t) :=
          add_le_add (smul_le_smul_of_nonneg_left (h₁ t) ha) (smul_le_smul_of_nonneg_left (h₂ t) hb)
    _ = (a • (1 : R) + b • (1 : R)) - (a • u₁ t + b • u₂ t) := by rw [smul_sub, smul_sub]; abel
    _ = 1 - (a • u₁ t + b • u₂ t) := by rw [← add_smul, hab, one_smul]
end Convexity

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness on `Fin 3 → ℤ`: `[0, 1, 1]` with its canonical transition vectors satisfies
`IsStartShutConsistent`, `IsMinUpWindow 2`, and `IsMinDownWindow 1`. -/
theorem exists_nontrivial_minUpDown_feasible :
    ∃ (u v w : Fin 3 → ℤ), Nontrivial (Fin 3 → ℤ) ∧
      IsStartShutConsistent u v w ∧ IsMinUpWindow 2 u v ∧ IsMinDownWindow 1 u w :=
  ⟨blockIndicator 1 3, startUpVec (blockIndicator 1 3), shutDownVec (blockIndicator 1 3),
    inferInstance, startUpVec_shutDownVec_consistent (blockIndicator_binary 1 3),
    blockIndicator_isMinUpWindow (Or.inr (Or.inr (Or.inl (by omega)))),
    blockIndicator_isMinDownWindow 1 3 1⟩

/-- Negative witness on `Fin 3 → ℤ`: `[0, 1, 0]` with its canonical start-up vector violates
`IsMinUpWindow 2`. -/
theorem exists_nontrivial_minUp_infeasible :
    ∃ (u v : Fin 3 → ℤ), Nontrivial (Fin 3 → ℤ) ∧ ¬ IsMinUpWindow 2 u v := by
  refine ⟨blockIndicator 1 2, startUpVec (blockIndicator 1 2), inferInstance, fun hup ↦ ?_⟩
  have h1 : (blockIndicator (T := 3) (R := ℤ) 1 2) ⟨2, by omega⟩ = 1 :=
    hup.eq_one_of_startUp_eq_one (startUpVec_nonneg _) (blockIndicator_le_one 1 2)
      (t₀ := ⟨1, by omega⟩) (by simp) (by decide) (by decide)
  have h0 : (blockIndicator (T := 3) (R := ℤ) 1 2) ⟨2, by omega⟩ = 0 := by
    simp [blockIndicator_apply]
  omega

/-- Combined nontrivial positive and negative separation witness for `IsMinUpWindow` on
`Fin 3 → ℤ`. -/
theorem exists_nontrivial_minUpWindow_separation :
    ∃ (u₁ v₁ u₂ v₂ : Fin 3 → ℤ),
      Nontrivial (Fin 3 → ℤ) ∧ IsMinUpWindow 2 u₁ v₁ ∧ ¬ IsMinUpWindow 2 u₂ v₂ := by
  obtain ⟨u₁, v₁, _, hnt, _, hfeas, _⟩ := exists_nontrivial_minUpDown_feasible
  obtain ⟨u₂, v₂, _, hinfeas⟩ := exists_nontrivial_minUp_infeasible
  exact ⟨u₁, v₁, u₂, v₂, hnt, hfeas, hinfeas⟩
end Witnesses

end PaperLib.UnitCommitment
