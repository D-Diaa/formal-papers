module

public import PaperLib.Optimization.Scheduling.ParallelBatch
public import Mathlib.Data.Finset.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Data.List.Sort
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Condotta Parallel-Batch Deadline Feasibility Algorithm

Reusable Layer 3 algorithm and exact correctness theory for the Condotta–Knust–Shakhlevich (2010)
deadline-feasibility procedure on a bounded single parallel-batching machine with equal batch
processing times, release dates, and deadlines ($1 \mid p\text{-batch},\, b \le N,\, r_j,\,
p_j = \delta,\, d_j \mid -$):

- **Forbidden intervals and dual boundary operators**: `Scheduling.InForbidden`, forward interval
  skipping `Scheduling.skipF`, backward deadline tightening `Scheduling.backF`, Galois adjunctions
  outside forbidden intervals (`Scheduling.skipF_le_iff_of_not_inForbidden`,
  `Scheduling.le_backF_iff_of_not_inForbidden`), and valid forbidden-interval invariants
  (`Scheduling.IsForbiddenIntervalValid`).
- **Batch bottleneck obstruction**: cardinality counting of full Earliest-Deadline-First (EDF)
  batches yields both valid forbidden intervals `(D - δ, R)` and direct infeasibility certificates.
- **Condotta feasibility algorithm**: `Scheduling.condottaFindFeasible` and iteration counter
  `Scheduling.condottaSteps`, proving full soundness (`Scheduling.condottaFindFeasible_spec`),
  completeness (`Scheduling.isSome_condottaFindFeasible_iff_exists_isDeadlineFeasible`), and the
  quadratic iteration bound `Scheduling.condottaSteps_le_sq` via strict reduction of surviving
  points in `Scheduling.canonicalGrid`.
- **Non-vacuity and sharpness witnesses**: concrete positive, infeasible, and interval-refining
  witnesses on `Fin 3` and `Fin 2`.

## Main declarations

- `Scheduling.InForbidden`, `Scheduling.skipF`, `Scheduling.backF`, `Scheduling.bwdStep`,
  `Scheduling.IsForbiddenIntervalValid`.
- `Scheduling.condottaFindFeasible`, `Scheduling.condottaSteps`,
  `Scheduling.condottaFindFeasible_spec`,
  `Scheduling.isSome_condottaFindFeasible_iff_exists_isDeadlineFeasible`,
  `Scheduling.condottaSteps_le_sq`.
-/

public section

namespace Scheduling

/-! ### Forbidden open intervals and forward/backward boundary operators -/

section ForbiddenIntervals

/-- `InForbidden F t` holds when `t` lies strictly inside some open interval `(a, b) ∈ F`. -/
@[expose] def InForbidden (F : List (ℝ × ℝ)) (t : ℝ) : Prop :=
  ∃ iv ∈ F, iv.1 < t ∧ t < iv.2

lemma inForbidden_def (F : List (ℝ × ℝ)) (t : ℝ) :
    InForbidden F t = ∃ iv ∈ F, iv.1 < t ∧ t < iv.2 := rfl

@[simp, grind =]
lemma inForbidden_iff (F : List (ℝ × ℝ)) (t : ℝ) :
    InForbidden F t ↔ ∃ iv ∈ F, iv.1 < t ∧ t < iv.2 := Iff.rfl

lemma not_inForbidden_nil (t : ℝ) : ¬ InForbidden [] t := by
  simp

private lemma iterate_eq_self_of_eq {α : Type*} {f : α → α} {x : α} (hx : f x = x) :
    ∀ k : ℕ, f^[k] x = x
  | 0 => rfl
  | k + 1 => by rw [Function.iterate_succ_apply, hx, iterate_eq_self_of_eq hx k]

private lemma countP_le_of_imp {α : Type*} (p q : α → Bool) :
    ∀ {L : List α}, (∀ y ∈ L, p y = true → q y = true) → L.countP p ≤ L.countP q
  | [], _ => le_rfl
  | a :: L, himp => by
    have ih := countP_le_of_imp p q fun y hy ↦ himp y (List.mem_cons_of_mem a hy)
    have ha : p a = true → q a = true := himp a (by simp)
    have hstep : (if p a = true then 1 else 0) ≤ if q a = true then 1 else 0 := by
      cases hp : p a <;> cases hq : q a <;> simp_all
    simp only [List.countP_cons]
    omega

private lemma countP_lt_of_imp {α : Type*} (p q : α → Bool) :
    ∀ {L : List α} {x : α}, x ∈ L → q x = true → p x = false →
      (∀ y ∈ L, p y = true → q y = true) → L.countP p < L.countP q
  | [], _, hx, _, _, _ => by simp at hx
  | a :: L, x, hx, hqx, hpx, himp => by
    have himpL : ∀ y ∈ L, p y = true → q y = true :=
      fun y hy ↦ himp y (List.mem_cons_of_mem a hy)
    rcases List.mem_cons.mp hx with rfl | hxL
    · have hle := countP_le_of_imp p q himpL
      simp only [List.countP_cons, hpx, hqx, Bool.false_eq_true, ↓reduceIte]
      omega
    · have hlt := countP_lt_of_imp p q hxL hqx hpx himpL
      have ha : p a = true → q a = true := himp a (by simp)
      have hstep : (if p a = true then 1 else 0) ≤ if q a = true then 1 else 0 := by
        cases hp : p a <;> cases hq : q a <;> simp_all
      simp only [List.countP_cons]
      omega

private noncomputable def skipFold (t : ℝ) (F : List (ℝ × ℝ)) : ℝ :=
  F.foldl (fun acc iv ↦ @ite _ (iv.1 < acc ∧ acc < iv.2) (Classical.propDecidable _) iv.2 acc) t

private lemma le_skipFold (t : ℝ) (F : List (ℝ × ℝ)) : t ≤ skipFold t F := by
  induction F generalizing t with
  | nil => exact le_rfl
  | cons iv rest ih =>
    dsimp [skipFold]
    split_ifs with h
    · exact h.2.le.trans (ih iv.2)
    · exact ih t

private lemma skipFold_le_of_not_inForbidden {t u : ℝ} {F : List (ℝ × ℝ)}
    (hle : t ≤ u) (hu : ¬ InForbidden F u) : skipFold t F ≤ u := by
  induction F generalizing t with
  | nil => exact hle
  | cons iv rest ih =>
    have hu' : ¬ InForbidden rest u := fun ⟨jv, hjv, h1, h2⟩ ↦
      hu ⟨jv, List.mem_cons_of_mem iv hjv, h1, h2⟩
    have hniv : ¬ (iv.1 < u ∧ u < iv.2) := fun h ↦ hu ⟨iv, by simp, h⟩
    dsimp [skipFold]
    split_ifs with h
    · exact ih (by by_contra hlt; exact hniv ⟨lt_of_lt_of_le h.1 hle, not_le.mp hlt⟩) hu'
    · exact ih hle hu'

private lemma skipFold_eq_or_mem_snd (t : ℝ) (F : List (ℝ × ℝ)) :
    skipFold t F = t ∨ ∃ iv ∈ F, skipFold t F = iv.2 := by
  induction F generalizing t with
  | nil => exact Or.inl rfl
  | cons iv rest ih =>
    dsimp [skipFold]
    split_ifs with h
    · rcases ih iv.2 with heq | ⟨jv, hjv, heq⟩
      · exact Or.inr ⟨iv, by simp, heq⟩
      · exact Or.inr ⟨jv, List.mem_cons_of_mem iv hjv, heq⟩
    · rcases ih t with heq | ⟨jv, hjv, heq⟩
      · exact Or.inl heq
      · exact Or.inr ⟨jv, List.mem_cons_of_mem iv hjv, heq⟩

private lemma lt_skipFold_of_inForbidden {t : ℝ} {F : List (ℝ × ℝ)}
    (ht : InForbidden F t) : t < skipFold t F := by
  induction F generalizing t with
  | nil => simp at ht
  | cons iv rest ih =>
    dsimp [skipFold]
    split_ifs with h
    · exact lt_of_lt_of_le h.2 (le_skipFold iv.2 rest)
    · rcases ht with ⟨jv, hjv, hj1, hj2⟩
      rcases List.mem_cons.mp hjv with rfl | hjv'
      · exact absurd ⟨hj1, hj2⟩ h
      · exact ih ⟨jv, hjv', hj1, hj2⟩

private noncomputable def countRight (F : List (ℝ × ℝ)) (t : ℝ) : ℕ :=
  F.countP fun iv ↦ @decide (t < iv.2) (Classical.propDecidable _)

private lemma countRight_le (F : List (ℝ × ℝ)) (t : ℝ) : countRight F t ≤ F.length :=
  List.countP_le_length

private lemma not_inForbidden_of_countRight_zero {F : List (ℝ × ℝ)} {t : ℝ}
    (hc : countRight F t = 0) : ¬ InForbidden F t := by
  intro ⟨iv, hiv, _, h2⟩
  have hpos : 0 < countRight F t := by
    rw [countRight, List.countP_pos_iff]
    exact ⟨iv, hiv, by simp only [decide_eq_true_eq]; exact h2⟩
  omega

private lemma countRight_skipFold_lt {t : ℝ} {F : List (ℝ × ℝ)}
    (ht : InForbidden F t) : countRight F (skipFold t F) < countRight F t := by
  have hlt := lt_skipFold_of_inForbidden ht
  rcases skipFold_eq_or_mem_snd t F with heq | ⟨iv₀, hiv₀, heq⟩
  · exact absurd heq (ne_of_gt hlt)
  · refine countP_lt_of_imp _ _ hiv₀ ?_ ?_ fun jv _ hj ↦ ?_
    · simp only [decide_eq_true_eq]; linarith
    · simp only [decide_eq_false_iff_not]; rw [heq]; exact lt_irrefl _
    · simp only [decide_eq_true_eq] at hj ⊢; exact lt_trans hlt hj

/-- Forward interval skipper: returns the least time `≥ t` not strictly inside any interval of
`F`. -/
noncomputable def skipF (F : List (ℝ × ℝ)) (t : ℝ) : ℝ :=
  (fun u ↦ skipFold u F)^[F.length] t

/-- `t ≤ skipF F t`. -/
lemma le_skipF (F : List (ℝ × ℝ)) (t : ℝ) : t ≤ skipF F t := by
  change t ≤ (fun v ↦ skipFold v F)^[F.length] t
  have hiter : ∀ k u, u ≤ (fun v ↦ skipFold v F)^[k] u := by
    intro k
    induction k with
    | zero => intro u; exact le_rfl
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply]
      exact (le_skipFold u F).trans (ih (skipFold u F))
  exact hiter F.length t

/-- `skipF F t` is never strictly inside any interval of `F`. -/
lemma not_inForbidden_skipF (F : List (ℝ × ℝ)) (t : ℝ) : ¬ InForbidden F (skipF F t) := by
  change ¬ InForbidden F ((fun v ↦ skipFold v F)^[F.length] t)
  have hiter : ∀ k u, countRight F u ≤ k →
      ¬ InForbidden F ((fun v ↦ skipFold v F)^[k] u) := by
    intro k
    induction k with
    | zero =>
      intro u hc
      exact not_inForbidden_of_countRight_zero (Nat.eq_zero_of_le_zero hc)
    | succ k ih =>
      intro u hc
      by_cases hu : InForbidden F u
      · rw [Function.iterate_succ_apply]
        exact ih (skipFold u F) (Nat.le_of_lt_succ (lt_of_lt_of_le (countRight_skipFold_lt hu) hc))
      · have hfix : skipFold u F = u :=
          le_antisymm (skipFold_le_of_not_inForbidden le_rfl hu) (le_skipFold u F)
        rw [iterate_eq_self_of_eq hfix]
        exact hu
  exact hiter F.length t (countRight_le F t)

/-- If `t ≤ u` and `¬ InForbidden F u`, then `skipF F t ≤ u`. -/
lemma skipF_le_of_not_inForbidden {F : List (ℝ × ℝ)} {t u : ℝ}
    (hle : t ≤ u) (hu : ¬ InForbidden F u) : skipF F t ≤ u := by
  change (fun w ↦ skipFold w F)^[F.length] t ≤ u
  have hiter : ∀ k v, v ≤ u → (fun w ↦ skipFold w F)^[k] v ≤ u := by
    intro k
    induction k with
    | zero => exact fun _ h ↦ h
    | succ k ih =>
      intro v hv
      rw [Function.iterate_succ_apply]
      exact ih (skipFold v F) (skipFold_le_of_not_inForbidden hv hu)
  exact hiter F.length t hle

/-- Galois equivalence for `skipF`: when `¬ InForbidden F u`, `skipF F t ≤ u ↔ t ≤ u`. -/
lemma skipF_le_iff_of_not_inForbidden {F : List (ℝ × ℝ)} {t u : ℝ} (hu : ¬ InForbidden F u) :
    skipF F t ≤ u ↔ t ≤ u :=
  ⟨fun h ↦ (le_skipF F t).trans h, fun h ↦ skipF_le_of_not_inForbidden h hu⟩

/-- Monotonicity of `skipF F`. -/
lemma skipF_mono {F : List (ℝ × ℝ)} {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    skipF F t₁ ≤ skipF F t₂ :=
  skipF_le_of_not_inForbidden (h.trans (le_skipF F t₂)) (not_inForbidden_skipF F t₂)

/-- `skipF F t` equals either `t` or the right endpoint `iv.2` of some interval `iv ∈ F`. -/
lemma skipF_eq_or_mem_snd (F : List (ℝ × ℝ)) (t : ℝ) :
    skipF F t = t ∨ ∃ iv ∈ F, skipF F t = iv.2 := by
  change (fun v ↦ skipFold v F)^[F.length] t = t ∨ _
  have hiter : ∀ k u,
      (fun v ↦ skipFold v F)^[k] u = u ∨
        ∃ iv ∈ F, (fun v ↦ skipFold v F)^[k] u = iv.2 := by
    intro k
    induction k with
    | zero => intro u; exact Or.inl rfl
    | succ k ih =>
      intro u
      rw [Function.iterate_succ_apply]
      rcases ih (skipFold u F) with heq | hex
      · rw [heq]; exact skipFold_eq_or_mem_snd u F
      · exact Or.inr hex
  exact hiter F.length t

private def negF (F : List (ℝ × ℝ)) : List (ℝ × ℝ) :=
  F.map fun iv ↦ (-iv.2, -iv.1)

private lemma inForbidden_negF_neg_iff (F : List (ℝ × ℝ)) (t : ℝ) :
    InForbidden (negF F) (-t) ↔ InForbidden F t := by
  simp only [InForbidden, negF, List.mem_map]
  constructor
  · rintro ⟨_, ⟨iv, hiv, rfl⟩, h1, h2⟩
    exact ⟨iv, hiv, by linarith, by linarith⟩
  · rintro ⟨iv, hiv, h1, h2⟩
    exact ⟨(-iv.2, -iv.1), ⟨iv, hiv, rfl⟩, by linarith, by linarith⟩

/-- Backward deadline tightener: returns the greatest time `≤ u` not strictly inside any interval
of `F`. -/
noncomputable def backF (F : List (ℝ × ℝ)) (u : ℝ) : ℝ :=
  -skipF (negF F) (-u)

/-- `backF F u ≤ u`. -/
lemma backF_le (F : List (ℝ × ℝ)) (u : ℝ) : backF F u ≤ u :=
  neg_le.mp (le_skipF (negF F) (-u))

/-- `backF F u` is never strictly inside any interval of `F`. -/
lemma not_inForbidden_backF (F : List (ℝ × ℝ)) (u : ℝ) : ¬ InForbidden F (backF F u) := by
  have h : ¬ InForbidden (negF F) (-backF F u) := by
    simpa [backF] using not_inForbidden_skipF (negF F) (-u)
  exact mt (inForbidden_negF_neg_iff F (backF F u)).mpr h

/-- If `t ≤ u` and `¬ InForbidden F t`, then `t ≤ backF F u`. -/
lemma le_backF_of_not_inForbidden {F : List (ℝ × ℝ)} {t u : ℝ}
    (hle : t ≤ u) (ht : ¬ InForbidden F t) : t ≤ backF F u := by
  have hnot : ¬ InForbidden (negF F) (-t) := mt (inForbidden_negF_neg_iff F t).mp ht
  exact le_neg.mp (skipF_le_of_not_inForbidden (neg_le_neg hle) hnot)

/-- Galois equivalence for `backF`: when `¬ InForbidden F t`, `t ≤ backF F u ↔ t ≤ u`. -/
lemma le_backF_iff_of_not_inForbidden {F : List (ℝ × ℝ)} {t u : ℝ} (ht : ¬ InForbidden F t) :
    t ≤ backF F u ↔ t ≤ u :=
  ⟨fun h ↦ h.trans (backF_le F u), fun h ↦ le_backF_of_not_inForbidden h ht⟩

/-- Monotonicity of `backF F`. -/
lemma backF_mono {F : List (ℝ × ℝ)} {u₁ u₂ : ℝ} (h : u₁ ≤ u₂) :
    backF F u₁ ≤ backF F u₂ :=
  le_backF_of_not_inForbidden ((backF_le F u₁).trans h) (not_inForbidden_backF F u₁)

/-- Single backward batch step `u ↦ backF F (u - δ)` used in Condotta's bottleneck analysis. -/
@[expose] noncomputable def bwdStep (F : List (ℝ × ℝ)) (δ u : ℝ) : ℝ :=
  backF F (u - δ)

lemma bwdStep_def (F : List (ℝ × ℝ)) (δ u : ℝ) :
    bwdStep F δ u = backF F (u - δ) := rfl

@[simp, grind =]
lemma bwdStep_apply (F : List (ℝ × ℝ)) (δ u : ℝ) :
    bwdStep F δ u = backF F (u - δ) := rfl

/-- Validity invariant for a forbidden-interval list `F`: every right endpoint is a job release
time `r j`, and no job in any deadline-feasible schedule starts strictly inside any interval in
`F`. -/
@[expose] def IsForbiddenIntervalValid {J : Type*} [Fintype J]
    (r d : J → ℝ) (δ : ℝ) (cap : ℕ) (F : List (ℝ × ℝ)) : Prop :=
  (∀ iv ∈ F, ∃ j : J, iv.2 = r j) ∧
    (∀ iv ∈ F, ∀ sched : BatchSchedule J, IsDeadlineFeasible r d δ cap sched →
      ∀ j : J, ¬ (iv.1 < sched.jobStart j ∧ sched.jobStart j < iv.2))

lemma isForbiddenIntervalValid_def {J : Type*} [Fintype J]
    (r d : J → ℝ) (δ : ℝ) (cap : ℕ) (F : List (ℝ × ℝ)) :
    IsForbiddenIntervalValid r d δ cap F =
      ((∀ iv ∈ F, ∃ j : J, iv.2 = r j) ∧
        (∀ iv ∈ F, ∀ sched : BatchSchedule J, IsDeadlineFeasible r d δ cap sched →
          ∀ j : J, ¬ (iv.1 < sched.jobStart j ∧ sched.jobStart j < iv.2))) := rfl

@[simp]
lemma isForbiddenIntervalValid_nil {J : Type*} [Fintype J]
    (r d : J → ℝ) (δ : ℝ) (cap : ℕ) :
    IsForbiddenIntervalValid r d δ cap [] := by
  simp [IsForbiddenIntervalValid]

/-- No job starts inside a valid forbidden-interval list `F` in any deadline-feasible schedule. -/
lemma not_inForbidden_jobStart {J : Type*} [Fintype J]
    {r d : J → ℝ} {δ : ℝ} {cap : ℕ} {F : List (ℝ × ℝ)}
    (hF : IsForbiddenIntervalValid r d δ cap F) {sched : BatchSchedule J}
    (hsched : IsDeadlineFeasible r d δ cap sched) (j : J) :
    ¬ InForbidden F (sched.jobStart j) :=
  fun ⟨iv, hiv, hlt1, hlt2⟩ ↦ hF.2 iv hiv sched hsched j ⟨hlt1, hlt2⟩

private noncomputable def listMin {J : Type*} (f : J → ℝ) : List J → ℝ
  | [] => 0
  | [x] => f x
  | x :: y :: rest => min (f x) (listMin f (y :: rest))

private lemma listMin_le_of_mem {J : Type*} (f : J → ℝ) :
    ∀ {xs : List J} {x : J}, x ∈ xs → listMin f xs ≤ f x
  | [], _, hx => by simp at hx
  | [a], x, hx => by simp only [List.mem_singleton] at hx; rw [hx]; rfl
  | _ :: _ :: _, _, hx => by
    rcases List.mem_cons.mp hx with rfl | hx'
    · exact min_le_left _ _
    · exact (min_le_right _ _).trans (listMin_le_of_mem f hx')

private lemma exists_mem_eq_listMin {J : Type*} (f : J → ℝ) :
    ∀ {xs : List J}, xs ≠ [] → ∃ x ∈ xs, listMin f xs = f x
  | [], hne => absurd rfl hne
  | [a], _ => ⟨a, by simp, rfl⟩
  | a :: b :: rest, _ => by
    rcases min_choice (f a) (listMin f (b :: rest)) with hL | hR
    · exact ⟨a, by simp, hL⟩
    · obtain ⟨y, hy, hyEq⟩ := exists_mem_eq_listMin f (List.cons_ne_nil b rest)
      exact ⟨y, List.mem_cons_of_mem a hy, hR.trans hyEq⟩

private lemma listMin_mono_subset {J : Type*} (f : J → ℝ) {xs ys : List J}
    (hxs : xs ≠ []) (hsub : ∀ x ∈ xs, x ∈ ys) :
    listMin f ys ≤ listMin f xs := by
  obtain ⟨x, hx, hEq⟩ := exists_mem_eq_listMin f hxs
  rw [hEq]
  exact listMin_le_of_mem f (hsub x hx)

private lemma obstruction_earliest_and_interval {J : Type*} [Fintype J]
    {r d : J → ℝ} {δ : ℝ} {cap : ℕ}
    {F : List (ℝ × ℝ)} (hF : IsForbiddenIntervalValid r d δ cap F)
    {U : List J} (hUnodup : U.Nodup) {m : ℕ}
    (hUcard : m * cap + 1 ≤ U.length) {dbarHi : ℝ}
    (hUdead : ∀ u ∈ U, d u - δ ≤ dbarHi)
    {sched : BatchSchedule J} (hsched : IsDeadlineFeasible r d δ cap sched) :
    skipF F (listMin r U) ≤ (bwdStep F δ)^[m] (backF F dbarHi) ∧
      ∀ j : J, ¬ ((bwdStep F δ)^[m] (backF F dbarHi) - δ < sched.jobStart j ∧
        sched.jobStart j < listMin r U) := by
  classical
  let BU : Finset (Fin sched.numBatches) :=
    Finset.univ.filter fun b ↦ ∃ j ∈ U, sched.assign j = b
  have hsum_le : U.toFinset.card ≤ BU.card * cap := by
    calc
      U.toFinset.card
          = ∑ b ∈ BU, (U.toFinset.filter fun j ↦ sched.assign j = b).card := by
            rw [← Finset.card_biUnion]
            · congr 1
              ext j
              simp only [Finset.mem_biUnion, Finset.mem_filter, List.mem_toFinset, BU,
                Finset.mem_univ, true_and]
              exact ⟨fun hjU ↦ ⟨sched.assign j, ⟨j, hjU, rfl⟩, hjU, rfl⟩,
                fun ⟨_, _, hjU, _⟩ ↦ hjU⟩
            · intro b₁ _ b₂ _ hne
              exact Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦
                hne ((Finset.mem_filter.mp hj₁).2.symm.trans (Finset.mem_filter.mp hj₂).2)
      _ ≤ ∑ _b ∈ BU, cap := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            have hle_load : (U.toFinset.filter fun j ↦ sched.assign j = b).card ≤
                sched.batchLoad b := by
              rw [BatchSchedule.batchLoad_def]
              exact Finset.card_le_card fun j hj ↦ by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
                exact hj.2
            exact hle_load.trans (hsched.1.2.2 b)
      _ = BU.card * cap := by simp
  have hUlen : U.toFinset.card = U.length := List.toFinset_card_of_nodup hUnodup
  have hBU_gt : m < BU.card := by nlinarith
  let e : Fin BU.card ↪o Fin sched.numBatches := BU.orderEmbOfFin rfl
  have he_mem : ∀ k : Fin BU.card, e k ∈ BU := fun k ↦ Finset.orderEmbOfFin_mem BU rfl k
  have hb_step : ∀ k (hk : k + 1 < BU.card),
      sched.start (e ⟨k, Nat.lt_of_succ_lt hk⟩) ≤
        bwdStep F δ (sched.start (e ⟨k + 1, hk⟩)) := by
    intro k hk
    have hklt : (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin BU.card) < ⟨k + 1, hk⟩ :=
      Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
    have hsep := hsched.1.1 _ _ (e.strictMono hklt)
    rcases (Finset.mem_filter.mp (he_mem ⟨k, Nat.lt_of_succ_lt hk⟩)).2 with ⟨jk, _, hjk⟩
    have hnot : ¬ InForbidden F (sched.start (e ⟨k, Nat.lt_of_succ_lt hk⟩)) := by
      rw [← hjk]; exact not_inForbidden_jobStart hF hsched jk
    rw [bwdStep_apply]
    exact le_backF_of_not_inForbidden (by linarith) hnot
  have hb_last : sched.start (e ⟨m, hBU_gt⟩) ≤ backF F dbarHi := by
    rcases (Finset.mem_filter.mp (he_mem ⟨m, hBU_gt⟩)).2 with ⟨jm, hjmU, hjm_eq⟩
    have hnot : ¬ InForbidden F (sched.start (e ⟨m, hBU_gt⟩)) := by
      rw [← hjm_eq]; exact not_inForbidden_jobStart hF hsched jm
    have hdead : sched.start (e ⟨m, hBU_gt⟩) ≤ d jm - δ := by
      have hd := hsched.2 jm
      simp only [BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply, hjm_eq] at hd
      linarith
    exact (le_backF_iff_of_not_inForbidden hnot).mpr (hdead.trans (hUdead jm hjmU))
  have hb_chain : ∀ i (hi : i ≤ m),
      sched.start (e ⟨m - i, by omega⟩) ≤ (bwdStep F δ)^[i] (backF F dbarHi) := by
    intro i
    induction i with
    | zero => intro _; simpa using hb_last
    | succ i ih =>
      intro hi
      have hih := ih (by omega)
      have hstep := hb_step (m - (i + 1)) (by omega)
      have heq_idx : (⟨m - (i + 1) + 1, by omega⟩ : Fin BU.card) = ⟨m - i, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      rw [heq_idx] at hstep
      rw [Function.iterate_succ_apply']
      exact hstep.trans (backF_mono (sub_le_sub_right hih δ))
  have hb0_le : sched.start (e ⟨0, by omega⟩) ≤ (bwdStep F δ)^[m] (backF F dbarHi) := by
    simpa using hb_chain m le_rfl
  rcases (Finset.mem_filter.mp (he_mem ⟨0, by omega⟩)).2 with ⟨j₀, hj₀U, hj₀_eq⟩
  have hr_le_b0 : listMin r U ≤ sched.start (e ⟨0, by omega⟩) := by
    have h1 := listMin_le_of_mem r hj₀U
    have h2 := hsched.1.2.1 j₀
    rw [BatchSchedule.jobStart_apply, hj₀_eq] at h2
    exact h1.trans h2
  have hnot_b0 : ¬ InForbidden F (sched.start (e ⟨0, by omega⟩)) := by
    rw [← hj₀_eq]; exact not_inForbidden_jobStart hF hsched j₀
  refine ⟨(skipF_le_iff_of_not_inForbidden hnot_b0).mpr hr_le_b0 |>.trans hb0_le,
    fun j ⟨h1, h2⟩ ↦ ?_⟩
  have hlt_start : sched.start (sched.assign j) < sched.start (e ⟨0, by omega⟩) := by
    rw [← BatchSchedule.jobStart_apply]
    exact lt_of_lt_of_le h2 hr_le_b0
  have hlt_batch : sched.assign j < e ⟨0, by omega⟩ := by
    rcases lt_trichotomy (sched.assign j) (e ⟨0, by omega⟩) with hlt | heq | hgt
    · exact hlt
    · exfalso; rw [heq] at hlt_start; exact lt_irrefl _ hlt_start
    · exfalso; have hsep := hsched.1.1 _ _ hgt; linarith
  have hsep := hsched.1.1 _ _ hlt_batch
  rw [BatchSchedule.jobStart_apply] at h1
  linarith

end ForbiddenIntervals

/-! ### Condotta algorithm definitions -/

section CondottaDefs

private structure CondottaFrame (J : Type*) where
  start : ℝ
  batch : List J
  rem : List J

private inductive CondottaStepOut (J : Type*)
  | found (sched : BatchSchedule J)
  | refine (iv : ℝ × ℝ)
  | infeasible

private noncomputable def buildBatchSchedule {J : Type*}
    (frames : List (CondottaFrame J)) (hne : frames ≠ []) : BatchSchedule J := by
  classical
  exact
    { numBatches := frames.length
      start := fun b ↦ frames[b.1].start
      assign := fun j ↦
        let idx := frames.findIdx fun fr ↦ decide (j ∈ fr.batch)
        if h : idx < frames.length then ⟨idx, h⟩
        else ⟨0, List.length_pos_of_ne_nil hne⟩ }

private noncomputable def condottaBackward {J : Type*} (F : List (ℝ × ℝ)) (r : J → ℝ)
    (δ : ℝ) (Dprev : ℝ) (U : List J) : List (CondottaFrame J) → CondottaStepOut J
  | [] => .infeasible
  | fr :: rest =>
    let R := listMin r U
    if fr.start < skipF F R then
      .refine (Dprev - δ, R)
    else
      let U' := fr.batch ++ U
      let Dcurr := backF F (Dprev - δ)
      if Dcurr < skipF F (listMin r U') then
        .infeasible
      else
        condottaBackward F r δ Dcurr U' rest

private noncomputable def condottaNextStart {J : Type*} (F : List (ℝ × ℝ)) (r : J → ℝ)
    (δ : ℝ) (hist : List (CondottaFrame J)) (cur : List J) : ℝ :=
  skipF F (match hist with | [] => listMin r cur | fr :: _ => max (fr.start + δ) (listMin r cur))

private noncomputable def condottaForward {J : Type*} (F : List (ℝ × ℝ)) (r dbar : J → ℝ)
    (δ : ℝ) (cap : ℕ) (hist : List (CondottaFrame J)) (rem : List J) : CondottaStepOut J :=
  match rem with
  | [] =>
    if hne : hist = [] then .infeasible
    else .found (buildBatchSchedule hist.reverse (by simp [hne]))
  | x :: rem' =>
    let cur := x :: rem'
    let s := condottaNextStart F r δ hist cur
    if dbar x < s then
      condottaBackward F r δ (backF F (dbar x)) [x] hist
    else
      let p := takeReady r s cap cur
      if hlen : p.2.length < cur.length then
        condottaForward F r dbar δ cap ({ start := s, batch := p.1, rem := cur } :: hist) p.2
      else
        .infeasible
termination_by rem.length
decreasing_by exact hlen

private noncomputable def condottaStep {J : Type*} [Fintype J]
    (r d : J → ℝ) (δ : ℝ) (cap : ℕ) (xs : List J) (F : List (ℝ × ℝ)) : CondottaStepOut J := by
  classical
  let dbar : J → ℝ := fun j ↦ d j - δ
  exact if h0 : IsEmpty J then
    .found ⟨0, Fin.elim0, fun j ↦ (h0.elim j : Fin 0)⟩
  else if cap = 0 then
    .infeasible
  else if ∃ j : J, backF F (dbar j) < skipF F (r j) then
    .infeasible
  else
    condottaForward F r dbar δ cap [] xs

private noncomputable def survivingGrid {J : Type*} [Fintype J]
    (r : J → ℝ) (δ : ℝ) (F : List (ℝ × ℝ)) : Finset ℝ := by
  classical
  exact (canonicalGrid r δ).filter fun t ↦ ¬ InForbidden F t

private noncomputable def condottaLoop {J : Type*} [Fintype J]
    (r d : J → ℝ) (δ : ℝ) (cap : ℕ) (xs : List J) (F : List (ℝ × ℝ)) :
    Option (BatchSchedule J) × ℕ :=
  match condottaStep r d δ cap xs F with
  | .found sched => (some sched, 0)
  | .infeasible => (none, 0)
  | .refine iv =>
    if h : (survivingGrid r δ (iv :: F)).card < (survivingGrid r δ F).card then
      let res := condottaLoop r d δ cap xs (iv :: F)
      (res.1, res.2 + 1)
    else
      (none, 0)
termination_by (survivingGrid r δ F).card
decreasing_by exact h

private noncomputable def sortedJobs {J : Type*} [Fintype J] (d : J → ℝ) (δ : ℝ) : List J := by
  classical
  exact (Finset.univ : Finset J).toList.mergeSort
    fun a b ↦ decide (d a - δ ≤ d b - δ)

/-- Condotta–Knust–Shakhlevich (2010) feasibility algorithm for `IsDeadlineFeasible r d δ cap`.
Returns `some sched` with a feasible batch schedule whenever one exists, and `none` otherwise. -/
noncomputable def condottaFindFeasible {J : Type*} [Fintype J]
    (r d : J → ℝ) (δ : ℝ) (cap : ℕ) : Option (BatchSchedule J) :=
  (condottaLoop r d δ cap (sortedJobs d δ) []).1

/-- Number of forbidden-interval refinement iterations executed by `condottaFindFeasible`. -/
noncomputable def condottaSteps {J : Type*} [Fintype J]
    (r d : J → ℝ) (δ : ℝ) (cap : ℕ) : ℕ :=
  (condottaLoop r d δ cap (sortedJobs d δ) []).2

end CondottaDefs

/-! ### Correctness and quadratic iteration bound -/

section CondottaProofs

private lemma sortedJobs_perm {J : Type*} [Fintype J] (d : J → ℝ) (δ : ℝ) :
    (sortedJobs d δ).Perm (Finset.univ : Finset J).toList := by
  classical
  exact List.mergeSort_perm _ _

private lemma sortedJobs_nodup {J : Type*} [Fintype J] (d : J → ℝ) (δ : ℝ) :
    (sortedJobs d δ).Nodup :=
  (sortedJobs_perm d δ).nodup_iff.mpr (Finset.nodup_toList _)

private lemma sortedJobs_pairwise {J : Type*} [Fintype J] (d : J → ℝ) (δ : ℝ) :
    (sortedJobs d δ).Pairwise fun a b ↦ d a - δ ≤ d b - δ := by
  classical
  have hp := List.pairwise_mergeSort
    (le := fun a b ↦ decide (d a - δ ≤ d b - δ))
    (fun a b c hab hbc ↦ by
      simp only [decide_eq_true_eq] at hab hbc ⊢; exact hab.trans hbc)
    (fun a b ↦ by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _)
    (Finset.univ : Finset J).toList
  exact hp.imp (by simp only [decide_eq_true_eq]; exact fun h ↦ h)

private def HistLinked {J : Type*} [Fintype J] (r dbar : J → ℝ) (δ : ℝ) (cap : ℕ)
    (F : List (ℝ × ℝ)) (xs : List J) :
    List (CondottaFrame J) → List J → Prop
  | [], rem => rem = xs
  | [fr], rem =>
    fr.rem = xs ∧
      fr.rem ≠ [] ∧
      fr.batch ≠ [] ∧
      fr.batch = (takeReady r fr.start cap fr.rem).1 ∧
      rem = (takeReady r fr.start cap fr.rem).2 ∧
      ¬ InForbidden F fr.start ∧
      (∃ j : J, fr.start = r j) ∧
      (∀ x ∈ fr.batch, fr.start ≤ dbar x) ∧
      fr.start = skipF F (listMin r fr.rem)
  | fr :: prev :: rest, rem =>
    fr.rem ≠ [] ∧
      fr.batch ≠ [] ∧
      fr.batch = (takeReady r fr.start cap fr.rem).1 ∧
      rem = (takeReady r fr.start cap fr.rem).2 ∧
      ¬ InForbidden F fr.start ∧
      (∃ j : J, ∃ k ≤ rest.length + 1, fr.start = r j + (k : ℝ) * δ) ∧
      (∀ x ∈ fr.batch, fr.start ≤ dbar x) ∧
      fr.start = skipF F (max (prev.start + δ) (listMin r fr.rem)) ∧
      HistLinked r dbar δ cap F xs (prev :: rest) fr.rem

private lemma histLinked_rem_properties {J : Type*} [Fintype J]
    {r dbar : J → ℝ} {δ : ℝ} {cap : ℕ} {F : List (ℝ × ℝ)} {xs : List J}
    (hxs_nd : xs.Nodup) (hxs_pw : xs.Pairwise fun a b ↦ dbar a ≤ dbar b) :
    ∀ {hist : List (CondottaFrame J)} {rem : List J},
      HistLinked r dbar δ cap F xs hist rem →
      rem.Nodup ∧
        rem.Pairwise (fun a b ↦ dbar a ≤ dbar b) ∧
        ((hist.reverse.flatMap CondottaFrame.batch ++ rem).Perm xs) ∧
        hist.length + rem.length ≤ xs.length ∧
        (∀ fr ∈ hist, ¬ InForbidden F fr.start ∧ fr.batch ≠ [] ∧
          fr.batch.length ≤ cap ∧
          (∀ j ∈ fr.batch, r j ≤ fr.start ∧ fr.start ≤ dbar j) ∧
          (∃ j : J, ∃ k < hist.length, fr.start = r j + (k : ℝ) * δ))
  | [], rem, hl => by
    rw [hl]
    exact ⟨hxs_nd, hxs_pw, List.Perm.refl _, by simp, fun _ h ↦ by simp at h⟩
  | [fr], rem, hl => by
    rcases hl with ⟨hrem_eq, _, hbne, hbfst, hbsnd, hnf, ⟨j₀, hj₀⟩, hdead, _⟩
    have hnd_fr : fr.rem.Nodup := hrem_eq ▸ hxs_nd
    have hpw_fr : fr.rem.Pairwise fun a b ↦ dbar a ≤ dbar b := hrem_eq ▸ hxs_pw
    have hperm_step : (fr.batch ++ rem).Perm fr.rem := by
      rw [hbfst, hbsnd]; exact takeReady_perm r fr.start cap fr.rem
    have hnd_both : (fr.batch ++ rem).Nodup := hperm_step.nodup_iff.mpr hnd_fr
    refine ⟨(List.nodup_append.mp hnd_both).2.1, ?_, ?_, ?_, ?_⟩
    · rw [hbsnd]; exact hpw_fr.sublist (takeReady_sublist_snd r fr.start cap fr.rem)
    · simpa [hrem_eq] using hperm_step
    · have hlen := hperm_step.length_eq
      have hrem_len : fr.rem.length = xs.length := congrArg List.length hrem_eq
      rw [List.length_append] at hlen
      have hbpos : 1 ≤ fr.batch.length := List.length_pos_of_ne_nil hbne
      simp only [List.length_singleton]
      omega
    · intro fr' hfr'
      rcases List.mem_singleton.mp hfr' with rfl
      refine ⟨hnf, hbne, hbfst ▸ takeReady_length_fst_le r fr'.start cap fr'.rem,
        fun j hj ↦ ⟨?_, hdead j hj⟩, j₀, 0, Nat.zero_lt_one, by simpa using hj₀⟩
      rw [hbfst] at hj; exact mem_takeReady_fst_rel cap fr'.rem hj
  | fr :: prev :: rest, rem, hl => by
    rcases hl with ⟨_, hbne, hbfst, hbsnd, hnf, ⟨j₀, k₀, hk₀, hfr_eq⟩, hdead, _, htail⟩
    have ih := histLinked_rem_properties hxs_nd hxs_pw htail
    rcases ih with ⟨hnd_fr, hpw_fr, hperm_tail, hlen_tail, hframes_tail⟩
    have hperm_step : (fr.batch ++ rem).Perm fr.rem := by
      rw [hbfst, hbsnd]; exact takeReady_perm r fr.start cap fr.rem
    have hnd_both : (fr.batch ++ rem).Nodup := hperm_step.nodup_iff.mpr hnd_fr
    refine ⟨(List.nodup_append.mp hnd_both).2.1, ?_, ?_, ?_, ?_⟩
    · rw [hbsnd]; exact hpw_fr.sublist (takeReady_sublist_snd r fr.start cap fr.rem)
    · rw [List.reverse_cons, List.flatMap_append, List.flatMap_singleton, List.append_assoc]
      exact (List.Perm.append_left _ hperm_step).trans hperm_tail
    · have hlen := hperm_step.length_eq
      rw [List.length_append] at hlen
      have hbpos : 1 ≤ fr.batch.length := List.length_pos_of_ne_nil hbne
      simp only [List.length_cons] at hlen_tail ⊢
      omega
    · intro fr' hfr'
      rcases List.mem_cons.mp hfr' with rfl | hfr_tail
      · refine ⟨hnf, hbne, hbfst ▸ takeReady_length_fst_le r fr'.start cap fr'.rem,
          fun j hj ↦ ⟨?_, hdead j hj⟩, j₀, k₀, by simp only [List.length_cons]; omega, hfr_eq⟩
        rw [hbfst] at hj; exact mem_takeReady_fst_rel cap fr'.rem hj
      · rcases hframes_tail fr' hfr_tail with ⟨hnf', hbne', hcap', hmem', j', k', hk', hEq'⟩
        exact ⟨hnf', hbne', hcap', hmem', j', k',
          by simp only [List.length_cons] at hk' ⊢; omega, hEq'⟩

private lemma reverse_getElem_last {α : Type*} (a : α) (L : List α)
    (h : L.length < (a :: L).reverse.length) :
    (a :: L).reverse[L.length]'h = a := by
  simp [List.reverse_cons]

private lemma histLinked_succ_sep {J : Type*} [Fintype J]
    {r dbar : J → ℝ} {δ : ℝ} {cap : ℕ} {F : List (ℝ × ℝ)} {xs : List J} :
    ∀ {hist : List (CondottaFrame J)} {rem : List J},
      HistLinked r dbar δ cap F xs hist rem →
      ∀ (i : ℕ) (hi : i + 1 < hist.length),
        (hist.reverse[i]'(by simp; omega)).start + δ ≤
          (hist.reverse[i + 1]'(by simp; omega)).start
  | [], _, _, i, hi => by simp at hi
  | [_], _, _, i, hi => by simp at hi
  | fr :: prev :: rest, rem, hl, i, hi => by
    rcases hl with ⟨_, _, _, _, _, _, _, hstart, htail⟩
    have ih := histLinked_succ_sep htail
    have hprev_le : prev.start + δ ≤ fr.start := by
      rw [hstart]; exact (le_max_left _ _).trans (le_skipF F _)
    simp only [List.length_cons] at hi
    have hrev_len : ((prev :: rest).reverse ++ [fr]).length = rest.length + 1 + 1 := by simp
    have hget_eq : ∀ (k : ℕ) (hk₁ : k < (fr :: prev :: rest).reverse.length)
        (hk₂ : k < ((prev :: rest).reverse ++ [fr]).length),
        (fr :: prev :: rest).reverse[k]'hk₁ = ((prev :: rest).reverse ++ [fr])[k]'hk₂ := by
      intro k hk₁ hk₂
      simp only [List.reverse_cons]
    have hi_rev : i < ((prev :: rest).reverse ++ [fr]).length := by rw [hrev_len]; omega
    have hi1_rev : i + 1 < ((prev :: rest).reverse ++ [fr]).length := by rw [hrev_len]; omega
    rw [hget_eq i _ hi_rev, hget_eq (i + 1) _ hi1_rev]
    by_cases hlast : i + 1 = (prev :: rest).length
    · simp only [List.length_cons] at hlast
      obtain rfl : i = rest.length := by omega
      have hidx_l : rest.length < (prev :: rest).reverse.length := by simp
      have h1 : ((prev :: rest).reverse ++ [fr])[rest.length]'hi_rev =
          (prev :: rest).reverse[rest.length]'hidx_l :=
        List.getElem_append_left hidx_l
      have h2 : ((prev :: rest).reverse ++ [fr])[rest.length + 1]'hi1_rev = fr := by
        rw [List.getElem_append_right (by simp)]
        simp
      rw [h1, h2, reverse_getElem_last prev rest hidx_l]
      exact hprev_le
    · simp only [List.length_cons] at hlast
      have hlt : i + 1 < (prev :: rest).length := by simp only [List.length_cons]; omega
      have h1 : i < (prev :: rest).reverse.length := by rw [List.length_reverse]; omega
      have h2 : i + 1 < (prev :: rest).reverse.length := by rw [List.length_reverse]; omega
      rw [List.getElem_append_left h1, List.getElem_append_left h2]
      exact ih i hlt

private lemma step_sep_of_adj {B : ℕ} {S : Fin B → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (hadj : ∀ (i : ℕ) (hi : i + 1 < B), S ⟨i, Nat.lt_of_succ_lt hi⟩ + δ ≤ S ⟨i + 1, hi⟩) :
    ∀ {i j : Fin B}, i < j → S i + δ ≤ S j := by
  have hdiff : ∀ d (i j : Fin B), j.1 - i.1 = d + 1 → S i + δ ≤ S j := by
    intro d
    induction d with
    | zero =>
      intro i j hd
      have hlt : i.1 + 1 < B := by omega
      have hij : (⟨i.1 + 1, hlt⟩ : Fin B) = j := Fin.ext (by dsimp only; omega)
      simpa [hij] using hadj i.1 hlt
    | succ d ih =>
      intro i j hd
      have hlt : i.1 + 1 < B := by omega
      have h1 := hadj i.1 hlt
      have h2 := ih ⟨i.1 + 1, hlt⟩ j (by simp; omega)
      linarith
  intro i j hij
  exact hdiff (j.1 - i.1 - 1) i j (by omega)

private lemma histLinked_found_spec {J : Type*} [Fintype J]
    {r d : J → ℝ} {δ : ℝ} (hδ : 0 < δ) {cap : ℕ} {F : List (ℝ × ℝ)} {xs : List J}
    (hxs_perm : xs.Perm (Finset.univ : Finset J).toList)
    (hxs_pw : xs.Pairwise fun a b ↦ d a - δ ≤ d b - δ)
    {hist : List (CondottaFrame J)} (hne : hist ≠ [])
    (hl : HistLinked r (fun j ↦ d j - δ) δ cap F xs hist []) :
    IsDeadlineFeasible r d δ cap (buildBatchSchedule hist.reverse (by simp [hne])) := by
  classical
  have hxs_nd : xs.Nodup := hxs_perm.nodup_iff.mpr (Finset.nodup_toList _)
  have hprops := histLinked_rem_properties hxs_nd hxs_pw hl
  rcases hprops with ⟨_, _, hperm, _, hframes⟩
  rw [List.append_nil] at hperm
  let frames := hist.reverse
  let sched := buildBatchSchedule frames (by simp [frames, hne])
  have hperm_univ : (frames.flatMap CondottaFrame.batch).Perm (Finset.univ : Finset J).toList :=
    hperm.trans hxs_perm
  have hflat_nd : (frames.flatMap CondottaFrame.batch).Nodup :=
    hperm_univ.nodup_iff.mpr (Finset.nodup_toList _)
  have hmem_frames : ∀ j : J, ∃ fr ∈ frames, j ∈ fr.batch := fun j ↦
    List.mem_flatMap.mp (hperm_univ.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ j)))
  have hassign_iff : ∀ (j : J) (b : Fin frames.length),
      sched.assign j = b ↔ j ∈ frames[b.1].batch := by
    intro j b
    dsimp [sched, buildBatchSchedule]
    have hex : ∃ fr ∈ frames, decide (j ∈ fr.batch) = true := by
      rcases hmem_frames j with ⟨fr, hfr, hj⟩
      exact ⟨fr, hfr, decide_eq_true hj⟩
    have hlt : frames.findIdx (fun fr ↦ decide (j ∈ fr.batch)) < frames.length :=
      List.findIdx_lt_length_of_exists hex
    simp only [hlt, ↓reduceDIte]
    have hsat : j ∈ frames[frames.findIdx (fun fr ↦ decide (j ∈ fr.batch))].batch :=
      of_decide_eq_true (List.findIdx_getElem (xs := frames) (w := hlt))
    constructor
    · intro heq; rw [← heq]; exact hsat
    · intro hb
      by_contra hne_idx
      have hpw := List.pairwise_iff_getElem.mp (List.nodup_flatMap.mp hflat_nd).2
      rcases lt_or_gt_of_ne (fun h ↦ hne_idx (Fin.ext h)) with hlt1 | hgt1
      · exact hpw _ _ hlt b.isLt hlt1 hsat hb
      · exact hpw _ _ b.isLt hlt hgt1 hb hsat
  refine ⟨⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩, fun j ↦ ?_⟩
  · exact step_sep_of_adj hδ.le
      (fun i hi ↦ histLinked_succ_sep hl i (by rw [← List.length_reverse]; exact hi)) hij
  · have hm := (hassign_iff j (sched.assign j)).mp rfl
    rcases hframes frames[(sched.assign j).1]
      (List.mem_reverse.mp (List.getElem_mem (sched.assign j).isLt)) with ⟨_, _, _, hmem, _⟩
    exact (hmem j hm).1
  · rw [BatchSchedule.batchLoad_def]
    have hsub : (Finset.univ.filter fun j ↦ sched.assign j = b).toList.Subperm
        frames[b.1].batch := by
      refine (Finset.nodup_toList _).subperm fun j hj ↦ ?_
      exact (hassign_iff j b).mp (Finset.mem_filter.mp (Finset.mem_toList.mp hj)).2
    have hle := hsub.length_le
    rw [Finset.length_toList] at hle
    rcases hframes frames[b.1] (List.mem_reverse.mp (List.getElem_mem b.isLt)) with
      ⟨_, _, hcap, _, _⟩
    exact hle.trans hcap
  · have hm := (hassign_iff j (sched.assign j)).mp rfl
    rcases hframes frames[(sched.assign j).1]
      (List.mem_reverse.mp (List.getElem_mem (sched.assign j).isLt)) with ⟨_, _, _, hmem, _⟩
    have hd := (hmem j hm).2
    change frames[(sched.assign j).1].start ≤ d j - δ at hd
    have hs_eq : sched.jobStart j = frames[(sched.assign j).1].start := rfl
    rw [BatchSchedule.jobEnd_apply, hs_eq]
    linarith

private lemma condottaBackward_sound_complete {J : Type*} [Fintype J]
    {r d : J → ℝ} {δ : ℝ} (hδ : 0 < δ) {cap : ℕ} (hcap : 0 < cap)
    {F : List (ℝ × ℝ)} (hF : IsForbiddenIntervalValid r d δ cap F)
    {xs : List J} (hxs_perm : xs.Perm (Finset.univ : Finset J).toList)
    (hxs_pw : xs.Pairwise fun a b ↦ d a - δ ≤ d b - δ) (x : J) :
    ∀ (hist : List (CondottaFrame J)) (m : ℕ) (Dprev : ℝ) (U rem : List J),
      hist ≠ [] →
      HistLinked r (fun j ↦ d j - δ) δ cap F xs hist rem →
      U ≠ [] →
      U.Nodup →
      U.length = m * cap + 1 →
      (∀ u ∈ U, d u - δ ≤ d x - δ) →
      (∀ u ∈ U, u ∈ rem) →
      Dprev = (bwdStep F δ)^[m] (backF F (d x - δ)) →
      skipF F (listMin r U) ≤ Dprev →
      (∀ fr rest, hist = fr :: rest → backF F (Dprev - δ) < fr.start) →
      match condottaBackward F r δ Dprev U hist with
      | .found _ => False
      | .infeasible => ¬ ∃ sched : BatchSchedule J, IsDeadlineFeasible r d δ cap sched
      | .refine iv =>
        IsForbiddenIntervalValid r d δ cap (iv :: F) ∧
          ∃ t₀ ∈ canonicalGrid r δ, ¬ InForbidden F t₀ ∧ InForbidden (iv :: F) t₀
  | [], _, _, _, _, hne, _, _, _, _, _, _, _, _, _ => absurd rfl hne
  | fr :: rest, m, Dprev, U, rem, _, hl, hUne, hUnd, hUlen, hUdead, hUsub, hDp, hmin, hlt => by
    classical
    have hxs_nd : xs.Nodup := hxs_perm.nodup_iff.mpr (Finset.nodup_toList _)
    have hxs_len : xs.length = Fintype.card J := by
      rw [hxs_perm.length_eq, Finset.length_toList, Finset.card_univ]
    have hprops := histLinked_rem_properties hxs_nd hxs_pw hl
    rcases hprops with ⟨_, _, _, hlen_le, hframes⟩
    rcases hframes fr (by simp) with ⟨hfr_nf, hfr_bne, hfr_cap, _, j₀, k₀, hk₀, hfr_eq⟩
    have hrem_pos : 1 ≤ rem.length := by
      obtain ⟨u₀, hu₀⟩ := List.exists_mem_of_ne_nil U hUne
      exact List.length_pos_of_mem (hUsub u₀ hu₀)
    have hfr_grid : fr.start ∈ canonicalGrid r δ := by
      rw [mem_canonicalGrid_iff]
      refine ⟨j₀, k₀, ?_, hfr_eq.symm⟩
      simp only [List.length_cons] at hk₀ hlen_le
      omega
    have hfr_inv := hlt fr rest rfl
    by_cases hskip : fr.start < skipF F (listMin r U)
    · rw [condottaBackward]; simp only [hskip, ↓reduceIte]
      have hR_mem : ∃ j : J, listMin r U = r j := by
        obtain ⟨j, _, hj⟩ := exists_mem_eq_listMin r hUne; exact ⟨j, hj⟩
      refine ⟨⟨fun iv hiv ↦ ?_, fun iv hiv sched hsched j hj ↦ ?_⟩,
          fr.start, hfr_grid, hfr_nf, ?_⟩
      · rcases List.mem_cons.mp hiv with rfl | hiv'
        · exact hR_mem
        · exact hF.1 iv hiv'
      · rcases List.mem_cons.mp hiv with rfl | hiv'
        · have hob := (obstruction_earliest_and_interval hF hUnd
            (le_of_eq hUlen.symm) hUdead hsched).2 j
          rw [← hDp] at hob
          exact hob hj
        · exact hF.2 iv hiv' sched hsched j hj
      · refine ⟨(Dprev - δ, listMin r U), by simp, ?_, ?_⟩
        · dsimp only
          by_contra hle
          exact absurd ((le_backF_iff_of_not_inForbidden hfr_nf).mpr (not_lt.mp hle))
            (not_le.mpr hfr_inv)
        · exact not_le.mp ((skipF_le_iff_of_not_inForbidden hfr_nf).not.mp (not_le.mpr hskip))
    · rw [condottaBackward]; simp only [hskip, ↓reduceIte]
      have hR_le_fr : listMin r U ≤ fr.start :=
        (le_skipF F (listMin r U)).trans (not_lt.mp hskip)
      have hfr_nd_rem : fr.rem.Nodup := by
        cases rest with
        | nil => exact hl.1.symm ▸ hxs_nd
        | cons _ _ => exact (histLinked_rem_properties hxs_nd hxs_pw hl.2.2.2.2.2.2.2.2).1
      have hfr_pw_rem : fr.rem.Pairwise fun a b ↦ d a - δ ≤ d b - δ := by
        cases rest with
        | nil => exact hl.1.symm ▸ hxs_pw
        | cons _ _ => exact (histLinked_rem_properties hxs_nd hxs_pw hl.2.2.2.2.2.2.2.2).2.1
      have hfr_bfst : fr.batch = (takeReady r fr.start cap fr.rem).1 := by
        cases rest with | nil => exact hl.2.2.2.1 | cons _ _ => exact hl.2.2.1
      have hfr_bsnd : rem = (takeReady r fr.start cap fr.rem).2 := by
        cases rest with | nil => exact hl.2.2.2.2.1 | cons _ _ => exact hl.2.2.2.1
      obtain ⟨jstar, hjstar_U, hjstar_eq⟩ := exists_mem_eq_listMin r hUne
      have hjstar_snd : jstar ∈ (takeReady r fr.start cap fr.rem).2 := by
        rw [← hfr_bsnd]; exact hUsub jstar hjstar_U
      have hr_jstar : r jstar ≤ fr.start := hjstar_eq ▸ hR_le_fr
      have hbatch_full : fr.batch.length = cap := by
        apply le_antisymm hfr_cap
        by_contra hlt_cap
        rw [hfr_bfst] at hlt_cap
        exact absurd hr_jstar (not_le_of_gt
          (takeReady_snd_lt_of_length_lt cap fr.rem (not_le.mp hlt_cap) jstar hjstar_snd))
      have hbatch_dead : ∀ y ∈ fr.batch, d y - δ ≤ d x - δ := by
        intro y hy
        rw [hfr_bfst] at hy
        exact (takeReady_ordered cap fr.rem hfr_pw_rem y hy jstar hjstar_snd hr_jstar).trans
          (hUdead jstar hjstar_U)
      have hperm_fr : (fr.batch ++ rem).Perm fr.rem := by
        rw [hfr_bfst, hfr_bsnd]; exact takeReady_perm r fr.start cap fr.rem
      have hnd_both := List.nodup_append.mp (hperm_fr.nodup_iff.mpr hfr_nd_rem)
      let U' := fr.batch ++ U
      have hU'ne : U' ≠ [] := by simp [U', hfr_bne]
      have hU'nd : U'.Nodup :=
        List.nodup_append.mpr
          ⟨hnd_both.1, hUnd, fun a ha1 b hb2 hab ↦ hnd_both.2.2 a ha1 b (hUsub b hb2) hab⟩
      have hU'len : U'.length = (m + 1) * cap + 1 := by
        simp only [U', List.length_append, hbatch_full, hUlen]; ring
      have hU'dead : ∀ u ∈ U', d u - δ ≤ d x - δ := fun u hu ↦ by
        rcases List.mem_append.mp hu with h1 | h2
        · exact hbatch_dead u h1
        · exact hUdead u h2
      have hU'sub : ∀ u ∈ U', u ∈ fr.rem := fun u hu ↦ hperm_fr.subset (by
        rcases List.mem_append.mp hu with h1 | h2
        · exact List.mem_append_left _ h1
        · exact List.mem_append_right _ (hUsub u h2))
      let Dcurr := backF F (Dprev - δ)
      have hDc_eq : Dcurr = (bwdStep F δ)^[m + 1] (backF F (d x - δ)) := by
        dsimp only [Dcurr]
        rw [← bwdStep_apply, hDp, ← Function.iterate_succ_apply' (bwdStep F δ) m _]
      by_cases hinf : Dcurr < skipF F (listMin r U')
      · simp only [show backF F (Dprev - δ) < skipF F (listMin r (fr.batch ++ U)) from hinf,
          ↓reduceIte]
        rintro ⟨sched, hsched⟩
        have hob := (obstruction_earliest_and_interval hF hU'nd
          (le_of_eq hU'len.symm) hU'dead hsched).1
        rw [← hDc_eq] at hob
        exact absurd hob (not_le.mpr hinf)
      · simp only [show ¬ (backF F (Dprev - δ) < skipF F (listMin r (fr.batch ++ U))) from hinf,
          ↓reduceIte]
        have hmin' : skipF F (listMin r U') ≤ Dcurr := not_lt.mp hinf
        cases rest with
        | nil =>
          rw [condottaBackward]
          rintro ⟨sched, hsched⟩
          have hsub_min : listMin r fr.rem ≤ listMin r U' := listMin_mono_subset r hU'ne hU'sub
          have hle_fr : fr.start ≤ Dcurr := by
            rw [hl.2.2.2.2.2.2.2.2]; exact (skipF_mono hsub_min).trans hmin'
          exact absurd (lt_of_lt_of_le hfr_inv hle_fr) (lt_irrefl _)
        | cons prev rest' =>
          have htail := hl.2.2.2.2.2.2.2.2
          have hprev_nf : ¬ InForbidden F prev.start :=
            ((histLinked_rem_properties hxs_nd hxs_pw htail).2.2.2.2 prev (by simp)).1
          have hD_lt_max : Dcurr < max (prev.start + δ) (listMin r fr.rem) := by
            have hlt1 : Dcurr < skipF F (max (prev.start + δ) (listMin r fr.rem)) := by
              simpa [← hl.2.2.2.2.2.2.2.1] using hfr_inv
            exact not_le.mp ((skipF_le_iff_of_not_inForbidden
              (not_inForbidden_backF F (Dprev - δ))).not.mp (not_le.mpr hlt1))
          have hrmin_le_D : listMin r fr.rem ≤ Dcurr :=
            (listMin_mono_subset r hU'ne hU'sub).trans ((le_skipF F _).trans hmin')
          have hD_lt_prev : Dcurr < prev.start + δ := by
            rcases lt_max_iff.mp hD_lt_max with hL | hR
            · exact hL
            · exact absurd hrmin_le_D (not_le_of_gt hR)
          have hinv_prev : ∀ fr' rest'', prev :: rest' = fr' :: rest'' →
              backF F (Dcurr - δ) < fr'.start := fun fr' _ heq ↦ by
            have hfeq : fr' = prev := (List.cons.inj heq).1.symm
            rw [hfeq]
            by_contra hle
            have h1 : prev.start ≤ Dcurr - δ :=
              (le_backF_iff_of_not_inForbidden hprev_nf).mp (not_lt.mp hle)
            linarith
          exact condottaBackward_sound_complete hδ hcap hF hxs_perm hxs_pw x
            (prev :: rest') (m + 1) Dcurr U' fr.rem (by simp) htail hU'ne hU'nd hU'len hU'dead
            hU'sub hDc_eq hmin' hinv_prev

private lemma condottaForward_sound_complete {J : Type*} [Fintype J]
    {r d : J → ℝ} {δ : ℝ} (hδ : 0 < δ) {cap : ℕ} (hcap : 0 < cap)
    (hneJ : Nonempty J)
    {F : List (ℝ × ℝ)} (hF : IsForbiddenIntervalValid r d δ cap F)
    (hfeas_pt : ∀ j : J, skipF F (r j) ≤ backF F (d j - δ))
    {xs : List J} (hxs_perm : xs.Perm (Finset.univ : Finset J).toList)
    (hxs_pw : xs.Pairwise fun a b ↦ d a - δ ≤ d b - δ) :
    ∀ (n : ℕ) (hist : List (CondottaFrame J)) (rem : List J),
      rem.length = n →
      HistLinked r (fun j ↦ d j - δ) δ cap F xs hist rem →
      match condottaForward F r (fun j ↦ d j - δ) δ cap hist rem with
      | .found sched => IsDeadlineFeasible r d δ cap sched
      | .infeasible => ¬ ∃ sched : BatchSchedule J, IsDeadlineFeasible r d δ cap sched
      | .refine iv =>
        IsForbiddenIntervalValid r d δ cap (iv :: F) ∧
          ∃ t₀ ∈ canonicalGrid r δ, ¬ InForbidden F t₀ ∧ InForbidden (iv :: F) t₀ := by
  classical
  let dbar : J → ℝ := fun j ↦ d j - δ
  have hxs_nd : xs.Nodup := hxs_perm.nodup_iff.mpr (Finset.nodup_toList _)
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hist rem hn hl
    rcases histLinked_rem_properties hxs_nd hxs_pw hl with ⟨hnd_rem, hpw_rem, hperm, _, hframes⟩
    cases rem with
    | nil =>
      unfold condottaForward
      by_cases hne : hist = []
      · exfalso
        rw [hne] at hperm
        simp only [List.reverse_nil, List.flatMap_nil, List.append_nil] at hperm
        rcases hneJ with ⟨j₀⟩
        have hj₀ : j₀ ∈ xs := hxs_perm.mem_iff.mpr (Finset.mem_toList.mpr (Finset.mem_univ j₀))
        exact absurd (hperm.symm.mem_iff.mp hj₀) (by simp)
      · simp only [hne, ↓reduceDIte]
        exact histLinked_found_spec hδ hxs_perm hxs_pw hne hl
    | cons x rem' =>
      let cur := x :: rem'
      let rMin := listMin r cur
      let t := match hist with | [] => rMin | fr :: _ => max (fr.start + δ) rMin
      let s := condottaNextStart F r δ hist cur
      have hs_eq : s = skipF F t := rfl
      have hcur_ne : cur ≠ [] := List.cons_ne_nil x rem'
      unfold condottaForward
      dsimp only
      by_cases hlate : dbar x < s
      · simp only [show d x - δ < condottaNextStart F r δ hist (x :: rem') from hlate, ↓reduceIte]
        have hhist_ne : hist ≠ [] := fun heq ↦ by
          subst heq
          have hrMin_le : rMin ≤ r x := listMin_le_of_mem r (by simp [cur])
          have hs_le : s ≤ dbar x := by
            rw [hs_eq]
            exact (skipF_mono hrMin_le).trans ((hfeas_pt x).trans (backF_le F (dbar x)))
          exact absurd hs_le (not_le.mpr hlate)
        rcases List.exists_cons_of_ne_nil hhist_ne with ⟨fr, rest, hhist_eq⟩
        have hfr_nf : ¬ InForbidden F fr.start := (hframes fr (by simp [hhist_eq])).1
        have hD_lt_s : backF F (d x - δ) < s := lt_of_le_of_lt (backF_le F (d x - δ)) hlate
        have hD_lt_max : backF F (d x - δ) < max (fr.start + δ) rMin := by
          have hs' : s = skipF F (max (fr.start + δ) rMin) := by
            rw [hs_eq]; simp [t, hhist_eq]
          rw [hs'] at hD_lt_s
          exact not_le.mp ((skipF_le_iff_of_not_inForbidden
            (not_inForbidden_backF F (d x - δ))).not.mp (not_le.mpr hD_lt_s))
        have hrmin_le_D : rMin ≤ backF F (d x - δ) :=
          (listMin_le_of_mem r (by simp [cur])).trans ((le_skipF F (r x)).trans (hfeas_pt x))
        have hD_lt_fr : backF F (d x - δ) < fr.start + δ := by
          rcases lt_max_iff.mp hD_lt_max with hL | hR
          · exact hL
          · exact absurd hrmin_le_D (not_le_of_gt hR)
        have hinv : ∀ fr' rest', hist = fr' :: rest' →
            backF F (backF F (d x - δ) - δ) < fr'.start := fun fr' _ heq ↦ by
          have hfeq : fr' = fr := by rw [hhist_eq] at heq; exact (List.cons.inj heq).1.symm
          rw [hfeq]
          by_contra hle
          have h1 : fr.start ≤ backF F (d x - δ) - δ :=
            (le_backF_iff_of_not_inForbidden hfr_nf).mp (not_lt.mp hle)
          linarith
        have hback := condottaBackward_sound_complete hδ hcap hF hxs_perm hxs_pw x hist 0
          (backF F (d x - δ)) [x] cur hhist_ne hl (by simp) (by simp) (by simp)
          (fun u hu ↦ by simp only [List.mem_singleton] at hu; rw [hu])
          (fun u hu ↦ by simp only [List.mem_singleton] at hu; rw [hu]; simp [cur])
          rfl (by simpa [listMin] using hfeas_pt x) hinv
        cases hb : condottaBackward F r δ (backF F (d x - δ)) [x] hist with
        | found _ => rw [hb] at hback; exact False.elim hback
        | infeasible => rw [hb] at hback; exact hback
        | refine _ => rw [hb] at hback; exact hback
      · simp only [show ¬ (d x - δ < condottaNextStart F r δ hist (x :: rem')) from hlate,
          ↓reduceIte]
        have hs_le_x : s ≤ dbar x := not_lt.mp hlate
        have hcur_dead : ∀ z ∈ cur, s ≤ dbar z := fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact hs_le_x
          · exact hs_le_x.trans ((List.pairwise_cons.mp hpw_rem).1 z hz')
        let p := takeReady r s cap cur
        obtain ⟨y, hy_cur, hy_eq⟩ := exists_mem_eq_listMin r hcur_ne
        have hr_y_le : r y ≤ s := by
          have ht_ge : rMin ≤ t := by
            cases hist with | nil => exact le_rfl | cons fr _ => exact le_max_right _ _
          rw [hs_eq]
          exact hy_eq ▸ ht_ge.trans (le_skipF F t)
        have hp1_ne : p.1 ≠ [] := fun hp1 ↦ by
          have hp_perm := takeReady_perm r s cap cur
          have hy_snd : y ∈ p.2 := by
            have hmem := hp_perm.symm.mem_iff.mp hy_cur
            simp only [p, hp1, List.nil_append] at hmem
            exact hmem
          have hp1_lt : p.1.length < cap := by rw [hp1]; exact hcap
          exact absurd hr_y_le
            (not_le_of_gt (takeReady_snd_lt_of_length_lt cap cur hp1_lt y hy_snd))
        have hlen_lt : p.2.length < cur.length := by
          have hp_len := (takeReady_perm r s cap cur).length_eq
          rw [List.length_append] at hp_len
          change p.1.length + p.2.length = cur.length at hp_len
          have hp1_pos : 1 ≤ p.1.length := List.length_pos_of_ne_nil hp1_ne
          omega
        simp only [show (takeReady r (condottaNextStart F r δ hist (x :: rem')) cap
            (x :: rem')).2.length < (x :: rem').length from hlen_lt, ↓reduceDIte]
        have hs_grid : (hist = [] → ∃ j : J, s = r j) ∧
            (∀ fr rest, hist = fr :: rest →
              ∃ j : J, ∃ k ≤ rest.length + 1, s = r j + (k : ℝ) * δ) := by
          rw [hs_eq]
          rcases skipF_eq_or_mem_snd F t with hst | ⟨iv, hiv, hsiv⟩
          · constructor
            · intro heq; subst heq
              obtain ⟨j, _, hj⟩ := exists_mem_eq_listMin r hcur_ne
              exact ⟨j, by simpa [t, rMin, hst] using hj⟩
            · intro fr rest heq
              have hteq : t = max (fr.start + δ) rMin := by simp [t, heq]
              rcases max_choice (fr.start + δ) rMin with hL | hR
              · rcases hframes fr (by simp [heq]) with ⟨_, _, _, _, j, k, hk, hfr_eq⟩
                simp only [heq, List.length_cons] at hk
                refine ⟨j, k + 1, hk, ?_⟩
                rw [hst, hteq, hL, hfr_eq, Nat.cast_add, Nat.cast_one]; ring
              · obtain ⟨j, _, hj⟩ := exists_mem_eq_listMin r hcur_ne
                refine ⟨j, 0, Nat.zero_le _, ?_⟩
                rw [hst, hteq, hR]; dsimp only [rMin]; rw [hj]; simp
          · obtain ⟨j, hj⟩ := hF.1 iv hiv
            exact ⟨fun _ ↦ ⟨j, hsiv.trans hj⟩,
              fun _ _ _ ↦ ⟨j, 0, Nat.zero_le _, by simpa using hsiv.trans hj⟩⟩
        have hl' : HistLinked r dbar δ cap F xs
            ({ start := s, batch := p.1, rem := cur } :: hist) p.2 := by
          cases hist with
          | nil =>
            exact ⟨hl, hcur_ne, hp1_ne, rfl, rfl, hs_eq ▸ not_inForbidden_skipF F t, hs_grid.1 rfl,
              fun z hz ↦ hcur_dead z ((takeReady_sublist_fst r s cap cur).subset hz), hs_eq⟩
          | cons prev rest =>
            exact ⟨hcur_ne, hp1_ne, rfl, rfl, hs_eq ▸ not_inForbidden_skipF F t,
              hs_grid.2 prev rest rfl,
              fun z hz ↦ hcur_dead z ((takeReady_sublist_fst r s cap cur).subset hz), hs_eq, hl⟩
        exact ih p.2.length (hn ▸ hlen_lt)
          ({ start := s, batch := p.1, rem := cur } :: hist) p.2 rfl hl'

private lemma condottaStep_sound_complete {J : Type*} [Fintype J]
    {r d : J → ℝ} {δ : ℝ} (hδ : 0 < δ) {cap : ℕ}
    {F : List (ℝ × ℝ)} (hF : IsForbiddenIntervalValid r d δ cap F) :
    match condottaStep r d δ cap (sortedJobs d δ) F with
    | .found sched => IsDeadlineFeasible r d δ cap sched
    | .infeasible => ¬ ∃ sched : BatchSchedule J, IsDeadlineFeasible r d δ cap sched
    | .refine iv =>
      IsForbiddenIntervalValid r d δ cap (iv :: F) ∧
        (survivingGrid r δ (iv :: F)).card < (survivingGrid r δ F).card := by
  classical
  dsimp [condottaStep]
  split_ifs with hemp hcap0 hpt
  · exact ⟨⟨fun i _ _ ↦ Fin.elim0 i, fun j ↦ hemp.elim j, fun b ↦ Fin.elim0 b⟩,
      fun j ↦ hemp.elim j⟩
  · rintro ⟨sched, hsched⟩
    rcases not_isEmpty_iff.mp hemp with ⟨j⟩
    have hpos := sched.batchLoad_assign_pos j
    have hle := hsched.1.2.2 (sched.assign j)
    omega
  · rintro ⟨sched, hsched⟩
    rcases hpt with ⟨j, hj⟩
    have hnf := not_inForbidden_jobStart hF hsched j
    have h1 := (skipF_le_iff_of_not_inForbidden hnf).mpr (hsched.1.2.1 j)
    have h2 : sched.jobStart j ≤ backF F (d j - δ) := by
      have hd := hsched.2 j
      simp only [BatchSchedule.jobEnd_apply] at hd
      exact (le_backF_iff_of_not_inForbidden hnf).mpr (by linarith)
    linarith
  · have hne : Nonempty J := not_isEmpty_iff.mp hemp
    have hfeas_pt : ∀ j : J, skipF F (r j) ≤ backF F (d j - δ) := fun j ↦ by
      by_contra hlt; exact hpt ⟨j, not_le.mp hlt⟩
    have hfwd := condottaForward_sound_complete hδ (Nat.pos_of_ne_zero hcap0) hne hF hfeas_pt
      (sortedJobs_perm d δ) (sortedJobs_pairwise d δ) (sortedJobs d δ).length [] (sortedJobs d δ)
      rfl rfl
    cases hres : condottaForward F r (fun j ↦ d j - δ) δ cap [] (sortedJobs d δ) with
    | found sched => rw [hres] at hfwd; exact hfwd
    | infeasible => rw [hres] at hfwd; exact hfwd
    | refine iv =>
      rw [hres] at hfwd
      rcases hfwd with ⟨hvalid, t₀, ht₀_grid, ht₀_nf, ht₀_in⟩
      refine ⟨hvalid, Finset.card_lt_card ⟨fun t ht ↦ ?_, fun hsub ↦ ?_⟩⟩
      · simp only [survivingGrid, Finset.mem_filter] at ht ⊢
        exact ⟨ht.1, fun ⟨jv, hjv, h1, h2⟩ ↦ ht.2 ⟨jv, List.mem_cons_of_mem iv hjv, h1, h2⟩⟩
      · have hm : t₀ ∈ survivingGrid r δ F := by
          simp only [survivingGrid, Finset.mem_filter]; exact ⟨ht₀_grid, ht₀_nf⟩
        have hm' := hsub hm
        simp only [survivingGrid, Finset.mem_filter] at hm'
        exact hm'.2 ht₀_in

private lemma condottaLoop_sound_complete {J : Type*} [Fintype J]
    {r d : J → ℝ} {δ : ℝ} (hδ : 0 < δ) (cap : ℕ) :
    ∀ (n : ℕ) (F : List (ℝ × ℝ)),
      (survivingGrid r δ F).card = n →
      IsForbiddenIntervalValid r d δ cap F →
      match (condottaLoop r d δ cap (sortedJobs d δ) F).1 with
      | some sched => IsDeadlineFeasible r d δ cap sched
      | none => ¬ ∃ sched : BatchSchedule J, IsDeadlineFeasible r d δ cap sched
  | n, F, hn, hF => by
    induction n using Nat.strong_induction_on generalizing F with
    | ind n ih =>
      unfold condottaLoop
      have hstep := condottaStep_sound_complete (J := J) (r := r) (d := d) hδ (cap := cap) hF
      cases hcs : condottaStep r d δ cap (sortedJobs d δ) F with
      | found sched => rw [hcs] at hstep; simpa using hstep
      | infeasible => rw [hcs] at hstep; simpa using hstep
      | refine iv =>
        rw [hcs] at hstep
        rcases hstep with ⟨hF', hcard⟩
        simp only [hcard, ↓reduceDIte]
        exact ih (survivingGrid r δ (iv :: F)).card (hn ▸ hcard) (iv :: F) rfl hF'

/-- Soundness of `condottaFindFeasible`: any returned schedule `sched` satisfies
`IsDeadlineFeasible r d δ cap sched` when `0 < δ`. -/
theorem condottaFindFeasible_spec {J : Type*} [Fintype J]
    {r d : J → ℝ} {δ : ℝ} (hδ : 0 < δ) {cap : ℕ} {sched : BatchSchedule J}
    (hres : condottaFindFeasible r d δ cap = some sched) :
    IsDeadlineFeasible r d δ cap sched := by
  have hmain := condottaLoop_sound_complete (J := J) (r := r) (d := d) hδ cap
    (survivingGrid r δ []).card [] rfl (isForbiddenIntervalValid_nil r d δ cap)
  change (condottaLoop r d δ cap (sortedJobs d δ) []).1 = some sched at hres
  rw [hres] at hmain
  exact hmain

/-- Exact completeness equivalence of Condotta's algorithm: when `0 < δ`,
`(condottaFindFeasible r d δ cap).isSome` holds if and only if a deadline-feasible schedule exists.
-/
theorem isSome_condottaFindFeasible_iff_exists_isDeadlineFeasible {J : Type*} [Fintype J]
    {r d : J → ℝ} {δ : ℝ} (hδ : 0 < δ) (cap : ℕ) :
    (condottaFindFeasible r d δ cap).isSome ↔
      ∃ sched : BatchSchedule J, IsDeadlineFeasible r d δ cap sched := by
  have hmain := condottaLoop_sound_complete (J := J) (r := r) (d := d) hδ cap
    (survivingGrid r δ []).card [] rfl (isForbiddenIntervalValid_nil r d δ cap)
  change (condottaLoop r d δ cap (sortedJobs d δ) []).1.isSome ↔ _
  cases h : (condottaLoop r d δ cap (sortedJobs d δ) []).1 with
  | none =>
    rw [h] at hmain
    exact ⟨fun hc ↦ by simp at hc, fun hex ↦ absurd hex hmain⟩
  | some sched => rw [h] at hmain; exact ⟨fun _ ↦ ⟨sched, hmain⟩, fun _ ↦ rfl⟩

private lemma condottaLoop_steps_le {J : Type*} [Fintype J]
    (r d : J → ℝ) (δ : ℝ) (cap : ℕ) :
    ∀ (n : ℕ) (F : List (ℝ × ℝ)),
      (survivingGrid r δ F).card = n →
      (condottaLoop r d δ cap (sortedJobs d δ) F).2 ≤ (survivingGrid r δ F).card
  | n, F, hn => by
    induction n using Nat.strong_induction_on generalizing F with
    | ind n ih =>
      unfold condottaLoop
      cases condottaStep r d δ cap (sortedJobs d δ) F with
      | found _ => simp
      | infeasible => simp
      | refine iv =>
        dsimp only
        split_ifs with hlt
        · have hrec := ih (survivingGrid r δ (iv :: F)).card (hn ▸ hlt) (iv :: F) rfl
          omega
        · simp

/-- Quadratic outer-iteration bound: `condottaSteps r d δ cap ≤ (Fintype.card J) ^ 2`. -/
theorem condottaSteps_le_sq {J : Type*} [Fintype J]
    (r d : J → ℝ) (δ : ℝ) (cap : ℕ) :
    condottaSteps r d δ cap ≤ (Fintype.card J) ^ 2 := by
  classical
  change (condottaLoop r d δ cap (sortedJobs d δ) []).2 ≤ (Fintype.card J) ^ 2
  have h1 := condottaLoop_steps_le r d δ cap (survivingGrid r δ []).card [] rfl
  have h2 : (survivingGrid r δ []).card ≤ (canonicalGrid r δ).card := by
    dsimp only [survivingGrid]
    exact Finset.card_filter_le _ _
  exact h1.trans (h2.trans (card_canonicalGrid_le r δ))

end CondottaProofs

/-! ### Non-vacuity and interval-refinement witnesses -/

section Witnesses

/-- Positive and negative Condotta feasibility witness on `Fin 3`, matching the capacity-2 vs.
capacity-1 separation from `parallelBatch_capacity_witness`. -/
theorem condotta_capacity_witness :
    let r : Fin 3 → ℝ := fun i ↦ if i = 0 then 0 else if i = 1 then 2 else 10
    let d : Fin 3 → ℝ := fun i ↦ if i = 0 then 12 else if i = 1 then 12 else 22
    (∃ sched, condottaFindFeasible r d 10 2 = some sched ∧ IsDeadlineFeasible r d 10 2 sched) ∧
      condottaFindFeasible r d 10 1 = none := by
  intro r d
  obtain ⟨hpos, hneg⟩ := parallelBatch_capacity_witness
  constructor
  · have his : (condottaFindFeasible r d 10 2).isSome :=
      (isSome_condottaFindFeasible_iff_exists_isDeadlineFeasible (by norm_num : (0 : ℝ) < 10) 2).mpr
        hpos
    obtain ⟨sched, hsched⟩ := Option.isSome_iff_exists.mp his
    exact ⟨sched, hsched, condottaFindFeasible_spec (by norm_num : (0 : ℝ) < 10) hsched⟩
  · by_contra hne
    obtain ⟨sched, hsched⟩ := Option.ne_none_iff_exists'.mp hne
    exact hneg ⟨sched, condottaFindFeasible_spec (by norm_num : (0 : ℝ) < 10) hsched⟩

/-- Nontrivial interval-refinement witness on `Fin 2`: greedy EDF starts job `0` at `t = 0` and
misses job `1`'s deadline `16` (`10 > 6`), forcing Condotta's algorithm to forbid `(-4, 5)`, delay
the single batch to `t = 5`, and certify a feasible schedule within `condottaSteps ≤ 4`. -/
theorem condotta_refinement_witness :
    let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else 5
    let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 110 else 16
    (∃ sched, condottaFindFeasible r d 10 2 = some sched ∧ IsDeadlineFeasible r d 10 2 sched) ∧
      condottaSteps r d 10 2 ≤ 4 := by
  intro r d
  have hfeas : ∃ sched : BatchSchedule (Fin 2), IsDeadlineFeasible r d 10 2 sched := by
    refine ⟨{ numBatches := 1, start := fun _ ↦ 5, assign := fun _ ↦ 0 },
      ⟨⟨fun i j hij ↦ ?_, fun j ↦ ?_, fun b ↦ ?_⟩, fun j ↦ ?_⟩⟩
    · fin_cases i; fin_cases j; simp at hij
    · fin_cases j <;> simp [r, BatchSchedule.jobStart_apply]
    · rw [BatchSchedule.batchLoad_def]
      exact (Finset.card_le_univ _).trans (by decide)
    · fin_cases j <;>
        (simp [d, BatchSchedule.jobEnd_apply, BatchSchedule.jobStart_apply]; norm_num)
  have his : (condottaFindFeasible r d 10 2).isSome :=
    (isSome_condottaFindFeasible_iff_exists_isDeadlineFeasible (by norm_num : (0 : ℝ) < 10) 2).mpr
      hfeas
  obtain ⟨sched, hsched⟩ := Option.isSome_iff_exists.mp his
  refine ⟨⟨sched, hsched, condottaFindFeasible_spec (by norm_num : (0 : ℝ) < 10) hsched⟩, ?_⟩
  simpa using condottaSteps_le_sq r d 10 2

end Witnesses

end Scheduling
