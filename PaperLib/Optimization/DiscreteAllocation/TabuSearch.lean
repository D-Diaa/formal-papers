module

public import PaperLib.Optimization.Combinatorial.VariableNeighborhoodSearch

/-!
# Deterministic Tabu Search and Aspiration Calculus

Domain-agnostic mathematical infrastructure for deterministic Tabu Search with finite move tenures
and aspiration-criterion overrides on an arbitrary state space `X : Type*`, move type `M : Type*`,
feasibility predicate `Feas : X → Prop`, and linearly ordered objective codomain `α : Type*`:

1. **Search state (`TabuState`, `TabuState.init`)**: bundles the current iterate `current`,
   incumbent `best`, and move-tenure map `tenure : M → ℕ`, with initial state `TabuState.init`.
2. **Tenure updates and admissibility (`updateTenure`, `IsTabuMove`, `IsAdmissibleMove`)**: sets the
   chosen move's tenure to `T` and decrements all other moves by `1` (clamped at `0`), declaring a
   move admissible when it preserves `Feas` and is either non-tabu or satisfies the aspiration
   criterion `f (applyMove m st.current) < f st.best`.
3. **Deterministic move selection and iteration (`selectBestAdmissible`, `tabuStep`, `tabuLoop`,
   `tabuRun`)**: structural list recursion selecting the first-occurring minimum-`f` admissible
   move, step transitions updating `best` via `acceptIfBetter`, multi-step iteration, and runner
   returning the final incumbent.
4. **Invariants, dual-bound sandwich, and gap monotonicity**: feasibility and incumbent-ordering
   preservation (`tabuStep_preserves`, `tabuLoop_preserves`, `tabuRun_preserves`), antitone
   incumbent objective (`tabuStep_best_le`, `tabuLoop_best_antitone`, `tabuRun_best_le_init`),
   dual-bound sandwich (`tabuRun_sandwich`), `optimalityGap` monotonicity
   (`optimalityGap_tabuRun_le`), tabu marking (`tabuStep_chosen_isTabu`), and aspiration-driven
   incumbent improvement (`tabuStep_aspiration_improves_best`).
5. **Non-vacuity and separation witnesses on `Fin 3`**: a 3-state witness where `0` is a strict
   local minimum for all moves so pure strict-improvement descent (`vndLoop`) stays at `0`, while
   `tabuRun` with `T = 1` worsens `0 → 1`, forbids `1 → 0` via tabu tenure, and reaches the global
   minimum `2`; plus a reachable aspiration-criterion trigger witness.

## Main declarations

- `Optimization.TabuState`, `Optimization.TabuState.init`, `Optimization.TabuState.init_current`,
  `Optimization.TabuState.init_best`, `Optimization.TabuState.init_tenure`.
- `Optimization.updateTenure`, `Optimization.updateTenure_def`, `Optimization.updateTenure_self`,
  `Optimization.updateTenure_ne`, `Optimization.updateTenure_le`,
  `Optimization.updateTenure_le_of_ne`, `Optimization.updateTenure_le_of_le`.
- `Optimization.IsTabuMove`, `Optimization.isTabuMove_def`, `Optimization.isTabuMove_iff`,
  `Optimization.IsAdmissibleMove`, `Optimization.isAdmissibleMove_def`,
  `Optimization.isAdmissibleMove_iff`.
- `Optimization.selectBestAdmissible`, `Optimization.selectBestAdmissible_eq_none_iff`,
  `Optimization.selectBestAdmissible_eq_some_iff`, `Optimization.tabuStep`,
  `Optimization.tabuLoop`, `Optimization.tabuRun`.
- `Optimization.tabuStep_preserves`, `Optimization.tabuStep_best_le`,
  `Optimization.tabuStep_chosen_isTabu`, `Optimization.tabuStep_aspiration_improves_best`,
  `Optimization.not_isAdmissibleMove_next_of_involutive`, `Optimization.tabuLoop_preserves`,
  `Optimization.tabuLoop_best_antitone`, `Optimization.tabuRun_preserves`,
  `Optimization.tabuRun_best_le_init`, `Optimization.tabuRun_sandwich`,
  `Optimization.optimalityGap_tabuRun_le`.
- `Optimization.tabuWitnessApply`, `Optimization.vndLoop_tabuWitness_zero`,
  `Optimization.tabuRun_tabuWitness_two`, `Optimization.exists_tabuRun_escapes_strict_localMin`,
  `Optimization.tabuAspirationApply`, `Optimization.exists_tabuSearch_aspiration_trigger`.
-/

@[expose] public section

namespace Optimization

open PaperLib.Optimization

/-! ### Search state and tenure updates -/

section StateAndTenure

variable {X M : Type*}

/-- Search state of deterministic Tabu Search on state space `X` with move space `M`, tracking
the current iterate, the best incumbent solution seen so far, and the remaining tabu tenure of
each move. -/
@[ext]
structure TabuState (X M : Type*) where
  /-- Current iterate in the search trajectory. -/
  current : X
  /-- Best incumbent solution encountered along the trajectory. -/
  best : X
  /-- Remaining tabu tenure (number of forbidden steps) for each move. -/
  tenure : M → ℕ

/-- Initial Tabu Search state starting at `x₀` with incumbent `x₀` and zero tabu tenures. -/
def TabuState.init (x₀ : X) : TabuState X M :=
  ⟨x₀, x₀, fun _ ↦ 0⟩

/-- Definitional formula for `TabuState.init`. -/
theorem TabuState.init_def (x₀ : X) :
    (TabuState.init x₀ : TabuState X M) = ⟨x₀, x₀, fun _ ↦ 0⟩ := rfl

@[simp, grind =]
theorem TabuState.init_current (x₀ : X) :
    (TabuState.init x₀ : TabuState X M).current = x₀ := rfl

@[simp, grind =]
theorem TabuState.init_best (x₀ : X) :
    (TabuState.init x₀ : TabuState X M).best = x₀ := rfl

@[simp, grind =]
theorem TabuState.init_tenure (x₀ : X) (m : M) :
    (TabuState.init x₀ : TabuState X M).tenure m = 0 := rfl

/-- Update the tabu tenure map after executing move `chosen` with tabu duration `T`:
`chosen` receives tenure `T`, while every other move's remaining tenure decrements by `1`
(clamped at `0`). -/
def updateTenure [DecidableEq M] (T : ℕ) (tenure : M → ℕ) (chosen m : M) : ℕ :=
  if m = chosen then T else tenure m - 1

/-- Definitional formula for `updateTenure`. -/
theorem updateTenure_def [DecidableEq M] (T : ℕ) (tenure : M → ℕ) (chosen m : M) :
    updateTenure T tenure chosen m = if m = chosen then T else tenure m - 1 := rfl

@[simp, grind =]
theorem updateTenure_self [DecidableEq M] (T : ℕ) (tenure : M → ℕ) (chosen : M) :
    updateTenure T tenure chosen chosen = T := by
  simp [updateTenure_def]

@[simp, grind =]
theorem updateTenure_ne [DecidableEq M] (T : ℕ) (tenure : M → ℕ) {chosen m : M}
    (hm : m ≠ chosen) : updateTenure T tenure chosen m = tenure m - 1 := by
  simp [updateTenure_def, hm]

/-- Every updated tenure is bounded above by `max T (tenure m)`. -/
theorem updateTenure_le [DecidableEq M] (T : ℕ) (tenure : M → ℕ) (chosen m : M) :
    updateTenure T tenure chosen m ≤ max T (tenure m) := by
  rw [updateTenure_def]
  split_ifs
  · exact le_max_left _ _
  · exact le_trans (Nat.sub_le _ _) (le_max_right _ _)

/-- If `m ≠ chosen`, `updateTenure` never increases `m`'s tenure. -/
theorem updateTenure_le_of_ne [DecidableEq M] (T : ℕ) (tenure : M → ℕ) {chosen m : M}
    (hm : m ≠ chosen) : updateTenure T tenure chosen m ≤ tenure m := by
  rw [updateTenure_ne T tenure hm]
  exact Nat.sub_le _ _

/-- If `tenure m ≤ T`, then `updateTenure T tenure chosen m ≤ T`. -/
theorem updateTenure_le_of_le [DecidableEq M] {T : ℕ} {tenure : M → ℕ} (chosen : M) {m : M}
    (h : tenure m ≤ T) : updateTenure T tenure chosen m ≤ T :=
  le_trans (updateTenure_le T tenure chosen m) (max_le le_rfl h)

end StateAndTenure

/-! ### Tabu status and move admissibility -/

section Admissibility

variable {X M α : Type*}

/-- A move `m` is *tabu* under tenure map `tenure` if it has strictly positive remaining tenure
(`0 < tenure m`). -/
def IsTabuMove (tenure : M → ℕ) (m : M) : Prop :=
  0 < tenure m

/-- Definitional formula for `IsTabuMove`. -/
theorem isTabuMove_def (tenure : M → ℕ) (m : M) :
    IsTabuMove tenure m = (0 < tenure m) := rfl

@[simp, grind =]
theorem isTabuMove_iff {tenure : M → ℕ} {m : M} :
    IsTabuMove tenure m ↔ 0 < tenure m := Iff.rfl

/-- Negation characterization of `IsTabuMove`: a move is non-tabu iff its tenure is `0`. -/
theorem not_isTabuMove_iff {tenure : M → ℕ} {m : M} :
    ¬ IsTabuMove tenure m ↔ tenure m = 0 := by
  rw [isTabuMove_iff]
  omega

/-- A move `m` is *admissible* from state `st` if applying `m` to `st.current` preserves
feasibility `Feas` and either `m` is non-tabu (`st.tenure m = 0`) or `m` satisfies the aspiration
criterion (`f (applyMove m st.current) < f st.best`). -/
def IsAdmissibleMove (Feas : X → Prop) (f : X → α) [LT α] (applyMove : M → X → X)
    (st : TabuState X M) (m : M) : Prop :=
  Feas (applyMove m st.current) ∧
    (st.tenure m = 0 ∨ f (applyMove m st.current) < f st.best)

/-- Definitional formula for `IsAdmissibleMove`. -/
theorem isAdmissibleMove_def (Feas : X → Prop) (f : X → α) [LT α] (applyMove : M → X → X)
    (st : TabuState X M) (m : M) :
    IsAdmissibleMove Feas f applyMove st m =
      (Feas (applyMove m st.current) ∧
        (st.tenure m = 0 ∨ f (applyMove m st.current) < f st.best)) := rfl

@[simp, grind =]
theorem isAdmissibleMove_iff {Feas : X → Prop} {f : X → α} [LT α] {applyMove : M → X → X}
    {st : TabuState X M} {m : M} :
    IsAdmissibleMove Feas f applyMove st m ↔
      Feas (applyMove m st.current) ∧
        (st.tenure m = 0 ∨ f (applyMove m st.current) < f st.best) := Iff.rfl

/-- An admissible move preserves feasibility. -/
theorem IsAdmissibleMove.feas {Feas : X → Prop} {f : X → α} [LT α] {applyMove : M → X → X}
    {st : TabuState X M} {m : M} (h : IsAdmissibleMove Feas f applyMove st m) :
    Feas (applyMove m st.current) :=
  (isAdmissibleMove_iff.mp h).1

/-- Any feasible non-tabu move is admissible. -/
theorem isAdmissibleMove_of_not_isTabuMove {Feas : X → Prop} {f : X → α} [LT α]
    {applyMove : M → X → X} {st : TabuState X M} {m : M}
    (hFeas : Feas (applyMove m st.current)) (hTabu : ¬ IsTabuMove st.tenure m) :
    IsAdmissibleMove Feas f applyMove st m :=
  ⟨hFeas, Or.inl (not_isTabuMove_iff.mp hTabu)⟩

/-- Any feasible move satisfying the aspiration criterion is admissible regardless of tenure. -/
theorem isAdmissibleMove_of_aspiration {Feas : X → Prop} {f : X → α} [LT α]
    {applyMove : M → X → X} {st : TabuState X M} {m : M}
    (hFeas : Feas (applyMove m st.current)) (hAsp : f (applyMove m st.current) < f st.best) :
    IsAdmissibleMove Feas f applyMove st m :=
  ⟨hFeas, Or.inr hAsp⟩

/-- A tabu move is admissible iff it preserves feasibility and triggers the aspiration
criterion. -/
theorem isAdmissibleMove_iff_of_isTabuMove {Feas : X → Prop} {f : X → α} [LT α]
    {applyMove : M → X → X} {st : TabuState X M} {m : M} (hTabu : IsTabuMove st.tenure m) :
    IsAdmissibleMove Feas f applyMove st m ↔
      Feas (applyMove m st.current) ∧ f (applyMove m st.current) < f st.best := by
  have hne : st.tenure m ≠ 0 := Nat.ne_of_gt (isTabuMove_iff.mp hTabu)
  simp [hne]

end Admissibility

/-! ### Deterministic move selection -/

section Selection

variable {X M α : Type*}

/-- Deterministically select the first-occurring admissible move from `moves` minimizing
`f (applyMove m st.current)`, returning `none` when no move in `moves` is admissible. -/
noncomputable def selectBestAdmissible (Feas : X → Prop) [LinearOrder α] (f : X → α)
    (applyMove : M → X → X) (st : TabuState X M) : List M → Option M
  | [] => none
  | m :: ms => by
    classical
    exact
      if IsAdmissibleMove Feas f applyMove st m then
        match selectBestAdmissible Feas f applyMove st ms with
        | none => some m
        | some m' =>
          if f (applyMove m st.current) ≤ f (applyMove m' st.current) then some m else some m'
      else
        selectBestAdmissible Feas f applyMove st ms

@[simp, grind =]
theorem selectBestAdmissible_nil (Feas : X → Prop) [LinearOrder α] (f : X → α)
    (applyMove : M → X → X) (st : TabuState X M) :
    selectBestAdmissible Feas f applyMove st [] = none := rfl

/-- Unfolding lemma for `selectBestAdmissible` when the head move `m` is inadmissible. -/
theorem selectBestAdmissible_cons_of_not_admissible {Feas : X → Prop} [LinearOrder α]
    {f : X → α} {applyMove : M → X → X} {st : TabuState X M} {m : M} (ms : List M)
    (hm : ¬ IsAdmissibleMove Feas f applyMove st m) :
    selectBestAdmissible Feas f applyMove st (m :: ms) =
      selectBestAdmissible Feas f applyMove st ms := by
  rw [selectBestAdmissible]
  split_ifs
  rfl

/-- Unfolding lemma for `selectBestAdmissible` when `m` is admissible and the tail has no
admissible moves. -/
theorem selectBestAdmissible_cons_of_admissible_none {Feas : X → Prop} [LinearOrder α]
    {f : X → α} {applyMove : M → X → X} {st : TabuState X M} {m : M} (ms : List M)
    (hm : IsAdmissibleMove Feas f applyMove st m)
    (htail : selectBestAdmissible Feas f applyMove st ms = none) :
    selectBestAdmissible Feas f applyMove st (m :: ms) = some m := by
  rw [selectBestAdmissible]
  split_ifs
  rw [htail]

/-- Unfolding lemma for `selectBestAdmissible` when `m` is admissible and the tail selects
`m'`. -/
theorem selectBestAdmissible_cons_of_admissible_some {Feas : X → Prop} [LinearOrder α]
    {f : X → α} {applyMove : M → X → X} {st : TabuState X M} {m m' : M} (ms : List M)
    (hm : IsAdmissibleMove Feas f applyMove st m)
    (htail : selectBestAdmissible Feas f applyMove st ms = some m') :
    selectBestAdmissible Feas f applyMove st (m :: ms) =
      if f (applyMove m st.current) ≤ f (applyMove m' st.current) then some m else some m' := by
  rw [selectBestAdmissible]
  split_ifs with h <;> (rw [htail]; simp [h])

/-- `selectBestAdmissible` returns `none` if and only if no move in `moves` is admissible. -/
theorem selectBestAdmissible_eq_none_iff {Feas : X → Prop} [LinearOrder α] {f : X → α}
    {applyMove : M → X → X} {st : TabuState X M} {moves : List M} :
    selectBestAdmissible Feas f applyMove st moves = none ↔
      ∀ m ∈ moves, ¬ IsAdmissibleMove Feas f applyMove st m := by
  induction moves with
  | nil => simp
  | cons m ms ih =>
    by_cases hm : IsAdmissibleMove Feas f applyMove st m
    · constructor
      · intro h
        cases htail : selectBestAdmissible Feas f applyMove st ms with
        | none =>
          rw [selectBestAdmissible_cons_of_admissible_none ms hm htail] at h
          cases h
        | some m' =>
          rw [selectBestAdmissible_cons_of_admissible_some ms hm htail] at h
          split_ifs at h
      · intro hall
        exact absurd hm (hall m (by simp))
    · rw [selectBestAdmissible_cons_of_not_admissible ms hm, ih]
      exact ⟨fun h x hx ↦ by
        rcases List.mem_cons.mp hx with rfl | hx
        · exact hm
        · exact h x hx, fun h x hx ↦ h x (List.mem_cons_of_mem m hx)⟩

private lemma selectBestAdmissible_some_spec {Feas : X → Prop} [LinearOrder α] {f : X → α}
    {applyMove : M → X → X} {st : TabuState X M} :
    ∀ {moves : List M} {m : M},
      selectBestAdmissible Feas f applyMove st moves = some m →
      ∃ l₁ l₂ : List M, moves = l₁ ++ m :: l₂ ∧
        IsAdmissibleMove Feas f applyMove st m ∧
        (∀ y ∈ l₁, IsAdmissibleMove Feas f applyMove st y →
          f (applyMove m st.current) < f (applyMove y st.current)) ∧
        (∀ y ∈ l₂, IsAdmissibleMove Feas f applyMove st y →
          f (applyMove m st.current) ≤ f (applyMove y st.current))
  | [], _, h => by simp at h
  | x :: xs, m, h => by
    by_cases hx : IsAdmissibleMove Feas f applyMove st x
    · cases htail : selectBestAdmissible Feas f applyMove st xs with
      | none =>
        rw [selectBestAdmissible_cons_of_admissible_none xs hx htail] at h
        injection h with hxm
        subst hxm
        refine ⟨[], xs, rfl, hx, fun _ hy ↦ by simp at hy, fun y hy hyAdm ↦ ?_⟩
        exact absurd hyAdm (selectBestAdmissible_eq_none_iff.mp htail y hy)
      | some m' =>
        obtain ⟨l₁, l₂, hEq, hm', h₁, h₂⟩ := selectBestAdmissible_some_spec htail
        have hxs : ∀ y ∈ xs, IsAdmissibleMove Feas f applyMove st y →
            f (applyMove m' st.current) ≤ f (applyMove y st.current) := by
          intro y hy hyAdm
          rw [hEq] at hy
          simp only [List.mem_append, List.mem_cons] at hy
          rcases hy with hy | rfl | hy
          · exact le_of_lt (h₁ y hy hyAdm)
          · exact le_rfl
          · exact h₂ y hy hyAdm
        rw [selectBestAdmissible_cons_of_admissible_some xs hx htail] at h
        split_ifs at h with hle
        · injection h with hxm
          subst hxm
          refine ⟨[], xs, rfl, hx, fun _ hy ↦ by simp at hy, fun y hy hyAdm ↦ ?_⟩
          exact le_trans hle (hxs y hy hyAdm)
        · injection h with hmm'
          subst hmm'
          refine ⟨x :: l₁, l₂, by simp [hEq], hm', fun y hy hyAdm ↦ ?_, h₂⟩
          simp only [List.mem_cons] at hy
          rcases hy with rfl | hy
          · exact lt_of_not_ge hle
          · exact h₁ y hy hyAdm
    · rw [selectBestAdmissible_cons_of_not_admissible xs hx] at h
      obtain ⟨l₁, l₂, hEq, hm, h₁, h₂⟩ := selectBestAdmissible_some_spec h
      refine ⟨x :: l₁, l₂, by simp [hEq], hm, fun y hy hyAdm ↦ ?_, h₂⟩
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy
      · exact absurd hyAdm hx
      · exact h₁ y hy hyAdm

/-- Any move returned by `selectBestAdmissible` belongs to `moves`. -/
theorem selectBestAdmissible_eq_some_mem {Feas : X → Prop} [LinearOrder α] {f : X → α}
    {applyMove : M → X → X} {st : TabuState X M} {moves : List M} {m : M}
    (h : selectBestAdmissible Feas f applyMove st moves = some m) : m ∈ moves := by
  obtain ⟨l₁, l₂, hEq, _⟩ := selectBestAdmissible_some_spec h
  simp [hEq]

/-- Any move returned by `selectBestAdmissible` is admissible. -/
theorem selectBestAdmissible_eq_some_admissible {Feas : X → Prop} [LinearOrder α] {f : X → α}
    {applyMove : M → X → X} {st : TabuState X M} {moves : List M} {m : M}
    (h : selectBestAdmissible Feas f applyMove st moves = some m) :
    IsAdmissibleMove Feas f applyMove st m := by
  obtain ⟨_, _, _, hm, _⟩ := selectBestAdmissible_some_spec h
  exact hm

/-- Any move returned by `selectBestAdmissible` minimizes `f (applyMove · st.current)` among all
admissible moves in `moves`. -/
theorem selectBestAdmissible_eq_some_le {Feas : X → Prop} [LinearOrder α] {f : X → α}
    {applyMove : M → X → X} {st : TabuState X M} {moves : List M} {m : M}
    (h : selectBestAdmissible Feas f applyMove st moves = some m) :
    ∀ y ∈ moves, IsAdmissibleMove Feas f applyMove st y →
      f (applyMove m st.current) ≤ f (applyMove y st.current) := by
  obtain ⟨l₁, l₂, hEq, _, h₁, h₂⟩ := selectBestAdmissible_some_spec h
  intro y hy hyAdm
  rw [hEq] at hy
  simp only [List.mem_append, List.mem_cons] at hy
  rcases hy with hy | rfl | hy
  · exact le_of_lt (h₁ y hy hyAdm)
  · exact le_rfl
  · exact h₂ y hy hyAdm

private lemma selectBestAdmissible_of_decomp {Feas : X → Prop} [LinearOrder α] {f : X → α}
    {applyMove : M → X → X} {st : TabuState X M} {m : M} {l₂ : List M} :
    ∀ l₁ : List M,
      IsAdmissibleMove Feas f applyMove st m →
      (∀ y ∈ l₁, IsAdmissibleMove Feas f applyMove st y →
        f (applyMove m st.current) < f (applyMove y st.current)) →
      (∀ y ∈ l₂, IsAdmissibleMove Feas f applyMove st y →
        f (applyMove m st.current) ≤ f (applyMove y st.current)) →
      selectBestAdmissible Feas f applyMove st (l₁ ++ m :: l₂) = some m
  | [], hm, _, h₂ => by
    simp only [List.nil_append]
    cases htail : selectBestAdmissible Feas f applyMove st l₂ with
    | none => exact selectBestAdmissible_cons_of_admissible_none l₂ hm htail
    | some m' =>
      rw [selectBestAdmissible_cons_of_admissible_some l₂ hm htail]
      have hle := h₂ m' (selectBestAdmissible_eq_some_mem htail)
        (selectBestAdmissible_eq_some_admissible htail)
      simp [hle]
  | x :: xs, hm, h₁, h₂ => by
    have ih := selectBestAdmissible_of_decomp xs hm
      (fun y hy ↦ h₁ y (List.mem_cons_of_mem x hy)) h₂
    rw [List.cons_append]
    by_cases hx : IsAdmissibleMove Feas f applyMove st x
    · rw [selectBestAdmissible_cons_of_admissible_some _ hx ih]
      have hlt := h₁ x (List.mem_cons_self) hx
      simp [not_le_of_gt hlt]
    · rw [selectBestAdmissible_cons_of_not_admissible _ hx]
      exact ih

/-- Complete characterization of `selectBestAdmissible Feas f applyMove st moves = some m`: `m`
is the first-occurring admissible move achieving the minimum objective value over all admissible
moves in `moves`. -/
theorem selectBestAdmissible_eq_some_iff {Feas : X → Prop} [LinearOrder α] {f : X → α}
    {applyMove : M → X → X} {st : TabuState X M} {moves : List M} {m : M} :
    selectBestAdmissible Feas f applyMove st moves = some m ↔
      ∃ l₁ l₂ : List M, moves = l₁ ++ m :: l₂ ∧
        IsAdmissibleMove Feas f applyMove st m ∧
        (∀ y ∈ l₁, IsAdmissibleMove Feas f applyMove st y →
          f (applyMove m st.current) < f (applyMove y st.current)) ∧
        (∀ y ∈ l₂, IsAdmissibleMove Feas f applyMove st y →
          f (applyMove m st.current) ≤ f (applyMove y st.current)) :=
  ⟨selectBestAdmissible_some_spec, fun ⟨l₁, _, hEq, hm, h₁, h₂⟩ ↦
    hEq ▸ selectBestAdmissible_of_decomp l₁ hm h₁ h₂⟩

end Selection

/-! ### Tabu Search step, loop, and runner -/

section StepAndLoop

variable {X M α : Type*}

/-- One deterministic step of Tabu Search: selects the best admissible move from `moves`; if
found (`some m`), moves to `x' = applyMove m st.current`, updates `best` via `acceptIfBetter`,
and sets `m`'s tenure to `T` while decrementing all other tenures by `1`; if none is admissible,
keeps `current` and `best` unchanged while decrementing all tenures by `1`. -/
noncomputable def tabuStep (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) (st : TabuState X M) : TabuState X M :=
  match selectBestAdmissible Feas f applyMove st moves with
  | none => ⟨st.current, st.best, fun m ↦ st.tenure m - 1⟩
  | some m =>
    let x' := applyMove m st.current
    ⟨x', (acceptIfBetter f (fun _ ↦ x') st.best).2, updateTenure T st.tenure m⟩

/-- Definitional formula for `tabuStep`. -/
theorem tabuStep_def (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) (st : TabuState X M) :
    tabuStep Feas f applyMove T moves st =
      match selectBestAdmissible Feas f applyMove st moves with
      | none => ⟨st.current, st.best, fun m ↦ st.tenure m - 1⟩
      | some m =>
        let x' := applyMove m st.current
        ⟨x', (acceptIfBetter f (fun _ ↦ x') st.best).2, updateTenure T st.tenure m⟩ := rfl

@[simp, grind =]
theorem tabuStep_none_current {Feas : X → Prop} [LinearOrder α] {f : X → α} [DecidableEq M]
    {applyMove : M → X → X} {T : ℕ} {moves : List M} {st : TabuState X M}
    (h : selectBestAdmissible Feas f applyMove st moves = none) :
    (tabuStep Feas f applyMove T moves st).current = st.current := by
  rw [tabuStep_def, h]

@[simp, grind =]
theorem tabuStep_none_best {Feas : X → Prop} [LinearOrder α] {f : X → α} [DecidableEq M]
    {applyMove : M → X → X} {T : ℕ} {moves : List M} {st : TabuState X M}
    (h : selectBestAdmissible Feas f applyMove st moves = none) :
    (tabuStep Feas f applyMove T moves st).best = st.best := by
  rw [tabuStep_def, h]

@[simp, grind =]
theorem tabuStep_none_tenure {Feas : X → Prop} [LinearOrder α] {f : X → α} [DecidableEq M]
    {applyMove : M → X → X} {T : ℕ} {moves : List M} {st : TabuState X M}
    (h : selectBestAdmissible Feas f applyMove st moves = none) (m : M) :
    (tabuStep Feas f applyMove T moves st).tenure m = st.tenure m - 1 := by
  rw [tabuStep_def, h]

/-- Unfolding formula for `tabuStep` when `selectBestAdmissible` selects `m`. -/
theorem tabuStep_some {Feas : X → Prop} [LinearOrder α] {f : X → α} [DecidableEq M]
    {applyMove : M → X → X} {T : ℕ} {moves : List M} {st : TabuState X M} {m : M}
    (h : selectBestAdmissible Feas f applyMove st moves = some m) :
    tabuStep Feas f applyMove T moves st =
      let x' := applyMove m st.current
      ⟨x', (acceptIfBetter f (fun _ ↦ x') st.best).2, updateTenure T st.tenure m⟩ := by
  rw [tabuStep_def, h]

/-- Updated current iterate of `tabuStep` when `selectBestAdmissible` selects `m`. -/
theorem tabuStep_some_current {Feas : X → Prop} [LinearOrder α] {f : X → α} [DecidableEq M]
    {applyMove : M → X → X} {T : ℕ} {moves : List M} {st : TabuState X M} {m : M}
    (h : selectBestAdmissible Feas f applyMove st moves = some m) :
    (tabuStep Feas f applyMove T moves st).current = applyMove m st.current := by
  rw [tabuStep_some h]

/-- Updated tenure map of `tabuStep` when `selectBestAdmissible` selects `m`. -/
theorem tabuStep_some_tenure {Feas : X → Prop} [LinearOrder α] {f : X → α} [DecidableEq M]
    {applyMove : M → X → X} {T : ℕ} {moves : List M} {st : TabuState X M} {m : M}
    (h : selectBestAdmissible Feas f applyMove st moves = some m) (k : M) :
    (tabuStep Feas f applyMove T moves st).tenure k = updateTenure T st.tenure m k := by
  rw [tabuStep_some h]

/-- Incumbent update of `tabuStep` when the selected move `m` strictly improves `st.best`. -/
theorem tabuStep_some_best_of_lt {Feas : X → Prop} [LinearOrder α] {f : X → α} [DecidableEq M]
    {applyMove : M → X → X} {T : ℕ} {moves : List M} {st : TabuState X M} {m : M}
    (h : selectBestAdmissible Feas f applyMove st moves = some m)
    (hlt : f (applyMove m st.current) < f st.best) :
    (tabuStep Feas f applyMove T moves st).best = applyMove m st.current := by
  rw [tabuStep_some h]
  exact acceptIfBetter_snd_of_lt hlt

/-- Incumbent preservation of `tabuStep` when the selected move `m` does not improve `st.best`. -/
theorem tabuStep_some_best_of_le {Feas : X → Prop} [LinearOrder α] {f : X → α} [DecidableEq M]
    {applyMove : M → X → X} {T : ℕ} {moves : List M} {st : TabuState X M} {m : M}
    (h : selectBestAdmissible Feas f applyMove st moves = some m)
    (hle : f st.best ≤ f (applyMove m st.current)) :
    (tabuStep Feas f applyMove T moves st).best = st.best := by
  rw [tabuStep_some h]
  exact acceptIfBetter_snd_of_le hle

/-- Fuel-bounded deterministic Tabu Search loop executing `n` steps from state `st`. -/
noncomputable def tabuLoop (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) : ℕ → TabuState X M → TabuState X M
  | 0, st => st
  | n + 1, st => tabuLoop Feas f applyMove T moves n (tabuStep Feas f applyMove T moves st)

@[simp, grind =]
theorem tabuLoop_zero (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) (st : TabuState X M) :
    tabuLoop Feas f applyMove T moves 0 st = st := rfl

/-- Step equation for `tabuLoop` at `n + 1`. -/
theorem tabuLoop_succ (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) (n : ℕ) (st : TabuState X M) :
    tabuLoop Feas f applyMove T moves (n + 1) st =
      tabuLoop Feas f applyMove T moves n (tabuStep Feas f applyMove T moves st) := rfl

/-- Semigroup composition law for `tabuLoop`. -/
theorem tabuLoop_add (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) :
    ∀ (k₁ k₂ : ℕ) (st : TabuState X M),
      tabuLoop Feas f applyMove T moves (k₁ + k₂) st =
        tabuLoop Feas f applyMove T moves k₂ (tabuLoop Feas f applyMove T moves k₁ st)
  | 0, _, _ => by simp
  | k₁ + 1, k₂, st => by
    rw [Nat.add_right_comm, tabuLoop_succ, tabuLoop_succ]
    exact tabuLoop_add Feas f applyMove T moves k₁ k₂ _

/-- Run deterministic Tabu Search for `n` steps from initial state `x₀`, returning the best
incumbent found. -/
noncomputable def tabuRun (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) (n : ℕ) (x₀ : X) : X :=
  (tabuLoop Feas f applyMove T moves n (TabuState.init x₀)).best

/-- Definitional formula for `tabuRun`. -/
theorem tabuRun_def (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) (n : ℕ) (x₀ : X) :
    tabuRun Feas f applyMove T moves n x₀ =
      (tabuLoop Feas f applyMove T moves n (TabuState.init x₀)).best := rfl

@[simp, grind =]
theorem tabuRun_zero (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) (x₀ : X) :
    tabuRun Feas f applyMove T moves 0 x₀ = x₀ := rfl

end StepAndLoop

/-! ### Core invariants, dual-bound sandwich, and aspiration consequences -/

section Invariants

variable {X M α : Type*}

/-- `tabuStep` preserves joint feasibility of `current` and `best` together with the ordering
`f st.best ≤ f st.current`. Because `selectBestAdmissible` only returns admissible moves, no extra
closure hypothesis on non-selected moves is required. -/
theorem tabuStep_preserves (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) {st : TabuState X M}
    (h : Feas st.current ∧ Feas st.best ∧ f st.best ≤ f st.current) :
    let st' := tabuStep Feas f applyMove T moves st
    Feas st'.current ∧ Feas st'.best ∧ f st'.best ≤ f st'.current := by
  dsimp only
  cases hSel : selectBestAdmissible Feas f applyMove st moves with
  | none =>
    rw [tabuStep_none_current hSel, tabuStep_none_best hSel]
    exact h
  | some m =>
    have hFeas : Feas (applyMove m st.current) :=
      (selectBestAdmissible_eq_some_admissible hSel).feas
    rw [tabuStep_some hSel]
    exact ⟨hFeas, acceptIfBetter_preserves h.2.1 hFeas,
      acceptIfBetter_snd_le_step f (fun _ ↦ applyMove m st.current) st.best⟩

/-- `tabuStep` never worsens the incumbent objective `f st.best`. -/
theorem tabuStep_best_le (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) (st : TabuState X M) :
    f (tabuStep Feas f applyMove T moves st).best ≤ f st.best := by
  cases hSel : selectBestAdmissible Feas f applyMove st moves with
  | none => rw [tabuStep_none_best hSel]
  | some m =>
    rw [tabuStep_some hSel]
    exact acceptIfBetter_snd_le f (fun _ ↦ applyMove m st.current) st.best

/-- If every move has tenure at most `T`, then `tabuStep` preserves that uniform tenure bound. -/
theorem tabuStep_tenure_le (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) {T : ℕ} (moves : List M) {st : TabuState X M}
    (hTen : ∀ k, st.tenure k ≤ T) (k : M) :
    (tabuStep Feas f applyMove T moves st).tenure k ≤ T := by
  cases hSel : selectBestAdmissible Feas f applyMove st moves with
  | none =>
    rw [tabuStep_none_tenure hSel]
    exact le_trans (Nat.sub_le _ _) (hTen k)
  | some m =>
    rw [tabuStep_some_tenure hSel]
    exact updateTenure_le_of_le m (hTen k)

/-- Whenever `0 < T` and `selectBestAdmissible` selects `m`, the executed move `m` is marked tabu
after `tabuStep`. -/
theorem tabuStep_chosen_isTabu {Feas : X → Prop} [LinearOrder α] {f : X → α} [DecidableEq M]
    {applyMove : M → X → X} {T : ℕ} {moves : List M} {st : TabuState X M} {m : M}
    (hT : 0 < T) (hSel : selectBestAdmissible Feas f applyMove st moves = some m) :
    IsTabuMove (tabuStep Feas f applyMove T moves st).tenure m := by
  rw [isTabuMove_iff, tabuStep_some_tenure hSel, updateTenure_self]
  exact hT

/-- Whenever `selectBestAdmissible` selects a move `m` that is currently tabu, `m` must satisfy
the aspiration criterion and `tabuStep` strictly improves the incumbent objective. -/
theorem tabuStep_aspiration_improves_best {Feas : X → Prop} [LinearOrder α] {f : X → α}
    [DecidableEq M] {applyMove : M → X → X} {T : ℕ} {moves : List M} {st : TabuState X M} {m : M}
    (hSel : selectBestAdmissible Feas f applyMove st moves = some m)
    (hTabu : IsTabuMove st.tenure m) :
    f (applyMove m st.current) < f st.best ∧
      (tabuStep Feas f applyMove T moves st).best = applyMove m st.current ∧
      f (tabuStep Feas f applyMove T moves st).best < f st.best := by
  have hAdm := (isAdmissibleMove_iff_of_isTabuMove hTabu).mp
    (selectBestAdmissible_eq_some_admissible hSel)
  have hBest : (tabuStep Feas f applyMove T moves st).best = applyMove m st.current :=
    tabuStep_some_best_of_lt hSel hAdm.2
  exact ⟨hAdm.2, hBest, hBest ▸ hAdm.2⟩

/-- Anti-cycling for involutive moves: when `0 < T`, `f st.best ≤ f st.current`, and `m` is an
involutive move at `st.current` selected by `selectBestAdmissible`, `m` cannot be immediately
re-selected at the resulting state because it is tabu and fails the aspiration criterion. -/
theorem not_isAdmissibleMove_next_of_involutive {Feas : X → Prop} [LinearOrder α] {f : X → α}
    [DecidableEq M] {applyMove : M → X → X} {T : ℕ} {moves : List M} {st : TabuState X M} {m : M}
    (hT : 0 < T) (hOrder : f st.best ≤ f st.current)
    (hInv : applyMove m (applyMove m st.current) = st.current)
    (hSel : selectBestAdmissible Feas f applyMove st moves = some m) :
    ¬ IsAdmissibleMove Feas f applyMove (tabuStep Feas f applyMove T moves st) m := by
  intro hAdm
  have hTabu := tabuStep_chosen_isTabu (T := T) (moves := moves) hT hSel
  have hAsp := ((isAdmissibleMove_iff_of_isTabuMove hTabu).mp hAdm).2
  have hBestLe := tabuStep_best_le Feas f applyMove T moves st
  rw [tabuStep_some_current hSel, hInv] at hAsp
  exact absurd (lt_of_lt_of_le hAsp (le_trans hBestLe hOrder)) (lt_irrefl _)

/-- `tabuLoop` preserves feasibility of `current` and `best` together with
`f st.best ≤ f st.current`. -/
theorem tabuLoop_preserves (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) :
    ∀ (n : ℕ) {st : TabuState X M},
      (Feas st.current ∧ Feas st.best ∧ f st.best ≤ f st.current) →
      let st' := tabuLoop Feas f applyMove T moves n st
      Feas st'.current ∧ Feas st'.best ∧ f st'.best ≤ f st'.current
  | 0, _, h => h
  | n + 1, _, h =>
    tabuLoop_preserves Feas f applyMove T moves n
      (tabuStep_preserves Feas f applyMove T moves h)

/-- `tabuLoop` never worsens the incumbent objective `f st.best`. -/
theorem tabuLoop_best_le (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) :
    ∀ (n : ℕ) (st : TabuState X M),
      f (tabuLoop Feas f applyMove T moves n st).best ≤ f st.best
  | 0, _ => le_rfl
  | n + 1, st =>
    le_trans (tabuLoop_best_le Feas f applyMove T moves n _)
      (tabuStep_best_le Feas f applyMove T moves st)

/-- The incumbent objective along `tabuLoop` is antitone in the iteration count. -/
theorem tabuLoop_best_antitone (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) (st : TabuState X M)
    {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    f (tabuLoop Feas f applyMove T moves k₂ st).best ≤
      f (tabuLoop Feas f applyMove T moves k₁ st).best := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  rw [tabuLoop_add]
  exact tabuLoop_best_le Feas f applyMove T moves d _

/-- Every move's tenure stays bounded by `T` along `tabuLoop` when bounded initially. -/
theorem tabuLoop_tenure_le (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) {T : ℕ} (moves : List M) :
    ∀ (n : ℕ) {st : TabuState X M}, (∀ k, st.tenure k ≤ T) →
      ∀ k, (tabuLoop Feas f applyMove T moves n st).tenure k ≤ T
  | 0, _, hTen, k => hTen k
  | n + 1, _, hTen, k =>
    tabuLoop_tenure_le Feas f applyMove moves n
      (tabuStep_tenure_le Feas f applyMove moves hTen) k

/-- `tabuRun` preserves feasibility of the initial solution `x₀`. -/
theorem tabuRun_preserves {Feas : X → Prop} [LinearOrder α] {f : X → α} [DecidableEq M]
    {applyMove : M → X → X} {T : ℕ} {moves : List M} {n : ℕ} {x₀ : X}
    (hx₀ : Feas x₀) : Feas (tabuRun Feas f applyMove T moves n x₀) :=
  (tabuLoop_preserves Feas f applyMove T moves n ⟨hx₀, hx₀, le_rfl⟩).2.1

/-- `tabuRun` returns a solution whose objective is at most the initial objective `f x₀`. -/
theorem tabuRun_best_le_init (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) (n : ℕ) (x₀ : X) :
    f (tabuRun Feas f applyMove T moves n x₀) ≤ f x₀ :=
  tabuLoop_best_le Feas f applyMove T moves n (TabuState.init x₀)

/-- `tabuRun` is antitone in the iteration budget `n`: running longer never worsens the best
objective found. -/
theorem tabuRun_best_antitone (Feas : X → Prop) [LinearOrder α] (f : X → α) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) (x₀ : X) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    f (tabuRun Feas f applyMove T moves k₂ x₀) ≤
      f (tabuRun Feas f applyMove T moves k₁ x₀) :=
  tabuLoop_best_antitone Feas f applyMove T moves (TabuState.init x₀) hk

/-- Dual-bound sandwich inequality for `tabuRun`: for any lower bound `lb` valid on all feasible
states and any feasible starting state `x₀`, the objective of `tabuRun` lies in `[lb, f x₀]`. -/
theorem tabuRun_sandwich {Feas : X → Prop} [LinearOrder α] {f : X → α} [DecidableEq M]
    {applyMove : M → X → X} {T : ℕ} {moves : List M} {n : ℕ} {x₀ : X} {lb : α}
    (hLb : ∀ y, Feas y → lb ≤ f y) (hx₀ : Feas x₀) :
    lb ≤ f (tabuRun Feas f applyMove T moves n x₀) ∧
      f (tabuRun Feas f applyMove T moves n x₀) ≤ f x₀ :=
  ⟨hLb _ (tabuRun_preserves hx₀), tabuRun_best_le_init Feas f applyMove T moves n x₀⟩

/-- For a real-valued objective with positive lower bound `lb`, `tabuRun` never increases the
relative optimality gap `optimalityGap`. -/
theorem optimalityGap_tabuRun_le (Feas : X → Prop) (f : X → ℝ) [DecidableEq M]
    (applyMove : M → X → X) (T : ℕ) (moves : List M) (n : ℕ) (x₀ : X) {lb : ℝ}
    (hlb : 0 < lb) :
    optimalityGap (f (tabuRun Feas f applyMove T moves n x₀)) lb ≤ optimalityGap (f x₀) lb :=
  optimalityGap_mono_left hlb (tabuRun_best_le_init Feas f applyMove T moves n x₀)

end Invariants

/-! ### Non-vacuity, strict local-minimum escape, and aspiration witnesses on `Fin 3` -/

section Witnesses

/-- Objective function on `Fin 3` with values `0 ↦ 2`, `1 ↦ 3`, `2 ↦ 1`. -/
def vnsWitnessObj : Fin 3 → ℕ
  | ⟨0, _⟩ => 2
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 1

private lemma vnsWitnessObj_two : vnsWitnessObj 2 = 1 := rfl

private lemma vnsWitnessObj_min_le : ∀ y : Fin 3, vnsWitnessObj 2 ≤ vnsWitnessObj y := by
  decide

private lemma selectBestAdmissible_pair_fst {X M α : Type*} {Feas : X → Prop} [LinearOrder α]
    {f : X → α} {applyMove : M → X → X} {st : TabuState X M} {m₀ m₁ : M}
    (h₀ : IsAdmissibleMove Feas f applyMove st m₀)
    (hle : f (applyMove m₀ st.current) ≤ f (applyMove m₁ st.current)) :
    selectBestAdmissible Feas f applyMove st [m₀, m₁] = some m₀ :=
  selectBestAdmissible_eq_some_iff.mpr
    ⟨[], [m₁], rfl, h₀, fun _ hy ↦ by simp at hy, fun y hy _ ↦ by
      have hy1 : y = m₁ := by simpa using hy
      exact hy1 ▸ hle⟩

private lemma selectBestAdmissible_pair_snd {X M α : Type*} {Feas : X → Prop} [LinearOrder α]
    {f : X → α} {applyMove : M → X → X} {st : TabuState X M} {m₀ m₁ : M}
    (h₀ : ¬ IsAdmissibleMove Feas f applyMove st m₀)
    (h₁ : IsAdmissibleMove Feas f applyMove st m₁) :
    selectBestAdmissible Feas f applyMove st [m₀, m₁] = some m₁ :=
  selectBestAdmissible_eq_some_iff.mpr
    ⟨[m₀], [], rfl, h₁, fun y hy hyAdm ↦ by
      have hy0 : y = m₀ := by simpa using hy
      exact absurd (hy0 ▸ hyAdm) h₀, fun _ hy ↦ by simp at hy⟩

/-- Two-move operator family on `Fin 3`: from `0` every move goes to `1`, from `1` move `0` returns
to `0` and move `1` reaches `2`, and from `2` move `0` fixes `2` while move `1` goes to `1`. -/
def tabuWitnessApply : Fin 2 → Fin 3 → Fin 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 0
  | ⟨0, _⟩, ⟨2, _⟩ => 2
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 2
  | ⟨1, _⟩, ⟨2, _⟩ => 1

/-- State `0` is a strict local minimum for every move in `tabuWitnessApply` under
`vnsWitnessObj` (`0 ↦ 2, 1 ↦ 3, 2 ↦ 1`). -/
theorem isLocalMinimum_tabuWitness_zero :
    IsLocalMinimum vnsWitnessObj tabuWitnessApply 0 := by
  rw [isLocalMinimum_iff]
  decide

/-- Pure strict-improvement descent (`vndLoop`) over `tabuWitnessApply` stays permanently stuck at
the strict local minimum `0` for any fuel budget `n`. -/
theorem vndLoop_tabuWitness_zero (n : ℕ) :
    (vndLoop vnsWitnessObj tabuWitnessApply n 0).2 = 0 := by
  have hFalse : (vndSweep vnsWitnessObj tabuWitnessApply 0).1 = false :=
    vndSweep_fst_eq_false_iff_isLocalMinimum.mpr isLocalMinimum_tabuWitness_zero
  have hSnd : (vndSweep vnsWitnessObj tabuWitnessApply 0).2 = 0 :=
    vndSweep_snd_eq_of_fst_eq_false hFalse
  cases n with
  | zero => simp
  | succ k =>
    rw [vndLoop_succ]
    dsimp only
    rw [hFalse]
    simp [hSnd]

private lemma tabuWitness_step_zero :
    let st₁ := tabuStep (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuWitnessApply 1 [0, 1]
      (TabuState.init 0)
    st₁.current = 1 ∧ st₁.best = 0 ∧ st₁.tenure 0 = 1 ∧ st₁.tenure 1 = 0 := by
  have hSel : selectBestAdmissible (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuWitnessApply
      (TabuState.init 0) [0, 1] = some 0 :=
    selectBestAdmissible_pair_fst (by simp) (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [tabuStep_some_current hSel]; rfl
  · rw [tabuStep_some_best_of_le hSel (by decide)]; rfl
  · rw [tabuStep_some_tenure hSel, updateTenure_self]
  · rw [tabuStep_some_tenure hSel, updateTenure_ne _ _ (by decide)]; simp

private lemma tabuWitness_step_one :
    let st₁ := tabuStep (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuWitnessApply 1 [0, 1]
      (TabuState.init 0)
    let st₂ := tabuStep (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuWitnessApply 1 [0, 1] st₁
    st₂.current = 2 ∧ st₂.best = 2 := by
  obtain ⟨hCur1, hBest1, hTen0, hTen1⟩ := tabuWitness_step_zero
  set st₁ := tabuStep (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuWitnessApply 1 [0, 1]
    (TabuState.init 0)
  have hNotAdm0 :
      ¬ IsAdmissibleMove (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuWitnessApply st₁ 0 := by
    rw [isAdmissibleMove_iff, hCur1, hBest1, hTen0]
    decide
  have hSel : selectBestAdmissible (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuWitnessApply
      st₁ [0, 1] = some 1 :=
    selectBestAdmissible_pair_snd hNotAdm0 ⟨trivial, Or.inl hTen1⟩
  have hCur2 : tabuWitnessApply 1 st₁.current = 2 := by rw [hCur1]; rfl
  have hLt : vnsWitnessObj (tabuWitnessApply 1 st₁.current) < vnsWitnessObj st₁.best := by
    rw [hCur2, hBest1]; decide
  exact ⟨by rw [tabuStep_some_current hSel, hCur2],
    by rw [tabuStep_some_best_of_lt hSel hLt, hCur2]⟩

/-- With tabu tenure `T = 1` and move list `[0, 1]`, two steps of Tabu Search from `0` reach the
global minimum `2`. -/
theorem tabuRun_tabuWitness_two :
    tabuRun (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuWitnessApply 1 [0, 1] 2 0 = 2 := by
  rw [tabuRun_def, tabuLoop_succ, tabuLoop_succ, tabuLoop_zero]
  exact tabuWitness_step_one.2

/-- For every step budget `n ≥ 2`, `tabuRun` on `tabuWitnessApply` outputs the unique global
minimum `2`. -/
theorem tabuRun_tabuWitness_ge_two {n : ℕ} (hn : 2 ≤ n) :
    tabuRun (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuWitnessApply 1 [0, 1] n 0 = 2 := by
  have hle : vnsWitnessObj (tabuRun (fun _ : Fin 3 ↦ True) vnsWitnessObj
      tabuWitnessApply 1 [0, 1] n 0) ≤ 1 := by
    have hAnt := tabuLoop_best_antitone (fun _ : Fin 3 ↦ True) vnsWitnessObj
      tabuWitnessApply 1 [0, 1] (TabuState.init 0) hn
    rw [← tabuRun_def, ← tabuRun_def, tabuRun_tabuWitness_two, vnsWitnessObj_two] at hAnt
    exact hAnt
  have hEq : ∀ y : Fin 3, vnsWitnessObj y ≤ 1 → y = 2 := by decide
  exact hEq _ hle

/-- Explicit local-minimum escape witness on `Fin 3`: `0` is a strict local minimum for every move
in `tabuWitnessApply`, pure strict-improvement descent (`vndLoop`) stays stuck at `0` for all `n`,
yet `tabuRun` with `T = 1` worsens `0 → 1` at step `1`, blocks `1 → 0` via tabu tenure, and reaches
the global minimizer `2` in `2` steps. -/
theorem exists_tabuRun_escapes_strict_localMin :
    ∃ (f : Fin 3 → ℕ) (applyMove : Fin 2 → Fin 3 → Fin 3) (x₀ : Fin 3),
      (∀ m : Fin 2, f x₀ < f (applyMove m x₀)) ∧
      (∀ n : ℕ, (vndLoop f applyMove n x₀).2 = x₀) ∧
      (let st₁ := tabuStep (fun _ : Fin 3 ↦ True) f applyMove 1 [0, 1] (TabuState.init x₀)
       f x₀ < f st₁.current ∧ IsTabuMove st₁.tenure 0 ∧
         ¬ IsAdmissibleMove (fun _ : Fin 3 ↦ True) f applyMove st₁ 0) ∧
      tabuRun (fun _ : Fin 3 ↦ True) f applyMove 1 [0, 1] 2 x₀ = 2 ∧
      IsMinOn f Set.univ (tabuRun (fun _ : Fin 3 ↦ True) f applyMove 1 [0, 1] 2 x₀) ∧
      f (tabuRun (fun _ : Fin 3 ↦ True) f applyMove 1 [0, 1] 2 x₀) < f x₀ := by
  refine ⟨vnsWitnessObj, tabuWitnessApply, 0, by decide, vndLoop_tabuWitness_zero, ?_,
    tabuRun_tabuWitness_two, ?_, ?_⟩
  · obtain ⟨hCur1, hBest1, hTen0, _⟩ := tabuWitness_step_zero
    set st₁ := tabuStep (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuWitnessApply 1 [0, 1]
      (TabuState.init 0)
    refine ⟨?_, ?_, ?_⟩
    · rw [hCur1]; decide
    · rw [isTabuMove_iff, hTen0]; decide
    · rw [isAdmissibleMove_iff, hCur1, hBest1, hTen0]; decide
  · rw [tabuRun_tabuWitness_two]
    exact fun y _ ↦ vnsWitnessObj_min_le y
  · rw [tabuRun_tabuWitness_two]; decide

/-- Two-move operator family on `Fin 3` exhibiting aspiration: move `0` is the cyclic shift
`0 → 1 → 2 → 0`, while move `1` swaps `0 ↔ 1` and fixes `2`. -/
def tabuAspirationApply : Fin 2 → Fin 3 → Fin 3
  | ⟨0, _⟩, ⟨0, _⟩ => 1
  | ⟨0, _⟩, ⟨1, _⟩ => 2
  | ⟨0, _⟩, ⟨2, _⟩ => 0
  | ⟨1, _⟩, ⟨0, _⟩ => 1
  | ⟨1, _⟩, ⟨1, _⟩ => 0
  | ⟨1, _⟩, ⟨2, _⟩ => 2

/-- Aspiration-criterion trigger witness on `Fin 3`: starting from `TabuState.init 0` with tenure
`T = 2`, step `1` moves `0 → 1` via move `0` (setting its tenure to `2`), and at step `2` move `0`
is tabu yet overrides a competing non-tabu move `1` via aspiration (`f 2 = 1 < 2 = f best`) to
attain the global minimum `2`. -/
theorem exists_tabuSearch_aspiration_trigger :
    ∃ (f : Fin 3 → ℕ) (applyMove : Fin 2 → Fin 3 → Fin 3) (st : TabuState (Fin 3) (Fin 2))
      (m : Fin 2),
      st = tabuStep (fun _ : Fin 3 ↦ True) f applyMove 2 [0, 1] (TabuState.init 0) ∧
      IsTabuMove st.tenure m ∧
      f (applyMove m st.current) < f st.best ∧
      IsAdmissibleMove (fun _ : Fin 3 ↦ True) f applyMove st m ∧
      selectBestAdmissible (fun _ : Fin 3 ↦ True) f applyMove st [0, 1] = some m ∧
      (tabuStep (fun _ : Fin 3 ↦ True) f applyMove 2 [0, 1] st).best = applyMove m st.current ∧
      f (tabuStep (fun _ : Fin 3 ↦ True) f applyMove 2 [0, 1] st).best < f st.best := by
  set st₁ := tabuStep (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuAspirationApply 2 [0, 1]
    (TabuState.init 0)
  have hSel0 : selectBestAdmissible (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuAspirationApply
      (TabuState.init 0) [0, 1] = some 0 :=
    selectBestAdmissible_pair_fst (by simp) (by decide)
  have hCur1 : st₁.current = 1 := by rw [tabuStep_some_current hSel0]; rfl
  have hBest1 : st₁.best = 0 := by
    rw [tabuStep_some_best_of_le hSel0 (by decide)]; rfl
  have hTen0 : st₁.tenure 0 = 2 := by
    rw [tabuStep_some_tenure hSel0, updateTenure_self]
  have hTabu0 : IsTabuMove st₁.tenure 0 := by rw [isTabuMove_iff, hTen0]; decide
  have hAsp0 : vnsWitnessObj (tabuAspirationApply 0 st₁.current) < vnsWitnessObj st₁.best := by
    rw [hCur1, hBest1]; decide
  have hAdm0 : IsAdmissibleMove (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuAspirationApply st₁ 0 :=
    isAdmissibleMove_of_aspiration trivial hAsp0
  have hSel1 : selectBestAdmissible (fun _ : Fin 3 ↦ True) vnsWitnessObj tabuAspirationApply
      st₁ [0, 1] = some 0 :=
    selectBestAdmissible_pair_fst hAdm0 (by rw [hCur1]; decide)
  have hAspStep := tabuStep_aspiration_improves_best (Feas := fun _ : Fin 3 ↦ True)
    (f := vnsWitnessObj) (applyMove := tabuAspirationApply) (T := 2) (moves := [0, 1]) hSel1 hTabu0
  exact ⟨vnsWitnessObj, tabuAspirationApply, st₁, 0, rfl, hTabu0, hAsp0, hAdm0, hSel1,
    hAspStep.2⟩

end Witnesses

end Optimization
