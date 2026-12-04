module

public import PaperLib.Computability.TMComputable.TwoWayTM
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Two-Way Busy Beaver Functions and the Marxen--Buntrock 5-State Champion

This module defines the Busy Beaver halting-time (shift) and ones-count functions on classical
deterministic two-way infinite-tape binary Turing machines (`Turing.TwoWayBinaryTM n`),
establishes their structural properties and small-state values, proves unconditionally under
standard Lean axioms that the Marxen--Buntrock $5$-state champion machine halts in
$47{,}176{,}870$ steps with $4{,}098$ ones on the blank tape, and formulates the corresponding
$5$-state Busy Beaver upper-bound open conjecture under standard Lean axioms.

## Main declarations

- `Turing.twoWayBusyBeaverShift`, `Turing.twoWayBusyBeaverSigma`: two-way Busy Beaver shift
  ($S_{\leftrightarrow}(n)$) and ones-count ($\Sigma_{\leftrightarrow}(n)$) functions over
  `Turing.TwoWayBinaryTM n`.
- `Turing.twoWayBusyBeaverShift_eq_sup_haltsOnBlank`,
  `Turing.twoWayBusyBeaverSigma_eq_sup_haltsOnBlank`, `Turing.twoWayBusyBeaverShift_le_iff`,
  `Turing.twoWayBusyBeaverSigma_le_iff`, `Turing.exists_time_eq_twoWayBusyBeaverShift`,
  `Turing.exists_score_eq_twoWayBusyBeaverSigma`: halting-restricted suprema, upper-bound
  characterizations, and attainment.
- `Turing.twoWayBusyBeaverSigma_le_twoWayBusyBeaverShift`, `Turing.twoWayBusyBeaverShift_mono`,
  `Turing.twoWayBusyBeaverSigma_mono`, `Turing.twoWayBusyBeaverShift_zero`,
  `Turing.twoWayBusyBeaverSigma_zero`, `Turing.twoWayBusyBeaverShift_one`,
  `Turing.twoWayBusyBeaverSigma_one`: score-to-shift comparison, monotonicity, and exact values at
  $n = 0$ and $n = 1$.
- `Turing.marxenBuntrockTM`, `Turing.marxenBuntrockTM_haltsInStepsOnBlank`,
  `Turing.marxenBuntrockTM_haltsOnBlank`, `Turing.marxenBuntrockTM_time`,
  `Turing.marxenBuntrockTM_score`, `Turing.le_twoWayBusyBeaverShift_five`,
  `Turing.le_twoWayBusyBeaverSigma_five`: the Marxen--Buntrock $5$-state machine achieving
  $\tau = 47{,}176{,}870$ and $\sigma = 4{,}098$ under standard Lean axioms.
- `Turing.TwoWayBusyBeaverFiveUpperBoundConjecture`,
  `Turing.twoWayBusyBeaverShift_five_eq_of_upperBoundConjecture`,
  `Turing.twoWayBusyBeaverFiveUpperBoundConjecture_iff_shift_eq`: canonical $5$-state two-way
  Busy Beaver upper-bound open conjecture (Aaronson 2020; unrefereed 2024 online `Coq-BB5`
  formalization), its unconditional equivalence to $S_{\leftrightarrow}(5) = 47{,}176{,}870$,
  and the conditional evaluation theorem.
-/

public section

namespace Turing

section TwoWayBusyBeaverFunctions

/-- Two-way Busy Beaver shift (halting-time) function
$S_{\leftrightarrow}(n) := \max_{M \in \mathcal{M}^{\leftrightarrow}_n} \tau(M)$ over the nonempty
finite type `TwoWayBinaryTM n`. -/
noncomputable def twoWayBusyBeaverShift (n : ℕ) : ℕ :=
  (Finset.univ : Finset (TwoWayBinaryTM n)).sup TwoWayBinaryTM.time

/-- Definitional equality for `twoWayBusyBeaverShift`. -/
lemma twoWayBusyBeaverShift_def (n : ℕ) :
    twoWayBusyBeaverShift n =
      (Finset.univ : Finset (TwoWayBinaryTM n)).sup TwoWayBinaryTM.time := (rfl)

/-- Two-way Busy Beaver ones-count function
$\Sigma_{\leftrightarrow}(n) := \max_{M \in \mathcal{M}^{\leftrightarrow}_n} \sigma(M)$ over the
nonempty finite type `TwoWayBinaryTM n`. -/
noncomputable def twoWayBusyBeaverSigma (n : ℕ) : ℕ :=
  (Finset.univ : Finset (TwoWayBinaryTM n)).sup TwoWayBinaryTM.score

/-- Definitional equality for `twoWayBusyBeaverSigma`. -/
lemma twoWayBusyBeaverSigma_def (n : ℕ) :
    twoWayBusyBeaverSigma n =
      (Finset.univ : Finset (TwoWayBinaryTM n)).sup TwoWayBinaryTM.score := (rfl)

/-- `twoWayBusyBeaverShift n` coincides with the supremum of `TwoWayBinaryTM.time` restricted to
machines that halt on the blank tape. -/
theorem twoWayBusyBeaverShift_eq_sup_haltsOnBlank (n : ℕ) :
    twoWayBusyBeaverShift n =
      (by
        classical
        exact ({M ∈ (Finset.univ : Finset (TwoWayBinaryTM n)) | M.HaltsOnBlank}).sup
          TwoWayBinaryTM.time) := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun M hM ↦ ?_
    by_cases h : M.HaltsOnBlank
    · exact Finset.le_sup (Finset.mem_filter.mpr ⟨hM, h⟩)
    · rw [M.time_of_not_haltsOnBlank h]
      exact Nat.zero_le _
  · exact Finset.sup_mono (Finset.filter_subset _ _)

/-- `twoWayBusyBeaverSigma n` coincides with the supremum of `TwoWayBinaryTM.score` restricted to
machines that halt on the blank tape. -/
theorem twoWayBusyBeaverSigma_eq_sup_haltsOnBlank (n : ℕ) :
    twoWayBusyBeaverSigma n =
      (by
        classical
        exact ({M ∈ (Finset.univ : Finset (TwoWayBinaryTM n)) | M.HaltsOnBlank}).sup
          TwoWayBinaryTM.score) := by
  classical
  apply le_antisymm
  · refine Finset.sup_le fun M hM ↦ ?_
    by_cases h : M.HaltsOnBlank
    · exact Finset.le_sup (Finset.mem_filter.mpr ⟨hM, h⟩)
    · rw [M.score_of_not_haltsOnBlank h]
      exact Nat.zero_le _
  · exact Finset.sup_mono (Finset.filter_subset _ _)

/-- Every $n$-work-state two-way binary Turing machine has blank halting time bounded above by
`twoWayBusyBeaverShift n`. -/
theorem time_le_twoWayBusyBeaverShift {n : ℕ} (M : TwoWayBinaryTM n) :
    M.time ≤ twoWayBusyBeaverShift n :=
  Finset.le_sup (Finset.mem_univ M)

/-- Every $n$-work-state two-way binary Turing machine has blank ones-count score bounded above by
`twoWayBusyBeaverSigma n`. -/
theorem score_le_twoWayBusyBeaverSigma {n : ℕ} (M : TwoWayBinaryTM n) :
    M.score ≤ twoWayBusyBeaverSigma n :=
  Finset.le_sup (Finset.mem_univ M)

/-- `twoWayBusyBeaverShift n` is bounded above by $B$ if and only if every blank-halting $n$-state
two-way machine halts in at most $B$ steps. -/
theorem twoWayBusyBeaverShift_le_iff {n B : ℕ} :
    twoWayBusyBeaverShift n ≤ B ↔ ∀ M : TwoWayBinaryTM n, M.HaltsOnBlank → M.time ≤ B := by
  constructor
  · exact fun hle M _ ↦ (time_le_twoWayBusyBeaverShift M).trans hle
  · refine fun hB ↦ Finset.sup_le fun M _ ↦ ?_
    by_cases h : M.HaltsOnBlank
    · exact hB M h
    · rw [M.time_of_not_haltsOnBlank h]
      exact Nat.zero_le B

/-- `twoWayBusyBeaverSigma n` is bounded above by $B$ if and only if every blank-halting $n$-state
two-way machine leaves at most $B$ ones upon halting. -/
theorem twoWayBusyBeaverSigma_le_iff {n B : ℕ} :
    twoWayBusyBeaverSigma n ≤ B ↔ ∀ M : TwoWayBinaryTM n, M.HaltsOnBlank → M.score ≤ B := by
  constructor
  · exact fun hle M _ ↦ (score_le_twoWayBusyBeaverSigma M).trans hle
  · refine fun hB ↦ Finset.sup_le fun M _ ↦ ?_
    by_cases h : M.HaltsOnBlank
    · exact hB M h
    · rw [M.score_of_not_haltsOnBlank h]
      exact Nat.zero_le B

/-- For every $n \in \mathbb{N}$, some $n$-state two-way machine attains
`twoWayBusyBeaverShift n`. -/
theorem exists_time_eq_twoWayBusyBeaverShift (n : ℕ) :
    ∃ M : TwoWayBinaryTM n, M.time = twoWayBusyBeaverShift n := by
  obtain ⟨M, -, hM⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty TwoWayBinaryTM.time
  exact ⟨M, hM.symm⟩

/-- For every $n \in \mathbb{N}$, some $n$-state two-way machine attains
`twoWayBusyBeaverSigma n`. -/
theorem exists_score_eq_twoWayBusyBeaverSigma (n : ℕ) :
    ∃ M : TwoWayBinaryTM n, M.score = twoWayBusyBeaverSigma n := by
  obtain ⟨M, -, hM⟩ :=
    Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty TwoWayBinaryTM.score
  exact ⟨M, hM.symm⟩

/-- For every $n \in \mathbb{N}$, $\Sigma_{\leftrightarrow}(n) \le S_{\leftrightarrow}(n)$. -/
theorem twoWayBusyBeaverSigma_le_twoWayBusyBeaverShift (n : ℕ) :
    twoWayBusyBeaverSigma n ≤ twoWayBusyBeaverShift n :=
  Finset.sup_mono_fun fun M _ ↦ M.score_le_time

/-- At $0$ working states, the two-way Busy Beaver shift value $S_{\leftrightarrow}(0)$ is $0$. -/
@[simp, grind =]
theorem twoWayBusyBeaverShift_zero : twoWayBusyBeaverShift 0 = 0 :=
  Nat.eq_zero_of_le_zero <| Finset.sup_le fun M _ ↦ by
    rw [eq_haltZeroTwoWayTM M, haltZeroTwoWayTM_time]

/-- At $0$ working states, the two-way Busy Beaver ones-count value $\Sigma_{\leftrightarrow}(0)$
is $0$. -/
@[simp, grind =]
theorem twoWayBusyBeaverSigma_zero : twoWayBusyBeaverSigma 0 = 0 :=
  Nat.eq_zero_of_le_zero <|
    (twoWayBusyBeaverSigma_le_twoWayBusyBeaverShift 0).trans_eq twoWayBusyBeaverShift_zero

/-- The two-way Busy Beaver shift function $S_{\leftrightarrow}$ is monotone. -/
theorem twoWayBusyBeaverShift_mono : Monotone twoWayBusyBeaverShift := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact Finset.sup_le fun M _ ↦
      (M.time_castLE hm hmn).symm.trans_le (time_le_twoWayBusyBeaverShift (M.castLE hmn))

/-- The two-way Busy Beaver ones-count function $\Sigma_{\leftrightarrow}$ is monotone. -/
theorem twoWayBusyBeaverSigma_mono : Monotone twoWayBusyBeaverSigma := by
  intro m n hmn
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  · exact Finset.sup_le fun M _ ↦
      (M.score_castLE hm hmn).symm.trans_le (score_le_twoWayBusyBeaverSigma (M.castLE hmn))

private lemma default_tape_nth (j : ℤ) : (default : Turing.Tape Bool).nth j = false := by
  cases j with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n =>
      change (Turing.ListBlank.mk ([] : List Bool)).nth n = false
      simp [Turing.ListBlank.nth_mk]
  | negSucc n =>
    change (Turing.ListBlank.mk ([] : List Bool)).nth n = false
    simp [Turing.ListBlank.nth_mk]

private lemma evalSteps_one_state_left (M : TwoWayBinaryTM 1) (b' : Bool)
    (htr : M.trans ⟨0, Nat.zero_lt_one⟩ false = (some ⟨0, Nat.zero_lt_one⟩, b', .left)) (k : ℕ) :
    (M.evalSteps k).state = some ⟨0, Nat.zero_lt_one⟩ ∧
      ∀ i : ℤ, i ≤ 0 → (M.evalSteps k).tape.nth i = false := by
  induction k with
  | zero =>
    simp [default_tape_nth]
  | succ k ih =>
    rcases hcfg : M.evalSteps k with ⟨st, T⟩
    have hst : st = some ⟨0, Nat.zero_lt_one⟩ := by simpa [hcfg] using ih.1
    subst hst
    have hhead : T.head = false := by
      have h0 := ih.2 0 le_rfl
      simpa [hcfg] using h0
    have hnext : M.evalSteps (k + 1) = ⟨some ⟨0, Nat.zero_lt_one⟩, (T.write b').move .left⟩ := by
      rw [TwoWayBinaryTM.evalSteps_succ, hcfg, TwoWayBinaryTM.step_some, hhead, htr]
    rw [hnext]
    refine ⟨rfl, fun i hi ↦ ?_⟩
    rw [Turing.Tape.move_left_nth, Turing.Tape.write_nth]
    have hne : i - 1 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    simpa [hcfg] using ih.2 (i - 1) (by omega)

private lemma evalSteps_one_state_right (M : TwoWayBinaryTM 1) (b' : Bool)
    (htr : M.trans ⟨0, Nat.zero_lt_one⟩ false = (some ⟨0, Nat.zero_lt_one⟩, b', .right)) (k : ℕ) :
    (M.evalSteps k).state = some ⟨0, Nat.zero_lt_one⟩ ∧
      ∀ i : ℤ, 0 ≤ i → (M.evalSteps k).tape.nth i = false := by
  induction k with
  | zero =>
    simp [default_tape_nth]
  | succ k ih =>
    rcases hcfg : M.evalSteps k with ⟨st, T⟩
    have hst : st = some ⟨0, Nat.zero_lt_one⟩ := by simpa [hcfg] using ih.1
    subst hst
    have hhead : T.head = false := by
      have h0 := ih.2 0 le_rfl
      simpa [hcfg] using h0
    have hnext : M.evalSteps (k + 1) = ⟨some ⟨0, Nat.zero_lt_one⟩, (T.write b').move .right⟩ := by
      rw [TwoWayBinaryTM.evalSteps_succ, hcfg, TwoWayBinaryTM.step_some, hhead, htr]
    rw [hnext]
    refine ⟨rfl, fun i hi ↦ ?_⟩
    rw [Turing.Tape.move_right_nth, Turing.Tape.write_nth]
    have hne : i + 1 ≠ 0 := by omega
    rw [ite_eq_right_iff.mpr fun h ↦ (hne h).elim]
    simpa [hcfg] using ih.2 (i + 1) (by omega)

private lemma time_le_one_of_one_state (M : TwoWayBinaryTM 1) : M.time ≤ 1 := by
  rcases htr : M.trans 0 false with ⟨q', b', d⟩
  cases q' with
  | none =>
    apply M.time_le_of_haltsInStepsOnBlank
    rw [TwoWayBinaryTM.haltsInStepsOnBlank_iff, TwoWayBinaryTM.evalSteps_succ M 0,
      TwoWayBinaryTM.evalSteps_zero, TwoWayBinaryTM.initConfig_def]
    simp [TwoWayBinaryTM.step_some, show (default : Turing.Tape Bool).head = false from rfl, htr]
  | some q₁ =>
    have hq₁ : q₁ = 0 := Subsingleton.elim q₁ 0
    subst hq₁
    have hnot : ¬ M.HaltsOnBlank := by
      rw [TwoWayBinaryTM.haltsOnBlank_iff]
      rintro ⟨k, hk⟩
      rw [TwoWayBinaryTM.haltsInStepsOnBlank_iff] at hk
      cases d with
      | left =>
        rw [(evalSteps_one_state_left M b' htr k).1] at hk
        nomatch hk
      | right =>
        rw [(evalSteps_one_state_right M b' htr k).1] at hk
        nomatch hk
    rw [M.time_of_not_haltsOnBlank hnot]
    exact Nat.zero_le 1

/-- At $1$ working state, the two-way Busy Beaver shift value $S_{\leftrightarrow}(1)$ is $1$. -/
@[simp, grind =]
theorem twoWayBusyBeaverShift_one : twoWayBusyBeaverShift 1 = 1 := by
  apply le_antisymm
  · exact Finset.sup_le fun M _ ↦ time_le_one_of_one_state M
  · simpa using time_le_twoWayBusyBeaverShift writeOneHaltTwoWayTM

/-- At $1$ working state, the two-way Busy Beaver ones-count value $\Sigma_{\leftrightarrow}(1)$
is $1$. -/
@[simp, grind =]
theorem twoWayBusyBeaverSigma_one : twoWayBusyBeaverSigma 1 = 1 := by
  apply le_antisymm
  · exact (twoWayBusyBeaverSigma_le_twoWayBusyBeaverShift 1).trans_eq twoWayBusyBeaverShift_one
  · simpa using score_le_twoWayBusyBeaverSigma writeOneHaltTwoWayTM

end TwoWayBusyBeaverFunctions

section MarxenBuntrock

/-- The Marxen--Buntrock $5$-work-state two-way binary Turing machine
(`1RB1LC_1RC1RB_1RD0LE_1LA1LD_1RZ0LA`, Marxen and Buntrock, *Bulletin of the EATCS* 40 (1990),
247--251), which halts on the blank tape in $47{,}176{,}870$ steps leaving $4{,}098$ ones. -/
def marxenBuntrockTM : TwoWayBinaryTM 5 where
  trans i b :=
    match i.1, b with
    | 0, false => (some 1, true, .right)
    | 0, true => (some 2, true, .left)
    | 1, false => (some 2, true, .right)
    | 1, true => (some 1, true, .right)
    | 2, false => (some 3, true, .right)
    | 2, true => (some 4, false, .left)
    | 3, false => (some 0, true, .left)
    | 3, true => (some 3, true, .left)
    | _, false => (none, true, .right)
    | _, true => (some 0, false, .left)

/-- Definitional equality for `marxenBuntrockTM`. -/
lemma marxenBuntrockTM_def :
    marxenBuntrockTM =
      { trans := fun i b ↦
          match i.1, b with
          | 0, false => (some 1, true, .right)
          | 0, true => (some 2, true, .left)
          | 1, false => (some 2, true, .right)
          | 1, true => (some 1, true, .right)
          | 2, false => (some 3, true, .right)
          | 2, true => (some 4, false, .left)
          | 3, false => (some 0, true, .left)
          | 3, true => (some 3, true, .left)
          | _, false => (none, true, .right)
          | _, true => (some 0, false, .left) } := (rfl)

/-- Transition evaluation of `marxenBuntrockTM`. -/
@[simp]
lemma marxenBuntrockTM_trans (i : Fin 5) (b : Bool) :
    marxenBuntrockTM.trans i b =
      match i.1, b with
      | 0, false => (some 1, true, .right)
      | 0, true => (some 2, true, .left)
      | 1, false => (some 2, true, .right)
      | 1, true => (some 1, true, .right)
      | 2, false => (some 3, true, .right)
      | 2, true => (some 4, false, .left)
      | 3, false => (some 0, true, .left)
      | 3, true => (some 3, true, .left)
      | _, false => (none, true, .right)
      | _, true => (some 0, false, .left) := (rfl)

private def mkCfg (q : Option (Fin 5)) (h : Bool) (L R : List Bool) : TwoWayTMConfig (Fin 5) :=
  ⟨q, ⟨h, Turing.ListBlank.mk L, Turing.ListBlank.mk R⟩⟩

private def mbConfig (n : ℕ) : TwoWayTMConfig (Fin 5) :=
  mkCfg (some 0) false [] (List.replicate n true)

private def mbBlocks : ℕ → List Bool
  | 0 => [true]
  | k + 1 => false :: false :: true :: mbBlocks k

@[simp]
private lemma step_mkCfg (i : Fin 5) (h : Bool) (L R : List Bool) :
    marxenBuntrockTM.step (mkCfg (some i) h L R) =
      let res := marxenBuntrockTM.trans i h
      match res.2.2 with
      | .left => mkCfg res.1 L.headI L.tail (res.2.1 :: R)
      | .right => mkCfg res.1 R.headI (res.2.1 :: L) R.tail := by
  dsimp only [mkCfg]
  rw [TwoWayBinaryTM.step_some]
  dsimp only
  rcases marxenBuntrockTM.trans i h with ⟨q', b', d⟩
  cases d <;> rfl

private lemma replicate_append_cons_true (k : ℕ) (R : List Bool) :
    List.replicate k true ++ true :: R = List.replicate (k + 1) true ++ R := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma step_iterate_append {c₁ c₂ c₃ : TwoWayTMConfig (Fin 5)} {a b : ℕ}
    (h₁ : (marxenBuntrockTM.step^[a]) c₁ = c₂)
    (h₂ : (marxenBuntrockTM.step^[b]) c₂ = c₃) :
    (marxenBuntrockTM.step^[a + b]) c₁ = c₃ := by
  rw [add_comm, Function.iterate_add_apply, h₁, h₂]

private lemma scanRightB_nil (k j : ℕ) :
    (marxenBuntrockTM.step^[k + 1])
        (mkCfg (some 1) true (List.replicate j true) (List.replicate k true)) =
      mkCfg (some 1) false (List.replicate (j + k + 1) true) [] := by
  induction k generalizing j with
  | zero => simp [List.replicate_succ]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep : marxenBuntrockTM.step
        (mkCfg (some 1) true (List.replicate j true) (List.replicate (k + 1) true)) =
        mkCfg (some 1) true (List.replicate (j + 1) true) (List.replicate k true) := by
      simp [List.replicate_succ]
    rw [hstep, ih (j + 1), show j + 1 + k + 1 = j + (k + 1) + 1 by omega]

private lemma scanRightB_false (k j : ℕ) (R : List Bool) :
    (marxenBuntrockTM.step^[k + 1])
        (mkCfg (some 1) true (List.replicate j true) (List.replicate k true ++ false :: R)) =
      mkCfg (some 1) false (List.replicate (j + k + 1) true) R := by
  induction k generalizing j with
  | zero => simp [List.replicate_succ]
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep : marxenBuntrockTM.step
        (mkCfg (some 1) true (List.replicate j true)
          (List.replicate (k + 1) true ++ false :: R)) =
        mkCfg (some 1) true (List.replicate (j + 1) true)
          (List.replicate k true ++ false :: R) := by
      simp [List.replicate_succ]
    rw [hstep, ih (j + 1), show j + 1 + k + 1 = j + (k + 1) + 1 by omega]

private lemma scanLeftD (k : ℕ) (R : List Bool) :
    (marxenBuntrockTM.step^[k + 1]) (mkCfg (some 3) true (List.replicate k true) R) =
      mkCfg (some 3) false [] (List.replicate (k + 1) true ++ R) := by
  induction k generalizing R with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have hstep : marxenBuntrockTM.step (mkCfg (some 3) true (List.replicate (k + 1) true) R) =
        mkCfg (some 3) true (List.replicate k true) (true :: R) := by
      simp [List.replicate_succ]
    rw [hstep, ih (true :: R), replicate_append_cons_true]

private lemma mb_phase1 (n : ℕ) :
    (marxenBuntrockTM.step^[n + 4]) (mbConfig n) =
      mkCfg (some 0) true (List.replicate (n + 2) true) (mbBlocks 0) := by
  have h1 : (marxenBuntrockTM.step^[n + 1]) (mbConfig n) =
      mkCfg (some 1) false (List.replicate (n + 1) true) [] := by
    cases n with
    | zero => simp [mbConfig]
    | succ k =>
      have h0 : (marxenBuntrockTM.step^[1]) (mbConfig (k + 1)) =
          mkCfg (some 1) true (List.replicate 1 true) (List.replicate k true) := by
        simp [mbConfig, List.replicate_succ]
      have h12 := step_iterate_append h0 (scanRightB_nil k 1)
      rwa [show 1 + (k + 1) = k + 1 + 1 by omega, show 1 + k + 1 = k + 1 + 1 by omega] at h12
  have h2 : (marxenBuntrockTM.step^[3])
      (mkCfg (some 1) false (List.replicate (n + 1) true) []) =
      mkCfg (some 0) true (List.replicate (n + 2) true) (mbBlocks 0) := by
    simp [Function.iterate_succ_apply', List.replicate_succ, mbBlocks]
  rw [show n + 4 = (n + 1) + 3 by omega]
  exact step_iterate_append h1 h2

private lemma mb_div3 (k m b : ℕ) :
    (marxenBuntrockTM.step^[3 * k])
        (mkCfg (some 0) true (List.replicate (m + 3 * k) true) (mbBlocks b)) =
      mkCfg (some 0) true (List.replicate m true) (mbBlocks (b + k)) := by
  induction k generalizing b with
  | zero => simp
  | succ k ih =>
    have hfirst : (marxenBuntrockTM.step^[3])
        (mkCfg (some 0) true (List.replicate ((m + 3 * k) + 3) true) (mbBlocks b)) =
        mkCfg (some 0) true (List.replicate (m + 3 * k) true) (mbBlocks (b + 1)) := by
      simp [Function.iterate_succ_apply', List.replicate_succ, mbBlocks]
    rw [show m + 3 * (k + 1) = (m + 3 * k) + 3 by omega,
      show b + (k + 1) = (b + 1) + k by omega,
      show 3 * (k + 1) = 3 + 3 * k by omega]
    exact step_iterate_append hfirst (ih (b + 1))

private lemma mb_absorb_one (m : ℕ) (R : List Bool) :
    (marxenBuntrockTM.step^[2 * m + 8])
        (mkCfg (some 0) false [] (List.replicate m true ++ false :: false :: true :: R)) =
      mkCfg (some 0) false [] (List.replicate (m + 5) true ++ R) := by
  have h1 : (marxenBuntrockTM.step^[m + 1])
      (mkCfg (some 0) false [] (List.replicate m true ++ false :: false :: true :: R)) =
      mkCfg (some 1) false (List.replicate (m + 1) true) (false :: true :: R) := by
    cases m with
    | zero => simp
    | succ k =>
      have h0 : (marxenBuntrockTM.step^[1])
          (mkCfg (some 0) false []
            (List.replicate (k + 1) true ++ false :: false :: true :: R)) =
          mkCfg (some 1) true (List.replicate 1 true)
            (List.replicate k true ++ false :: (false :: true :: R)) := by
        simp [List.replicate_succ]
      have h12 := step_iterate_append h0 (scanRightB_false k 1 (false :: true :: R))
      rwa [show 1 + (k + 1) = k + 1 + 1 by omega, show 1 + k + 1 = k + 1 + 1 by omega] at h12
  have h2 : (marxenBuntrockTM.step^[2])
      (mkCfg (some 1) false (List.replicate (m + 1) true) (false :: true :: R)) =
      mkCfg (some 3) true (List.replicate (m + 3) true) R := by
    simp [Function.iterate_succ_apply', List.replicate_succ]
  have h3 : (marxenBuntrockTM.step^[m + 4])
      (mkCfg (some 3) true (List.replicate (m + 3) true) R) =
      mkCfg (some 3) false [] (List.replicate (m + 4) true ++ R) :=
    scanLeftD (m + 3) R
  have h4 : (marxenBuntrockTM.step^[1])
      (mkCfg (some 3) false [] (List.replicate (m + 4) true ++ R)) =
      mkCfg (some 0) false [] (List.replicate (m + 5) true ++ R) := by
    simp [List.replicate_succ]
  rw [show 2 * m + 8 = (((m + 1) + 2) + (m + 4)) + 1 by omega]
  exact step_iterate_append (step_iterate_append (step_iterate_append h1 h2) h3) h4

private lemma mb_absorb_blocks (k m : ℕ) :
    (marxenBuntrockTM.step^[5 * k ^ 2 + (2 * m + 3) * k])
        (mkCfg (some 0) false [] (List.replicate m true ++ mbBlocks k)) =
      mbConfig (m + 5 * k + 1) := by
  induction k generalizing m with
  | zero =>
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero,
      add_zero, Function.iterate_zero_apply, mbBlocks]
    change mkCfg (some 0) false [] (List.replicate m true ++ true :: []) =
      mkCfg (some 0) false [] (List.replicate (m + 1) true)
    rw [replicate_append_cons_true, List.append_nil]
  | succ k ih =>
    have hstep := mb_absorb_one m (mbBlocks k)
    have hih := ih (m + 5)
    rw [show m + 5 + 5 * k + 1 = m + 5 * (k + 1) + 1 by omega] at hih
    rw [show 5 * (k + 1) ^ 2 + (2 * m + 3) * (k + 1) =
        (2 * m + 8) + (5 * k ^ 2 + (2 * (m + 5) + 3) * k) by ring]
    exact step_iterate_append hstep hih

private lemma mb_step_mul3 (q : ℕ) :
    (marxenBuntrockTM.step^[5 * q ^ 2 + 19 * q + 15]) (mbConfig (3 * q)) =
      mbConfig (5 * q + 6) := by
  have h1 := mb_phase1 (3 * q)
  rw [show 3 * q + 2 = 2 + 3 * q by omega] at h1
  have h2 := mb_div3 q 2 0
  rw [Nat.zero_add] at h2
  have h3 : (marxenBuntrockTM.step^[3])
      (mkCfg (some 0) true (List.replicate 2 true) (mbBlocks q)) =
      mkCfg (some 0) false [] (List.replicate 0 true ++ mbBlocks (q + 1)) := by
    simp [Function.iterate_succ_apply', mbBlocks]
  have h4 := mb_absorb_blocks (q + 1) 0
  rw [show 0 + 5 * (q + 1) + 1 = 5 * q + 6 by omega] at h4
  rw [show 5 * q ^ 2 + 19 * q + 15 =
      (((3 * q + 4) + 3 * q) + 3) + (5 * (q + 1) ^ 2 + (2 * 0 + 3) * (q + 1)) by ring]
  exact step_iterate_append (step_iterate_append (step_iterate_append h1 h2) h3) h4

private lemma mb_step_mul3_add1 (q : ℕ) :
    (marxenBuntrockTM.step^[5 * q ^ 2 + 25 * q + 27]) (mbConfig (3 * q + 1)) =
      mbConfig (5 * q + 9) := by
  have h1 := mb_phase1 (3 * q + 1)
  rw [show (3 * q + 1) + 2 = 0 + 3 * (q + 1) by omega] at h1
  have h2 := mb_div3 (q + 1) 0 0
  rw [show 0 + (q + 1) = q + 1 from Nat.zero_add (q + 1)] at h2
  have h3 : (marxenBuntrockTM.step^[5])
      (mkCfg (some 0) true (List.replicate 0 true) (mbBlocks (q + 1))) =
      mkCfg (some 0) false [] (List.replicate 3 true ++ mbBlocks (q + 1)) := by
    simp [Function.iterate_succ_apply']
  have h4 := mb_absorb_blocks (q + 1) 3
  rw [show 3 + 5 * (q + 1) + 1 = 5 * q + 9 by omega] at h4
  rw [show 5 * q ^ 2 + 25 * q + 27 =
      ((((3 * q + 1) + 4) + 3 * (q + 1)) + 5) + (5 * (q + 1) ^ 2 + (2 * 3 + 3) * (q + 1)) by ring]
  exact step_iterate_append (step_iterate_append (step_iterate_append h1 h2) h3) h4

private lemma mb_step_mul3_add2_prehalt (q : ℕ) :
    (marxenBuntrockTM.step^[6 * q + 11]) (mbConfig (3 * q + 2)) =
      mkCfg (some 4) false [] (false :: true :: mbBlocks (q + 1)) := by
  have h1 := mb_phase1 (3 * q + 2)
  rw [show (3 * q + 2) + 2 = 1 + 3 * (q + 1) by omega] at h1
  have h2 := mb_div3 (q + 1) 1 0
  rw [Nat.zero_add] at h2
  have h3 : (marxenBuntrockTM.step^[2])
      (mkCfg (some 0) true (List.replicate 1 true) (mbBlocks (q + 1))) =
      mkCfg (some 4) false [] (false :: true :: mbBlocks (q + 1)) := by
    simp [Function.iterate_succ_apply']
  rw [show 6 * q + 11 = (((3 * q + 2) + 4) + 3 * (q + 1)) + 2 by omega]
  exact step_iterate_append (step_iterate_append h1 h2) h3

private lemma mb_chain_mod0 {t n q n' t' : ℕ}
    (ht : marxenBuntrockTM.evalSteps t = mbConfig n)
    (hn : n = 3 * q) (hn' : 5 * q + 6 = n') (ht' : t + (5 * q ^ 2 + 19 * q + 15) = t') :
    marxenBuntrockTM.evalSteps t' = mbConfig n' := by
  subst hn hn' ht'
  rw [marxenBuntrockTM.evalSteps_add, ht, mb_step_mul3]

private lemma mb_chain_mod1 {t n q n' t' : ℕ}
    (ht : marxenBuntrockTM.evalSteps t = mbConfig n)
    (hn : n = 3 * q + 1) (hn' : 5 * q + 9 = n') (ht' : t + (5 * q ^ 2 + 25 * q + 27) = t') :
    marxenBuntrockTM.evalSteps t' = mbConfig n' := by
  subst hn hn' ht'
  rw [marxenBuntrockTM.evalSteps_add, ht, mb_step_mul3_add1]

private lemma marxenBuntrockTM_evalSteps_47152294 :
    marxenBuntrockTM.evalSteps 47152294 = mbConfig 12284 := by
  have h0 : marxenBuntrockTM.evalSteps 0 = mbConfig 0 := by
    rw [TwoWayBinaryTM.evalSteps_zero, TwoWayBinaryTM.initConfig_def]
    rfl
  have h1 : marxenBuntrockTM.evalSteps 15 = mbConfig 6 :=
    mb_chain_mod0 h0 (q := 0) (by omega) (by omega) (by norm_num)
  have h2 : marxenBuntrockTM.evalSteps 88 = mbConfig 16 :=
    mb_chain_mod0 h1 (q := 2) (by omega) (by omega) (by norm_num)
  have h3 : marxenBuntrockTM.evalSteps 365 = mbConfig 34 :=
    mb_chain_mod1 h2 (q := 5) (by omega) (by omega) (by norm_num)
  have h4 : marxenBuntrockTM.evalSteps 1272 = mbConfig 64 :=
    mb_chain_mod1 h3 (q := 11) (by omega) (by omega) (by norm_num)
  have h5 : marxenBuntrockTM.evalSteps 4029 = mbConfig 114 :=
    mb_chain_mod1 h4 (q := 21) (by omega) (by omega) (by norm_num)
  have h6 : marxenBuntrockTM.evalSteps 11986 = mbConfig 196 :=
    mb_chain_mod0 h5 (q := 38) (by omega) (by omega) (by norm_num)
  have h7 : marxenBuntrockTM.evalSteps 34763 = mbConfig 334 :=
    mb_chain_mod1 h6 (q := 65) (by omega) (by omega) (by norm_num)
  have h8 : marxenBuntrockTM.evalSteps 99170 = mbConfig 564 :=
    mb_chain_mod1 h7 (q := 111) (by omega) (by omega) (by norm_num)
  have h9 : marxenBuntrockTM.evalSteps 279477 = mbConfig 946 :=
    mb_chain_mod0 h8 (q := 188) (by omega) (by omega) (by norm_num)
  have h10 : marxenBuntrockTM.evalSteps 783504 = mbConfig 1584 :=
    mb_chain_mod1 h9 (q := 315) (by omega) (by omega) (by norm_num)
  have h11 : marxenBuntrockTM.evalSteps 2187471 = mbConfig 2646 :=
    mb_chain_mod0 h10 (q := 528) (by omega) (by omega) (by norm_num)
  have h12 : marxenBuntrockTM.evalSteps 6093864 = mbConfig 4416 :=
    mb_chain_mod0 h11 (q := 882) (by omega) (by omega) (by norm_num)
  have h13 : marxenBuntrockTM.evalSteps 16955767 = mbConfig 7366 :=
    mb_chain_mod0 h12 (q := 1472) (by omega) (by omega) (by norm_num)
  exact mb_chain_mod1 h13 (q := 2455) (by omega) (by omega) (by norm_num)

private lemma marxenBuntrockTM_evalSteps_47176869 :
    marxenBuntrockTM.evalSteps 47176869 =
      mkCfg (some 4) false [] (false :: true :: mbBlocks 4095) := by
  rw [show (47176869 : ℕ) = 47152294 + (6 * 4094 + 11) by norm_num,
    marxenBuntrockTM.evalSteps_add, marxenBuntrockTM_evalSteps_47152294,
    show (12284 : ℕ) = 3 * 4094 + 2 by norm_num, mb_step_mul3_add2_prehalt]

private lemma marxenBuntrockTM_evalSteps_47176870 :
    marxenBuntrockTM.evalSteps 47176870 =
      mkCfg none false [true] (true :: mbBlocks 4095) := by
  rw [show (47176870 : ℕ) = 47176869 + 1 by norm_num,
    TwoWayBinaryTM.evalSteps_succ, marxenBuntrockTM_evalSteps_47176869]
  simp

/-- `marxenBuntrockTM` is in the halting state after $47{,}176{,}870$ steps on the blank tape. -/
theorem marxenBuntrockTM_haltsInStepsOnBlank :
    marxenBuntrockTM.HaltsInStepsOnBlank 47176870 := by
  rw [TwoWayBinaryTM.haltsInStepsOnBlank_iff, marxenBuntrockTM_evalSteps_47176870]
  rfl

/-- `marxenBuntrockTM` halts on the blank tape. -/
theorem marxenBuntrockTM_haltsOnBlank : marxenBuntrockTM.HaltsOnBlank :=
  marxenBuntrockTM.haltsOnBlank_iff.mpr ⟨47176870, marxenBuntrockTM_haltsInStepsOnBlank⟩

/-- The blank halting time of `marxenBuntrockTM` is $47{,}176{,}870$. -/
@[simp, grind =]
theorem marxenBuntrockTM_time : marxenBuntrockTM.time = 47176870 := by
  apply marxenBuntrockTM.time_eq_of_first_halt marxenBuntrockTM_haltsInStepsOnBlank
  intro j hj hhalt
  have hpre : marxenBuntrockTM.HaltsInStepsOnBlank 47176869 :=
    hhalt.mono (by omega)
  rw [TwoWayBinaryTM.haltsInStepsOnBlank_iff, marxenBuntrockTM_evalSteps_47176869] at hpre
  nomatch hpre

private lemma mbBlocks_getI_eq_true_iff (m idx : ℕ) :
    (mbBlocks m).getI idx = true ↔ (∃ j < m, idx = 3 * j + 2) ∨ idx = 3 * m := by
  induction m generalizing idx with
  | zero =>
    cases idx with
    | zero => simp [mbBlocks]
    | succ k => simp [mbBlocks]
  | succ m ih =>
    rcases idx with _ | _ | _ | k
    · simp [mbBlocks]
    · simp only [mbBlocks, List.getI_cons_succ, List.getI_cons_zero, Bool.false_eq_true,
        false_iff]
      omega
    · simp only [mbBlocks, List.getI_cons_succ, List.getI_cons_zero, true_iff]
      exact Or.inl ⟨0, Nat.zero_lt_succ m, rfl⟩
    · simp only [mbBlocks, List.getI_cons_succ, ih k]
      constructor
      · rintro (⟨j, hj, rfl⟩ | rfl)
        · exact Or.inl ⟨j + 1, Nat.succ_lt_succ hj, by omega⟩
        · exact Or.inr (by omega)
      · rintro (⟨j, hj, hidx⟩ | hidx)
        · rcases j with _ | j
          · omega
          · exact Or.inl ⟨j, Nat.lt_of_succ_lt_succ hj, by omega⟩
        · exact Or.inr (by omega)

private lemma haltedTape_true_filter_eq (m B : ℕ) (hB : 3 * m + 2 ≤ B) :
    ((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun i ↦
        (mkCfg none false [true] (true :: mbBlocks m)).tape.nth i = true) =
      insert (-1 : ℤ) (insert (1 : ℤ) (insert (3 * (m : ℤ) + 2)
        ((Finset.range m).image fun j : ℕ ↦ (3 * (j : ℤ) + 4)))) := by
  ext i
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_image,
    Finset.mem_range]
  constructor
  · rintro ⟨_, ht⟩
    cases i with
    | ofNat n =>
      cases n with
      | zero => nomatch ht
      | succ n =>
        cases n with
        | zero => exact Or.inr (Or.inl rfl)
        | succ idx =>
          change (mbBlocks m).getI idx = true at ht
          simp only [Int.ofNat_eq_natCast]
          rcases (mbBlocks_getI_eq_true_iff m idx).mp ht with ⟨j, hj, rfl⟩ | rfl
          · exact Or.inr (Or.inr (Or.inr ⟨j, hj, by omega⟩))
          · exact Or.inr (Or.inr (Or.inl (by omega)))
    | negSucc n =>
      cases n with
      | zero => exact Or.inl rfl
      | succ n => nomatch ht
  · rintro (rfl | rfl | rfl | ⟨j, hj, rfl⟩)
    · exact ⟨⟨by omega, by omega⟩, rfl⟩
    · exact ⟨⟨by omega, by omega⟩, rfl⟩
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hpos : ((3 * m + 2 : ℕ) : ℤ) = 3 * (m : ℤ) + 2 := by omega
      rw [← hpos]
      change (mbBlocks m).getI (3 * m) = true
      exact (mbBlocks_getI_eq_true_iff m (3 * m)).mpr (Or.inr rfl)
    · refine ⟨⟨by omega, by omega⟩, ?_⟩
      have hpos : ((3 * j + 4 : ℕ) : ℤ) = 3 * (j : ℤ) + 4 := by omega
      rw [← hpos]
      change (mbBlocks m).getI (3 * j + 2) = true
      exact (mbBlocks_getI_eq_true_iff m (3 * j + 2)).mpr (Or.inl ⟨j, hj, rfl⟩)

private lemma haltedTape_true_card (m B : ℕ) (hB : 3 * m + 2 ≤ B) :
    ((Finset.Icc (-(B : ℤ)) (B : ℤ)).filter fun i ↦
        (mkCfg none false [true] (true :: mbBlocks m)).tape.nth i = true).card = m + 3 := by
  rw [haltedTape_true_filter_eq m B hB]
  let S : Finset ℤ := (Finset.range m).image fun j : ℕ ↦ (3 * (j : ℤ) + 4)
  have hm1 : (-1 : ℤ) ∉ insert (1 : ℤ) (insert (3 * (m : ℤ) + 2) S) := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, S]
    omega
  have h1 : (1 : ℤ) ∉ insert (3 * (m : ℤ) + 2) S := by
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range, S]
    omega
  have h3m : (3 * (m : ℤ) + 2) ∉ S := by
    simp only [Finset.mem_image, Finset.mem_range, S]
    omega
  have hinj : Function.Injective (fun j : ℕ ↦ (3 * (j : ℤ) + 4)) := fun a b hab ↦ by
    dsimp at hab
    omega
  rw [Finset.card_insert_of_notMem hm1, Finset.card_insert_of_notMem h1,
    Finset.card_insert_of_notMem h3m, Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- The blank-tape ones-count score of `marxenBuntrockTM` is $4{,}098$. -/
@[simp, grind =]
theorem marxenBuntrockTM_score : marxenBuntrockTM.score = 4098 := by
  rw [marxenBuntrockTM.score_of_haltsOnBlank marxenBuntrockTM_haltsOnBlank,
    marxenBuntrockTM_time, marxenBuntrockTM_evalSteps_47176870]
  exact haltedTape_true_card 4095 47176870 (by omega)

/-- Lower bound $47{,}176{,}870 \le S_{\leftrightarrow}(5)$, witnessed by `marxenBuntrockTM`. -/
theorem le_twoWayBusyBeaverShift_five : 47176870 ≤ twoWayBusyBeaverShift 5 := by
  simpa using time_le_twoWayBusyBeaverShift marxenBuntrockTM

/-- Lower bound $4{,}098 \le \Sigma_{\leftrightarrow}(5)$, witnessed by `marxenBuntrockTM`. -/
theorem le_twoWayBusyBeaverSigma_five : 4098 ≤ twoWayBusyBeaverSigma 5 := by
  simpa using score_le_twoWayBusyBeaverSigma marxenBuntrockTM

end MarxenBuntrock

section BusyBeaverFiveConjecture

/-- **Two-way `BB(5)` upper-bound open conjecture** (Scott Aaronson, *The Busy Beaver Frontier*,
2020, `@online` essay; accompanied by the unrefereed 2024 `@online` Coq codebase `Coq-BB5` by
Mxdys, `https://github.com/ccz181078/Coq-BB5`): asserts that every $5$-work-state two-way binary
Turing machine that halts on the blank tape halts in at most $47{,}176{,}870$ steps.

Combined with the unconditional Marxen--Buntrock lower bound `le_twoWayBusyBeaverShift_five`, this
open conjecture is equivalent to Aaronson's conjecture $S_{\leftrightarrow}(5) = 47{,}176{,}870$
(`twoWayBusyBeaverFiveUpperBoundConjecture_iff_shift_eq`). Stated as an explicit `Prop`
conjecture under standard Lean axioms because neither Aaronson (2020) nor the unrefereed
`@online` codebase `Coq-BB5` (2024) is a peer-reviewed journal, refereed conference proceedings,
or monograph publication, and exhaustively deciding all $5$-state two-way Turing machines lies
beyond current formal library scope. -/
def TwoWayBusyBeaverFiveUpperBoundConjecture : Prop :=
  ∀ M : TwoWayBinaryTM 5, M.HaltsOnBlank → M.time ≤ 47176870

/-- Definitional equality for `TwoWayBusyBeaverFiveUpperBoundConjecture`. -/
lemma twoWayBusyBeaverFiveUpperBoundConjecture_def :
    TwoWayBusyBeaverFiveUpperBoundConjecture =
      (∀ M : TwoWayBinaryTM 5, M.HaltsOnBlank → M.time ≤ 47176870) := (rfl)

/-- Unfolding equivalence for `TwoWayBusyBeaverFiveUpperBoundConjecture`. -/
@[simp, grind =]
lemma twoWayBusyBeaverFiveUpperBoundConjecture_iff :
    TwoWayBusyBeaverFiveUpperBoundConjecture ↔
      ∀ M : TwoWayBinaryTM 5, M.HaltsOnBlank → M.time ≤ 47176870 := Iff.rfl

/-- Under `TwoWayBusyBeaverFiveUpperBoundConjecture`, the $5$-state two-way Busy Beaver shift
value equals $47{,}176{,}870$, combining the upper bound with the unconditional
`marxenBuntrockTM` lower bound. -/
theorem twoWayBusyBeaverShift_five_eq_of_upperBoundConjecture
    (h : TwoWayBusyBeaverFiveUpperBoundConjecture) :
    twoWayBusyBeaverShift 5 = 47176870 :=
  le_antisymm (twoWayBusyBeaverShift_le_iff.mpr h) le_twoWayBusyBeaverShift_five

/-- Unconditionally, `TwoWayBusyBeaverFiveUpperBoundConjecture` is equivalent to
`twoWayBusyBeaverShift 5 = 47176870`. -/
theorem twoWayBusyBeaverFiveUpperBoundConjecture_iff_shift_eq :
    TwoWayBusyBeaverFiveUpperBoundConjecture ↔ twoWayBusyBeaverShift 5 = 47176870 :=
  ⟨twoWayBusyBeaverShift_five_eq_of_upperBoundConjecture,
    fun h ↦ twoWayBusyBeaverShift_le_iff.mp h.le⟩

end BusyBeaverFiveConjecture

end Turing
