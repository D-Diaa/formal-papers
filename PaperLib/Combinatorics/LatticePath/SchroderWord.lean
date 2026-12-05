module

public import Mathlib.Combinatorics.Enumerative.Schroder
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sigma

import Batteries.Data.List.Count
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Data.Fintype.BigOperators

/-!
# Schröder Words, Unit Decompositions, and First-Return Enumerations

Combinatorial theory of Schröder lattice paths:

1. **Schröder words (`Combinatorics.SchroderStep`, `Combinatorics.SchroderWord`)**:
   Elementary steps (`up`, `flat`, `down`), balanced nonnegative-prefix words `SchroderWord` with
   `AddCancelMonoid` structure, `semilength`, `flatStep`, `nest`, prefix `height`, low-flat-free
   words `IsRestricted`, canonical unit decomposition `equivUnits`, primitivity `IsPrimitive`,
   and bijective enumerations by `Nat.largeSchroder n` and `Nat.smallSchroder (n + 1)`.
2. **Concrete non-vacuity and sharpness witnesses**:
   Explicit `SchroderWord` witnesses verifying `S_2 = 6` and `s_2 = 3`.

## Main declarations

- `Combinatorics.SchroderStep`, `Combinatorics.SchroderWord`,
  `Combinatorics.SchroderWord.semilength`, `Combinatorics.SchroderWord.flatStep`,
  `Combinatorics.SchroderWord.nest`, `Combinatorics.SchroderWord.height`,
  `Combinatorics.SchroderWord.IsRestricted`, `Combinatorics.SchroderWord.fromUnits`,
  `Combinatorics.SchroderWord.equivUnits`, `Combinatorics.SchroderWord.semilength_fromUnits`,
  `Combinatorics.SchroderWord.isRestricted_fromUnits_iff`,
  `Combinatorics.SchroderWord.IsPrimitive`,
  `Combinatorics.SchroderWord.isPrimitive_iff_eq_flatStep_or_nest`,
  `Combinatorics.schroderWordFirstReturnEquiv`, `Combinatorics.card_schroderWord_semilength`,
  `Combinatorics.unrestrictedVsRestrictedSchroderEquiv`,
  `Combinatorics.card_restrictedSchroderWord_semilength`.
- `Combinatorics.card_schroderWord_semilength_two`,
  `Combinatorics.card_restrictedSchroderWord_semilength_two`,
  `Combinatorics.exists_restricted_and_unrestricted_schroder_two`.
-/

@[expose] public section

open Finset

namespace Combinatorics

/-! ### Elementary Schröder steps and balanced Schröder words -/

/-- Elementary lattice steps for Schröder paths: up-step `up`, flat step `flat`,
and down-step `down`. -/
inductive SchroderStep : Type
  | up : SchroderStep
  | flat : SchroderStep
  | down : SchroderStep
  deriving Inhabited, DecidableEq

/-- `SchroderStep` has three constructors: `up`, `flat`, and `down`. -/
instance : Fintype SchroderStep where
  elems := ⟨[SchroderStep.up, SchroderStep.flat, SchroderStep.down], by decide⟩
  complete s := by cases s <;> simp

/-- Case exhaustion for `SchroderStep`. -/
theorem SchroderStep.trichotomy (s : SchroderStep) : s = .up ∨ s = .flat ∨ s = .down := by
  cases s <;> tauto

@[simp] theorem card_schroderStep : Fintype.card SchroderStep = 3 := rfl

private lemma count_up_add_flat_add_down (l : List SchroderStep) :
    l.count .up + l.count .flat + l.count .down = l.length := by
  induction l with | nil => simp | cons s t ih => cases s <;> simp <;> omega

/-- A Schröder word is a list of `SchroderStep`s with equally many `up` and `down` steps such
that every prefix has at least as many `up` steps as `down` steps. -/
@[ext]
structure SchroderWord where
  /-- The underlying list of `SchroderStep`s. -/
  toList : List SchroderStep
  /-- There are as many `up` steps as `down` steps. -/
  count_up_eq_count_down : toList.count .up = toList.count .down
  /-- Every prefix has at least as many `up` steps as `down` steps. -/
  count_down_le_count_up : ∀ i : ℕ, (toList.take i).count .down ≤ (toList.take i).count .up
  deriving DecidableEq

attribute [coe] SchroderWord.toList
instance : Coe SchroderWord (List SchroderStep) := ⟨SchroderWord.toList⟩

instance : Add SchroderWord where
  add p q := ⟨p.toList ++ q.toList,
    by simp only [List.count_append, p.count_up_eq_count_down, q.count_up_eq_count_down],
    fun _ ↦ by simpa only [List.take_append, List.count_append] using
      add_le_add (p.count_down_le_count_up _) (q.count_down_le_count_up _)⟩

instance : Zero SchroderWord := ⟨[], by simp, by simp⟩

/-- Schröder words form an additive cancellative monoid under concatenation with `0 = []`. -/
instance : AddCancelMonoid SchroderWord where
  add_zero p := by ext1; exact List.append_nil _
  zero_add p := by ext1; rfl
  add_assoc p q r := by ext1; apply List.append_assoc
  nsmul := nsmulRec
  add_left_cancel p q r h := by rw [SchroderWord.ext_iff] at *; exact List.append_cancel_left h
  add_right_cancel p q r h := by rw [SchroderWord.ext_iff] at *; exact List.append_cancel_right h

namespace SchroderWord

variable {p q w : SchroderWord}

@[simp] theorem toList_zero : (0 : SchroderWord).toList = [] := rfl

@[simp] theorem toList_add (p q : SchroderWord) : (p + q).toList = p.toList ++ q.toList := rfl

theorem toList_eq_nil : p.toList = [] ↔ p = 0 := by rw [SchroderWord.ext_iff]; rfl

theorem toList_ne_nil : p.toList ≠ [] ↔ p ≠ 0 := toList_eq_nil.ne

@[simp] theorem add_eq_zero : p + q = 0 ↔ p = 0 ∧ q = 0 := by
  simp only [← toList_eq_nil, toList_add, List.append_eq_nil_iff]

/-- The semilength of a Schröder word is the number of `up` steps plus the number of `flat`
steps. -/
def semilength (w : SchroderWord) : ℕ := w.toList.count .up + w.toList.count .flat

theorem semilength_def (w : SchroderWord) :
    w.semilength = w.toList.count .up + w.toList.count .flat := rfl

@[simp] theorem semilength_zero : (0 : SchroderWord).semilength = 0 := rfl

@[simp] theorem semilength_add (p q : SchroderWord) :
    (p + q).semilength = p.semilength + q.semilength := by
  simp only [semilength_def, toList_add, List.count_append]; omega

@[simp] theorem semilength_eq_zero_iff (w : SchroderWord) : w.semilength = 0 ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
  rw [← toList_eq_nil, ← List.length_eq_zero_iff, ← count_up_add_flat_add_down]
  have hbal := w.count_up_eq_count_down; rw [semilength_def] at h; omega

theorem length_le_two_mul_semilength (w : SchroderWord) : w.toList.length ≤ 2 * w.semilength := by
  rw [← count_up_add_flat_add_down, semilength_def, ← w.count_up_eq_count_down]; omega

/-- Single flat step `[.flat]` as a Schröder word of semilength `1`. -/
def flatStep : SchroderWord := ⟨[.flat], by decide, fun i ↦ by cases i <;> simp⟩

@[simp] theorem toList_flatStep : flatStep.toList = [.flat] := rfl

@[simp] theorem semilength_flatStep : flatStep.semilength = 1 := rfl

@[simp] theorem flatStep_ne_zero : flatStep ≠ 0 := fun h ↦ by
  have hl := congrArg toList h; simp at hl

/-- Nest `w` inside an `up` and a `down` step: `[.up] ++ w ++ [.down]`. -/
def nest (w : SchroderWord) : SchroderWord where
  toList := [.up] ++ w.toList ++ [.down]
  count_up_eq_count_down := by simp [w.count_up_eq_count_down]
  count_down_le_count_up i := by
    rcases i with _ | j
    · simp
    · rw [List.singleton_append, List.cons_append, List.take_succ_cons,
        List.count_cons_of_ne (by decide), List.count_cons_self, List.take_append,
        List.count_append, List.count_append]
      have h1 := w.count_down_le_count_up j
      have h2 : (List.take (j - w.toList.length) [SchroderStep.down]).count .down ≤
          (List.take (j - w.toList.length) [SchroderStep.down]).count .up + 1 := by
        rcases Nat.eq_zero_or_pos (j - w.toList.length) with h0 | hpos
        · simp [h0]
        · rw [List.take_of_length_le (by simp; omega)]; simp
      omega

@[simp] theorem toList_nest (w : SchroderWord) : w.nest.toList = [.up] ++ w.toList ++ [.down] := rfl

@[simp] theorem semilength_nest (w : SchroderWord) : w.nest.semilength = w.semilength + 1 := by
  simp [semilength_def, nest]; omega

@[simp] theorem nest_ne_zero (w : SchroderWord) : w.nest ≠ 0 := fun h ↦ by
  have hl := congrArg toList h; simp at hl

theorem nest_injective : Function.Injective nest := fun w₁ w₂ h ↦ by
  have hl := congrArg toList h
  simp only [toList_nest, List.cons_append, List.cons.injEq, true_and] at hl
  exact SchroderWord.ext (List.append_cancel_right hl)

@[simp] theorem nest_inj {w₁ w₂ : SchroderWord} : w₁.nest = w₂.nest ↔ w₁ = w₂ :=
  nest_injective.eq_iff

theorem flatStep_ne_nest (w : SchroderWord) : flatStep ≠ w.nest := fun h ↦ by
  have hl := congrArg toList h; simp at hl

/-- Prefix height of a Schröder word `w` after `i` steps: `count .up - count .down` on
`w.toList.take i`. -/
def height (w : SchroderWord) (i : ℕ) : ℕ :=
  (w.toList.take i).count .up - (w.toList.take i).count .down

theorem height_def (w : SchroderWord) (i : ℕ) :
    w.height i = (w.toList.take i).count .up - (w.toList.take i).count .down := rfl

@[simp] theorem height_zero (w : SchroderWord) : w.height 0 = 0 := by simp [height_def]

theorem height_eq_zero_of_ge (w : SchroderWord) {i : ℕ} (hi : w.toList.length ≤ i) :
    w.height i = 0 := by
  rw [height_def, List.take_of_length_le hi, w.count_up_eq_count_down, Nat.sub_self]

@[simp] theorem height_length (w : SchroderWord) : w.height w.toList.length = 0 :=
  w.height_eq_zero_of_ge le_rfl

theorem height_add_of_le (p q : SchroderWord) {i : ℕ} (hi : i ≤ p.toList.length) :
    (p + q).height i = p.height i := by
  rw [height_def, toList_add, List.take_append_of_le_length hi, height_def]

theorem height_add_length_add (p q : SchroderWord) (j : ℕ) :
    (p + q).height (p.toList.length + j) = q.height j := by
  rw [height_def, toList_add, List.take_append, Nat.add_sub_cancel_left,
    List.take_of_length_le (Nat.le_add_right _ _), List.count_append, List.count_append,
    p.count_up_eq_count_down, height_def]
  have hle := q.count_down_le_count_up j; omega

theorem height_nest_succ (w : SchroderWord) {j : ℕ} (hj : j ≤ w.toList.length) :
    w.nest.height (j + 1) = w.height j + 1 := by
  have htake : w.nest.toList.take (j + 1) = .up :: w.toList.take j := by
    rw [toList_nest, List.singleton_append, List.cons_append, List.take_succ_cons,
      List.take_append_of_le_length hj]
  rw [height_def, htake, List.count_cons_self, List.count_cons_of_ne (by decide), height_def]
  have hle := w.count_down_le_count_up j; omega

/-- A Schröder word is *restricted* (small Schröder) if it has no low `flat` step, i.e., every
`flat` step starts at strictly positive height. -/
def IsRestricted (w : SchroderWord) : Prop := ∀ i : ℕ, w.toList[i]? = some .flat → 0 < w.height i

theorem isRestricted_def (w : SchroderWord) :
    w.IsRestricted ↔ ∀ i : ℕ, w.toList[i]? = some .flat → 0 < w.height i := Iff.rfl

instance instDecidablePredIsRestricted : DecidablePred IsRestricted := fun w ↦
  decidable_of_iff (∀ i : Fin w.toList.length, w.toList[i.val]? = some .flat → 0 < w.height i.val)
    ⟨fun h i hi ↦ h ⟨i, by by_contra! hge; rw [List.getElem?_eq_none hge] at hi; cases hi⟩ hi,
     fun h i hi ↦ h i.val hi⟩

@[simp] theorem isRestricted_zero : (0 : SchroderWord).IsRestricted := fun i hi ↦ by simp at hi

theorem isRestricted_add {p q : SchroderWord} (hp : p.IsRestricted) (hq : q.IsRestricted) :
    (p + q).IsRestricted := fun i hi ↦ by
  by_cases hlt : i < p.toList.length
  · rw [toList_add, List.getElem?_append_left hlt] at hi
    rw [height_add_of_le p q hlt.le]; exact hp i hi
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (Nat.le_of_not_gt hlt)
    rw [add_comm j p.toList.length, toList_add, List.getElem?_append_right (Nat.le_add_right _ _),
      Nat.add_sub_cancel_left] at hi
    rw [add_comm j p.toList.length, height_add_length_add]; exact hq j hi

@[simp] theorem isRestricted_add_iff (p q : SchroderWord) :
    (p + q).IsRestricted ↔ p.IsRestricted ∧ q.IsRestricted := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun j hj ↦ ?_⟩, fun ⟨hp, hq⟩ ↦ isRestricted_add hp hq⟩
  · have hlt : i < p.toList.length := by
      by_contra! hge; rw [List.getElem?_eq_none hge] at hi; cases hi
    rw [← height_add_of_le p q hlt.le]
    exact h i (by rw [toList_add, List.getElem?_append_left hlt, hi])
  · rw [← height_add_length_add p q j]
    exact h (p.toList.length + j)
      (by rw [toList_add, List.getElem?_append_right (Nat.le_add_right _ _),
        Nat.add_sub_cancel_left, hj])

@[simp] theorem isRestricted_nest (w : SchroderWord) : w.nest.IsRestricted := by
  intro i hi; rcases i with _ | j
  · simp [nest] at hi
  · have hj : j < w.toList.length := by
      by_contra! hge; rcases eq_or_lt_of_le hge with rfl | hgt
      · simp [nest] at hi
      · have hn : w.nest.toList[j + 1]? = none := List.getElem?_eq_none (by simp [nest]; omega)
        rw [hi] at hn; cases hn
    rw [w.height_nest_succ hj.le]; exact Nat.succ_pos _

@[simp] theorem not_isRestricted_flatStep : ¬ flatStep.IsRestricted := fun h ↦ by
  have hp := h 0 rfl; simp at hp

/-! ### Canonical unit decomposition of Schröder words -/

/-- Reconstruct a Schröder word from a list of units (`none ↦ flatStep`, `some σ ↦ σ.nest`). -/
def fromUnits : List (Option SchroderWord) → SchroderWord
  | [] => 0
  | none :: t => flatStep + fromUnits t
  | some σ :: t => σ.nest + fromUnits t

@[simp] theorem fromUnits_nil : fromUnits [] = 0 := rfl

@[simp] theorem fromUnits_cons_none (t : List (Option SchroderWord)) :
    fromUnits (none :: t) = flatStep + fromUnits t := rfl

@[simp] theorem fromUnits_cons_some (σ : SchroderWord) (t : List (Option SchroderWord)) :
    fromUnits (some σ :: t) = σ.nest + fromUnits t := rfl

@[simp] theorem fromUnits_append (L₁ L₂ : List (Option SchroderWord)) :
    fromUnits (L₁ ++ L₂) = fromUnits L₁ + fromUnits L₂ := by
  induction L₁ with | nil => simp | cons u t ih => cases u <;> simp [ih, add_assoc]

private lemma head_ne_down {w : SchroderWord} (hw : w ≠ 0) :
    w.toList.head (toList_ne_nil.mpr hw) ≠ .down := by
  rcases w with ⟨_ | ⟨s, t⟩, _, nonneg⟩
  · exact absurd rfl hw
  · intro hs; subst hs; simpa using nonneg 1

/-- Index of the matching `down` step for a leading `up` step in a Schröder word. -/
def firstReturn (w : SchroderWord) : ℕ :=
  (List.range w.toList.length).findIdx fun i ↦
    (w.toList.take (i + 1)).count .up = (w.toList.take (i + 1)).count .down

private lemma firstReturn_pos {w : SchroderWord} (h : w.toList.head? = some .up) :
    0 < w.firstReturn := by
  rcases w with ⟨_ | ⟨s, t⟩, _, _⟩
  · simp at h
  · simp only [List.head?_cons, Option.some.injEq] at h
    subst h; rw [← not_le, Nat.le_zero, firstReturn, List.findIdx_eq] <;> simp

private lemma firstReturn_lt_length {w : SchroderWord} (hw : w ≠ 0) :
    w.firstReturn < w.toList.length := by
  have lp := List.length_pos_of_ne_nil (toList_ne_nil.mpr hw)
  rw [← List.length_range (n := w.toList.length)]
  apply List.findIdx_lt_length_of_exists
  simp only [List.mem_range, decide_eq_true_eq]
  refine ⟨w.toList.length - 1, by omega, ?_⟩
  rw [Nat.sub_add_cancel lp, List.take_of_length_le le_rfl, w.count_up_eq_count_down]

private lemma count_take_firstReturn_add_one {w : SchroderWord} (hw : w ≠ 0) :
    (w.toList.take (w.firstReturn + 1)).count .up =
      (w.toList.take (w.firstReturn + 1)).count .down := by
  have hfind : w.firstReturn < (List.range w.toList.length).length := by
    rw [List.length_range]; exact firstReturn_lt_length hw
  have hget := @List.findIdx_getElem ℕ _ (List.range w.toList.length) hfind
  change decide ((w.toList.take ((List.range w.toList.length)[w.firstReturn]'hfind + 1)).count .up =
    (w.toList.take ((List.range w.toList.length)[w.firstReturn]'hfind + 1)).count .down) =
    true at hget
  rw [List.getElem_range hfind, decide_eq_true_eq] at hget; exact hget

private lemma count_down_lt_count_up_of_lt_firstReturn {w : SchroderWord} {i : ℕ}
    (hi : i < w.firstReturn) :
    (w.toList.take (i + 1)).count .down < (w.toList.take (i + 1)).count .up := by
  have hne := List.not_of_lt_findIdx hi
  rw [decide_eq_false_iff_not, ← ne_eq, List.getElem_range] at hne
  exact lt_of_le_of_ne (w.count_down_le_count_up (i + 1)) hne.symm

private lemma getElem_firstReturn_eq_down {w : SchroderWord} (hw : w ≠ 0)
    (h : w.toList.head? = some .up) :
    w.toList[w.firstReturn]'(firstReturn_lt_length hw) = .down := by
  have hpos := firstReturn_pos h; have hlt := firstReturn_lt_length hw
  have hbal := count_take_firstReturn_add_one hw
  have hprev : (w.toList.take w.firstReturn).count .down <
      (w.toList.take w.firstReturn).count .up := by
    have hlt_eq := count_down_lt_count_up_of_lt_firstReturn (Nat.sub_lt hpos zero_lt_one)
    rwa [show w.firstReturn - 1 + 1 = w.firstReturn by omega] at hlt_eq
  rw [List.take_add_one, List.getElem?_eq_getElem hlt, Option.toList_some, List.count_append,
    List.count_append] at hbal
  cases hs : w.toList[w.firstReturn]'hlt with
  | up => simp only [hs, List.count_singleton', reduceCtorEq, ↓reduceIte, add_zero] at hbal; omega
  | flat => simp only [hs, List.count_singleton', reduceCtorEq, ↓reduceIte, add_zero] at hbal; omega
  | down => rfl

private lemma take_one_eq_up {w : SchroderWord} (h : w.toList.head? = some .up) {m : ℕ}
    (hm : 0 < m) : (w.toList.take m).take 1 = [.up] := by
  rcases w with ⟨_ | ⟨s, t⟩, _, _⟩
  · simp at h
  · simp only [List.head?_cons, Option.some.injEq] at h
    subst h; obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hm; simp

private lemma take_firstReturn_add_one_eq {w : SchroderWord} (hw : w ≠ 0)
    (h : w.toList.head? = some .up) :
    w.toList.take (w.firstReturn + 1) =
      [.up] ++ (w.toList.take w.firstReturn).drop 1 ++ [.down] := by
  rw [List.take_add_one, List.getElem?_eq_getElem (firstReturn_lt_length hw),
    getElem_firstReturn_eq_down hw h, Option.toList_some,
    ← take_one_eq_up h (firstReturn_pos h), List.take_append_drop]

/-- Total suffix of `w` starting at index `i` (returning `0` if unbalanced at `i`). -/
def dropSuffix (w : SchroderWord) (i : ℕ) : SchroderWord :=
  if hi : (w.toList.take i).count .up = (w.toList.take i).count .down then
    { toList := w.toList.drop i
      count_up_eq_count_down := by
        have hbal := w.count_up_eq_count_down
        rw [← List.take_append_drop i w.toList, List.count_append, List.count_append] at hbal; omega
      count_down_le_count_up := fun k ↦ by
        have hi' := hi
        rw [show i = min i (i + k) by omega, ← List.take_take] at hi'
        rw [List.take_drop, ← add_le_add_iff_left (((w.toList.take (i + k)).take i).count .up),
          ← List.count_append, hi', ← List.count_append, List.take_append_drop]
        exact w.count_down_le_count_up _ }
  else 0

private lemma toList_dropSuffix {w : SchroderWord} {i : ℕ}
    (hi : (w.toList.take i).count .up = (w.toList.take i).count .down) :
    (dropSuffix w i).toList = w.toList.drop i := by simp [dropSuffix, hi]

/-- Total tail of `w` after a leading `flat` step (returning `0` otherwise). -/
def tailFlat (w : SchroderWord) : SchroderWord :=
  if h : w.toList.head? = some .flat then
    { toList := w.toList.tail
      count_up_eq_count_down := by
        rcases w with ⟨_ | ⟨s, t⟩, hbal, _⟩
        · simp at h
        · simp only [List.head?_cons, Option.some.injEq] at h; subst h; simpa using hbal
      count_down_le_count_up := fun i ↦ by
        rcases w with ⟨_ | ⟨s, t⟩, _, nonneg⟩
        · simp at h
        · simp only [List.head?_cons, Option.some.injEq] at h; subst h; simpa using nonneg (i + 1) }
  else 0

/-- Total subword strictly inside the first-return arch of `w` (returning `0` if `w` does not
start with `up`). -/
def insidePart (w : SchroderWord) : SchroderWord :=
  if hw : w = 0 then 0
  else
    match h : w.toList.head? with
    | some .up =>
      { toList := (w.toList.take w.firstReturn).drop 1
        count_up_eq_count_down := by
          have hbal := count_take_firstReturn_add_one hw
          rw [take_firstReturn_add_one_eq hw h] at hbal; simpa [List.count_append] using hbal
        count_down_le_count_up := fun k ↦ by
          have hpos := firstReturn_pos h
          generalize hm_eq : min (1 + k) w.firstReturn = m
          have hm1 : 0 < m := by omega
          have hmr : m ≤ w.firstReturn := by rw [← hm_eq]; exact min_le_right _ _
          rw [List.take_drop, List.take_take, hm_eq]
          have hsplit : w.toList.take m = [.up] ++ (w.toList.take m).drop 1 := by
            rw [← take_one_eq_up h hm1, List.take_append_drop]
          have hlt_lt : (w.toList.take m).count .down < (w.toList.take m).count .up := by
            obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le' hm1; rw [hr]
            exact count_down_lt_count_up_of_lt_firstReturn (by omega)
          rw [hsplit, List.singleton_append, List.count_cons_self,
            List.count_cons_of_ne (by decide : SchroderStep.up ≠ .down)] at hlt_lt
          omega }
    | _ => 0

private lemma toList_insidePart {w : SchroderWord} (hw : w ≠ 0) (h : w.toList.head? = some .up) :
    (insidePart w).toList = (w.toList.take w.firstReturn).drop 1 := by
  rw [insidePart, dite_eq_right hw]; split
  · rfl
  · rename_i hne; exact absurd h (by simpa using hne)

private lemma flatStep_add_tailFlat {w : SchroderWord} (h : w.toList.head? = some .flat) :
    flatStep + tailFlat w = w := by
  ext1; rcases w with ⟨_ | ⟨s, t⟩, _, _⟩
  · simp at h
  · simp only [List.head?_cons, Option.some.injEq] at h; subst h; simp [tailFlat]

private lemma nest_insidePart_add_dropSuffix {w : SchroderWord} (hw : w ≠ 0)
    (h : w.toList.head? = some .up) :
    (insidePart w).nest + dropSuffix w (w.firstReturn + 1) = w := by
  ext1; have hbal := count_take_firstReturn_add_one hw
  rw [toList_add, toList_nest, toList_insidePart hw h, toList_dropSuffix hbal,
    ← take_firstReturn_add_one_eq hw h, List.take_append_drop]

private lemma firstReturn_nest_add (σ q : SchroderWord) :
    (σ.nest + q).firstReturn = σ.toList.length + 1 := by
  rw [firstReturn, List.findIdx_eq]
  · simp only [decide_eq_true_eq, decide_eq_false_iff_not]
    refine ⟨?_, fun j hj ↦ ?_⟩
    · rw [List.getElem_range]
      have htake : (σ.nest + q).toList.take (σ.toList.length + 1 + 1) = σ.nest.toList := by
        rw [toList_add, List.take_append_of_le_length (by simp [toList_nest])]
        exact List.take_of_length_le (by simp [toList_nest])
      rw [htake, σ.nest.count_up_eq_count_down]
    · rw [List.getElem_range]; have hj_le : j ≤ σ.toList.length := by omega
      have htake : (σ.nest + q).toList.take (j + 1) = .up :: σ.toList.take j := by
        simp only [toList_add, toList_nest, List.cons_append, List.nil_append, List.append_assoc]
        rw [List.take_succ_cons, List.take_append_of_le_length hj_le]
      rw [htake, List.count_cons_self,
        List.count_cons_of_ne (by decide : SchroderStep.up ≠ .down)]
      have hle := σ.count_down_le_count_up j; omega
  · simp [toList_add, toList_nest]

private lemma insidePart_nest_add (σ q : SchroderWord) : insidePart (σ.nest + q) = σ := by
  apply SchroderWord.ext
  have hne : σ.nest + q ≠ 0 := by simp [add_eq_zero]
  have hhead : (σ.nest + q).toList.head? = some .up := by simp [toList_add, toList_nest]
  rw [toList_insidePart hne hhead, firstReturn_nest_add]
  have htake : (σ.nest + q).toList.take (σ.toList.length + 1) = .up :: σ.toList := by
    simp only [toList_add, toList_nest, List.cons_append, List.nil_append, List.append_assoc]
    rw [List.take_succ_cons, List.take_append_of_le_length le_rfl, List.take_of_length_le le_rfl]
  rw [htake, List.drop_one, List.tail_cons]

private lemma dropSuffix_nest_add (σ q : SchroderWord) :
    dropSuffix (σ.nest + q) ((σ.nest + q).firstReturn + 1) = q := by
  apply SchroderWord.ext
  have hbal := count_take_firstReturn_add_one (by simp [add_eq_zero] : σ.nest + q ≠ 0)
  rw [toList_dropSuffix hbal, firstReturn_nest_add, toList_add,
    List.drop_append_of_le_length (by simp [toList_nest]),
    List.drop_of_length_le (by simp [toList_nest]), List.nil_append]

/-- Split off the leading primitive unit of a nonempty Schröder word. -/
def splitUnit (w : SchroderWord) : Option (Option SchroderWord × SchroderWord) :=
  match w.toList.head? with
  | some .flat => some (none, tailFlat w)
  | some .up => some (some (insidePart w), dropSuffix w (w.firstReturn + 1))
  | _ => none

private lemma splitUnit_zero : splitUnit 0 = none := rfl

private lemma splitUnit_flatStep_add (t : SchroderWord) :
    splitUnit (flatStep + t) = some (none, t) := by
  have hhead : (flatStep + t).toList.head? = some .flat := by simp [toList_add, toList_flatStep]
  rw [splitUnit, hhead]; congr 2

private lemma splitUnit_nest_add (σ t : SchroderWord) :
    splitUnit (σ.nest + t) = some (some σ, t) := by
  have hhead : (σ.nest + t).toList.head? = some .up := by simp [toList_add, toList_nest]
  rw [splitUnit, hhead, insidePart_nest_add, dropSuffix_nest_add]

private lemma splitUnit_eq_none_iff {w : SchroderWord} : splitUnit w = none ↔ w = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; rfl⟩
  by_contra hw
  cases hhead : w.toList.head? with
  | none => exact (toList_ne_nil.mpr hw) (List.head?_eq_none_iff.mp hhead)
  | some s =>
    cases s
    · rw [splitUnit, hhead] at h; cases h
    · rw [splitUnit, hhead] at h; cases h
    · exact head_ne_down hw (by
        rw [← Option.some.injEq, ← List.head?_eq_some_head (toList_ne_nil.mpr hw)]; exact hhead)

private lemma splitUnit_spec {w : SchroderWord} {u : Option SchroderWord} {r : SchroderWord}
    (h : splitUnit w = some (u, r)) :
    fromUnits [u] + r = w ∧ r.semilength < w.semilength := by
  have hw : w ≠ 0 := fun h0 ↦ by subst h0; cases h
  cases hhead : w.toList.head? with
  | none => rw [splitUnit, hhead] at h; cases h
  | some s =>
    cases s <;> rw [splitUnit, hhead] at h <;> cases h
    · have heq : fromUnits [some (insidePart w)] + dropSuffix w (w.firstReturn + 1) = w := by
        simpa [add_zero] using nest_insidePart_add_dropSuffix hw hhead
      have hs := congrArg semilength heq; rw [semilength_add] at hs
      exact ⟨heq, by simp at hs; omega⟩
    · have heq : fromUnits [none] + tailFlat w = w := by
        simpa [add_zero] using flatStep_add_tailFlat hhead
      have hs := congrArg semilength heq; rw [semilength_add] at hs
      exact ⟨heq, by simp at hs; omega⟩

/-- Decompose a Schröder word into its canonical list of primitive units. -/
def toUnits (w : SchroderWord) : List (Option SchroderWord) :=
  match h : splitUnit w with | none => [] | some (u, r) => let _ := h; u :: toUnits r
termination_by w.semilength
decreasing_by exact (splitUnit_spec h).2

private lemma toUnits_eq (w : SchroderWord) :
    toUnits w = match splitUnit w with | none => [] | some (u, r) => u :: toUnits r := by
  conv_lhs => rw [toUnits]
  cases splitUnit w <;> rfl

private lemma fromUnits_toUnits (w : SchroderWord) : fromUnits (toUnits w) = w := by
  rw [toUnits_eq]
  cases h : splitUnit w with
  | none => rw [splitUnit_eq_none_iff.mp h]; rfl
  | some ur =>
    rcases ur with ⟨u, r⟩; have _hlt := (splitUnit_spec h).2; have hrec := fromUnits_toUnits r
    cases u <;> [rw [fromUnits_cons_none, hrec]; rw [fromUnits_cons_some, hrec]] <;>
      simpa using (splitUnit_spec h).1
termination_by w.semilength
decreasing_by exact (splitUnit_spec h).2

private lemma toUnits_fromUnits (L : List (Option SchroderWord)) : toUnits (fromUnits L) = L := by
  induction L with
  | nil => rw [fromUnits_nil, toUnits_eq, splitUnit_zero]
  | cons u t ih =>
    rcases u with _ | σ
    · rw [fromUnits_cons_none, toUnits_eq, splitUnit_flatStep_add]; dsimp only; rw [ih]
    · rw [fromUnits_cons_some, toUnits_eq, splitUnit_nest_add]; dsimp only; rw [ih]

/-- Canonical unit decomposition of a Schröder word into a list of units (`none ↦ flatStep`,
`some σ ↦ σ.nest`). -/
def equivUnits : SchroderWord ≃ List (Option SchroderWord) where
  toFun := toUnits
  invFun := fromUnits
  left_inv := by exact fromUnits_toUnits
  right_inv := by exact toUnits_fromUnits

@[simp] theorem equivUnits_symm_apply (L : List (Option SchroderWord)) :
    equivUnits.symm L = fromUnits L := rfl

@[simp] theorem fromUnits_equivUnits (w : SchroderWord) : fromUnits (equivUnits w) = w :=
  equivUnits.symm_apply_apply w

@[simp] theorem equivUnits_fromUnits (L : List (Option SchroderWord)) :
    equivUnits (fromUnits L) = L := equivUnits.apply_symm_apply L

@[simp] theorem equivUnits_zero : equivUnits (0 : SchroderWord) = [] := by
  rw [← fromUnits_nil, equivUnits_fromUnits]

@[simp] theorem equivUnits_add (p q : SchroderWord) :
    equivUnits (p + q) = equivUnits p ++ equivUnits q := by apply equivUnits.symm.injective; simp

@[simp] theorem equivUnits_flatStep : equivUnits flatStep = [none] := by
  rw [← add_zero flatStep, ← fromUnits_nil, ← fromUnits_cons_none, equivUnits_fromUnits]

@[simp] theorem equivUnits_nest (σ : SchroderWord) : equivUnits σ.nest = [some σ] := by
  rw [← add_zero σ.nest, ← fromUnits_nil, ← fromUnits_cons_some, equivUnits_fromUnits]

/-- Semilength of `fromUnits L` in terms of the unit semilengths. -/
theorem semilength_fromUnits (L : List (Option SchroderWord)) :
    (fromUnits L).semilength =
      (L.map fun u : Option SchroderWord ↦ Option.elim u 1 (·.semilength + 1)).sum := by
  induction L with | nil => simp | cons u t ih => cases u <;> simp [ih]

/-- A reconstructed Schröder word `fromUnits L` is restricted if and only if every unit in `L` is
`some σ` (no ground-level `none` flat step). -/
theorem isRestricted_fromUnits_iff (L : List (Option SchroderWord)) :
    (fromUnits L).IsRestricted ↔ ∀ u ∈ L, u.isSome := by
  induction L with | nil => simp | cons u t ih => cases u <;> simp [ih]

/-- A Schröder word is *primitive* if it consists of a single unit (`flatStep` or `σ.nest`). -/
def IsPrimitive (w : SchroderWord) : Prop := (equivUnits w).length = 1

theorem isPrimitive_def (w : SchroderWord) : w.IsPrimitive ↔ (equivUnits w).length = 1 := Iff.rfl

/-- A Schröder word is primitive if and only if it equals `flatStep` or `σ.nest` for some `σ`. -/
theorem isPrimitive_iff_eq_flatStep_or_nest (w : SchroderWord) :
    w.IsPrimitive ↔ w = flatStep ∨ ∃ σ : SchroderWord, w = σ.nest := by
  rw [isPrimitive_def, List.length_eq_one_iff]
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, ?_⟩
  · have hw : w = fromUnits [u] := by simpa using congrArg fromUnits hu
    cases u with
    | none => exact Or.inl (by simpa using hw)
    | some σ => exact Or.inr ⟨σ, by simpa using hw⟩
  · rintro (rfl | ⟨σ, rfl⟩) <;> [exact ⟨none, by simp⟩; exact ⟨some σ, by simp⟩]

@[simp] theorem isPrimitive_flatStep : flatStep.IsPrimitive := by simp [IsPrimitive]

@[simp] theorem isPrimitive_nest (σ : SchroderWord) : σ.nest.IsPrimitive := by simp [IsPrimitive]

end SchroderWord

/-! ### Fintype instance and exact enumeration of Schröder words -/

/-- Predicate characterizing valid bounded-length encodings of Schröder words of semilength `n`. -/
def schroderEncodedPred (n : ℕ) (x : Σ k : Fin (2 * n + 1), Fin k.val → SchroderStep) : Prop :=
  (List.ofFn x.2).count .up = (List.ofFn x.2).count .down ∧
    (∀ i : Fin (x.1.val + 1),
      ((List.ofFn x.2).take i.val).count .down ≤ ((List.ofFn x.2).take i.val).count .up) ∧
    (List.ofFn x.2).count .up + (List.ofFn x.2).count .flat = n

instance (n : ℕ) : DecidablePred (schroderEncodedPred n) := fun x ↦
  inferInstanceAs (Decidable ((List.ofFn x.2).count .up = (List.ofFn x.2).count .down ∧
    (∀ i : Fin (x.1.val + 1),
      ((List.ofFn x.2).take i.val).count .down ≤ ((List.ofFn x.2).take i.val).count .up) ∧
    (List.ofFn x.2).count .up + (List.ofFn x.2).count .flat = n))

/-- Encoding equivalence between Schröder words of semilength `n` and bounded-length step
functions. -/
def schroderSemilengthEquivEncoded (n : ℕ) :
    {w : SchroderWord // w.semilength = n} ≃
      {x : Σ k : Fin (2 * n + 1), Fin k.val → SchroderStep // schroderEncodedPred n x} where
  toFun w :=
    ⟨⟨⟨w.1.toList.length, Nat.lt_succ_of_le (by have h := w.1.length_le_two_mul_semilength; omega)⟩,
      fun i ↦ w.1.toList[i.val]'i.isLt⟩, by
      have hl : List.ofFn (fun i : Fin w.1.toList.length ↦ w.1.toList[i.val]'i.isLt) =
          w.1.toList := List.ofFn_getElem
      exact ⟨by rw [hl]; exact w.1.count_up_eq_count_down,
        fun i ↦ by rw [hl]; exact w.1.count_down_le_count_up i.val, by rw [hl]; exact w.2⟩⟩
  invFun x :=
    ⟨⟨List.ofFn x.1.2, x.2.1, fun i ↦ by
      by_cases hi : i ≤ x.1.1.val
      · exact x.2.2.1 ⟨i, Nat.lt_succ_of_le hi⟩
      · rw [List.take_of_length_le (by rw [List.length_ofFn]; omega)]; exact x.2.1.ge⟩, x.2.2.2⟩
  left_inv w := by ext1; apply SchroderWord.ext; exact List.ofFn_getElem
  right_inv x := by
    rcases x with ⟨⟨k, f⟩, hP⟩; ext1; dsimp only
    have hlen : (List.ofFn f).length = k.val := List.length_ofFn
    refine Sigma.ext (Fin.ext hlen) ?_; rw [Fin.heq_fun_iff hlen]; intro i; simp

/-- Canonical computable `Fintype` instance on Schröder words of semilength `n`. -/
instance SchroderWord.instFintypeSemilength (n : ℕ) :
    Fintype {w : SchroderWord // w.semilength = n} :=
  Fintype.ofEquiv _ (schroderSemilengthEquivEncoded n).symm

instance SchroderWord.instFintypeSemilengthRestricted (n : ℕ) :
    Fintype {w : SchroderWord // w.semilength = n ∧ w.IsRestricted} :=
  Fintype.ofEquiv _ (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun w : SchroderWord ↦ w.semilength = n) SchroderWord.IsRestricted)

instance SchroderWord.instFintypeSemilengthNotRestricted (n : ℕ) :
    Fintype {w : SchroderWord // w.semilength = n ∧ ¬w.IsRestricted} :=
  Fintype.ofEquiv _ (Equiv.subtypeSubtypeEquivSubtypeInter
    (fun w : SchroderWord ↦ w.semilength = n) (fun w ↦ ¬w.IsRestricted))

/-- Total semilength weight of a Schröder unit list. -/
def schroderUnitWeight (L : List (Option SchroderWord)) : ℕ :=
  (L.map fun u : Option SchroderWord ↦ Option.elim u 1 (·.semilength + 1)).sum

@[simp] private lemma semilength_fromUnits_eq (L : List (Option SchroderWord)) :
    (SchroderWord.fromUnits L).semilength = schroderUnitWeight L :=
  SchroderWord.semilength_fromUnits L

@[simp] private lemma schroderUnitWeight_nil : schroderUnitWeight [] = 0 := rfl

@[simp] private lemma schroderUnitWeight_cons_none (L : List (Option SchroderWord)) :
    schroderUnitWeight (none :: L) = 1 + schroderUnitWeight L := rfl

@[simp] private lemma schroderUnitWeight_cons_some (σ : SchroderWord)
    (L : List (Option SchroderWord)) :
    schroderUnitWeight (some σ :: L) = (σ.semilength + 1) + schroderUnitWeight L := rfl

@[simp] private lemma schroderUnitWeight_append (L₁ L₂ : List (Option SchroderWord)) :
    schroderUnitWeight (L₁ ++ L₂) = schroderUnitWeight L₁ + schroderUnitWeight L₂ := by
  simp [schroderUnitWeight]

@[simp] private lemma schroderUnitWeight_equivUnits (w : SchroderWord) :
    schroderUnitWeight (SchroderWord.equivUnits w) = w.semilength := by
  rw [← semilength_fromUnits_eq, SchroderWord.fromUnits_equivUnits]

/-- Equivalence between Schröder words of semilength `n` and unit lists of total weight `n`. -/
def schroderWordEquivUnitList (n : ℕ) :
    {w : SchroderWord // w.semilength = n} ≃
      {L : List (Option SchroderWord) // schroderUnitWeight L = n} :=
  ⟨fun w ↦ ⟨SchroderWord.equivUnits w.1, by simp [w.2]⟩,
    fun L ↦ ⟨SchroderWord.fromUnits L.1, by simp [L.2]⟩,
    fun w ↦ by ext1; simp, fun L ↦ by ext1; simp⟩

/-- First-return decomposition equivalence for Schröder words of semilength `n + 1`. -/
def schroderWordFirstReturnEquiv (n : ℕ) :
    {w : SchroderWord // w.semilength = n + 1} ≃
      {w : SchroderWord // w.semilength = n} ⊕
        Σ i : Fin (n + 1),
          {u : SchroderWord // u.semilength = i.val} ×
            {v : SchroderWord // v.semilength = n - i.val} :=
  (schroderWordEquivUnitList (n + 1)).trans <|
    ({ toFun := fun
        | ⟨[], h⟩ => absurd h (by simp)
        | ⟨none :: t, h⟩ => Sum.inl ⟨t, by simp at h; omega⟩
        | ⟨some σ :: t, h⟩ =>
          have hsum : σ.semilength + 1 + schroderUnitWeight t = n + 1 := by simpa using h
          let i : Fin (n + 1) := ⟨σ.semilength, by omega⟩
          have hi : i.val = σ.semilength := rfl
          Sum.inr ⟨i, (⟨σ, hi.symm⟩, ⟨t, by omega⟩)⟩
       invFun := fun
        | Sum.inl ⟨t, ht⟩ => ⟨none :: t, by simp [ht, add_comm]⟩
        | Sum.inr ⟨i, (⟨σ, hσ⟩, ⟨t, ht⟩)⟩ =>
          have hi : i.val ≤ n := Nat.lt_succ_iff.mp i.isLt
          ⟨some σ :: t, by simp [hσ, ht]; omega⟩
       left_inv := fun L ↦ by rcases L with ⟨_ | ⟨_ | σ, t⟩, h⟩ <;> [simp at h; rfl; rfl]
       right_inv := fun x ↦ by
        rcases x with ⟨t, ht⟩ | ⟨⟨i, hi⟩, ⟨σ, hσ⟩, ⟨t, ht⟩⟩
        · rfl
        · dsimp only at hσ; subst hσ; rfl } :
      {L : List (Option SchroderWord) // schroderUnitWeight L = n + 1} ≃
        {L : List (Option SchroderWord) // schroderUnitWeight L = n} ⊕
          Σ i : Fin (n + 1),
            {u : SchroderWord // u.semilength = i.val} ×
              {L : List (Option SchroderWord) // schroderUnitWeight L = n - i.val}).trans <|
      Equiv.sumCongr (schroderWordEquivUnitList n).symm <|
        Equiv.sigmaCongrRight fun i ↦
          Equiv.prodCongr (Equiv.refl _) (schroderWordEquivUnitList (n - i.val)).symm

/-- The number of Schröder words of semilength `n` equals `Nat.largeSchroder n`. -/
theorem card_schroderWord_semilength (n : ℕ) :
    Fintype.card {w : SchroderWord // w.semilength = n} = Nat.largeSchroder n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases n with _ | m
    · rw [Nat.largeSchroder]
      exact (Fintype.card_eq_one_iff (α := {w : SchroderWord // w.semilength = 0})).mpr
        ⟨⟨0, rfl⟩, fun ⟨w, hw⟩ ↦ Subtype.ext ((SchroderWord.semilength_eq_zero_iff w).mp hw)⟩
    · rw [Fintype.card_congr (schroderWordFirstReturnEquiv m), Fintype.card_sum,
        Fintype.card_sigma, Nat.largeSchroder]
      simp only [Fintype.card_prod, ih m (Nat.lt_succ_self m)]
      refine congrArg (Nat.largeSchroder m + ·) (Finset.sum_congr rfl fun i _ ↦ ?_)
      rw [ih i.val i.isLt, ih (m - i.val) (by omega)]

/-- Split a unit list at its first `none` entry into the prefix of `some` entries and the suffix
after that `none`. -/
def splitFirstNone :
    List (Option SchroderWord) → List (Option SchroderWord) × List (Option SchroderWord)
  | [] => ([], [])
  | none :: t => ([], t)
  | some σ :: t => let res := splitFirstNone t; (some σ :: res.1, res.2)

private lemma splitFirstNone_fst_isSome (L : List (Option SchroderWord)) :
    ∀ u ∈ (splitFirstNone L).1, u.isSome := by
  induction L with
  | nil => simp [splitFirstNone]
  | cons u t ih =>
    cases u with
    | none => simp [splitFirstNone]
    | some σ =>
      intro x hx; rcases List.mem_cons.mp hx with rfl | hx
      · simp
      · exact ih x hx

private lemma splitFirstNone_spec {L : List (Option SchroderWord)} (h : ¬ ∀ u ∈ L, u.isSome) :
    L = (splitFirstNone L).1 ++ none :: (splitFirstNone L).2 := by
  induction L with
  | nil => simp at h
  | cons u t ih =>
    cases u with
    | none => simp [splitFirstNone]
    | some σ =>
      simp only [List.mem_cons, forall_eq_or_imp, Option.isSome_some, true_and] at h
      rw [splitFirstNone]; dsimp only; rw [List.cons_append, ← ih h]

private lemma splitFirstNone_append_none {L₁ L₂ : List (Option SchroderWord)}
    (h₁ : ∀ u ∈ L₁, u.isSome) : splitFirstNone (L₁ ++ none :: L₂) = (L₁, L₂) := by
  induction L₁ with
  | nil => simp [splitFirstNone]
  | cons u t ih =>
    obtain ⟨σ, rfl⟩ := Option.isSome_iff_exists.mp (h₁ u (by simp))
    rw [List.cons_append, splitFirstNone, ih (fun x hx ↦ h₁ x (by simp [hx]))]

/-- Equivalence between Schröder words of semilength `n` satisfying `P` and unit lists of weight
`n` satisfying the corresponding unit-list predicate `Q`. -/
def schroderRestrictedUnitListEquiv (n : ℕ) (P : SchroderWord → Prop)
    (Q : List (Option SchroderWord) → Prop) (hPQ : ∀ L, P (SchroderWord.fromUnits L) ↔ Q L) :
    {w : SchroderWord // w.semilength = n ∧ P w} ≃
      {L : List (Option SchroderWord) // schroderUnitWeight L = n ∧ Q L} where
  toFun w := ⟨SchroderWord.equivUnits w.1, by simp [w.2.1],
    (hPQ (SchroderWord.equivUnits w.1)).mp (by rw [SchroderWord.fromUnits_equivUnits]; exact w.2.2)⟩
  invFun L := ⟨SchroderWord.fromUnits L.1, by simp [L.2.1], (hPQ L.1).mpr L.2.2⟩
  left_inv w := by ext1; exact SchroderWord.equivUnits.symm_apply_apply w.1
  right_inv L := by ext1; exact SchroderWord.equivUnits.apply_symm_apply L.1

/-- Explicit first-low-flat / last-unit bijection between unrestricted (non-restricted) and
restricted Schröder words of semilength `n ≥ 1`. -/
def unrestrictedVsRestrictedSchroderEquiv {n : ℕ} (hn : 1 ≤ n) :
    {w : SchroderWord // w.semilength = n ∧ ¬w.IsRestricted} ≃
      {w : SchroderWord // w.semilength = n ∧ w.IsRestricted} :=
  (schroderRestrictedUnitListEquiv n (fun w ↦ ¬w.IsRestricted)
    (fun L ↦ ¬ ∀ u ∈ L, u.isSome)
    (fun L ↦ not_congr (SchroderWord.isRestricted_fromUnits_iff L))).trans <|
    ({ toFun := fun L ↦
        let res := splitFirstNone L.1
        ⟨res.1 ++ [some (SchroderWord.fromUnits res.2)], by
          have hw := L.2.1; nth_rw 1 [splitFirstNone_spec L.2.2] at hw
          dsimp only [res] at hw ⊢
          simp only [schroderUnitWeight_append, schroderUnitWeight_cons_none,
            schroderUnitWeight_cons_some, schroderUnitWeight_nil, add_zero,
            semilength_fromUnits_eq] at hw ⊢; omega,
          fun u hu ↦ by
            rcases List.mem_append.mp hu with hu | hu
            · exact splitFirstNone_fst_isSome L.1 u hu
            · rw [List.mem_singleton] at hu; subst hu; simp⟩
       invFun := fun L ↦
        have hne : L.1 ≠ [] := by intro h; have hw := L.2.1; rw [h] at hw; simp at hw; omega
        let last := L.1.getLast hne
        have hlast_some : last.isSome := L.2.2 last (List.getLast_mem hne)
        let σ := last.get hlast_some
        ⟨L.1.dropLast ++ none :: SchroderWord.equivUnits σ, by
          have hw := L.2.1
          nth_rw 1 [(List.dropLast_append_getLast hne).symm] at hw
          have hlast_eq : L.1.getLast hne = some σ := (Option.some_get hlast_some).symm
          rw [hlast_eq] at hw
          have hσ_w : schroderUnitWeight (SchroderWord.equivUnits σ) = σ.semilength := by simp
          simp only [schroderUnitWeight_append, schroderUnitWeight_cons_none,
            schroderUnitWeight_cons_some, schroderUnitWeight_nil, add_zero, hσ_w] at hw ⊢; omega,
          fun hall ↦ by have hn := hall none (by simp); simp at hn⟩
       left_inv := fun L ↦ by
        ext1; dsimp only
        simp only [ne_eq, List.cons_ne_self, not_false_eq_true, List.dropLast_append_of_ne_nil,
          List.dropLast_singleton, List.append_nil, List.getLast_append_of_ne_nil,
          List.getLast_singleton, Option.get_some, SchroderWord.equivUnits_fromUnits]
        exact (splitFirstNone_spec L.2.2).symm
       right_inv := fun L ↦ by
        ext1; dsimp only
        have hne : L.1 ≠ [] := by intro h; have hw := L.2.1; rw [h] at hw; simp at hw; omega
        rw [splitFirstNone_append_none (fun u hu ↦ L.2.2 u (List.mem_of_mem_dropLast hu))]
        simp [List.dropLast_append_getLast hne] } :
      {L : List (Option SchroderWord) // schroderUnitWeight L = n ∧ ¬ ∀ u ∈ L, u.isSome} ≃
        {L : List (Option SchroderWord) // schroderUnitWeight L = n ∧ ∀ u ∈ L, u.isSome}).trans <|
      (schroderRestrictedUnitListEquiv n SchroderWord.IsRestricted
        (fun L ↦ ∀ u ∈ L, u.isSome) SchroderWord.isRestricted_fromUnits_iff).symm

/-- The number of restricted (low-flat-free) Schröder words of semilength `n` equals
`Nat.smallSchroder (n + 1)`. -/
theorem card_restrictedSchroderWord_semilength (n : ℕ) :
    Fintype.card {w : SchroderWord // w.semilength = n ∧ w.IsRestricted} =
      Nat.smallSchroder (n + 1) := by
  rcases n with _ | m
  · let _ : Unique {w : SchroderWord // w.semilength = 0 ∧ w.IsRestricted} :=
      { default := ⟨0, rfl, SchroderWord.isRestricted_zero⟩
        uniq := fun ⟨w, hw, _⟩ ↦ Subtype.ext ((SchroderWord.semilength_eq_zero_iff w).mp hw) }
    exact Fintype.card_unique
  · have e : {w : SchroderWord // w.semilength = m + 1} ≃
        {w : SchroderWord // w.semilength = m + 1 ∧ w.IsRestricted} ⊕
          {w : SchroderWord // w.semilength = m + 1 ∧ ¬w.IsRestricted} :=
      { toFun := fun w ↦
          if h : w.1.IsRestricted then Sum.inl ⟨w.1, w.2, h⟩ else Sum.inr ⟨w.1, w.2, h⟩
        invFun := Sum.elim (fun w ↦ ⟨w.1, w.2.1⟩) (fun w ↦ ⟨w.1, w.2.1⟩)
        left_inv := fun w ↦ by by_cases h : w.1.IsRestricted <;> simp [h]
        right_inv := fun | Sum.inl ⟨_, _, h2⟩ => by simp [h2] | Sum.inr ⟨_, _, h2⟩ => by simp [h2] }
    have hsplit := Fintype.card_congr e; rw [Fintype.card_sum] at hsplit
    have heq := Fintype.card_congr
      (unrestrictedVsRestrictedSchroderEquiv (n := m + 1) (Nat.succ_pos m))
    have htwo := Nat.two_mul_smallSchroder_succ (by omega : m + 1 ≠ 0)
    rw [card_schroderWord_semilength (m + 1), heq, ← htwo] at hsplit; omega

end Combinatorics

namespace Combinatorics

/-- Exact count `S_2 = 6` of Schröder words of semilength `2`. -/
theorem card_schroderWord_semilength_two :
    Fintype.card {w : SchroderWord // w.semilength = 2} = 6 := by
  rw [card_schroderWord_semilength, Nat.largeSchroder_two]

/-- Exact count `s_2 = 3` of restricted (low-flat-free) Schröder words of semilength `2`. -/
theorem card_restrictedSchroderWord_semilength_two :
    Fintype.card {w : SchroderWord // w.semilength = 2 ∧ w.IsRestricted} = 3 := by
  rw [card_restrictedSchroderWord_semilength]
  have h := Nat.two_mul_smallSchroder_succ (by decide : 2 ≠ 0)
  rw [Nat.largeSchroder_two] at h; omega

/-- Concrete witnesses exhibiting all six Schröder words of semilength `2` partitioned into three
restricted (low-flat-free) and three unrestricted words. -/
theorem exists_restricted_and_unrestricted_schroder_two :
    ∃ r₁ r₂ r₃ u₁ u₂ u₃ : {w : SchroderWord // w.semilength = 2}, r₁.1.IsRestricted ∧
      r₂.1.IsRestricted ∧ r₃.1.IsRestricted ∧ ¬u₁.1.IsRestricted ∧ ¬u₂.1.IsRestricted ∧
      ¬u₃.1.IsRestricted ∧
      ({r₁, r₂, r₃, u₁, u₂, u₃} : Finset {w : SchroderWord // w.semilength = 2}).card = 6 :=
  ⟨⟨(0 : SchroderWord).nest + (0 : SchroderWord).nest, by decide⟩, ⟨SchroderWord.flatStep.nest,
    by decide⟩, ⟨(0 : SchroderWord).nest.nest, by decide⟩, ⟨SchroderWord.flatStep +
    SchroderWord.flatStep, by decide⟩, ⟨SchroderWord.flatStep + (0 : SchroderWord).nest, by decide⟩,
    ⟨(0 : SchroderWord).nest + SchroderWord.flatStep, by decide⟩, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide⟩

end Combinatorics
