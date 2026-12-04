module

public import PaperLib.Computability.Complexity.PolynomialDelay
public import PaperLib.Computability.Complexity.PolynomialHierarchy
public import Mathlib.Data.Set.Card

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Basic.Finite.Sum

/-!
# Polynomial-Delay, Polynomial-Space, and Output-Polynomial Time Enumeration

This module formalizes incremental Turing-machine-grounded (`Turing.FinTM2`) enumeration
complexity in the sense of Johnson, Yannakakis, and Papadimitriou (1988) over finite-alphabet
list encodings:

1. **Finite-alphabet `Option` list encodings** (`PaperLib.Computability.encodeOptionList`) and
   polynomial-time constructors, discriminators, projections, and fiberwise `Option.map`
   combinators (`PaperLib.Computability.computableInPolyTime_option_map`).
2. **Incremental enumeration traces and state trajectories** (`PaperLib.Computability.enumRunAux`,
   `PaperLib.Computability.enumStateAt`) driven by a step function
   `step : α × Option (List Bool) → Option (β × List Bool)`.
3. **Polynomial-delay and polynomial-space enumeration**
   (`PaperLib.Computability.HasPolyDelayPolySpaceEnum`), uniform `FinTM2` per-step delay and total
   multi-stack space bounds
   (`PaperLib.Computability.HasPolyDelayPolySpaceEnum.exists_tm2_delay_and_space_bounds`),
   **output-polynomial time enumeration** (`PaperLib.Computability.HasOutputPolyTimeEnum`), the
   inclusion `PaperLib.Computability.HasPolyDelayPolySpaceEnum.hasOutputPolyTimeEnum`,
   compatibility with `Computability.PolyDelayEnumerable`
   (`PaperLib.Computability.HasPolyDelayPolySpaceEnum.polyDelayEnumerable`), **bijective
   polynomial-time transfer**
   (`PaperLib.Computability.HasPolyDelayPolySpaceEnum.of_polyTime_bijOn`), and non-vacuity
   benchmarks (`PaperLib.Computability.hasPolyDelayPolySpaceEnum_empty`,
   `PaperLib.Computability.hasPolyDelayPolySpaceEnum_singleton`).

## Main declarations

- `PaperLib.Computability.encodeOptionList`, `PaperLib.Computability.encodeOptionList_def`,
  `PaperLib.Computability.encodeOptionList_none`, `PaperLib.Computability.encodeOptionList_some`,
  `PaperLib.Computability.length_encodeOptionList_none`,
  `PaperLib.Computability.length_encodeOptionList_some`,
  `PaperLib.Computability.encodeOptionList_injective`,
  `PaperLib.Computability.computableInPolyTime_none_optionList`,
  `PaperLib.Computability.computableInPolyTime_some_optionList`,
  `PaperLib.Computability.computableInPolyTime_isSome_optionList`,
  `PaperLib.Computability.computableInPolyTime_getD_optionList_bool`,
  `PaperLib.Computability.computableInPolyTime_option_map`: finite-alphabet list encoding of
  `Option α` and polynomial-time `Option` combinators.
- `PaperLib.Computability.enumRunAux`, `PaperLib.Computability.enumRunAux_def`,
  `PaperLib.Computability.enumRunAux_zero`, `PaperLib.Computability.enumRunAux_succ`,
  `PaperLib.Computability.enumStateAt`, `PaperLib.Computability.enumStateAt_def`,
  `PaperLib.Computability.enumStateAt_zero`, `PaperLib.Computability.enumStateAt_succ`,
  `PaperLib.Computability.enumStateAt_of_le_of_eq_none`: incremental output list and state
  trajectory of an enumeration step function.
- `PaperLib.Computability.HasPolyDelayPolySpaceEnum`,
  `PaperLib.Computability.hasPolyDelayPolySpaceEnum_def`,
  `PaperLib.Computability.hasPolyDelayPolySpaceEnum_iff`,
  `PaperLib.Computability.HasPolyDelayPolySpaceEnum.finite`,
  `PaperLib.Computability.HasPolyDelayPolySpaceEnum.exists_tm2_delay_and_space_bounds`,
  `PaperLib.Computability.HasPolyDelayPolySpaceEnum.polyDelayEnumerable`: polynomial-delay and
  polynomial-space enumeration, uniform `FinTM2` delay/working-space bounds, and bridge to
  `Computability.PolyDelayEnumerable`.
- `PaperLib.Computability.HasOutputPolyTimeEnum`,
  `PaperLib.Computability.hasOutputPolyTimeEnum_def`,
  `PaperLib.Computability.hasOutputPolyTimeEnum_iff`,
  `PaperLib.Computability.HasOutputPolyTimeEnum.finite`,
  `PaperLib.Computability.HasPolyDelayPolySpaceEnum.hasOutputPolyTimeEnum`: output-polynomial time
  enumeration and inclusion from polynomial-delay polynomial-space enumeration.
- `PaperLib.Computability.HasPolyDelayPolySpaceEnum.of_polyTime_bijOn`,
  `PaperLib.Computability.hasPolyDelayPolySpaceEnum_empty`,
  `PaperLib.Computability.hasPolyDelayPolySpaceEnum_singleton`: closure under polynomial-time input
  reductions with fiberwise bijective post-processing and base-case witnesses.
-/

public section

namespace PaperLib.Computability

open _root_.Computability

/-! ### 1. Finite-Alphabet `Option` List Encoding and Polynomial-Time Combinators -/

/-- Canonical finite-alphabet list encoding of `Option α` over `Bool ⊕ αΓ`: `none` is encoded as
`[Sum.inl false]` and `some x` is encoded as `Sum.inl true :: (ea x).map Sum.inr`. -/
@[expose]
def encodeOptionList {α αΓ : Type*} (ea : α → List αΓ) : Option α → List (Bool ⊕ αΓ)
  | none => [Sum.inl false]
  | some x => Sum.inl true :: (ea x).map Sum.inr

/-- Definitional unfolding of `PaperLib.Computability.encodeOptionList`. -/
lemma encodeOptionList_def {α αΓ : Type*} (ea : α → List αΓ) (o : Option α) :
    encodeOptionList ea o =
      match o with
      | none => [Sum.inl false]
      | some x => Sum.inl true :: (ea x).map Sum.inr := by
  cases o <;> rfl

/-- Encoding of `none` under `PaperLib.Computability.encodeOptionList`. -/
@[simp, grind =]
lemma encodeOptionList_none {α αΓ : Type*} (ea : α → List αΓ) :
    encodeOptionList ea none = [Sum.inl false] := by rfl

/-- Encoding of `some x` under `PaperLib.Computability.encodeOptionList`. -/
@[simp, grind =]
lemma encodeOptionList_some {α αΓ : Type*} (ea : α → List αΓ) (x : α) :
    encodeOptionList ea (some x) = Sum.inl true :: (ea x).map Sum.inr := by rfl

/-- The encoding length of `none` under `encodeOptionList ea` is `1`. -/
lemma length_encodeOptionList_none {α αΓ : Type*} (ea : α → List αΓ) :
    (encodeOptionList ea none).length = 1 := by rfl

/-- The encoding length of `some x` under `encodeOptionList ea` is `(ea x).length + 1`. -/
lemma length_encodeOptionList_some {α αΓ : Type*} (ea : α → List αΓ) (x : α) :
    (encodeOptionList ea (some x)).length = (ea x).length + 1 := by simp

/-- `encodeOptionList ea` is injective whenever `ea` is injective. -/
theorem encodeOptionList_injective {α αΓ : Type*} {ea : α → List αΓ}
    (hea : Function.Injective ea) : Function.Injective (encodeOptionList ea) := by
  intro o₁ o₂ h
  cases o₁ <;> cases o₂
  · rfl
  · simp at h
  · simp at h
  · simp only [encodeOptionList_some, List.cons.injEq, true_and] at h
    exact congrArg some (hea (List.map_injective_iff.mpr Sum.inr_injective h))

/-- Every constant `none` map `fun _ : α ↦ (none : Option β)` is computable in polynomial time
over any finite input alphabet `αΓ`. -/
theorem computableInPolyTime_none_optionList {α β αΓ βΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    ComputableInPolyTime ea (encodeOptionList eb) (fun _ ↦ none) :=
  computableInPolyTime_const ea (encodeOptionList eb) none

private lemma computableInPolyTime_of_encode_eq {α β γ αΓ βΓ : Type}
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List βΓ} {f : α → β} {g : α → γ}
    (hf : ComputableInPolyTime ea eb f) (heq : ∀ x, ec (g x) = eb (f x)) :
    ComputableInPolyTime ea ec g := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  exact computableInPolyTime_iff.mpr
    ⟨{ M with outputsFun := fun a ↦ by simpa only [heq a] using M.outputsFun a }⟩

private lemma filterMap_getLeft_encodeOptionList {α αΓ : Type*} (ea : α → List αΓ)
    (o : Option α) :
    (encodeOptionList ea o).filterMap Sum.getLeft? = [o.isSome] := by
  cases o with
  | none => rfl
  | some x =>
    change true :: ((ea x).map Sum.inr).filterMap Sum.getLeft? = [true]
    suffices h : ∀ L : List αΓ, (L.map (Sum.inr : αΓ → Bool ⊕ αΓ)).filterMap Sum.getLeft? = [] by
      rw [h]
    intro L
    induction L with
    | nil => rfl
    | cons _ _ ih => exact ih

private lemma filterMap_getRight_encodeOptionList_some {α αΓ : Type*} (ea : α → List αΓ)
    (x : α) :
    (encodeOptionList ea (some x)).filterMap Sum.getRight? = ea x := by
  change ((ea x).map Sum.inr).filterMap Sum.getRight? = ea x
  induction ea x with
  | nil => rfl
  | cons a _ ih => exact congrArg (a :: ·) ih

/-- The constructor `Option.some : α → Option α` is computable in polynomial time over any finite
alphabet `αΓ`. -/
theorem computableInPolyTime_some_optionList {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) :
    ComputableInPolyTime ea (encodeOptionList ea) Option.some :=
  computableInPolyTime_of_encode_eq
    ((computableInPolyTime_const ea encodeBool true).prodMk (computableInPolyTime_id ea))
    fun x ↦ by rw [encodeOptionList_some, encodeProdList_apply]; rfl

/-- The discriminator `Option.isSome : Option α → Bool` is computable in polynomial time over any
finite alphabet `αΓ`. -/
theorem computableInPolyTime_isSome_optionList {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) :
    ComputableInPolyTime (encodeOptionList ea) encodeBool Option.isSome :=
  (computableInPolyTime_filterMap (Sum.getLeft? : Bool ⊕ αΓ → Option Bool)).reencode fun o ↦
    (filterMap_getLeft_encodeOptionList ea o).symm

/-- Extracting the payload `fun o ↦ o.getD []` from `Option (List Bool)` is computable in
polynomial time. -/
theorem computableInPolyTime_getD_optionList_bool :
    ComputableInPolyTime (encodeOptionList (id : List Bool → List Bool))
      (id : List Bool → List Bool) (fun o ↦ o.getD []) :=
  (computableInPolyTime_filterMap (Sum.getRight? : Bool ⊕ Bool → Option Bool)).reencode fun
    | none => rfl
    | some s => (filterMap_getRight_encodeOptionList_some id s).symm

private lemma computableInPolyTime_getD_optionList {β βΓ : Type} [Finite βΓ]
    (eb : β → List βΓ) (b₀ : β) :
    ComputableInPolyTime (encodeOptionList eb) eb (fun o ↦ o.getD b₀) := by
  have hc : ComputableInPolyTime (id : List (Bool ⊕ βΓ) → List (Bool ⊕ βΓ)) encodeBool
      (fun L ↦ (L.filterMap Sum.getLeft?).headD false) :=
    (computableInPolyTime_filterMap (Sum.getLeft? : Bool ⊕ βΓ → Option Bool)).comp
      computableInPolyTime_list_headD
  have hsome : ComputableInPolyTime (id : List (Bool ⊕ βΓ) → List (Bool ⊕ βΓ))
      (id : List βΓ → List βΓ) (List.filterMap Sum.getRight?) :=
    computableInPolyTime_filterMap (Sum.getRight? : Bool ⊕ βΓ → Option βΓ)
  have hnone : ComputableInPolyTime (id : List (Bool ⊕ βΓ) → List (Bool ⊕ βΓ))
      (id : List βΓ → List βΓ) (fun _ ↦ eb b₀) :=
    computableInPolyTime_const (id : List (Bool ⊕ βΓ) → List (Bool ⊕ βΓ))
      (id : List βΓ → List βΓ) (eb b₀)
  refine (hc.ite hsome hnone).reencode fun o ↦ ?_
  cases o with
  | none => rfl
  | some b =>
    change eb b =
      if ((encodeOptionList eb (some b)).filterMap Sum.getLeft?).headD false then
        (encodeOptionList eb (some b)).filterMap Sum.getRight?
      else eb b₀
    rw [filterMap_getLeft_encodeOptionList, filterMap_getRight_encodeOptionList_some]
    rfl

/-- Parameterized `Option.map` in polynomial time: if `f : α × β → γ` is computable in polynomial
time under `encodeProdList ea eb` and `ec`, then `(a, o) ↦ o.map (fun b ↦ f (a, b))` is computable
in polynomial time under `encodeProdList ea (encodeOptionList eb)` and `encodeOptionList ec`. -/
theorem computableInPolyTime_option_map {α β γ αΓ βΓ γΓ : Type}
    [Finite αΓ] [Finite βΓ] [Finite γΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} {ec : γ → List γΓ} {f : α × β → γ}
    (hf : ComputableInPolyTime (encodeProdList ea eb) ec f) :
    ComputableInPolyTime (encodeProdList ea (encodeOptionList eb)) (encodeOptionList ec)
      (fun p ↦ p.2.map (fun b ↦ f (p.1, b))) := by
  let encIn := encodeProdList ea (encodeOptionList eb)
  by_cases hβ : Nonempty β
  · let b₀ : β := Classical.choice hβ
    have hc : ComputableInPolyTime encIn encodeBool (fun p ↦ p.2.isSome) :=
      (computableInPolyTime_snd ea (encodeOptionList eb)).comp
        (computableInPolyTime_isSome_optionList eb)
    have hpair : ComputableInPolyTime encIn (encodeProdList ea eb)
        (fun p ↦ (p.1, p.2.getD b₀)) :=
      (computableInPolyTime_fst ea (encodeOptionList eb)).prodMk
        ((computableInPolyTime_snd ea (encodeOptionList eb)).comp
          (computableInPolyTime_getD_optionList eb b₀))
    have htrue : ComputableInPolyTime encIn (encodeOptionList ec)
        (fun p ↦ some (f (p.1, p.2.getD b₀))) :=
      (hpair.comp hf).comp (computableInPolyTime_some_optionList ec)
    have hfalse : ComputableInPolyTime encIn (encodeOptionList ec) (fun _ ↦ none) :=
      computableInPolyTime_none_optionList encIn ec
    refine (hc.ite htrue hfalse).of_eq fun ⟨a, o⟩ ↦ ?_
    cases o <;> rfl
  · refine (computableInPolyTime_none_optionList encIn ec).of_eq fun ⟨_, o⟩ ↦ ?_
    cases o with
    | none => rfl
    | some b => exact (hβ ⟨b⟩).elim

/-! ### 2. Incremental Enumeration Trace and State Trajectory -/

/-- Bounded incremental execution of an enumeration step function `step` on input `x` from initial
state `st` for at most `k` transitions, collecting emitted elements in order until `step` returns
`none` or the transition budget `k` is exhausted. -/
@[expose]
def enumRunAux {α β : Type*} (step : α × Option (List Bool) → Option (β × List Bool)) (x : α) :
    ℕ → Option (List Bool) → List β
  | 0, _ => []
  | k + 1, st =>
    match step (x, st) with
    | none => []
    | some (y, s') => y :: enumRunAux step x k (some s')

/-- Definitional unfolding of `PaperLib.Computability.enumRunAux`. -/
lemma enumRunAux_def {α β : Type*} (step : α × Option (List Bool) → Option (β × List Bool))
    (x : α) (k : ℕ) (st : Option (List Bool)) :
    enumRunAux step x k st =
      match k with
      | 0 => []
      | k' + 1 =>
        match step (x, st) with
        | none => []
        | some (y, s') => y :: enumRunAux step x k' (some s') := by
  cases k <;> rfl

/-- Zero transition budget produces the empty output list. -/
@[simp, grind =]
lemma enumRunAux_zero {α β : Type*} (step : α × Option (List Bool) → Option (β × List Bool))
    (x : α) (st : Option (List Bool)) :
    enumRunAux step x 0 st = [] := by rfl

/-- Single-step unfolding of `PaperLib.Computability.enumRunAux` at budget `k + 1`. -/
@[simp, grind =]
lemma enumRunAux_succ {α β : Type*} (step : α × Option (List Bool) → Option (β × List Bool))
    (x : α) (k : ℕ) (st : Option (List Bool)) :
    enumRunAux step x (k + 1) st =
      match step (x, st) with
      | none => []
      | some (y, s') => y :: enumRunAux step x k (some s') := by rfl

/-- Live state of an incremental enumerator `step` on input `x` prior to transition `k`:
`some none` at `k = 0`, `some (some s)` when active with binary memory state `s`, and `none` once
the enumerator has halted. -/
@[expose]
def enumStateAt {α β : Type*} (step : α × Option (List Bool) → Option (β × List Bool)) (x : α) :
    ℕ → Option (Option (List Bool))
  | 0 => some none
  | k + 1 => (enumStateAt step x k).bind fun st ↦ (step (x, st)).map fun p ↦ some p.2

/-- Definitional unfolding of `PaperLib.Computability.enumStateAt`. -/
lemma enumStateAt_def {α β : Type*} (step : α × Option (List Bool) → Option (β × List Bool))
    (x : α) (k : ℕ) :
    enumStateAt step x k =
      match k with
      | 0 => some none
      | k' + 1 => (enumStateAt step x k').bind fun st ↦ (step (x, st)).map fun p ↦ some p.2 := by
  cases k <;> rfl

/-- Initial live state `some none` at transition `0`. -/
@[simp, grind =]
lemma enumStateAt_zero {α β : Type*} (step : α × Option (List Bool) → Option (β × List Bool))
    (x : α) :
    enumStateAt step x 0 = some none := by rfl

/-- Single-step unfolding of `PaperLib.Computability.enumStateAt` at transition `k + 1`. -/
@[simp, grind =]
lemma enumStateAt_succ {α β : Type*} (step : α × Option (List Bool) → Option (β × List Bool))
    (x : α) (k : ℕ) :
    enumStateAt step x (k + 1) =
      (enumStateAt step x k).bind fun st ↦ (step (x, st)).map fun p ↦ some p.2 := by rfl

/-- Once `enumStateAt step x k` reaches `none` (halted), it remains `none` at all later steps
`k' ≥ k`. -/
theorem enumStateAt_of_le_of_eq_none {α β : Type*}
    {step : α × Option (List Bool) → Option (β × List Bool)} {x : α} {k k' : ℕ}
    (hk : enumStateAt step x k = none) (hle : k ≤ k') :
    enumStateAt step x k' = none := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  clear hle
  induction d with
  | zero => exact hk
  | succ d ih => rw [Nat.add_succ, enumStateAt_succ, ih]; rfl

private def enumStateFrom {α β : Type*} (step : α × Option (List Bool) → Option (β × List Bool))
    (x : α) (st₀ : Option (List Bool)) : ℕ → Option (Option (List Bool))
  | 0 => some st₀
  | k + 1 => (enumStateFrom step x st₀ k).bind fun st ↦ (step (x, st)).map fun p ↦ some p.2

private lemma enumStateFrom_none_eq {α β : Type*}
    (step : α × Option (List Bool) → Option (β × List Bool)) (x : α) (k : ℕ) :
    enumStateFrom step x none k = enumStateAt step x k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [enumStateFrom, ih]

private lemma enumStateFrom_shift {α β : Type*}
    (step : α × Option (List Bool) → Option (β × List Bool)) (x : α) (st : Option (List Bool))
    {y : β} {s' : List Bool} (hstep : step (x, st) = some (y, s')) (j : ℕ) :
    enumStateFrom step x st (j + 1) = enumStateFrom step x (some s') j := by
  induction j with
  | zero => simp [enumStateFrom, hstep]
  | succ j ih =>
    change (enumStateFrom step x st (j + 1)).bind _ = (enumStateFrom step x (some s') j).bind _
    rw [ih]

private lemma enumRunAux_exact_fuel {α β : Type*}
    (step : α × Option (List Bool) → Option (β × List Bool)) (x : α) :
    ∀ (fuel : ℕ) (st : Option (List Bool)),
      enumStateFrom step x st (fuel + 1) = none →
      let m := (enumRunAux step x fuel st).length
      enumStateFrom step x st (m + 1) = none ∧
        enumRunAux step x m st = enumRunAux step x fuel st ∧
        ∀ j ≤ m, ∃ st', enumStateFrom step x st j = some st'
  | 0, st, hnone => by
    refine ⟨hnone, rfl, fun j hj ↦ ?_⟩
    obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
    exact ⟨st, rfl⟩
  | k + 1, st, hnone => by
    rcases hstep : step (x, st) with _ | ⟨y, s'⟩
    · simp only [enumRunAux_succ, hstep, List.length_nil]
      refine ⟨by simp [enumStateFrom, hstep], rfl, fun j hj ↦ ?_⟩
      obtain rfl : j = 0 := Nat.eq_zero_of_le_zero hj
      exact ⟨st, rfl⟩
    · rw [enumStateFrom_shift step x st hstep (k + 1)] at hnone
      rcases enumRunAux_exact_fuel step x k (some s') hnone with ⟨hm_none, hm_run, hm_live⟩
      simp only [enumRunAux_succ, hstep, List.length_cons]
      refine ⟨?_, by rw [hm_run], fun j hj ↦ ?_⟩
      · rw [enumStateFrom_shift step x st hstep ((enumRunAux step x k (some s')).length + 1)]
        exact hm_none
      · cases j with
        | zero => exact ⟨st, rfl⟩
        | succ j' =>
          rw [enumStateFrom_shift step x st hstep j']
          exact hm_live j' (Nat.le_of_succ_le_succ hj)

/-! ### 3. Polynomial-Delay, Polynomial-Space, and Output-Polynomial Time Enumeration -/

/-- Polynomial-delay and polynomial-space enumeration in the sense of Johnson, Yannakakis, and
Papadimitriou (1988): a relation `R : α → Set β` is enumerable with polynomial delay and
polynomial space relative to `(ea, eb)` if there exist a state-length polynomial `spacePoly` and
a polynomial-time step function `step : α × Option (List Bool) → Option (β × List Bool)` such
that every reachable binary memory state `s` on `x` has length at most
`spacePoly.eval (ea x).length`, and on every `x : α` the trace from `none` halts without
duplicates with exact output set `R x`. -/
@[expose]
def HasPolyDelayPolySpaceEnum {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (R : α → Set β) : Prop :=
  ∃ (spacePoly : Polynomial ℕ) (step : α × Option (List Bool) → Option (β × List Bool)),
    ComputableInPolyTime (encodeProdList ea (encodeOptionList (id : List Bool → List Bool)))
      (encodeOptionList (encodeProdList eb (id : List Bool → List Bool))) step ∧
    (∀ x k s, enumStateAt step x k = some (some s) → s.length ≤ spacePoly.eval (ea x).length) ∧
    ∀ x, ∃ fuel : ℕ,
      enumStateAt step x (fuel + 1) = none ∧
      (enumRunAux step x fuel none).Nodup ∧
      {y : β | y ∈ enumRunAux step x fuel none} = R x

/-- Definitional unfolding of `PaperLib.Computability.HasPolyDelayPolySpaceEnum`. -/
lemma hasPolyDelayPolySpaceEnum_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (R : α → Set β) :
    HasPolyDelayPolySpaceEnum ea eb R =
      (∃ (spacePoly : Polynomial ℕ) (step : α × Option (List Bool) → Option (β × List Bool)),
        ComputableInPolyTime (encodeProdList ea (encodeOptionList (id : List Bool → List Bool)))
          (encodeOptionList (encodeProdList eb (id : List Bool → List Bool))) step ∧
        (∀ x k s, enumStateAt step x k = some (some s) →
          s.length ≤ spacePoly.eval (ea x).length) ∧
        ∀ x, ∃ fuel : ℕ,
          enumStateAt step x (fuel + 1) = none ∧
          (enumRunAux step x fuel none).Nodup ∧
          {y : β | y ∈ enumRunAux step x fuel none} = R x) := by rfl

/-- Equivalence characterization of `PaperLib.Computability.HasPolyDelayPolySpaceEnum`. -/
lemma hasPolyDelayPolySpaceEnum_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {R : α → Set β} :
    HasPolyDelayPolySpaceEnum ea eb R ↔
      ∃ (spacePoly : Polynomial ℕ) (step : α × Option (List Bool) → Option (β × List Bool)),
        ComputableInPolyTime (encodeProdList ea (encodeOptionList (id : List Bool → List Bool)))
          (encodeOptionList (encodeProdList eb (id : List Bool → List Bool))) step ∧
        (∀ x k s, enumStateAt step x k = some (some s) →
          s.length ≤ spacePoly.eval (ea x).length) ∧
        ∀ x, ∃ fuel : ℕ,
          enumStateAt step x (fuel + 1) = none ∧
          (enumRunAux step x fuel none).Nodup ∧
          {y : β | y ∈ enumRunAux step x fuel none} = R x := Iff.rfl

private lemma finite_of_list_eq {β : Type*} {L : List β} {S : Set β}
    (hS : {y : β | y ∈ L} = S) : S.Finite := by
  classical
  have hEq : S = (L.toFinset : Set β) := by
    ext y; rw [← hS]; simp
  exact hEq ▸ L.toFinset.finite_toSet

private lemma ncard_eq_length_of_nodup {β : Type*} {L : List β} {S : Set β}
    (hnodup : L.Nodup) (hS : {y : β | y ∈ L} = S) : S.ncard = L.length := by
  classical
  have hEq : S = (L.toFinset : Set β) := by
    ext y; rw [← hS]; simp
  rw [hEq, Set.ncard_coe_finset, List.toFinset_card_of_nodup hnodup]

/-- Every relation admitting polynomial-delay and polynomial-space enumeration has finite fibers
`R x` for all `x : α`. -/
theorem HasPolyDelayPolySpaceEnum.finite {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {R : α → Set β} (h : HasPolyDelayPolySpaceEnum ea eb R) (x : α) : (R x).Finite := by
  rcases h with ⟨_, _, _, _, hfin⟩
  rcases hfin x with ⟨_, _, _, hR⟩
  exact finite_of_list_eq hR

/-- Uniform `FinTM2` per-step polynomial delay and polynomial total multi-stack working-space
bounds: if `R` satisfies `HasPolyDelayPolySpaceEnum ea eb R`, there exist polynomials
`spacePoly`, `delayPoly`, and `workSpacePoly`, an enumerator `step`, and a `FinTM2` machine `M`
computing `step` such that on every input `x` and every live state `st`
(`enumStateAt step x k = some st`), `M` halts within `delayPoly.eval (ea x).length` steps and
uses at most `workSpacePoly.eval (ea x).length` total stack space across all stacks. -/
theorem HasPolyDelayPolySpaceEnum.exists_tm2_delay_and_space_bounds
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {R : α → Set β}
    (h : HasPolyDelayPolySpaceEnum ea eb R) :
    ∃ (spacePoly delayPoly workSpacePoly : Polynomial ℕ)
      (step : α × Option (List Bool) → Option (β × List Bool))
      (M : Turing.TM2ComputableInPolyTime
        (encodeProdList ea (encodeOptionList (id : List Bool → List Bool)))
        (encodeOptionList (encodeProdList eb (id : List Bool → List Bool))) step),
      (∀ x k s, enumStateAt step x k = some (some s) →
        s.length ≤ spacePoly.eval (ea x).length) ∧
      (∀ (x : α) (k : ℕ) (st : Option (List Bool)),
        enumStateAt step x k = some st →
        Nonempty (Turing.TM2OutputsInTime M.tm
          ((encodeProdList ea (encodeOptionList (id : List Bool → List Bool)) (x, st)).map
            M.inputAlphabet.invFun)
          (some ((encodeOptionList (encodeProdList eb (id : List Bool → List Bool))
            (step (x, st))).map M.outputAlphabet.invFun))
          (delayPoly.eval (ea x).length)) ∧
        Turing.TM2OutputsInSpace M.tm
          ((encodeProdList ea (encodeOptionList (id : List Bool → List Bool)) (x, st)).map
            M.inputAlphabet.invFun)
          (some ((encodeOptionList (encodeProdList eb (id : List Bool → List Bool))
            (step (x, st))).map M.outputAlphabet.invFun))
          (workSpacePoly.eval (ea x).length)) ∧
      ∀ x, ∃ fuel : ℕ,
        enumStateAt step x (fuel + 1) = none ∧
        (enumRunAux step x fuel none).Nodup ∧
        {y : β | y ∈ enumRunAux step x fuel none} = R x := by
  rcases h with ⟨spacePoly, step, hstepP, hspace, hcomplete⟩
  rcases computableInPolyTime_iff.mp hstepP with ⟨M⟩
  let inBoundPoly : Polynomial ℕ := Polynomial.X + spacePoly + Polynomial.C 1
  let delayPoly : Polynomial ℕ := M.time.comp inBoundPoly
  let workSpacePoly : Polynomial ℕ :=
    inBoundPoly + delayPoly * Polynomial.C M.tm.stepPushBound
  refine ⟨spacePoly, delayPoly, workSpacePoly, step, M, hspace, fun x k st hst ↦ ?_, hcomplete⟩
  have hin_le :
      (encodeProdList ea (encodeOptionList (id : List Bool → List Bool)) (x, st)).length ≤
        inBoundPoly.eval (ea x).length := by
    rw [length_encodeProdList]
    simp only [inBoundPoly, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    cases st with
    | none => simp
    | some s =>
      have hs := hspace x k s hst
      simp only [encodeOptionList_some, id_eq, List.length_cons, List.length_map]; omega
  have htime_le :
      M.time.eval
          (encodeProdList ea (encodeOptionList (id : List Bool → List Bool)) (x, st)).length ≤
        delayPoly.eval (ea x).length := by
    dsimp only [delayPoly]; rw [Polynomial.eval_comp]; exact M.time.monotone_eval_nat hin_le
  let hout := (M.outputsFun (x, st)).mono htime_le
  refine ⟨⟨hout⟩, hout.outputsInSpace.mono ?_⟩
  simp only [List.length_map, workSpacePoly, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_C]
  exact Nat.add_le_add_right hin_le _

/-- Output-polynomial time (polynomial total time) enumeration in the sense of Johnson,
Yannakakis, and Papadimitriou (1988): a relation `R : α → Set β` admits an output-polynomial time
enumerator relative to `(ea, eb)` if there exist an output-time polynomial `outTimePoly`, an
incremental step function `step`, and a `FinTM2` witness `M` computing `step` such that on every
`x : α`, the trace from `none` halts without duplicates with exact output set `R x` and total
`FinTM2` step count across all live transitions at most
`outTimePoly.eval ((ea x).length + (R x).ncard)`. -/
@[expose]
def HasOutputPolyTimeEnum {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (R : α → Set β) : Prop :=
  ∃ (outTimePoly : Polynomial ℕ) (step : α × Option (List Bool) → Option (β × List Bool))
      (M : Turing.TM2Computable
        (encodeProdList ea (encodeOptionList (id : List Bool → List Bool)))
        (encodeOptionList (encodeProdList eb (id : List Bool → List Bool))) step),
    ∀ x, ∃ (fuel : ℕ) (t : Fin (fuel + 1) → ℕ),
      enumStateAt step x (fuel + 1) = none ∧
      (enumRunAux step x fuel none).Nodup ∧
      {y : β | y ∈ enumRunAux step x fuel none} = R x ∧
      (∀ (j : Fin (fuel + 1)) (st : Option (List Bool)),
        enumStateAt step x j.1 = some st →
        Nonempty (Turing.TM2OutputsInTime M.tm
          ((encodeProdList ea (encodeOptionList (id : List Bool → List Bool)) (x, st)).map
            M.inputAlphabet.invFun)
          (some ((encodeOptionList (encodeProdList eb (id : List Bool → List Bool))
            (step (x, st))).map M.outputAlphabet.invFun))
          (t j))) ∧
      (∑ j : Fin (fuel + 1), t j) ≤ outTimePoly.eval ((ea x).length + (R x).ncard)

/-- Definitional unfolding of `PaperLib.Computability.HasOutputPolyTimeEnum`. -/
lemma hasOutputPolyTimeEnum_def {α β αΓ βΓ : Type} (ea : α → List αΓ) (eb : β → List βΓ)
    (R : α → Set β) :
    HasOutputPolyTimeEnum ea eb R =
      (∃ (outTimePoly : Polynomial ℕ) (step : α × Option (List Bool) → Option (β × List Bool))
          (M : Turing.TM2Computable
            (encodeProdList ea (encodeOptionList (id : List Bool → List Bool)))
            (encodeOptionList (encodeProdList eb (id : List Bool → List Bool))) step),
        ∀ x, ∃ (fuel : ℕ) (t : Fin (fuel + 1) → ℕ),
          enumStateAt step x (fuel + 1) = none ∧
          (enumRunAux step x fuel none).Nodup ∧
          {y : β | y ∈ enumRunAux step x fuel none} = R x ∧
          (∀ (j : Fin (fuel + 1)) (st : Option (List Bool)),
            enumStateAt step x j.1 = some st →
            Nonempty (Turing.TM2OutputsInTime M.tm
              ((encodeProdList ea (encodeOptionList (id : List Bool → List Bool)) (x, st)).map
                M.inputAlphabet.invFun)
              (some ((encodeOptionList (encodeProdList eb (id : List Bool → List Bool))
                (step (x, st))).map M.outputAlphabet.invFun))
              (t j))) ∧
          (∑ j : Fin (fuel + 1), t j) ≤
            outTimePoly.eval ((ea x).length + (R x).ncard)) := by rfl

/-- Equivalence characterization of `PaperLib.Computability.HasOutputPolyTimeEnum`. -/
lemma hasOutputPolyTimeEnum_iff {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {R : α → Set β} :
    HasOutputPolyTimeEnum ea eb R ↔
      ∃ (outTimePoly : Polynomial ℕ) (step : α × Option (List Bool) → Option (β × List Bool))
          (M : Turing.TM2Computable
            (encodeProdList ea (encodeOptionList (id : List Bool → List Bool)))
            (encodeOptionList (encodeProdList eb (id : List Bool → List Bool))) step),
        ∀ x, ∃ (fuel : ℕ) (t : Fin (fuel + 1) → ℕ),
          enumStateAt step x (fuel + 1) = none ∧
          (enumRunAux step x fuel none).Nodup ∧
          {y : β | y ∈ enumRunAux step x fuel none} = R x ∧
          (∀ (j : Fin (fuel + 1)) (st : Option (List Bool)),
            enumStateAt step x j.1 = some st →
            Nonempty (Turing.TM2OutputsInTime M.tm
              ((encodeProdList ea (encodeOptionList (id : List Bool → List Bool)) (x, st)).map
                M.inputAlphabet.invFun)
              (some ((encodeOptionList (encodeProdList eb (id : List Bool → List Bool))
                (step (x, st))).map M.outputAlphabet.invFun))
              (t j))) ∧
          (∑ j : Fin (fuel + 1), t j) ≤
            outTimePoly.eval ((ea x).length + (R x).ncard) := Iff.rfl

/-- Every relation admitting output-polynomial time enumeration has finite fibers `R x` for all
`x : α`. -/
theorem HasOutputPolyTimeEnum.finite {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ}
    {R : α → Set β} (h : HasOutputPolyTimeEnum ea eb R) (x : α) : (R x).Finite := by
  rcases h with ⟨_, _, _, hfin⟩
  rcases hfin x with ⟨_, _, _, _, hR, _, _⟩
  exact finite_of_list_eq hR

/-- Every relation admitting polynomial-delay and polynomial-space enumeration also admits
output-polynomial time enumeration, with total time bounded by `((X + 1) * delayPoly)`
evaluated at `(ea x).length + (R x).ncard`. -/
theorem HasPolyDelayPolySpaceEnum.hasOutputPolyTimeEnum
    {α β αΓ βΓ : Type} {ea : α → List αΓ} {eb : β → List βΓ} {R : α → Set β}
    (h : HasPolyDelayPolySpaceEnum ea eb R) :
    HasOutputPolyTimeEnum ea eb R := by
  rcases h.exists_tm2_delay_and_space_bounds with
    ⟨_, delayPoly, _, step, M, _, hdelay, hcomplete⟩
  refine ⟨(Polynomial.X + Polynomial.C 1) * delayPoly, step,
    M.toTM2ComputableInTime.toTM2Computable, fun x ↦ ?_⟩
  rcases hcomplete x with ⟨fuel₀, hnone₀, hnodup₀, hR₀⟩
  have hfrom₀ : enumStateFrom step x none (fuel₀ + 1) = none := by
    rwa [enumStateFrom_none_eq]
  rcases enumRunAux_exact_fuel step x fuel₀ none hfrom₀ with ⟨hm_none, hm_run, _⟩
  have hm_eq : (enumRunAux step x fuel₀ none).length = (R x).ncard :=
    (ncard_eq_length_of_nodup hnodup₀ hR₀).symm
  rw [hm_eq, enumStateFrom_none_eq] at hm_none
  rw [hm_eq] at hm_run
  refine ⟨(R x).ncard, fun _ ↦ delayPoly.eval (ea x).length, hm_none,
    hm_run.symm ▸ hnodup₀, hm_run.symm ▸ hR₀,
    fun j st hst ↦ (hdelay x j.1 st hst).1, ?_⟩
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
  exact Nat.mul_le_mul (by omega) (delayPoly.monotone_eval_nat (Nat.le_add_right _ _))

/-- Every family of finite binary solution sets `sols : α → Finset (List Bool)` admitting
polynomial-delay and polynomial-space enumeration via `HasPolyDelayPolySpaceEnum` also satisfies
`Computability.PolyDelayEnumerable`. -/
theorem HasPolyDelayPolySpaceEnum.polyDelayEnumerable
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {sols : α → Finset (List Bool)}
    (h : HasPolyDelayPolySpaceEnum ea (id : List Bool → List Bool)
      (fun x ↦ (sols x : Set (List Bool)))) :
    PolyDelayEnumerable ea sols := by
  rcases h with ⟨spacePoly, step, hstepP, hspace, hcomplete⟩
  let encodeBoolOption : Option (List Bool) → List Bool
    | none => [false]
    | some s => true :: s
  let decodeBoolOption : List Bool → Option (List Bool) :=
    fun L ↦ if L.headD false then some L.tail else none
  have hdec_enc : ∀ o : Option (List Bool), decodeBoolOption (encodeBoolOption o) = o := by
    intro o; cases o <;> rfl
  let eId : List Bool → List Bool := id
  let eSt := encodeOptionList eId
  let ePair := encodeProdList eId eId
  let eOut := encodeOptionList ePair
  let eNextOut := encodeProdList encodeBool ePair
  have hDecOpt : ComputableInPolyTime eId eSt decodeBoolOption :=
    computableInPolyTime_list_headD.ite
      (computableInPolyTime_list_tail.comp (computableInPolyTime_some_optionList eId))
      (computableInPolyTime_none_optionList eId eId)
  let encIn := encodeProdList ea eId
  let start : α → List Bool := fun _ ↦ [false]
  let next : α × List Bool → Bool × List Bool × List Bool := fun p ↦
    match step (p.1, decodeBoolOption p.2) with
    | none => (false, [], [false])
    | some (y, s') => (true, y, true :: s')
  have hstart : ComputableInPolyTime ea eId start :=
    computableInPolyTime_const ea eId [false]
  have hstep_comp :
      ComputableInPolyTime encIn eOut (fun p ↦ step (p.1, decodeBoolOption p.2)) :=
    ((computableInPolyTime_fst ea eId).prodMk
      ((computableInPolyTime_snd ea eId).comp hDecOpt)).comp hstepP
  have hgetD : ComputableInPolyTime eOut ePair (fun o ↦ o.getD ([], [])) :=
    computableInPolyTime_getD_optionList ePair ([], [])
  have htrue : ComputableInPolyTime eOut eNextOut
      (fun o ↦ (true, (o.getD ([], [])).1, true :: (o.getD ([], [])).2)) :=
    (computableInPolyTime_const eOut encodeBool true).prodMk
      ((hgetD.comp (computableInPolyTime_fst eId eId)).prodMk
        (((computableInPolyTime_const eOut encodeBool true).prodMk
          (hgetD.comp (computableInPolyTime_snd eId eId))).comp
          computableInPolyTime_list_cons))
  have hpost : ComputableInPolyTime eOut eNextOut
      (fun o ↦ match o with
        | none => (false, [], [false])
        | some (y, s') => (true, y, true :: s')) :=
    ((computableInPolyTime_isSome_optionList ePair).ite htrue
      (computableInPolyTime_const eOut eNextOut (false, [], [false]))).of_eq fun o ↦ by
      cases o <;> rfl
  have hnext : ComputableInPolyTime encIn eNextOut next := hstep_comp.comp hpost
  let K : α → ℕ := fun x ↦ (enumRunAux step x (Classical.choose (hcomplete x)) none).length
  refine ⟨start, next, spacePoly + Polynomial.C 1, K, hstart, hnext, fun x ↦ ?_⟩
  let fuel₀ := Classical.choose (hcomplete x)
  obtain ⟨hnone₀, hnodup₀, hR₀⟩ := Classical.choose_spec (hcomplete x)
  have hfrom₀ : enumStateFrom step x none (fuel₀ + 1) = none := by
    rwa [enumStateFrom_none_eq]
  obtain ⟨hm_none, hm_run, hm_live⟩ := enumRunAux_exact_fuel step x fuel₀ none hfrom₀
  simp only [enumStateFrom_none_eq] at hm_none hm_live
  change enumStateAt step x (K x + 1) = none at hm_none
  change enumRunAux step x (K x) none = enumRunAux step x fuel₀ none at hm_run
  change ∀ j ≤ K x, ∃ st', enumStateAt step x j = some st' at hm_live
  have hstate : ∀ j ≤ K x,
      ∃ st, enumStateAt step x j = some st ∧
        enumState start next x j = encodeBoolOption st := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨none, rfl, rfl⟩
    | succ j ih =>
      intro hj
      obtain ⟨st, hst_eq, henum_eq⟩ := ih (Nat.le_of_succ_le hj)
      obtain ⟨st', hst'_eq⟩ := hm_live (j + 1) hj
      have hstep_eq : enumStateAt step x (j + 1) = (step (x, st)).map fun p ↦ some p.2 := by
        rw [enumStateAt_succ, hst_eq]; rfl
      rcases hstep : step (x, st) with _ | ⟨y, s'⟩
      · rw [hstep_eq, hstep] at hst'_eq; cases hst'_eq
      · rw [hstep_eq, hstep] at hst'_eq
        obtain rfl := Option.some.inj hst'_eq
        refine ⟨some s', by rw [hstep_eq, hstep]; rfl, ?_⟩
        rw [enumState_succ, henum_eq]
        simp [next, hdec_enc, hstep, encodeBoolOption]
  have hrun_aux : ∀ (d j : ℕ) (st : Option (List Bool)), j + d ≤ K x →
      enumStateAt step x j = some st →
      enumRunAux step x d st =
        (List.range d).map fun i ↦ (next (x, enumState start next x (j + i))).2.1 := by
    intro d
    induction d with
    | zero => intro j st _ _; simp
    | succ d ih =>
      intro j st hjd hst
      have hj : j < K x := by omega
      obtain ⟨st', hst'⟩ := hm_live (j + 1) hj
      have hstep_eq : enumStateAt step x (j + 1) = (step (x, st)).map fun p ↦ some p.2 := by
        rw [enumStateAt_succ, hst]; rfl
      rcases hstep : step (x, st) with _ | ⟨y, s'⟩
      · rw [hstep_eq, hstep] at hst'; cases hst'
      · have hst'_some : enumStateAt step x (j + 1) = some (some s') := by
          rw [hstep_eq, hstep]; rfl
        obtain ⟨st₀, hst₀, henum⟩ := hstate j hj.le
        rw [hst] at hst₀
        obtain rfl := Option.some.inj hst₀
        have hnext_y : (next (x, enumState start next x j)).2.1 = y := by
          simp [next, henum, hdec_enc, hstep]
        rw [enumRunAux_succ, hstep]
        dsimp only
        rw [List.range_succ_eq_map, List.map_cons, Nat.add_zero, hnext_y, List.map_map]
        congr 1
        rw [ih (j + 1) (some s') (by omega) hst'_some]
        refine List.map_congr_left fun i _ ↦ ?_
        rw [Function.comp_apply, show j + (i + 1) = j + 1 + i by omega]
  have hout_eq : enumOutputs start next x (K x) = enumRunAux step x (K x) none := by
    rw [enumOutputs_def]
    simpa using (hrun_aux (K x) 0 none (Nat.zero_add _).le rfl).symm
  refine ⟨fun k hk ↦ ?_, ?_, fun k hk ↦ ?_, ?_, ?_⟩
  · obtain ⟨st, hst, henum⟩ := hstate k hk.le
    obtain ⟨st', hst'⟩ := hm_live (k + 1) hk
    have hstep_eq : enumStateAt step x (k + 1) = (step (x, st)).map fun p ↦ some p.2 := by
      rw [enumStateAt_succ, hst]; rfl
    rcases hstep : step (x, st) with _ | ⟨y, s'⟩
    · rw [hstep_eq, hstep] at hst'; cases hst'
    · simp [next, henum, hdec_enc, hstep]
  · obtain ⟨st_end, hst_end, henum_end⟩ := hstate (K x) le_rfl
    have hstep_none : step (x, st_end) = none := by
      have hstep_eq : enumStateAt step x (K x + 1) =
          (step (x, st_end)).map fun p ↦ some p.2 := by
        rw [enumStateAt_succ, hst_end]; rfl
      rw [hm_none] at hstep_eq
      cases hstep : step (x, st_end) with
      | none => rfl
      | some p => rw [hstep] at hstep_eq; simp at hstep_eq
    simp [next, henum_end, hdec_enc, hstep_none]
  · obtain ⟨st, hst, henum⟩ := hstate k hk
    rw [henum]
    simp only [Polynomial.eval_add, Polynomial.eval_C]
    cases st with
    | none => simp [encodeBoolOption]
    | some s =>
      have hs := hspace x k s hst
      simp only [encodeBoolOption, List.length_cons]
      omega
  · rw [hout_eq, hm_run]; exact hnodup₀
  · rw [hout_eq, hm_run]
    ext y
    simp only [List.mem_toFinset]
    exact Set.ext_iff.mp hR₀ y

/-! ### 4. Closure Under Polynomial-Time Bijective Transfer and Base-Case Witnesses -/

private lemma enumStateAt_map_fst {α₁ β₁ α₂ β₂ : Type*}
    (step₂ : α₂ × Option (List Bool) → Option (β₂ × List Bool))
    (f : α₁ → α₂) (g : α₁ × β₂ → β₁) (x : α₁) (k : ℕ) :
    enumStateAt (fun p ↦ (step₂ (f p.1, p.2)).map fun r ↦ (g (p.1, r.1), r.2)) x k =
      enumStateAt step₂ (f x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [enumStateAt_succ, ih]
    rcases enumStateAt step₂ (f x) k with _ | st
    · rfl
    · simp only [Option.bind_some]
      cases step₂ (f x, st) <;> rfl

private lemma enumRunAux_map_fst {α₁ β₁ α₂ β₂ : Type*}
    (step₂ : α₂ × Option (List Bool) → Option (β₂ × List Bool))
    (f : α₁ → α₂) (g : α₁ × β₂ → β₁) (x : α₁) :
    ∀ (k : ℕ) (st : Option (List Bool)),
      enumRunAux (fun p ↦ (step₂ (f p.1, p.2)).map fun r ↦ (g (p.1, r.1), r.2)) x k st =
        (enumRunAux step₂ (f x) k st).map (fun y₂ ↦ g (x, y₂))
  | 0, _ => rfl
  | k + 1, st => by
    simp only [enumRunAux_succ]
    rcases step₂ (f x, st) with _ | ⟨y₂, s'⟩
    · rfl
    · simp [enumRunAux_map_fst step₂ f g x k (some s')]

/-- Transfer of polynomial-delay and polynomial-space enumeration along a polynomial-time input
reduction `f : α₁ → α₂` paired with a polynomial-time post-processing map `g : α₁ × β₂ → β₁`
inducing a bijection `Set.BijOn (fun y₂ ↦ g (x, y₂)) (R₂ (f x)) (R₁ x)` on every fiber. -/
theorem HasPolyDelayPolySpaceEnum.of_polyTime_bijOn
    {α₁ β₁ αΓ₁ βΓ₁ α₂ β₂ αΓ₂ βΓ₂ : Type}
    [Finite αΓ₁] [Finite βΓ₁] [Finite αΓ₂] [Finite βΓ₂]
    {ea₁ : α₁ → List αΓ₁} {eb₁ : β₁ → List βΓ₁} {R₁ : α₁ → Set β₁}
    {ea₂ : α₂ → List αΓ₂} {eb₂ : β₂ → List βΓ₂} {R₂ : α₂ → Set β₂}
    (h₂ : HasPolyDelayPolySpaceEnum ea₂ eb₂ R₂)
    {f : α₁ → α₂} (hf : ComputableInPolyTime ea₁ ea₂ f)
    {g : α₁ × β₂ → β₁} (hg : ComputableInPolyTime (encodeProdList ea₁ eb₂) eb₁ g)
    (hbij : ∀ x : α₁, Set.BijOn (fun y₂ ↦ g (x, y₂)) (R₂ (f x)) (R₁ x)) :
    HasPolyDelayPolySpaceEnum ea₁ eb₁ R₁ := by
  rcases h₂ with ⟨spacePoly₂, step₂, hstep₂, hspace₂, hcomplete₂⟩
  rcases hf.exists_output_length_poly with ⟨Bf, hBf⟩
  let eSt := encodeOptionList (id : List Bool → List Bool)
  let ePair₂ := encodeProdList eb₂ (id : List Bool → List Bool)
  let ePair₁ := encodeProdList eb₁ (id : List Bool → List Bool)
  let step₁ : α₁ × Option (List Bool) → Option (β₁ × List Bool) :=
    fun p ↦ (step₂ (f p.1, p.2)).map fun r ↦ (g (p.1, r.1), r.2)
  have hprep : ComputableInPolyTime (encodeProdList ea₁ eSt) (encodeProdList ea₂ eSt)
      (fun p ↦ (f p.1, p.2)) :=
    ((computableInPolyTime_fst ea₁ eSt).comp hf).prodMk (computableInPolyTime_snd ea₁ eSt)
  have hpost : ComputableInPolyTime (encodeProdList ea₁ ePair₂) ePair₁
      (fun q : α₁ × (β₂ × List Bool) ↦ (g (q.1, q.2.1), q.2.2)) :=
    (((computableInPolyTime_fst ea₁ ePair₂).prodMk
      ((computableInPolyTime_snd ea₁ ePair₂).comp
        (computableInPolyTime_fst eb₂ (id : List Bool → List Bool)))).comp hg).prodMk
      ((computableInPolyTime_snd ea₁ ePair₂).comp
        (computableInPolyTime_snd eb₂ (id : List Bool → List Bool)))
  have hstep₁ : ComputableInPolyTime (encodeProdList ea₁ eSt) (encodeOptionList ePair₁) step₁ :=
    ((computableInPolyTime_fst ea₁ eSt).prodMk (hprep.comp hstep₂)).comp
      (computableInPolyTime_option_map hpost)
  refine ⟨spacePoly₂.comp Bf, step₁, hstep₁, fun x k s hst ↦ ?_, fun x ↦ ?_⟩
  · rw [enumStateAt_map_fst] at hst
    exact (hspace₂ (f x) k s hst).trans
      (by rw [Polynomial.eval_comp]; exact spacePoly₂.monotone_eval_nat (hBf x))
  · rcases hcomplete₂ (f x) with ⟨fuel, hnone, hnodup, hR₂⟩
    refine ⟨fuel, ?_, ?_, ?_⟩
    · rw [enumStateAt_map_fst]; exact hnone
    · rw [enumRunAux_map_fst]
      refine hnodup.map_on fun y₂ hy₂ z₂ hz₂ hEq ↦ (hbij x).injOn ?_ ?_ hEq
      · rw [← hR₂]; exact hy₂
      · rw [← hR₂]; exact hz₂
    · rw [enumRunAux_map_fst]
      have himg : {y₁ : β₁ | y₁ ∈ (enumRunAux step₂ (f x) fuel none).map (fun y₂ ↦ g (x, y₂))} =
          (fun y₂ ↦ g (x, y₂)) '' {y₂ : β₂ | y₂ ∈ enumRunAux step₂ (f x) fuel none} := by
        ext y₁; simp
      rw [himg, hR₂, (hbij x).image_eq]

/-- Base-case non-vacuity benchmark: the empty relation `fun _ ↦ (∅ : Set β)` admits
polynomial-delay and polynomial-space enumeration over any finite input alphabet `αΓ`. -/
theorem hasPolyDelayPolySpaceEnum_empty {α β αΓ βΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) (eb : β → List βΓ) :
    HasPolyDelayPolySpaceEnum ea eb (fun _ ↦ ∅) := by
  refine ⟨0, fun _ ↦ none,
    computableInPolyTime_none_optionList
      (encodeProdList ea (encodeOptionList (id : List Bool → List Bool)))
      (encodeProdList eb (id : List Bool → List Bool)),
    fun _ k _ hst ↦ by cases k <;> simp at hst,
    fun _ ↦ ⟨0, rfl, List.nodup_nil, by simp⟩⟩

/-- Base-case non-vacuity benchmark: the singleton relation `fun x ↦ ({x} : Set α)` admits
polynomial-delay and polynomial-space enumeration over any finite alphabet `αΓ`. -/
theorem hasPolyDelayPolySpaceEnum_singleton {α αΓ : Type} [Finite αΓ]
    (ea : α → List αΓ) :
    HasPolyDelayPolySpaceEnum ea ea (fun x ↦ {x}) := by
  let eSt := encodeOptionList (id : List Bool → List Bool)
  let eOut := encodeProdList ea (id : List Bool → List Bool)
  let step : α × Option (List Bool) → Option (α × List Bool) :=
    fun p ↦ if p.2.isSome then none else some (p.1, [])
  have hc : ComputableInPolyTime (encodeProdList ea eSt) encodeBool (fun p ↦ p.2.isSome) :=
    (computableInPolyTime_snd ea eSt).comp
      (computableInPolyTime_isSome_optionList (id : List Bool → List Bool))
  have hfalse : ComputableInPolyTime (encodeProdList ea eSt) (encodeOptionList eOut)
      (fun p ↦ some (p.1, ([] : List Bool))) :=
    ((computableInPolyTime_fst ea eSt).prodMk
      (computableInPolyTime_const (encodeProdList ea eSt) (id : List Bool → List Bool) [])).comp
      (computableInPolyTime_some_optionList eOut)
  refine ⟨0, step,
    hc.ite (computableInPolyTime_none_optionList (encodeProdList ea eSt) eOut) hfalse,
    fun x k s hst ↦ ?_, fun x ↦ ⟨1, rfl, List.nodup_singleton x, ?_⟩⟩
  · match k with
    | 0 => simp at hst
    | 1 =>
      simp only [enumStateAt_succ, enumStateAt_zero, step] at hst
      obtain rfl : s = [] := Option.some.inj (Option.some.inj hst).symm
      simp
    | k + 2 =>
      have h2 : enumStateAt step x 2 = none := rfl
      rw [enumStateAt_of_le_of_eq_none h2 (by omega)] at hst
      cases hst
  · change {y : α | y ∈ [x]} = {x}
    ext y; simp

end PaperLib.Computability
