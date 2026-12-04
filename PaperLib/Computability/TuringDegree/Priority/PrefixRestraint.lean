module

public import Mathlib.Order.Filter.AtTopBot.Defs
public import TauCeti.Computability.Priority.Injury.Computable

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Interval.Finset.Nat
import TauCeti.Computability.Priority.Injury.Causes

/-!
# Aggregated Prefix Restraints and Positive Witness Selection

In finite-injury and infinite-injury priority constructions, each negative requirement `i : ℕ`
maintains at stage `s : ℕ` an optional inclusive restraint `r i s : Option ℕ`, where `none`
represents an inactive restraint protecting nothing and `some b` protects the closed interval
`[0, b] = {x : ℕ | x ≤ b}`. A positive requirement of priority `e` must select its witness strictly
above every active restraint among higher-priority indices `i < e`, distinguishing an active zero
restraint `some 0` (which protects `{0}` and forces clearance floor `1`) from an inactive restraint
`none` (which protects nothing and has clearance floor `0`).

This module develops the protection order and binary supremum on `Option ℕ`, the combined prefix
restraint `prefixRestraint r e s` and numerical clearance floor `prefixRestraintFloor r e s`, exact
decompositions of injury batches, events, sets, and stages across higher-priority requirements
`i < e`, uniform primitive-recursive and computable preservation, eventual boundedness and
pointwise stabilization of prefix restraints, cumulative injury finiteness and cardinality bounds,
and an abstract positive witness satisfaction theorem for infinite target enumerations.

## Main declarations

- `PaperLib.Priority.restraintLe`, `PaperLib.Priority.maxRestraint`: protection linear order and
  binary least upper bound on optional inclusive restraints `Option ℕ`.
- `PaperLib.Priority.prefixRestraint`: combined prefix restraint aggregating `r i s` over all
  higher-priority indices `i < e`.
- `PaperLib.Priority.ClearsRestraint`, `PaperLib.Priority.restraintFloor`,
  `PaperLib.Priority.prefixRestraintFloor`: strict clearance predicate and numerical clearance floor
  separating `some 0` (floor `1`) from `none` (floor `0`).
- `PaperLib.Priority.injuriesAt_prefixRestraint`,
  `PaperLib.Priority.injuryEvents_prefixRestraint`,
  `PaperLib.Priority.injurySet_prefixRestraint`,
  `PaperLib.Priority.injuryStages_prefixRestraint`: exact finite-union decompositions of prefix
  injury batches, events, sets, and stages.
- `PaperLib.Priority.primrec_prefixRestraint`, `PaperLib.Priority.computable_prefixRestraint`:
  uniform primitive recursiveness and computability of `prefixRestraint` and
  `prefixRestraintFloor`.
- `PaperLib.Priority.exists_eventually_bounded_prefixRestraint`,
  `PaperLib.Priority.finite_injurySet_prefixRestraint_of_eventually_bounded`,
  `PaperLib.Priority.ncard_injuryStages_prefixRestraint_le`,
  `PaperLib.Priority.ncard_injuryStages_prefixRestraint_le_sum`: eventual boundedness and cumulative
  injury finiteness and cardinality bounds.
- `PaperLib.Priority.foldMaxRestraint`,
  `PaperLib.Priority.eventually_prefixRestraint_eq_foldMaxRestraint`: pointwise stabilization of the
  combined prefix restraint along `Filter.atTop`.
- `PaperLib.Priority.stageLimit_inter_nonempty_of_eventually_bounded_prefixRestraint`: abstract
  positive witness satisfaction in an infinite monotone stage enumeration above `prefixRestraint`.
-/

public section

open Computable Filter Set TauCeti.Enumeration TauCeti.Priority

namespace PaperLib.Priority

/-! ### Optional restraint order, binary supremum, and clearance floor -/

section RestraintOrder

/-- Protection linear order on optional inclusive restraints `Option ℕ`, in which inactive
restraint `none` lies strictly below every active bound `some b` and active bounds compare in the
standard order on `ℕ`. -/
def restraintLe (u v : Option ℕ) : Prop :=
  ∀ b, u = some b → ∃ c, v = some c ∧ b ≤ c

/-- Definitional equality for `restraintLe`. -/
lemma restraintLe_def (u v : Option ℕ) :
    restraintLe u v = (∀ b, u = some b → ∃ c, v = some c ∧ b ≤ c) :=
  (rfl)

/-- Logical characterization of `restraintLe`. -/
@[grind =]
lemma restraintLe_iff {u v : Option ℕ} :
    restraintLe u v ↔ ∀ b, u = some b → ∃ c, v = some c ∧ b ≤ c :=
  Iff.rfl

/-- An inactive restraint `none` lies at or below every optional restraint `v`. -/
@[simp]
lemma none_restraintLe (v : Option ℕ) : restraintLe none v := by
  intro b hb
  cases hb

/-- No active restraint `some b` lies at or below `none`. -/
@[simp, grind =]
lemma some_restraintLe_none_iff (b : ℕ) : restraintLe (some b) none ↔ False := by
  simp [restraintLe_iff]

/-- Active restraints `some b` and `some c` compare under `restraintLe` just as `b ≤ c` in `ℕ`. -/
@[simp, grind =]
lemma some_restraintLe_some_iff {b c : ℕ} : restraintLe (some b) (some c) ↔ b ≤ c := by
  simp [restraintLe_iff]

/-- An optional restraint lies at or below `none` if and only if it is `none`. -/
lemma restraintLe_none_iff {u : Option ℕ} : restraintLe u none ↔ u = none := by
  cases u <;> simp

/-- An active restraint `some b` lies at or below `v` iff `v = some c` for some `c ≥ b`. -/
lemma some_restraintLe_iff {b : ℕ} {v : Option ℕ} :
    restraintLe (some b) v ↔ ∃ c, v = some c ∧ b ≤ c := by
  simp [restraintLe_iff]

/-- Reflexivity of `restraintLe`. -/
@[simp, refl]
theorem restraintLe_refl (u : Option ℕ) : restraintLe u u := by
  cases u <;> simp

/-- Antisymmetry of `restraintLe`. -/
theorem restraintLe_antisymm {u v : Option ℕ} (huv : restraintLe u v) (hvu : restraintLe v u) :
    u = v := by
  cases u with
  | none =>
    cases v with
    | none => rfl
    | some c => exact False.elim ((some_restraintLe_none_iff c).mp hvu)
  | some b =>
    cases v with
    | none => exact False.elim ((some_restraintLe_none_iff b).mp huv)
    | some c =>
      rw [Option.some.injEq]
      exact Nat.le_antisymm (some_restraintLe_some_iff.mp huv) (some_restraintLe_some_iff.mp hvu)

/-- Transitivity of `restraintLe`. -/
theorem restraintLe_trans {u v w : Option ℕ} (huv : restraintLe u v) (hvw : restraintLe v w) :
    restraintLe u w := by
  intro b hb
  obtain ⟨c, hvc, hbc⟩ := huv b hb
  obtain ⟨d, hwd, hcd⟩ := hvw c hvc
  exact ⟨d, hwd, hbc.trans hcd⟩

/-- Totality of the protection order `restraintLe` on `Option ℕ`. -/
theorem restraintLe_total (u v : Option ℕ) : restraintLe u v ∨ restraintLe v u := by
  cases u with
  | none => exact Or.inl (none_restraintLe v)
  | some b =>
    cases v with
    | none => exact Or.inr (none_restraintLe (some b))
    | some c =>
      simp only [some_restraintLe_some_iff]
      exact Nat.le_total b c

/-- Constructive decidability of `restraintLe`. -/
instance instDecidableRelRestraintLe : DecidableRel restraintLe
  | none, v => isTrue (none_restraintLe v)
  | some b, none => isFalse (some_restraintLe_none_iff b).mp
  | some b, some c => decidable_of_iff (b ≤ c) some_restraintLe_some_iff.symm

/-- Binary maximum (least upper bound) of optional inclusive restraints with respect to
`restraintLe`. -/
def maxRestraint : Option ℕ → Option ℕ → Option ℕ
  | none, v => v
  | u, none => u
  | some b, some c => some (max b c)

/-- Definitional case decomposition for `maxRestraint`. -/
lemma maxRestraint_def (u v : Option ℕ) :
    maxRestraint u v =
      match u, v with
      | none, v => v
      | u, none => u
      | some b, some c => some (max b c) :=
  (rfl)

/-- Left identity law `none` for `maxRestraint`. -/
@[simp, grind =]
lemma none_maxRestraint (v : Option ℕ) : maxRestraint none v = v :=
  (rfl)

/-- Right identity law `none` for `maxRestraint`. -/
@[simp, grind =]
lemma maxRestraint_none (u : Option ℕ) : maxRestraint u none = u := by
  cases u <;> rfl

/-- Evaluation of `maxRestraint` on two active restraints `some b` and `some c`. -/
@[simp, grind =]
lemma some_maxRestraint_some (b c : ℕ) : maxRestraint (some b) (some c) = some (max b c) :=
  (rfl)

/-- `maxRestraint u v` is inactive if and only if both `u` and `v` are inactive. -/
@[simp]
lemma maxRestraint_eq_none_iff {u v : Option ℕ} :
    maxRestraint u v = none ↔ u = none ∧ v = none := by
  cases u <;> cases v <;> simp

/-- Commutativity of `maxRestraint`. -/
theorem maxRestraint_comm (u v : Option ℕ) : maxRestraint u v = maxRestraint v u := by
  cases u <;> cases v <;> simp [Nat.max_comm]

/-- Associativity of `maxRestraint`. -/
theorem maxRestraint_assoc (u v w : Option ℕ) :
    maxRestraint (maxRestraint u v) w = maxRestraint u (maxRestraint v w) := by
  cases u <;> cases v <;> cases w <;> simp [Nat.max_assoc]

/-- Idempotence of `maxRestraint`. -/
@[simp]
theorem maxRestraint_idem (u : Option ℕ) : maxRestraint u u = u := by
  cases u <;> simp

/-- Least-upper-bound universal property of `maxRestraint` with respect to `restraintLe`. -/
@[simp]
theorem maxRestraint_restraintLe_iff {u v w : Option ℕ} :
    restraintLe (maxRestraint u v) w ↔ restraintLe u w ∧ restraintLe v w := by
  cases u <;> cases v <;> cases w <;> simp

/-- Left upper-bound law for `maxRestraint`. -/
theorem restraintLe_maxRestraint_left (u v : Option ℕ) : restraintLe u (maxRestraint u v) :=
  (maxRestraint_restraintLe_iff.mp (restraintLe_refl (maxRestraint u v))).1

/-- Right upper-bound law for `maxRestraint`. -/
theorem restraintLe_maxRestraint_right (u v : Option ℕ) : restraintLe v (maxRestraint u v) :=
  (maxRestraint_restraintLe_iff.mp (restraintLe_refl (maxRestraint u v))).2

/-- Active-bound dominance characterization for `maxRestraint`: `maxRestraint u v` has an active
value at least `b` if and only if `u` or `v` has an active value at least `b`. -/
theorem exists_maxRestraint_eq_some_ge_iff {u v : Option ℕ} {b : ℕ} :
    (∃ c, maxRestraint u v = some c ∧ b ≤ c) ↔
      (∃ c, u = some c ∧ b ≤ c) ∨ (∃ c, v = some c ∧ b ≤ c) := by
  cases u <;> cases v <;> simp [le_max_iff]

/-- Combined prefix restraint `prefixRestraint r e s`, aggregating the optional inclusive
restraints `r i s` across all higher-priority indices `i < e` at stage `s`. -/
def prefixRestraint (r : ℕ → ℕ → Option ℕ) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | e + 1, s => maxRestraint (prefixRestraint r e s) (r e s)

/-- Definitional recursion formula for `prefixRestraint`. -/
lemma prefixRestraint_def (r : ℕ → ℕ → Option ℕ) (e s : ℕ) :
    prefixRestraint r e s =
      match e with
      | 0 => none
      | e + 1 => maxRestraint (prefixRestraint r e s) (r e s) := by
  cases e <;> rfl

/-- Priority `0` has no higher-priority requirements, so its combined prefix restraint is `none`. -/
@[simp, grind =]
lemma prefixRestraint_zero (r : ℕ → ℕ → Option ℕ) (s : ℕ) : prefixRestraint r 0 s = none :=
  (rfl)

/-- Stepping from priority `e` to `e + 1` adjoins `r e s` via `maxRestraint`. -/
@[simp, grind =]
lemma prefixRestraint_succ (r : ℕ → ℕ → Option ℕ) (e s : ℕ) :
    prefixRestraint r (e + 1) s = maxRestraint (prefixRestraint r e s) (r e s) :=
  (rfl)

/-- At priority `1`, the combined prefix restraint equals `r 0 s`. -/
lemma prefixRestraint_one (r : ℕ → ℕ → Option ℕ) (s : ℕ) : prefixRestraint r 1 s = r 0 s := by
  simp [prefixRestraint_succ]

/-- Strict clearance predicate: a natural number `x` clears an optional inclusive bound `u` when
`x` lies strictly above every active bound `b` with `u = some b`. -/
def ClearsRestraint (u : Option ℕ) (x : ℕ) : Prop :=
  ∀ b, u = some b → b < x

/-- Definitional equality for `ClearsRestraint`. -/
lemma clearsRestraint_def (u : Option ℕ) (x : ℕ) :
    ClearsRestraint u x = (∀ b, u = some b → b < x) :=
  (rfl)

/-- Logical characterization of `ClearsRestraint`. -/
@[grind =]
lemma clearsRestraint_iff {u : Option ℕ} {x : ℕ} :
    ClearsRestraint u x ↔ ∀ b, u = some b → b < x :=
  Iff.rfl

/-- Every natural number clears an inactive restraint `none`. -/
@[simp]
lemma clearsRestraint_none (x : ℕ) : ClearsRestraint none x := by
  intro b hb
  cases hb

/-- A natural number `x` clears an active restraint `some b` if and only if `b < x`. -/
@[simp, grind =]
lemma clearsRestraint_some_iff {b x : ℕ} : ClearsRestraint (some b) x ↔ b < x := by
  simp [clearsRestraint_iff]

/-- A natural number `x` clears `maxRestraint u v` if and only if it clears both `u` and `v`. -/
@[simp]
lemma clearsRestraint_maxRestraint_iff {u v : Option ℕ} {x : ℕ} :
    ClearsRestraint (maxRestraint u v) x ↔ ClearsRestraint u x ∧ ClearsRestraint v x := by
  cases u <;> cases v <;> simp

/-- Constructive decidability of `ClearsRestraint`. -/
instance instDecidableClearsRestraint (u : Option ℕ) (x : ℕ) : Decidable (ClearsRestraint u x) :=
  match u with
  | none => isTrue (clearsRestraint_none x)
  | some b => decidable_of_iff (b < x) clearsRestraint_some_iff.symm

/-- Numerical clearance floor of an optional inclusive restraint `u`, equal to `0` when `u = none`
and `b + 1` when `u = some b`. -/
def restraintFloor (u : Option ℕ) : ℕ :=
  u.elim 0 (· + 1)

/-- Definitional equality for `restraintFloor`. -/
lemma restraintFloor_def (u : Option ℕ) : restraintFloor u = u.elim 0 (· + 1) :=
  (rfl)

/-- The clearance floor of an inactive restraint `none` is `0`. -/
@[simp, grind =]
lemma restraintFloor_none : restraintFloor none = 0 :=
  (rfl)

/-- The clearance floor of an active restraint `some b` is `b + 1`. -/
@[simp, grind =]
lemma restraintFloor_some (b : ℕ) : restraintFloor (some b) = b + 1 :=
  (rfl)

/-- The clearance floor of `u` vanishes if and only if `u = none`. -/
@[simp]
theorem restraintFloor_eq_zero_iff {u : Option ℕ} : restraintFloor u = 0 ↔ u = none := by
  cases u <;> simp

/-- A natural number `x` is at least `restraintFloor u` if and only if `x` clears `u`. -/
theorem restraintFloor_le_iff_clearsRestraint {u : Option ℕ} {x : ℕ} :
    restraintFloor u ≤ x ↔ ClearsRestraint u x := by
  cases u <;> simp

/-- `restraintFloor` converts `maxRestraint` on `Option ℕ` into `max` on `ℕ`. -/
theorem restraintFloor_maxRestraint (u v : Option ℕ) :
    restraintFloor (maxRestraint u v) = max (restraintFloor u) (restraintFloor v) := by
  cases u <;> cases v <;> simp [Nat.add_max_add_right]

/-- Order-embedding characterization of `restraintFloor`: `restraintFloor u ≤ restraintFloor v`
holds if and only if `restraintLe u v`. -/
theorem restraintFloor_le_restraintFloor_iff {u v : Option ℕ} :
    restraintFloor u ≤ restraintFloor v ↔ restraintLe u v := by
  cases u <;> cases v <;> simp

/-- Monotonicity of `restraintFloor` with respect to `restraintLe`. -/
theorem restraintFloor_mono_restraintLe {u v : Option ℕ} (h : restraintLe u v) :
    restraintFloor u ≤ restraintFloor v :=
  restraintFloor_le_restraintFloor_iff.mpr h

/-- Prefix clearance floor `prefixRestraintFloor r e s`, the least natural number clearing every
active restraint among higher-priority indices `i < e` at stage `s`. -/
def prefixRestraintFloor (r : ℕ → ℕ → Option ℕ) (e s : ℕ) : ℕ :=
  restraintFloor (prefixRestraint r e s)

/-- Definitional equality for `prefixRestraintFloor`. -/
lemma prefixRestraintFloor_def (r : ℕ → ℕ → Option ℕ) (e s : ℕ) :
    prefixRestraintFloor r e s = restraintFloor (prefixRestraint r e s) :=
  (rfl)

/-- At priority `0`, the prefix clearance floor is `0`. -/
@[simp, grind =]
lemma prefixRestraintFloor_zero (r : ℕ → ℕ → Option ℕ) (s : ℕ) : prefixRestraintFloor r 0 s = 0 :=
  (rfl)

/-- Stepping from priority `e` to `e + 1` updates `prefixRestraintFloor` by `max` with
`restraintFloor (r e s)`. -/
lemma prefixRestraintFloor_succ (r : ℕ → ℕ → Option ℕ) (e s : ℕ) :
    prefixRestraintFloor r (e + 1) s = max (prefixRestraintFloor r e s) (restraintFloor (r e s)) :=
  restraintFloor_maxRestraint (prefixRestraint r e s) (r e s)

/-- Explicit separation between an active zero restraint `some 0` (clearance floor `1`) and an
inactive restraint `none` (clearance floor `0`). -/
theorem restraintFloor_some_zero_ne_none : restraintFloor (some 0) ≠ restraintFloor none := by
  decide

/-- Zero does not clear an active zero restraint `some 0`, whereas `0` clears `none`. -/
theorem not_clearsRestraint_some_zero_zero : ¬ ClearsRestraint (some 0) 0 := by
  simp

/-- Non-vacuity witness for `ClearsRestraint` on an active inclusive restraint. -/
theorem exists_clearsRestraint : ∃ (u : Option ℕ) (x : ℕ), ClearsRestraint u x :=
  ⟨some 0, 1, by simp⟩

/-- Non-tautology witness for `ClearsRestraint`. -/
theorem exists_not_clearsRestraint : ∃ (u : Option ℕ) (x : ℕ), ¬ ClearsRestraint u x :=
  ⟨some 0, 0, not_clearsRestraint_some_zero_zero⟩

/-- Non-vacuity witness for `restraintLe` on distinct active bounds. -/
theorem exists_restraintLe : ∃ u v : Option ℕ, restraintLe u v :=
  ⟨some 0, some 1, by simp⟩

/-- Non-tautology witness for `restraintLe`. -/
theorem exists_not_restraintLe : ∃ u v : Option ℕ, ¬ restraintLe u v :=
  ⟨some 0, none, by simp⟩

end RestraintOrder

/-! ### Clearance algebra and exact prefix-injury decompositions -/

section PrefixInjuryDecomposition

/-- `prefixRestraint r e s` is inactive if and only if `r i s = none` for every `i < e`. -/
theorem prefixRestraint_eq_none_iff {r : ℕ → ℕ → Option ℕ} {e s : ℕ} :
    prefixRestraint r e s = none ↔ ∀ i < e, r i s = none := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [prefixRestraint_succ, maxRestraint_eq_none_iff, ih]
    refine ⟨fun ⟨h₁, h₂⟩ i hi ↦ ?_,
      fun h ↦ ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h e e.lt_succ_self⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact h₁ i hlt
    · exact h₂

/-- `prefixRestraintFloor r e s` vanishes if and only if `r i s = none` for every `i < e`. -/
theorem prefixRestraintFloor_eq_zero_iff {r : ℕ → ℕ → Option ℕ} {e s : ℕ} :
    prefixRestraintFloor r e s = 0 ↔ ∀ i < e, r i s = none := by
  rw [prefixRestraintFloor_def, restraintFloor_eq_zero_iff, prefixRestraint_eq_none_iff]

/-- Active-bound witness characterization of `prefixRestraint`: `prefixRestraint r e s` takes an
active value `c ≥ b` if and only if some higher-priority `i < e` takes an active value `c ≥ b`. -/
theorem exists_prefixRestraint_eq_some_ge_iff {r : ℕ → ℕ → Option ℕ} {e s b : ℕ} :
    (∃ c, prefixRestraint r e s = some c ∧ b ≤ c) ↔ ∃ i < e, ∃ c, r i s = some c ∧ b ≤ c := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [prefixRestraint_succ, exists_maxRestraint_eq_some_ge_iff, ih]
    constructor
    · rintro (⟨i, hi, c, hri, hbc⟩ | ⟨c, hre, hbc⟩)
      · exact ⟨i, Nat.lt_succ_of_lt hi, c, hri, hbc⟩
      · exact ⟨e, Nat.lt_succ_self e, c, hre, hbc⟩
    · rintro ⟨i, hi, c, hri, hbc⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact Or.inl ⟨i, hlt, c, hri, hbc⟩
      · exact Or.inr ⟨c, hri, hbc⟩

/-- A natural number `x` clears `prefixRestraint r e s` if and only if `x` lies strictly above
every active bound `r i s = some c` among higher-priority indices `i < e`. -/
theorem clearsRestraint_prefixRestraint_iff {r : ℕ → ℕ → Option ℕ} {e s x : ℕ} :
    ClearsRestraint (prefixRestraint r e s) x ↔ ∀ i < e, ∀ c, r i s = some c → c < x := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [prefixRestraint_succ, clearsRestraint_maxRestraint_iff, ih, clearsRestraint_iff]
    constructor
    · intro ⟨h₁, h₂⟩ i hi c hri
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h₁ i hlt c hri
      · exact h₂ c hri
    · intro h
      exact ⟨fun i hi ↦ h i (Nat.lt_succ_of_lt hi), h e (Nat.lt_succ_self e)⟩

/-- `prefixRestraintFloor r e s ≤ x` holds if and only if every active bound `r i s = some c` with
`i < e` satisfies `c < x`. -/
theorem prefixRestraintFloor_le_iff {r : ℕ → ℕ → Option ℕ} {e s x : ℕ} :
    prefixRestraintFloor r e s ≤ x ↔ ∀ i < e, ∀ c, r i s = some c → c < x := by
  rw [prefixRestraintFloor_def, restraintFloor_le_iff_clearsRestraint,
    clearsRestraint_prefixRestraint_iff]

/-- Monotonicity of `prefixRestraint r · s` in the priority index with respect to `restraintLe`. -/
theorem restraintLe_prefixRestraint_of_le {r : ℕ → ℕ → Option ℕ} {e₁ e₂ s : ℕ} (h : e₁ ≤ e₂) :
    restraintLe (prefixRestraint r e₁ s) (prefixRestraint r e₂ s) := by
  rw [restraintLe_iff]
  intro b hb
  exact exists_prefixRestraint_eq_some_ge_iff.mpr <|
    let ⟨i, hi, c, hri, hbc⟩ := exists_prefixRestraint_eq_some_ge_iff.mp ⟨b, hb, le_rfl⟩
    ⟨i, hi.trans_le h, c, hri, hbc⟩

/-- Monotonicity of `prefixRestraintFloor r · s` in the priority index. -/
theorem prefixRestraintFloor_mono (r : ℕ → ℕ → Option ℕ) (s : ℕ) :
    Monotone fun e ↦ prefixRestraintFloor r e s :=
  fun _ _ h ↦ restraintFloor_mono_restraintLe (restraintLe_prefixRestraint_of_le h)

/-- Every higher-priority restraint `r i s` (`i < e`) lies at or below `prefixRestraint r e s`. -/
theorem restraintLe_prefixRestraint_of_lt {r : ℕ → ℕ → Option ℕ} {i e s : ℕ} (hi : i < e) :
    restraintLe (r i s) (prefixRestraint r e s) := by
  rw [restraintLe_iff]
  intro b hb
  exact exists_prefixRestraint_eq_some_ge_iff.mpr ⟨i, hi, b, hb, le_rfl⟩

/-- Membership in a prefix-restraint injury batch: `x` injures `prefixRestraint r` at priority `e`
and stage `s` if and only if `x` injures `r` at some higher priority `i < e` at stage `s`. -/
@[grind =]
theorem mem_injuriesAt_prefixRestraint {A : ℕ → Finset ℕ} {r : ℕ → ℕ → Option ℕ} {e s x : ℕ} :
    x ∈ injuriesAt A (prefixRestraint r) e s ↔ ∃ i < e, x ∈ injuriesAt A r i s := by
  rw [mem_injuriesAt, exists_prefixRestraint_eq_some_ge_iff]
  constructor
  · rintro ⟨hx₁, hx₂, i, hi, c, hri, hxc⟩
    exact ⟨i, hi, mem_injuriesAt.mpr ⟨hx₁, hx₂, c, hri, hxc⟩⟩
  · rintro ⟨i, hi, hx⟩
    obtain ⟨hx₁, hx₂, c, hri, hxc⟩ := mem_injuriesAt.mp hx
    exact ⟨hx₁, hx₂, i, hi, c, hri, hxc⟩

/-- At priority `0`, the prefix-restraint injury batch is empty. -/
@[simp]
theorem injuriesAt_prefixRestraint_zero (A : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) (s : ℕ) :
    injuriesAt A (prefixRestraint r) 0 s = ∅ :=
  injuriesAt_eq_empty_of_eq_none (prefixRestraint_zero r s)

/-- Stepping from priority `e` to `e + 1` adjoins the injury batch `injuriesAt A r e s`. -/
@[simp]
theorem injuriesAt_prefixRestraint_succ (A : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) (e s : ℕ) :
    injuriesAt A (prefixRestraint r) (e + 1) s =
      injuriesAt A (prefixRestraint r) e s ∪ injuriesAt A r e s := by
  ext x
  simp only [mem_injuriesAt_prefixRestraint, Finset.mem_union]
  constructor
  · rintro ⟨i, hi, hx⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · exact Or.inl ⟨i, hlt, hx⟩
    · exact Or.inr hx
  · rintro (⟨i, hi, hx⟩ | hx)
    · exact ⟨i, Nat.lt_succ_of_lt hi, hx⟩
    · exact ⟨e, Nat.lt_succ_self e, hx⟩

/-- Exact finite-union decomposition of the prefix-restraint injury batch across `i < e`. -/
theorem injuriesAt_prefixRestraint (A : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) (e s : ℕ) :
    injuriesAt A (prefixRestraint r) e s = (Finset.range e).biUnion fun i ↦ injuriesAt A r i s := by
  ext x
  simp only [mem_injuriesAt_prefixRestraint, Finset.mem_biUnion, Finset.mem_range]

/-- At priority `0`, the prefix-restraint injury event set is empty. -/
@[simp]
theorem injuryEvents_prefixRestraint_zero (A : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) :
    injuryEvents A (prefixRestraint r) 0 = ∅ := by
  ext p
  simp

/-- Stepping from priority `e` to `e + 1` adjoins `injuryEvents A r e`. -/
@[simp]
theorem injuryEvents_prefixRestraint_succ (A : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) (e : ℕ) :
    injuryEvents A (prefixRestraint r) (e + 1) =
      injuryEvents A (prefixRestraint r) e ∪ injuryEvents A r e := by
  ext p
  simp [mem_injuryEvents]

/-- Exact union decomposition of prefix-restraint injury events across `i < e`. -/
theorem injuryEvents_prefixRestraint (A : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) (e : ℕ) :
    injuryEvents A (prefixRestraint r) e = ⋃ i < e, injuryEvents A r i := by
  ext p
  simp only [mem_injuryEvents, mem_injuriesAt_prefixRestraint, mem_iUnion, exists_prop]

/-- At priority `0`, the prefix-restraint injury set is empty. -/
@[simp]
theorem injurySet_prefixRestraint_zero (A : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) :
    injurySet A (prefixRestraint r) 0 = ∅ := by
  ext x
  simp

/-- Stepping from priority `e` to `e + 1` adjoins `injurySet A r e`. -/
@[simp]
theorem injurySet_prefixRestraint_succ (A : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) (e : ℕ) :
    injurySet A (prefixRestraint r) (e + 1) =
      injurySet A (prefixRestraint r) e ∪ injurySet A r e := by
  ext x
  simp [mem_injurySet, injuriesAt_prefixRestraint_succ, exists_or]

/-- Exact union decomposition of the prefix-restraint injury set across `i < e`. -/
theorem injurySet_prefixRestraint (A : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) (e : ℕ) :
    injurySet A (prefixRestraint r) e = ⋃ i < e, injurySet A r i := by
  ext x
  simp only [mem_injurySet, mem_injuriesAt_prefixRestraint, mem_iUnion, exists_prop]
  exact ⟨fun ⟨s, i, hi, hx⟩ ↦ ⟨i, hi, s, hx⟩, fun ⟨i, hi, s, hx⟩ ↦ ⟨s, i, hi, hx⟩⟩

/-- At priority `0`, the prefix-restraint injury stage set is empty. -/
@[simp]
theorem injuryStages_prefixRestraint_zero (A : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) :
    injuryStages A (prefixRestraint r) 0 = ∅ := by
  ext t
  simp [mem_injuryStages]

/-- Stepping from priority `e` to `e + 1` adjoins `injuryStages A r e`. -/
@[simp]
theorem injuryStages_prefixRestraint_succ (A : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) (e : ℕ) :
    injuryStages A (prefixRestraint r) (e + 1) =
      injuryStages A (prefixRestraint r) e ∪ injuryStages A r e := by
  ext (_ | s)
  · simp
  · simp only [succ_mem_injuryStages, mem_union, Finset.Nonempty,
      injuriesAt_prefixRestraint_succ, Finset.mem_union, exists_or]

/-- Exact union decomposition of prefix-restraint injury stages across `i < e`. -/
theorem injuryStages_prefixRestraint (A : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) (e : ℕ) :
    injuryStages A (prefixRestraint r) e = ⋃ i < e, injuryStages A r i := by
  ext (_ | s)
  · simp
  · simp only [succ_mem_injuryStages, mem_iUnion, exists_prop, Finset.Nonempty,
      mem_injuriesAt_prefixRestraint]
    exact ⟨fun ⟨x, i, hi, hx⟩ ↦ ⟨i, hi, x, hx⟩, fun ⟨i, hi, x, hx⟩ ↦ ⟨x, i, hi, hx⟩⟩

/-- If the combined prefix restraint at priority `e` suffers no injury at stage `s`, then no
higher-priority restraint `i < e` suffers an injury at stage `s`. -/
theorem injuriesAt_eq_empty_of_injuriesAt_prefixRestraint_eq_empty {A : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {i e s : ℕ} (hi : i < e)
    (hI : injuriesAt A (prefixRestraint r) e s = ∅) : injuriesAt A r i s = ∅ :=
  Finset.eq_empty_of_forall_notMem fun x hx ↦
    Finset.notMem_empty x (hI ▸ mem_injuriesAt_prefixRestraint.mpr ⟨i, hi, hx⟩)

/-- No-injury preservation across all higher priorities `i < e`: when `A s ⊆ A (s + 1)` and
`injuriesAt A (prefixRestraint r) e s = ∅`, membership in `A` is unchanged up to every active bound
`r i s = some b` with `i < e`. -/
theorem mem_iff_mem_succ_of_injuriesAt_prefixRestraint_eq_empty {A : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {i e s b z : ℕ} (hA : A s ⊆ A (s + 1))
    (hI : injuriesAt A (prefixRestraint r) e s = ∅) (hi : i < e) (hr : r i s = some b)
    (hz : z ≤ b) : z ∈ A s ↔ z ∈ A (s + 1) :=
  mem_iff_mem_succ_of_injuriesAt_eq_empty hA hr
    (injuriesAt_eq_empty_of_injuriesAt_prefixRestraint_eq_empty hi hI) hz

end PrefixInjuryDecomposition

/-! ### Uniform primitive recursiveness and computability -/

section Effectivity

/-- Binary supremum `maxRestraint` on `Option ℕ` is primitive recursive. -/
theorem primrec_maxRestraint : Primrec₂ maxRestraint := by
  have hinner :=
    Primrec.option_casesOn (α := ℕ × Option ℕ) Primrec.snd
      (Primrec.option_some.comp Primrec.fst)
      (Primrec.option_some.comp
        (Primrec.nat_max.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂
  have h :=
    Primrec.option_casesOn (α := Option ℕ × Option ℕ) Primrec.fst Primrec.snd
      (hinner.to₂.comp Primrec.snd (Primrec.snd.comp Primrec.fst)).to₂
  exact h.of_eq fun ⟨u, v⟩ ↦ by cases u <;> cases v <;> rfl

/-- Binary supremum `maxRestraint` on `Option ℕ` is computable. -/
theorem computable_maxRestraint : Computable₂ maxRestraint :=
  primrec_maxRestraint.to_comp

/-- Numerical clearance floor `restraintFloor` is primitive recursive. -/
theorem primrec_restraintFloor : Primrec restraintFloor :=
  (Primrec.option_casesOn Primrec.id (Primrec.const 0)
    (Primrec.succ.comp Primrec.snd).to₂).of_eq fun u ↦ by cases u <;> rfl

/-- Numerical clearance floor `restraintFloor` is computable. -/
theorem computable_restraintFloor : Computable restraintFloor :=
  primrec_restraintFloor.to_comp

/-- Uniform primitive recursiveness of `prefixRestraint r` from primitive recursiveness of `r`. -/
theorem primrec_prefixRestraint {r : ℕ → ℕ → Option ℕ} (hr : Primrec₂ r) :
    Primrec₂ (prefixRestraint r) := by
  have h : Primrec fun p : ℕ × ℕ ↦
      Nat.rec (motive := fun _ ↦ Option ℕ) none
        (fun k acc ↦ maxRestraint acc (r k p.2)) p.1 :=
    Primrec.nat_rec' Primrec.fst (Primrec.const none)
      (primrec_maxRestraint.comp (Primrec.snd.comp Primrec.snd)
        (hr.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))).to₂
  refine h.of_eq fun ⟨e, s⟩ ↦ ?_
  induction e with
  | zero => rfl
  | succ e ih => exact congrArg (maxRestraint · (r e s)) ih

/-- Uniform primitive recursiveness of `prefixRestraintFloor r` from primitive recursiveness of
`r`. -/
theorem primrec_prefixRestraintFloor {r : ℕ → ℕ → Option ℕ} (hr : Primrec₂ r) :
    Primrec₂ (prefixRestraintFloor r) :=
  primrec_restraintFloor.comp (primrec_prefixRestraint hr)

/-- Uniform computability of `prefixRestraint r` from computability of `r`. -/
theorem computable_prefixRestraint {r : ℕ → ℕ → Option ℕ} (hr : Computable₂ r) :
    Computable₂ (prefixRestraint r) := by
  have h : Computable fun p : ℕ × ℕ ↦
      Nat.rec (motive := fun _ ↦ Option ℕ) none
        (fun k acc ↦ maxRestraint acc (r k p.2)) p.1 :=
    Computable.nat_rec Computable.fst (Computable.const none)
      (computable_maxRestraint.comp (Computable.snd.comp Computable.snd)
        (hr.comp (Computable.fst.comp Computable.snd) (Computable.snd.comp Computable.fst))).to₂
  refine h.of_eq fun ⟨e, s⟩ ↦ ?_
  induction e with
  | zero => rfl
  | succ e ih => exact congrArg (maxRestraint · (r e s)) ih

/-- Uniform computability of `prefixRestraintFloor r` from computability of `r`. -/
theorem computable_prefixRestraintFloor {r : ℕ → ℕ → Option ℕ} (hr : Computable₂ r) :
    Computable₂ (prefixRestraintFloor r) :=
  computable_restraintFloor.comp (computable_prefixRestraint hr)

/-- Uniform computability of prefix-restraint injury events when stage membership and `r` are
computable. -/
theorem computablePred_mem_injuryEvents_prefixRestraint {A : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} (hA : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ A p.1)
    (hr : Computable₂ r) :
    ComputablePred fun p : ℕ × ℕ × ℕ ↦ p.2 ∈ injuryEvents A (prefixRestraint r) p.1 :=
  computablePred_mem_injuryEvents hA (computable_prefixRestraint hr)

/-- Uniform computability of nonemptiness of prefix-restraint injury batches when stage membership
and `r` are computable. -/
theorem computablePred_injuriesAt_prefixRestraint_nonempty {A : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} (hA : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ A p.1)
    (hr : Computable₂ r) :
    ComputablePred fun p : ℕ × ℕ ↦ (injuriesAt A (prefixRestraint r) p.1 p.2).Nonempty :=
  computablePred_injuriesAt_nonempty hA (computable_prefixRestraint hr)

/-- Uniform computability of prefix-restraint injury stages when stage membership and `r` are
computable. -/
theorem computablePred_mem_injuryStages_prefixRestraint {A : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} (hA : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ A p.1)
    (hr : Computable₂ r) :
    ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ injuryStages A (prefixRestraint r) p.1 :=
  computablePred_mem_injuryStages hA (computable_prefixRestraint hr)

/-- Uniform computable enumerability of prefix-restraint injury sets when stage membership and `r`
are computable. -/
theorem rePred_mem_injurySet_prefixRestraint {A : ℕ → Finset ℕ} {r : ℕ → ℕ → Option ℕ}
    (hA : ComputablePred fun p : ℕ × ℕ ↦ p.2 ∈ A p.1) (hr : Computable₂ r) :
    REPred fun p : ℕ × ℕ ↦ p.2 ∈ injurySet A (prefixRestraint r) p.1 :=
  rePred_mem_injurySet hA (computable_prefixRestraint hr)

end Effectivity

/-! ### Eventual boundedness, stabilization, cumulative injury bounds, and witness selection -/

section StabilizationAndWitness

/-- Eventual boundedness of individual restraints `r i` for `i < e` implies eventual boundedness of
`prefixRestraint r e` and `prefixRestraintFloor r e`. -/
theorem exists_eventually_bounded_prefixRestraint {r : ℕ → ℕ → Option ℕ} {e : ℕ}
    (h : ∀ i < e, ∃ sᵢ Bᵢ, ∀ s ≥ sᵢ, ∀ b, r i s = some b → b ≤ Bᵢ) :
    ∃ s₀ B, ∀ s ≥ s₀,
      prefixRestraintFloor r e s ≤ B + 1 ∧ ∀ b, prefixRestraint r e s = some b → b ≤ B := by
  induction e with
  | zero => exact ⟨0, 0, fun _ _ ↦ ⟨Nat.zero_le 1, fun _ hb ↦ by cases hb⟩⟩
  | succ e ih =>
    obtain ⟨s₁, B₁, h₁⟩ := ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    obtain ⟨s₂, B₂, h₂⟩ := h e (Nat.lt_succ_self e)
    refine ⟨max s₁ s₂, max B₁ B₂, fun s hs ↦ ?_⟩
    have hs₁ : s₁ ≤ s := (le_max_left s₁ s₂).trans hs
    have hs₂ : s₂ ≤ s := (le_max_right s₁ s₂).trans hs
    have hact : ∀ b, prefixRestraint r (e + 1) s = some b → b ≤ max B₁ B₂ := by
      intro b hb
      rw [prefixRestraint_succ] at hb
      rcases exists_maxRestraint_eq_some_ge_iff.mp ⟨b, hb, le_rfl⟩ with
        ⟨c, hc, hbc⟩ | ⟨c, hc, hbc⟩
      · exact hbc.trans (((h₁ s hs₁).2 c hc).trans (le_max_left B₁ B₂))
      · exact hbc.trans ((h₂ s hs₂ c hc).trans (le_max_right B₁ B₂))
    refine ⟨?_, hact⟩
    rw [prefixRestraintFloor_def]
    cases hp : prefixRestraint r (e + 1) s with
    | none => exact Nat.zero_le _
    | some b =>
      rw [restraintFloor_some]
      exact Nat.add_le_add_right (hact b hp) 1

/-- The cumulative prefix injury set at priority `e` is finite if and only if each higher-priority
injury set `injurySet A r i` (`i < e`) is finite. -/
theorem finite_injurySet_prefixRestraint_iff {A : ℕ → Finset ℕ} {r : ℕ → ℕ → Option ℕ} {e : ℕ} :
    (injurySet A (prefixRestraint r) e).Finite ↔ ∀ i < e, (injurySet A r i).Finite := by
  rw [injurySet_prefixRestraint]
  refine ⟨fun h i hi ↦ h.subset (subset_iUnion₂ (s := fun i _ ↦ injurySet A r i) i hi),
    fun h ↦ ?_⟩
  have hrange : (⋃ i < e, injurySet A r i) = ⋃ i ∈ Finset.range e, injurySet A r i := by
    ext x
    simp
  rw [hrange]
  exact (Finset.range e).finite_toSet.biUnion fun i hi ↦ h i (Finset.mem_range.mp hi)

/-- If every higher-priority restraint `r i` (`i < e`) is eventually bounded, the cumulative prefix
injury set `injurySet A (prefixRestraint r) e` is finite (without assuming `Monotone A`). -/
theorem finite_injurySet_prefixRestraint_of_eventually_bounded {A : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e : ℕ}
    (h : ∀ i < e, ∃ sᵢ Bᵢ, ∀ s ≥ sᵢ, ∀ b, r i s = some b → b ≤ Bᵢ) :
    (injurySet A (prefixRestraint r) e).Finite := by
  obtain ⟨s₀, B, hB⟩ := exists_eventually_bounded_prefixRestraint h
  exact finite_injurySet_of_eventually_bounded fun s hs ↦ (hB s hs).2

/-- Subadditivity of `Set.ncard` for the cumulative prefix injury set across finite higher-priority
injury sets `i < e`. -/
theorem ncard_injurySet_prefixRestraint_le_sum {A : ℕ → Finset ℕ} {r : ℕ → ℕ → Option ℕ} {e : ℕ}
    (h : ∀ i < e, (injurySet A r i).Finite) :
    (injurySet A (prefixRestraint r) e).ncard ≤ ∑ i ∈ Finset.range e, (injurySet A r i).ncard :=
  (finite_injurySet_and_ncard_le_sum_of_causes (fun i ↦ injurySet A r i)
    (fun i ↦ (injurySet A r i).ncard) (fun i hi ↦ ⟨h i hi, le_rfl⟩) fun s _ hx ↦
      let ⟨i, hi, hxi⟩ := mem_injuriesAt_prefixRestraint.mp hx
      ⟨i, hi, mem_injurySet.mpr ⟨s, hxi⟩⟩).2

/-- Under monotone stages and eventual boundedness of `r i` for `i < e`, the set of prefix injury
stages `injuryStages A (prefixRestraint r) e` is finite. -/
theorem finite_injuryStages_prefixRestraint_of_eventually_bounded {A : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e : ℕ} (hA : Monotone A)
    (h : ∀ i < e, ∃ sᵢ Bᵢ, ∀ s ≥ sᵢ, ∀ b, r i s = some b → b ≤ Bᵢ) :
    (injuryStages A (prefixRestraint r) e).Finite :=
  (finite_injurySet_iff_finite_injuryStages hA).mp
    (finite_injurySet_prefixRestraint_of_eventually_bounded h)

/-- Under monotone stages, the number of prefix injury stages is at most the number of injuring
elements in `injurySet A (prefixRestraint r) e`. -/
theorem ncard_injuryStages_prefixRestraint_le {A : ℕ → Finset ℕ} {r : ℕ → ℕ → Option ℕ} {e : ℕ}
    (hA : Monotone A) :
    (injuryStages A (prefixRestraint r) e).ncard ≤ (injurySet A (prefixRestraint r) e).ncard :=
  ncard_injuryStages_le hA

/-- Under monotone stages and finiteness of higher-priority injury sets, the number of prefix
injury stages is bounded by `∑ i ∈ Finset.range e, (injurySet A r i).ncard`. -/
theorem ncard_injuryStages_prefixRestraint_le_sum {A : ℕ → Finset ℕ} {r : ℕ → ℕ → Option ℕ}
    {e : ℕ} (hA : Monotone A) (h : ∀ i < e, (injurySet A r i).Finite) :
    (injuryStages A (prefixRestraint r) e).ncard ≤
      ∑ i ∈ Finset.range e, (injurySet A r i).ncard :=
  (ncard_injuryStages_prefixRestraint_le hA).trans (ncard_injurySet_prefixRestraint_le_sum h)

/-- Under monotone stages and eventual boundedness of `r i` for `i < e`, the number of prefix
injury stages is bounded by `∑ i ∈ Finset.range e, (injurySet A r i).ncard`. -/
theorem ncard_injuryStages_prefixRestraint_le_sum_of_eventually_bounded {A : ℕ → Finset ℕ}
    {r : ℕ → ℕ → Option ℕ} {e : ℕ} (hA : Monotone A)
    (h : ∀ i < e, ∃ sᵢ Bᵢ, ∀ s ≥ sᵢ, ∀ b, r i s = some b → b ≤ Bᵢ) :
    (injuryStages A (prefixRestraint r) e).ncard ≤
      ∑ i ∈ Finset.range e, (injurySet A r i).ncard :=
  ncard_injuryStages_prefixRestraint_le_sum hA <|
    finite_injurySet_prefixRestraint_iff.mp
      (finite_injurySet_prefixRestraint_of_eventually_bounded h)

/-- Under monotone stages, eventual boundedness of `r i` for `i < e` yields an eventually
injury-free tail for `prefixRestraint r` at priority `e`. -/
theorem exists_forall_injuriesAt_prefixRestraint_eq_empty_of_eventually_bounded
    {A : ℕ → Finset ℕ} {r : ℕ → ℕ → Option ℕ} {e : ℕ} (hA : Monotone A)
    (h : ∀ i < e, ∃ sᵢ Bᵢ, ∀ s ≥ sᵢ, ∀ b, r i s = some b → b ≤ Bᵢ) :
    ∃ s₁, ∀ s ≥ s₁, injuriesAt A (prefixRestraint r) e s = ∅ :=
  finite_injuryStages_iff_eventually_eq_empty.mp
    (finite_injuryStages_prefixRestraint_of_eventually_bounded hA h)

/-- Prefix aggregation `foldMaxRestraint u k` of a stage-independent family `u : ℕ → Option ℕ` of
optional inclusive restraints over indices `i < k`. -/
def foldMaxRestraint (u : ℕ → Option ℕ) : ℕ → Option ℕ
  | 0 => none
  | k + 1 => maxRestraint (foldMaxRestraint u k) (u k)

/-- Definitional recursion formula for `foldMaxRestraint`. -/
lemma foldMaxRestraint_def (u : ℕ → Option ℕ) (k : ℕ) :
    foldMaxRestraint u k =
      match k with
      | 0 => none
      | k + 1 => maxRestraint (foldMaxRestraint u k) (u k) := by
  cases k <;> rfl

/-- At `0`, `foldMaxRestraint u 0` is `none`. -/
@[simp, grind =]
lemma foldMaxRestraint_zero (u : ℕ → Option ℕ) : foldMaxRestraint u 0 = none :=
  (rfl)

/-- Stepping from `k` to `k + 1` adjoins `u k` via `maxRestraint`. -/
@[simp, grind =]
lemma foldMaxRestraint_succ (u : ℕ → Option ℕ) (k : ℕ) :
    foldMaxRestraint u (k + 1) = maxRestraint (foldMaxRestraint u k) (u k) :=
  (rfl)

/-- For a stage-constant restraint family `fun i _ ↦ u i`, `prefixRestraint` agrees with
`foldMaxRestraint u`. -/
@[simp]
lemma prefixRestraint_const (u : ℕ → Option ℕ) (e s : ℕ) :
    prefixRestraint (fun i _ ↦ u i) e s = foldMaxRestraint u e := by
  induction e with
  | zero => rfl
  | succ e ih => simp [ih]

/-- Pointwise stabilization of `prefixRestraint`: if each higher-priority restraint `r i s`
(`i < e`) eventually stabilizes to `u i`, then `prefixRestraint r e s` eventually stabilizes to
`foldMaxRestraint u e`. -/
theorem eventually_prefixRestraint_eq_foldMaxRestraint {r : ℕ → ℕ → Option ℕ} {u : ℕ → Option ℕ}
    {e : ℕ} (h : ∀ i < e, ∀ᶠ s in atTop, r i s = u i) :
    ∀ᶠ s in atTop, prefixRestraint r e s = foldMaxRestraint u e := by
  induction e with
  | zero => exact Eventually.of_forall fun _ ↦ rfl
  | succ e ih =>
    exact ((ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)).and (h e (Nat.lt_succ_self e))).mono
      fun s ⟨hs₁, hs₂⟩ ↦ by simp [hs₁, hs₂]

/-- Pointwise stabilization of `prefixRestraintFloor`: if each higher-priority restraint `r i s`
(`i < e`) eventually stabilizes to `u i`, then `prefixRestraintFloor r e s` eventually stabilizes
to `restraintFloor (foldMaxRestraint u e)`. -/
theorem eventually_prefixRestraintFloor_eq {r : ℕ → ℕ → Option ℕ} {u : ℕ → Option ℕ} {e : ℕ}
    (h : ∀ i < e, ∀ᶠ s in atTop, r i s = u i) :
    ∀ᶠ s in atTop, prefixRestraintFloor r e s = restraintFloor (foldMaxRestraint u e) :=
  (eventually_prefixRestraint_eq_foldMaxRestraint h).mono fun _ hs ↦ congrArg restraintFloor hs

/-- Existential stabilization corollary: if each higher-priority restraint `r i s` (`i < e`) is
eventually constant, then `prefixRestraint r e s` is eventually constant. -/
theorem exists_eventually_prefixRestraint_eq {r : ℕ → ℕ → Option ℕ} {e : ℕ}
    (h : ∀ i < e, ∃ u, ∀ᶠ s in atTop, r i s = u) :
    ∃ u, ∀ᶠ s in atTop, prefixRestraint r e s = u := by
  induction e with
  | zero => exact ⟨none, Eventually.of_forall fun _ ↦ rfl⟩
  | succ e ih =>
    obtain ⟨u₁, hu₁⟩ := ih fun i hi ↦ h i (Nat.lt_succ_of_lt hi)
    obtain ⟨u₂, hu₂⟩ := h e (Nat.lt_succ_self e)
    exact ⟨maxRestraint u₁ u₂, (hu₁.and hu₂).mono fun s ⟨hs₁, hs₂⟩ ↦ by simp [hs₁, hs₂]⟩

/-- Abstract positive witness satisfaction: if `W` is a monotone stage enumeration with infinite
limit `stageLimit W`, every higher-priority restraint `r i` (`i < e`) is eventually bounded, and
from some stage `s_act` onward the presence of a candidate `x ∈ W s` above `M` clearing
`prefixRestraint r e s` while `Disjoint (W s) (A s)` forces `(W (s + 1) ∩ A (s + 1)).Nonempty`,
then `(stageLimit W ∩ stageLimit A).Nonempty`. -/
theorem stageLimit_inter_nonempty_of_eventually_bounded_prefixRestraint
    {A W : ℕ → Finset ℕ} {r : ℕ → ℕ → Option ℕ} {e M : ℕ}
    (hW_mono : Monotone W) (hW_inf : (stageLimit W).Infinite)
    (hr_bdd : ∀ i < e, ∃ sᵢ Bᵢ, ∀ s ≥ sᵢ, ∀ b, r i s = some b → b ≤ Bᵢ)
    (h_act : ∃ s_act, ∀ s ≥ s_act, Disjoint (W s) (A s) →
      (∃ x ∈ W s, M < x ∧ prefixRestraintFloor r e s ≤ x) → (W (s + 1) ∩ A (s + 1)).Nonempty) :
    (stageLimit W ∩ stageLimit A).Nonempty := by
  by_contra h_empty
  rw [not_nonempty_iff_eq_empty] at h_empty
  obtain ⟨s₀, B, hB⟩ := exists_eventually_bounded_prefixRestraint hr_bdd
  obtain ⟨s_act, hs_act⟩ := h_act
  obtain ⟨x, hxW_lim, hx_gt⟩ := (hW_inf.sdiff (finite_Iic (max M (B + 1)))).nonempty
  rw [mem_Iic, not_le] at hx_gt
  obtain ⟨s_W, hx_sW⟩ := mem_stageLimit.mp hxW_lim
  let s := max s₀ (max s_act s_W)
  have hs₀ : s₀ ≤ s := le_max_left _ _
  have hs_act_le : s_act ≤ s := (le_max_left _ _).trans (le_max_right _ _)
  have hs_W_le : s_W ≤ s := (le_max_right _ _).trans (le_max_right _ _)
  have hdisj : Disjoint (W s) (A s) := by
    refine Finset.disjoint_left.mpr fun y hyW hyA ↦ ?_
    have hy : y ∈ stageLimit W ∩ stageLimit A :=
      ⟨subset_stageLimit W s hyW, subset_stageLimit A s hyA⟩
    rw [h_empty] at hy
    exact hy
  have hx_Ws : x ∈ W s := hW_mono hs_W_le hx_sW
  have hM_lt : M < x := (le_max_left M (B + 1)).trans_lt hx_gt
  have hfl_le : prefixRestraintFloor r e s ≤ x :=
    (hB s hs₀).1.trans ((le_max_right M (B + 1)).trans hx_gt.le)
  obtain ⟨y, hy⟩ := hs_act s hs_act_le hdisj ⟨x, hx_Ws, hM_lt, hfl_le⟩
  rw [Finset.mem_inter] at hy
  have hy_lim : y ∈ stageLimit W ∩ stageLimit A :=
    ⟨subset_stageLimit W (s + 1) hy.1, subset_stageLimit A (s + 1) hy.2⟩
  rw [h_empty] at hy_lim
  exact hy_lim

/-- Active non-vacuity witness showing that all hypotheses of
`stageLimit_inter_nonempty_of_eventually_bounded_prefixRestraint` hold simultaneously on an
infinite monotone enumeration with an active higher-priority restraint. -/
theorem exists_witness_stageLimit_inter_nonempty :
    ∃ (A W : ℕ → Finset ℕ) (r : ℕ → ℕ → Option ℕ) (e M : ℕ),
      Monotone W ∧ (stageLimit W).Infinite ∧
      (∀ i < e, ∃ sᵢ Bᵢ, ∀ s ≥ sᵢ, ∀ b, r i s = some b → b ≤ Bᵢ) ∧
      (∃ s_act, ∀ s ≥ s_act, Disjoint (W s) (A s) →
        (∃ x ∈ W s, M < x ∧ prefixRestraintFloor r e s ≤ x) →
        (W (s + 1) ∩ A (s + 1)).Nonempty) ∧
      (stageLimit W ∩ stageLimit A).Nonempty := by
  refine ⟨fun s ↦ if s = 0 then ∅ else {1}, fun s ↦ Finset.range (s + 1),
    fun _ _ ↦ some 0, 1, 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro s t hst
    exact Finset.range_mono (Nat.add_le_add_right hst 1)
  · refine infinite_univ.mono fun x _ ↦ mem_stageLimit.mpr ⟨x, Finset.mem_range.mpr x.lt_succ_self⟩
  · refine fun i _ ↦ ⟨0, 0, fun _ _ b hb ↦ ?_⟩
    rw [Option.some.injEq] at hb
    exact hb.symm.le
  · refine ⟨0, fun s _ _ _ ↦ ⟨1, Finset.mem_inter.mpr ⟨?_, ?_⟩⟩⟩
    · exact Finset.mem_range.mpr (by omega)
    · simp
  · exact ⟨1, mem_stageLimit.mpr ⟨1, by simp⟩, mem_stageLimit.mpr ⟨1, by simp⟩⟩

end StabilizationAndWitness

end PaperLib.Priority
