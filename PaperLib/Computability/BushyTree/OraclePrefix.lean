module

public import PaperLib.Computability.TuringDegree.SingleOracle.Enumeration
public import PaperLib.Logic.ReverseMathematics.TuringIdeal

import PaperLib.Computability.TuringDegree.SingleOracle.Use.Basic

-- Proof-only: expose `Code.encodeCode` on constructors for concrete numeral witnesses (`0`, `4`).
import all TauCeti.Computability.SingleOracle.Code

/-!
# Finite-Prefix Oracle Evaluation for Join and Sequence Oracles

This module develops finite-prefix oracle answer tables and fuel-bounded single-oracle evaluation
for total functions `f : ℕ → ℕ` (coded by `cantorGraph f`) and parity joins
`X.turingJoin (cantorGraph f)` relative to an arbitrary set oracle `X : Set ℕ`. These primitives
serve as the effective backbone for bushy-tree forcing and diagonalization over Baire space.

For `τ : List ℕ`, `seqPrefixAnswers τ` answers `p` with `p.unpair.1 < τ.length` using the Cantor
graph of `τ` and returns `none` beyond `τ.length`. Its parity-join counterpart
`joinPrefixAnswers X τ` answers even `2 * m` via `X.indicator 1 m` and odd `2 * m + 1` via
`seqPrefixAnswers τ m`. For effective simulation we also provide the doubly finite computable
table `joinPrefixAnswersBool b τ` (`b : List Bool`) and the empty-oracle table
`joinPrefixAnswersEmpty τ`. Bounded evaluation at fuel `τ.length` defines `evalOnSeqPrefix` and
`evalOnJoinSeqPrefix` via `TauCeti.Oracle.Single.Code.evaln`.

## Main declarations

- Answer tables: `Computability.seqPrefixAnswers`, `Computability.joinPrefixAnswers`,
  `Computability.joinPrefixAnswersBool`, `Computability.joinPrefixAnswersEmpty`, with `_def`,
  `@[simp, grind =]` evaluators, `<+:` monotonicity, agreement with `Code.setAnswers`, and
  `Primrec` proofs (`primrec₂_seqPrefixAnswers`, `primrec₂_joinPrefixAnswersBool`,
  `primrec_joinPrefixAnswersBool`, `primrec₂_joinPrefixAnswersEmpty`).
- Bounded evaluation: `Computability.evalOnSeqPrefix`, `Computability.evalOnJoinSeqPrefix`,
  `evalOnSeqPrefix_mono`, `evalOnJoinSeqPrefix_mono`, `evalOnSeqPrefix_unique`,
  `evalOnJoinSeqPrefix_unique`.
- Agreement with `Code.eval`: `mem_eval_cantorGraph_of_evalOnSeqPrefix`,
  `mem_eval_cantorGraph_iff_exists_evalOnSeqPrefix`,
  `dom_eval_cantorGraph_iff_exists_evalOnSeqPrefix`,
  `mem_eval_turingJoin_cantorGraph_of_evalOnJoinSeqPrefix`,
  `mem_eval_turingJoin_cantorGraph_iff_exists_evalOnJoinSeqPrefix`,
  `dom_eval_turingJoin_cantorGraph_iff_exists_evalOnJoinSeqPrefix`.
- Computability & decidability: `primrec_evalOnSeqPrefix`, `primrec_evalOnJoinSeqPrefix_empty`,
  `primrec_evalOnJoinPrefixBool`, `computableIn_evalOnJoinSeqPrefix`,
  `computablePredIn_evalOnJoinSeqPrefix_eq_some`, `computablePredIn_evalOnJoinSeqPrefix_isSome`,
  `computablePredIn_evalOnSeqPrefix_eq_some`.
- `ComputablePredIn` closure: `computablePredIn_eq`, `computablePredIn_exists_lt`,
  `computablePredIn_forall_lt`, `computablePredIn_exists_le`, `computablePredIn_forall_le`,
  `computablePredIn_exists_lt_of_bound`, `computablePredIn_forall_lt_of_bound`,
  `computablePredIn_imp`, `computablePredIn_iff_pred`.
- Witnesses: `evalOnJoinSeqPrefix_singleton_zero_zero`, `evalOnJoinSeqPrefix_nil_zero_zero`,
  `evalOnSeqPrefix_singleton_zero_zero`, `evalOnSeqPrefix_nil_zero_zero`,
  `evalOnJoinSeqPrefix_oracle_zero`, `evalOnJoinSeqPrefix_oracle_zero_mem_vs_notMem`,
  `evalOnJoinSeqPrefix_oracle_one_eq_one`, `evalOnJoinSeqPrefix_oracle_one_eq_zero`,
  `evalOnSeqPrefix_oracle_zero_sep`.
-/

public section

open Encodable Denumerable TauCeti.Oracle.Single PaperLib.Computability

namespace Computability

/-! ### Finite-prefix oracle answer tables -/

section PrefixAnswers

/-- Finite-prefix oracle answer table for a Cantor-paired function graph: if
`p.unpair.1 < τ.length`, returns `some (if τ[p.unpair.1] = p.unpair.2 then 1 else 0)`; otherwise
returns `none`. -/
def seqPrefixAnswers (τ : List ℕ) (p : ℕ) : Option ℕ :=
  if h : p.unpair.1 < τ.length then some (if τ[p.unpair.1] = p.unpair.2 then 1 else 0) else none

/-- Definitional unfolding of `seqPrefixAnswers`. -/
theorem seqPrefixAnswers_def (τ : List ℕ) (p : ℕ) :
    seqPrefixAnswers τ p =
      if h : p.unpair.1 < τ.length then some (if τ[p.unpair.1] = p.unpair.2 then 1 else 0)
      else none := by rfl

@[simp, grind =]
theorem seqPrefixAnswers_apply (τ : List ℕ) (p : ℕ) :
    seqPrefixAnswers τ p =
      if h : p.unpair.1 < τ.length then some (if τ[p.unpair.1] = p.unpair.2 then 1 else 0)
      else none := by rfl

/-- Equivalent `Option.map` characterization of `seqPrefixAnswers` via `List.getElem?`. -/
theorem seqPrefixAnswers_eq_map_getElem? (τ : List ℕ) (p : ℕ) :
    seqPrefixAnswers τ p = (τ[p.unpair.1]?).map fun v ↦ if v = p.unpair.2 then 1 else 0 := by
  rw [seqPrefixAnswers_def]; by_cases h : p.unpair.1 < τ.length <;> simp [h]

theorem seqPrefixAnswers_nil (p : ℕ) : seqPrefixAnswers [] p = none := by simp

theorem seqPrefixAnswers_pair (τ : List ℕ) (i v : ℕ) :
    seqPrefixAnswers τ (Nat.pair i v) =
      if h : i < τ.length then some (if τ[i] = v then 1 else 0) else none := by simp

theorem seqPrefixAnswers_eq_some_iff {τ : List ℕ} {p y : ℕ} :
    seqPrefixAnswers τ p = some y ↔
      ∃ h : p.unpair.1 < τ.length, y = if τ[p.unpair.1] = p.unpair.2 then 1 else 0 := by
  rw [seqPrefixAnswers_def]; by_cases h : p.unpair.1 < τ.length <;> simp [h, eq_comm]

theorem seqPrefixAnswers_eq_none_iff {τ : List ℕ} {p : ℕ} :
    seqPrefixAnswers τ p = none ↔ τ.length ≤ p.unpair.1 := by
  rw [seqPrefixAnswers_def]
  by_cases h : p.unpair.1 < τ.length
  · simp [h, Nat.not_le.mpr h]
  · simp [h, Nat.le_of_not_lt h]

/-- Monotonicity of `seqPrefixAnswers` under list prefix extension (`<+:`). -/
theorem seqPrefixAnswers_mono {τ τ' : List ℕ} (hpre : τ <+: τ') {p y : ℕ}
    (hy : seqPrefixAnswers τ p = some y) : seqPrefixAnswers τ' p = some y := by
  obtain ⟨t, rfl⟩ := hpre
  obtain ⟨hlt, rfl⟩ := seqPrefixAnswers_eq_some_iff.mp hy
  refine seqPrefixAnswers_eq_some_iff.mpr ⟨Nat.lt_of_lt_of_le hlt (by simp), ?_⟩
  simp [List.getElem_append_left hlt]

/-- Agreement of `seqPrefixAnswers τ` with `Code.setAnswers (cantorGraph f)` when
`p.unpair.1 < τ.length`. -/
theorem seqPrefixAnswers_eq_setAnswers_cantorGraph_of_lt {τ : List ℕ} {f : ℕ → ℕ}
    (hτ : ∀ i (hi : i < τ.length), τ[i] = f i) {p : ℕ} (hp : p.unpair.1 < τ.length) :
    seqPrefixAnswers τ p = Code.setAnswers (cantorGraph f) p := by
  by_cases h : f p.unpair.1 = p.unpair.2 <;> simp [hp, hτ p.unpair.1 hp, mem_cantorGraph_iff, h]

/-- Every defined answer of `seqPrefixAnswers τ` agrees with `Code.setAnswers (cantorGraph f)`. -/
theorem seqPrefixAnswers_eq_setAnswers_cantorGraph_of_some {τ : List ℕ} {f : ℕ → ℕ}
    (hτ : ∀ i (hi : i < τ.length), τ[i] = f i) {p y : ℕ}
    (hy : seqPrefixAnswers τ p = some y) : Code.setAnswers (cantorGraph f) p = some y :=
  (seqPrefixAnswers_eq_setAnswers_cantorGraph_of_lt hτ
    (seqPrefixAnswers_eq_some_iff.mp hy).1).symm.trans hy

/-- On `Set.Iio τ.length`, `seqPrefixAnswers τ` agrees with `Code.setAnswers (cantorGraph f)`. -/
theorem eqOn_seqPrefixAnswers_setAnswers_cantorGraph {τ : List ℕ} {f : ℕ → ℕ}
    (hτ : ∀ i (hi : i < τ.length), τ[i] = f i) :
    Set.EqOn (seqPrefixAnswers τ) (Code.setAnswers (cantorGraph f)) (Set.Iio τ.length) :=
  fun p hp ↦ seqPrefixAnswers_eq_setAnswers_cantorGraph_of_lt hτ
    ((Nat.unpair_left_le p).trans_lt (Set.mem_Iio.mp hp))

/-- `seqPrefixAnswers` is primitive recursive in both the prefix list and the address. -/
theorem primrec₂_seqPrefixAnswers : Primrec₂ seqPrefixAnswers := by
  have hget : Primrec fun q : List ℕ × ℕ ↦ q.1[q.2.unpair.1]? :=
    Primrec.list_getElem?.comp Primrec.fst (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd))
  have hval : Primrec₂ fun (q : List ℕ × ℕ) (v : ℕ) ↦ if v = q.2.unpair.2 then 1 else 0 :=
    (Primrec.ite (Primrec.eq.comp Primrec.snd
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.fst))))
      (Primrec.const 1) (Primrec.const 0)).to₂
  exact (Primrec.option_map hget hval).of_eq fun q ↦ (seqPrefixAnswers_eq_map_getElem? q.1 q.2).symm

/-- Noncomputable parity-join prefix answer table combining `X` on even addresses `2 * m` with
`seqPrefixAnswers τ` on odd addresses `2 * m + 1`. -/
noncomputable def joinPrefixAnswers (X : Set ℕ) (τ : List ℕ) (n : ℕ) : Option ℕ :=
  if n % 2 = 0 then some (X.indicator 1 (n / 2)) else seqPrefixAnswers τ (n / 2)

/-- Definitional unfolding of `joinPrefixAnswers`. -/
theorem joinPrefixAnswers_def (X : Set ℕ) (τ : List ℕ) (n : ℕ) :
    joinPrefixAnswers X τ n =
      if n % 2 = 0 then some (X.indicator 1 (n / 2)) else seqPrefixAnswers τ (n / 2) := by rfl

/-- Explicit `if ... then 1 else 0` form of `joinPrefixAnswers` for a decidable membership
instance at `n / 2 ∈ X`. -/
theorem joinPrefixAnswers_eq_ite (X : Set ℕ) (τ : List ℕ) (n : ℕ) [Decidable (n / 2 ∈ X)] :
    joinPrefixAnswers X τ n =
      if n % 2 = 0 then some (if n / 2 ∈ X then 1 else 0) else seqPrefixAnswers τ (n / 2) := by
  rw [joinPrefixAnswers_def]
  by_cases h : n % 2 = 0
  · by_cases hm : n / 2 ∈ X <;> simp [h, hm]
  · simp [h]

@[simp, grind =]
theorem joinPrefixAnswers_zero (X : Set ℕ) (τ : List ℕ) :
    joinPrefixAnswers X τ 0 = some (X.indicator 1 0) := by simp [joinPrefixAnswers_def]

@[simp, grind =]
theorem joinPrefixAnswers_two_mul (X : Set ℕ) (τ : List ℕ) (m : ℕ) :
    joinPrefixAnswers X τ (2 * m) = some (X.indicator 1 m) := by simp [joinPrefixAnswers_def]

@[simp, grind =]
theorem joinPrefixAnswers_two_mul_add_one (X : Set ℕ) (τ : List ℕ) (m : ℕ) :
    joinPrefixAnswers X τ (2 * m + 1) = seqPrefixAnswers τ m := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [joinPrefixAnswers_def, hdiv]

/-- Monotonicity of `joinPrefixAnswers` under list prefix extension (`<+:`). -/
theorem joinPrefixAnswers_mono {X : Set ℕ} {τ τ' : List ℕ} (hpre : τ <+: τ') {n y : ℕ}
    (hy : joinPrefixAnswers X τ n = some y) : joinPrefixAnswers X τ' n = some y := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · simpa using hy
  · rw [joinPrefixAnswers_two_mul_add_one] at hy ⊢; exact seqPrefixAnswers_mono hpre hy

/-- Every defined answer of `joinPrefixAnswers X τ` agrees with
`Code.setAnswers (X.turingJoin (cantorGraph f))`. -/
theorem joinPrefixAnswers_eq_setAnswers_turingJoin_of_some {X : Set ℕ} {τ : List ℕ} {f : ℕ → ℕ}
    (hτ : ∀ i (hi : i < τ.length), τ[i] = f i) {n y : ℕ}
    (hy : joinPrefixAnswers X τ n = some y) :
    Code.setAnswers (X.turingJoin (cantorGraph f)) n = some y := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [joinPrefixAnswers_two_mul] at hy; rw [Code.setAnswers_apply]
    by_cases hm : m ∈ X <;> simpa [hm] using hy
  · rw [joinPrefixAnswers_two_mul_add_one] at hy
    have hset := seqPrefixAnswers_eq_setAnswers_cantorGraph_of_some hτ hy
    rw [Code.setAnswers_apply] at hset ⊢
    by_cases hm : m ∈ cantorGraph f <;> simpa [hm] using hset

/-- Agreement of `joinPrefixAnswers X τ` with `Code.setAnswers (X.turingJoin (cantorGraph f))` on
all addresses `n < 2 * τ.length`. -/
theorem joinPrefixAnswers_eq_setAnswers_turingJoin_of_lt {X : Set ℕ} {τ : List ℕ} {f : ℕ → ℕ}
    (hτ : ∀ i (hi : i < τ.length), τ[i] = f i) {n : ℕ} (hn : n < 2 * τ.length) :
    joinPrefixAnswers X τ n = Code.setAnswers (X.turingJoin (cantorGraph f)) n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [joinPrefixAnswers_two_mul, Code.setAnswers_apply]
    by_cases hm : m ∈ X <;> simp [hm]
  · have hm : m < τ.length := by omega
    rw [joinPrefixAnswers_two_mul_add_one,
      seqPrefixAnswers_eq_setAnswers_cantorGraph_of_lt hτ ((Nat.unpair_left_le m).trans_lt hm),
      Code.setAnswers_apply, Code.setAnswers_apply]
    by_cases hmem : m ∈ cantorGraph f <;> simp [hmem]

/-- On `Set.Iio τ.length`, `joinPrefixAnswers X τ` agrees with
`Code.setAnswers (X.turingJoin (cantorGraph f))`. -/
theorem eqOn_joinPrefixAnswers_setAnswers_turingJoin {X : Set ℕ} {τ : List ℕ} {f : ℕ → ℕ}
    (hτ : ∀ i (hi : i < τ.length), τ[i] = f i) :
    Set.EqOn (joinPrefixAnswers X τ) (Code.setAnswers (X.turingJoin (cantorGraph f)))
      (Set.Iio τ.length) :=
  fun _ hn ↦ joinPrefixAnswers_eq_setAnswers_turingJoin_of_lt hτ
    (Nat.lt_of_lt_of_le (Set.mem_Iio.mp hn) (by omega))

/-- Doubly finite computable answer table truncating both `X` to a Boolean prefix `b : List Bool`
and the sequence oracle to `τ : List ℕ`. -/
def joinPrefixAnswersBool (b : List Bool) (τ : List ℕ) (n : ℕ) : Option ℕ :=
  if n % 2 = 0 then
    match b[n / 2]? with
    | some v => some (if v then 1 else 0)
    | none => none
  else seqPrefixAnswers τ (n / 2)

/-- Definitional unfolding of `joinPrefixAnswersBool`. -/
theorem joinPrefixAnswersBool_def (b : List Bool) (τ : List ℕ) (n : ℕ) :
    joinPrefixAnswersBool b τ n =
      if n % 2 = 0 then
        match b[n / 2]? with
        | some v => some (if v then 1 else 0)
        | none => none
      else seqPrefixAnswers τ (n / 2) := by rfl

/-- `Option.map` representation of `joinPrefixAnswersBool`. -/
theorem joinPrefixAnswersBool_eq_map_getElem? (b : List Bool) (τ : List ℕ) (n : ℕ) :
    joinPrefixAnswersBool b τ n =
      if n % 2 = 0 then (b[n / 2]?).map fun v ↦ if v then 1 else 0
      else seqPrefixAnswers τ (n / 2) := by
  rw [joinPrefixAnswersBool_def]
  by_cases h : n % 2 = 0
  · cases b[n / 2]? <;> simp [h]
  · simp [h]

@[simp, grind =]
theorem joinPrefixAnswersBool_zero (b : List Bool) (τ : List ℕ) :
    joinPrefixAnswersBool b τ 0 = (b[0]?).map fun v ↦ if v then 1 else 0 := by
  simp [joinPrefixAnswersBool_eq_map_getElem?]

@[simp, grind =]
theorem joinPrefixAnswersBool_two_mul (b : List Bool) (τ : List ℕ) (m : ℕ) :
    joinPrefixAnswersBool b τ (2 * m) = (b[m]?).map fun v ↦ if v then 1 else 0 := by
  simp [joinPrefixAnswersBool_eq_map_getElem?]

@[simp, grind =]
theorem joinPrefixAnswersBool_two_mul_add_one (b : List Bool) (τ : List ℕ) (m : ℕ) :
    joinPrefixAnswersBool b τ (2 * m + 1) = seqPrefixAnswers τ m := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [joinPrefixAnswersBool_def, hdiv]

/-- Monotonicity of `joinPrefixAnswersBool` under prefix extension in both `b` and `τ`. -/
theorem joinPrefixAnswersBool_mono {b b' : List Bool} {τ τ' : List ℕ}
    (hb : b <+: b') (hτ : τ <+: τ') {n y : ℕ} (hy : joinPrefixAnswersBool b τ n = some y) :
    joinPrefixAnswersBool b' τ' n = some y := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [joinPrefixAnswersBool_two_mul] at hy ⊢
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨s, rfl⟩ := hb
    have hlt : m < b.length := by
      by_contra hge; rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hv; cases hv
    rw [List.getElem?_append_left hlt, hv, Option.map_some]
  · rw [joinPrefixAnswersBool_two_mul_add_one] at hy ⊢; exact seqPrefixAnswers_mono hτ hy

/-- Agreement of `joinPrefixAnswersBool b τ` with `joinPrefixAnswers X τ` below `2 * b.length`. -/
theorem joinPrefixAnswersBool_eq_joinPrefixAnswers_of_lt {X : Set ℕ} {b : List Bool}
    (hb : ∀ m (hm : m < b.length), b[m] = true ↔ m ∈ X) (τ : List ℕ) {n : ℕ}
    (hn : n < 2 * b.length) : joinPrefixAnswersBool b τ n = joinPrefixAnswers X τ n := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hm : m < b.length := by omega
    rw [joinPrefixAnswersBool_two_mul, joinPrefixAnswers_two_mul, List.getElem?_eq_getElem hm,
      Option.map_some]
    by_cases hmem : m ∈ X
    · simp [hmem, (hb m hm).mpr hmem]
    · simp [hmem, Bool.eq_false_iff.mpr (mt (hb m hm).mp hmem)]
  · rw [joinPrefixAnswersBool_two_mul_add_one, joinPrefixAnswers_two_mul_add_one]

/-- On `Set.Iio k`, `joinPrefixAnswersBool` against the length-`k` indicator prefix of `X` agrees
with `joinPrefixAnswers X τ`. -/
theorem eqOn_joinPrefixAnswersBool_joinPrefixAnswers (X : Set ℕ) (τ : List ℕ) (k : ℕ) :
    Set.EqOn (joinPrefixAnswersBool ((List.range k).map fun m ↦ X.indicator 1 m == 1) τ)
      (joinPrefixAnswers X τ) (Set.Iio k) := by
  intro n hn
  refine joinPrefixAnswersBool_eq_joinPrefixAnswers_of_lt ?_ τ ?_
  · intro m hm; simp only [List.getElem_map, List.getElem_range]
    by_cases hmem : m ∈ X <;> simp [hmem]
  · have : n < k := Set.mem_Iio.mp hn; simp only [List.length_map, List.length_range]; omega

/-- `joinPrefixAnswersBool` is primitive recursive in `((b, τ), n)`. -/
theorem primrec₂_joinPrefixAnswersBool :
    Primrec₂ fun (q : List Bool × List ℕ) (n : ℕ) ↦ joinPrefixAnswersBool q.1 q.2 n := by
  have hmod : PrimrecPred fun p : (List Bool × List ℕ) × ℕ ↦ p.2 % 2 = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
  have hdiv : Primrec fun p : (List Bool × List ℕ) × ℕ ↦ p.2 / 2 :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  have hget : Primrec fun p : (List Bool × List ℕ) × ℕ ↦ p.1.1[p.2 / 2]? :=
    Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) hdiv
  have htoNat : Primrec fun v : Bool ↦ if v then (1 : ℕ) else 0 :=
    (Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).of_eq fun v ↦ by cases v <;> rfl
  have heven : Primrec fun p : (List Bool × List ℕ) × ℕ ↦
      (p.1.1[p.2 / 2]?).map fun v ↦ if v then (1 : ℕ) else 0 :=
    Primrec.option_map hget (htoNat.comp Primrec.snd).to₂
  have hodd : Primrec fun p : (List Bool × List ℕ) × ℕ ↦ seqPrefixAnswers p.1.2 (p.2 / 2) :=
    primrec₂_seqPrefixAnswers.comp (Primrec.snd.comp Primrec.fst) hdiv
  exact (Primrec.ite hmod heven hodd).of_eq fun p ↦
    (joinPrefixAnswersBool_eq_map_getElem? p.1.1 p.1.2 p.2).symm

/-- Uncurried `Primrec` statement for `joinPrefixAnswersBool` on `List Bool × List ℕ × ℕ`. -/
theorem primrec_joinPrefixAnswersBool :
    Primrec fun p : List Bool × List ℕ × ℕ ↦ joinPrefixAnswersBool p.1 p.2.1 p.2.2 :=
  primrec₂_joinPrefixAnswersBool.comp
    (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)) (Primrec.snd.comp Primrec.snd)

/-- Computable parity-join prefix answer table for the empty oracle `X = ∅`: even addresses return
`some 0` and odd addresses return `seqPrefixAnswers τ (n / 2)`. -/
def joinPrefixAnswersEmpty (τ : List ℕ) (n : ℕ) : Option ℕ :=
  if n % 2 = 0 then some 0 else seqPrefixAnswers τ (n / 2)

/-- Definitional unfolding of `joinPrefixAnswersEmpty`. -/
theorem joinPrefixAnswersEmpty_def (τ : List ℕ) (n : ℕ) :
    joinPrefixAnswersEmpty τ n =
      if n % 2 = 0 then some 0 else seqPrefixAnswers τ (n / 2) := by rfl

@[simp, grind =]
theorem joinPrefixAnswersEmpty_zero (τ : List ℕ) : joinPrefixAnswersEmpty τ 0 = some 0 := by
  simp [joinPrefixAnswersEmpty_def]

@[simp, grind =]
theorem joinPrefixAnswersEmpty_two_mul (τ : List ℕ) (m : ℕ) :
    joinPrefixAnswersEmpty τ (2 * m) = some 0 := by simp [joinPrefixAnswersEmpty_def]

@[simp, grind =]
theorem joinPrefixAnswersEmpty_two_mul_add_one (τ : List ℕ) (m : ℕ) :
    joinPrefixAnswersEmpty τ (2 * m + 1) = seqPrefixAnswers τ m := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [joinPrefixAnswersEmpty_def, hdiv]

/-- Pointwise agreement between `joinPrefixAnswersEmpty τ` and `joinPrefixAnswers ∅ τ`. -/
theorem joinPrefixAnswersEmpty_eq_joinPrefixAnswers (τ : List ℕ) (n : ℕ) :
    joinPrefixAnswersEmpty τ n = joinPrefixAnswers ∅ τ n := by
  rw [joinPrefixAnswersEmpty_def, joinPrefixAnswers_def]; simp

/-- Monotonicity of `joinPrefixAnswersEmpty` under list prefix extension (`<+:`). -/
theorem joinPrefixAnswersEmpty_mono {τ τ' : List ℕ} (hpre : τ <+: τ') {n y : ℕ}
    (hy : joinPrefixAnswersEmpty τ n = some y) : joinPrefixAnswersEmpty τ' n = some y := by
  rw [joinPrefixAnswersEmpty_eq_joinPrefixAnswers] at hy ⊢; exact joinPrefixAnswers_mono hpre hy

/-- `joinPrefixAnswersEmpty` is primitive recursive in both the prefix list and the address. -/
theorem primrec₂_joinPrefixAnswersEmpty : Primrec₂ joinPrefixAnswersEmpty := by
  have hmod : PrimrecPred fun p : List ℕ × ℕ ↦ p.2 % 2 = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
  have hdiv : Primrec fun p : List ℕ × ℕ ↦ p.2 / 2 :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  exact (Primrec.ite hmod (Primrec.const (some 0))
    (primrec₂_seqPrefixAnswers.comp Primrec.fst hdiv)).of_eq fun p ↦
    (joinPrefixAnswersEmpty_def p.1 p.2).symm

end PrefixAnswers

/-! ### Bounded evaluation on sequence and join prefixes -/

section BoundedEvaluation

private theorem evaln_eq_of_eqOn_Iio {σ₁ σ₂ : ℕ → Option ℕ} {k : ℕ} {c : Code} {x : ℕ}
    (h : Set.EqOn σ₁ σ₂ (Set.Iio k)) : Code.evaln σ₁ k c x = Code.evaln σ₂ k c x := by
  apply Option.ext; intro d
  constructor <;> intro hd
  · exact Code.evaln_eq_some_of_eqOn hd (h.mono (Set.Iio_subset_Iio (Code.evaln_use_le hd)))
  · exact Code.evaln_eq_some_of_eqOn hd (h.symm.mono (Set.Iio_subset_Iio (Code.evaln_use_le hd)))

/-- Bounded evaluation of single-oracle program number `e` on input `x` with fuel `τ.length`
against the parity-join prefix oracle `joinPrefixAnswers X τ`. -/
noncomputable def evalOnJoinSeqPrefix (X : Set ℕ) (τ : List ℕ) (e x : ℕ) : Option ℕ :=
  (Code.evaln (joinPrefixAnswers X τ) τ.length (Code.ofNatCode e) x).map Code.Halt.output

/-- Bounded evaluation of single-oracle program number `e` on input `x` with fuel `τ.length`
against the sequence prefix oracle `seqPrefixAnswers τ`. -/
def evalOnSeqPrefix (τ : List ℕ) (e x : ℕ) : Option ℕ :=
  (Code.evaln (seqPrefixAnswers τ) τ.length (Code.ofNatCode e) x).map Code.Halt.output

/-- Definitional unfolding of `evalOnJoinSeqPrefix`. -/
theorem evalOnJoinSeqPrefix_def (X : Set ℕ) (τ : List ℕ) (e x : ℕ) :
    evalOnJoinSeqPrefix X τ e x =
      (Code.evaln (joinPrefixAnswers X τ) τ.length (Code.ofNatCode e) x).map Code.Halt.output := by
  rfl

/-- Definitional unfolding of `evalOnSeqPrefix`. -/
theorem evalOnSeqPrefix_def (τ : List ℕ) (e x : ℕ) :
    evalOnSeqPrefix τ e x =
      (Code.evaln (seqPrefixAnswers τ) τ.length (Code.ofNatCode e) x).map Code.Halt.output := by
  rfl

@[simp, grind =]
theorem evalOnJoinSeqPrefix_nil (X : Set ℕ) (e x : ℕ) : evalOnJoinSeqPrefix X [] e x = none := by
  simp [evalOnJoinSeqPrefix_def]

@[simp, grind =]
theorem evalOnSeqPrefix_nil (e x : ℕ) : evalOnSeqPrefix [] e x = none := by
  simp [evalOnSeqPrefix_def]

theorem evalOnJoinSeqPrefix_eq_some_iff {X : Set ℕ} {τ : List ℕ} {e x y : ℕ} :
    evalOnJoinSeqPrefix X τ e x = some y ↔
      ∃ d : Code.Halt,
        Code.evaln (joinPrefixAnswers X τ) τ.length (Code.ofNatCode e) x = some d ∧
          d.output = y := by rw [evalOnJoinSeqPrefix_def, Option.map_eq_some_iff]

theorem evalOnSeqPrefix_eq_some_iff {τ : List ℕ} {e x y : ℕ} :
    evalOnSeqPrefix τ e x = some y ↔
      ∃ d : Code.Halt,
        Code.evaln (seqPrefixAnswers τ) τ.length (Code.ofNatCode e) x = some d ∧
          d.output = y := by rw [evalOnSeqPrefix_def, Option.map_eq_some_iff]

/-- A successful run of `evalOnJoinSeqPrefix` requires `x < τ.length`. -/
theorem evalOnJoinSeqPrefix_bound {X : Set ℕ} {τ : List ℕ} {e x y : ℕ}
    (h : evalOnJoinSeqPrefix X τ e x = some y) : x < τ.length :=
  let ⟨_, hd, _⟩ := evalOnJoinSeqPrefix_eq_some_iff.mp h; Code.evaln_bound hd

/-- A successful run of `evalOnSeqPrefix` requires `x < τ.length`. -/
theorem evalOnSeqPrefix_bound {τ : List ℕ} {e x y : ℕ}
    (h : evalOnSeqPrefix τ e x = some y) : x < τ.length :=
  let ⟨_, hd, _⟩ := evalOnSeqPrefix_eq_some_iff.mp h; Code.evaln_bound hd

/-- When `τ.length ≤ x`, `evalOnJoinSeqPrefix` returns `none`. -/
theorem evalOnJoinSeqPrefix_eq_none_of_le {X : Set ℕ} {τ : List ℕ} {e x : ℕ}
    (h : τ.length ≤ x) : evalOnJoinSeqPrefix X τ e x = none := by
  rw [evalOnJoinSeqPrefix_def, Code.evaln_eq_none_of_le h, Option.map_none]

/-- When `τ.length ≤ x`, `evalOnSeqPrefix` returns `none`. -/
theorem evalOnSeqPrefix_eq_none_of_le {τ : List ℕ} {e x : ℕ}
    (h : τ.length ≤ x) : evalOnSeqPrefix τ e x = none := by
  rw [evalOnSeqPrefix_def, Code.evaln_eq_none_of_le h, Option.map_none]

/-- **Monotonicity of `evalOnJoinSeqPrefix`.** Extending `τ <+: τ'` preserves convergent runs. -/
theorem evalOnJoinSeqPrefix_mono {X : Set ℕ} {τ τ' : List ℕ} (hpre : τ <+: τ') {e x y : ℕ}
    (h : evalOnJoinSeqPrefix X τ e x = some y) : evalOnJoinSeqPrefix X τ' e x = some y := by
  obtain ⟨d, hd, rfl⟩ := evalOnJoinSeqPrefix_eq_some_iff.mp h
  exact evalOnJoinSeqPrefix_eq_some_iff.mpr ⟨d, Code.evaln_mono hpre.length_le
    (PaperLib.Oracle.Single.Code.evaln_eq_some_of_forall_lt_use hd fun _ _ _ hy ↦
      joinPrefixAnswers_mono hpre hy), rfl⟩

/-- **Monotonicity of `evalOnSeqPrefix`.** Extending `τ <+: τ'` preserves convergent runs. -/
theorem evalOnSeqPrefix_mono {τ τ' : List ℕ} (hpre : τ <+: τ') {e x y : ℕ}
    (h : evalOnSeqPrefix τ e x = some y) : evalOnSeqPrefix τ' e x = some y := by
  obtain ⟨d, hd, rfl⟩ := evalOnSeqPrefix_eq_some_iff.mp h
  exact evalOnSeqPrefix_eq_some_iff.mpr ⟨d, Code.evaln_mono hpre.length_le
    (PaperLib.Oracle.Single.Code.evaln_eq_some_of_forall_lt_use hd fun _ _ _ hy ↦
      seqPrefixAnswers_mono hpre hy), rfl⟩

/-- Compatible prefixes yielding outputs under `evalOnJoinSeqPrefix` produce equal outputs. -/
theorem evalOnJoinSeqPrefix_unique {X : Set ℕ} {τ₁ τ₂ τ' : List ℕ}
    (h₁ : τ₁ <+: τ') (h₂ : τ₂ <+: τ') {e x y₁ y₂ : ℕ}
    (hy₁ : evalOnJoinSeqPrefix X τ₁ e x = some y₁)
    (hy₂ : evalOnJoinSeqPrefix X τ₂ e x = some y₂) : y₁ = y₂ :=
  Option.some.inj ((evalOnJoinSeqPrefix_mono h₁ hy₁).symm.trans (evalOnJoinSeqPrefix_mono h₂ hy₂))

/-- Compatible prefixes yielding outputs under `evalOnSeqPrefix` produce equal outputs. -/
theorem evalOnSeqPrefix_unique {τ₁ τ₂ τ' : List ℕ}
    (h₁ : τ₁ <+: τ') (h₂ : τ₂ <+: τ') {e x y₁ y₂ : ℕ}
    (hy₁ : evalOnSeqPrefix τ₁ e x = some y₁) (hy₂ : evalOnSeqPrefix τ₂ e x = some y₂) : y₁ = y₂ :=
  Option.some.inj ((evalOnSeqPrefix_mono h₁ hy₁).symm.trans (evalOnSeqPrefix_mono h₂ hy₂))

/-- For `X = ∅`, `evalOnJoinSeqPrefix ∅` coincides with `evaln` on `joinPrefixAnswersEmpty`. -/
theorem evalOnJoinSeqPrefix_empty_eq (τ : List ℕ) (e x : ℕ) :
    evalOnJoinSeqPrefix ∅ τ e x =
      (Code.evaln (joinPrefixAnswersEmpty τ) τ.length (Code.ofNatCode e) x).map
        Code.Halt.output := by
  rw [evalOnJoinSeqPrefix_def, show joinPrefixAnswers ∅ τ = joinPrefixAnswersEmpty τ from
    funext fun n ↦ (joinPrefixAnswersEmpty_eq_joinPrefixAnswers τ n).symm]

/-- At fuel `τ.length`, `evalOnJoinSeqPrefix X` coincides with `evaln` against
`joinPrefixAnswersBool` for the length-`τ.length` indicator prefix of `X`. -/
theorem evalOnJoinSeqPrefix_eq_evaln_bool (X : Set ℕ) (τ : List ℕ) (e x : ℕ) :
    evalOnJoinSeqPrefix X τ e x =
      (Code.evaln
        (joinPrefixAnswersBool ((List.range τ.length).map fun m ↦ X.indicator 1 m == 1) τ)
        τ.length (Code.ofNatCode e) x).map Code.Halt.output := by
  rw [evalOnJoinSeqPrefix_def]
  congr 1
  exact evaln_eq_of_eqOn_Iio (eqOn_joinPrefixAnswersBool_joinPrefixAnswers X τ τ.length).symm

end BoundedEvaluation

/-! ### Agreement with unbounded single-oracle evaluation -/

section Agreement

private theorem setAnswers_eq_some_iff_mem_oracle (A : Set ℕ) (z y : ℕ) :
    Code.setAnswers A z = some y ↔ y ∈ A.oracle z := by simp [eq_comm]

private theorem exists_evaln_of_mem_eval_of_eqOn {A : Set ℕ} {f : ℕ → ℕ}
    {σ : List ℕ → ℕ → Option ℕ} {e x y : ℕ}
    (hσ : ∀ (τ : List ℕ), (∀ i (hi : i < τ.length), τ[i] = f i) →
      Set.EqOn (σ τ) (Code.setAnswers A) (Set.Iio τ.length))
    (hy : y ∈ Code.eval A.oracle (Code.ofNatCode e) x) :
    ∃ (n : ℕ) (d : Code.Halt),
      Code.evaln (σ (List.ofFn fun i : Fin n ↦ f i))
        (List.ofFn fun i : Fin n ↦ f i).length (Code.ofNatCode e) x = some d ∧
        d.output = y := by
  obtain ⟨k, d, hd, rfl⟩ :=
    (Code.mem_eval_iff_exists_evaln (setAnswers_eq_some_iff_mem_oracle A)).mp hy
  refine ⟨k, d, ?_, rfl⟩
  have heq : Set.EqOn (Code.setAnswers A) (σ (List.ofFn fun i : Fin k ↦ f i)) (Set.Iio d.use) :=
    (hσ _ fun i _ ↦ by simp).symm.mono
      (Set.Iio_subset_Iio (by rw [List.length_ofFn]; exact Code.evaln_use_le hd))
  rw [List.length_ofFn]
  exact Code.evaln_eq_some_of_eqOn hd heq

/-- **Soundness for `evalOnJoinSeqPrefix`.** If `τ` is a prefix of `f` and
`evalOnJoinSeqPrefix X τ e x = some y`, then `y` is the output of program `e` on `x` relative to
`(X.turingJoin (cantorGraph f)).oracle`. -/
theorem mem_eval_turingJoin_cantorGraph_of_evalOnJoinSeqPrefix {X : Set ℕ} {τ : List ℕ}
    {f : ℕ → ℕ} (hτ : ∀ i (hi : i < τ.length), τ[i] = f i) {e x y : ℕ}
    (h : evalOnJoinSeqPrefix X τ e x = some y) :
    y ∈ Code.eval (X.turingJoin (cantorGraph f)).oracle (Code.ofNatCode e) x := by
  obtain ⟨d, hd, rfl⟩ := evalOnJoinSeqPrefix_eq_some_iff.mp h
  exact Code.evaln_sound hd fun z _ v hv ↦ (setAnswers_eq_some_iff_mem_oracle _ z v).mp
    (joinPrefixAnswers_eq_setAnswers_turingJoin_of_some hτ hv)

/-- **Soundness and completeness for `evalOnJoinSeqPrefix`.** Program `e` halts with output `y`
on `x` relative to `(X.turingJoin (cantorGraph f)).oracle` iff some initial segment
`List.ofFn (fun i : Fin n ↦ f i)` satisfies `evalOnJoinSeqPrefix X ... e x = some y`. -/
theorem mem_eval_turingJoin_cantorGraph_iff_exists_evalOnJoinSeqPrefix {X : Set ℕ} {f : ℕ → ℕ}
    {e x y : ℕ} :
    y ∈ Code.eval (X.turingJoin (cantorGraph f)).oracle (Code.ofNatCode e) x ↔
      ∃ n : ℕ, evalOnJoinSeqPrefix X (List.ofFn fun i : Fin n ↦ f i) e x = some y := by
  refine ⟨fun hy ↦ ?_,
    fun ⟨_, hn⟩ ↦ mem_eval_turingJoin_cantorGraph_of_evalOnJoinSeqPrefix (fun _ _ ↦ by simp) hn⟩
  obtain ⟨n, d, hd, ho⟩ := exists_evaln_of_mem_eval_of_eqOn
    (fun _ hτ ↦ eqOn_joinPrefixAnswers_setAnswers_turingJoin hτ) hy
  exact ⟨n, evalOnJoinSeqPrefix_eq_some_iff.mpr ⟨d, hd, ho⟩⟩

/-- Halting domain characterization for `evalOnJoinSeqPrefix`. -/
theorem dom_eval_turingJoin_cantorGraph_iff_exists_evalOnJoinSeqPrefix {X : Set ℕ} {f : ℕ → ℕ}
    {e x : ℕ} :
    (Code.eval (X.turingJoin (cantorGraph f)).oracle (Code.ofNatCode e) x).Dom ↔
      ∃ n : ℕ, (evalOnJoinSeqPrefix X (List.ofFn fun i : Fin n ↦ f i) e x).isSome := by
  rw [Part.dom_iff_mem]
  simp only [mem_eval_turingJoin_cantorGraph_iff_exists_evalOnJoinSeqPrefix,
    Option.isSome_iff_exists]
  exact ⟨fun ⟨y, n, hn⟩ ↦ ⟨n, y, hn⟩, fun ⟨n, y, hn⟩ ↦ ⟨y, n, hn⟩⟩

/-- **Soundness for `evalOnSeqPrefix`.** If `τ` is a prefix of `f` and
`evalOnSeqPrefix τ e x = some y`, then `y` is the output of program `e` on `x` relative to
`(cantorGraph f).oracle`. -/
theorem mem_eval_cantorGraph_of_evalOnSeqPrefix {τ : List ℕ} {f : ℕ → ℕ}
    (hτ : ∀ i (hi : i < τ.length), τ[i] = f i) {e x y : ℕ}
    (h : evalOnSeqPrefix τ e x = some y) :
    y ∈ Code.eval (cantorGraph f).oracle (Code.ofNatCode e) x := by
  obtain ⟨d, hd, rfl⟩ := evalOnSeqPrefix_eq_some_iff.mp h
  exact Code.evaln_sound hd fun z _ v hv ↦ (setAnswers_eq_some_iff_mem_oracle _ z v).mp
    (seqPrefixAnswers_eq_setAnswers_cantorGraph_of_some hτ hv)

/-- **Soundness and completeness for `evalOnSeqPrefix`.** Program `e` halts with output `y` on
`x` relative to `(cantorGraph f).oracle` iff some initial segment
`List.ofFn (fun i : Fin n ↦ f i)` satisfies `evalOnSeqPrefix ... e x = some y`. -/
theorem mem_eval_cantorGraph_iff_exists_evalOnSeqPrefix {f : ℕ → ℕ} {e x y : ℕ} :
    y ∈ Code.eval (cantorGraph f).oracle (Code.ofNatCode e) x ↔
      ∃ n : ℕ, evalOnSeqPrefix (List.ofFn fun i : Fin n ↦ f i) e x = some y := by
  refine ⟨fun hy ↦ ?_,
    fun ⟨_, hn⟩ ↦ mem_eval_cantorGraph_of_evalOnSeqPrefix (fun _ _ ↦ by simp) hn⟩
  obtain ⟨n, d, hd, ho⟩ := exists_evaln_of_mem_eval_of_eqOn
    (fun _ hτ ↦ eqOn_seqPrefixAnswers_setAnswers_cantorGraph hτ) hy
  exact ⟨n, evalOnSeqPrefix_eq_some_iff.mpr ⟨d, hd, ho⟩⟩

/-- Halting domain characterization for `evalOnSeqPrefix`. -/
theorem dom_eval_cantorGraph_iff_exists_evalOnSeqPrefix {f : ℕ → ℕ} {e x : ℕ} :
    (Code.eval (cantorGraph f).oracle (Code.ofNatCode e) x).Dom ↔
      ∃ n : ℕ, (evalOnSeqPrefix (List.ofFn fun i : Fin n ↦ f i) e x).isSome := by
  rw [Part.dom_iff_mem]
  simp only [mem_eval_cantorGraph_iff_exists_evalOnSeqPrefix, Option.isSome_iff_exists]
  exact ⟨fun ⟨y, n, hn⟩ ↦ ⟨n, y, hn⟩, fun ⟨n, y, hn⟩ ↦ ⟨y, n, hn⟩⟩

end Agreement

/-! ### Primitive-recursive and oracle-computable decidability -/

section ComputabilityAPI

private theorem primrec_ofNatCode : Primrec Code.ofNatCode :=
  (Primrec.ofNat Code).of_eq fun _ ↦ rfl

private theorem primrec_evalArgs :
    Primrec fun p : List ℕ × ℕ × ℕ ↦ (p.1, p.1.length, Code.ofNatCode p.2.1, p.2.2) :=
  Primrec.fst.pair <| (Primrec.list_length.comp Primrec.fst).pair <|
    (primrec_ofNatCode.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)

private theorem primrec_proj_triple :
    Primrec fun p : List ℕ × ℕ × ℕ × ℕ ↦ (p.1, p.2.1, p.2.2.1) :=
  Primrec.fst.pair <|
    (Primrec.fst.comp Primrec.snd).pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))

/-- Bounded evaluation `evalOnSeqPrefix` is primitive recursive in `(τ, e, x)`. -/
theorem primrec_evalOnSeqPrefix :
    Primrec fun p : List ℕ × ℕ × ℕ ↦ evalOnSeqPrefix p.1 p.2.1 p.2.2 :=
  (Primrec.option_map ((Code.primrec_evaln primrec₂_seqPrefixAnswers).comp primrec_evalArgs)
    (Code.Halt.primrec_output.comp Primrec.snd).to₂).of_eq fun p ↦
    (evalOnSeqPrefix_def p.1 p.2.1 p.2.2).symm

/-- Bounded evaluation `evalOnJoinSeqPrefix ∅` against the empty oracle is primitive recursive. -/
theorem primrec_evalOnJoinSeqPrefix_empty :
    Primrec fun p : List ℕ × ℕ × ℕ ↦ evalOnJoinSeqPrefix ∅ p.1 p.2.1 p.2.2 :=
  (Primrec.option_map ((Code.primrec_evaln primrec₂_joinPrefixAnswersEmpty).comp primrec_evalArgs)
    (Code.Halt.primrec_output.comp Primrec.snd).to₂).of_eq fun p ↦
    (evalOnJoinSeqPrefix_empty_eq p.1 p.2.1 p.2.2).symm

/-- Bounded evaluation against `joinPrefixAnswersBool` is primitive recursive in `(b, τ, e, x)`. -/
theorem primrec_evalOnJoinPrefixBool :
    Primrec fun p : List Bool × List ℕ × ℕ × ℕ ↦
      (Code.evaln (joinPrefixAnswersBool p.1 p.2.1) p.2.1.length
        (Code.ofNatCode p.2.2.1) p.2.2.2).map Code.Halt.output := by
  have hτ : Primrec fun p : List Bool × List ℕ × ℕ × ℕ ↦ p.2.1 := Primrec.fst.comp Primrec.snd
  have he : Primrec fun p : List Bool × List ℕ × ℕ × ℕ ↦ p.2.2.1 :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hx : Primrec fun p : List Bool × List ℕ × ℕ × ℕ ↦ p.2.2.2 :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hargs : Primrec fun p : List Bool × List ℕ × ℕ × ℕ ↦
      ((p.1, p.2.1), p.2.1.length, Code.ofNatCode p.2.2.1, p.2.2.2) :=
    (Primrec.fst.pair hτ).pair <|
      (Primrec.list_length.comp hτ).pair <| (primrec_ofNatCode.comp he).pair hx
  exact Primrec.option_map ((Code.primrec_evaln primrec₂_joinPrefixAnswersBool).comp hargs)
    (Code.Halt.primrec_output.comp Primrec.snd).to₂

/-- For every set oracle `X : Set ℕ`, `evalOnJoinSeqPrefix X` is computable in `{X.oracle}`
uniformly in `(τ, e, x)`. -/
theorem computableIn_evalOnJoinSeqPrefix (X : Set ℕ) :
    ComputableIn {X.oracle}
      (fun p : List ℕ × ℕ × ℕ ↦ evalOnJoinSeqPrefix X p.1 p.2.1 p.2.2) := by
  have hbeq : Primrec fun m : ℕ ↦ m == (1 : ℕ) :=
    Primrec.beq.comp Primrec.id (Primrec.const 1)
  have hχ : ComputableIn {X.oracle} (fun m : ℕ ↦ X.indicator 1 m == 1) :=
    hbeq.computableIn.comp (Set.computableIn_indicator X)
  have hχ₂ : ComputableIn₂ {X.oracle} (fun (_ : Unit) (m : ℕ) ↦ X.indicator 1 m == 1) :=
    hχ.comp ComputableIn.snd
  have hlen : Primrec fun p : List ℕ × ℕ × ℕ ↦ ((), p.1.length) :=
    (Primrec.const ()).pair (Primrec.list_length.comp Primrec.fst)
  have hpref : ComputableIn {X.oracle}
      (fun p : List ℕ × ℕ × ℕ ↦ (List.range p.1.length).map fun m ↦ X.indicator 1 m == 1) :=
    RecursiveIn.of_eq ((ComputableIn₂.list_range_map hχ₂).comp hlen.computableIn) fun _ ↦ rfl
  have hpair : ComputableIn {X.oracle}
      (fun p : List ℕ × ℕ × ℕ ↦ ((List.range p.1.length).map fun m ↦ X.indicator 1 m == 1, p)) :=
    hpref.pair ComputableIn.id
  exact RecursiveIn.of_eq (primrec_evalOnJoinPrefixBool.computableIn.comp hpair) fun p ↦
    congrArg Part.some (evalOnJoinSeqPrefix_eq_evaln_bool X p.1 p.2.1 p.2.2).symm

/-- Equality of two `G`-computable functions into a `Primcodable` type is a `G`-computable
predicate. -/
theorem computablePredIn_eq {α β : Type*} [Primcodable α] [Primcodable β]
    {G : Set (ℕ →. ℕ)} {f g : α → β} (hf : ComputableIn G f) (hg : ComputableIn G g) :
    ComputablePredIn G (fun a ↦ f a = g a) :=
  computablePredIn_iff.mpr ⟨fun a ↦ encode (f a) == encode (g a),
    Primrec.beq.computableIn.comp
      ((Primrec.encode.computableIn.comp hf).pair (Primrec.encode.computableIn.comp hg)),
    fun _ ↦ by simp [beq_iff_eq, encode_injective.eq_iff]⟩

/-- Deciding whether `evalOnJoinSeqPrefix X τ e x = some y` is computable in `{X.oracle}`. -/
theorem computablePredIn_evalOnJoinSeqPrefix_eq_some (X : Set ℕ) :
    ComputablePredIn {X.oracle}
      (fun p : List ℕ × ℕ × ℕ × ℕ ↦ evalOnJoinSeqPrefix X p.1 p.2.1 p.2.2.1 = some p.2.2.2) := by
  have hlhs : ComputableIn {X.oracle}
      (fun p : List ℕ × ℕ × ℕ × ℕ ↦ evalOnJoinSeqPrefix X p.1 p.2.1 p.2.2.1) :=
    RecursiveIn.of_eq ((computableIn_evalOnJoinSeqPrefix X).comp primrec_proj_triple.computableIn)
      fun _ ↦ rfl
  have hrhs : Primrec fun p : List ℕ × ℕ × ℕ × ℕ ↦ some p.2.2.2 :=
    Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact computablePredIn_eq hlhs hrhs.computableIn

/-- Deciding whether `evalOnJoinSeqPrefix X τ e x` halts (`isSome`) is computable in
`{X.oracle}`. -/
theorem computablePredIn_evalOnJoinSeqPrefix_isSome (X : Set ℕ) :
    ComputablePredIn {X.oracle}
      (fun p : List ℕ × ℕ × ℕ ↦ (evalOnJoinSeqPrefix X p.1 p.2.1 p.2.2).isSome) :=
  computablePredIn_iff.mpr ⟨fun p ↦ (evalOnJoinSeqPrefix X p.1 p.2.1 p.2.2).isSome,
    Primrec.option_isSome.computableIn.comp (computableIn_evalOnJoinSeqPrefix X),
    fun _ ↦ by simp⟩

/-- Deciding whether `evalOnSeqPrefix τ e x = some y` is computable in any oracle set `G`. -/
theorem computablePredIn_evalOnSeqPrefix_eq_some (G : Set (ℕ →. ℕ)) :
    ComputablePredIn G
      (fun p : List ℕ × ℕ × ℕ × ℕ ↦ evalOnSeqPrefix p.1 p.2.1 p.2.2.1 = some p.2.2.2) := by
  have hlhs : Primrec fun p : List ℕ × ℕ × ℕ × ℕ ↦ evalOnSeqPrefix p.1 p.2.1 p.2.2.1 :=
    primrec_evalOnSeqPrefix.comp primrec_proj_triple
  have hrhs : Primrec fun p : List ℕ × ℕ × ℕ × ℕ ↦ some p.2.2.2 :=
    Primrec.option_some.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  exact computablePredIn_eq hlhs.computableIn hrhs.computableIn

end ComputabilityAPI

/-! ### Bounded quantifier closure for `ComputablePredIn` -/

section BoundedQuantifiers

variable {α : Type*} [Primcodable α] {G : Set (ℕ →. ℕ)}

/-- Oracle-computable predicates are closed under strict bounded existential quantification
`∃ k < n, P a k`. -/
theorem computablePredIn_exists_lt {P : α → ℕ → Prop}
    (hP : ComputablePredIn G (fun p : α × ℕ ↦ P p.1 p.2)) :
    ComputablePredIn G (fun p : α × ℕ ↦ ∃ k < p.2, P p.1 k) := by
  obtain ⟨f, hf, hfP⟩ := computablePredIn_iff.mp hP
  let g : α × ℕ → Bool := fun p ↦
    Nat.rec (motive := fun _ ↦ Bool) false (fun k acc ↦ acc || f (p.1, k)) p.2
  have harg : Primrec fun q : (α × ℕ) × (ℕ × Bool) ↦ (q.1.1, q.2.1) :=
    (Primrec.fst.comp Primrec.fst).pair (Primrec.fst.comp Primrec.snd)
  have hacc : Primrec fun q : (α × ℕ) × (ℕ × Bool) ↦ q.2.2 := Primrec.snd.comp Primrec.snd
  have hstep : ComputableIn₂ G (fun (p : α × ℕ) (q : ℕ × Bool) ↦ q.2 || f (p.1, q.1)) :=
    RecursiveIn.of_eq
      (Primrec.or.computableIn.comp (hacc.computableIn.pair (hf.comp harg.computableIn)))
      fun _ ↦ rfl
  refine computablePredIn_iff.mpr
    ⟨g, ComputableIn.nat_rec ComputableIn.snd (ComputableIn.const false) hstep, fun ⟨a, n⟩ ↦ ?_⟩
  induction n with
  | zero => simp [g]
  | succ n ih =>
    have hstep_val : g (a, n + 1) = (g (a, n) || f (a, n)) := rfl
    rw [hstep_val, Bool.or_eq_true_iff, ← ih, ← hfP (a, n)]
    constructor
    · rintro ⟨k, hk, hPk⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | rfl
      · exact Or.inl ⟨k, hlt, hPk⟩
      · exact Or.inr hPk
    · rintro (⟨k, hk, hPk⟩ | hPn)
      · exact ⟨k, Nat.lt_succ_of_lt hk, hPk⟩
      · exact ⟨n, Nat.lt_succ_self n, hPn⟩

/-- Oracle-computable predicates are closed under strict bounded universal quantification
`∀ k < n, P a k`. -/
theorem computablePredIn_forall_lt {P : α → ℕ → Prop}
    (hP : ComputablePredIn G (fun p : α × ℕ ↦ P p.1 p.2)) :
    ComputablePredIn G (fun p : α × ℕ ↦ ∀ k < p.2, P p.1 k) := by
  classical
  refine (computablePredIn_exists_lt (P := fun a k ↦ ¬ P a k) hP.not).not.of_eq fun _ ↦ ?_
  push Not; rfl

/-- Oracle-computable predicates are closed under non-strict bounded existential quantification
`∃ k ≤ n, P a k`. -/
theorem computablePredIn_exists_le {P : α → ℕ → Prop}
    (hP : ComputablePredIn G (fun p : α × ℕ ↦ P p.1 p.2)) :
    ComputablePredIn G (fun p : α × ℕ ↦ ∃ k ≤ p.2, P p.1 k) := by
  have hshift : Primrec fun p : α × ℕ ↦ (p.1, p.2 + 1) :=
    Primrec.fst.pair (Primrec.succ.comp Primrec.snd)
  exact ((computablePredIn_exists_lt hP).preimage hshift.computableIn).of_eq fun _ ↦ by
    simp only [Nat.lt_succ_iff]

/-- Oracle-computable predicates are closed under non-strict bounded universal quantification
`∀ k ≤ n, P a k`. -/
theorem computablePredIn_forall_le {P : α → ℕ → Prop}
    (hP : ComputablePredIn G (fun p : α × ℕ ↦ P p.1 p.2)) :
    ComputablePredIn G (fun p : α × ℕ ↦ ∀ k ≤ p.2, P p.1 k) := by
  have hshift : Primrec fun p : α × ℕ ↦ (p.1, p.2 + 1) :=
    Primrec.fst.pair (Primrec.succ.comp Primrec.snd)
  exact ((computablePredIn_forall_lt hP).preimage hshift.computableIn).of_eq fun _ ↦ by
    simp only [Nat.lt_succ_iff]

/-- Bounded existential quantification with a `G`-computable bound `b : α → ℕ`. -/
theorem computablePredIn_exists_lt_of_bound {b : α → ℕ} {P : α → ℕ → Prop}
    (hb : ComputableIn G b) (hP : ComputablePredIn G (fun p : α × ℕ ↦ P p.1 p.2)) :
    ComputablePredIn G (fun a ↦ ∃ k < b a, P a k) :=
  (computablePredIn_exists_lt hP).preimage (ComputableIn.id.pair hb)

/-- Bounded universal quantification with a `G`-computable bound `b : α → ℕ`. -/
theorem computablePredIn_forall_lt_of_bound {b : α → ℕ} {P : α → ℕ → Prop}
    (hb : ComputableIn G b) (hP : ComputablePredIn G (fun p : α × ℕ ↦ P p.1 p.2)) :
    ComputablePredIn G (fun a ↦ ∀ k < b a, P a k) :=
  (computablePredIn_forall_lt hP).preimage (ComputableIn.id.pair hb)

/-- Oracle-computable predicates are closed under implication. -/
theorem computablePredIn_imp {p q : α → Prop}
    (hp : ComputablePredIn G p) (hq : ComputablePredIn G q) :
    ComputablePredIn G (fun a ↦ p a → q a) := by
  classical
  exact (hp.not.or hq).of_eq fun _ ↦ imp_iff_not_or.symm

/-- Oracle-computable predicates are closed under logical equivalence. -/
theorem computablePredIn_iff_pred {p q : α → Prop}
    (hp : ComputablePredIn G p) (hq : ComputablePredIn G q) :
    ComputablePredIn G (fun a ↦ p a ↔ q a) :=
  ((computablePredIn_imp hp hq).and (computablePredIn_imp hq hp)).of_eq fun _ ↦
    iff_iff_implies_and_implies.symm

end BoundedQuantifiers

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

private theorem encodeCode_zero_eq : Code.encodeCode Code.zero = 0 := by rfl

private theorem encodeCode_oracle_eq : Code.encodeCode Code.oracle = 4 := by rfl

private theorem ofNatCode_zero_eq : Code.ofNatCode 0 = Code.zero := by
  rw [← encodeCode_zero_eq, Code.ofNatCode_encodeCode]

private theorem ofNatCode_four_eq : Code.ofNatCode 4 = Code.oracle := by
  rw [← encodeCode_oracle_eq, Code.ofNatCode_encodeCode]

/-- Positive witness: with fuel `1` (`τ = [0]`), program `0` (`Code.zero`) halts on `0` with
output `0` under `evalOnJoinSeqPrefix X`. -/
theorem evalOnJoinSeqPrefix_singleton_zero_zero (X : Set ℕ) :
    evalOnJoinSeqPrefix X [0] 0 0 = some 0 := by
  refine evalOnJoinSeqPrefix_eq_some_iff.mpr ⟨⟨0, 0⟩, ?_, rfl⟩
  rw [ofNatCode_zero_eq]; exact Code.evaln_succ_zero_eq_some.mpr ⟨le_rfl, rfl⟩

/-- Negative witness: with fuel `0` (`τ = []`), program `0` returns `none` on `0`. -/
theorem evalOnJoinSeqPrefix_nil_zero_zero (X : Set ℕ) :
    evalOnJoinSeqPrefix X [] 0 0 = none := evalOnJoinSeqPrefix_nil X 0 0

/-- Positive witness: with fuel `1` (`τ = [0]`), program `0` (`Code.zero`) halts on `0` with
output `0` under `evalOnSeqPrefix`. -/
theorem evalOnSeqPrefix_singleton_zero_zero : evalOnSeqPrefix [0] 0 0 = some 0 := by
  refine evalOnSeqPrefix_eq_some_iff.mpr ⟨⟨0, 0⟩, ?_, rfl⟩
  rw [ofNatCode_zero_eq]; exact Code.evaln_succ_zero_eq_some.mpr ⟨le_rfl, rfl⟩

/-- Negative witness: with fuel `0` (`τ = []`), program `0` returns `none` on `0`. -/
theorem evalOnSeqPrefix_nil_zero_zero : evalOnSeqPrefix [] 0 0 = none := evalOnSeqPrefix_nil 0 0

/-- Oracle-query witness on the left half of the join: program `4` (`Code.oracle`) on input `0`
reads `X.indicator 1 0`. -/
theorem evalOnJoinSeqPrefix_oracle_zero (X : Set ℕ) :
    evalOnJoinSeqPrefix X [0] 4 0 = some (X.indicator 1 0) := by
  refine evalOnJoinSeqPrefix_eq_some_iff.mpr ⟨⟨X.indicator 1 0, 1⟩, ?_, rfl⟩
  rw [ofNatCode_four_eq]
  exact Code.evaln_succ_oracle_eq_some.mpr
    ⟨le_rfl, X.indicator 1 0, joinPrefixAnswers_zero X [0], rfl⟩

/-- Separation witness on the left half of the join: `evalOnJoinSeqPrefix` distinguishes `{0}`
from `∅` on program `4` at input `0`. -/
theorem evalOnJoinSeqPrefix_oracle_zero_mem_vs_notMem :
    evalOnJoinSeqPrefix {0} [0] 4 0 = some 1 ∧ evalOnJoinSeqPrefix ∅ [0] 4 0 = some 0 :=
  ⟨by simpa using evalOnJoinSeqPrefix_oracle_zero ({0} : Set ℕ),
   by simpa using evalOnJoinSeqPrefix_oracle_zero (∅ : Set ℕ)⟩

/-- Oracle-query witness on the right half of the join: on `[0, 0]`, program `4` at odd input
`1 = 2 * 0 + 1` matches `τ[0] = 0` and returns `1`. -/
theorem evalOnJoinSeqPrefix_oracle_one_eq_one (X : Set ℕ) :
    evalOnJoinSeqPrefix X [0, 0] 4 1 = some 1 := by
  refine evalOnJoinSeqPrefix_eq_some_iff.mpr ⟨⟨1, 2⟩, ?_, rfl⟩
  rw [ofNatCode_four_eq]
  refine Code.evaln_succ_oracle_eq_some.mpr ⟨le_rfl, 1, ?_, rfl⟩
  simpa using (show joinPrefixAnswers X [0, 0] (2 * 0 + 1) = some 1 by
    rw [joinPrefixAnswers_two_mul_add_one]; simp)

/-- Oracle-query witness on the right half of the join: on `[1, 0]`, program `4` at odd input
`1 = 2 * 0 + 1` mismatches `τ[0] = 1` and returns `0`. -/
theorem evalOnJoinSeqPrefix_oracle_one_eq_zero (X : Set ℕ) :
    evalOnJoinSeqPrefix X [1, 0] 4 1 = some 0 := by
  refine evalOnJoinSeqPrefix_eq_some_iff.mpr ⟨⟨0, 2⟩, ?_, rfl⟩
  rw [ofNatCode_four_eq]
  refine Code.evaln_succ_oracle_eq_some.mpr ⟨le_rfl, 0, ?_, rfl⟩
  simpa using (show joinPrefixAnswers X [1, 0] (2 * 0 + 1) = some 0 by
    rw [joinPrefixAnswers_two_mul_add_one]; simp)

/-- Sequence-oracle separation witness: `evalOnSeqPrefix` distinguishes `[0]` from `[1]` on
program `4` (`Code.oracle`) at input `0`. -/
theorem evalOnSeqPrefix_oracle_zero_sep :
    evalOnSeqPrefix [0] 4 0 = some 1 ∧ evalOnSeqPrefix [1] 4 0 = some 0 := by
  constructor
  · refine evalOnSeqPrefix_eq_some_iff.mpr ⟨⟨1, 1⟩, ?_, rfl⟩
    rw [ofNatCode_four_eq]; exact Code.evaln_succ_oracle_eq_some.mpr ⟨le_rfl, 1, by simp, rfl⟩
  · refine evalOnSeqPrefix_eq_some_iff.mpr ⟨⟨0, 1⟩, ?_, rfl⟩
    rw [ofNatCode_four_eq]; exact Code.evaln_succ_oracle_eq_some.mpr ⟨le_rfl, 0, by simp, rfl⟩

end Witnesses

end Computability
