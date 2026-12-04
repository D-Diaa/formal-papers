module

public import PaperLib.Computability.BushyTree.Basic
public import PaperLib.Computability.TuringDegree.SingleOracle.Use.Compactness

import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Data.PFun.Basic

/-!
# Direct Function-Oracle Prefix Evaluation, Functional Strings, and Code Transformations

Develops direct finite-prefix evaluation of single-oracle programs (`TauCeti.Oracle.Single.Code`)
against total function oracles `f : ℕ → ℕ` and parity joins `X.oracle.turingJoin (f : ℕ →. ℕ)`,
contiguous output prefix strings `prefixEvalString`, compactness uniformization, and effective
`Code` transformations for avoiding computably enumerable bad-string sets and restricting outputs
below computable bounds.

## Main declarations

- Function-prefix evaluation: `Computability.funPrefixAnswers`,
  `Computability.funPrefixAnswers_mono`, `Computability.eqOn_funPrefixAnswers_partAnswers`,
  `Computability.evalOnFunPrefix`, `Computability.evalOnFunPrefix_mono`,
  `Computability.evalOnFunPrefix_unique`, `Computability.evalOnFunPrefix_bound`,
  `Computability.primrec_evalOnFunPrefix`, `Computability.mem_eval_coe_of_evalOnFunPrefix`,
  `Computability.mem_eval_coe_iff_exists_evalOnFunPrefix`.
- Join function-prefix evaluation: `Computability.joinFunPrefixAnswers`,
  `Computability.joinFunPrefixAnswers_mono`, `Computability.eqOn_joinFunPrefixAnswers_partAnswers`,
  `Computability.evalOnJoinFunPrefix`, `Computability.evalOnJoinFunPrefix_mono`,
  `Computability.evalOnJoinFunPrefix_unique`,
  `Computability.mem_eval_turingJoin_coe_iff_exists_evalOnJoinFunPrefix`,
  `Computability.computableIn_evalOnJoinFunPrefix`.
- Contiguous prefix strings: `Computability.prefixEvalStringAux`, `Computability.prefixEvalString`,
  `Computability.length_prefixEvalString_le`, `Computability.getElem_prefixEvalString_eq`,
  `Computability.length_prefixEvalString_ge_iff`, `Computability.prefixEvalString_mono`,
  `Computability.primrec₂_prefixEvalString`, `Computability.isSeqPrefix_prefixEvalString`,
  `Computability.exists_uniform_length_prefixEvalString_of_isCompact`.
- Code transformations & witnesses: `Computability.exists_code_total_avoiding_rePred`,
  `Computability.exists_code_restrict_lt`, `Computability.evalOnFunPrefix_nil_zero`,
  `Computability.evalOnFunPrefix_singleton_zero`, `Computability.evalOnFunPrefix_oracle_zero_sep`,
  `Computability.evalOnJoinFunPrefix_oracle_sep`, `Computability.prefixEvalString_oracle_witness`,
  `Computability.exists_code_restrict_lt_witness`,
  `Computability.exists_code_total_avoiding_rePred_witness`.
-/

@[expose] public section

open Encodable Denumerable TauCeti.Oracle.Single PaperLib.Oracle.Single

namespace Computability

/-! ### Direct function-oracle finite-prefix evaluation -/

section FunPrefixAnswers

/-- Direct finite-prefix oracle answer table for a total function oracle: returns `τ[z]?` for
every address `z : ℕ`. -/
def funPrefixAnswers (τ : List ℕ) (z : ℕ) : Option ℕ := τ[z]?

/-- Definitional unfolding of `funPrefixAnswers`. -/
theorem funPrefixAnswers_def (τ : List ℕ) (z : ℕ) : funPrefixAnswers τ z = τ[z]? := rfl

@[simp, grind =]
theorem funPrefixAnswers_apply (τ : List ℕ) (z : ℕ) : funPrefixAnswers τ z = τ[z]? := rfl

/-- Monotonicity of `funPrefixAnswers` under list prefix extension (`<+:`). -/
theorem funPrefixAnswers_mono {τ τ' : List ℕ} (hpre : τ <+: τ') {z y : ℕ}
    (hy : funPrefixAnswers τ z = some y) : funPrefixAnswers τ' z = some y := by
  obtain ⟨s, rfl⟩ := hpre; rw [funPrefixAnswers_apply] at hy ⊢
  rwa [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hy).1]

/-- Agreement of `funPrefixAnswers τ` with `Code.partAnswers (f : ℕ →. ℕ)` below `τ.length`. -/
theorem funPrefixAnswers_eq_partAnswers_of_lt {τ : List ℕ} {f : ℕ → ℕ} (hτ : IsSeqPrefix τ f)
    {z : ℕ} (hz : z < τ.length) : funPrefixAnswers τ z = Code.partAnswers (f : ℕ →. ℕ) z := by
  rw [funPrefixAnswers_apply, List.getElem?_eq_getElem hz, isSeqPrefix_iff.mp hτ z hz,
    Code.partAnswers_coe]

/-- Every defined answer of `funPrefixAnswers τ` agrees with `Code.partAnswers (f : ℕ →. ℕ)`. -/
theorem funPrefixAnswers_eq_partAnswers_of_some {τ : List ℕ} {f : ℕ → ℕ} (hτ : IsSeqPrefix τ f)
    {z y : ℕ} (hy : funPrefixAnswers τ z = some y) : Code.partAnswers (f : ℕ →. ℕ) z = some y := by
  rw [funPrefixAnswers_apply] at hy; obtain ⟨hz, rfl⟩ := List.getElem?_eq_some_iff.mp hy
  rw [Code.partAnswers_coe, isSeqPrefix_iff.mp hτ z hz]

/-- On `Set.Iio τ.length`, `funPrefixAnswers τ` agrees with `Code.partAnswers (f : ℕ →. ℕ)`. -/
theorem eqOn_funPrefixAnswers_partAnswers {τ : List ℕ} {f : ℕ → ℕ} (hτ : IsSeqPrefix τ f) :
    Set.EqOn (funPrefixAnswers τ) (Code.partAnswers (f : ℕ →. ℕ)) (Set.Iio τ.length) :=
  fun _ hz ↦ funPrefixAnswers_eq_partAnswers_of_lt hτ (Set.mem_Iio.mp hz)

/-- `funPrefixAnswers` is primitive recursive in both the prefix list and the query address. -/
theorem primrec₂_funPrefixAnswers : Primrec₂ funPrefixAnswers :=
  Primrec.list_getElem?.of_eq fun _ _ ↦ rfl

end FunPrefixAnswers

section EvalOnFunPrefix

/-- Bounded evaluation of single-oracle program `c` on input `x` with fuel `τ.length` against the
direct function-prefix answer table `funPrefixAnswers τ`. -/
def evalOnFunPrefix (τ : List ℕ) (c : Code) (x : ℕ) : Option ℕ :=
  (Code.evaln (funPrefixAnswers τ) τ.length c x).map Code.Halt.output

/-- Definitional unfolding of `evalOnFunPrefix`. -/
theorem evalOnFunPrefix_def (τ : List ℕ) (c : Code) (x : ℕ) : evalOnFunPrefix τ c x =
    (Code.evaln (funPrefixAnswers τ) τ.length c x).map Code.Halt.output := rfl

@[simp, grind =]
theorem evalOnFunPrefix_nil (c : Code) (x : ℕ) : evalOnFunPrefix [] c x = none := by
  simp [evalOnFunPrefix_def]

theorem evalOnFunPrefix_eq_some_iff {τ : List ℕ} {c : Code} {x y : ℕ} :
    evalOnFunPrefix τ c x = some y ↔
      ∃ d : Code.Halt, Code.evaln (funPrefixAnswers τ) τ.length c x = some d ∧ d.output = y := by
  rw [evalOnFunPrefix_def, Option.map_eq_some_iff]

/-- A successful run of `evalOnFunPrefix` requires `x < τ.length`. -/
theorem evalOnFunPrefix_bound {τ : List ℕ} {c : Code} {x y : ℕ}
    (h : evalOnFunPrefix τ c x = some y) : x < τ.length :=
  let ⟨_, hd, _⟩ := evalOnFunPrefix_eq_some_iff.mp h; Code.evaln_bound hd

/-- When `τ.length ≤ x`, `evalOnFunPrefix` returns `none`. -/
theorem evalOnFunPrefix_eq_none_of_le {τ : List ℕ} {c : Code} {x : ℕ} (h : τ.length ≤ x) :
    evalOnFunPrefix τ c x = none := by
  rw [evalOnFunPrefix_def, Code.evaln_eq_none_of_le h, Option.map_none]

/-- **Monotonicity of `evalOnFunPrefix`.** Extending `τ <+: τ'` preserves convergent runs. -/
theorem evalOnFunPrefix_mono {τ τ' : List ℕ} (hpre : τ <+: τ') {c : Code} {x y : ℕ}
    (h : evalOnFunPrefix τ c x = some y) : evalOnFunPrefix τ' c x = some y := by
  obtain ⟨d, hd, rfl⟩ := evalOnFunPrefix_eq_some_iff.mp h
  exact evalOnFunPrefix_eq_some_iff.mpr ⟨d, Code.evaln_mono hpre.length_le
    (Code.evaln_eq_some_of_forall_lt_use hd fun _ _ _ hv ↦ funPrefixAnswers_mono hpre hv), rfl⟩

/-- Compatible prefixes yielding outputs under `evalOnFunPrefix` produce equal outputs. -/
theorem evalOnFunPrefix_unique {τ₁ τ₂ τ' : List ℕ} (h₁ : τ₁ <+: τ') (h₂ : τ₂ <+: τ')
    {c : Code} {x y₁ y₂ : ℕ} (hy₁ : evalOnFunPrefix τ₁ c x = some y₁)
    (hy₂ : evalOnFunPrefix τ₂ c x = some y₂) : y₁ = y₂ :=
  Option.some.inj ((evalOnFunPrefix_mono h₁ hy₁).symm.trans (evalOnFunPrefix_mono h₂ hy₂))

/-- Bounded direct function-prefix evaluation `evalOnFunPrefix` is primitive recursive in
`(τ, c, x)`. -/
theorem primrec_evalOnFunPrefix :
    Primrec fun p : List ℕ × Code × ℕ ↦ evalOnFunPrefix p.1 p.2.1 p.2.2 := by
  have hargs : Primrec fun p : List ℕ × Code × ℕ ↦ (p.1, p.1.length, p.2.1, p.2.2) :=
    Primrec.fst.pair <| (Primrec.list_length.comp Primrec.fst).pair Primrec.snd
  exact (Primrec.option_map (Code.primrec_evaln_list.comp hargs)
    (Code.Halt.primrec_output.comp Primrec.snd).to₂).of_eq fun _ ↦ rfl

/-- **Soundness for `evalOnFunPrefix`.** If `IsSeqPrefix τ f` and `evalOnFunPrefix τ c x = some y`,
then `y ∈ Code.eval (f : ℕ →. ℕ) c x`. -/
theorem mem_eval_coe_of_evalOnFunPrefix {τ : List ℕ} {f : ℕ → ℕ} (hτ : IsSeqPrefix τ f)
    {c : Code} {x y : ℕ} (h : evalOnFunPrefix τ c x = some y) :
    y ∈ Code.eval (f : ℕ →. ℕ) c x := by
  obtain ⟨d, hd, rfl⟩ := evalOnFunPrefix_eq_some_iff.mp h
  exact Code.evaln_sound hd fun z _ v hv ↦
    Code.partAnswers_eq_some_iff.mp (funPrefixAnswers_eq_partAnswers_of_some hτ hv)

/-- **Soundness and completeness for `evalOnFunPrefix`.** Program `c` halts with output `y` on `x`
relative to `(f : ℕ →. ℕ)` iff some initial segment `seqPrefix f n` satisfies
`evalOnFunPrefix (seqPrefix f n) c x = some y`. -/
theorem mem_eval_coe_iff_exists_evalOnFunPrefix {f : ℕ → ℕ} {c : Code} {x y : ℕ} :
    y ∈ Code.eval (f : ℕ →. ℕ) c x ↔ ∃ n : ℕ, evalOnFunPrefix (seqPrefix f n) c x = some y := by
  refine ⟨fun hy ↦ ?_, fun ⟨_, hn⟩ ↦ mem_eval_coe_of_evalOnFunPrefix (isSeqPrefix_seqPrefix f _) hn⟩
  have hanswers : ∀ z v, Code.partAnswers (f : ℕ →. ℕ) z = some v ↔ v ∈ (f : ℕ →. ℕ) z :=
    fun _ _ ↦ Code.partAnswers_eq_some_iff
  obtain ⟨k, d, hd, rfl⟩ := (Code.mem_eval_iff_exists_evaln hanswers).mp hy
  refine ⟨k, evalOnFunPrefix_eq_some_iff.mpr ⟨d, ?_, rfl⟩⟩
  have heq : Set.EqOn (Code.partAnswers (f : ℕ →. ℕ)) (funPrefixAnswers (seqPrefix f k))
      (Set.Iio d.use) :=
    (eqOn_funPrefixAnswers_partAnswers (isSeqPrefix_seqPrefix f k)).symm.mono
      (Set.Iio_subset_Iio (by rw [length_seqPrefix]; exact Code.evaln_use_le hd))
  rw [length_seqPrefix]; exact Code.evaln_eq_some_of_eqOn hd heq

/-- Characterization of `Code.eval (f : ℕ →. ℕ)` via `IsSeqPrefix` and `evalOnFunPrefix`. -/
theorem mem_eval_coe_iff_exists_isSeqPrefix {f : ℕ → ℕ} {c : Code} {x y : ℕ} :
    y ∈ Code.eval (f : ℕ →. ℕ) c x ↔
      ∃ τ : List ℕ, IsSeqPrefix τ f ∧ evalOnFunPrefix τ c x = some y := by
  rw [mem_eval_coe_iff_exists_evalOnFunPrefix]
  exact ⟨fun ⟨n, hn⟩ ↦ ⟨seqPrefix f n, isSeqPrefix_seqPrefix f n, hn⟩,
    fun ⟨τ, hτ, hy⟩ ↦ ⟨τ.length, (isSeqPrefix_iff_eq_seqPrefix.mp hτ) ▸ hy⟩⟩

/-- Halting domain characterization for `evalOnFunPrefix`. -/
theorem dom_eval_coe_iff_exists_evalOnFunPrefix {f : ℕ → ℕ} {c : Code} {x : ℕ} :
    (Code.eval (f : ℕ →. ℕ) c x).Dom ↔
      ∃ n : ℕ, (evalOnFunPrefix (seqPrefix f n) c x).isSome := by
  rw [Part.dom_iff_mem]
  simp only [mem_eval_coe_iff_exists_evalOnFunPrefix, Option.isSome_iff_exists]
  exact ⟨fun ⟨y, n, hn⟩ ↦ ⟨n, y, hn⟩, fun ⟨n, y, hn⟩ ↦ ⟨y, n, hn⟩⟩

end EvalOnFunPrefix

section JoinFunPrefix

/-- Noncomputable parity-join prefix answer table matching `X.oracle.turingJoin (f : ℕ →. ℕ)`:
even addresses `2 * m` return `some (2 * X.indicator 1 m)`, while odd addresses `2 * m + 1` return
`(τ[m]?).map (2 * · + 1)`. -/
noncomputable def joinFunPrefixAnswers (X : Set ℕ) (τ : List ℕ) (n : ℕ) : Option ℕ :=
  if n % 2 = 0 then some (2 * X.indicator 1 (n / 2)) else (τ[n / 2]?).map (2 * · + 1)

/-- Definitional unfolding of `joinFunPrefixAnswers`. -/
theorem joinFunPrefixAnswers_def (X : Set ℕ) (τ : List ℕ) (n : ℕ) :
    joinFunPrefixAnswers X τ n =
      if n % 2 = 0 then some (2 * X.indicator 1 (n / 2)) else (τ[n / 2]?).map (2 * · + 1) := rfl

@[simp, grind =]
theorem joinFunPrefixAnswers_zero (X : Set ℕ) (τ : List ℕ) :
    joinFunPrefixAnswers X τ 0 = some (2 * X.indicator 1 0) := by simp [joinFunPrefixAnswers_def]

@[simp, grind =]
theorem joinFunPrefixAnswers_two_mul (X : Set ℕ) (τ : List ℕ) (m : ℕ) :
    joinFunPrefixAnswers X τ (2 * m) = some (2 * X.indicator 1 m) := by
  simp [joinFunPrefixAnswers_def]

@[simp, grind =]
theorem joinFunPrefixAnswers_two_mul_add_one (X : Set ℕ) (τ : List ℕ) (m : ℕ) :
    joinFunPrefixAnswers X τ (2 * m + 1) = (τ[m]?).map (2 * · + 1) := by
  have hdiv : (2 * m + 1) / 2 = m := by omega
  simp [joinFunPrefixAnswers_def, hdiv]

/-- Monotonicity of `joinFunPrefixAnswers` under list prefix extension (`<+:`). -/
theorem joinFunPrefixAnswers_mono {X : Set ℕ} {τ τ' : List ℕ} (hpre : τ <+: τ') {n y : ℕ}
    (hy : joinFunPrefixAnswers X τ n = some y) : joinFunPrefixAnswers X τ' n = some y := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · simpa using hy
  · rw [joinFunPrefixAnswers_two_mul_add_one] at hy ⊢
    obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp hy
    obtain ⟨s, rfl⟩ := hpre
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hv).1, hv, Option.map_some]

/-- Every defined answer of `joinFunPrefixAnswers X τ` agrees with
`Code.partAnswers (X.oracle.turingJoin (f : ℕ →. ℕ))` when `IsSeqPrefix τ f`. -/
theorem joinFunPrefixAnswers_eq_partAnswers_of_some {X : Set ℕ} {τ : List ℕ} {f : ℕ → ℕ}
    (hτ : IsSeqPrefix τ f) {n y : ℕ} (hy : joinFunPrefixAnswers X τ n = some y) :
    Code.partAnswers (X.oracle.turingJoin (f : ℕ →. ℕ)) n = some y := by
  rw [Code.partAnswers_eq_some_iff]
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [joinFunPrefixAnswers_two_mul, Option.some.injEq] at hy
    rw [PFun.turingJoin_two_mul, Set.oracle_apply, Part.map_some, Part.mem_some_iff, hy]
  · rw [joinFunPrefixAnswers_two_mul_add_one, Option.map_eq_some_iff] at hy
    obtain ⟨v, hv, rfl⟩ := hy
    obtain ⟨hm, rfl⟩ := List.getElem?_eq_some_iff.mp hv
    rw [PFun.turingJoin_two_mul_add_one, PFun.coe_val, Part.map_some, Part.mem_some_iff,
      isSeqPrefix_iff.mp hτ m hm]

/-- On `Set.Iio (2 * τ.length)`, `joinFunPrefixAnswers X τ` agrees with
`Code.partAnswers (X.oracle.turingJoin (f : ℕ →. ℕ))`. -/
theorem eqOn_joinFunPrefixAnswers_partAnswers {X : Set ℕ} {τ : List ℕ} {f : ℕ → ℕ}
    (hτ : IsSeqPrefix τ f) :
    Set.EqOn (joinFunPrefixAnswers X τ) (Code.partAnswers (X.oracle.turingJoin (f : ℕ →. ℕ)))
      (Set.Iio (2 * τ.length)) := by
  intro n hn; have hn' : n < 2 * τ.length := Set.mem_Iio.mp hn; symm
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · rw [joinFunPrefixAnswers_two_mul, Code.partAnswers_eq_some_iff, PFun.turingJoin_two_mul,
      Set.oracle_apply, Part.map_some, Part.mem_some_iff]
  · have hm : m < τ.length := by omega
    rw [joinFunPrefixAnswers_two_mul_add_one, List.getElem?_eq_getElem hm, Option.map_some,
      Code.partAnswers_eq_some_iff, PFun.turingJoin_two_mul_add_one, PFun.coe_val, Part.map_some,
      Part.mem_some_iff, isSeqPrefix_iff.mp hτ m hm]

/-- Bounded evaluation of single-oracle program `c` on input `x` with fuel `τ.length` against the
parity-join function-prefix oracle `joinFunPrefixAnswers X τ`. -/
noncomputable def evalOnJoinFunPrefix (X : Set ℕ) (τ : List ℕ) (c : Code) (x : ℕ) : Option ℕ :=
  (Code.evaln (joinFunPrefixAnswers X τ) τ.length c x).map Code.Halt.output

/-- Definitional unfolding of `evalOnJoinFunPrefix`. -/
theorem evalOnJoinFunPrefix_def (X : Set ℕ) (τ : List ℕ) (c : Code) (x : ℕ) :
    evalOnJoinFunPrefix X τ c x =
      (Code.evaln (joinFunPrefixAnswers X τ) τ.length c x).map Code.Halt.output := rfl

@[simp, grind =]
theorem evalOnJoinFunPrefix_nil (X : Set ℕ) (c : Code) (x : ℕ) :
    evalOnJoinFunPrefix X [] c x = none := by simp [evalOnJoinFunPrefix_def]

theorem evalOnJoinFunPrefix_eq_some_iff {X : Set ℕ} {τ : List ℕ} {c : Code} {x y : ℕ} :
    evalOnJoinFunPrefix X τ c x = some y ↔
      ∃ d : Code.Halt,
        Code.evaln (joinFunPrefixAnswers X τ) τ.length c x = some d ∧ d.output = y := by
  rw [evalOnJoinFunPrefix_def, Option.map_eq_some_iff]

/-- A successful run of `evalOnJoinFunPrefix` requires `x < τ.length`. -/
theorem evalOnJoinFunPrefix_bound {X : Set ℕ} {τ : List ℕ} {c : Code} {x y : ℕ}
    (h : evalOnJoinFunPrefix X τ c x = some y) : x < τ.length :=
  let ⟨_, hd, _⟩ := evalOnJoinFunPrefix_eq_some_iff.mp h; Code.evaln_bound hd

/-- **Monotonicity of `evalOnJoinFunPrefix`.** Extending `τ <+: τ'` preserves convergent runs. -/
theorem evalOnJoinFunPrefix_mono {X : Set ℕ} {τ τ' : List ℕ} (hpre : τ <+: τ') {c : Code}
    {x y : ℕ} (h : evalOnJoinFunPrefix X τ c x = some y) :
    evalOnJoinFunPrefix X τ' c x = some y := by
  obtain ⟨d, hd, rfl⟩ := evalOnJoinFunPrefix_eq_some_iff.mp h
  exact evalOnJoinFunPrefix_eq_some_iff.mpr ⟨d, Code.evaln_mono hpre.length_le
    (Code.evaln_eq_some_of_forall_lt_use hd fun _ _ _ hv ↦ joinFunPrefixAnswers_mono hpre hv), rfl⟩

/-- Compatible prefixes yielding outputs under `evalOnJoinFunPrefix` produce equal outputs. -/
theorem evalOnJoinFunPrefix_unique {X : Set ℕ} {τ₁ τ₂ τ' : List ℕ}
    (h₁ : τ₁ <+: τ') (h₂ : τ₂ <+: τ') {c : Code} {x y₁ y₂ : ℕ}
    (hy₁ : evalOnJoinFunPrefix X τ₁ c x = some y₁)
    (hy₂ : evalOnJoinFunPrefix X τ₂ c x = some y₂) : y₁ = y₂ :=
  Option.some.inj ((evalOnJoinFunPrefix_mono h₁ hy₁).symm.trans (evalOnJoinFunPrefix_mono h₂ hy₂))

/-- **Soundness for `evalOnJoinFunPrefix`.** If `IsSeqPrefix τ f` and
`evalOnJoinFunPrefix X τ c x = some y`, then `y ∈ Code.eval (X.oracle.turingJoin (f : ℕ →. ℕ)) c x`.
-/
theorem mem_eval_turingJoin_coe_of_evalOnJoinFunPrefix {X : Set ℕ} {τ : List ℕ} {f : ℕ → ℕ}
    (hτ : IsSeqPrefix τ f) {c : Code} {x y : ℕ} (h : evalOnJoinFunPrefix X τ c x = some y) :
    y ∈ Code.eval (X.oracle.turingJoin (f : ℕ →. ℕ)) c x := by
  obtain ⟨d, hd, rfl⟩ := evalOnJoinFunPrefix_eq_some_iff.mp h
  exact Code.evaln_sound hd fun z _ v hv ↦
    Code.partAnswers_eq_some_iff.mp (joinFunPrefixAnswers_eq_partAnswers_of_some hτ hv)

/-- **Soundness and completeness for `evalOnJoinFunPrefix`.** Program `c` halts with output `y` on
`x` relative to `X.oracle.turingJoin (f : ℕ →. ℕ)` iff some initial segment `seqPrefix f n`
satisfies `evalOnJoinFunPrefix X (seqPrefix f n) c x = some y`. -/
theorem mem_eval_turingJoin_coe_iff_exists_evalOnJoinFunPrefix {X : Set ℕ} {f : ℕ → ℕ}
    {c : Code} {x y : ℕ} :
    y ∈ Code.eval (X.oracle.turingJoin (f : ℕ →. ℕ)) c x ↔
      ∃ n : ℕ, evalOnJoinFunPrefix X (seqPrefix f n) c x = some y := by
  refine ⟨fun hy ↦ ?_,
    fun ⟨_, hn⟩ ↦ mem_eval_turingJoin_coe_of_evalOnJoinFunPrefix (isSeqPrefix_seqPrefix f _) hn⟩
  have hanswers : ∀ z v, Code.partAnswers (X.oracle.turingJoin (f : ℕ →. ℕ)) z = some v ↔
      v ∈ X.oracle.turingJoin (f : ℕ →. ℕ) z := fun _ _ ↦ Code.partAnswers_eq_some_iff
  obtain ⟨k, d, hd, rfl⟩ := (Code.mem_eval_iff_exists_evaln hanswers).mp hy
  refine ⟨k, evalOnJoinFunPrefix_eq_some_iff.mpr ⟨d, ?_, rfl⟩⟩
  have huse : d.use ≤ 2 * (seqPrefix f k).length := by
    rw [length_seqPrefix]; exact (Code.evaln_use_le hd).trans (by omega)
  have heq : Set.EqOn (Code.partAnswers (X.oracle.turingJoin (f : ℕ →. ℕ)))
      (joinFunPrefixAnswers X (seqPrefix f k)) (Set.Iio d.use) :=
    (eqOn_joinFunPrefixAnswers_partAnswers (isSeqPrefix_seqPrefix f k)).symm.mono
      (Set.Iio_subset_Iio huse)
  rw [length_seqPrefix]; exact Code.evaln_eq_some_of_eqOn hd heq

private def joinFunPrefixAnswersBool (b : List Bool) (τ : List ℕ) (n : ℕ) : Option ℕ :=
  if n % 2 = 0 then (b[n / 2]?).map fun v ↦ if v then 2 else 0 else (τ[n / 2]?).map (2 * · + 1)

private theorem primrec₂_joinFunPrefixAnswersBool :
    Primrec₂ fun (q : List Bool × List ℕ) (n : ℕ) ↦ joinFunPrefixAnswersBool q.1 q.2 n := by
  have hmod : PrimrecPred fun p : (List Bool × List ℕ) × ℕ ↦ p.2 % 2 = 0 :=
    Primrec.eq.comp (Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)) (Primrec.const 0)
  have hdiv : Primrec fun p : (List Bool × List ℕ) × ℕ ↦ p.2 / 2 :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  have htoNat : Primrec fun v : Bool ↦ if v then (2 : ℕ) else 0 :=
    (Primrec.cond Primrec.id (Primrec.const 2) (Primrec.const 0)).of_eq fun v ↦ by cases v <;> rfl
  have heven : Primrec fun p : (List Bool × List ℕ) × ℕ ↦
      (p.1.1[p.2 / 2]?).map fun v ↦ if v then (2 : ℕ) else 0 :=
    Primrec.option_map (Primrec.list_getElem?.comp (Primrec.fst.comp Primrec.fst) hdiv)
      (htoNat.comp Primrec.snd).to₂
  have hodd : Primrec fun p : (List Bool × List ℕ) × ℕ ↦ (p.1.2[p.2 / 2]?).map (2 * · + 1) :=
    Primrec.option_map (Primrec.list_getElem?.comp (Primrec.snd.comp Primrec.fst) hdiv)
      ((Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).comp
        Primrec.snd).to₂
  exact (Primrec.ite hmod heven hodd).of_eq fun _ ↦ rfl

private theorem eqOn_joinFunPrefixAnswersBool_joinFunPrefixAnswers (X : Set ℕ) (τ : List ℕ)
    (k : ℕ) :
    Set.EqOn (joinFunPrefixAnswersBool ((List.range k).map fun m ↦ X.indicator 1 m == 1) τ)
      (joinFunPrefixAnswers X τ) (Set.Iio k) := by
  intro n hn
  have hnk : n < k := Set.mem_Iio.mp hn
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' n
  · have hmk : m < ((List.range k).map fun m ↦ X.indicator 1 m == 1).length := by
      simp only [List.length_map, List.length_range]; omega
    have hdiv : (2 * m) / 2 = m := by omega
    simp only [joinFunPrefixAnswersBool, Nat.mul_mod_right, ↓reduceIte, hdiv,
      List.getElem?_eq_getElem hmk, Option.map_some, List.getElem_map, List.getElem_range,
      joinFunPrefixAnswers_two_mul]
    by_cases hm : m ∈ X <;> simp [hm]
  · have hdiv : (2 * m + 1) / 2 = m := by omega
    simp [joinFunPrefixAnswersBool, hdiv]

/-- Bounded evaluation `evalOnJoinFunPrefix X` is computable in `{X.oracle}` uniformly in
`(τ, c, x)`. -/
theorem computableIn_evalOnJoinFunPrefix (X : Set ℕ) :
    ComputableIn {X.oracle}
      (fun p : List ℕ × Code × ℕ ↦ evalOnJoinFunPrefix X p.1 p.2.1 p.2.2) := by
  have hχ : ComputableIn {X.oracle} (fun m : ℕ ↦ X.indicator 1 m == 1) :=
    (Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn.comp (Set.computableIn_indicator X)
  have hχ₂ : ComputableIn₂ {X.oracle} (fun (_ : Unit) (m : ℕ) ↦ X.indicator 1 m == 1) :=
    hχ.comp ComputableIn.snd
  have hpref : ComputableIn {X.oracle}
      (fun p : List ℕ × Code × ℕ ↦ (List.range p.1.length).map fun m ↦ X.indicator 1 m == 1) :=
    RecursiveIn.of_eq ((ComputableIn₂.list_range_map hχ₂).comp
      ((Primrec.const ()).pair (Primrec.list_length.comp Primrec.fst)).computableIn) fun _ ↦ rfl
  have hargs : Primrec fun p : List Bool × List ℕ × Code × ℕ ↦
      ((p.1, p.2.1), p.2.1.length, p.2.2.1, p.2.2.2) :=
    (Primrec.fst.pair (Primrec.fst.comp Primrec.snd)).pair <|
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)).pair (Primrec.snd.comp Primrec.snd)
  have hevalBool : Primrec fun p : List Bool × List ℕ × Code × ℕ ↦
      (Code.evaln (joinFunPrefixAnswersBool p.1 p.2.1) p.2.1.length p.2.2.1 p.2.2.2).map
        Code.Halt.output :=
    Primrec.option_map ((Code.primrec_evaln primrec₂_joinFunPrefixAnswersBool).comp hargs)
      (Code.Halt.primrec_output.comp Primrec.snd).to₂
  refine RecursiveIn.of_eq (hevalBool.computableIn.comp (hpref.pair ComputableIn.id)) fun p ↦ ?_
  dsimp only; refine congrArg Part.some ?_; rw [evalOnJoinFunPrefix_def]; congr 1
  refine Option.ext fun d ↦ ⟨fun hd ↦ Code.evaln_eq_some_of_eqOn hd
    ((eqOn_joinFunPrefixAnswersBool_joinFunPrefixAnswers X p.1 p.1.length).mono
      (Set.Iio_subset_Iio (Code.evaln_use_le hd))),
    fun hd ↦ Code.evaln_eq_some_of_eqOn hd
      ((eqOn_joinFunPrefixAnswersBool_joinFunPrefixAnswers X p.1 p.1.length).symm.mono
        (Set.Iio_subset_Iio (Code.evaln_use_le hd)))⟩

end JoinFunPrefix

/-! ### Contiguous prefix functional strings -/

section PrefixEvalString

/-- Auxiliary recursion collecting the contiguous defined prefix of outputs of
`evalOnFunPrefix τ c` starting at input `k` for at most `rem` steps. -/
def prefixEvalStringAux (c : Code) (τ : List ℕ) (k : ℕ) : ℕ → List ℕ
  | 0 => []
  | rem + 1 =>
    match evalOnFunPrefix τ c k with
    | some y => y :: prefixEvalStringAux c τ (k + 1) rem
    | none => []

/-- Definitional unfolding of `prefixEvalStringAux`. -/
theorem prefixEvalStringAux_def (c : Code) (τ : List ℕ) (k rem : ℕ) :
    prefixEvalStringAux c τ k rem = match rem with
      | 0 => []
      | rem' + 1 => match evalOnFunPrefix τ c k with
        | some y => y :: prefixEvalStringAux c τ (k + 1) rem' | none => [] := by
  cases rem <;> rfl

@[simp, grind =]
theorem prefixEvalStringAux_zero (c : Code) (τ : List ℕ) (k : ℕ) :
    prefixEvalStringAux c τ k 0 = [] := rfl

@[simp, grind =]
theorem prefixEvalStringAux_succ (c : Code) (τ : List ℕ) (k rem : ℕ) :
    prefixEvalStringAux c τ k (rem + 1) = match evalOnFunPrefix τ c k with
      | some y => y :: prefixEvalStringAux c τ (k + 1) rem | none => [] := rfl

/-- The length of `prefixEvalStringAux c τ k rem` is at most `rem`. -/
theorem length_prefixEvalStringAux_le (c : Code) (τ : List ℕ) (k rem : ℕ) :
    (prefixEvalStringAux c τ k rem).length ≤ rem := by
  induction rem generalizing k with
  | zero => simp
  | succ rem ih =>
    rw [prefixEvalStringAux_succ]; cases evalOnFunPrefix τ c k with
    | none => simp | some _ => simp only [List.length_cons, Nat.succ_le_succ_iff]; exact ih _

/-- Every entry `i < (prefixEvalStringAux c τ k rem).length` equals the output of
`evalOnFunPrefix τ c (k + i)`. -/
theorem getElem_prefixEvalStringAux_eq {c : Code} {τ : List ℕ} {k rem i : ℕ}
    (hi : i < (prefixEvalStringAux c τ k rem).length) :
    evalOnFunPrefix τ c (k + i) = some (prefixEvalStringAux c τ k rem)[i] := by
  induction rem generalizing k i with
  | zero => simp at hi
  | succ rem ih =>
    cases heval : evalOnFunPrefix τ c k with
    | none => simp [prefixEvalStringAux_succ, heval] at hi
    | some y =>
      cases i with
      | zero => simp [prefixEvalStringAux_succ, heval]
      | succ i =>
        have hi' : i < (prefixEvalStringAux c τ (k + 1) rem).length := by
          simpa [prefixEvalStringAux_succ, heval] using hi
        have hstep := ih hi'
        rw [Nat.add_assoc k 1 i, Nat.add_comm 1 i] at hstep
        simpa [prefixEvalStringAux_succ, heval] using hstep

/-- When `τ.length ≤ k + rem`, `prefixEvalStringAux c τ k rem` has length at least `m` iff
`evalOnFunPrefix τ c (k + i)` succeeds for all `i < m`. -/
theorem length_prefixEvalStringAux_ge_iff {c : Code} {τ : List ℕ} {k rem m : ℕ}
    (hrem : τ.length ≤ k + rem) :
    m ≤ (prefixEvalStringAux c τ k rem).length ↔
      ∀ i < m, (evalOnFunPrefix τ c (k + i)).isSome := by
  refine ⟨fun hm i hi ↦ ?_, ?_⟩
  · rw [getElem_prefixEvalStringAux_eq (lt_of_lt_of_le hi hm), Option.isSome_some]
  · induction rem generalizing k m with
    | zero =>
      intro hall; cases m with
      | zero => exact Nat.zero_le _
      | succ m =>
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hall 0 (Nat.zero_lt_succ m))
        have hlt := evalOnFunPrefix_bound hy; omega
    | succ rem ih =>
      intro hall; cases m with
      | zero => exact Nat.zero_le _
      | succ m =>
        obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp (hall 0 (Nat.zero_lt_succ m))
        simp only [Nat.add_zero] at hy
        rw [prefixEvalStringAux_succ, hy]
        refine Nat.succ_le_succ (ih (by omega) fun i hi ↦ ?_)
        simpa [Nat.add_assoc, Nat.add_comm 1 i] using hall (i + 1) (Nat.succ_lt_succ hi)

/-- Monotonicity of `prefixEvalStringAux` under prefix extension and non-decreasing step bound. -/
theorem prefixEvalStringAux_mono {c : Code} {τ τ' : List ℕ} (hpre : τ <+: τ') {k rem rem' : ℕ}
    (hrem : rem ≤ rem') : prefixEvalStringAux c τ k rem <+: prefixEvalStringAux c τ' k rem' := by
  induction rem generalizing k rem' with
  | zero => simp
  | succ rem ih =>
    obtain ⟨rem'', rfl⟩ : ∃ rem'', rem' = rem'' + 1 := ⟨rem' - 1, by omega⟩
    rw [prefixEvalStringAux_succ]
    cases heval : evalOnFunPrefix τ c k with
    | none => simp
    | some y =>
      rw [prefixEvalStringAux_succ, evalOnFunPrefix_mono hpre heval]
      exact List.cons_prefix_cons.mpr ⟨rfl, ih (Nat.le_of_succ_le_succ hrem)⟩

/-- The contiguous prefix functional output string induced by program `c` on finite oracle prefix
`τ : List ℕ`: the longest initial segment of `0, 1, ..., τ.length - 1` on which `evalOnFunPrefix`
halts. -/
def prefixEvalString (c : Code) (τ : List ℕ) : List ℕ :=
  prefixEvalStringAux c τ 0 τ.length

/-- Definitional unfolding of `prefixEvalString`. -/
theorem prefixEvalString_def (c : Code) (τ : List ℕ) :
    prefixEvalString c τ = prefixEvalStringAux c τ 0 τ.length := rfl

@[simp, grind =]
theorem prefixEvalString_nil (c : Code) : prefixEvalString c [] = [] := by
  simp [prefixEvalString_def]

/-- The length of `prefixEvalString c τ` never exceeds `τ.length`. -/
theorem length_prefixEvalString_le (c : Code) (τ : List ℕ) :
    (prefixEvalString c τ).length ≤ τ.length :=
  length_prefixEvalStringAux_le c τ 0 τ.length

/-- Every entry `i < (prefixEvalString c τ).length` agrees with `evalOnFunPrefix τ c i`. -/
theorem getElem_prefixEvalString_eq {c : Code} {τ : List ℕ} {i : ℕ}
    (hi : i < (prefixEvalString c τ).length) :
    evalOnFunPrefix τ c i = some (prefixEvalString c τ)[i] := by
  have hi' : i < (prefixEvalStringAux c τ 0 τ.length).length := by
    simpa [prefixEvalString_def] using hi
  simpa [prefixEvalString_def, Nat.zero_add] using getElem_prefixEvalStringAux_eq hi'

/-- `prefixEvalString c τ` has length at least `m` iff `evalOnFunPrefix τ c i` halts for every
`i < m`. -/
theorem length_prefixEvalString_ge_iff {c : Code} {τ : List ℕ} {m : ℕ} :
    m ≤ (prefixEvalString c τ).length ↔ ∀ i < m, (evalOnFunPrefix τ c i).isSome := by
  simpa [prefixEvalString_def] using
    (length_prefixEvalStringAux_ge_iff (c := c) (τ := τ) (k := 0) (rem := τ.length) (m := m)
      (by simp))

/-- **Monotonicity of `prefixEvalString`.** Extending `τ <+: τ'` extends `prefixEvalString c τ`. -/
theorem prefixEvalString_mono {c : Code} {τ τ' : List ℕ} (hpre : τ <+: τ') :
    prefixEvalString c τ <+: prefixEvalString c τ' :=
  prefixEvalStringAux_mono hpre hpre.length_le

private theorem prefixEvalStringAux_eq_foldr (c : Code) (τ : List ℕ) (k rem : ℕ) :
    prefixEvalStringAux c τ k rem =
      ((List.range rem).map (k + ·)).foldr
        (fun i acc ↦ Option.casesOn (evalOnFunPrefix τ c i) [] fun y ↦ y :: acc) [] := by
  induction rem generalizing k with
  | zero => simp
  | succ rem ih =>
    rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.foldr_cons,
      prefixEvalStringAux_succ]
    have hmap : List.map ((k + ·) ∘ Nat.succ) (List.range rem) =
        List.map (k + 1 + ·) (List.range rem) :=
      List.map_congr_left fun i _ ↦ by simp [Nat.add_assoc, Nat.add_comm 1 i]
    rw [hmap, ← ih (k + 1)]
    cases evalOnFunPrefix τ c k <;> rfl

/-- `prefixEvalString` is primitive recursive in the program Gödel number `e` and prefix `τ`. -/
theorem primrec₂_prefixEvalString :
    Primrec₂ fun (e : ℕ) (τ : List ℕ) ↦ prefixEvalString (Code.ofNatCode e) τ := by
  have hev : Primrec fun a : (ℕ × List ℕ) × (ℕ × List ℕ) ↦
      evalOnFunPrefix a.1.2 (Code.ofNatCode a.1.1) a.2.1 :=
    primrec_evalOnFunPrefix.comp <| (Primrec.snd.comp Primrec.fst).pair <|
      ((Primrec.ofNat Code).comp (Primrec.fst.comp Primrec.fst)).pair (Primrec.fst.comp Primrec.snd)
  have hstep : Primrec₂ fun (p : ℕ × List ℕ) (q : ℕ × List ℕ) ↦
      @Option.casesOn ℕ (fun _ ↦ List ℕ) (evalOnFunPrefix p.2 (Code.ofNatCode p.1) q.1)
        ([] : List ℕ) fun y ↦ y :: q.2 :=
    Primrec.option_casesOn hev (Primrec.const [])
      (Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  refine (Primrec.list_foldr (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
    (Primrec.const []) hstep).to₂.of_eq fun e τ ↦ ?_
  rw [prefixEvalString_def, prefixEvalStringAux_eq_foldr]; simp

/-- If `τ` is a prefix of `f` and `g` agrees everywhere with `Code.eval (f : ℕ →. ℕ) c`, then
`prefixEvalString c τ` is an initial segment of `g`. -/
theorem isSeqPrefix_prefixEvalString {c : Code} {τ : List ℕ} {f g : ℕ → ℕ}
    (hτ : IsSeqPrefix τ f) (hg : ∀ x, g x ∈ Code.eval (f : ℕ →. ℕ) c x) :
    IsSeqPrefix (prefixEvalString c τ) g := fun i hi ↦
  Part.mem_unique (mem_eval_coe_of_evalOnFunPrefix hτ (getElem_prefixEvalString_eq hi)) (hg i)

/-- **Uniform prefix length on compact oracle sets.** If `K : Set (ℕ → ℕ)` is compact and
`Code.eval (f : ℕ →. ℕ) c i` converges for every `f ∈ K` and `i < m`, then some uniform prefix
length `L` guarantees `m ≤ (prefixEvalString c (seqPrefix f L)).length` for all `f ∈ K`. -/
theorem exists_uniform_length_prefixEvalString_of_isCompact {K : Set (ℕ → ℕ)} (hK : IsCompact K)
    {c : Code} {m : ℕ} (hdom : ∀ f ∈ K, ∀ i < m, (Code.eval (f : ℕ →. ℕ) c i).Dom) :
    ∃ L : ℕ, ∀ f ∈ K, m ≤ (prefixEvalString c (seqPrefix f L)).length := by
  induction m with
  | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
  | succ m ih =>
    obtain ⟨L₁, hL₁⟩ := ih fun f hf i hi ↦ hdom f hf i (Nat.lt_succ_of_lt hi)
    obtain ⟨L₂, hL₂⟩ := Code.exists_uniform_evaln_of_isCompact hK (c := c) (x := m)
      fun f hf ↦ hdom f hf m (Nat.lt_succ_self m)
    refine ⟨max L₁ L₂, fun f hf ↦ length_prefixEvalString_ge_iff.mpr fun i hi ↦ ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp
        ((length_prefixEvalString_ge_iff.mp (hL₁ f hf)) i hlt)
      simp [evalOnFunPrefix_mono (seqPrefix_isPrefix_seqPrefix (f := f) (le_max_left L₁ L₂)) hy]
    · obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (hL₂ f hf)
      have hd' := Code.evaln_mono (le_max_right L₁ L₂) hd
      have heq : Set.EqOn (fun z ↦ some (f z)) (funPrefixAnswers (seqPrefix f (max L₁ L₂)))
          (Set.Iio d.use) := fun z hz ↦ by
        have hzlen : z < (seqPrefix f (max L₁ L₂)).length := by
          rw [length_seqPrefix]; exact (Set.mem_Iio.mp hz).trans_le (Code.evaln_use_le hd')
        simpa [Code.partAnswers_coe] using
          (funPrefixAnswers_eq_partAnswers_of_lt (isSeqPrefix_seqPrefix f _) hzlen).symm
      exact Option.isSome_iff_exists.mpr ⟨d.output, evalOnFunPrefix_eq_some_iff.mpr
        ⟨d, by simpa only [length_seqPrefix] using Code.evaln_eq_some_of_eqOn hd' heq, rfl⟩⟩

/-- Uniform prefix length for `prefixEvalString` over any bounded-branching tree
`{f : ℕ → ℕ | ∀ z, f z ≤ b z}`. -/
theorem exists_uniform_length_prefixEvalString_of_forall_le (b : ℕ → ℕ) {c : Code} {m : ℕ}
    (hdom : ∀ f : ℕ → ℕ, (∀ z, f z ≤ b z) → ∀ i < m, (Code.eval (f : ℕ →. ℕ) c i).Dom) :
    ∃ L : ℕ, ∀ f : ℕ → ℕ, (∀ z, f z ≤ b z) → m ≤ (prefixEvalString c (seqPrefix f L)).length :=
  exists_uniform_length_prefixEvalString_of_isCompact (Code.isCompact_forall_le b) hdom

end PrefixEvalString

/-! ### Effective functional transformations (`Code`) -/

section CodeTransformations

private theorem exists_code_of_primrec_nat {g : ℕ → ℕ} (hg : Primrec g) :
    ∃ c : Code, ∀ O n, Code.eval O c n = Part.some (g n) :=
  (Code.exists_forall_eval_eq_of_partrec (Nat.Partrec.of_primrec (Primrec.nat_iff.1 hg))).imp
    fun _ h O n ↦ by simp [h O]

private theorem exists_code_seqPrefix :
    ∃ c : Code, ∀ (f : ℕ → ℕ) a k,
      Code.eval (f : ℕ →. ℕ) c (Nat.pair a k) = Part.some (encode (seqPrefix f k)) := by
  obtain ⟨cs, hcs⟩ := exists_code_of_primrec_nat
    (g := fun m ↦ encode (ofNat (List ℕ) m.unpair.1 ++ [m.unpair.2])) <|
    Primrec.encode.comp <| Primrec.list_append.comp
      ((Primrec.ofNat (List ℕ)).comp (Primrec.fst.comp Primrec.unpair))
      (Primrec.list_cons.comp (Primrec.snd.comp Primrec.unpair) (Primrec.const []))
  refine ⟨Code.prec Code.zero
      (Code.comp cs (Code.pair (Code.comp Code.right Code.right)
        (Code.comp Code.oracle (Code.comp Code.left Code.right)))), fun f a k ↦ ?_⟩
  induction k with
  | zero => simp
  | succ k ih => rw [Code.eval_prec_succ, ih]; simp [hcs, Seq.seq, seqPrefix_succ]

private theorem exists_code_seqPrefix_apply {g : ℕ × ℕ × List ℕ → ℕ} (hg : Primrec g) :
    ∃ c : Code, ∀ (f : ℕ → ℕ) x s,
      Code.eval (f : ℕ →. ℕ) c (Nat.pair x s) = Part.some (g (x, s, seqPrefix f s)) := by
  obtain ⟨ca, hca⟩ := exists_code_seqPrefix
  obtain ⟨cg, hcg⟩ := exists_code_of_primrec_nat
    (g := fun m ↦ g (m.unpair.1.unpair.1, m.unpair.1.unpair.2, ofNat (List ℕ) m.unpair.2)) <|
    hg.comp <| (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).pair <|
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair))).pair <|
        (Primrec.ofNat (List ℕ)).comp (Primrec.snd.comp Primrec.unpair)
  refine ⟨Code.comp cg (Code.pair (Code.pair Code.left Code.right) ca), fun f x s ↦ ?_⟩
  simp [hca, hcg, Seq.seq]

/-- **Totalizing functional transformation avoiding a c.e. bad-string set.** Given a computably
enumerable set `B : Set (List ℕ)` (`REPred (· ∈ B)`) and a program `c : Code`, there exists a
single program `c' : Code` that races `evalOnFunPrefix (seqPrefix f s) c x` against stage
enumeration of `seqPrefix f n ∈ B` (`n ≤ s`), returning `0` if `B` fires first:
1. If every initial segment of `f` avoids `B`, then
   `Code.eval (f : ℕ →. ℕ) c' = Code.eval (f : ℕ →. ℕ) c`.
2. If some initial segment of `f` lies in `B`, then `Code.eval (f : ℕ →. ℕ) c'` is total. -/
theorem exists_code_total_avoiding_rePred {B : Set (List ℕ)} (hB : REPred (· ∈ B)) (c : Code) :
    ∃ c' : Code, ∀ f : ℕ → ℕ,
      ((∀ n, seqPrefix f n ∉ B) → Code.eval (f : ℕ →. ℕ) c' = Code.eval (f : ℕ →. ℕ) c) ∧
      ((∃ n, seqPrefix f n ∈ B) → ∀ x, (Code.eval (f : ℕ →. ℕ) c' x).Dom) := by
  classical
  obtain ⟨cB, hcB⟩ := Nat.Partrec.Code.exists_code.1 hB
  have hcB_dom (σ : List ℕ) : σ ∈ B ↔ (cB.eval (encode σ)).Dom := by
    have hev := congrFun hcB (encode σ)
    simp only [encodek, Part.coe_some, Part.bind_some] at hev
    rw [hev, Part.dom_iff_mem]; simp [Part.mem_assert_iff]
  let hitB : ℕ × ℕ × List ℕ → Prop := fun p ↦
    ∃ n ≤ p.2.1, (Nat.Partrec.Code.evaln p.2.1 cB (encode (p.2.2.take n))).isSome = true
  have hhitB_test : PrimrecRel fun n (p : ℕ × ℕ × List ℕ) ↦
      (Nat.Partrec.Code.evaln p.2.1 cB (encode (p.2.2.take n))).isSome = true :=
    Primrec.eq.comp (Primrec.option_isSome.comp <| Nat.Partrec.Code.primrec_evaln.comp <|
      ((Primrec.fst.comp (Primrec.snd.comp Primrec.snd)).pair (Primrec.const cB)).pair
        (Primrec.encode.comp (Primrec.list_take.comp Primrec.fst
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))) (Primrec.const true)
  have hhitB : PrimrecPred hitB := (hhitB_test.exists_mem_list.comp
    (Primrec.list_range.comp (Primrec.succ.comp (Primrec.fst.comp Primrec.snd)))
    Primrec.id).of_eq fun p ↦ by simp [hitB]
  let obs : ℕ × ℕ × List ℕ → Option ℕ := fun p ↦
    evalOnFunPrefix p.2.2 c p.1 <|> if hitB p then some 0 else none
  have hobs : Primrec obs := Primrec.option_orElse.comp
    (primrec_evalOnFunPrefix.comp
      ((Primrec.snd.comp Primrec.snd).pair ((Primrec.const c).pair Primrec.fst)))
    (Primrec.ite hhitB (Primrec.const (some 0)) (Primrec.const none))
  obtain ⟨t, ht⟩ := exists_code_seqPrefix_apply (g := fun p ↦ bif (obs p).isSome then 0 else 1)
    (Primrec.cond (Primrec.option_isSome.comp hobs) (Primrec.const 0) (Primrec.const 1))
  obtain ⟨r, hr⟩ := exists_code_seqPrefix_apply (g := fun p ↦ (obs p).getD 0)
    (Primrec.option_getD.comp hobs (Primrec.const 0))
  refine ⟨Code.comp r (Code.pair (Code.pair Code.left Code.right)
    (Code.comp (Code.rfind' t) (Code.pair (Code.pair Code.left Code.right) Code.zero))),
    fun f ↦ ?_⟩
  have hid (x : ℕ) : Code.eval (f : ℕ →. ℕ) (Code.pair Code.left Code.right) x = Part.some x := by
    simp [Seq.seq]
  have hsearch (x : ℕ) : Code.eval (f : ℕ →. ℕ)
      (Code.comp (Code.rfind' t) (Code.pair (Code.pair Code.left Code.right) Code.zero)) x =
      Nat.rfind fun s ↦ Part.some (obs (x, s, seqPrefix f s)).isSome := by
    have hp : (fun s ↦ Part.map (fun m ↦ decide (m = 0))
        (Code.eval (f : ℕ →. ℕ) t (Nat.pair x s))) =
        fun s ↦ Part.some (obs (x, s, seqPrefix f s)).isSome := funext fun s ↦ by
      simp only [ht, Part.map_some]; cases obs (x, s, seqPrefix f s) <;> rfl
    rw [Code.eval_comp, Code.eval_pair, hid, Code.eval_zero]
    simp only [Seq.seq, Part.map_eq_map, Part.map_some, Part.bind_some, PFun.some_bind,
      Code.eval_rfind', Nat.add_zero]
    rw [hp]; exact Part.map_id' (fun _ ↦ rfl) _
  have hchar (x y : ℕ) : y ∈ Code.eval (f : ℕ →. ℕ) (Code.comp r (Code.pair (Code.pair Code.left
      Code.right) (Code.comp (Code.rfind' t) (Code.pair (Code.pair Code.left Code.right)
      Code.zero)))) x ↔ ∃ s, (obs (x, s, seqPrefix f s)).isSome = true ∧
        (∀ u < s, (obs (x, u, seqPrefix f u)).isSome = false) ∧
        (obs (x, s, seqPrefix f s)).getD 0 = y := by
    rw [Code.eval_comp]
    constructor
    · intro h
      obtain ⟨m, hm, hy⟩ := Part.mem_bind_iff.1 h
      obtain ⟨x', hx', s, hs, rfl⟩ := Code.mem_eval_pair.mp hm
      rw [hid, Part.mem_some_iff] at hx'; subst hx'; rw [hsearch] at hs
      obtain ⟨hs₁, hs₂⟩ := Nat.mem_rfind.mp hs; rw [hr, Part.mem_some_iff] at hy
      exact ⟨s, (Part.mem_some_iff.mp hs₁).symm, fun u hu ↦ (Part.mem_some_iff.mp (hs₂ hu)).symm,
        hy.symm⟩
    · rintro ⟨s, hs₁, hs₂, rfl⟩
      refine Part.mem_bind (Code.mem_eval_pair.mpr ⟨x, by rw [hid]; exact Part.mem_some x, s, ?_,
        rfl⟩) (by rw [hr]; exact Part.mem_some _)
      rw [hsearch]
      exact Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr hs₁.symm, fun {u} hu ↦
        Part.mem_some_iff.mpr (hs₂ u hu).symm⟩
  refine ⟨fun havoid ↦ ?_, fun ⟨n₀, hn₀⟩ x ↦ ?_⟩
  · have hobs_eq (x s : ℕ) : obs (x, s, seqPrefix f s) = evalOnFunPrefix (seqPrefix f s) c x := by
      have hhit : ¬ hitB (x, s, seqPrefix f s) := by
        rintro ⟨n, hns, hn⟩; obtain ⟨y, hy⟩ := Option.isSome_iff_exists.mp hn
        have htake : (seqPrefix f s).take n = seqPrefix f n := by
          rw [List.prefix_iff_eq_take.mp (seqPrefix_isPrefix_seqPrefix (f := f) hns),
            length_seqPrefix]
        rw [htake] at hy
        exact havoid n ((hcB_dom _).mpr (Part.dom_iff_mem.mpr ⟨y, Nat.Partrec.Code.evaln_sound hy⟩))
      simp [obs, hhit]
    ext x y; rw [hchar]
    constructor
    · rintro ⟨s, hs₁, -, heq⟩
      rw [hobs_eq] at hs₁ heq; obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp hs₁
      rw [hv, Option.getD_some] at heq; subst heq
      exact mem_eval_coe_of_evalOnFunPrefix (isSeqPrefix_seqPrefix f s) hv
    · intro hy
      obtain ⟨s, hs⟩ := mem_eval_coe_iff_exists_evalOnFunPrefix.mp hy
      have hex : ∃ s, (obs (x, s, seqPrefix f s)).isSome = true :=
        ⟨s, by rw [hobs_eq, hs, Option.isSome_some]⟩
      obtain ⟨y₀, hy₀⟩ := Option.isSome_iff_exists.mp
        (hobs_eq x (Nat.find hex) ▸ Nat.find_spec hex)
      obtain rfl : y₀ = y :=
        Part.mem_unique (mem_eval_coe_of_evalOnFunPrefix (isSeqPrefix_seqPrefix f _) hy₀) hy
      exact ⟨Nat.find hex, by rw [hobs_eq, hy₀, Option.isSome_some],
        fun u hu ↦ Bool.eq_false_iff.mpr (Nat.find_min hex hu), by rw [hobs_eq, hy₀]; rfl⟩
  · obtain ⟨y₀, hy₀⟩ := Part.dom_iff_mem.mp ((hcB_dom (seqPrefix f n₀)).mp hn₀)
    obtain ⟨k₀, hk₀⟩ := Nat.Partrec.Code.evaln_complete.mp hy₀
    have htake : (seqPrefix f (max n₀ k₀)).take n₀ = seqPrefix f n₀ := by
      rw [List.prefix_iff_eq_take.mp (seqPrefix_isPrefix_seqPrefix (f := f) (le_max_left n₀ k₀)),
        length_seqPrefix]
    have hhit₁ : hitB (x, max n₀ k₀, seqPrefix f (max n₀ k₀)) := ⟨n₀, le_max_left n₀ k₀, by
      rw [htake]; exact Option.isSome_iff_exists.mpr
        ⟨y₀, Nat.Partrec.Code.evaln_mono (le_max_right n₀ k₀) hk₀⟩⟩
    have hex : ∃ s, (obs (x, s, seqPrefix f s)).isSome = true := ⟨max n₀ k₀, by
      simp only [obs, hhit₁, ↓reduceIte]
      cases evalOnFunPrefix (seqPrefix f (max n₀ k₀)) c x <;> rfl⟩
    exact Part.dom_iff_mem.mpr ⟨(obs (x, Nat.find hex, seqPrefix f (Nat.find hex))).getD 0,
      (hchar x _).mpr ⟨Nat.find hex, Nat.find_spec hex,
        fun u hu ↦ Bool.eq_false_iff.mpr (Nat.find_min hex hu), rfl⟩⟩

/-- **Output-bounding functional transformation.** Given a computable bound `h : ℕ → ℕ` and a
program `c : Code`, there exists a single program `c' : Code` such that for every partial oracle
`O : ℕ →. ℕ` and input `x`, `c'` produces the exact same output as `c` when that output is
strictly less than `h x`, and diverges otherwise. -/
theorem exists_code_restrict_lt {h : ℕ → ℕ} (hh : Computable h) (c : Code) :
    ∃ c' : Code, ∀ (O : ℕ →. ℕ) x y,
      y ∈ Code.eval O c' x ↔ y ∈ Code.eval O c x ∧ y < h x := by
  obtain ⟨ch, hch⟩ := Code.exists_forall_eval_eq_of_partrec (Partrec.nat_iff.1 hh.partrec)
  let guardF : ℕ →. ℕ := fun z ↦
    cond (decide (z.unpair.1 < z.unpair.2)) (Part.some z.unpair.1) Part.none
  have hc_lt : Computable fun z : ℕ ↦ decide (z.unpair.1 < z.unpair.2) :=
    (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.unpair)
      (Primrec.snd.comp Primrec.unpair)).decide.to_comp
  obtain ⟨cg, hcg⟩ := Code.exists_forall_eval_eq_of_partrec <| Partrec.nat_iff.1 <|
    Partrec.cond hc_lt (Primrec.fst.comp Primrec.unpair).to_comp.partrec Partrec.none
  refine ⟨Code.comp cg (Code.pair c ch), fun O x y ↦ ?_⟩
  have hch' : Code.eval O ch x = Part.some (h x) := congrFun (hch O) x
  have hcg' (a b : ℕ) : y ∈ Code.eval O cg (Nat.pair a b) ↔ a < b ∧ y = a := by
    rw [congrFun (hcg O) (Nat.pair a b)]; simp only [Nat.unpair_pair]
    by_cases hab : a < b <;> simp [hab]
  rw [Code.eval_comp]
  refine ⟨fun hmem ↦ ?_, fun ⟨hy, hylt⟩ ↦ Part.mem_bind (Code.mem_eval_pair.mpr
    ⟨y, hy, h x, by rw [hch']; exact Part.mem_some (h x), rfl⟩) ((hcg' y (h x)).mpr ⟨hylt, rfl⟩)⟩
  obtain ⟨z, hz, hy⟩ := Part.mem_bind_iff.1 hmem
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Code.mem_eval_pair.mp hz
  rw [hch', Part.mem_some_iff] at hy₂; subst hy₂
  obtain ⟨hy₁_lt, rfl⟩ := (hcg' y₁ (h x)).mp hy; exact ⟨hy₁, hy₁_lt⟩

end CodeTransformations

/-! ### Nontrivial positive and negative witnesses -/

section Witnesses

/-- Negative & positive witness for `evalOnFunPrefix`: `[]` fails on `Code.zero` while `[7]`
succeeds with `some 0`. -/
theorem evalOnFunPrefix_nil_zero : evalOnFunPrefix [] Code.zero 0 = none :=
  evalOnFunPrefix_nil Code.zero 0

/-- Positive witness for `evalOnFunPrefix`: `[7]` evaluates `Code.zero` at `0` to `some 0`. -/
theorem evalOnFunPrefix_singleton_zero : evalOnFunPrefix [7] Code.zero 0 = some 0 :=
  evalOnFunPrefix_eq_some_iff.mpr ⟨⟨0, 0⟩, Code.evaln_succ_zero_eq_some.mpr ⟨le_rfl, rfl⟩, rfl⟩

/-- Separation witness for `evalOnFunPrefix`: `Code.oracle` returns direct values from `τ`,
distinguishing `[2]` from `[5]` at `0` while failing at `1`. -/
theorem evalOnFunPrefix_oracle_zero_sep :
    evalOnFunPrefix [2] Code.oracle 0 = some 2 ∧ evalOnFunPrefix [5] Code.oracle 0 = some 5 ∧
      evalOnFunPrefix [2] Code.oracle 1 = none :=
  ⟨evalOnFunPrefix_eq_some_iff.mpr
      ⟨⟨2, 1⟩, Code.evaln_succ_oracle_eq_some.mpr ⟨le_rfl, 2, rfl, rfl⟩, rfl⟩,
   evalOnFunPrefix_eq_some_iff.mpr
      ⟨⟨5, 1⟩, Code.evaln_succ_oracle_eq_some.mpr ⟨le_rfl, 5, rfl, rfl⟩, rfl⟩,
   evalOnFunPrefix_eq_none_of_le le_rfl⟩

/-- Positive and separation witness for `evalOnJoinFunPrefix`: `Code.oracle` at `0` reads
`2 * X.indicator 1 0`, and at odd input `1` distinguishes `[7, 9]` (`15`) from `[0, 9]` (`1`). -/
theorem evalOnJoinFunPrefix_oracle_sep (X : Set ℕ) :
    evalOnJoinFunPrefix X [7] Code.oracle 0 = some (2 * X.indicator 1 0) ∧
      evalOnJoinFunPrefix X [7, 9] Code.oracle 1 = some 15 ∧
      evalOnJoinFunPrefix X [0, 9] Code.oracle 1 = some 1 :=
  ⟨evalOnJoinFunPrefix_eq_some_iff.mpr ⟨⟨2 * X.indicator 1 0, 1⟩,
      Code.evaln_succ_oracle_eq_some.mpr ⟨le_rfl, 2 * X.indicator 1 0,
        joinFunPrefixAnswers_zero X [7], rfl⟩, rfl⟩,
   evalOnJoinFunPrefix_eq_some_iff.mpr ⟨⟨15, 2⟩, Code.evaln_succ_oracle_eq_some.mpr ⟨by simp, 15,
      by simpa using joinFunPrefixAnswers_two_mul_add_one X [7, 9] 0, rfl⟩, rfl⟩,
   evalOnJoinFunPrefix_eq_some_iff.mpr ⟨⟨1, 2⟩, Code.evaln_succ_oracle_eq_some.mpr ⟨by simp, 1,
      by simpa using joinFunPrefixAnswers_two_mul_add_one X [0, 9] 0, rfl⟩, rfl⟩⟩

/-- Positive and strict-truncation witnesses for `prefixEvalString`: `Code.oracle` on `[3, 8]`
reproduces `[3, 8]`, while `Code.comp Code.oracle Code.succ` halts only at `0`, yielding `[8]`. -/
theorem prefixEvalString_oracle_witness :
    prefixEvalString Code.oracle [3, 8] = [3, 8] ∧
      prefixEvalString (Code.comp Code.oracle Code.succ) [3, 8] = [8] := by
  have h0 : evalOnFunPrefix [3, 8] Code.oracle 0 = some 3 := evalOnFunPrefix_eq_some_iff.mpr
    ⟨⟨3, 1⟩, Code.evaln_succ_oracle_eq_some.mpr ⟨by simp, 3, rfl, rfl⟩, rfl⟩
  have h1 : evalOnFunPrefix [3, 8] Code.oracle 1 = some 8 := evalOnFunPrefix_eq_some_iff.mpr
    ⟨⟨8, 2⟩, Code.evaln_succ_oracle_eq_some.mpr ⟨by simp, 8, rfl, rfl⟩, rfl⟩
  have hc0 : evalOnFunPrefix [3, 8] (Code.comp Code.oracle Code.succ) 0 = some 8 :=
    evalOnFunPrefix_eq_some_iff.mpr ⟨⟨8, 2⟩, Code.evaln_succ_comp_eq_some.mpr ⟨by simp,
      ⟨1, 0⟩, ⟨8, 2⟩, Code.evaln_succ_succ_eq_some.mpr ⟨by simp, rfl⟩,
      Code.evaln_succ_oracle_eq_some.mpr ⟨by simp, 8, rfl, rfl⟩, rfl⟩, rfl⟩
  have hc1 : evalOnFunPrefix [3, 8] (Code.comp Code.oracle Code.succ) 1 = none := by
    cases heval : evalOnFunPrefix [3, 8] (Code.comp Code.oracle Code.succ) 1 with
    | none => rfl
    | some _ =>
      obtain ⟨d, hd, -⟩ := evalOnFunPrefix_eq_some_iff.mp heval
      obtain ⟨-, _, df, hdg, hdf, rfl⟩ := Code.evaln_succ_comp_eq_some.mp hd
      obtain ⟨-, rfl⟩ := Code.evaln_succ_succ_eq_some.mp hdg
      have hbd := Code.evaln_bound hdf; simp at hbd
  exact ⟨by simp [prefixEvalString_def, h0, h1], by simp [prefixEvalString_def, hc0, hc1]⟩

/-- Positive and negative witness for `exists_code_restrict_lt`: restricting `Code.oracle` below
`2` preserves `1` while turning `2` into divergence. -/
theorem exists_code_restrict_lt_witness :
    ∃ c' : Code, (1 : ℕ) ∈ Code.eval ((fun _ ↦ 1 : ℕ → ℕ) : ℕ →. ℕ) c' 0 ∧
      ¬ (Code.eval ((fun _ ↦ 2 : ℕ → ℕ) : ℕ →. ℕ) c' 0).Dom := by
  obtain ⟨c', hc'⟩ := exists_code_restrict_lt (Computable.const 2) Code.oracle
  refine ⟨c', (hc' _ 0 1).mpr ⟨by simp, by decide⟩, fun hdom ↦ ?_⟩
  obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
  obtain ⟨hy2, hylt⟩ := (hc' _ 0 y).mp hy
  simp only [Code.eval_oracle, PFun.coe_val, Part.mem_some_iff] at hy2; omega

/-- Positive and negative witness for `exists_code_total_avoiding_rePred`: from
`Code.rfind' Code.succ` and `B = {[0]}`, the transformed code diverges on `fun _ ↦ 1` and is total
on `fun _ ↦ 0`. -/
theorem exists_code_total_avoiding_rePred_witness :
    ∃ c' : Code, ¬ (Code.eval ((fun _ ↦ 1 : ℕ → ℕ) : ℕ →. ℕ) c' 0).Dom ∧
      ∀ x : ℕ, (Code.eval ((fun _ ↦ 0 : ℕ → ℕ) : ℕ →. ℕ) c' x).Dom := by
  have hB : REPred (· ∈ ({[0]} : Set (List ℕ))) := ((Primrec.eq.comp Primrec.id
    (Primrec.const ([0] : List ℕ))).of_eq fun _ ↦ Set.mem_singleton_iff.symm).computablePred.to_re
  obtain ⟨c', hc'⟩ := exists_code_total_avoiding_rePred hB (Code.rfind' Code.succ)
  refine ⟨c', ?_, (hc' (fun _ ↦ 0)).2 ⟨1, by simp [seqPrefix_def]⟩⟩
  have havoid : ∀ n, seqPrefix (fun _ ↦ 1) n ∉ ({[0]} : Set (List ℕ)) := fun n hmem ↦ by
    rw [Set.mem_singleton_iff] at hmem
    obtain rfl : n = 1 := by simpa using congrArg List.length hmem
    simp [seqPrefix_def] at hmem
  rw [(hc' (fun _ ↦ 1)).1 havoid]
  intro hdom; obtain ⟨y, hy⟩ := Part.dom_iff_mem.mp hdom
  rw [show (0 : ℕ) = Nat.pair 0 0 from rfl, Code.eval_rfind', Part.mem_map_iff] at hy
  obtain ⟨n, hn, -⟩ := hy; obtain ⟨hn_zero, -⟩ := Nat.mem_rfind.mp hn; simp at hn_zero

end Witnesses

end Computability
