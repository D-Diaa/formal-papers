module

public import PaperLib.Computability.TuringDegree.Basic
public import TauCeti.Computability.SingleOracle.Evaln

import TauCeti.Computability.Hierarchy.One
import TauCeti.Computability.SingleOracle.Primrec

/-!
# Friedberg's Jump Inversion Theorem

Friedberg (1957) proved by finite-extension oracle forcing that every total Turing degree above
`0'` is realized as `a' = a ⊔ 0'` for a total degree `a`, relativized above any base set `Z`.
Building on `PaperLib.Computability.TuringDegree.Basic`, this module develops binary oracle
prefixes (`List.ofNatBool`, `Set.ExtendsOraclePrefix`, `Set.oraclePrefix`), Friedberg forcing
(`IsAdmissible`, `Forces`, `forceExt`, `stage`, `limitSet`), and relativized and iterated jump
inversion (`iteratedLimitSet`).

## Main declarations

- `Set.memBool`, `Set.ExtendsOraclePrefix`, `Set.oraclePrefix`.
- `TauCeti.FriedbergJump.IsAdmissible`, `TauCeti.FriedbergJump.decideAdmissible`,
  `TauCeti.FriedbergJump.Forces`, `TauCeti.FriedbergJump.forceExt`, `TauCeti.FriedbergJump.stage`,
  `TauCeti.FriedbergJump.limitSet`, `TauCeti.FriedbergJump.iteratedLimitSet`.
- `Set.exists_oneOneReducible_and_turingEquivalent_jump`,
  `Set.exists_turingReducible_and_turingEquivalent_iterate_jump`,
  `TuringDegree.exists_isTotal_jump_eq_and_sup_eq`, `TuringDegree.exists_isTotal_jump_eq_iff`,
  `TuringDegree.exists_isTotal_incomparable_jump_empty_and_jump_eq`,
  `TuringDegree.exists_ofSet_iterate_jump_eq_iff`.
-/

public section

open scoped Computability
open Encodable Denumerable TauCeti.Oracle.Single

namespace Set

/-- Boolean characteristic function of `X : Set ℕ`, returning `true` on `X` and `false` on `Xᶜ`. -/
noncomputable def memBool (X : Set ℕ) (n : ℕ) : Bool := X.indicator (1 : ℕ → ℕ) n == 1

/-- Definitional unfolding of `Set.memBool`. -/
theorem memBool_def (X : Set ℕ) (n : ℕ) : X.memBool n = (X.indicator (1 : ℕ → ℕ) n == 1) := (rfl)

/-- `X.memBool n` equals `true` if and only if `n ∈ X`. -/
@[simp, grind =] theorem memBool_eq_true_iff {X : Set ℕ} {n : ℕ} :
    X.memBool n = true ↔ n ∈ X := by by_cases hn : n ∈ X <;> simp [memBool_def, hn]

/-- `X.memBool n` equals `false` if and only if `n ∉ X`. -/
@[simp, grind =] theorem memBool_eq_false_iff {X : Set ℕ} {n : ℕ} :
    X.memBool n = false ↔ n ∉ X := by by_cases hn : n ∈ X <;> simp [memBool_def, hn]

/-- Converting `X.memBool n` to `ℕ` recovers the `{0, 1}`-valued indicator of `X`. -/
@[simp, grind =] theorem toNat_memBool (X : Set ℕ) (n : ℕ) :
    (X.memBool n).toNat = X.indicator (1 : ℕ → ℕ) n := by
  by_cases hn : n ∈ X <;> simp [memBool_def, hn]

/-- When membership in `X` is decidable, `X.memBool n` agrees with `decide (n ∈ X)`. -/
theorem memBool_eq_decide (X : Set ℕ) [DecidablePred (· ∈ X)] (n : ℕ) :
    X.memBool n = decide (n ∈ X) := by by_cases hn : n ∈ X <;> simp [hn]

/-- The Boolean characteristic function `X.memBool` is computable in `X.oracle`. -/
theorem computableIn_memBool (X : Set ℕ) : ComputableIn {X.oracle} X.memBool :=
  (Primrec.beq.comp Primrec.id (Primrec.const 1)).computableIn.comp X.computableIn_indicator

/-- A set `X : Set ℕ` **extends** a finite binary oracle prefix `σ : List Bool` if membership in
`X` agrees with `σ[j]` at every address `j < σ.length`. -/
def ExtendsOraclePrefix (σ : List Bool) (X : Set ℕ) : Prop :=
  ∀ j (hj : j < σ.length), (j ∈ X ↔ σ[j] = true)

/-- Definitional unfolding of `Set.ExtendsOraclePrefix`. -/
theorem extendsOraclePrefix_def (σ : List Bool) (X : Set ℕ) :
    ExtendsOraclePrefix σ X = ∀ j (hj : j < σ.length), (j ∈ X ↔ σ[j] = true) := (rfl)

/-- `X` extends `σ` iff `j ∈ X ↔ σ[j] = true` for every index `j < σ.length`. -/
@[simp, grind =] theorem extendsOraclePrefix_iff {σ : List Bool} {X : Set ℕ} :
    ExtendsOraclePrefix σ X ↔ ∀ j (hj : j < σ.length), (j ∈ X ↔ σ[j] = true) := Iff.rfl

/-- Prefix extension characterized via `X.memBool`. -/
theorem extendsOraclePrefix_iff_memBool {σ : List Bool} {X : Set ℕ} :
    ExtendsOraclePrefix σ X ↔ ∀ j (hj : j < σ.length), X.memBool j = σ[j] :=
  forall₂_congr fun j hj ↦ by cases σ[j] <;> simp

/-- Prefix extension characterized via `decide (j ∈ X)`. -/
theorem extendsOraclePrefix_iff_decide {σ : List Bool} {X : Set ℕ} [DecidablePred (· ∈ X)] :
    ExtendsOraclePrefix σ X ↔ ∀ j (hj : j < σ.length), decide (j ∈ X) = σ[j] := by
  simp only [extendsOraclePrefix_iff_memBool, memBool_eq_decide]

/-- Prefix extension characterized via `{0, 1}`-valued set indicators. -/
theorem extendsOraclePrefix_iff_indicator {σ : List Bool} {X : Set ℕ} :
    ExtendsOraclePrefix σ X ↔ ∀ j (hj : j < σ.length), X.indicator (1 : ℕ → ℕ) j = σ[j].toNat :=
  extendsOraclePrefix_iff_memBool.trans <| forall₂_congr fun j hj ↦ by
    rw [← toNat_memBool]; cases X.memBool j <;> cases σ[j] <;> simp

/-- Prefix extension characterized via optional coordinate lookup on `σ`. -/
theorem extendsOraclePrefix_iff_indicator_getD {σ : List Bool} {X : Set ℕ} :
    ExtendsOraclePrefix σ X ↔
      ∀ j < σ.length, X.indicator (1 : ℕ → ℕ) j = (σ[j]?.map Bool.toNat).getD 0 :=
  extendsOraclePrefix_iff_indicator.trans <| forall₂_congr fun _ hj ↦ by
    rw [List.getElem?_eq_getElem hj]; rfl

/-- Prefix extension holds iff `(List.range σ.length).map (X.indicator 1) = σ.map Bool.toNat`. -/
theorem extendsOraclePrefix_iff_map_range_indicator {σ : List Bool} {X : Set ℕ} :
    ExtendsOraclePrefix σ X ↔
      (List.range σ.length).map (X.indicator (1 : ℕ → ℕ)) = σ.map Bool.toNat := by
  rw [extendsOraclePrefix_iff_indicator, List.ext_getElem_iff]; simp

/-- Every set `X : Set ℕ` extends the empty binary oracle prefix `[]`. -/
theorem extendsOraclePrefix_nil (X : Set ℕ) : ExtendsOraclePrefix [] X :=
  fun _ hj ↦ absurd hj (Nat.not_lt_zero _)

/-- Prefix extension is downward closed along `List.IsPrefix` (`<+:`). -/
theorem ExtendsOraclePrefix.of_isPrefix {σ τ : List Bool} {X : Set ℕ} (hστ : σ <+: τ)
    (hτ : ExtendsOraclePrefix τ X) : ExtendsOraclePrefix σ X := by
  intro j hj; rw [hστ.getElem hj]; exact hτ j (hj.trans_le hστ.length_le)

/-- Every answer read from `σ.map Bool.toNat` belongs to `X.oracle` when `X` extends `σ`. -/
theorem ExtendsOraclePrefix.mem_oracle_of_getElem?_map {σ : List Bool} {X : Set ℕ}
    (h : ExtendsOraclePrefix σ X) {z y : ℕ} (hy : (σ.map Bool.toNat)[z]? = some y) :
    y ∈ X.oracle z := by
  rw [List.getElem?_map] at hy
  obtain ⟨b, hb, rfl⟩ := Option.map_eq_some_iff.mp hy
  obtain ⟨hz, rfl⟩ := List.getElem?_eq_some_iff.mp hb
  rw [oracle_apply, Part.mem_some_iff, extendsOraclePrefix_iff_indicator.mp h z hz]

/-- Non-vacuity witness: there exist a non-empty binary prefix and a set extending it. -/
theorem exists_extendsOraclePrefix :
    ∃ (σ : List Bool) (X : Set ℕ), σ ≠ [] ∧ ExtendsOraclePrefix σ X :=
  ⟨[false], ∅, List.cons_ne_nil _ _, fun j hj ↦ by obtain rfl := Nat.lt_one_iff.mp hj; simp⟩

/-- Non-tautology witness: there exist a binary prefix and a set not extending it. -/
theorem exists_not_extendsOraclePrefix :
    ∃ (σ : List Bool) (X : Set ℕ), ¬ ExtendsOraclePrefix σ X :=
  ⟨[true], ∅, fun h ↦ by simpa using h 0 (by simp)⟩

/-- The length-`n` binary characteristic prefix `[χ_X(0), …, χ_X(n - 1)]` of `X : Set ℕ`. -/
noncomputable def oraclePrefix (X : Set ℕ) (n : ℕ) : List Bool := (List.range n).map X.memBool

/-- Definitional unfolding of `Set.oraclePrefix`. -/
theorem oraclePrefix_def (X : Set ℕ) (n : ℕ) : X.oraclePrefix n = (List.range n).map X.memBool :=
  (rfl)

/-- The length-`0` oracle prefix of any set `X` is empty. -/
@[simp, grind =] theorem oraclePrefix_zero (X : Set ℕ) : X.oraclePrefix 0 = [] := by
  simp [oraclePrefix_def]

/-- The length of `X.oraclePrefix n` is `n`. -/
@[simp, grind =] theorem length_oraclePrefix (X : Set ℕ) (n : ℕ) :
    (X.oraclePrefix n).length = n := by simp [oraclePrefix_def]

/-- The `j`-th entry of `X.oraclePrefix n` is `X.memBool j`. -/
@[simp, grind =] theorem getElem_oraclePrefix (X : Set ℕ) (n j : ℕ)
    (hj : j < (X.oraclePrefix n).length) :
    (X.oraclePrefix n)[j] = X.memBool j := by simp [oraclePrefix_def]

/-- Mapping `Bool.toNat` over `X.oraclePrefix n` yields the `{0, 1}`-valued indicator prefix. -/
@[simp, grind =] theorem map_toNat_oraclePrefix (X : Set ℕ) (n : ℕ) :
    (X.oraclePrefix n).map Bool.toNat = (List.range n).map (X.indicator (1 : ℕ → ℕ)) := by
  simp [oraclePrefix_def, Function.comp_def]

/-- For decidable `X`, `X.oraclePrefix n` maps `List.range n` by `decide (· ∈ X)`. -/
theorem oraclePrefix_eq_map_decide (X : Set ℕ) [DecidablePred (· ∈ X)] (n : ℕ) :
    X.oraclePrefix n = (List.range n).map fun z ↦ decide (z ∈ X) := by
  simp [oraclePrefix_def, memBool_eq_decide]

/-- Every set `X` extends its own length-`n` prefix `X.oraclePrefix n`. -/
theorem extendsOraclePrefix_oraclePrefix (X : Set ℕ) (n : ℕ) :
    ExtendsOraclePrefix (X.oraclePrefix n) X := by
  rw [extendsOraclePrefix_iff_memBool]; intro j _; simp

/-- Any binary prefix `σ` extended by `X` of length `≤ n` is a prefix of `X.oraclePrefix n`. -/
theorem ExtendsOraclePrefix.isPrefix_oraclePrefix {σ : List Bool} {X : Set ℕ} {n : ℕ}
    (hσ : ExtendsOraclePrefix σ X) (hlen : σ.length ≤ n) : σ <+: X.oraclePrefix n :=
  List.prefix_iff_eq_take.mpr <| List.ext_getElem (by simp [hlen]) fun j hj₁ _ ↦ by
    simp only [List.getElem_take, getElem_oraclePrefix]
    exact (extendsOraclePrefix_iff_memBool.mp hσ j hj₁).symm
end Set

namespace TauCeti.FriedbergJump

section Admissible

/-- A finite binary string `σ : List Bool` is **even-length `Z`-admissible** (`σ ∈ Adm(Z)`) if
`σ.length` is even and `σ[2 * j]` records `j ∈ Z` for every `j` with `2 * j < σ.length`. -/
def IsAdmissible (Z : Set ℕ) (σ : List Bool) : Prop :=
  Even σ.length ∧ ∀ j (hj : 2 * j < σ.length), (σ[2 * j] = true ↔ j ∈ Z)

/-- Definitional unfolding of `TauCeti.FriedbergJump.IsAdmissible`. -/
theorem isAdmissible_def (Z : Set ℕ) (σ : List Bool) :
    IsAdmissible Z σ = (Even σ.length ∧ ∀ j (hj : 2 * j < σ.length), (σ[2 * j] = true ↔ j ∈ Z)) :=
  (rfl)

/-- `σ` is `Z`-admissible iff `σ.length` is even and even coordinates agree with membership in `Z`.
-/
@[simp, grind =] theorem isAdmissible_iff {Z : Set ℕ} {σ : List Bool} :
    IsAdmissible Z σ ↔ Even σ.length ∧ ∀ j (hj : 2 * j < σ.length), (σ[2 * j] = true ↔ j ∈ Z) :=
  Iff.rfl

/-- `Z`-admissibility characterized via `Z.memBool` at even indices. -/
theorem isAdmissible_iff_memBool {Z : Set ℕ} {σ : List Bool} :
    IsAdmissible Z σ ↔ Even σ.length ∧ ∀ j (hj : 2 * j < σ.length), σ[2 * j] = Z.memBool j :=
  isAdmissible_iff.trans <| and_congr_right fun _ ↦ forall₂_congr fun j hj ↦ by
    cases hZ : Z.memBool j <;> cases σ[2 * j] <;>
      simp [Set.memBool_eq_false_iff.mp, Set.memBool_eq_true_iff.mp, hZ]

/-- `Z`-admissibility characterized via `decide (j ∈ Z)` at even indices. -/
theorem isAdmissible_iff_decide {Z : Set ℕ} [DecidablePred (· ∈ Z)] {σ : List Bool} :
    IsAdmissible Z σ ↔
      Even σ.length ∧ ∀ j (hj : 2 * j < σ.length), σ[2 * j] = decide (j ∈ Z) := by
  simp only [isAdmissible_iff_memBool, Set.memBool_eq_decide]

/-- Every `Z`-admissible string `σ` satisfies `2 * (σ.length / 2) = σ.length`. -/
theorem IsAdmissible.two_mul_div_two_length {Z : Set ℕ} {σ : List Bool} (h : IsAdmissible Z σ) :
    2 * (σ.length / 2) = σ.length := by obtain ⟨k, hk⟩ := h.1; omega

/-- The empty binary string `[]` is even-length `Z`-admissible. -/
theorem isAdmissible_nil (Z : Set ℕ) : IsAdmissible Z [] :=
  ⟨Even.zero, fun _ hj ↦ absurd hj (Nat.not_lt_zero _)⟩

/-- Appending `[b₀, b₁]` with `b₀ ↔ σ.length / 2 ∈ Z` preserves `Z`-admissibility. -/
theorem IsAdmissible.append_pair {Z : Set ℕ} {σ : List Bool} (hσ : IsAdmissible Z σ)
    {b₀ : Bool} (hb₀ : b₀ = true ↔ σ.length / 2 ∈ Z) (b₁ : Bool) :
    IsAdmissible Z (σ ++ [b₀, b₁]) := by
  have heven := hσ.two_mul_div_two_length
  refine ⟨⟨σ.length / 2 + 1, by simp; omega⟩, fun j hj ↦ ?_⟩
  simp only [List.length_append, List.length_cons, List.length_nil] at hj
  rcases lt_or_eq_of_le (show j ≤ σ.length / 2 by omega) with hlt | rfl
  · have hj' : 2 * j < σ.length := by omega
    rw [List.getElem_append_left hj']; exact hσ.2 j hj'
  · have hidx : 2 * (σ.length / 2) - σ.length = 0 := by omega
    rw [List.getElem_append_right (by omega)]; simpa only [hidx, List.getElem_cons_zero] using hb₀

/-- Appending `[Z.memBool (σ.length / 2), b]` preserves `Z`-admissibility. -/
theorem IsAdmissible.append_memBool_pair {Z : Set ℕ} {σ : List Bool} (hσ : IsAdmissible Z σ)
    (b : Bool) : IsAdmissible Z (σ ++ [Z.memBool (σ.length / 2), b]) :=
  hσ.append_pair Set.memBool_eq_true_iff b

/-- Appending `[decide (σ.length / 2 ∈ Z), b]` preserves `Z`-admissibility. -/
theorem IsAdmissible.append_decide_pair {Z : Set ℕ} [DecidablePred (· ∈ Z)] {σ : List Bool}
    (hσ : IsAdmissible Z σ) (b : Bool) : IsAdmissible Z (σ ++ [decide (σ.length / 2 ∈ Z), b]) :=
  hσ.append_pair decide_eq_true_iff b

/-- Even-length prefixes `X.oraclePrefix (2 * N)` are `Z`-admissible when `2 * j ∈ X ↔ j ∈ Z`. -/
theorem isAdmissible_oraclePrefix_two_mul {Z X : Set ℕ} (hXZ : ∀ j, 2 * j ∈ X ↔ j ∈ Z)
    (N : ℕ) : IsAdmissible Z (X.oraclePrefix (2 * N)) :=
  ⟨⟨N, by simp; omega⟩, fun j hj ↦ by rw [Set.getElem_oraclePrefix, Set.memBool_eq_true_iff, hXZ]⟩

/-- Mapping `List.range (2 * N)` by `decide (· ∈ X)` is `Z`-admissible when `2 * j ∈ X ↔ j ∈ Z`. -/
theorem isAdmissible_map_range_two_mul {Z X : Set ℕ} [DecidablePred (· ∈ X)]
    (hXZ : ∀ j, 2 * j ∈ X ↔ j ∈ Z) (N : ℕ) :
    IsAdmissible Z ((List.range (2 * N)).map fun z ↦ decide (z ∈ X)) := by
  rw [← X.oraclePrefix_eq_map_decide (2 * N)]; exact isAdmissible_oraclePrefix_two_mul hXZ N

/-- Non-vacuity witness: for every `Z : Set ℕ`, there exists a non-empty `Z`-admissible string. -/
theorem exists_ne_nil_isAdmissible (Z : Set ℕ) : ∃ σ : List Bool, σ ≠ [] ∧ IsAdmissible Z σ :=
  ⟨[Z.memBool 0, false], List.cons_ne_nil _ _, (isAdmissible_nil Z).append_memBool_pair false⟩

/-- Non-tautology witness: for every `Z : Set ℕ`, there exists a non-`Z`-admissible string. -/
theorem exists_not_isAdmissible (Z : Set ℕ) : ∃ σ : List Bool, ¬ IsAdmissible Z σ :=
  ⟨[false], fun h ↦ by obtain ⟨k, hk⟩ := h.1; simp at hk; omega⟩

/-- Total Boolean decision procedure for `IsAdmissible Z σ`. -/
noncomputable def decideAdmissible (Z : Set ℕ) (σ : List Bool) : Bool :=
  (σ.length % 2 == 0) &&
    ((List.range (σ.length / 2)).map fun j ↦ decide (σ[2 * j]? = some (Z.memBool j))).all id

/-- Definitional unfolding of `TauCeti.FriedbergJump.decideAdmissible`. -/
theorem decideAdmissible_def (Z : Set ℕ) (σ : List Bool) :
    decideAdmissible Z σ = ((σ.length % 2 == 0) && ((List.range (σ.length / 2)).map fun j ↦
      decide (σ[2 * j]? = some (Z.memBool j))).all id) := (rfl)

/-- `decideAdmissible Z σ` returns `true` if and only if `σ` is `Z`-admissible. -/
@[simp, grind =] theorem decideAdmissible_eq_true_iff {Z : Set ℕ} {σ : List Bool} :
    decideAdmissible Z σ = true ↔ IsAdmissible Z σ := by
  rw [decideAdmissible_def, Bool.and_eq_true, beq_iff_eq, ← Nat.even_iff, List.all_map,
    List.all_eq_true, isAdmissible_iff_memBool]
  refine and_congr_right fun ⟨k, hk⟩ ↦ ?_
  simp only [List.mem_range, Function.comp_apply, id_eq, decide_eq_true_eq]
  refine ⟨fun hall j hj ↦ ?_, fun hall j hjk ↦ ?_⟩
  · have hget := hall j (by omega); rwa [List.getElem?_eq_getElem hj, Option.some.injEq] at hget
  · have hj : 2 * j < σ.length := by omega
    rw [List.getElem?_eq_getElem hj, Option.some.injEq]; exact hall j hj

private theorem primrec_list_all_id : Primrec (fun l : List Bool ↦ l.all id) := by
  have hstep : Primrec₂ fun (_ : List Bool) (bs : Bool × Bool) ↦ bs.1 && bs.2 :=
    Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  refine (Primrec.list_foldr Primrec.id (Primrec.const true) hstep).of_eq fun l ↦ ?_
  dsimp only [id_eq]; induction l with | nil => rfl | cons b l ih => simp [List.all_cons, ← ih]

/-- Deciding `Z`-admissibility of finite binary strings is computable in `Z.oracle`. -/
theorem computableIn_decideAdmissible (Z : Set ℕ) :
    ComputableIn {Z.oracle} (decideAdmissible Z) := by
  have heven : ComputableIn {Z.oracle} (fun σ : List Bool ↦ σ.length % 2 == 0) :=
    (Primrec.beq.comp (Primrec.nat_mod.comp Primrec.list_length (Primrec.const 2))
      (Primrec.const 0)).computableIn
  have hentry : ComputableIn₂ {Z.oracle}
      (fun (σ : List Bool) (j : ℕ) ↦ decide (σ[2 * j]? = some (Z.memBool j))) :=
    ComputableIn.comp (f := fun b : Option Bool × Option Bool ↦ decide (b.1 = b.2))
      (Primrec.eq (α := Option Bool)).decide.computableIn <| ComputableIn.pair
        (Primrec.list_getElem?.comp Primrec.fst (Primrec.nat_double.comp Primrec.snd)).computableIn
        (Primrec.option_some.computableIn.comp (Z.computableIn_memBool.comp ComputableIn.snd))
  have hall : ComputableIn {Z.oracle} (fun σ : List Bool ↦
      ((List.range (σ.length / 2)).map fun j ↦ decide (σ[2 * j]? = some (Z.memBool j))).all id) :=
    ComputableIn.comp (f := fun l : List Bool ↦ l.all id) primrec_list_all_id.computableIn <|
      ComputableIn.comp hentry.list_range_map <| ComputableIn.pair ComputableIn.id
        (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)).computableIn
  exact (ComputableIn.comp (f := fun b : Bool × Bool ↦ b.1 && b.2)
    Primrec.and.computableIn (ComputableIn.pair heven hall)).of_eq fun _ ↦ rfl

end Admissible

section Construction

/-- A pair `(m, s)` **`Z`-admissibly forces** diagonal halting of index `e` above `σ` if
`σ ++ List.ofNatBool m` is `Z`-admissible and `s`-step bounded evaluation of `ofNat Code e` on `e`
against `(σ ++ List.ofNatBool m).map Bool.toNat` succeeds. -/
def Forces (Z : Set ℕ) (σ : List Bool) (e m s : ℕ) : Prop :=
  IsAdmissible Z (σ ++ List.ofNatBool m) ∧
    (Code.evaln (fun z ↦ ((σ ++ List.ofNatBool m).map Bool.toNat)[z]?) s
      (ofNat Code e) e).isSome = true

/-- Definitional unfolding of `TauCeti.FriedbergJump.Forces`. -/
theorem forces_def (Z : Set ℕ) (σ : List Bool) (e m s : ℕ) :
    Forces Z σ e m s = (IsAdmissible Z (σ ++ List.ofNatBool m) ∧
      (Code.evaln (fun z ↦ ((σ ++ List.ofNatBool m).map Bool.toNat)[z]?) s
        (ofNat Code e) e).isSome = true) := (rfl)

/-- Unfolding of `Forces Z σ e m s` into `Z`-admissibility and bounded halting of `ofNat Code e`.
-/
@[simp, grind =] theorem forces_iff {Z : Set ℕ} {σ : List Bool} {e m s : ℕ} :
    Forces Z σ e m s ↔ IsAdmissible Z (σ ++ List.ofNatBool m) ∧
      (Code.evaln (fun z ↦ ((σ ++ List.ofNatBool m).map Bool.toNat)[z]?) s
        (ofNat Code e) e).isSome = true := Iff.rfl

/-- Non-vacuity witness for `TauCeti.FriedbergJump.Forces`. -/
theorem exists_forces (Z : Set ℕ) : ∃ (σ : List Bool) (e m s : ℕ), Forces Z σ e m s :=
  ⟨[], encode Code.zero, 0, encode Code.zero + 1, by simp, by
    rw [ofNat_encode, Option.isSome_iff_exists]
    exact ⟨⟨0, 0⟩, Code.evaln_succ_zero_eq_some.mpr ⟨le_rfl, rfl⟩⟩⟩

/-- Non-tautology witness for `TauCeti.FriedbergJump.Forces`. -/
theorem exists_not_forces (Z : Set ℕ) : ∃ (σ : List Bool) (e m s : ℕ), ¬ Forces Z σ e m s :=
  ⟨[], 0, 0, 0, by simp [forces_iff]⟩

/-- Existence of a Cantor-paired forcing witness `p` is equivalent to existence of a pair `(m, s)`.
-/
theorem exists_forces_unpair_iff {Z : Set ℕ} {σ : List Bool} {e : ℕ} :
    (∃ p : ℕ, Forces Z σ e p.unpair.1 p.unpair.2) ↔ ∃ m s : ℕ, Forces Z σ e m s :=
  ⟨fun ⟨p, hp⟩ ↦ ⟨p.unpair.1, p.unpair.2, hp⟩,
    fun ⟨m, s, hms⟩ ↦ ⟨Nat.pair m s, by simpa using hms⟩⟩

/-- Boolean test for `Forces Z q.1.1 q.1.2 q.2.unpair.1 q.2.unpair.2`. -/
noncomputable def forcesBool (Z : Set ℕ) (q : (List Bool × ℕ) × ℕ) : Bool :=
  let ext := q.1.1 ++ List.ofNatBool q.2.unpair.1
  decideAdmissible Z ext &&
    (Code.evaln (fun z ↦ (ext.map Bool.toNat)[z]?) q.2.unpair.2 (ofNat Code q.1.2) q.1.2).isSome

/-- Definitional unfolding of `TauCeti.FriedbergJump.forcesBool`. -/
theorem forcesBool_def (Z : Set ℕ) (q : (List Bool × ℕ) × ℕ) :
    forcesBool Z q = (let ext := q.1.1 ++ List.ofNatBool q.2.unpair.1
      decideAdmissible Z ext && (Code.evaln (fun z ↦ (ext.map Bool.toNat)[z]?) q.2.unpair.2
        (ofNat Code q.1.2) q.1.2).isSome) := (rfl)

/-- `forcesBool Z q` returns `true` if and only if `Forces Z q.1.1 q.1.2 q.2.unpair.1 q.2.unpair.2`.
-/
@[simp, grind =] theorem forcesBool_eq_true_iff {Z : Set ℕ} {q : (List Bool × ℕ) × ℕ} :
    forcesBool Z q = true ↔ Forces Z q.1.1 q.1.2 q.2.unpair.1 q.2.unpair.2 := by
  simp [forcesBool_def, forces_iff]

/-- `forcesBool Z q` returns `false` if and only if `Forces` fails at `q`. -/
@[simp, grind =] theorem forcesBool_eq_false_iff {Z : Set ℕ} {q : (List Bool × ℕ) × ℕ} :
    forcesBool Z q = false ↔ ¬ Forces Z q.1.1 q.1.2 q.2.unpair.1 q.2.unpair.2 := by
  rw [← Bool.not_eq_true, forcesBool_eq_true_iff]

private theorem primrec_forcesExt :
    Primrec (fun q : (List Bool × ℕ) × ℕ ↦ q.1.1 ++ List.ofNatBool q.2.unpair.1) :=
  Primrec.list_append.comp (Primrec.fst.comp Primrec.fst)
    (Primrec.list_ofNatBool.comp (Primrec.fst.comp (Primrec.unpair.comp Primrec.snd)))

private theorem primrec_forcesHalt :
    Primrec (fun q : (List Bool × ℕ) × ℕ ↦
      (Code.evaln (fun z ↦ ((q.1.1 ++ List.ofNatBool q.2.unpair.1).map Bool.toNat)[z]?)
        q.2.unpair.2 (ofNat Code q.1.2) q.1.2).isSome) := by
  have he : Primrec (fun q : (List Bool × ℕ) × ℕ ↦ q.1.2) := Primrec.snd.comp Primrec.fst
  have hmap : Primrec (fun l : List Bool ↦ l.map Bool.toNat) := Primrec.list_map Primrec.id <|
    (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0)).of_eq fun p ↦ by
      cases p.2 <;> rfl
  have hargs := Primrec.pair (hmap.comp primrec_forcesExt)
    (Primrec.pair (Primrec.snd.comp (Primrec.unpair.comp Primrec.snd))
      (Primrec.pair ((Primrec.ofNat Code).comp he) he))
  exact Primrec.option_isSome.comp (Primrec.comp (f := fun p : List ℕ × ℕ × Code × ℕ ↦
    Code.evaln (fun z ↦ p.1[z]?) p.2.1 p.2.2.1 p.2.2.2) Code.primrec_evaln_list hargs)

/-- The bounded forcing test `forcesBool Z` is computable in `Z.oracle`. -/
theorem computableIn_forcesBool (Z : Set ℕ) : ComputableIn {Z.oracle} (forcesBool Z) := by
  have hadm := ComputableIn.comp (computableIn_decideAdmissible Z) primrec_forcesExt.computableIn
  exact (ComputableIn.comp (f := fun b : Bool × Bool ↦ b.1 && b.2) Primrec.and.computableIn
    (ComputableIn.pair hadm (primrec_forcesHalt.computableIn (O := {Z.oracle})))).of_eq fun _ ↦ rfl

/-- The **Friedberg forcing extension** `σ̃_e` above `σ` at index `e`: appends `List.ofNatBool m₀`
from the least Cantor pair `p = ⟨m₀, s₀⟩` satisfying `Forces Z σ e m₀ s₀` when one exists, and
leaves `σ` unchanged otherwise. -/
noncomputable def forceExt (Z : Set ℕ) (σ : List Bool) (e : ℕ) : List Bool := by
  classical
  exact if h : ∃ p : ℕ, forcesBool Z ((σ, e), p) = true then
    σ ++ List.ofNatBool (Nat.find h).unpair.1
  else σ

/-- Definitional unfolding of `TauCeti.FriedbergJump.forceExt`. -/
theorem forceExt_def (Z : Set ℕ) (σ : List Bool) (e : ℕ) :
    forceExt Z σ e = by
      classical
      exact if h : ∃ p : ℕ, forcesBool Z ((σ, e), p) = true then
        σ ++ List.ofNatBool (Nat.find h).unpair.1
      else σ := (rfl)

/-- When a forcing witness exists above `σ` for `e`, `forceExt` appends the least witness string. -/
theorem forceExt_eq_of_exists {Z : Set ℕ} {σ : List Bool} {e : ℕ}
    (h : ∃ p : ℕ, forcesBool Z ((σ, e), p) = true) :
    forceExt Z σ e = σ ++ List.ofNatBool (Nat.find h).unpair.1 := by
  classical
  exact dite_eq_iff.mpr (Or.inl ⟨h, rfl⟩)

/-- When no forcing witness exists above `σ` for `e`, `forceExt Z σ e` equals `σ`. -/
theorem forceExt_eq_self_of_not_exists {Z : Set ℕ} {σ : List Bool} {e : ℕ}
    (h : ¬ ∃ p : ℕ, forcesBool Z ((σ, e), p) = true) : forceExt Z σ e = σ := by
  classical
  exact dite_eq_iff.mpr (Or.inr ⟨h, rfl⟩)

/-- Every binary string `σ` is a prefix of its forcing extension `forceExt Z σ e`. -/
theorem prefix_forceExt (Z : Set ℕ) (σ : List Bool) (e : ℕ) : σ <+: forceExt Z σ e := by
  by_cases h : ∃ p : ℕ, forcesBool Z ((σ, e), p) = true
  · rw [forceExt_eq_of_exists h]; exact List.prefix_append _ _
  · rw [forceExt_eq_self_of_not_exists h]

/-- The forcing extension `forceExt Z σ e` preserves even-length `Z`-admissibility. -/
theorem IsAdmissible.forceExt {Z : Set ℕ} {σ : List Bool} (hσ : IsAdmissible Z σ) (e : ℕ) :
    IsAdmissible Z (forceExt Z σ e) := by
  by_cases h : ∃ p : ℕ, forcesBool Z ((σ, e), p) = true
  · rw [forceExt_eq_of_exists h]; exact (forcesBool_eq_true_iff.mp (Nat.find_spec h)).1
  · rw [forceExt_eq_self_of_not_exists h]; exact hσ

/-- If some `(m, s)` forces `e` above `σ`, bounded evaluation halts on `forceExt Z σ e`. -/
theorem exists_evaln_forceExt_of_forces {Z : Set ℕ} {σ : List Bool} {e m s : ℕ}
    (hf : Forces Z σ e m s) : ∃ (s₀ : ℕ) (d : Code.Halt),
      Code.evaln (fun z ↦ ((forceExt Z σ e).map Bool.toNat)[z]?) s₀ (ofNat Code e) e = some d := by
  obtain ⟨p, hp⟩ := exists_forces_unpair_iff.mpr ⟨m, s, hf⟩
  have hex : ∃ p : ℕ, forcesBool Z ((σ, e), p) = true := ⟨p, forcesBool_eq_true_iff.mpr hp⟩
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (forcesBool_eq_true_iff.mp (Nat.find_spec hex)).2
  exact ⟨(Nat.find hex).unpair.2, d, by rw [forceExt_eq_of_exists hex]; exact hd⟩

/-- The **Friedberg stage sequence** `(σ_e)_{e ∈ ℕ}` relative to base set `Z` and coding target
`C`: starts at `[]` and at step `e` extends `σ̃_e = forceExt Z σ_e e` by the two parity bits
`[Z.memBool (|σ̃_e| / 2), C.memBool e]`. -/
noncomputable def stage (Z C : Set ℕ) : ℕ → List Bool
  | 0 => []
  | e + 1 =>
    let σ' := forceExt Z (stage Z C e) e
    σ' ++ [Z.memBool (σ'.length / 2), C.memBool e]

/-- Stage `0` of the Friedberg construction is the empty binary string `[]`. -/
@[simp, grind =] theorem stage_zero (Z C : Set ℕ) : stage Z C 0 = [] := (rfl)

/-- Successor step of the Friedberg stage sequence `stage Z C`. -/
@[simp, grind =] theorem stage_succ (Z C : Set ℕ) (e : ℕ) :
    stage Z C (e + 1) = forceExt Z (stage Z C e) e ++
      [Z.memBool ((forceExt Z (stage Z C e) e).length / 2), C.memBool e] := (rfl)

/-- Primitive-recursion characterization of `TauCeti.FriedbergJump.stage`. -/
theorem stage_def (Z C : Set ℕ) : stage Z C = Nat.rec [] (fun e σ ↦
    forceExt Z σ e ++ [Z.memBool ((forceExt Z σ e).length / 2), C.memBool e]) := by
  funext e; induction e with | zero => rfl | succ e ih => rw [stage_succ, ih]

/-- Every stage `stage Z C e` is even-length `Z`-admissible. -/
theorem isAdmissible_stage (Z C : Set ℕ) (e : ℕ) : IsAdmissible Z (stage Z C e) := by
  induction e with
  | zero => exact isAdmissible_nil Z
  | succ e ih => exact (ih.forceExt e).append_memBool_pair (C.memBool e)

/-- Stage `e` has length at least `2 * e`. -/
theorem two_mul_le_length_stage (Z C : Set ℕ) (e : ℕ) : 2 * e ≤ (stage Z C e).length := by
  induction e with
  | zero => simp
  | succ e ih =>
    simp only [stage_succ, List.length_append, List.length_cons, List.length_nil]
    have := (prefix_forceExt Z (stage Z C e) e).length_le; omega

/-- The stage sequence `stage Z C` is prefix-monotone: `a ≤ b → stage Z C a <+: stage Z C b`. -/
theorem stage_prefix_of_le (Z C : Set ℕ) {a b : ℕ} (hab : a ≤ b) :
    stage Z C a <+: stage Z C b := by
  induction b, hab using Nat.le_induction with
  | base => exact List.prefix_rfl
  | succ k _ ih =>
    exact ih.trans ((prefix_forceExt Z (stage Z C k) k).trans (List.prefix_append _ _))

/-- The odd coding coordinate of `stage Z C (e + 1)` records `C.memBool e`. -/
theorem getElem?_stage_succ_odd (Z C : Set ℕ) (e : ℕ) :
    (stage Z C (e + 1))[2 * ((forceExt Z (stage Z C e) e).length / 2) + 1]? =
      some (C.memBool e) := by
  have heven := ((isAdmissible_stage Z C e).forceExt e).two_mul_div_two_length
  rw [stage_succ, heven, List.getElem?_append_right (by omega)]; simp

/-- The **Friedberg limit set** `A_F(Z, C)` determined by the stage prefixes `stage Z C`. -/
def limitSet (Z C : Set ℕ) : Set ℕ := {x : ℕ | (stage Z C (x + 1))[x]? = some true}

/-- Definitional unfolding of `TauCeti.FriedbergJump.limitSet`. -/
theorem limitSet_def (Z C : Set ℕ) :
    limitSet Z C = {x : ℕ | (stage Z C (x + 1))[x]? = some true} := (rfl)

/-- Membership of `x` in `limitSet Z C` is decided by `(stage Z C (x + 1))[x]? = some true`. -/
theorem mem_limitSet_iff {Z C : Set ℕ} {x : ℕ} :
    x ∈ limitSet Z C ↔ (stage Z C (x + 1))[x]? = some true := Iff.rfl

/-- The Friedberg limit set `limitSet Z C` extends `stage Z C e` for every `e : ℕ`. -/
theorem extendsOraclePrefix_stage_limitSet (Z C : Set ℕ) (e : ℕ) :
    Set.ExtendsOraclePrefix (stage Z C e) (limitSet Z C) := by
  intro x hx; rw [mem_limitSet_iff]
  have hx1 : x < (stage Z C (x + 1)).length := by
    have := two_mul_le_length_stage Z C (x + 1); omega
  rw [List.getElem?_eq_getElem hx1, Option.some.injEq]
  rcases le_total e (x + 1) with hle | hge
  · rw [(stage_prefix_of_le Z C hle).getElem hx]
  · rw [(stage_prefix_of_le Z C hge).getElem hx1]

/-- The Friedberg limit set `limitSet Z C` extends `forceExt Z (stage Z C e) e` for every `e`. -/
theorem extendsOraclePrefix_forceExt_stage_limitSet (Z C : Set ℕ) (e : ℕ) :
    Set.ExtendsOraclePrefix (forceExt Z (stage Z C e) e) (limitSet Z C) :=
  (extendsOraclePrefix_stage_limitSet Z C (e + 1)).of_isPrefix (List.prefix_append _ _)

/-- Even coordinates of `limitSet Z C` code membership in the base set `Z`. -/
@[simp, grind =] theorem two_mul_mem_limitSet_iff (Z C : Set ℕ) (j : ℕ) :
    2 * j ∈ limitSet Z C ↔ j ∈ Z := by
  have hj : 2 * j < (stage Z C (j + 1)).length := by
    have := two_mul_le_length_stage Z C (j + 1); omega
  exact (extendsOraclePrefix_stage_limitSet Z C (j + 1) (2 * j) hj).trans
    ((isAdmissible_stage Z C (j + 1)).2 j hj)

/-- The odd coding coordinate of `limitSet Z C` at stage `e` records membership `e ∈ C`. -/
@[simp, grind =] theorem odd_coding_mem_limitSet_iff (Z C : Set ℕ) (e : ℕ) :
    2 * ((forceExt Z (stage Z C e) e).length / 2) + 1 ∈ limitSet Z C ↔ e ∈ C := by
  set idx := 2 * ((forceExt Z (stage Z C e) e).length / 2) + 1
  have heven := ((isAdmissible_stage Z C e).forceExt e).two_mul_div_two_length
  have hidx : idx < (stage Z C (e + 1)).length := by
    simp only [idx, stage_succ, List.length_append, List.length_cons, List.length_nil]; omega
  have hget := getElem?_stage_succ_odd Z C e
  rw [List.getElem?_eq_getElem hidx, Option.some.injEq] at hget
  rw [extendsOraclePrefix_stage_limitSet Z C (e + 1) idx hidx, hget, Set.memBool_eq_true_iff]

/-- Boolean form of `odd_coding_mem_limitSet_iff` relating `memBool` of `limitSet Z C` and `C`. -/
@[simp, grind =] theorem memBool_odd_coding_limitSet (Z C : Set ℕ) (e : ℕ) :
    (limitSet Z C).memBool (2 * ((forceExt Z (stage Z C e) e).length / 2) + 1) = C.memBool e := by
  cases hC : C.memBool e
  · exact Set.memBool_eq_false_iff.mpr
      (mt (odd_coding_mem_limitSet_iff Z C e).mp (Set.memBool_eq_false_iff.mp hC))
  · exact Set.memBool_eq_true_iff.mpr
      ((odd_coding_mem_limitSet_iff Z C e).mpr (Set.memBool_eq_true_iff.mp hC))

/-- Recursive transition for `stage Z C (e + 1)` reading the odd coding bit from `limitSet Z C`. -/
theorem stage_succ_eq_of_limitSet (Z C : Set ℕ) (e : ℕ) :
    stage Z C (e + 1) = forceExt Z (stage Z C e) e ++
      [Z.memBool ((forceExt Z (stage Z C e) e).length / 2),
        (limitSet Z C).memBool (2 * ((forceExt Z (stage Z C e) e).length / 2) + 1)] := by
  rw [stage_succ, memBool_odd_coding_limitSet]

end Construction

section Inversion

private def oddHalfLen (l : List Bool) : ℕ := 2 * (l.length / 2) + 1

private theorem primrec_oddHalfLen : Primrec oddHalfLen :=
  Primrec.comp (f := fun n : ℕ ↦ 2 * n + 1) Primrec.nat_double_succ
    (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2))

/-- Existence of a `Z`-admissible forcing pair for `(σ, e)` reduces one-one to `Z.jump`. -/
theorem oneOneReducible_exists_forces_jump (Z : Set ℕ) :
    OneOneReducible
      (fun q : List Bool × ℕ ↦ ∃ p : ℕ, Forces Z q.1 q.2 p.unpair.1 p.unpair.2) (· ∈ Z.jump) :=
  (TauCeti.ArithmeticalHierarchy.isSigma_one_iff.mpr ⟨forcesBool Z, computableIn_forcesBool Z,
    fun q ↦ exists_congr fun p ↦ (forcesBool_eq_true_iff (Z := Z) (q := (q, p))).symm⟩
      ).oneOneReducible_jump

/-- Computing the forcing extension `(σ, e) ↦ forceExt Z σ e` is computable in `Z.jump.oracle`. -/
theorem computableIn_forceExt (Z : Set ℕ) :
    ComputableIn {Z.jump.oracle} (fun q : List Bool × ℕ ↦ forceExt Z q.1 q.2) := by
  let decArg : ℕ → List Bool × ℕ := fun a ↦ (decode (α := List Bool × ℕ) a).getD ([], 0)
  have hdec : Primrec decArg := Primrec.option_getD.comp Primrec.decode (Primrec.const ([], 0))
  obtain ⟨r, hr, _, hr_iff⟩ := oneOneReducible_exists_forces_jump Z
  let guardFn : ℕ → Bool := fun a ↦ Z.jump.memBool (r (decArg a))
  have hguard : ComputableIn {Z.jump.oracle} guardFn :=
    ComputableIn.comp Z.jump.computableIn_memBool
      (ComputableIn.comp hr.computableIn hdec.computableIn)
  let mat : ℕ → ℕ → ℕ := fun a p ↦ cond (forcesBool Z (decArg a, p)) 0 1
  have hmatZ : ComputableIn₂ {Z.oracle} mat :=
    ComputableIn.comp (f := fun b : Bool ↦ cond b 0 1)
      (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)).computableIn
      (ComputableIn.comp (computableIn_forcesBool Z)
        (ComputableIn.pair (ComputableIn.comp hdec.computableIn ComputableIn.fst) ComputableIn.snd))
  have hsearch : Nat.RecursiveIn {Z.jump.oracle}
      (fun a ↦ Nat.rfind fun p ↦ Part.some (forcesBool Z (decArg a, p))) :=
    (ComputableIn₂.iff_nat.mp (ComputableIn.mono_oracle Z.turingReducible_jump hmatZ)).rfind.of_eq
      fun a ↦ by
        congr 1; funext p; simp only [Nat.unpair_pair, Part.map_eq_map, Part.map_some, mat]
        cases forcesBool Z (decArg a, p) <;> rfl
  have hbuild : Nat.Primrec (fun w : ℕ ↦
      encode ((decArg w.unpair.1).1 ++ List.ofNatBool w.unpair.2.unpair.1)) :=
    Primrec.nat_iff.mp <| Primrec.encode.comp <| Primrec.list_append.comp
      (Primrec.fst.comp (hdec.comp (Primrec.fst.comp Primrec.unpair)))
      (Primrec.list_ofNatBool.comp
        (Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))))
  have htrue : Nat.RecursiveIn {Z.jump.oracle} (fun a ↦
      (Nat.rfind fun p ↦ Part.some (forcesBool Z (decArg a, p))).map fun p ↦
        encode ((decArg a).1 ++ List.ofNatBool p.unpair.1)) :=
    ((Nat.Primrec.id.recursiveIn.pair hsearch).map_primrec hbuild).of_eq fun a ↦ by
      simp [Seq.seq, Part.map_map, Function.comp_def]
  have hfalse : Nat.RecursiveIn {Z.jump.oracle} (fun a ↦ Part.some (encode (decArg a).1)) :=
    (Primrec.nat_iff.mp (Primrec.encode.comp (Primrec.fst.comp hdec))).recursiveIn
  let codeFn : ℕ → ℕ := fun a ↦ encode (forceExt Z (decArg a).1 (decArg a).2)
  have hcode : ComputableIn {Z.jump.oracle} codeFn := by
    refine RecursiveIn.iff_nat.mpr ((Nat.RecursiveIn.cond hguard htrue hfalse).of_eq fun a ↦ ?_)
    have hiff : (∃ p : ℕ, forcesBool Z (decArg a, p) = true) ↔ r (decArg a) ∈ Z.jump :=
      (exists_congr fun _ ↦ forcesBool_eq_true_iff).trans (hr_iff (decArg a))
    by_cases hex : ∃ p : ℕ, forcesBool Z (decArg a, p) = true
    · have hmem : Nat.find hex ∈ (Nat.rfind fun p ↦ Part.some (forcesBool Z (decArg a, p))) :=
        Nat.mem_rfind.mpr ⟨Part.mem_some_iff.mpr (Nat.find_spec hex).symm,
          fun {_} hm ↦ Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min hex hm)).symm⟩
      have hg : guardFn a = true := Set.memBool_eq_true_iff.mpr (hiff.mp hex)
      rw [hg, Bool.cond_true, Part.eq_some_iff.mpr hmem, Part.map_some]
      exact congrArg (Part.some ∘ encode) (forceExt_eq_of_exists hex).symm
    · have hg : guardFn a = false := Set.memBool_eq_false_iff.mpr (mt hiff.mpr hex)
      rw [hg, Bool.cond_false]
      exact congrArg (Part.some ∘ encode) (forceExt_eq_self_of_not_exists hex).symm
  refine (ComputableIn.comp Primrec.list_ofNatBool.computableIn
    (ComputableIn.comp hcode Primrec.encode.computableIn)).of_eq fun q ↦ ?_
  have hq : decArg (encode q) = q := by
    change (decode (α := List Bool × ℕ) (encode q)).getD ([], 0) = q; rw [Encodable.encodek]; rfl
  exact congrArg Part.some (by dsimp only [codeFn]; rw [hq, List.ofNatBool_encode])

/-- `Z` reduces one-one to `limitSet Z C` via the doubling map `j ↦ 2 * j`. -/
theorem oneOneReducible_limitSet (Z C : Set ℕ) : OneOneReducible (· ∈ Z) (· ∈ limitSet Z C) :=
  ⟨fun j ↦ 2 * j, Primrec.nat_double.to_comp, fun _ _ h ↦ by dsimp at h; omega,
    fun j ↦ (two_mul_mem_limitSet_iff Z C j).symm⟩

/-- Every base set `Z` is Turing reducible to `limitSet Z C`. -/
theorem turingReducible_limitSet (Z C : Set ℕ) : Z.oracle ≤ᵀ (limitSet Z C).oracle :=
  (oneOneReducible_limitSet Z C).to_many_one.turingReducible_oracle

/-- The Turing degree of `Z` lies at or below the Turing degree of `limitSet Z C`. -/
theorem ofSet_le_ofSet_limitSet (Z C : Set ℕ) :
    TuringDegree.ofSet Z ≤ TuringDegree.ofSet (limitSet Z C) :=
  TuringDegree.ofSet_le_ofSet_iff.mpr (turingReducible_limitSet Z C)

/-- Exact characterization of diagonal halting in `limitSet Z C`: `e ∈ (limitSet Z C).jump` holds
if and only if some pair `(m, s)` `Z`-admissibly forces `e` above `stage Z C e`. -/
theorem mem_jump_limitSet_iff (Z C : Set ℕ) (e : ℕ) :
    e ∈ (limitSet Z C).jump ↔ ∃ m s : ℕ, Forces Z (stage Z C e) e m s := by
  rw [Set.mem_jump, Part.dom_iff_mem]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨m, s, hf⟩ ↦ ?_⟩
  · let O : ℕ → ℕ := (limitSet Z C).indicator (1 : ℕ → ℕ)
    have hA : (limitSet Z C).oracle = (O : ℕ →. ℕ) := funext (limitSet Z C).oracle_apply
    rw [hA, Code.mem_eval_iff_exists_evaln_range_map] at hy
    obtain ⟨k, d, hd, -⟩ := hy; rw [Code.evaln_range_map] at hd
    let N : ℕ := max k (stage Z C e).length
    have hdN : Code.evaln (fun z ↦ (((limitSet Z C).oraclePrefix (2 * N)).map Bool.toNat)[z]?)
        (2 * N) (ofNat Code e) e = some d := by
      rw [Set.map_toNat_oraclePrefix]
      change Code.evaln (fun z ↦ ((List.range (2 * N)).map O)[z]?) (2 * N) (ofNat Code e) e = _
      rw [Code.evaln_range_map]; exact Code.evaln_mono (by omega) hd
    obtain ⟨τ, hτ⟩ := (extendsOraclePrefix_stage_limitSet Z C e).isPrefix_oraclePrefix
      (n := 2 * N) (by omega)
    exact ⟨encode τ, 2 * N, by
      rw [List.ofNatBool_encode, hτ]
      exact isAdmissible_oraclePrefix_two_mul (two_mul_mem_limitSet_iff Z C) N,
      by rw [List.ofNatBool_encode, hτ, Option.isSome_iff_exists]; exact ⟨d, hdN⟩⟩
  · obtain ⟨s₀, d, hd⟩ := exists_evaln_forceExt_of_forces hf
    exact ⟨d.output, Code.evaln_sound hd fun _ _ _ hy ↦
      (extendsOraclePrefix_forceExt_stage_limitSet Z C e).mem_oracle_of_getElem?_map hy⟩

/-- The parity join `(limitSet Z C).turingJoin Z.jump` is Turing reducible to `(limitSet Z
C).jump`. -/
theorem turingReducible_turingJoin_jump_limitSet (Z C : Set ℕ) :
    ((limitSet Z C).turingJoin Z.jump).oracle ≤ᵀ (limitSet Z C).jump.oracle :=
  Set.oracle_turingJoin_turingReducible_iff.mpr ⟨(limitSet Z C).turingReducible_jump,
    Set.turingReducible_jump_jump (turingReducible_limitSet Z C)⟩

private theorem computableIn_twoBitRec {O : Set (ℕ →. ℕ)}
    {F : List Bool → ℕ → List Bool} (hF : ComputableIn O (fun q : List Bool × ℕ ↦ F q.1 q.2))
    {g₀ : ℕ → Bool} {g₁ : ℕ × List Bool → Bool} (hg₀ : ComputableIn O g₀) (hg₁ : ComputableIn O g₁)
    {S : ℕ → List Bool} (h0 : S 0 = [])
    (hsucc : ∀ e, S (e + 1) = F (S e) e ++ [g₀ ((F (S e) e).length / 2), g₁ (e, S e)]) :
    ComputableIn O S := by
  have hforce : ComputableIn O (fun p : ℕ × List Bool ↦ F p.2 p.1) :=
    ComputableIn.comp hF (ComputableIn.pair ComputableIn.snd ComputableIn.fst)
  have hb₀ : ComputableIn O (fun p : ℕ × List Bool ↦ g₀ ((F p.2 p.1).length / 2)) :=
    ComputableIn.comp hg₀ (ComputableIn.comp
      (Primrec.nat_div.comp Primrec.list_length (Primrec.const 2)).computableIn hforce)
  have hp₁ : ComputableIn O (fun q : ℕ × (ℕ × List Bool) ↦ F q.2.2 q.2.1 ++
      [g₀ ((F q.2.2 q.2.1).length / 2)]) :=
    ComputableIn.comp (f := fun r : List Bool × Bool ↦ r.1 ++ [r.2])
      Primrec.list_concat.computableIn
      (ComputableIn.pair (ComputableIn.comp hforce ComputableIn.snd)
        (ComputableIn.comp hb₀ ComputableIn.snd))
  have hstep : ComputableIn₂ O (fun (_ : ℕ) (p : ℕ × List Bool) ↦
      F p.2 p.1 ++ [g₀ ((F p.2 p.1).length / 2), g₁ p]) :=
    RecursiveIn.of_eq (ComputableIn.comp (f := fun r : List Bool × Bool ↦ r.1 ++ [r.2])
      Primrec.list_concat.computableIn
      (ComputableIn.pair hp₁ (ComputableIn.comp hg₁ ComputableIn.snd)))
      fun _ ↦ by simp [List.append_assoc]
  refine (ComputableIn.nat_rec ComputableIn.id (ComputableIn.const []) hstep).of_eq fun e ↦
    congrArg Part.some ?_
  dsimp only [id_eq]
  induction e with
  | zero => exact h0.symm
  | succ e ih => change F (Nat.rec [] _ e) e ++ _ = S (e + 1); rw [ih, hsucc]

private theorem computableIn_stage_of_oracle {Z J A : Set ℕ}
    (hAJ : A.oracle ≤ᵀ J.oracle) (hZJ' : Z.jump.oracle ≤ᵀ J.oracle)
    {F : List Bool → ℕ → List Bool}
    (hF : ComputableIn {Z.jump.oracle} (fun q : List Bool × ℕ ↦ F q.1 q.2))
    {S : ℕ → List Bool} (h0 : S 0 = [])
    (hsucc : ∀ e, S (e + 1) = F (S e) e ++
      [Z.memBool ((F (S e) e).length / 2), A.memBool (oddHalfLen (F (S e) e))]) :
    ComputableIn {J.oracle} S := by
  have hFJ := ComputableIn.mono_oracle hZJ' hF
  have hodd : ComputableIn {J.oracle} (fun p : ℕ × List Bool ↦ oddHalfLen (F p.2 p.1)) :=
    ComputableIn.comp primrec_oddHalfLen.computableIn
      (ComputableIn.comp hFJ (ComputableIn.pair ComputableIn.snd ComputableIn.fst))
  exact computableIn_twoBitRec hFJ
    (ComputableIn.mono_oracle (Z.turingReducible_jump.trans hZJ') Z.computableIn_memBool)
    (ComputableIn.comp (ComputableIn.mono_oracle hAJ A.computableIn_memBool) hodd) h0 hsucc

/-- The Friedberg stage sequence `stage Z C` is computable in `((limitSet Z C).turingJoin
Z.jump)`. -/
theorem computableIn_stage_of_turingJoin (Z C : Set ℕ) :
    ComputableIn {((limitSet Z C).turingJoin Z.jump).oracle} (stage Z C) :=
  computableIn_stage_of_oracle
    (Set.oracle_turingReducible_turingJoin_left (limitSet Z C) Z.jump)
    (Set.oracle_turingReducible_turingJoin_right (limitSet Z C) Z.jump)
    (computableIn_forceExt Z) (stage_zero Z C) (stage_succ_eq_of_limitSet Z C)

private theorem turingReducible_of_computableIn_mem {X T : Set ℕ} {O : ℕ →. ℕ}
    (hX : X.oracle ≤ᵀ O) {idx : ℕ → ℕ} (hidx : ComputableIn {O} idx)
    (hiff : ∀ e, e ∈ T ↔ idx e ∈ X) : T.oracle ≤ᵀ O := by
  rw [T.turingReducible_iff_computableIn_indicator]
  refine (ComputableIn.comp ((X.turingReducible_iff_computableIn_indicator O).mp hX)
    hidx).of_eq fun e ↦ congrArg Part.some ?_
  dsimp only; rw [← X.toNat_memBool, ← T.toNat_memBool]
  by_cases he : e ∈ T
  · rw [Set.memBool_eq_true_iff.mpr ((hiff e).mp he), Set.memBool_eq_true_iff.mpr he]
  · rw [Set.memBool_eq_false_iff.mpr (mt (hiff e).mpr he), Set.memBool_eq_false_iff.mpr he]

private theorem turingReducible_of_oddHalfLen {Z C J A : Set ℕ}
    (hAJ : A.oracle ≤ᵀ J.oracle) (hZJ' : Z.jump.oracle ≤ᵀ J.oracle)
    {F : List Bool → ℕ → List Bool}
    (hF : ComputableIn {Z.jump.oracle} (fun q : List Bool × ℕ ↦ F q.1 q.2))
    {S : ℕ → List Bool} (hS : ComputableIn {J.oracle} S)
    (hiff : ∀ e, e ∈ C ↔ oddHalfLen (F (S e) e) ∈ A) : C.oracle ≤ᵀ J.oracle :=
  turingReducible_of_computableIn_mem hAJ
    (ComputableIn.comp primrec_oddHalfLen.computableIn <|
      ComputableIn.comp (ComputableIn.mono_oracle hZJ' hF) (ComputableIn.pair hS ComputableIn.id))
    hiff

/-- The target set `C` is Turing reducible to `(limitSet Z C).turingJoin Z.jump`. -/
theorem turingReducible_limitSet_turingJoin (Z C : Set ℕ) :
    C.oracle ≤ᵀ ((limitSet Z C).turingJoin Z.jump).oracle :=
  turingReducible_of_oddHalfLen
    (Set.oracle_turingReducible_turingJoin_left (limitSet Z C) Z.jump)
    (Set.oracle_turingReducible_turingJoin_right (limitSet Z C) Z.jump)
    (computableIn_forceExt Z) (computableIn_stage_of_turingJoin Z C)
    fun e ↦ (odd_coding_mem_limitSet_iff Z C e).symm

/-- When `Z.jump ≤ᵀ C`, the Friedberg stage sequence `stage Z C` is computable in `C.oracle`. -/
theorem computableIn_stage_of_turingReducible {Z C : Set ℕ}
    (hZC : Z.jump.oracle ≤ᵀ C.oracle) : ComputableIn {C.oracle} (stage Z C) :=
  computableIn_twoBitRec (ComputableIn.mono_oracle hZC (computableIn_forceExt Z))
    (ComputableIn.mono_oracle (Z.turingReducible_jump.trans hZC) Z.computableIn_memBool)
    (ComputableIn.comp C.computableIn_memBool ComputableIn.fst) (stage_zero Z C) (stage_succ Z C)

/-- When `Z.jump ≤ᵀ C`, the jump `(limitSet Z C).jump` is Turing reducible to `C`. -/
theorem turingReducible_jump_limitSet {Z C : Set ℕ} (hZC : Z.jump.oracle ≤ᵀ C.oracle) :
    (limitSet Z C).jump.oracle ≤ᵀ C.oracle := by
  obtain ⟨r, hr, _, hr_iff⟩ := oneOneReducible_exists_forces_jump Z
  exact turingReducible_of_computableIn_mem hZC
    (ComputableIn.comp hr.computableIn
      (ComputableIn.pair (computableIn_stage_of_turingReducible hZC) ComputableIn.id))
    fun e ↦ (mem_jump_limitSet_iff Z C e).trans
      (exists_forces_unpair_iff.symm.trans (hr_iff (stage Z C e, e)))

/-- **Relativized Friedberg Jump Inversion (join equivalence)**: if `Z.jump.oracle ≤ᵀ C.oracle`,
then `(limitSet Z C).jump.oracle ≡ᵀ ((limitSet Z C).turingJoin Z.jump).oracle`. -/
theorem turingEquivalent_jump_limitSet_turingJoin {Z C : Set ℕ} (hZC : Z.jump.oracle ≤ᵀ C.oracle) :
    (limitSet Z C).jump.oracle ≡ᵀ ((limitSet Z C).turingJoin Z.jump).oracle :=
  ⟨(turingReducible_jump_limitSet hZC).trans (turingReducible_limitSet_turingJoin Z C),
    turingReducible_turingJoin_jump_limitSet Z C⟩

/-- **Relativized Friedberg Jump Inversion (`Set.join` form)**: if `Z.jump.oracle ≤ᵀ C.oracle`,
then `(limitSet Z C).jump.oracle ≡ᵀ ((limitSet Z C).join Z.jump).oracle`. -/
theorem turingEquivalent_jump_limitSet_join {Z C : Set ℕ} (hZC : Z.jump.oracle ≤ᵀ C.oracle) :
    (limitSet Z C).jump.oracle ≡ᵀ ((limitSet Z C).join Z.jump).oracle := by
  rw [← Set.turingJoin_eq_join]; exact turingEquivalent_jump_limitSet_turingJoin hZC

/-- **Relativized Friedberg Jump Inversion (target equivalence)**: if `Z.jump.oracle ≤ᵀ C.oracle`,
then `(limitSet Z C).jump.oracle ≡ᵀ C.oracle`. -/
theorem turingEquivalent_jump_limitSet {Z C : Set ℕ} (hZC : Z.jump.oracle ≤ᵀ C.oracle) :
    (limitSet Z C).jump.oracle ≡ᵀ C.oracle :=
  ⟨turingReducible_jump_limitSet hZC,
    (turingReducible_limitSet_turingJoin Z C).trans (turingReducible_turingJoin_jump_limitSet Z C)⟩

/-- When `Z.jump ≤ᵀ C`, `(limitSet Z C).turingJoin Z.jump` is Turing equivalent to `C`. -/
theorem turingEquivalent_turingJoin_limitSet {Z C : Set ℕ} (hZC : Z.jump.oracle ≤ᵀ C.oracle) :
    ((limitSet Z C).turingJoin Z.jump).oracle ≡ᵀ C.oracle :=
  ⟨(turingEquivalent_jump_limitSet_turingJoin hZC).2.trans (turingEquivalent_jump_limitSet hZC).1,
    (turingEquivalent_jump_limitSet hZC).2.trans (turingEquivalent_jump_limitSet_turingJoin hZC).1⟩

/-- Degree-level join identity for Friedberg jump inversion: when `Z.jump.oracle ≤ᵀ C.oracle`,
`ofSet (limitSet Z C).jump = ofSet (limitSet Z C) ⊔ ofSet Z.jump`. -/
theorem ofSet_jump_limitSet_eq_sup {Z C : Set ℕ} (hZC : Z.jump.oracle ≤ᵀ C.oracle) :
    TuringDegree.ofSet (limitSet Z C).jump =
      TuringDegree.ofSet (limitSet Z C) ⊔ TuringDegree.ofSet Z.jump := by
  rw [TuringDegree.ofSet_sup_ofSet, TuringDegree.ofSet_eq_ofSet_iff]
  exact turingEquivalent_jump_limitSet_turingJoin hZC

/-- Degree-level target identity for Friedberg jump inversion: when `Z.jump.oracle ≤ᵀ C.oracle`,
`ofSet (limitSet Z C).jump = ofSet C`. -/
theorem ofSet_jump_limitSet {Z C : Set ℕ} (hZC : Z.jump.oracle ≤ᵀ C.oracle) :
    TuringDegree.ofSet (limitSet Z C).jump = TuringDegree.ofSet C :=
  TuringDegree.ofSet_eq_ofSet_iff.mpr (turingEquivalent_jump_limitSet hZC)

/-- Explicit recursive construction of the `n`-fold iterated Friedberg jump-inversion witness for
`(Set.jump^[n] Z).oracle ≤ᵀ C.oracle`. -/
noncomputable def iteratedLimitSet : ℕ → Set ℕ → Set ℕ → Set ℕ
  | 0, _, C => C
  | n + 1, Z, C => limitSet Z (iteratedLimitSet n Z.jump C)

/-- Base case `n = 0` of `iteratedLimitSet`: returns the target set `C`. -/
@[simp, grind =] theorem iteratedLimitSet_zero (Z C : Set ℕ) : iteratedLimitSet 0 Z C = C := (rfl)

/-- Recursive step of `iteratedLimitSet` at `n + 1`. -/
@[simp, grind =] theorem iteratedLimitSet_succ (n : ℕ) (Z C : Set ℕ) :
    iteratedLimitSet (n + 1) Z C = limitSet Z (iteratedLimitSet n Z.jump C) := (rfl)

/-- Primitive-recursion characterization of `TauCeti.FriedbergJump.iteratedLimitSet`. -/
theorem iteratedLimitSet_def (n : ℕ) (Z C : Set ℕ) :
    iteratedLimitSet n Z C = Nat.rec (motive := fun _ ↦ Set ℕ → Set ℕ) (fun _ ↦ C)
      (fun _ ih Z' ↦ limitSet Z' (ih Z'.jump)) n Z := by
  induction n generalizing Z with | zero => rfl | succ n ih => rw [iteratedLimitSet_succ, ih Z.jump]

/-- When `Set.jump^[n] Z ≤ᵀ C`, `Z` is Turing reducible to `iteratedLimitSet n Z C`. -/
theorem turingReducible_iteratedLimitSet (n : ℕ) {Z C : Set ℕ}
    (hZC : (Set.jump^[n] Z).oracle ≤ᵀ C.oracle) :
    Z.oracle ≤ᵀ (iteratedLimitSet n Z C).oracle := by
  cases n with
  | zero => exact hZC
  | succ n => exact turingReducible_limitSet Z (iteratedLimitSet n Z.jump C)

/-- When `Set.jump^[n] Z ≤ᵀ C`, `Set.jump^[n] (iteratedLimitSet n Z C)` is Turing equivalent to
`C`. -/
theorem turingEquivalent_iterate_jump_iteratedLimitSet (n : ℕ) {Z C : Set ℕ}
    (hZC : (Set.jump^[n] Z).oracle ≤ᵀ C.oracle) :
    (Set.jump^[n] (iteratedLimitSet n Z C)).oracle ≡ᵀ C.oracle := by
  induction n generalizing Z with
  | zero => exact TuringEquivalent.refl C.oracle
  | succ n ih =>
    rw [Function.iterate_succ_apply] at hZC ⊢
    have hstep := Set.turingEquivalent_iterate_jump_iterate_jump
      (turingEquivalent_jump_limitSet (turingReducible_iteratedLimitSet n hZC)) n
    exact ⟨hstep.1.trans (ih hZC).1, (ih hZC).2.trans hstep.2⟩

end Inversion

end TauCeti.FriedbergJump

namespace Set
/-- **Relativized Friedberg Jump Inversion**: for any sets `Z C : Set ℕ` with
`Z.jump.oracle ≤ᵀ C.oracle`, there exists `A : Set ℕ` such that `Z` reduces one-one to `A`,
`A.jump.oracle ≡ᵀ (A.turingJoin Z.jump).oracle`, and `A.jump.oracle ≡ᵀ C.oracle`. -/
theorem exists_oneOneReducible_and_turingEquivalent_jump {Z C : Set ℕ}
    (hZC : Z.jump.oracle ≤ᵀ C.oracle) :
    ∃ A : Set ℕ, OneOneReducible (· ∈ Z) (· ∈ A) ∧
      A.jump.oracle ≡ᵀ (A.turingJoin Z.jump).oracle ∧ A.jump.oracle ≡ᵀ C.oracle :=
  ⟨TauCeti.FriedbergJump.limitSet Z C, TauCeti.FriedbergJump.oneOneReducible_limitSet Z C,
    TauCeti.FriedbergJump.turingEquivalent_jump_limitSet_turingJoin hZC,
    TauCeti.FriedbergJump.turingEquivalent_jump_limitSet hZC⟩

/-- **Iterated Friedberg Jump Inversion**: for every `n : ℕ` and all `Z C : Set ℕ` satisfying
`(Set.jump^[n] Z).oracle ≤ᵀ C.oracle`, there exists `A : Set ℕ` such that `Z.oracle ≤ᵀ A.oracle`
and `(Set.jump^[n] A).oracle ≡ᵀ C.oracle`. -/
theorem exists_turingReducible_and_turingEquivalent_iterate_jump (n : ℕ) {Z C : Set ℕ}
    (hZC : (Set.jump^[n] Z).oracle ≤ᵀ C.oracle) :
    ∃ A : Set ℕ, Z.oracle ≤ᵀ A.oracle ∧ (Set.jump^[n] A).oracle ≡ᵀ C.oracle :=
  ⟨TauCeti.FriedbergJump.iteratedLimitSet n Z C,
    TauCeti.FriedbergJump.turingReducible_iteratedLimitSet n hZC,
    TauCeti.FriedbergJump.turingEquivalent_iterate_jump_iteratedLimitSet n hZC⟩
end Set

namespace TuringDegree
/-- **Relativized Friedberg Jump Inversion on Total Degrees**: for every base set `Z : Set ℕ` and
every total Turing degree `c` with `ofSet Z.jump ≤ c`, there exists a total degree `a` above
`ofSet Z` satisfying `ha.jump = c` and `a ⊔ ofSet Z.jump = c`. -/
theorem exists_isTotal_le_and_jump_eq_and_sup_eq {Z : Set ℕ} {c : TuringDegree}
    (hc : c.IsTotal) (hle : ofSet Z.jump ≤ c) :
    ∃ (a : TuringDegree) (ha : a.IsTotal),
      ofSet Z ≤ a ∧ ha.jump = c ∧ a ⊔ ofSet Z.jump = c := by
  obtain ⟨C, rfl⟩ := isTotal_iff.mp hc
  have hZC : Z.jump.oracle ≤ᵀ C.oracle := ofSet_le_ofSet_iff.mp hle
  let A := TauCeti.FriedbergJump.limitSet Z C
  have hjump : ofSet A.jump = ofSet C := TauCeti.FriedbergJump.ofSet_jump_limitSet hZC
  exact ⟨ofSet A, isTotal_ofSet A, TauCeti.FriedbergJump.ofSet_le_ofSet_limitSet Z C,
    by simpa only [isTotal_ofSet_jump] using hjump,
    (TauCeti.FriedbergJump.ofSet_jump_limitSet_eq_sup hZC).symm.trans hjump⟩

/-- **Friedberg Jump Inversion above `0'`**: every total Turing degree `c` with
`ofSet (∅ : Set ℕ).jump ≤ c` is realized by a total degree `a` satisfying `ha.jump = c` and
`a ⊔ ofSet (∅ : Set ℕ).jump = c`. -/
theorem exists_isTotal_jump_eq_and_sup_eq {c : TuringDegree} (hc : c.IsTotal)
    (hle : ofSet (∅ : Set ℕ).jump ≤ c) :
    ∃ (a : TuringDegree) (ha : a.IsTotal), ha.jump = c ∧ a ⊔ ofSet (∅ : Set ℕ).jump = c :=
  let ⟨a, ha, _, hjump, hsup⟩ := exists_isTotal_le_and_jump_eq_and_sup_eq hc hle
  ⟨a, ha, hjump, hsup⟩

/-- **Range of the Turing Jump on Total Degrees**: a total Turing degree `c` lies in the range of
the jump operator `IsTotal.jump` if and only if `ofSet (∅ : Set ℕ).jump ≤ c`. -/
theorem exists_isTotal_jump_eq_iff {c : TuringDegree} (hc : c.IsTotal) :
    (∃ (a : TuringDegree) (ha : a.IsTotal), ha.jump = c) ↔ ofSet (∅ : Set ℕ).jump ≤ c :=
  ⟨fun ⟨_, ha, h⟩ ↦ h ▸ ofSet_jump_empty_le_jump ha, fun hle ↦
    let ⟨a, ha, hjump, _⟩ := exists_isTotal_jump_eq_and_sup_eq hc hle; ⟨a, ha, hjump⟩⟩

/-- Unconditional characterization of the range of `IsTotal.jump` across all `TuringDegree`s. -/
theorem exists_isTotal_jump_eq_iff_isTotal_and_le {c : TuringDegree} :
    (∃ (a : TuringDegree) (ha : a.IsTotal), ha.jump = c) ↔
      c.IsTotal ∧ ofSet (∅ : Set ℕ).jump ≤ c :=
  ⟨fun ⟨_, ha, h⟩ ↦ ⟨h ▸ ha.isTotal_jump, h ▸ ofSet_jump_empty_le_jump ha⟩,
    fun ⟨hc, hle⟩ ↦ (exists_isTotal_jump_eq_iff hc).mpr hle⟩

/-- **Relativized Incomparable Preimage of `Z''`**: for every set `Z : Set ℕ`, there exists a total
Turing degree `a` above `ofSet Z` that is Turing-incomparable with `ofSet Z.jump` and satisfies
`ha.jump = ofSet Z.jump.jump` and `a ⊔ ofSet Z.jump = ofSet Z.jump.jump`. -/
theorem exists_isTotal_incomparable_jump_and_jump_eq (Z : Set ℕ) :
    ∃ (a : TuringDegree) (ha : a.IsTotal),
      ofSet Z ≤ a ∧ ¬ a ≤ ofSet Z.jump ∧ ¬ ofSet Z.jump ≤ a ∧
      ha.jump = ofSet Z.jump.jump ∧ a ⊔ ofSet Z.jump = ofSet Z.jump.jump := by
  obtain ⟨a, ha, hZa, hjump, hsup⟩ := exists_isTotal_le_and_jump_eq_and_sup_eq
    (isTotal_ofSet Z.jump.jump) (ofSet_lt_ofSet_jump Z.jump).le
  exact ⟨a, ha, hZa,
    fun hle ↦ (ofSet_lt_ofSet_jump Z.jump).ne ((sup_eq_right.mpr hle).symm.trans hsup),
    fun hge ↦ ha.lt_jump.ne ((sup_eq_left.mpr hge).symm.trans (hsup.trans hjump.symm)),
    hjump, hsup⟩

/-- **Incomparable Preimage of `0''`**: there exists a total Turing degree `a` Turing-incomparable
with `0' = ofSet (∅ : Set ℕ).jump` (`¬ a ≤ 0'` and `¬ 0' ≤ a`) such that `ha.jump = 0''` and
`a ⊔ 0' = 0''`. -/
theorem exists_isTotal_incomparable_jump_empty_and_jump_eq :
    ∃ (a : TuringDegree) (ha : a.IsTotal),
      ¬ a ≤ ofSet (∅ : Set ℕ).jump ∧ ¬ ofSet (∅ : Set ℕ).jump ≤ a ∧
      ha.jump = ofSet (∅ : Set ℕ).jump.jump ∧
      a ⊔ ofSet (∅ : Set ℕ).jump = ofSet (∅ : Set ℕ).jump.jump :=
  let ⟨a, ha, _, hnle, hnge, hjump, hsup⟩ :=
    exists_isTotal_incomparable_jump_and_jump_eq (∅ : Set ℕ)
  ⟨a, ha, hnle, hnge, hjump, hsup⟩

/-- **Degree-Level Iterated Friedberg Jump Inversion**: for every `n : ℕ`, base set `Z : Set ℕ`,
and total degree `c` with `ofSet (Set.jump^[n] Z) ≤ c`, there exists `A : Set ℕ` with
`ofSet Z ≤ ofSet A` and `ofSet (Set.jump^[n] A) = c`. -/
theorem exists_ofSet_le_and_ofSet_iterate_jump_eq (n : ℕ) {Z : Set ℕ} {c : TuringDegree}
    (hc : c.IsTotal) (hle : ofSet (Set.jump^[n] Z) ≤ c) :
    ∃ A : Set ℕ, ofSet Z ≤ ofSet A ∧ ofSet (Set.jump^[n] A) = c := by
  obtain ⟨C, rfl⟩ := isTotal_iff.mp hc
  obtain ⟨A, hZA, hAC⟩ :=
    Set.exists_turingReducible_and_turingEquivalent_iterate_jump n (ofSet_le_ofSet_iff.mp hle)
  exact ⟨A, ofSet_le_ofSet_iff.mpr hZA, ofSet_eq_ofSet_iff.mpr hAC⟩

/-- A total degree `c` is realized as an `n`-th jump `ofSet (Set.jump^[n] A)` if and only if
`ofSet (Set.jump^[n] (∅ : Set ℕ)) ≤ c`. -/
theorem exists_ofSet_iterate_jump_eq_iff (n : ℕ) {c : TuringDegree} (hc : c.IsTotal) :
    (∃ A : Set ℕ, ofSet (Set.jump^[n] A) = c) ↔ ofSet (Set.jump^[n] (∅ : Set ℕ)) ≤ c :=
  ⟨fun ⟨A, hA⟩ ↦ hA ▸ ofSet_le_ofSet_iff.mpr
    (Set.turingReducible_iterate_jump_iterate_jump (Set.empty_turingReducible A.oracle) n),
    fun hle ↦ let ⟨A, _, hA⟩ := exists_ofSet_le_and_ofSet_iterate_jump_eq n hc hle; ⟨A, hA⟩⟩
end TuringDegree

end
