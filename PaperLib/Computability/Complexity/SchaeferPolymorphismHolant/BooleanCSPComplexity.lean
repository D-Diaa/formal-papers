module

public import PaperLib.Computability.Complexity.NotAllEqualSAT.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.NotAllEqualSAT.PolyTime
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import PaperLib.Computability.Complexity.PolynomialTime.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Bool.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Boolean CSP Complexity: Fixed-Arity Evaluators, Encodings, and `InNP`

This module establishes the shared polynomial-time encoding and verification infrastructure for
Boolean constraint satisfaction problems (`CSP(L)`) over finite Boolean constraint languages `L`
under standard Lean axioms, reusing the canonical unary token codec (`Computability.encodeUnaryNat`,
`Computability.nthUnaryToken`) from `NotAllEqualSAT`:

1. **Fixed-arity Boolean evaluators**: polynomial-time `ArrayMachine` combinator
   `computableInPolyTime_finBoolFun` for arbitrary fixed-arity Boolean truth-table predicates.
2. **Boolean CSP instances and encodings**: `BoolCSPLang`, `BoolCSPInstance`, injective unary-token
   encoding `encodeBoolCSP`, `cspLanguage`, polynomial-time clause/variable accessors, and
   membership in `InNP`.

## Main definitions

- `PaperLib.Computability.SchaeferHolantKernel.BoolCSPLang`: finite Boolean constraint language.
- `PaperLib.Computability.SchaeferHolantKernel.BoolCSPInstance`,
  `PaperLib.Computability.SchaeferHolantKernel.cspLanguage`,
  `PaperLib.Computability.SchaeferHolantKernel.encodeBoolCSP`: CSP instances, satisfiability
  decision language, and fixed-slot unary-token encoding.
- `PaperLib.Computability.SchaeferHolantKernel.evalCSPClauseBool`: single-clause evaluator.

## Main results

- `PaperLib.Computability.SchaeferHolantKernel.computableInPolyTime_finBoolFun`: polynomial-time
  evaluation for arbitrary fixed-arity Boolean truth-table predicates.
- `PaperLib.Computability.SchaeferHolantKernel.encodeBoolCSP_injective`: injectivity of
  `encodeBoolCSP`.
- `PaperLib.Computability.SchaeferHolantKernel.inNP_cspLanguage`: membership of `cspLanguage L`
  in `InNP`.

## References

- T. J. Schaefer, *The complexity of satisfiability problems*, Proc. 10th ACM STOC (1978), 216–226,
  doi:10.1145/800133.804350.
- S. Arora and B. Barak, *Computational Complexity: A Modern Approach*, Cambridge University Press
  (2009), Ch. 2, ISBN 978-0-521-42426-4.
-/

public section

open Computability Turing

namespace PaperLib.Computability.SchaeferHolantKernel

/-! ### Section 1: Unary Token Prefix Helpers and Fixed-Arity Boolean Evaluators -/

private lemma encodeUnaryNat_append_inj {a b : ℕ} {xs ys : List Bool}
    (h : encodeUnaryNat a ++ xs = encodeUnaryNat b ++ ys) : a = b ∧ xs = ys := by
  have hd := congrArg decodeUnaryNat h
  rw [decodeUnaryNat_encodeUnaryNat_append, decodeUnaryNat_encodeUnaryNat_append] at hd
  simpa using hd

private lemma flatMap_encodeUnaryNat_inj : ∀ {xs ys : List ℕ},
    xs.length = ys.length → xs.flatMap encodeUnaryNat = ys.flatMap encodeUnaryNat → xs = ys
  | [], [], _, _ => rfl
  | x :: xs, y :: ys, hlen, heq => by
    simp only [List.flatMap_cons] at heq
    rcases encodeUnaryNat_append_inj heq with ⟨rfl, htail⟩
    have hxy := flatMap_encodeUnaryNat_inj (by simpa using hlen) htail
    rw [hxy]

/-- Any fixed-arity Boolean truth-table evaluation on poly-time arguments is in FP. -/
theorem computableInPolyTime_finBoolFun {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ} :
    ∀ {r : ℕ} (F : (Fin r → Bool) → Bool) (args : Fin r → α → Bool),
      (∀ i, ComputableInPolyTime ea encodeBool (args i)) →
      ComputableInPolyTime ea encodeBool (fun x ↦ F (fun i ↦ args i x))
  | 0, F, _, _ =>
    (computableInPolyTime_const ea encodeBool (F Fin.elim0)).of_eq fun _ ↦
      congrArg F (funext fun i ↦ Fin.elim0 i)
  | r + 1, F, args, hargs => by
    have hT := computableInPolyTime_finBoolFun
      (fun v : Fin r → Bool ↦ F (Fin.cons true v)) (fun i ↦ args i.succ) fun i ↦ hargs i.succ
    have hF := computableInPolyTime_finBoolFun
      (fun v : Fin r → Bool ↦ F (Fin.cons false v)) (fun i ↦ args i.succ) fun i ↦ hargs i.succ
    refine ((hargs 0).ite hT hF).of_eq fun x ↦ ?_
    have hcons : (fun i : Fin (r + 1) ↦ args i x) =
        Fin.cons (args 0 x) (fun i : Fin r ↦ args i.succ x) := by
      ext i; cases i using Fin.cases <;> rfl
    rw [hcons]
    cases args 0 x <;> rfl

/-! ### Section 2: Boolean CSP Languages, Instances, Encodings, and `InNP` -/

/-- A finite Boolean constraint language: a finite list of pairs `⟨r, R⟩` where `R` is a
decidable `r`-ary Boolean relation `(Fin r → Bool) → Bool`. -/
abbrev BoolCSPLang := List (Σ r : ℕ, (Fin r → Bool) → Bool)

/-- Relational interpretation of a language entry `g` at arity `r`. -/
def relOfEntry {r : ℕ} (g : Σ ar : ℕ, (Fin ar → Bool) → Bool) (h : g.1 = r) :
    Set (Fin r → Bool) :=
  {x | g.2 (fun i ↦ x (Fin.cast h i)) = true}

lemma relOfEntry_def {r : ℕ} (g : Σ ar : ℕ, (Fin ar → Bool) → Bool) (h : g.1 = r) :
    relOfEntry g h = {x | g.2 (fun i ↦ x (Fin.cast h i)) = true} := by rfl

@[simp, grind =] lemma mem_relOfEntry_iff {r : ℕ} {g : Σ ar : ℕ, (Fin ar → Bool) → Bool}
    {h : g.1 = r} {x : Fin r → Bool} :
    x ∈ relOfEntry g h ↔ g.2 (fun i ↦ x (Fin.cast h i)) = true := by rfl

/-- The relational family `r ↦ Set (Set (Fin r → Bool))` generated by `L : BoolCSPLang`. -/
def BoolCSPLang.relSet (L : BoolCSPLang) (r : ℕ) : Set (Set (Fin r → Bool)) :=
  {S | ∃ g ∈ L, ∃ h : g.1 = r, S = relOfEntry g h}

lemma BoolCSPLang.relSet_def (L : BoolCSPLang) (r : ℕ) :
    L.relSet r = {S | ∃ g ∈ L, ∃ h : g.1 = r, S = relOfEntry g h} := by rfl

/-- Maximum constraint arity in `L`. -/
def BoolCSPLang.maxArity (L : BoolCSPLang) : ℕ := L.foldr (fun g m ↦ max g.1 m) 0

lemma BoolCSPLang.maxArity_def (L : BoolCSPLang) :
    L.maxArity = L.foldr (fun g m ↦ max g.1 m) 0 := by rfl

lemma BoolCSPLang.arity_le_maxArity :
    ∀ (L : BoolCSPLang) (g : Σ r : ℕ, (Fin r → Bool) → Bool), g ∈ L → g.1 ≤ L.maxArity
  | [], _, h => by cases h
  | a :: as, g, h => by
    simp only [BoolCSPLang.maxArity, List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | hmem
    · exact le_max_left _ _
    · exact (arity_le_maxArity as g hmem).trans (le_max_right _ _)

lemma BoolCSPLang.get_arity_le_maxArity (L : BoolCSPLang) (i : Fin L.length) :
    L[i].1 ≤ L.maxArity :=
  L.arity_le_maxArity L[i] (List.getElem_mem i.isLt)

/-- An instance of `CSP(L)` over `numVars` Boolean variables and a list of constraints drawn from
`L`. -/
structure BoolCSPInstance (L : BoolCSPLang) where
  /-- Number of Boolean variables. -/
  numVars : ℕ
  /-- Constraints `⟨i, scope⟩` applying relation `L[i]` to variable tuple `scope`. -/
  clauses : List (Σ i : Fin L.length, Fin L[i].1 → Fin numVars)

@[ext] theorem BoolCSPInstance.ext {L : BoolCSPLang} {Φ₁ Φ₂ : BoolCSPInstance L}
    (hn : Φ₁.numVars = Φ₂.numVars) (hc : HEq Φ₁.clauses Φ₂.clauses) : Φ₁ = Φ₂ := by
  cases Φ₁; cases Φ₂; simp only [BoolCSPInstance.mk.injEq]; exact ⟨hn, hc⟩

/-- Satisfaction of all constraints in `Φ` by assignment `τ : Fin Φ.numVars → Bool`. -/
def BoolCSPInstance.Satisfies {L : BoolCSPLang} (Φ : BoolCSPInstance L)
    (τ : Fin Φ.numVars → Bool) : Prop :=
  ∀ c ∈ Φ.clauses, (L[c.1]).2 (τ ∘ c.2) = true

lemma BoolCSPInstance.satisfies_def {L : BoolCSPLang} (Φ : BoolCSPInstance L)
    (τ : Fin Φ.numVars → Bool) :
    Φ.Satisfies τ = ∀ c ∈ Φ.clauses, (L[c.1]).2 (τ ∘ c.2) = true := by rfl

/-- Satisfiability of a Boolean CSP instance. -/
def BoolCSPInstance.IsSatisfiable {L : BoolCSPLang} (Φ : BoolCSPInstance L) : Prop :=
  ∃ τ : Fin Φ.numVars → Bool, Φ.Satisfies τ

lemma BoolCSPInstance.isSatisfiable_def {L : BoolCSPLang} (Φ : BoolCSPInstance L) :
    Φ.IsSatisfiable = ∃ τ : Fin Φ.numVars → Bool, Φ.Satisfies τ := by rfl

/-- The decision language `CSP(L)` of satisfiable `BoolCSPInstance L` instances. -/
def cspLanguage (L : BoolCSPLang) : Set (BoolCSPInstance L) := {Φ | Φ.IsSatisfiable}

lemma cspLanguage_def (L : BoolCSPLang) :
    cspLanguage L = {Φ : BoolCSPInstance L | Φ.IsSatisfiable} := by rfl

@[simp, grind =] lemma mem_cspLanguage_iff {L : BoolCSPLang} {Φ : BoolCSPInstance L} :
    Φ ∈ cspLanguage L ↔ Φ.IsSatisfiable := by rfl

/-- Fixed-slot unary-token encoding of `Φ : BoolCSPInstance L`:
header `(numVars, clauses.length)` followed by `1 + L.maxArity` unary tokens per clause. -/
def encodeBoolCSP (L : BoolCSPLang) (Φ : BoolCSPInstance L) : List Bool :=
  encodeUnaryNat Φ.numVars ++ encodeUnaryNat Φ.clauses.length ++
    Φ.clauses.flatMap fun c ↦
      encodeUnaryNat c.1.1 ++ (List.finRange L.maxArity).flatMap fun t ↦
        encodeUnaryNat (if h : t.1 < L[c.1].1 then (c.2 ⟨t.1, h⟩).1 else 0)

lemma encodeBoolCSP_def (L : BoolCSPLang) (Φ : BoolCSPInstance L) :
    encodeBoolCSP L Φ =
      encodeUnaryNat Φ.numVars ++ encodeUnaryNat Φ.clauses.length ++
        Φ.clauses.flatMap fun c ↦
          encodeUnaryNat c.1.1 ++ (List.finRange L.maxArity).flatMap fun t ↦
            encodeUnaryNat (if h : t.1 < L[c.1].1 then (c.2 ⟨t.1, h⟩).1 else 0) := by rfl

private def clauseSlotTokens (L : BoolCSPLang) {n : ℕ}
    (c : Σ i : Fin L.length, Fin L[i].1 → Fin n) : List ℕ :=
  c.1.1 :: (List.finRange L.maxArity).map fun t ↦
    if h : t.1 < L[c.1].1 then (c.2 ⟨t.1, h⟩).1 else 0

private lemma length_clauseSlotTokens (L : BoolCSPLang) {n : ℕ}
    (c : Σ i : Fin L.length, Fin L[i].1 → Fin n) :
    (clauseSlotTokens L c).length = 1 + L.maxArity := by
  simp [clauseSlotTokens, Nat.add_comm]

lemma flatMap_flatMap_eq {α β γ : Type*} (xs : List α) (f : α → List β) (g : β → List γ) :
    (xs.flatMap f).flatMap g = xs.flatMap (fun a ↦ (f a).flatMap g) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.flatMap_cons, List.flatMap_append, ih]

private lemma encodeBoolCSP_eq_flatMap (L : BoolCSPLang) (Φ : BoolCSPInstance L) :
    encodeBoolCSP L Φ =
      ([Φ.numVars, Φ.clauses.length] ++ Φ.clauses.flatMap (clauseSlotTokens L)).flatMap
        encodeUnaryNat := by
  simp only [encodeBoolCSP, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
    List.append_nil, List.append_assoc, flatMap_flatMap_eq]
  congr 2
  refine List.flatMap_congr fun c _ ↦ ?_
  simp only [clauseSlotTokens, List.flatMap_cons, List.flatMap_map]

/-- `encodeBoolCSP L` is injective on `BoolCSPInstance L`. -/
theorem encodeBoolCSP_injective (L : BoolCSPLang) : Function.Injective (encodeBoolCSP L) := by
  intro Φ₁ Φ₂ h
  have h0 := congrArg (fun W ↦ nthUnaryToken W 0) h
  have h1 := congrArg (fun W ↦ nthUnaryToken W 1) h
  rw [encodeBoolCSP_eq_flatMap, encodeBoolCSP_eq_flatMap,
    nthUnaryToken_flatMap_encodeUnaryNat, nthUnaryToken_flatMap_encodeUnaryNat] at h0
  rw [encodeBoolCSP_eq_flatMap, encodeBoolCSP_eq_flatMap,
    nthUnaryToken_flatMap_encodeUnaryNat, nthUnaryToken_flatMap_encodeUnaryNat] at h1
  have hn : Φ₁.numVars = Φ₂.numVars := h0
  have hlen : Φ₁.clauses.length = Φ₂.clauses.length := h1
  cases Φ₁ with | mk n₁ cs₁ =>
  cases Φ₂ with | mk n₂ cs₂ =>
  dsimp only at hn hlen
  subst hn
  have htoks : cs₁.flatMap (clauseSlotTokens L) = cs₂.flatMap (clauseSlotTokens L) := by
    have heq := h
    rw [encodeBoolCSP_eq_flatMap, encodeBoolCSP_eq_flatMap,
      List.flatMap_append, List.flatMap_append] at heq
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc] at heq
    rcases encodeUnaryNat_append_inj heq with ⟨_, heq1⟩
    rcases encodeUnaryNat_append_inj heq1 with ⟨_, hrest⟩
    have hl : ∀ (cs : List (Σ i : Fin L.length, Fin L[i].1 → Fin n₁)),
        (cs.flatMap (clauseSlotTokens L)).length = cs.length * (1 + L.maxArity) := by
      intro cs
      induction cs with
      | nil => simp
      | cons c cs ih =>
        simp only [List.flatMap_cons, List.length_append, length_clauseSlotTokens, ih,
          List.length_cons]
        ring
    exact flatMap_encodeUnaryNat_inj (by rw [hl cs₁, hl cs₂, hlen]) hrest
  have hcs : ∀ {xs ys : List (Σ i : Fin L.length, Fin L[i].1 → Fin n₁)},
      xs.length = ys.length → xs.flatMap (clauseSlotTokens L) = ys.flatMap (clauseSlotTokens L) →
      xs = ys := by
    intro xs
    induction xs with
    | nil => intro ys hly _; cases ys <;> simp_all
    | cons x xs ih =>
      intro ys hly hf
      cases ys with
      | nil => simp at hly
      | cons y ys =>
        simp only [List.flatMap_cons] at hf
        have hxlen : (clauseSlotTokens L x).length = (clauseSlotTokens L y).length := by
          rw [length_clauseSlotTokens, length_clauseSlotTokens]
        rcases List.append_inj hf hxlen with ⟨hhead, htail⟩
        have hidx : x.1 = y.1 := Fin.ext (List.cons.inj hhead).1
        have hmap : (List.finRange L.maxArity).map (fun t ↦
              if h : t.1 < L[x.1].1 then (x.2 ⟨t.1, h⟩).1 else 0) =
            (List.finRange L.maxArity).map (fun t ↦
              if h : t.1 < L[y.1].1 then (y.2 ⟨t.1, h⟩).1 else 0) :=
          (List.cons.inj hhead).2
        have hc : x = y := by
          cases x with | mk xi xs' =>
          cases y with | mk yi ys' =>
          dsimp only at hidx; subst hidx
          congr 1; funext t
          have htlt : t.1 < L.maxArity := Nat.lt_of_lt_of_le t.2 (L.get_arity_le_maxArity xi)
          have hm := congrArg (fun l ↦ l[t.1]?) hmap
          have htlen : t.1 < (List.finRange L.maxArity).length := by
            rw [List.length_finRange]; exact htlt
          simp only [List.getElem?_map, List.getElem?_eq_getElem htlen, List.getElem_finRange,
            Option.map_some, Option.some.injEq, Fin.cast_mk, Fin.eta] at hm
          simp only [t.isLt, ↓reduceDIte] at hm
          exact Fin.ext hm
        rw [hc, ih (by simpa using hly) htail]
  rw [hcs hlen htoks]

lemma length_encodeBoolCSP_ge_vars (L : BoolCSPLang) (Φ : BoolCSPInstance L) :
    Φ.numVars ≤ (encodeBoolCSP L Φ).length := by
  simp only [encodeBoolCSP, List.length_append, length_encodeUnaryNat]
  omega

private lemma nthUnaryToken_encodeBoolCSP_zero (L : BoolCSPLang) (Φ : BoolCSPInstance L) :
    nthUnaryToken (encodeBoolCSP L Φ) 0 = Φ.numVars := by
  rw [encodeBoolCSP_eq_flatMap, nthUnaryToken_flatMap_encodeUnaryNat]; rfl

private lemma nthUnaryToken_encodeBoolCSP_one (L : BoolCSPLang) (Φ : BoolCSPInstance L) :
    nthUnaryToken (encodeBoolCSP L Φ) 1 = Φ.clauses.length := by
  rw [encodeBoolCSP_eq_flatMap, nthUnaryToken_flatMap_encodeUnaryNat]; rfl

private lemma nthUnaryToken_encodeBoolCSP_slot (L : BoolCSPLang) (Φ : BoolCSPInstance L)
    {j : ℕ} (hj : j < Φ.clauses.length) (k : ℕ) (hk : k < 1 + L.maxArity) :
    nthUnaryToken (encodeBoolCSP L Φ) (2 + j * (1 + L.maxArity) + k) =
      (clauseSlotTokens L (Φ.clauses[j]'hj)).getD k 0 := by
  rw [encodeBoolCSP_eq_flatMap, nthUnaryToken_flatMap_encodeUnaryNat]
  simp only [List.getD_eq_getElem?_getD]
  have hp1 : 2 + j * (1 + L.maxArity) + k = ([Φ.numVars, Φ.clauses.length] : List ℕ).length +
      (j * (1 + L.maxArity) + k) := by
    simp only [List.length_cons, List.length_nil]
    omega
  rw [hp1, List.getElem?_append_right (by simp),
    show ([Φ.numVars, Φ.clauses.length] : List ℕ).length = 2 from rfl, Nat.add_sub_cancel_left]
  have hflat : ∀ (cs : List (Σ i : Fin L.length, Fin L[i].1 → Fin Φ.numVars)) (j : ℕ)
      (hj : j < cs.length) (k : ℕ) (hk : k < 1 + L.maxArity),
      (cs.flatMap (clauseSlotTokens L))[j * (1 + L.maxArity) + k]? =
        (clauseSlotTokens L (cs[j]'hj))[k]? := by
    intro cs
    induction cs with
    | nil => intro j hj; simp at hj
    | cons c cs ih =>
      intro j hj k hk
      cases j with
      | zero =>
        simp only [Nat.zero_mul, Nat.zero_add, List.flatMap_cons, List.getElem_cons_zero]
        exact List.getElem?_append_left (by rw [length_clauseSlotTokens]; exact hk)
      | succ j' =>
        simp only [List.flatMap_cons, Nat.add_one_mul]
        have hlen : (clauseSlotTokens L c).length = 1 + L.maxArity := length_clauseSlotTokens L c
        rw [show j' * (1 + L.maxArity) + (1 + L.maxArity) + k =
            (1 + L.maxArity) + (j' * (1 + L.maxArity) + k) by omega,
          List.getElem?_append_right (by omega), hlen, Nat.add_sub_cancel_left]
        exact ih j' (by simpa using hj) k hk
  rw [hflat Φ.clauses j hj k hk]

/-- Accessor for the relation index of constraint `j` in `Φ`. -/
def BoolCSPInstance.clauseRelIdx {L : BoolCSPLang} (Φ : BoolCSPInstance L) (j : ℕ) : ℕ :=
  if h : j < Φ.clauses.length then (Φ.clauses[j]'h).1.1 else 0

/-- Definitional unfolding of `BoolCSPInstance.clauseRelIdx`. -/
lemma BoolCSPInstance.clauseRelIdx_def {L : BoolCSPLang} (Φ : BoolCSPInstance L) (j : ℕ) :
    Φ.clauseRelIdx j = if h : j < Φ.clauses.length then (Φ.clauses[j]'h).1.1 else 0 := by rfl

/-- Accessor for variable index `t` of constraint `j` in `Φ`. -/
def BoolCSPInstance.clauseArg {L : BoolCSPLang} (Φ : BoolCSPInstance L) (j t : ℕ) : ℕ :=
  if hj : j < Φ.clauses.length then
    let c := Φ.clauses[j]'hj
    if ht : t < L[c.1].1 then (c.2 ⟨t, ht⟩).1 else 0
  else 0

/-- Definitional unfolding of `BoolCSPInstance.clauseArg`. -/
lemma BoolCSPInstance.clauseArg_def {L : BoolCSPLang} (Φ : BoolCSPInstance L) (j t : ℕ) :
    Φ.clauseArg j t =
      if hj : j < Φ.clauses.length then
        let c := Φ.clauses[j]'hj
        if ht : t < L[c.1].1 then (c.2 ⟨t, ht⟩).1 else 0
      else 0 := by rfl

/-- Polynomial-time computation of `Φ.numVars`. -/
theorem computableInPolyTime_numVars_csp (L : BoolCSPLang) :
    ComputableInPolyTime (encodeBoolCSP L) unaryUnit (fun Φ ↦ Φ.numVars) :=
  ((((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl).prodMk
    (computableInPolyTime_const (encodeBoolCSP L) unaryUnit 0)).comp
      computableInPolyTime_nthUnaryToken).of_eq fun Φ ↦ nthUnaryToken_encodeBoolCSP_zero L Φ

/-- Polynomial-time computation of `Φ.clauses.length`. -/
theorem computableInPolyTime_numClauses_csp (L : BoolCSPLang) :
    ComputableInPolyTime (encodeBoolCSP L) unaryUnit (fun Φ ↦ Φ.clauses.length) :=
  ((((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl).prodMk
    (computableInPolyTime_const (encodeBoolCSP L) unaryUnit 1)).comp
      computableInPolyTime_nthUnaryToken).of_eq fun Φ ↦ nthUnaryToken_encodeBoolCSP_one L Φ

private lemma computableInPolyTime_clauseToken (L : BoolCSPLang) (k : ℕ)
    (_hk : k < 1 + L.maxArity) :
    ComputableInPolyTime (encodeProdList (encodeBoolCSP L) unaryUnit) unaryUnit
      (fun p : BoolCSPInstance L × ℕ ↦
        nthUnaryToken (encodeBoolCSP L p.1) (2 + p.2 * (1 + L.maxArity) + k)) := by
  let enc := encodeProdList (encodeBoolCSP L) unaryUnit
  have hW : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ encodeBoolCSP L p.1) :=
    (computableInPolyTime_fst (encodeBoolCSP L) unaryUnit).comp
      ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
  have hj : ComputableInPolyTime enc unaryUnit (fun p : BoolCSPInstance L × ℕ ↦ p.2) :=
    computableInPolyTime_snd (encodeBoolCSP L) unaryUnit
  have hmul : ComputableInPolyTime enc unaryUnit (fun p ↦ p.2 * (1 + L.maxArity)) :=
    (hj.prodMk (computableInPolyTime_const enc unaryUnit (1 + L.maxArity))).comp
      computableInPolyTime_mul_unary
  have hidx : ComputableInPolyTime enc unaryUnit
      (fun p ↦ 2 + p.2 * (1 + L.maxArity) + k) :=
    ((((computableInPolyTime_const enc unaryUnit 2).prodMk hmul).comp
        computableInPolyTime_add_unary).prodMk
      (computableInPolyTime_const enc unaryUnit k)).comp computableInPolyTime_add_unary
  exact (hW.prodMk hidx).comp computableInPolyTime_nthUnaryToken

/-- Polynomial-time computation of `Φ.clauseRelIdx j`. -/
theorem computableInPolyTime_clauseRelIdx (L : BoolCSPLang) :
    ComputableInPolyTime (encodeProdList (encodeBoolCSP L) unaryUnit) unaryUnit
      (fun p ↦ p.1.clauseRelIdx p.2) := by
  let enc := encodeProdList (encodeBoolCSP L) unaryUnit
  have hlt : ComputableInPolyTime enc encodeBool
      (fun p : BoolCSPInstance L × ℕ ↦ decide (p.2 < p.1.clauses.length)) :=
    ((computableInPolyTime_snd (encodeBoolCSP L) unaryUnit).prodMk
      ((computableInPolyTime_fst (encodeBoolCSP L) unaryUnit).comp
        (computableInPolyTime_numClauses_csp L))).comp computableInPolyTime_lt_unary
  refine (hlt.ite (computableInPolyTime_clauseToken L 0 (by omega))
    (computableInPolyTime_const enc unaryUnit 0)).of_eq fun ⟨Φ, j⟩ ↦ ?_
  by_cases hj : j < Φ.clauses.length
  · simp only [hj, decide_true, ↓reduceIte, BoolCSPInstance.clauseRelIdx, ↓reduceDIte]
    rw [nthUnaryToken_encodeBoolCSP_slot L Φ hj 0 (by omega)]
    rfl
  · simp [hj, BoolCSPInstance.clauseRelIdx]

/-- Polynomial-time computation of `Φ.clauseArg j t`. -/
theorem computableInPolyTime_clauseArg (L : BoolCSPLang) (t : ℕ) :
    ComputableInPolyTime (encodeProdList (encodeBoolCSP L) unaryUnit) unaryUnit
      (fun p ↦ p.1.clauseArg p.2 t) := by
  let enc := encodeProdList (encodeBoolCSP L) unaryUnit
  by_cases htMax : t < L.maxArity
  · have hlt : ComputableInPolyTime enc encodeBool
        (fun p : BoolCSPInstance L × ℕ ↦ decide (p.2 < p.1.clauses.length)) :=
      ((computableInPolyTime_snd (encodeBoolCSP L) unaryUnit).prodMk
        ((computableInPolyTime_fst (encodeBoolCSP L) unaryUnit).comp
          (computableInPolyTime_numClauses_csp L))).comp computableInPolyTime_lt_unary
    refine (hlt.ite (computableInPolyTime_clauseToken L (1 + t) (by omega))
      (computableInPolyTime_const enc unaryUnit 0)).of_eq fun ⟨Φ, j⟩ ↦ ?_
    by_cases hj : j < Φ.clauses.length
    · simp only [hj, decide_true, ↓reduceIte, BoolCSPInstance.clauseArg, ↓reduceDIte]
      rw [nthUnaryToken_encodeBoolCSP_slot L Φ hj (1 + t) (by omega)]
      simp only [clauseSlotTokens, List.getD_eq_getElem?_getD, Nat.add_comm 1 t,
        List.getElem?_cons_succ, List.getElem?_map, List.getElem?_eq_getElem
        (by rw [List.length_finRange]; exact htMax), List.getElem_finRange, Option.map_some,
        Option.getD_some, Fin.val_cast]
    · simp [hj, BoolCSPInstance.clauseArg]
  · refine (computableInPolyTime_const enc unaryUnit 0).of_eq fun ⟨Φ, j⟩ ↦ ?_
    by_cases hj : j < Φ.clauses.length
    · have hnot : ¬ t < L[(Φ.clauses[j]'hj).1].1 := by
        have := L.get_arity_le_maxArity (Φ.clauses[j]'hj).1; omega
      simp only [BoolCSPInstance.clauseArg, hj, ↓reduceDIte, hnot]
    · simp [BoolCSPInstance.clauseArg, hj]

/-- Boolean evaluator checking constraint `j` of `Φ` against assignment bitlist `w`. -/
def evalCSPClauseBool (L : BoolCSPLang) (Φ : BoolCSPInstance L) (w : List Bool) (j : ℕ) : Bool :=
  (List.finRange L.length).any fun i : Fin L.length ↦
    decide (Φ.clauseRelIdx j = i.1) &&
      L[i].2 (fun t : Fin L[i].1 ↦ w.getD (Φ.clauseArg j t.1) false)

private lemma clauseEval_of_idx_eq {L : BoolCSPLang} {n : ℕ} {w : List Bool}
    (c : Σ i : Fin L.length, Fin L[i].1 → Fin n) {i : Fin L.length} (hi : c.1 = i) :
    L[i].2 (fun t : Fin L[i].1 ↦
        w.getD (if ht : t.1 < L[c.1].1 then (c.2 ⟨t.1, ht⟩).1 else 0) false) =
      L[c.1].2 (fun t ↦ w.getD (c.2 t).1 false) := by
  cases c with | mk ci cargs =>
  dsimp only at hi; subst hi
  dsimp only
  exact congrArg L[ci].2 (funext fun t ↦ by simp)

/-- Correctness of `evalCSPClauseBool`. -/
theorem evalCSPClauseBool_eq_true_iff {L : BoolCSPLang} {Φ : BoolCSPInstance L}
    {w : List Bool} {j : ℕ} (hj : j < Φ.clauses.length) :
    evalCSPClauseBool L Φ w j = true ↔
      (L[(Φ.clauses[j]'hj).1]).2 (fun t ↦ w.getD ((Φ.clauses[j]'hj).2 t).1 false) = true := by
  simp only [evalCSPClauseBool, List.any_eq_true, List.mem_finRange, true_and, Bool.and_eq_true,
    decide_eq_true_eq, BoolCSPInstance.clauseRelIdx, BoolCSPInstance.clauseArg, hj, ↓reduceDIte]
  constructor
  · rintro ⟨i, hi, hrel⟩
    have hi' : (Φ.clauses[j]'hj).1 = i := Fin.ext hi
    rwa [← clauseEval_of_idx_eq (Φ.clauses[j]'hj) hi']
  · intro hrel
    refine ⟨(Φ.clauses[j]'hj).1, rfl, ?_⟩
    rwa [clauseEval_of_idx_eq (Φ.clauses[j]'hj) rfl]

/-- Polynomial-time computation of `evalCSPClauseBool`. -/
theorem computableInPolyTime_evalCSPClauseBool (L : BoolCSPLang) :
    ComputableInPolyTime
      (encodeProdList (encodeProdList (encodeBoolCSP L) (id : List Bool → List Bool)) unaryUnit)
      encodeBool (fun q ↦ evalCSPClauseBool L q.1.1 q.1.2 q.2) := by
  let enc :=
    encodeProdList (encodeProdList (encodeBoolCSP L) (id : List Bool → List Bool)) unaryUnit
  have hΦ : ComputableInPolyTime enc (encodeBoolCSP L)
      (fun q : (BoolCSPInstance L × List Bool) × ℕ ↦ q.1.1) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)
  have hw : ComputableInPolyTime enc (id : List Bool → List Bool)
      (fun q : (BoolCSPInstance L × List Bool) × ℕ ↦ q.1.2) :=
    (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
  have hj : ComputableInPolyTime enc unaryUnit
      (fun q : (BoolCSPInstance L × List Bool) × ℕ ↦ q.2) :=
    computableInPolyTime_snd _ _
  have hrel : ComputableInPolyTime enc unaryUnit
      (fun q : (BoolCSPInstance L × List Bool) × ℕ ↦ q.1.1.clauseRelIdx q.2) :=
    (hΦ.prodMk hj).comp (computableInPolyTime_clauseRelIdx L)
  suffices h : ∀ (idxs : List (Fin L.length)), ComputableInPolyTime enc encodeBool
      (fun q : (BoolCSPInstance L × List Bool) × ℕ ↦ idxs.any fun i : Fin L.length ↦
        decide (q.1.1.clauseRelIdx q.2 = i.1) &&
          L[i].2 (fun t : Fin L[i].1 ↦ q.1.2.getD (q.1.1.clauseArg q.2 t.1) false)) by
    simpa [enc, evalCSPClauseBool] using h (List.finRange L.length)
  intro idxs
  induction idxs with
  | nil => exact computableInPolyTime_const enc encodeBool false
  | cons i is ih =>
    have heq : ComputableInPolyTime enc encodeBool
        (fun q : (BoolCSPInstance L × List Bool) × ℕ ↦ decide (q.1.1.clauseRelIdx q.2 = i.1)) :=
      (hrel.prodMk (computableInPolyTime_const enc unaryUnit i.1)).comp
        computableInPolyTime_eq_unary
    have hval : ComputableInPolyTime enc encodeBool
        (fun q : (BoolCSPInstance L × List Bool) × ℕ ↦
          L[i].2 (fun t : Fin L[i].1 ↦ q.1.2.getD (q.1.1.clauseArg q.2 t.1) false)) := by
      refine computableInPolyTime_finBoolFun L[i].2
        (fun t (q : (BoolCSPInstance L × List Bool) × ℕ) ↦
          q.1.2.getD (q.1.1.clauseArg q.2 t.1) false) fun t ↦ ?_
      exact (hw.prodMk ((hΦ.prodMk hj).comp (computableInPolyTime_clauseArg L t.1))).comp
        computableInPolyTime_list_getD
    exact ((heq.and hval).or ih).of_eq fun _ ↦ rfl

/-- `cspLanguage L` belongs to `InNP (encodeBoolCSP L)` for every `L : BoolCSPLang`. -/
theorem inNP_cspLanguage (L : BoolCSPLang) : InNP (encodeBoolCSP L) (cspLanguage L) := by
  let V : BoolCSPInstance L × List Bool → Bool := fun p ↦
    (List.range p.1.clauses.length).all fun j ↦ evalCSPClauseBool L p.1 p.2 j
  have hbound : ComputableInPolyTime (encodeProdList (encodeBoolCSP L) (id : List Bool → List Bool))
      unaryUnit (fun p : BoolCSPInstance L × List Bool ↦ p.1.clauses.length) :=
    (computableInPolyTime_fst (encodeBoolCSP L) (id : List Bool → List Bool)).comp
      (computableInPolyTime_numClauses_csp L)
  have hV : ComputableInPolyTime (encodeProdList (encodeBoolCSP L) (id : List Bool → List Bool))
      encodeBool V :=
    hbound.forall_lt (computableInPolyTime_evalCSPClauseBool L)
  refine inNP_iff.mpr ⟨Polynomial.X, V, hV, fun Φ ↦ ?_⟩
  simp only [mem_cspLanguage_iff, BoolCSPInstance.isSatisfiable_def, BoolCSPInstance.satisfies_def,
    Polynomial.eval_X, V, List.all_eq_true, List.mem_range]
  constructor
  · rintro ⟨τ, hτ⟩
    refine ⟨(List.finRange Φ.numVars).map τ, by simp [length_encodeBoolCSP_ge_vars], fun j hj ↦ ?_⟩
    refine (evalCSPClauseBool_eq_true_iff hj).mpr ?_
    have hc := hτ (Φ.clauses[j]'hj) (List.getElem_mem hj)
    rw [show (fun t ↦ ((List.finRange Φ.numVars).map τ).getD ((Φ.clauses[j]'hj).2 t).1 false) =
        τ ∘ (Φ.clauses[j]'hj).2 from funext fun t ↦ by
      have hv := ((Φ.clauses[j]'hj).2 t).isLt
      simp [List.getD_eq_getElem?_getD, hv]]
    exact hc
  · rintro ⟨w, _, hw⟩
    refine ⟨fun v ↦ w.getD v.1 false, fun c hc ↦ ?_⟩
    rcases List.getElem_of_mem hc with ⟨j, hj, rfl⟩
    exact (evalCSPClauseBool_eq_true_iff hj).mp (hw j hj)

end PaperLib.Computability.SchaeferHolantKernel
