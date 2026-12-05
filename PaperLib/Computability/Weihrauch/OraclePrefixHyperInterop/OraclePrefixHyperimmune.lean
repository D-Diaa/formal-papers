/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding
public import PaperLib.Computability.TuringDegree.HyperimmuneFree
public import PaperLib.Computability.TuringDegree.JumpInversion
public import PaperLib.Computability.TuringDegree.TruthTableDegree

import Mathlib.Computability.PartrecCode
import TauCeti.Computability.RecursiveIn
import TauCeti.Computability.SingleOracle.Primrec
import TauCeti.Computability.SingleOracle.Relative

/-!
# Oracle Prefixes, Binary Prefix-Tree Compactness, and Hyperimmune-Free / Truth-Table Interop

This module bridges finite binary oracle prefixes (`Set.oraclePrefix`, `Set.ExtendsOraclePrefix`,
`TauCeti.FriedbergJump`) with Cantor-space word cylinders (`PiNat.wordCylinder`), canonical
binary trees (`Computability.IsBinaryTree`, `Computability.infinitePaths`), prefix-tree
compactness (König's lemma and finite-cover compactness), closure properties of computably
dominated functions, hyperimmune-free Turing degrees, and Jockusch's (1969) bidirectional
equivalence between hyperimmune-freedom and collapse of Turing reducibility to truth-table
reducibility. All results are proved under standard Lean axioms inside
`namespace PaperLib.Computability.OraclePrefix`.

## Main definitions

- `interleavePrefix`, `evenProjection`, `oddProjection`: bitwise interleaving and parity
  projections on finite binary prefixes `List Bool`.
- `IsOraclePath`, `friedbergPrefixTree`: infinite oracle paths through binary prefix trees and
  the Friedberg prefix tree relative to a base set `Z : Set ℕ`.

## Main results

- **Finite oracle prefixes, preorder compatibility, and join interleaving**:
  `memBool_eq_toCantor`, `extendsOraclePrefix_iff_toCantor_mem_wordCylinder`,
  `oracle_eq_some_toNat_memBool`, `set_eq_iff_forall_oraclePrefix_eq`,
  `oraclePrefix_extends_preorder_compat`, `oraclePrefix_turingJoin_interleave`,
  `extendsOraclePrefix_interleave_turingJoin_iff`.
- **Binary prefix-tree compactness**:
  `oraclePrefix_eq_ofFn_toCantor`, `isOraclePath_iff_toCantor_mem_infinitePaths`,
  `isBinaryTree_friedbergPrefixTree`, `isCompact_oracleCylinder`, `isCompact_treePaths`,
  `exists_oraclePath_of_infinite_tree`, `exists_length_bound_of_no_oraclePath`,
  `exists_finset_oraclePrefix_cover`.
- **Closure of `Computability.ComputablyDominated`**:
  `computablyDominated_exists_mono`, `computablyDominated_comp`, `computablyDominated_prefixMax`,
  `computablyDominated_pair`, `computablyDominated_interleave`, `computablyDominated_indicator`.
- **Hyperimmune-free degrees, joins, jumps, and minimality**:
  `hyperimmuneFree_closed_downward`, `hyperimmuneFree_ofSet_turingJoin_of_le`,
  `hyperimmuneFree_join_computablyDominated`,
  `hyperimmuneFree_ofSet_turingJoin_of_computable_right`,
  `hyperimmuneFree_ofSet_turingJoin_of_computable_left`,
  `not_isHyperimmuneFree_ofSet_jump`, `not_isHyperimmuneFree_limitSet_jump`,
  `not_jump_le_of_isMinimal`, `isHyperimmuneFree_and_truthTableReducible_of_computable`.
- **Jockusch's truth-table characterization of hyperimmune-free degrees**:
  `truthTableReducible_of_turingReducible_of_isHyperimmuneFree`,
  `turingReducible_iff_truthTableReducible_of_isHyperimmuneFree`,
  `turingEquivalent_iff_truthTableEquivalent_of_isHyperimmuneFree`,
  `truthTableDegree_eq_of_turingDegree_eq_of_isHyperimmuneFree`,
  `isHyperimmuneFree_of_forall_turingReducible_imp_truthTableReducible`,
  `isHyperimmuneFree_ofSet_iff_forall_turingReducible_imp_truthTableReducible`.

## References

* C. G. Jockusch, Jr., *Relationships between reducibilities*, Trans. Amer. Math. Soc. 142
  (1969), 229–237.
* [R. I. Soare, *Recursively enumerable sets and degrees*][soare1987] (1987), Springer-Verlag,
  Berlin, Ch. III.1, V.5, VI, doi:10.1007/978-3-662-02460-7, ISBN 3-540-15299-7, MR882921.
* [P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural
  Numbers*][odifreddi1989] (1989), Elsevier Science Publishing Co., Inc., Ch. III.8, V.5,
  ISBN 9780444872951.

## Tags

oracle prefix, Cantor space, König's lemma, computably dominated, hyperimmune-free degree,
truth-table reducibility, Jockusch theorem
-/

public section

namespace PaperLib.Computability.OraclePrefix

open scoped _root_.Computability
open Encodable Denumerable TauCeti.Oracle.Single
open _root_.Computability (ComputablyDominated IsBinaryTree allBinaryWords infinitePaths
  isBinaryTree_iff isCompact_infinitePaths mem_allBinaryWords_iff mem_infinitePaths_iff
  primrec_allBinaryWords)

/-! ### 1. Finite oracle prefixes, prefix preorder compatibility, and Turing-join interleaving -/

/-- `Set.memBool` agrees pointwise with the Cantor-space characteristic sequence `setToCantor`. -/
theorem memBool_eq_toCantor (X : Set ℕ) (n : ℕ) : X.memBool n = setToCantor X n :=
  Bool.eq_iff_iff.mpr <| Set.memBool_eq_true_iff.trans setToCantor_apply_eq_true_iff.symm

/-- For a Cantor sequence `X : ℕ → Bool`, `(cantorToSet X).memBool` recovers `X`. -/
theorem memBool_toSet (X : ℕ → Bool) (n : ℕ) : (cantorToSet X).memBool n = X n := by
  rw [memBool_eq_toCantor, setToCantor_cantorToSet]

/-- Prefix extension `Set.ExtendsOraclePrefix σ X` coincides with membership of `setToCantor X`
in the Cantor word cylinder `PiNat.wordCylinder σ`. -/
theorem extendsOraclePrefix_iff_toCantor_mem_wordCylinder {σ : List Bool} {X : Set ℕ} :
    Set.ExtendsOraclePrefix σ X ↔ setToCantor X ∈ PiNat.wordCylinder σ := by
  rw [Set.extendsOraclePrefix_iff_memBool, PiNat.mem_wordCylinder_iff]
  exact forall₂_congr fun j _ ↦ by rw [memBool_eq_toCantor]

/-- Prefix extension on `cantorToSet X` coincides with membership `X ∈ PiNat.wordCylinder σ`. -/
theorem extendsOraclePrefix_toSet_iff_mem_wordCylinder {σ : List Bool} {X : ℕ → Bool} :
    Set.ExtendsOraclePrefix σ (cantorToSet X) ↔ X ∈ PiNat.wordCylinder σ := by
  rw [extendsOraclePrefix_iff_toCantor_mem_wordCylinder, setToCantor_cantorToSet]

/-- The set oracle `X.oracle` evaluates at `n` to `Part.some (X.memBool n).toNat`. -/
theorem oracle_eq_some_toNat_memBool (X : Set ℕ) (n : ℕ) :
    X.oracle n = Part.some (X.memBool n).toNat := by
  rw [Set.oracle_apply, Set.toNat_memBool]

/-- Two subsets of `ℕ` are equal if and only if all of their finite oracle prefixes coincide. -/
theorem set_eq_iff_forall_oraclePrefix_eq {X Y : Set ℕ} :
    X = Y ↔ ∀ n : ℕ, X.oraclePrefix n = Y.oraclePrefix n := by
  refine ⟨fun h _ ↦ h ▸ rfl, fun h ↦ Set.ext fun n ↦ ?_⟩
  have hget : (X.oraclePrefix (n + 1))[n]'(by simp) = (Y.oraclePrefix (n + 1))[n]'(by simp) := by
    simp only [h (n + 1)]
  simp only [Set.getElem_oraclePrefix] at hget
  rw [← Set.memBool_eq_true_iff, ← Set.memBool_eq_true_iff, hget]

/-- A set `X` extends `σ` if and only if `σ` equals the length-`σ.length` oracle prefix of `X`. -/
theorem extendsOraclePrefix_iff_eq_oraclePrefix {σ : List Bool} {X : Set ℕ} :
    Set.ExtendsOraclePrefix σ X ↔ σ = X.oraclePrefix σ.length := by
  refine ⟨fun h ↦ List.ext_getElem (by simp) fun j hj _ ↦ ?_, fun h ↦ ?_⟩
  · rw [Set.getElem_oraclePrefix]
    exact (Set.extendsOraclePrefix_iff_memBool.mp h j hj).symm
  · rw [h]
    exact X.extendsOraclePrefix_oraclePrefix σ.length

/-- If `X` extends both `σ` and `τ` and `σ.length ≤ τ.length`, then `σ` is a prefix of `τ`. -/
theorem isPrefix_of_extendsOraclePrefix_of_length_le {σ τ : List Bool} {X : Set ℕ}
    (hσ : Set.ExtendsOraclePrefix σ X) (hτ : Set.ExtendsOraclePrefix τ X)
    (hlen : σ.length ≤ τ.length) : σ <+: τ := by
  rw [extendsOraclePrefix_iff_eq_oraclePrefix.mp hτ]
  exact hσ.isPrefix_oraclePrefix hlen

/-- Among oracle prefixes of a fixed set `X`, list prefix order matches length order. -/
theorem oraclePrefix_isPrefix_oraclePrefix_iff {X : Set ℕ} {m n : ℕ} :
    X.oraclePrefix m <+: X.oraclePrefix n ↔ m ≤ n :=
  ⟨fun h ↦ by simpa using h.length_le, fun hmn ↦
    (X.extendsOraclePrefix_oraclePrefix m).isPrefix_oraclePrefix (by simpa using hmn)⟩

/-- Preorder compatibility of `Set.ExtendsOraclePrefix` and `Set.oraclePrefix` with list prefix
order `<+:`. -/
theorem oraclePrefix_extends_preorder_compat (σ τ : List Bool) (X : Set ℕ) (m n : ℕ) :
    (σ <+: τ → Set.ExtendsOraclePrefix τ X → Set.ExtendsOraclePrefix σ X) ∧
    (Set.ExtendsOraclePrefix σ X ↔ σ = X.oraclePrefix σ.length) ∧
    (Set.ExtendsOraclePrefix σ X → Set.ExtendsOraclePrefix τ X →
      σ.length ≤ τ.length → σ <+: τ) ∧
    (X.oraclePrefix m <+: X.oraclePrefix n ↔ m ≤ n) :=
  ⟨Set.ExtendsOraclePrefix.of_isPrefix,
    extendsOraclePrefix_iff_eq_oraclePrefix,
    isPrefix_of_extendsOraclePrefix_of_length_le,
    oraclePrefix_isPrefix_oraclePrefix_iff⟩

/-- Bitwise interleaving of two finite binary prefixes, placing `σ` at even indices and `τ` at odd
indices up to `min σ.length τ.length`. -/
def interleavePrefix (σ τ : List Bool) : List Bool :=
  (σ.zip τ).flatMap fun p ↦ [p.1, p.2]

/-- Definitional unfolding of `interleavePrefix`. -/
theorem interleavePrefix_def (σ τ : List Bool) :
    interleavePrefix σ τ = (σ.zip τ).flatMap fun p ↦ [p.1, p.2] := (rfl)

/-- Interleaving with `[]` on the left yields `[]`. -/
@[simp, grind =]
theorem interleavePrefix_nil_left (τ : List Bool) : interleavePrefix [] τ = [] := by
  simp [interleavePrefix_def]

/-- Interleaving with `[]` on the right yields `[]`. -/
@[simp, grind =]
theorem interleavePrefix_nil_right (σ : List Bool) : interleavePrefix σ [] = [] := by
  simp [interleavePrefix_def]

/-- Cons-cons recursion equation for `interleavePrefix`. -/
@[simp, grind =]
theorem interleavePrefix_cons_cons (a b : Bool) (σ τ : List Bool) :
    interleavePrefix (a :: σ) (b :: τ) = a :: b :: interleavePrefix σ τ := by
  simp [interleavePrefix_def]

/-- The length of `interleavePrefix σ τ` is `2 * min σ.length τ.length`. -/
@[simp, grind =]
theorem length_interleavePrefix (σ τ : List Bool) :
    (interleavePrefix σ τ).length = 2 * min σ.length τ.length := by
  induction σ generalizing τ with
  | nil => simp
  | cons a σ ih =>
    cases τ with
    | nil => simp
    | cons b τ =>
      simp only [interleavePrefix_cons_cons, List.length_cons, ih]
      omega

/-- Even-index lookup into `interleavePrefix σ τ` recovers `σ[j]`. -/
@[simp, grind =]
theorem getElem_interleavePrefix_two_mul {σ τ : List Bool} {j : ℕ}
    (hj : 2 * j < (interleavePrefix σ τ).length) :
    (interleavePrefix σ τ)[2 * j] =
      σ[j]'(by rw [length_interleavePrefix] at hj; omega) := by
  induction σ generalizing τ j with
  | nil => simp at hj
  | cons a σ ih =>
    cases τ with
    | nil => simp at hj
    | cons b τ =>
      cases j with
      | zero => simp
      | succ j =>
        have hidx : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
        simp only [interleavePrefix_cons_cons, hidx, List.getElem_cons_succ]
        exact ih (by simp only [length_interleavePrefix, List.length_cons] at hj ⊢; omega)

/-- Odd-index lookup into `interleavePrefix σ τ` recovers `τ[j]`. -/
@[simp, grind =]
theorem getElem_interleavePrefix_two_mul_add_one {σ τ : List Bool} {j : ℕ}
    (hj : 2 * j + 1 < (interleavePrefix σ τ).length) :
    (interleavePrefix σ τ)[2 * j + 1] =
      τ[j]'(by rw [length_interleavePrefix] at hj; omega) := by
  induction σ generalizing τ j with
  | nil => simp at hj
  | cons a σ ih =>
    cases τ with
    | nil => simp at hj
    | cons b τ =>
      cases j with
      | zero => simp
      | succ j =>
        have hidx : 2 * (j + 1) + 1 = (2 * j + 1 + 1) + 1 := by omega
        simp only [interleavePrefix_cons_cons, hidx, List.getElem_cons_succ]
        exact ih (by simp only [length_interleavePrefix, List.length_cons] at hj ⊢; omega)

/-- `interleavePrefix` is monotone in both arguments with respect to list prefix order `<+:`. -/
theorem interleavePrefix_mono_prefix {σ₁ σ₂ τ₁ τ₂ : List Bool}
    (hσ : σ₁ <+: σ₂) (hτ : τ₁ <+: τ₂) :
    interleavePrefix σ₁ τ₁ <+: interleavePrefix σ₂ τ₂ := by
  induction σ₁ generalizing σ₂ τ₁ τ₂ with
  | nil => simp
  | cons a σ₁ ih =>
    cases τ₁ with
    | nil => simp
    | cons b τ₁ =>
      obtain ⟨s, rfl⟩ := hσ
      obtain ⟨t, rfl⟩ := hτ
      simp only [List.cons_append, interleavePrefix_cons_cons]
      exact List.cons_prefix_cons.mpr ⟨rfl, List.cons_prefix_cons.mpr ⟨rfl,
        ih (List.prefix_append σ₁ s) (List.prefix_append τ₁ t)⟩⟩

/-- Even-coordinate projection of a binary string `[w₀, w₁, w₂, w₃, …] ↦ [w₀, w₂, …]`. -/
def evenProjection : List Bool → List Bool
  | [] => []
  | [a] => [a]
  | a :: _ :: t => a :: evenProjection t

/-- Odd-coordinate projection of a binary string `[w₀, w₁, w₂, w₃, …] ↦ [w₁, w₃, …]`. -/
def oddProjection : List Bool → List Bool
  | [] => []
  | [_] => []
  | _ :: b :: t => b :: oddProjection t

/-- Even projection of the empty list is empty. -/
@[simp, grind =] theorem evenProjection_nil : evenProjection [] = [] := (rfl)

/-- Even projection of a singleton list `[a]` is `[a]`. -/
@[simp, grind =] theorem evenProjection_singleton (a : Bool) : evenProjection [a] = [a] := (rfl)

/-- Even projection of `a :: b :: t` prepends `a` to `evenProjection t`. -/
@[simp, grind =] theorem evenProjection_cons_cons (a b : Bool) (t : List Bool) :
    evenProjection (a :: b :: t) = a :: evenProjection t := (rfl)

/-- Odd projection of the empty list is empty. -/
@[simp, grind =] theorem oddProjection_nil : oddProjection [] = [] := (rfl)

/-- Odd projection of a singleton list `[a]` is empty. -/
@[simp, grind =] theorem oddProjection_singleton (a : Bool) : oddProjection [a] = [] := (rfl)

/-- Odd projection of `a :: b :: t` prepends `b` to `oddProjection t`. -/
@[simp, grind =] theorem oddProjection_cons_cons (a b : Bool) (t : List Bool) :
    oddProjection (a :: b :: t) = b :: oddProjection t := (rfl)

/-- Definitional characterization of `evenProjection` on `interleavePrefix` for equal lengths. -/
theorem evenProjection_interleavePrefix {σ τ : List Bool} (hlen : σ.length = τ.length) :
    evenProjection (interleavePrefix σ τ) = σ := by
  induction σ generalizing τ with
  | nil => simp
  | cons a σ ih =>
    cases τ with
    | nil => simp at hlen
    | cons b τ =>
      simp only [interleavePrefix_cons_cons, evenProjection_cons_cons]
      exact congrArg (a :: ·) (ih (by simpa using hlen))

/-- Definitional characterization of `oddProjection` on `interleavePrefix` for equal lengths. -/
theorem oddProjection_interleavePrefix {σ τ : List Bool} (hlen : σ.length = τ.length) :
    oddProjection (interleavePrefix σ τ) = τ := by
  induction σ generalizing τ with
  | nil =>
    cases τ with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a σ ih =>
    cases τ with
    | nil => simp at hlen
    | cons b τ =>
      simp only [interleavePrefix_cons_cons, oddProjection_cons_cons]
      exact congrArg (b :: ·) (ih (by simpa using hlen))

/-- Interleaving the even and odd projections of an even-length string recovers the string. -/
theorem interleavePrefix_evenProjection_oddProjection {w : List Bool} (heven : Even w.length) :
    interleavePrefix (evenProjection w) (oddProjection w) = w := by
  match w with
  | [] => simp
  | [a] =>
    obtain ⟨k, hk⟩ := heven
    simp only [List.length_singleton] at hk
    omega
  | a :: b :: t =>
    simp only [evenProjection_cons_cons, oddProjection_cons_cons, interleavePrefix_cons_cons]
    have ht : Even t.length := by
      obtain ⟨k, hk⟩ := heven
      simp only [List.length_cons] at hk
      exact ⟨k - 1, by omega⟩
    exact congrArg (a :: b :: ·) (interleavePrefix_evenProjection_oddProjection ht)

/-- The length-`2 * n` oracle prefix of the Turing join `A.turingJoin B` equals the interleaving
of the length-`n` oracle prefixes of `A` and `B`. -/
theorem oraclePrefix_turingJoin_interleave (A B : Set ℕ) (n : ℕ) :
    (A.turingJoin B).oraclePrefix (2 * n) =
      interleavePrefix (A.oraclePrefix n) (B.oraclePrefix n) := by
  refine List.ext_getElem (by simp) fun i _ hi₂ ↦ ?_
  obtain ⟨j, rfl | rfl⟩ := Nat.even_or_odd' i
  · rw [Set.getElem_oraclePrefix, getElem_interleavePrefix_two_mul hi₂, Set.getElem_oraclePrefix]
    exact Bool.eq_iff_iff.mpr <| by
      rw [Set.memBool_eq_true_iff, Set.memBool_eq_true_iff, Set.mem_turingJoin]
      simp [Nat.div2_val]
  · rw [Set.getElem_oraclePrefix, getElem_interleavePrefix_two_mul_add_one hi₂,
      Set.getElem_oraclePrefix]
    exact Bool.eq_iff_iff.mpr <| by
      rw [Set.memBool_eq_true_iff, Set.memBool_eq_true_iff, Set.mem_turingJoin]
      simp [Nat.div2_val, Nat.bodd_mul]

/-- For equal-length prefixes `σ` and `τ`, `A.turingJoin B` extends `interleavePrefix σ τ` if and
only if `A` extends `σ` and `B` extends `τ`. -/
theorem extendsOraclePrefix_interleave_turingJoin_iff {σ τ : List Bool} {A B : Set ℕ}
    (hlen : σ.length = τ.length) :
    Set.ExtendsOraclePrefix (interleavePrefix σ τ) (A.turingJoin B) ↔
      Set.ExtendsOraclePrefix σ A ∧ Set.ExtendsOraclePrefix τ B := by
  rw [extendsOraclePrefix_iff_eq_oraclePrefix, extendsOraclePrefix_iff_eq_oraclePrefix,
    extendsOraclePrefix_iff_eq_oraclePrefix, length_interleavePrefix, hlen, min_self,
    oraclePrefix_turingJoin_interleave]
  refine ⟨fun h ↦ ?_, fun ⟨hσ, hτ⟩ ↦ by rw [← hσ, ← hτ]⟩
  have hev := congrArg evenProjection h
  have hodd := congrArg oddProjection h
  rw [evenProjection_interleavePrefix hlen,
    evenProjection_interleavePrefix (by simp)] at hev
  rw [oddProjection_interleavePrefix hlen,
    oddProjection_interleavePrefix (by simp)] at hodd
  exact ⟨by simpa [hlen] using hev, hodd⟩

/-! ### 2. Prefix-extension tree compactness (König's lemma and finite-cover compactness) -/

/-- A set `X : Set ℕ` is an **infinite oracle path** through `T : Set (List Bool)` if every finite
oracle prefix `X.oraclePrefix n` belongs to `T`. -/
def IsOraclePath (T : Set (List Bool)) (X : Set ℕ) : Prop :=
  ∀ n : ℕ, X.oraclePrefix n ∈ T

/-- Definitional unfolding of `IsOraclePath`. -/
theorem isOraclePath_def (T : Set (List Bool)) (X : Set ℕ) :
    IsOraclePath T X = (∀ n : ℕ, X.oraclePrefix n ∈ T) := (rfl)

/-- Path membership characterization of `IsOraclePath`. -/
theorem isOraclePath_iff {T : Set (List Bool)} {X : Set ℕ} :
    IsOraclePath T X ↔ ∀ n : ℕ, X.oraclePrefix n ∈ T := Iff.rfl

/-- Any oracle prefix `X.oraclePrefix n` along an infinite oracle path `IsOraclePath T X` lies
in `T`. -/
theorem IsOraclePath.mem_oraclePrefix {T : Set (List Bool)} {X : Set ℕ}
    (h : IsOraclePath T X) (n : ℕ) : X.oraclePrefix n ∈ T :=
  h n

/-- `X.oraclePrefix n` coincides with `List.ofFn` applied to the first `n` coordinates of
`setToCantor X`. -/
theorem oraclePrefix_eq_ofFn_toCantor (X : Set ℕ) (n : ℕ) :
    X.oraclePrefix n = List.ofFn (fun i : Fin n ↦ setToCantor X i) := by
  refine List.ext_getElem (by simp) fun j hj _ ↦ ?_
  simp [Set.getElem_oraclePrefix, memBool_eq_toCantor]

/-- `X` is an oracle path through `T` if and only if its Cantor-space representative
`setToCantor X` lies in `Computability.infinitePaths T`. -/
theorem isOraclePath_iff_toCantor_mem_infinitePaths {T : Set (List Bool)} {X : Set ℕ} :
    IsOraclePath T X ↔ setToCantor X ∈ Computability.infinitePaths T := by
  simp only [isOraclePath_iff, Computability.mem_infinitePaths_iff, oraclePrefix_eq_ofFn_toCantor]

/-- `cantorToSet Y` is an oracle path through `T` if and only if `Y` lies in
`Computability.infinitePaths T`. -/
theorem isOraclePath_toSet_iff_mem_infinitePaths {T : Set (List Bool)} {Y : ℕ → Bool} :
    IsOraclePath T (cantorToSet Y) ↔ Y ∈ Computability.infinitePaths T := by
  simpa [setToCantor_cantorToSet] using
    (isOraclePath_iff_toCantor_mem_infinitePaths (T := T) (X := cantorToSet Y))

/-- For any `T : Set (List Bool)`, `X` is an oracle path through `T` if and only if every binary
prefix extended by `X` belongs to `T`. -/
theorem isOraclePath_iff_forall_extends {T : Set (List Bool)} {X : Set ℕ} :
    IsOraclePath T X ↔ ∀ σ : List Bool, Set.ExtendsOraclePrefix σ X → σ ∈ T := by
  refine ⟨fun h σ hσ ↦ ?_, fun h n ↦ h (X.oraclePrefix n) (X.extendsOraclePrefix_oraclePrefix n)⟩
  rw [extendsOraclePrefix_iff_eq_oraclePrefix.mp hσ]
  exact h σ.length

/-- The binary tree of all prefixes (of arbitrary length) whose even coordinates agree with
membership in `Z : Set ℕ`; its even-length nodes are precisely the Friedberg `Z`-admissible
strings. -/
def friedbergPrefixTree (Z : Set ℕ) : Set (List Bool) :=
  {σ : List Bool | ∀ j (hj : 2 * j < σ.length), (σ[2 * j] = true ↔ j ∈ Z)}

/-- Definitional unfolding of `friedbergPrefixTree`. -/
theorem friedbergPrefixTree_def (Z : Set ℕ) :
    friedbergPrefixTree Z =
      {σ : List Bool | ∀ j (hj : 2 * j < σ.length), (σ[2 * j] = true ↔ j ∈ Z)} := (rfl)

/-- Membership characterization for `friedbergPrefixTree`. -/
theorem mem_friedbergPrefixTree_iff {Z : Set ℕ} {σ : List Bool} :
    σ ∈ friedbergPrefixTree Z ↔ ∀ j (hj : 2 * j < σ.length), (σ[2 * j] = true ↔ j ∈ Z) := Iff.rfl

/-- The empty prefix `[]` belongs to `friedbergPrefixTree Z` for every `Z : Set ℕ`. -/
@[simp]
theorem nil_mem_friedbergPrefixTree (Z : Set ℕ) : [] ∈ friedbergPrefixTree Z := by
  intro j hj
  simp at hj

/-- `friedbergPrefixTree Z` is a binary tree (`Computability.IsBinaryTree`) for every
`Z : Set ℕ`. -/
theorem isBinaryTree_friedbergPrefixTree (Z : Set ℕ) :
    Computability.IsBinaryTree (friedbergPrefixTree Z) := by
  refine Computability.isBinaryTree_iff.mpr fun σ τ hστ hτ j hj ↦ ?_
  rw [hστ.getElem hj]
  exact hτ j (hj.trans_le hστ.length_le)

/-- Friedberg `Z`-admissibility is equivalent to even length plus membership in
`friedbergPrefixTree Z`. -/
theorem isAdmissible_iff_even_and_mem_friedbergPrefixTree {Z : Set ℕ} {σ : List Bool} :
    TauCeti.FriedbergJump.IsAdmissible Z σ ↔ Even σ.length ∧ σ ∈ friedbergPrefixTree Z :=
  TauCeti.FriedbergJump.isAdmissible_iff

/-- For every `Z : Set ℕ`, `Z.turingJoin ∅` is an infinite oracle path through
`friedbergPrefixTree Z`. -/
theorem isOraclePath_friedbergPrefixTree_turingJoin_empty (Z : Set ℕ) :
    IsOraclePath (friedbergPrefixTree Z) (Z.turingJoin ∅) := by
  intro n j hj
  rw [Set.getElem_oraclePrefix, Set.memBool_eq_true_iff, Set.mem_turingJoin]
  simp [Nat.div2_val]

/-- The finite binary tree `{[], [false]}` has no infinite oracle path. -/
theorem exists_finite_binaryTree_no_oraclePath :
    ∃ T : Set (List Bool),
      Computability.IsBinaryTree T ∧ T.Finite ∧ ¬ ∃ X : Set ℕ, IsOraclePath T X := by
  refine ⟨{[], [false]}, Computability.isBinaryTree_iff.mpr ?_,
    (Set.finite_singleton [false]).insert [], ?_⟩
  · intro σ τ hστ hτ
    rcases hτ with rfl | rfl
    · exact Or.inl (List.prefix_nil.mp hστ)
    · cases σ with
      | nil => exact Or.inl rfl
      | cons b σ' =>
        have hlen := hστ.length_le
        simp only [List.length_cons, List.length_nil] at hlen
        have hnil : σ' = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hnil
        have hb : b = false := by simpa using hστ.getElem (i := 0) (by simp)
        exact Or.inr (by simp [hb])
  · rintro ⟨X, hX⟩
    have h2 := hX 2
    rcases h2 with h | h <;> have hlen := congrArg List.length h <;> simp at hlen

/-- Every binary oracle cylinder `{X : ℕ → Bool | Set.ExtendsOraclePrefix σ (cantorToSet X)}` is
compact in Cantor space `ℕ → Bool`. -/
theorem isCompact_oracleCylinder (σ : List Bool) :
    IsCompact {X : ℕ → Bool | Set.ExtendsOraclePrefix σ (cantorToSet X)} := by
  have heq : {X : ℕ → Bool | Set.ExtendsOraclePrefix σ (cantorToSet X)} =
      PiNat.wordCylinder σ := by
    ext X
    exact extendsOraclePrefix_toSet_iff_mem_wordCylinder
  rw [heq]
  exact (PiNat.isClosed_wordCylinder σ).isCompact

/-- The path space `{X : ℕ → Bool | IsOraclePath T (cantorToSet X)}` of any `T : Set (List Bool)`
is compact in Cantor space `ℕ → Bool`. -/
theorem isCompact_treePaths (T : Set (List Bool)) :
    IsCompact {X : ℕ → Bool | IsOraclePath T (cantorToSet X)} := by
  have heq : {X : ℕ → Bool | IsOraclePath T (cantorToSet X)} = Computability.infinitePaths T := by
    ext Y
    exact isOraclePath_toSet_iff_mem_infinitePaths
  rw [heq]
  exact Computability.isCompact_infinitePaths T

private lemma finite_listBool_length_eq (k : ℕ) : {σ : List Bool | σ.length = k}.Finite :=
  (allBinaryWords k).finite_toSet.subset fun _ hσ ↦ mem_allBinaryWords_iff.mpr hσ

private lemma finite_listBool_length_lt (N : ℕ) : {σ : List Bool | σ.length < N}.Finite := by
  have heq : {σ : List Bool | σ.length < N} =
      ⋃ k ∈ Finset.range N, {σ : List Bool | σ.length = k} := by
    ext σ
    simp
  rw [heq]
  exact (Finset.finite_toSet (Finset.range N)).biUnion fun k _ ↦ finite_listBool_length_eq k

/-- **König's lemma for binary oracle prefix trees**: every infinite binary tree admits an infinite
oracle path. -/
theorem exists_oraclePath_of_infinite_tree {T : Set (List Bool)}
    (hT : Computability.IsBinaryTree T) (hinf : T.Infinite) : ∃ X : Set ℕ, IsOraclePath T X := by
  obtain ⟨Y, hY⟩ := hT.nonempty_infinitePaths hinf
  exact ⟨cantorToSet Y, isOraclePath_toSet_iff_mem_infinitePaths.mpr hY⟩

/-- **König's lemma (level form) for binary oracle prefix trees**: a binary tree containing nodes of
every finite length admits an infinite oracle path. -/
theorem exists_oraclePath_of_forall_length {T : Set (List Bool)}
    (hT : Computability.IsBinaryTree T) (hall : ∀ n : ℕ, ∃ σ ∈ T, σ.length = n) :
    ∃ X : Set ℕ, IsOraclePath T X := by
  refine exists_oraclePath_of_infinite_tree hT fun hfin ↦ ?_
  have hbdd : ∃ N : ℕ, ∀ σ ∈ T, σ.length < N := by
    refine ⟨hfin.toFinset.sup List.length + 1, fun σ hσ ↦ ?_⟩
    exact Nat.lt_succ_of_le (Finset.le_sup (f := List.length) (hfin.mem_toFinset.mpr hσ))
  obtain ⟨N, hN⟩ := hbdd
  obtain ⟨σ, hσT, hlen⟩ := hall N
  exact absurd (hN σ hσT) (by omega)

/-- **Fan / compactness theorem for binary oracle prefix trees**: a well-founded binary tree
(admitting no infinite oracle path) has uniformly bounded string length. -/
theorem exists_length_bound_of_no_oraclePath {T : Set (List Bool)}
    (hT : Computability.IsBinaryTree T) (hno : ¬ ∃ X : Set ℕ, IsOraclePath T X) :
    ∃ N : ℕ, ∀ σ ∈ T, σ.length < N := by
  by_contra h
  push Not at h
  refine hno (exists_oraclePath_of_forall_length hT fun n ↦ ?_)
  obtain ⟨τ, hτT, hnle⟩ := h n
  exact ⟨τ.take n, Computability.isBinaryTree_iff.mp hT (List.take_prefix n τ) hτT,
    by simp [hnle]⟩

/-- Every binary tree admitting no infinite oracle path is finite. -/
theorem finite_of_no_oraclePath {T : Set (List Bool)} (hT : Computability.IsBinaryTree T)
    (hno : ¬ ∃ X : Set ℕ, IsOraclePath T X) : T.Finite := by
  obtain ⟨N, hN⟩ := exists_length_bound_of_no_oraclePath hT hno
  exact (finite_listBool_length_lt N).subset hN

/-- **Finite-cover compactness for oracle prefixes**: if a family `C` of binary prefixes covers
every subset `X : Set ℕ`, then some finite subfamily `F ⊆ C` already covers every `X : Set ℕ`. -/
theorem exists_finset_oraclePrefix_cover {C : Set (List Bool)}
    (hC : ∀ X : Set ℕ, ∃ σ ∈ C, Set.ExtendsOraclePrefix σ X) :
    ∃ F : Finset (List Bool), (F : Set (List Bool)) ⊆ C ∧
      ∀ X : Set ℕ, ∃ σ ∈ F, Set.ExtendsOraclePrefix σ X := by
  have hcov : (Set.univ : Set (ℕ → Bool)) ⊆ ⋃ σ ∈ C, PiNat.wordCylinder σ := by
    intro Y _
    obtain ⟨σ, hσC, hσY⟩ := hC (cantorToSet Y)
    exact Set.mem_biUnion hσC (extendsOraclePrefix_toSet_iff_mem_wordCylinder.mp hσY)
  obtain ⟨S, hSC, hS_fin, hScov⟩ := isCompact_univ.elim_finite_subcover_image
    (fun σ _ ↦ PiNat.isOpen_wordCylinder σ) hcov
  refine ⟨hS_fin.toFinset, fun σ hσ ↦ hSC (hS_fin.mem_toFinset.mp hσ), fun X ↦ ?_⟩
  have hmem : setToCantor X ∈ ⋃ σ ∈ S, PiNat.wordCylinder σ := hScov (Set.mem_univ _)
  obtain ⟨σ, hσS, hσX⟩ := Set.mem_iUnion₂.mp hmem
  exact ⟨σ, hS_fin.mem_toFinset.mpr hσS, extendsOraclePrefix_iff_toCantor_mem_wordCylinder.mpr hσX⟩

/-! ### 3. Closure of `Computability.ComputablyDominated` -/

/-- Every computably dominated function is dominated pointwise by a monotone computable function. -/
theorem computablyDominated_exists_mono {g : ℕ → ℕ} (hg : Computability.ComputablyDominated g) :
    ∃ m : ℕ → ℕ, Computable m ∧ Monotone m ∧ ∀ x : ℕ, g x ≤ m x := by
  obtain ⟨f, hf, hgf⟩ := hg
  let m : ℕ → ℕ := fun n ↦ Nat.rec (motive := fun _ ↦ ℕ) (f 0) (fun k acc ↦ max acc (f (k + 1))) n
  have hm_comp : Computable m :=
    Computable.nat_rec Computable.id (Computable.const (f 0))
      (Primrec.nat_max.to_comp.comp (Computable.snd.comp Computable.snd)
        (hf.comp (Computable.succ.comp (Computable.fst.comp Computable.snd)))).to₂
  have hm_mono : Monotone m := monotone_nat_of_le_succ fun k ↦ le_max_left _ _
  have hfm : ∀ x : ℕ, f x ≤ m x := fun x ↦ by
    cases x with
    | zero => exact le_rfl
    | succ k => exact le_max_right _ _
  exact ⟨m, hm_comp, hm_mono, fun x ↦ (hgf x).trans (hfm x)⟩

/-- `Computability.ComputablyDominated` is closed under function composition. -/
theorem computablyDominated_comp {f g : ℕ → ℕ}
    (hf : Computability.ComputablyDominated f) (hg : Computability.ComputablyDominated g) :
    Computability.ComputablyDominated (f ∘ g) := by
  obtain ⟨mf, hmf, hmf_mono, hfle⟩ := computablyDominated_exists_mono hf
  obtain ⟨mg, hmg, hgle⟩ := hg
  exact ⟨mf ∘ mg, hmf.comp hmg, fun x ↦ (hfle (g x)).trans (hmf_mono (hgle x))⟩

/-- `Computability.ComputablyDominated` is closed under taking prefix maxima over `0, …, n`. -/
theorem computablyDominated_prefixMax {g : ℕ → ℕ} (hg : Computability.ComputablyDominated g) :
    Computability.ComputablyDominated
      (fun n : ℕ ↦ (List.range (n + 1)).foldr (fun i acc ↦ max (g i) acc) 0) := by
  obtain ⟨m, hm, hm_mono, hgm⟩ := computablyDominated_exists_mono hg
  refine ⟨m, hm, fun n ↦ ?_⟩
  have hfold : ∀ l : List ℕ, (∀ i ∈ l, g i ≤ m n) →
      l.foldr (fun i acc ↦ max (g i) acc) 0 ≤ m n := by
    intro l
    induction l with
    | nil => intro _; exact Nat.zero_le _
    | cons a t ih =>
      intro hall
      exact max_le (hall a List.mem_cons_self)
        (ih fun i hi ↦ hall i (List.mem_cons_of_mem a hi))
  exact hfold (List.range (n + 1)) fun i hi ↦
    (hgm i).trans (hm_mono (Nat.lt_succ_iff.mp (List.mem_range.mp hi)))

private lemma nat_pair_le_max_succ_sq (a b : ℕ) :
    Nat.pair a b ≤ (max a b + 1) * (max a b + 1) := by
  rw [Nat.pair]
  split_ifs with h
  · have hmax : max a b = b := max_eq_right (le_of_lt h)
    rw [hmax]
    nlinarith
  · have hmax : max a b = a := max_eq_left (not_lt.mp h)
    rw [hmax]
    nlinarith

/-- `Computability.ComputablyDominated` is closed under Cantor pairing `Nat.pair`. -/
theorem computablyDominated_pair {f g : ℕ → ℕ}
    (hf : Computability.ComputablyDominated f) (hg : Computability.ComputablyDominated g) :
    Computability.ComputablyDominated (fun x ↦ Nat.pair (f x) (g x)) := by
  obtain ⟨mf, hmf, hfle⟩ := hf
  obtain ⟨mg, hmg, hgle⟩ := hg
  let u : ℕ → ℕ := fun x ↦ max (mf x) (mg x) + 1
  have hu : Computable u :=
    Computable.succ.comp (Primrec.nat_max.to_comp.comp hmf hmg)
  refine ⟨fun x ↦ u x * u x, Primrec.nat_mul.to_comp.comp hu hu, fun x ↦ ?_⟩
  have hmax : max (f x) (g x) + 1 ≤ u x := Nat.succ_le_succ (max_le_max (hfle x) (hgle x))
  exact (nat_pair_le_max_succ_sq (f x) (g x)).trans (Nat.mul_le_mul hmax hmax)

/-- `Computability.ComputablyDominated` is closed under parity interleaving of two sequences. -/
theorem computablyDominated_interleave {f g : ℕ → ℕ}
    (hf : Computability.ComputablyDominated f) (hg : Computability.ComputablyDominated g) :
    Computability.ComputablyDominated (fun n ↦ bif n.bodd then g n.div2 else f n.div2) := by
  obtain ⟨mf, hmf, hfle⟩ := hf
  obtain ⟨mg, hmg, hgle⟩ := hg
  refine ⟨fun n ↦ bif n.bodd then mg n.div2 else mf n.div2,
    Computable.cond Computable.nat_bodd (hmg.comp Computable.nat_div2)
      (hmf.comp Computable.nat_div2), fun n ↦ ?_⟩
  cases h : n.bodd
  · simpa [h] using hfle n.div2
  · simpa [h] using hgle n.div2

/-- The `{0, 1}`-valued indicator function of any subset `A : Set ℕ` is computably dominated. -/
theorem computablyDominated_indicator (A : Set ℕ) :
    Computability.ComputablyDominated (A.indicator (1 : ℕ → ℕ)) :=
  ⟨fun _ ↦ 1, Computable.const 1, fun x ↦ by by_cases hx : x ∈ A <;> simp [hx]⟩

/-! ### 4. Hyperimmune-free degrees, downward closure, joins, jumps, and minimality -/

/-- Downward closure of hyperimmune-freedom among total Turing degrees. -/
theorem hyperimmuneFree_closed_downward {d₁ d₂ : TuringDegree} (hd₁ : d₁.IsTotal)
    (hle : d₁ ≤ d₂) (hd₂ : d₂.IsHyperimmuneFree) : d₁.IsHyperimmuneFree :=
  hd₂.mono hd₁ hle

/-- If two sets both lie below a common hyperimmune-free Turing degree `d`, then their Turing join
`A.turingJoin B` also has hyperimmune-free Turing degree. -/
theorem hyperimmuneFree_ofSet_turingJoin_of_le {d : TuringDegree} (hd : d.IsHyperimmuneFree)
    {A B : Set ℕ} (hA : TuringDegree.ofSet A ≤ d) (hB : TuringDegree.ofSet B ≤ d) :
    (TuringDegree.ofSet (A.turingJoin B)).IsHyperimmuneFree := by
  rw [TuringDegree.ofSet_turingJoin]
  exact hyperimmuneFree_closed_downward
    ((TuringDegree.isTotal_ofSet A).sup (TuringDegree.isTotal_ofSet B)) (sup_le hA hB) hd

/-- Any total function computable from the Turing join of two sets below a common
hyperimmune-free Turing degree `d` is computably dominated. -/
theorem hyperimmuneFree_join_computablyDominated {d : TuringDegree} (hd : d.IsHyperimmuneFree)
    {A B : Set ℕ} (hA : TuringDegree.ofSet A ≤ d) (hB : TuringDegree.ofSet B ≤ d)
    {g : ℕ → ℕ} (hg : ComputableIn {(A.turingJoin B).oracle} g) :
    Computability.ComputablyDominated g :=
  (hyperimmuneFree_ofSet_turingJoin_of_le hd hA hB).computablyDominated
    (TuringDegree.ofFun_le_ofSet_iff.mpr hg)

/-- Joining a hyperimmune-free set with a computable set on the right preserves
hyperimmune-freedom. -/
theorem hyperimmuneFree_ofSet_turingJoin_of_computable_right {A B : Set ℕ}
    (hA : (TuringDegree.ofSet A).IsHyperimmuneFree) (hB : ComputablePred (· ∈ B)) :
    (TuringDegree.ofSet (A.turingJoin B)).IsHyperimmuneFree :=
  hyperimmuneFree_ofSet_turingJoin_of_le hA le_rfl
    (by rw [TuringDegree.ofSet_eq_bot_iff.mpr hB]; exact bot_le)

/-- Joining a computable set on the left with a hyperimmune-free set preserves
hyperimmune-freedom. -/
theorem hyperimmuneFree_ofSet_turingJoin_of_computable_left {A B : Set ℕ}
    (hA : ComputablePred (· ∈ A)) (hB : (TuringDegree.ofSet B).IsHyperimmuneFree) :
    (TuringDegree.ofSet (A.turingJoin B)).IsHyperimmuneFree :=
  hyperimmuneFree_ofSet_turingJoin_of_le hB
    (by rw [TuringDegree.ofSet_eq_bot_iff.mpr hA]; exact bot_le) le_rfl

/-- No Turing jump `Z.jump` has hyperimmune-free Turing degree. -/
theorem not_isHyperimmuneFree_ofSet_jump (Z : Set ℕ) :
    ¬ (TuringDegree.ofSet Z.jump).IsHyperimmuneFree := fun h ↦ by
  have hle : TuringDegree.halting ≤ TuringDegree.ofSet Z.jump := by
    simpa only [TuringDegree.isTotal_ofSet_jump] using
      TuringDegree.halting_le_jump (TuringDegree.isTotal_ofSet Z)
  exact TuringDegree.not_isHyperimmuneFree_halting
    (hyperimmuneFree_closed_downward TuringDegree.isTotal_halting hle h)

/-- In particular, the jump of any Friedberg jump-inversion limit set is not hyperimmune-free. -/
theorem not_isHyperimmuneFree_limitSet_jump (Z C : Set ℕ) :
    ¬ (TuringDegree.ofSet (TauCeti.FriedbergJump.limitSet Z C).jump).IsHyperimmuneFree :=
  not_isHyperimmuneFree_ofSet_jump (TauCeti.FriedbergJump.limitSet Z C)

/-- No Turing jump `ofSet Z.jump` lies below a minimal Turing degree `d`. -/
theorem not_jump_le_of_isMinimal {d : TuringDegree} (hd : d.IsMinimal) (Z : Set ℕ) :
    ¬ TuringDegree.ofSet Z.jump ≤ d := fun hle ↦ by
  have hhalt_le : TuringDegree.halting ≤ d := by
    refine le_trans ?_ hle
    simpa only [TuringDegree.isTotal_ofSet_jump] using
      TuringDegree.halting_le_jump (TuringDegree.isTotal_ofSet Z)
  have heq : TuringDegree.halting = d :=
    hd.eq_of_bot_lt_of_le TuringDegree.isTotal_halting TuringDegree.bot_lt_halting hhalt_le
  exact TuringDegree.not_isMinimal_halting (heq.symm ▸ hd)

/-! ### 5. Jockusch's truth-table equivalence criterion for hyperimmune-free degrees -/

private lemma computableIn_evaln_setAnswers (A : Set ℕ) (c : Code) :
    ComputableIn {A.oracle}
      (fun p : ℕ ↦ Code.evaln (Code.setAnswers A) p.unpair.2 c p.unpair.1) := by
  have hσ : ComputableIn₂ {A.oracle} (fun (_ : ℕ) (z : ℕ) ↦ A.indicator (1 : ℕ → ℕ) z) :=
    A.computableIn_indicator.comp ComputableIn.snd
  have heval := Code.computableIn_evaln hσ
  have harg : ComputableIn {A.oracle}
      (fun p : ℕ ↦ (0, p.unpair.2, c, p.unpair.1)) :=
    (ComputableIn.const 0).pair <|
      ((Primrec.snd.comp Primrec.unpair).computableIn).pair <|
        (ComputableIn.const c).pair (Primrec.fst.comp Primrec.unpair).computableIn
  refine (heval.comp harg).of_eq fun p ↦ congrArg Part.some ?_
  have hset : (fun z ↦ some (A.indicator (1 : ℕ → ℕ) z)) = Code.setAnswers A :=
    funext fun z ↦ (Code.setAnswers_apply A z).symm
  rw [hset]

private lemma computableIn_find_evaln_fuel {A : Set ℕ} {c : Code}
    (hdom : ∀ n : ℕ, ∃ k : ℕ, (Code.evaln (Code.setAnswers A) k c n).isSome = true) :
    ComputableIn {A.oracle} (fun n : ℕ ↦ Nat.find (hdom n)) := by
  have hcond : ComputableIn {A.oracle}
      (fun p : ℕ ↦ cond (Code.evaln (Code.setAnswers A) p.unpair.2 c p.unpair.1).isSome 0 1) :=
    (Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)).computableIn.comp
      (Primrec.option_isSome.computableIn.comp (computableIn_evaln_setAnswers A c))
  have hcond_nat : Nat.RecursiveIn {A.oracle}
      (fun p : ℕ ↦
        Part.some (cond (Code.evaln (Code.setAnswers A) p.unpair.2 c p.unpair.1).isSome 0 1)) :=
    Nat.RecursiveIn.of_eq hcond fun p ↦ by simp
  have hrfind := (Nat.RecursiveIn.rfind' hcond_nat).comp_primrec
    (Primrec.nat_iff.mp (Primrec₂.natPair.comp Primrec.id (Primrec.const 0)))
  refine Nat.RecursiveIn.of_eq hrfind fun n ↦ ?_
  have hgoal : (Nat.rfind fun k ↦
      (fun m ↦ decide (m = 0)) <$>
        Part.some (cond (Code.evaln (Code.setAnswers A) (k + 0) c n).isSome 0 1)).map (· + 0) =
      Part.some (Nat.find (hdom n)) := by
    rw [Part.eq_some_iff]
    have hmem : Nat.find (hdom n) ∈ Nat.rfind fun k ↦
        (fun m ↦ decide (m = 0)) <$>
          Part.some (cond (Code.evaln (Code.setAnswers A) (k + 0) c n).isSome 0 1) := by
      refine Nat.mem_rfind.mpr ⟨?_, ?_⟩
      · simp [Nat.find_spec (hdom n)]
      · intro m hm
        have hfalse : (Code.evaln (Code.setAnswers A) m c n).isSome = false :=
          Bool.eq_false_iff.mpr (Nat.find_min (hdom n) hm)
        simp [hfalse]
    have hmap := Part.mem_map (· + 0) hmem
    rwa [Nat.add_zero] at hmap
  simpa [Nat.unpaired, Nat.unpair_pair] using hgoal

/-- **Jockusch (1969), forward direction**: if `A` has hyperimmune-free Turing degree, then every
set `B` Turing reducible to `A` is already truth-table reducible to `A`. -/
theorem truthTableReducible_of_turingReducible_of_isHyperimmuneFree {A B : Set ℕ}
    (hA : (TuringDegree.ofSet A).IsHyperimmuneFree) (hBA : B.oracle ≤ᵀ A.oracle) :
    TruthTableReducible B A := by
  -- Step 1: Extract an oracle code `c` for `B` from `A` and form the minimal halting fuel.
  obtain ⟨c, hc⟩ := Code.turingReducible_iff_exists_code.mp hBA
  have hdom : ∀ n : ℕ, ∃ k : ℕ, (Code.evaln (Code.setAnswers A) k c n).isSome = true := by
    intro n
    have hmem : B.indicator (1 : ℕ → ℕ) n ∈ Code.eval A.oracle c n := by
      rw [hc, Set.oracle_apply]; exact Part.mem_some _
    obtain ⟨k, d, hd, -⟩ := Code.exists_evaln_eq_some_of_mem_eval
      (σ := Code.setAnswers A) (fun z y hy ↦ by
        rw [Set.oracle_apply, Part.mem_some_iff] at hy
        rw [Code.setAnswers_apply, hy]) hmem
    exact ⟨k, by simp [hd]⟩
  have ht_comp : ComputableIn {A.oracle} (fun n : ℕ ↦ Nat.find (hdom n)) :=
    computableIn_find_evaln_fuel hdom
  -- Step 2: Dominate the minimal halting fuel by a total computable bound `m`.
  obtain ⟨m, hm_comp, htm⟩ := hA.computablyDominated (TuringDegree.ofFun_le_ofSet_iff.mpr ht_comp)
  -- Step 3: Package bounded `evaln` evaluation into a total truth-table functional `Φ`.
  let q : ℕ → List ℕ := fun n ↦ List.range (m n)
  let e : ℕ → List Bool → Bool := fun n bs ↦
    Option.casesOn
      (Code.evaln (fun z ↦ (bs.map fun b : Bool ↦ cond b (1 : ℕ) 0)[z]?) (m n) c n)
      false fun d ↦ decide (d.output = 1)
  have hlist : Computable (fun p : ℕ × List Bool ↦ p.2.map fun b : Bool ↦ cond b (1 : ℕ) 0) :=
    (Primrec.list_map Primrec.snd
      (Primrec.cond Primrec.snd (Primrec.const 1) (Primrec.const 0)).to₂).to_comp
  have he : Computable₂ e :=
    (Computable.option_casesOn
      (Code.primrec_evaln_list.to_comp.comp <| hlist.pair <|
        (hm_comp.comp Computable.fst).pair <| (Computable.const c).pair Computable.fst)
      (Computable.const false)
      ((Primrec.eq.comp (Code.Halt.primrec_output.comp Primrec.snd)
        (Primrec.const 1)).decide.to_comp).to₂).to₂
  let Φ : (ℕ → Bool) → (ℕ → Bool) := fun Y n ↦ e n ((q n).map Y)
  have hΦ : IsTTFunctional Φ :=
    isTTFunctional_iff_exists_queries.mpr
      ⟨q, e, Primrec.list_range.to_comp.comp hm_comp, he, fun _ _ ↦ rfl⟩
  -- Step 4: Verify `Φ (setToCantor A) = setToCantor B` and apply Nerode's theorem.
  have hΦA : Φ (setToCantor A) = setToCantor B := by
    ext n
    obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp (Nat.find_spec (hdom n))
    have hdm : Code.evaln (Code.setAnswers A) (m n) c n = some d :=
      Code.evaln_mono (htm n) hd
    have hrun : Code.evaln
        (fun z ↦ (((q n).map (setToCantor A)).map fun b : Bool ↦ cond b (1 : ℕ) 0)[z]?)
        (m n) c n = some d := by
      have hmap : ((q n).map (setToCantor A)).map (fun b : Bool ↦ cond b (1 : ℕ) 0) =
          (List.range (m n)).map (fun z ↦ A.indicator (1 : ℕ → ℕ) z) := by
        simp only [q, List.map_map]
        refine List.map_congr_left fun z _ ↦ ?_
        simp only [Function.comp_apply]
        by_cases hz : z ∈ A <;> simp [hz]
      rw [hmap, Code.evaln_range_map]
      have hset : (fun z ↦ some (A.indicator (1 : ℕ → ℕ) z)) = Code.setAnswers A :=
        funext fun z ↦ (Code.setAnswers_apply A z).symm
      rw [hset, hdm]
    have hout : d.output ∈ B.oracle n := by
      rw [← hc]
      exact Code.evaln_sound hdm fun z _ y hy ↦ by
        rw [Code.setAnswers_apply, Option.some.injEq] at hy
        rw [Set.oracle_apply, hy]
        exact Part.mem_some _
    rw [Set.oracle_apply, Part.mem_some_iff] at hout
    dsimp only [Φ, e]
    rw [hrun]
    dsimp only
    rw [hout]
    by_cases hn : n ∈ B
    · simp [hn]
    · simp only [Set.indicator_of_notMem hn]
      exact (Bool.eq_false_iff.mpr (by simp [hn])).symm
  rw [← cantorToSet_setToCantor A, ← cantorToSet_setToCantor B]
  exact truthTableReducible_cantorToSet_iff_exists_isTTFunctional.mpr ⟨Φ, hΦ, hΦA⟩

/-- Above a hyperimmune-free set `A`, Turing reducibility to `A` coincides with truth-table
reducibility to `A`. -/
theorem turingReducible_iff_truthTableReducible_of_isHyperimmuneFree {A B : Set ℕ}
    (hA : (TuringDegree.ofSet A).IsHyperimmuneFree) :
    B.oracle ≤ᵀ A.oracle ↔ TruthTableReducible B A :=
  ⟨truthTableReducible_of_turingReducible_of_isHyperimmuneFree hA,
    TruthTableReducible.turingReducible_oracle⟩

/-- For a hyperimmune-free set `A`, Turing equivalence with `A` coincides with truth-table
equivalence with `A`. -/
theorem turingEquivalent_iff_truthTableEquivalent_of_isHyperimmuneFree {A B : Set ℕ}
    (hA : (TuringDegree.ofSet A).IsHyperimmuneFree) :
    B.oracle ≡ᵀ A.oracle ↔ TruthTableEquivalent B A := by
  refine ⟨fun h ↦ ?_, TruthTableEquivalent.turingEquivalent_oracle⟩
  have hB : (TuringDegree.ofSet B).IsHyperimmuneFree :=
    (TuringDegree.ofSet_eq_ofSet_iff.mpr h).symm ▸ hA
  exact ⟨truthTableReducible_of_turingReducible_of_isHyperimmuneFree hA h.1,
    truthTableReducible_of_turingReducible_of_isHyperimmuneFree hB h.2⟩

/-- Any two sets sharing a hyperimmune-free Turing degree also share the same truth-table
degree. -/
theorem truthTableDegree_eq_of_turingDegree_eq_of_isHyperimmuneFree {A B : Set ℕ}
    (hA : (TuringDegree.ofSet A).IsHyperimmuneFree)
    (heq : TuringDegree.ofSet B = TuringDegree.ofSet A) :
    TruthTableDegree.ofSet B = TruthTableDegree.ofSet A :=
  TruthTableDegree.ofSet_eq_ofSet_iff.mpr <|
    (turingEquivalent_iff_truthTableEquivalent_of_isHyperimmuneFree hA).mp
      (TuringDegree.ofSet_eq_ofSet_iff.mp heq)

/-- Every computable set `A : Set ℕ` has hyperimmune-free Turing degree and satisfies the
truth-table collapse property `∀ B, B ≤ᵀ A → B ≤ₜₜ A`. -/
theorem isHyperimmuneFree_and_truthTableReducible_of_computable {A : Set ℕ}
    (hA : ComputablePred (· ∈ A)) :
    (TuringDegree.ofSet A).IsHyperimmuneFree ∧
      ∀ B : Set ℕ, B.oracle ≤ᵀ A.oracle → TruthTableReducible B A := by
  have hHIF : (TuringDegree.ofSet A).IsHyperimmuneFree := by
    rw [TuringDegree.ofSet_eq_bot_iff.mpr hA]
    exact TuringDegree.isHyperimmuneFree_bot
  exact ⟨hHIF, fun _ hBA ↦ truthTableReducible_of_turingReducible_of_isHyperimmuneFree hHIF hBA⟩

-- Concrete example: the set `{n : ℕ | Even n}` of even numbers is hyperimmune-free and
-- satisfies the truth-table collapse property.
example :
    (TuringDegree.ofSet {n : ℕ | Even n}).IsHyperimmuneFree ∧
      ∀ B : Set ℕ, B.oracle ≤ᵀ ({n : ℕ | Even n} : Set ℕ).oracle →
        TruthTableReducible B {n : ℕ | Even n} := by
  have hpred : ComputablePred (· ∈ ({n : ℕ | Even n} : Set ℕ)) := by
    have hcomp : Computable (fun n : ℕ ↦ decide (n % 2 = 0)) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.id (Primrec.const 2))
        (Primrec.const 0)).decide.to_comp
    refine (hcomp.of_eq fun n ↦ ?_).computablePred
    simp [Nat.even_iff]
  exact isHyperimmuneFree_and_truthTableReducible_of_computable hpred

private def decodeListNat (u : ℕ) : List ℕ :=
  (Encodable.decode (α := List ℕ) u).getD []

private lemma primrec_decodeListNat : Primrec decodeListNat :=
  Primrec.option_getD.comp Primrec.decode (Primrec.const [])

private lemma decodeListNat_encode (qs : List ℕ) : decodeListNat (Encodable.encode qs) = qs := by
  simp [decodeListNat]

private lemma computable_list_all_bool {α β : Type*} [Primcodable α] [Primcodable β] [Inhabited β]
    {f : α → List β} {p : α → β → Bool} (hf : Computable f) (hp : Computable₂ p) :
    Computable (fun a ↦ (f a).all (p a)) := by
  have hstep : ComputableIn₂ (∅ : Set (ℕ →. ℕ)) (fun a i ↦ p a ((f a).getD i default)) :=
    hp.computableIn.comp (ComputableIn.fst.pair ((Primrec.list_getD default).computableIn.comp
      ((hf.computableIn.comp ComputableIn.fst).pair ComputableIn.snd)))
  have hmap : Computable (fun a ↦ (f a).map (p a)) :=
    recursiveIn_empty_iff.mp (((ComputableIn₂.list_range_map hstep).comp
      (ComputableIn.id.pair (Primrec.list_length.computableIn.comp hf.computableIn))).of_eq
      fun a ↦ congrArg Part.some (List.ext_getElem (by simp) fun i _ h₂ ↦ by
        simp [List.getD_eq_getElem?_getD, show i < (f a).length by simpa using h₂]))
  have hall : Primrec (fun l : List Bool ↦ l.all id) :=
    (Primrec.list_foldr Primrec.id (Primrec.const true)
      (Primrec.and.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂).of_eq
      fun l ↦ by induction l with | nil => rfl | cons _ _ ih => simp [← ih]
  exact (hall.to_comp.comp hmap).of_eq fun _ ↦ by simp [List.all_map]

private lemma exists_computable_find_bool {p : ℕ → ℕ → Bool} (hp : Computable₂ p)
    (hex : ∀ k : ℕ, ∃ s : ℕ, p k s = true) :
    ∃ m : ℕ → ℕ, Computable m ∧ ∀ k : ℕ, p k (m k) = true :=
  ⟨fun k ↦ Nat.find (hex k),
    (Partrec.rfind hp.partrec₂).of_eq_tot fun k ↦ Nat.mem_rfind.mpr
      ⟨Part.mem_some_iff.mpr (Nat.find_spec (hex k)).symm,
        fun {_} hs ↦ Part.mem_some_iff.mpr (Bool.eq_false_iff.mpr (Nat.find_min (hex k) hs)).symm⟩,
    fun k ↦ Nat.find_spec (hex k)⟩

private lemma exists_uniform_evaln_list {c : Nat.Partrec.Code} {n : ℕ}
    (htot : ∀ bs : List Bool, (c.eval (Nat.pair n (Encodable.encode bs))).Dom) :
    ∀ L : List (List Bool),
      ∃ s : ℕ, ∀ bs ∈ L, (c.evaln s (Nat.pair n (Encodable.encode bs))).isSome = true
  | [] => ⟨0, fun _ h ↦ absurd h List.not_mem_nil⟩
  | bs :: t => by
    obtain ⟨s₁, hs₁⟩ := exists_uniform_evaln_list htot t
    have hmem := Part.get_mem (htot bs)
    obtain ⟨s₀, hs₀⟩ := Nat.Partrec.Code.evaln_complete.mp hmem
    refine ⟨max s₀ s₁, fun x hx ↦ ?_⟩
    rcases List.mem_cons.mp hx with rfl | hxt
    · have hmon := Nat.Partrec.Code.evaln_mono (le_max_left s₀ s₁) hs₀
      exact Option.isSome_iff_exists.mpr ⟨_, hmon⟩
    · obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hs₁ x hxt)
      exact Option.isSome_iff_exists.mpr ⟨v, Nat.Partrec.Code.evaln_mono (le_max_right s₀ s₁) hv⟩

private noncomputable def diagBit (A : Set ℕ) (g : ℕ → ℕ) (n : ℕ) : Bool :=
  let c := n.unpair.1
  let k := n.unpair.2
  let cq := Denumerable.ofNat Nat.Partrec.Code c.unpair.1
  let ce := Denumerable.ofNat Nat.Partrec.Code c.unpair.2
  let r₁ := cq.evaln (g k) n
  let qs := decodeListNat (r₁.getD 0)
  let bs := qs.map A.memBool
  let r₂ := ce.evaln (g k) (Nat.pair n (Encodable.encode bs))
  r₁.isSome && r₂.isSome && (r₂.getD 1 == 0)

private lemma computableIn_list_map_memBool (A : Set ℕ) :
    ComputableIn {A.oracle} (fun qs : List ℕ ↦ qs.map A.memBool) := by
  have hstep : ComputableIn₂ {A.oracle} (fun (qs : List ℕ) (i : ℕ) ↦ A.memBool (qs.getD i 0)) :=
    A.computableIn_memBool.comp ((Primrec.list_getD (0 : ℕ)).computableIn)
  refine ((ComputableIn₂.list_range_map hstep).comp
    (ComputableIn.id.pair Primrec.list_length.computableIn)).of_eq fun qs ↦
      congrArg Part.some (List.ext_getElem (by simp) fun i _ h₂ ↦ ?_)
  simp [List.getD_eq_getElem?_getD, show i < qs.length by simpa using h₂]

private lemma computableIn_diagBit {A : Set ℕ} {g : ℕ → ℕ} (hg : ComputableIn {A.oracle} g) :
    ComputableIn {A.oracle} (diagBit A g) := by
  have hk : ComputableIn {A.oracle} (fun n : ℕ ↦ n.unpair.2) :=
    (Primrec.snd.comp Primrec.unpair).computableIn
  have hgk : ComputableIn {A.oracle} (fun n : ℕ ↦ g n.unpair.2) := hg.comp hk
  have hcq : ComputableIn {A.oracle}
      (fun n : ℕ ↦ Denumerable.ofNat Nat.Partrec.Code n.unpair.1.unpair.1) :=
    ((Primrec.ofNat Nat.Partrec.Code).comp
      (Primrec.fst.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))).computableIn
  have hce : ComputableIn {A.oracle}
      (fun n : ℕ ↦ Denumerable.ofNat Nat.Partrec.Code n.unpair.1.unpair.2) :=
    ((Primrec.ofNat Nat.Partrec.Code).comp
      (Primrec.snd.comp (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)))).computableIn
  have hr₁ : ComputableIn {A.oracle}
      (fun n : ℕ ↦ (Denumerable.ofNat Nat.Partrec.Code n.unpair.1.unpair.1).evaln
        (g n.unpair.2) n) :=
    Nat.Partrec.Code.primrec_evaln.computableIn.comp ((hgk.pair hcq).pair ComputableIn.id)
  have hqs : ComputableIn {A.oracle}
      (fun n : ℕ ↦ decodeListNat
        (((Denumerable.ofNat Nat.Partrec.Code n.unpair.1.unpair.1).evaln
          (g n.unpair.2) n).getD 0)) :=
    primrec_decodeListNat.computableIn.comp
      (Primrec.option_getD.computableIn.comp (hr₁.pair (ComputableIn.const 0)))
  have hbs : ComputableIn {A.oracle}
      (fun n : ℕ ↦ (decodeListNat
        (((Denumerable.ofNat Nat.Partrec.Code n.unpair.1.unpair.1).evaln
          (g n.unpair.2) n).getD 0)).map A.memBool) :=
    (computableIn_list_map_memBool A).comp hqs
  have hr₂ : ComputableIn {A.oracle}
      (fun n : ℕ ↦ (Denumerable.ofNat Nat.Partrec.Code n.unpair.1.unpair.2).evaln (g n.unpair.2)
        (Nat.pair n (Encodable.encode
          ((decodeListNat
            (((Denumerable.ofNat Nat.Partrec.Code n.unpair.1.unpair.1).evaln
              (g n.unpair.2) n).getD 0)).map A.memBool)))) :=
    Nat.Partrec.Code.primrec_evaln.computableIn.comp
      ((hgk.pair hce).pair
        (Primrec₂.natPair.computableIn.comp
          (ComputableIn.id.pair (Primrec.encode.computableIn.comp hbs))))
  exact Primrec.and.computableIn.comp
    ((Primrec.and.computableIn.comp
      ((Primrec.option_isSome.computableIn.comp hr₁).pair
        (Primrec.option_isSome.computableIn.comp hr₂))).pair
      (Primrec.beq.computableIn.comp
        ((Primrec.option_getD.computableIn.comp (hr₂.pair (ComputableIn.const 1))).pair
          (ComputableIn.const 0))))

private def ttReady (q : ℕ → List ℕ) (cq ce : Nat.Partrec.Code) (c k s : ℕ) : Bool :=
  let n := Nat.pair c k
  (cq.evaln s n).isSome &&
    (allBinaryWords (q n).length).all fun bs ↦
      (ce.evaln s (Nat.pair n (Encodable.encode bs))).isSome

private lemma computable₂_ttReady {q : ℕ → List ℕ} (hq : Computable q)
    (cq ce : Nat.Partrec.Code) (c : ℕ) :
    Computable₂ (ttReady q cq ce c) := by
  have hn_comp : Computable (fun k : ℕ ↦ Nat.pair c k) :=
    Primrec₂.natPair.to_comp.comp (Computable.const c) Computable.id
  have hq_ready : Computable₂ (fun k s : ℕ ↦ (cq.evaln s (Nat.pair c k)).isSome) :=
    (Primrec.option_isSome.to_comp.comp
      (Nat.Partrec.Code.primrec_evaln.to_comp.comp
        ((Computable.snd.pair (Computable.const cq)).pair (hn_comp.comp Computable.fst)))).to₂
  have he_ready : Computable₂ (fun k s : ℕ ↦
      (allBinaryWords (q (Nat.pair c k)).length).all fun bs ↦
        (ce.evaln s (Nat.pair (Nat.pair c k) (Encodable.encode bs))).isSome) :=
    (computable_list_all_bool
      (primrec_allBinaryWords.to_comp.comp
        (Primrec.list_length.to_comp.comp (hq.comp (hn_comp.comp Computable.fst))))
      ((Primrec.option_isSome.to_comp.comp
        (Nat.Partrec.Code.primrec_evaln.to_comp.comp
          (((Computable.snd.comp Computable.fst).pair (Computable.const ce)).pair
            (Primrec₂.natPair.to_comp.comp
              (hn_comp.comp (Computable.fst.comp Computable.fst))
              (Primrec.encode.to_comp.comp Computable.snd))))).to₂)).to₂
  exact (Primrec.and.to_comp.comp hq_ready he_ready).to₂

private lemma exists_ttReady {q : ℕ → List ℕ} {cq ce : Nat.Partrec.Code}
    (hcq : ∀ n : ℕ, Encodable.encode (q n) ∈ cq.eval n)
    (hce : ∀ n (bs : List Bool), (ce.eval (Nat.pair n (Encodable.encode bs))).Dom) (c k : ℕ) :
    ∃ s : ℕ, ttReady q cq ce c k s = true := by
  let n := Nat.pair c k
  obtain ⟨s₀, hs₀⟩ := Nat.Partrec.Code.evaln_complete.mp (hcq n)
  obtain ⟨s₁, hs₁⟩ := exists_uniform_evaln_list (fun bs ↦ hce n bs) (allBinaryWords (q n).length)
  refine ⟨max s₀ s₁, ?_⟩
  have h1 : (cq.evaln (max s₀ s₁) n).isSome = true :=
    Option.isSome_iff_exists.mpr ⟨_, Nat.Partrec.Code.evaln_mono (le_max_left s₀ s₁) hs₀⟩
  have h2 : ((allBinaryWords (q n).length).all fun bs ↦
      (ce.evaln (max s₀ s₁) (Nat.pair n (Encodable.encode bs))).isSome) = true := by
    refine List.all_eq_true.mpr fun bs hbs ↦ ?_
    obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hs₁ bs hbs)
    exact Option.isSome_iff_exists.mpr ⟨v, Nat.Partrec.Code.evaln_mono (le_max_right s₀ s₁) hv⟩
  simp [ttReady, n, h1, h2]

/-- **Jockusch (1969), reverse direction**: if every set Turing reducible to `A` is truth-table
reducible to `A`, then `A` has hyperimmune-free Turing degree. -/
theorem isHyperimmuneFree_of_forall_turingReducible_imp_truthTableReducible {A : Set ℕ}
    (h : ∀ B : Set ℕ, B.oracle ≤ᵀ A.oracle → TruthTableReducible B A) :
    (TuringDegree.ofSet A).IsHyperimmuneFree := by
  -- Step 1: Assume towards contradiction that an `A`-computable `g` is not computably dominated,
  -- and define the diagonal set `B` using `diagBit A g`.
  rw [TuringDegree.isHyperimmuneFree_ofSet_iff]
  intro g hg_deg
  by_contra hg_ndom
  have hg : ComputableIn {A.oracle} g := TuringDegree.ofFun_le_ofSet_iff.mp hg_deg
  let B : Set ℕ := {n : ℕ | diagBit A g n = true}
  have hB_turing : B.oracle ≤ᵀ A.oracle := by
    rw [Set.turingReducible_iff_computableIn_indicator]
    refine ((Primrec.cond Primrec.id (Primrec.const 1) (Primrec.const 0)).computableIn.comp
      (computableIn_diagBit hg)).of_eq fun n ↦ congrArg Part.some ?_
    cases hdb : diagBit A g n <;> simp [B, hdb]
  -- Step 2: Obtain a truth-table functional `Φ = (q, e)` reducing `B` to `A` and extract codes.
  have hB_tt : TruthTableReducible B A := h B hB_turing
  obtain ⟨Φ, hΦ, hΦA⟩ :=
    (truthTableReducible_cantorToSet_iff_exists_isTTFunctional
      (A := setToCantor B) (B := setToCantor A)).mp
      (by simpa only [cantorToSet_setToCantor] using hB_tt)
  obtain ⟨q, e, hq, he, hΦ_eq⟩ := isTTFunctional_iff_exists_queries.mp hΦ
  obtain ⟨cq, hcq⟩ := Nat.Partrec.Code.exists_code.mp
    (Partrec.nat_iff.mp (Primrec.encode.to_comp.comp hq).partrec)
  let eEnc : ℕ → ℕ := fun p ↦ cond (e p.unpair.1 (List.ofNatBool p.unpair.2)) 1 0
  have heEnc : Computable eEnc :=
    Computable.cond
      (he.comp (Primrec.fst.comp Primrec.unpair).to_comp
        (Primrec.list_ofNatBool.to_comp.comp (Primrec.snd.comp Primrec.unpair).to_comp))
      (Computable.const 1) (Computable.const 0)
  obtain ⟨ce, hce⟩ := Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp heEnc.partrec)
  let c : ℕ := Nat.pair (Encodable.encode cq) (Encodable.encode ce)
  -- Step 3: Computably search for a uniform truth-table halting fuel `m k` across `allBinaryWords`.
  obtain ⟨m, hm_comp, hm_spec⟩ := exists_computable_find_bool (computable₂_ttReady hq cq ce c)
    (exists_ttReady (fun n ↦ by rw [hcq]; exact Part.mem_some _)
      (fun _ _ ↦ by rw [hce]; trivial) c)
  -- Step 4: Pick `k` where `m k < g k`, forcing `diagBit A g (c, k)` to contradict `e (c, k) bs`.
  have hex_k : ∃ k : ℕ, m k < g k := by
    by_contra hle
    push Not at hle
    exact hg_ndom ⟨m, hm_comp, hle⟩
  obtain ⟨k, hk⟩ := hex_k
  let n := Nat.pair c k
  have hready := hm_spec k
  simp only [ttReady, Bool.and_eq_true, List.all_eq_true] at hready
  obtain ⟨u, hu⟩ := Option.isSome_iff_exists.mp hready.1
  have hu_eq : u = Encodable.encode (q n) := by
    have hmem : u ∈ cq.eval n := Nat.Partrec.Code.evaln_sound hu
    rw [hcq] at hmem
    exact Part.mem_some_iff.mp hmem
  have hcq_gk : cq.evaln (g k) n = some (Encodable.encode (q n)) :=
    hu_eq ▸ Nat.Partrec.Code.evaln_mono (le_of_lt hk) hu
  let bs := (q n).map A.memBool
  have hbs_mem : bs ∈ allBinaryWords (q n).length := mem_allBinaryWords_iff.mpr (by simp [bs])
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.mp (hready.2 bs hbs_mem)
  have hv_eq : v = cond (e n bs) 1 0 := by
    have hmem : v ∈ ce.eval (Nat.pair n (Encodable.encode bs)) := Nat.Partrec.Code.evaln_sound hv
    rw [hce] at hmem
    have hmem' : v = eEnc (Nat.pair n (Encodable.encode bs)) := Part.mem_some_iff.mp hmem
    simpa [eEnc, Nat.unpair_pair, List.ofNatBool_encode] using hmem'
  have hce_gk : ce.evaln (g k) (Nat.pair n (Encodable.encode bs)) = some (cond (e n bs) 1 0) :=
    hv_eq ▸ Nat.Partrec.Code.evaln_mono (le_of_lt hk) hv
  have hdiag : diagBit A g n = !(e n bs) := by
    dsimp only [diagBit]
    have hnunpair : n.unpair = (c, k) := Nat.unpair_pair c k
    have hcunpair : c.unpair = (Encodable.encode cq, Encodable.encode ce) :=
      Nat.unpair_pair (Encodable.encode cq) (Encodable.encode ce)
    simp only [hnunpair, hcunpair, Denumerable.ofNat_encode, hcq_gk, Option.getD_some,
      decodeListNat_encode]
    have hbs_eq : (q n).map A.memBool = bs := rfl
    rw [hbs_eq, hce_gk]
    cases e n bs <;> rfl
  have hB_eq : diagBit A g n = e n bs := by
    have h1 : setToCantor B n = e n ((q n).map (setToCantor A)) := by
      rw [← hΦA, hΦ_eq]
    have hmap : (q n).map (setToCantor A) = bs := by
      refine List.map_congr_left fun z _ ↦ (memBool_eq_toCantor A z).symm
    rw [hmap] at h1
    have h2 : diagBit A g n = setToCantor B n :=
      Bool.eq_iff_iff.mpr <| by
        rw [setToCantor_apply_eq_true_iff]
        rfl
    exact h2.trans h1
  rw [hB_eq] at hdiag
  cases hb : e n bs <;> simp [hb] at hdiag

/-- **Jockusch's (1969) truth-table characterization of hyperimmune-free degrees**: a set
`A : Set ℕ` has hyperimmune-free Turing degree if and only if every set `B` Turing reducible to `A`
is truth-table reducible to `A`. -/
theorem isHyperimmuneFree_ofSet_iff_forall_turingReducible_imp_truthTableReducible {A : Set ℕ} :
    (TuringDegree.ofSet A).IsHyperimmuneFree ↔
      ∀ B : Set ℕ, B.oracle ≤ᵀ A.oracle → TruthTableReducible B A :=
  ⟨fun hA _ hBA ↦ truthTableReducible_of_turingReducible_of_isHyperimmuneFree hA hBA,
    isHyperimmuneFree_of_forall_turingReducible_imp_truthTableReducible⟩

end PaperLib.Computability.OraclePrefix
