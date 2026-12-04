/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.KarpReduction.Basic
public import PaperLib.Logic.SecondOrder.FaginExistentialSOHurwicz.ExistentialSecondOrder

import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.Ring

/-!
# Binary Encoding of Finite Relational Structures and `ESO ⊆ NP`

Develops canonical finite relational structures (`PaperLib.Logic.SecondOrder.FinRelStruct`), their
isomorphism closure (`PaperLib.Logic.SecondOrder.IsIsoClosed`), little-endian base-`n` tuple
indexing (`PaperLib.Logic.SecondOrder.tupleIdx`, `PaperLib.Logic.SecondOrder.decodeTuple`), their
deterministic binary string encoding (`PaperLib.Logic.SecondOrder.encodeFinRelStruct`), and proves
the forward direction of Fagin's theorem (`PaperLib.Logic.SecondOrder.existsSO_models_inNP`):
every class of finite relational structures definable by an existential second-order sentence
`Ψ : ExistsSO sig Empty` lies in `Computability.InNP`.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Logic.SecondOrder.FinRelStruct`: canonical finite relational structure over a
  relational signature `sig` with domain `Fin size` and Boolean predicate truth tables.
* `PaperLib.Logic.SecondOrder.FinRelStruct.toRelInstance` and
  `PaperLib.Logic.SecondOrder.FinRelStruct.permute`: embedding into `RelInstance` and domain
  permutation transport.
* `PaperLib.Logic.SecondOrder.IsIsoClosed`: isomorphism closure of a class of finite relational
  structures.
* `PaperLib.Logic.SecondOrder.tupleIdx` and `PaperLib.Logic.SecondOrder.decodeTuple`: little-endian
  base-`n` indexing and inverse decoding between `Fin a → Fin n` and `{0, ..., n ^ a - 1}`.
* `PaperLib.Logic.SecondOrder.encodeRelTable`, `PaperLib.Logic.SecondOrder.encodeFinRelStruct`,
  `PaperLib.Logic.SecondOrder.encStructLen`, and `PaperLib.Logic.SecondOrder.predBlockOffset`:
  binary encoding `1^n 0 · T₀ ⋯ T_{m-1}` of finite relational structures and its predicate block
  offsets.

## Main results

* `PaperLib.Logic.SecondOrder.FinRelStruct.models_existsSO_iff` and
  `PaperLib.Logic.SecondOrder.FinRelStruct.toRelInstance_isomorphic_permute`: direct existential
  second-order semantics on `Fin S.size` and isomorphism invariance under domain permutations.
* `PaperLib.Logic.SecondOrder.tupleIdx_decodeTuple`,
  `PaperLib.Logic.SecondOrder.decodeTuple_tupleIdx`, and
  `PaperLib.Logic.SecondOrder.tupleIdx_injective`: mutual-inverse bijection laws for base-`n`
  tuple coding.
* `PaperLib.Logic.SecondOrder.length_encodeFinRelStruct`,
  `PaperLib.Logic.SecondOrder.getD_encodeFinRelStruct_prefix`, and
  `PaperLib.Logic.SecondOrder.getD_encodeFinRelStruct_pred`: exact encoding length and bit-level
  lookup into the unary prefix and predicate truth-table blocks.
* `PaperLib.Logic.SecondOrder.existsSO_models_inNP`: every `ExistsSO`-definable class of finite
  relational structures over a finite signature lies in `Computability.InNP`.

## References

* [W. Hodges, *A Shorter Model Theory*][Hodges97] (1997), Cambridge University Press, Ch. 1 & Ch. 2,
  ISBN 0521587131.
* [K. Tent and M. Ziegler, *A Course in Model Theory*][Tent_Ziegler] (2012), Cambridge University
  Press, Ch. 1 & Ch. 2, doi:10.1017/cbo9781139015417.
* [D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*][knuth1997]
  (1997), Addison-Wesley, Reading, MA, Section 1.2, ISBN 0-201-89683-4.
* Ronald Fagin, *Generalized first-order spectra and polynomial-time recognizable sets*, in
  *Complexity of Computation*, SIAM-AMS Proceedings, Vol. 7, American Mathematical Society, 1974,
  pp. 43–73.
* Neil Immerman, *Descriptive Complexity*, Springer-Verlag, New York, 1999, Chapter 7.
* Heinz-Dieter Ebbinghaus and Jörg Flum, *Finite Model Theory*, Springer-Verlag, Berlin, 1995,
  Section 7.2.

## Tags

Fagin's theorem, finite relational structures, existential second-order logic, binary encoding, NP
-/

public section

open FirstOrder FirstOrder.Language RelModelTheory Computability PaperLib.RelModelTheory
open PaperLib.RelLanguage (RelSym relLanguage relLanguageWithConst relLanguageWithConst.topRel)

namespace PaperLib.Logic.SecondOrder

/-! ### 1. Finite Relational Structures, Tuple Indexing, and Binary Encoding -/

/-- Canonical finite relational structure over `sig` with domain `Fin size`. -/
structure FinRelStruct (sig : RelSignature.{0}) : Type where
  /-- Cardinality of the finite domain `Fin size`. -/
  size : ℕ
  /-- Boolean truth table of each base predicate on `Fin size`. -/
  rel : ∀ P : sig.Pred, (Fin (sig.arity P) → Fin size) → Bool

namespace FinRelStruct

/-- Convert a finite relational structure `S` into its pure-null `RelInstance`. -/
@[expose] def toRelInstance {sig : RelSignature.{0}} (S : FinRelStruct sig) :
    RelInstance sig Empty (Fin S.size) where
  facts := {a | ∃ (P : sig.Pred) (xs : Fin (sig.arity P) → Fin S.size),
    S.rel P xs = true ∧ a = ⟨P, fun i ↦ Sum.inr (xs i)⟩}
  domain := Set.range Sum.inr
  mem_domain_of_mem_facts := by rintro a ⟨_, xs, _, rfl⟩ i; exact ⟨xs i, rfl⟩

/-- The active domain of `S.toRelInstance` is `Set.range Sum.inr`. -/
theorem toRelInstance_domain {sig : RelSignature.{0}} (S : FinRelStruct sig) :
    S.toRelInstance.domain = Set.range Sum.inr := rfl

/-- Atom membership in `S.toRelInstance` agrees with `S.rel P xs = true`. -/
@[simp] theorem mem_toRelInstance_facts_iff {sig : RelSignature.{0}} (S : FinRelStruct sig)
    (P : sig.Pred) (xs : Fin (sig.arity P) → Fin S.size) :
    (⟨P, fun i ↦ Sum.inr (xs i)⟩ : RelAtom sig (Empty ⊕ Fin S.size)) ∈ S.toRelInstance.facts ↔
      S.rel P xs = true := by
  refine ⟨fun ⟨P', xs', hrel, heq⟩ ↦ ?_, fun h ↦ ⟨P, xs, h, rfl⟩⟩
  rcases RelAtom.ext_iff.mp heq with ⟨rfl, hargs⟩
  have hxs : xs = xs' := funext fun i ↦ Sum.inr.inj (congrFun (eq_of_heq hargs) i)
  rwa [hxs]

/-- Satisfaction of `Ψ : ExistsSO sig Empty` on `S.toRelInstance` reduces to direct
satisfaction on `Fin S.size`. -/
theorem models_existsSO_iff {sig : RelSignature.{0}} (S : FinRelStruct sig)
    (Ψ : ExistsSO sig Empty) :
    Ψ.Models S.toRelInstance ↔
      ∃ Rs : ∀ i : Fin Ψ.numFresh, Set (Fin (Ψ.arities i) → Fin S.size),
        @BoundedFormula.Realize _ (Fin S.size)
          (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true) Rs)
          _ 0 Ψ.body Empty.elim Fin.elim0 :=
  existsSO_of_rangeInr_models_iff S.toRelInstance rfl (fun P t ↦ S.rel P t = true)
    (fun P xs ↦ S.mem_toRelInstance_facts_iff P xs) Ψ

/-- Re-index a finite relational structure along a domain permutation `e`. -/
@[expose] def permute {sig : RelSignature.{0}} (S : FinRelStruct sig)
    (e : Fin S.size ≃ Fin S.size) : FinRelStruct sig where
  size := S.size
  rel P t := S.rel P (e ∘ t)

/-- Domain size of `S.permute e` equals `S.size`. -/
@[simp] theorem permute_size {sig : RelSignature.{0}} (S : FinRelStruct sig)
    (e : Fin S.size ≃ Fin S.size) : (S.permute e).size = S.size := rfl

/-- Relation evaluation on `S.permute e` pulls back along `e`. -/
@[simp] theorem permute_rel {sig : RelSignature.{0}} (S : FinRelStruct sig)
    (e : Fin S.size ≃ Fin S.size) (P : sig.Pred) (t : Fin (sig.arity P) → Fin S.size) :
    (S.permute e).rel P t = S.rel P (e ∘ t) := rfl

/-- Permuting the domain of `S` yields an isomorphic relational instance. -/
theorem toRelInstance_isomorphic_permute {sig : RelSignature.{0}} (S : FinRelStruct sig)
    (e : Fin S.size ≃ Fin S.size) :
    S.toRelInstance.Isomorphic (S.permute e).toRelInstance := by
  refine ⟨RelInstance.Iso.ofTotal (Sum.map id e.symm) (Sum.map id e)
    (by rintro _ ⟨x, rfl⟩; exact ⟨e.symm x, rfl⟩)
    (by rintro _ ⟨x, rfl⟩; exact ⟨e x, rfl⟩)
    (by rintro _ ⟨x, rfl⟩; exact congrArg Sum.inr (e.apply_symm_apply x))
    (by rintro _ ⟨x, rfl⟩; exact congrArg Sum.inr (e.symm_apply_apply x))
    (fun c _ ↦ Empty.elim c) (fun c _ ↦ Empty.elim c)
    (fun {a} ha ↦ ?_) (fun {b} hb ↦ ?_)⟩
  · rcases ha with ⟨P, xs, hrel, rfl⟩
    refine ⟨P, fun i ↦ e.symm (xs i), ?_, rfl⟩
    simpa [permute, Function.comp_def] using hrel
  · rcases hb with ⟨P, xs, hrel, rfl⟩
    refine ⟨P, fun i ↦ e (xs i), ?_, rfl⟩
    simpa [permute, Function.comp_def] using hrel

end FinRelStruct

/-- A class `K` of finite relational structures is isomorphism-closed if isomorphic structures agree
on membership in `K`. -/
@[expose] def IsIsoClosed {sig : RelSignature.{0}} (K : Set (FinRelStruct sig)) : Prop :=
  ∀ S₁ S₂ : FinRelStruct sig, S₁.toRelInstance.Isomorphic S₂.toRelInstance → (S₁ ∈ K ↔ S₂ ∈ K)

/-- Definitional unfolding of `IsIsoClosed`. -/
theorem isIsoClosed_def {sig : RelSignature.{0}} (K : Set (FinRelStruct sig)) :
    IsIsoClosed K =
      (∀ S₁ S₂ : FinRelStruct sig, S₁.toRelInstance.Isomorphic S₂.toRelInstance →
        (S₁ ∈ K ↔ S₂ ∈ K)) := rfl

/-- Characterization of `IsIsoClosed`. -/
@[grind =] theorem isIsoClosed_iff {sig : RelSignature.{0}} {K : Set (FinRelStruct sig)} :
    IsIsoClosed K ↔
      ∀ S₁ S₂ : FinRelStruct sig, S₁.toRelInstance.Isomorphic S₂.toRelInstance →
        (S₁ ∈ K ↔ S₂ ∈ K) := Iff.rfl

/-- Little-endian base-`n` index of a tuple `t : Fin a → Fin n`. -/
@[expose] def tupleIdx {n : ℕ} : ∀ {a : ℕ}, (Fin a → Fin n) → ℕ
  | 0, _ => 0
  | _ + 1, t => (t 0).1 + n * tupleIdx (Fin.tail t)

/-- Base case of `tupleIdx`. -/
@[simp] theorem tupleIdx_zero {n : ℕ} (t : Fin 0 → Fin n) : tupleIdx t = 0 := rfl

/-- Recursive step of `tupleIdx`. -/
theorem tupleIdx_succ {n a : ℕ} (t : Fin (a + 1) → Fin n) :
    tupleIdx t = (t 0).1 + n * tupleIdx (Fin.tail t) := rfl

/-- `tupleIdx t` is strictly bounded by `n ^ a`. -/
theorem tupleIdx_lt {n : ℕ} : ∀ {a : ℕ} (t : Fin a → Fin n), tupleIdx t < n ^ a
  | 0, _ => by simp [tupleIdx]
  | a + 1, t => by
    have ih := tupleIdx_lt (Fin.tail t)
    have ht0 := (t 0).2
    rw [tupleIdx, pow_succ']
    calc (t 0).1 + n * tupleIdx (Fin.tail t)
        < n + n * tupleIdx (Fin.tail t) := Nat.add_lt_add_right ht0 _
      _ = n * (tupleIdx (Fin.tail t) + 1) := by ring
      _ ≤ n * n ^ a := Nat.mul_le_mul_left n ih

/-- Inverse of `tupleIdx`: decode `idx < n ^ a` to a little-endian tuple `Fin a → Fin n`. -/
@[expose] def decodeTuple (n : ℕ) : ∀ {a : ℕ} (idx : ℕ), idx < n ^ a → (Fin a → Fin n)
  | 0, _, _ => Fin.elim0
  | a + 1, idx, h =>
    have hn : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at h
    have hq : idx / n < n ^ a := by
      rw [pow_succ'] at h; exact Nat.div_lt_of_lt_mul h
    Fin.cons ⟨idx % n, Nat.mod_lt idx hn⟩ (decodeTuple n (idx / n) hq)

/-- Base case of `decodeTuple`. -/
theorem decodeTuple_zero (n idx : ℕ) (h : idx < n ^ 0) :
    decodeTuple n idx h = Fin.elim0 := rfl

/-- Recursive step of `decodeTuple`. -/
theorem decodeTuple_succ (n a idx : ℕ) (h : idx < n ^ (a + 1)) :
    decodeTuple n idx h =
      Fin.cons ⟨idx % n, Nat.mod_lt idx (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; simp at h)⟩
        (decodeTuple n (idx / n) (by rw [pow_succ'] at h; exact Nat.div_lt_of_lt_mul h)) := rfl

/-- `tupleIdx` is a left inverse to `decodeTuple`. -/
@[simp] theorem tupleIdx_decodeTuple (n : ℕ) :
    ∀ {a : ℕ} (idx : ℕ) (h : idx < n ^ a), tupleIdx (decodeTuple n idx h) = idx
  | 0, idx, h => by rw [pow_zero, Nat.lt_one_iff] at h; exact h.symm
  | a + 1, idx, h => by
    simp only [decodeTuple, tupleIdx, Fin.cons_zero, Fin.tail_cons]
    rw [tupleIdx_decodeTuple n (idx / n), Nat.add_comm]
    exact Nat.div_add_mod idx n

/-- `decodeTuple` is a left inverse to `tupleIdx`. -/
@[simp] theorem decodeTuple_tupleIdx {n : ℕ} :
    ∀ {a : ℕ} (t : Fin a → Fin n), decodeTuple n (tupleIdx t) (tupleIdx_lt t) = t
  | 0, t => funext fun i ↦ Fin.elim0 i
  | a + 1, t => by
    have hn : 0 < n := (t 0).pos
    have hmod : tupleIdx t % n = (t 0).1 := by
      rw [tupleIdx, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (t 0).2]
    have hdiv : tupleIdx t / n = tupleIdx (Fin.tail t) := by
      rw [tupleIdx, Nat.add_mul_div_left _ _ hn, Nat.div_eq_of_lt (t 0).2, Nat.zero_add]
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp only [decodeTuple, Fin.cons_zero]; exact Fin.ext hmod
    · simp only [decodeTuple, Fin.cons_succ]
      have hsub := congrFun (decodeTuple_tupleIdx (Fin.tail t)) j
      simpa [hdiv, Fin.tail] using hsub

/-- `tupleIdx` is injective. -/
theorem tupleIdx_injective {n a : ℕ} : Function.Injective (@tupleIdx n a) := fun t₁ t₂ h ↦ by
  rw [← decodeTuple_tupleIdx t₁, ← decodeTuple_tupleIdx t₂]; congr 1

/-- Boolean truth-table bitstring of an `a`-ary relation on `Fin n`. -/
@[expose] def encodeRelTable (n a : ℕ) (r : (Fin a → Fin n) → Bool) : List Bool :=
  (List.finRange (n ^ a)).map fun idx ↦ r (decodeTuple n idx.1 idx.2)

/-- Length of `encodeRelTable n a r` is `n ^ a`. -/
@[simp] theorem length_encodeRelTable (n a : ℕ) (r : (Fin a → Fin n) → Bool) :
    (encodeRelTable n a r).length = n ^ a := by
  simp [encodeRelTable]

/-- Reading `encodeRelTable` at `tupleIdx t` recovers `r t`. -/
theorem getD_encodeRelTable {n a : ℕ} (r : (Fin a → Fin n) → Bool) (t : Fin a → Fin n) :
    (encodeRelTable n a r).getD (tupleIdx t) false = r t := by
  have hlt : tupleIdx t < (encodeRelTable n a r).length := by
    rw [length_encodeRelTable]; exact tupleIdx_lt t
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [encodeRelTable, List.getElem_map]
  have hval : (List.finRange (n ^ a))[tupleIdx t]'(by simp [tupleIdx_lt t]) =
      ⟨tupleIdx t, tupleIdx_lt t⟩ := Fin.ext (by simp)
  rw [hval, decodeTuple_tupleIdx]

/-- Canonical binary encoding of `S : FinRelStruct sig` relative to an enumeration `eP` of
`sig.Pred`: unary domain size `1^n 0` followed by the truth tables of all base predicates. -/
@[expose] def encodeFinRelStruct {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    (S : FinRelStruct sig) : List Bool :=
  List.replicate S.size true ++ [false] ++
    (List.finRange m).flatMap fun r ↦
      encodeRelTable S.size (sig.arity (eP.symm r)) (S.rel (eP.symm r))

/-- Total length of the binary encoding of a `sig`-structure of size `n`. -/
@[expose] def encStructLen {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m) (n : ℕ) : ℕ :=
  n + 1 + ∑ r : Fin m, n ^ sig.arity (eP.symm r)

/-- Definitional unfolding of `encStructLen`. -/
theorem encStructLen_def {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m) (n : ℕ) :
    encStructLen eP n = n + 1 + ∑ r : Fin m, n ^ sig.arity (eP.symm r) := rfl

/-- Starting bit offset of predicate `r`'s truth table inside `encodeFinRelStruct eP S`. -/
@[expose] def predBlockOffset {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    (n : ℕ) (r : Fin m) : ℕ :=
  n + 1 + ∑ j : Fin m with j.1 < r.1, n ^ sig.arity (eP.symm j)

/-- Definitional unfolding of `predBlockOffset`. -/
theorem predBlockOffset_def {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    (n : ℕ) (r : Fin m) :
    predBlockOffset eP n r = n + 1 + ∑ j : Fin m with j.1 < r.1, n ^ sig.arity (eP.symm j) := rfl

private lemma flatMap_len_finRange {m : ℕ} (f : Fin m → List Bool) :
    ((List.finRange m).flatMap f).length = ∑ r : Fin m, (f r).length := by
  rw [List.length_flatMap, ← Fin.sum_univ_def]

/-- Length of `encodeFinRelStruct eP S` equals `encStructLen eP S.size`. -/
theorem length_encodeFinRelStruct {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    (S : FinRelStruct sig) :
    (encodeFinRelStruct eP S).length = encStructLen eP S.size := by
  simp only [encodeFinRelStruct, encStructLen, List.length_append, List.length_replicate,
    List.length_singleton, flatMap_len_finRange, length_encodeRelTable]

private lemma getD_flatMap_finRange {m : ℕ} (f : Fin m → List Bool) (r : Fin m)
    (k : ℕ) (hk : k < (f r).length) :
    ((List.finRange m).flatMap f).getD
      ((∑ j : Fin m with j.1 < r.1, (f j).length) + k) false = (f r).getD k false := by
  have hsplit : List.finRange m =
      (List.finRange m).take r.1 ++ r :: (List.finRange m).drop (r.1 + 1) := by
    have hlt : r.1 < (List.finRange m).length := by simp [r.2]
    have hget : (List.finRange m)[r.1] = r := by simp
    conv_lhs => rw [← List.take_append_drop r.1 (List.finRange m)]
    rw [List.drop_eq_getElem_cons hlt, hget]
  have hpref : (((List.finRange m).take r.1).flatMap f).length =
      ∑ j : Fin m with j.1 < r.1, (f j).length := by
    have hgo : ∀ (t : ℕ) (ht : t ≤ m),
        (((List.finRange m).take t).flatMap f).length =
          ∑ j : Fin m with j.1 < t, (f j).length := by
      intro t; induction t with
      | zero => intro _; simp
      | succ t ih =>
        intro ht
        have hlt : t < m := by omega
        have htake : (List.finRange m).take (t + 1) =
            (List.finRange m).take t ++ [⟨t, hlt⟩] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by simp [hlt])]; simp
        rw [htake, List.flatMap_append, List.length_append, ih (by omega),
          List.flatMap_cons, List.flatMap_nil, List.append_nil]
        have hfilt : (Finset.univ.filter fun j : Fin m ↦ j.1 < t + 1) =
            insert ⟨t, hlt⟩ (Finset.univ.filter fun j : Fin m ↦ j.1 < t) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
            Fin.ext_iff]; omega
        rw [hfilt, Finset.sum_insert (by simp), add_comm]
    exact hgo r.1 (le_of_lt r.2)
  rw [hsplit, List.flatMap_append, List.flatMap_cons, ← hpref]
  set A := ((List.finRange m).take r.1).flatMap f
  set B := ((List.finRange m).drop (r.1 + 1)).flatMap f
  have hlt1 : A.length + k < (A ++ (f r ++ B)).length := by
    simp only [List.length_append]; omega
  rw [List.getD_eq_getElem _ _ hlt1, List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left, List.getElem_append_left hk, List.getD_eq_getElem _ _ hk]

/-- Reading `encodeFinRelStruct eP S` at `predBlockOffset eP S.size r + tupleIdx t` recovers
`S.rel (eP.symm r) t`. -/
theorem getD_encodeFinRelStruct_pred {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    (S : FinRelStruct sig) (r : Fin m) (t : Fin (sig.arity (eP.symm r)) → Fin S.size) :
    (encodeFinRelStruct eP S).getD (predBlockOffset eP S.size r + tupleIdx t) false =
      S.rel (eP.symm r) t := by
  set pref := List.replicate S.size true ++ [false]
  have hplen : pref.length = S.size + 1 := by simp [pref]
  set tail := (List.finRange m).flatMap fun r' ↦
    encodeRelTable S.size (sig.arity (eP.symm r')) (S.rel (eP.symm r'))
  set idx := (∑ j : Fin m with j.1 < r.1, S.size ^ sig.arity (eP.symm j)) + tupleIdx t
  have hlt_r : tupleIdx t < (encodeRelTable S.size (sig.arity (eP.symm r))
      (S.rel (eP.symm r))).length := by
    rw [length_encodeRelTable]; exact tupleIdx_lt t
  have hget_tail : tail.getD idx false = S.rel (eP.symm r) t := by
    have h1 := getD_flatMap_finRange (fun r' ↦
      encodeRelTable S.size (sig.arity (eP.symm r')) (S.rel (eP.symm r'))) r (tupleIdx t) hlt_r
    simpa only [length_encodeRelTable, getD_encodeRelTable] using h1
  have hidx_lt : idx < tail.length := by
    rw [flatMap_len_finRange]
    have hsplit : (∑ j : Fin m with j.1 < r.1, S.size ^ sig.arity (eP.symm j)) +
        S.size ^ sig.arity (eP.symm r) ≤ ∑ j : Fin m, S.size ^ sig.arity (eP.symm j) := by
      have hsub : insert r (Finset.univ.filter fun j : Fin m ↦ j.1 < r.1) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hsum := Finset.sum_le_sum_of_subset
        (f := fun j : Fin m ↦ S.size ^ sig.arity (eP.symm j)) hsub
      rw [Finset.sum_insert (by simp), add_comm] at hsum; exact hsum
    simp only [length_encodeRelTable]
    have := tupleIdx_lt t; omega
  have heq_pos : predBlockOffset eP S.size r + tupleIdx t = pref.length + idx := by
    simp only [predBlockOffset, hplen, idx, add_assoc]
  have htot : pref.length + idx < (pref ++ tail).length :=
    (List.length_append (as := pref) (bs := tail)).symm ▸ Nat.add_lt_add_left hidx_lt pref.length
  change (pref ++ tail).getD (predBlockOffset eP S.size r + tupleIdx t) false = S.rel (eP.symm r) t
  rw [heq_pos, List.getD_eq_getElem _ _ htot, List.getElem_append_right (Nat.le_add_right _ _)]
  simp only [Nat.add_sub_cancel_left]
  exact (List.getD_eq_getElem tail false hidx_lt).symm.trans hget_tail

/-- Reading the unary prefix of `encodeFinRelStruct eP S`: indices `< S.size` are `true`, and
index `S.size` is `false`. -/
theorem getD_encodeFinRelStruct_prefix {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    (S : FinRelStruct sig) :
    (∀ i < S.size, (encodeFinRelStruct eP S).getD i false = true) ∧
      (encodeFinRelStruct eP S).getD S.size false = false := by
  set tail := (List.finRange m).flatMap fun r' ↦
    encodeRelTable S.size (sig.arity (eP.symm r')) (S.rel (eP.symm r'))
  have heq : encodeFinRelStruct eP S = List.replicate S.size true ++ (false :: tail) := by
    simp [encodeFinRelStruct, tail, List.append_assoc]
  refine ⟨fun i hi ↦ ?_, ?_⟩
  · have hlt : i < (List.replicate S.size true ++ (false :: tail)).length := by simp; omega
    rw [heq, List.getD_eq_getElem _ _ hlt, List.getElem_append_left (by simp [hi])]; simp
  · have hlt : S.size < (List.replicate S.size true ++ (false :: tail)).length := by simp
    rw [heq, List.getD_eq_getElem _ _ hlt, List.getElem_append_right (by simp)]; simp

/-! ### 2. Direction 1: `ESO ⊆ NP` -/

private lemma computableInPolyTime_pow_unary {α αΓ : Type} {ea : α → List αΓ}
    {f : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f) :
    ∀ c : ℕ, ComputableInPolyTime ea unaryUnit (fun x ↦ f x ^ c)
  | 0 => by
    rcases computableInPolyTime_iff.mp hf with ⟨Mf⟩
    let _ := Mf.tm.Γk₀Fin; let _ : Finite αΓ := Finite.of_equiv _ Mf.inputAlphabet
    exact (computableInPolyTime_const ea unaryUnit 1).of_eq fun _ ↦ (pow_zero _).symm
  | c + 1 =>
    ((hf.prodMk (computableInPolyTime_pow_unary hf c)).comp computableInPolyTime_mul_unary).of_eq
      fun x ↦ by dsimp only [Function.comp_apply]; rw [pow_succ']

private lemma computableInPolyTime_sum_unary {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {k : ℕ} (fs : Fin k → α → ℕ) (hfs : ∀ i, ComputableInPolyTime ea unaryUnit (fs i)) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ ∑ i : Fin k, fs i x) := by
  induction k with
  | zero => exact (computableInPolyTime_const ea unaryUnit 0).of_eq fun _ ↦ by simp
  | succ k ih =>
    have h1 := ih (fun i ↦ fs i.castSucc) (fun i ↦ hfs i.castSucc)
    have h2 := hfs (Fin.last k)
    exact ((h1.prodMk h2).comp computableInPolyTime_add_unary).of_eq fun x ↦ by
      dsimp only [Function.comp_apply]; rw [Fin.sum_univ_castSucc]

private lemma computableInPolyTime_structSize {sig : RelSignature.{0}} {m : ℕ}
    (eP : sig.Pred ≃ Fin m) :
    ComputableInPolyTime (encodeFinRelStruct eP) unaryUnit (fun S : FinRelStruct sig ↦ S.size) := by
  let ea := encodeFinRelStruct eP
  -- Step 1: Compute the input length and test whether the prefix `[0..p.2]` is all `true`.
  have hlen : ComputableInPolyTime ea unaryUnit (fun S ↦ (ea S).length) :=
    computableInPolyTime_length ea
  have hread : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
      encodeBool (fun p : (FinRelStruct sig × ℕ) × ℕ ↦ (ea p.1.1).getD p.2 false) := by
    have h1 : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
        (id : List Bool → List Bool) (fun p ↦ ea p.1.1) :=
      (computableInPolyTime_fst (encodeProdList ea unaryUnit) unaryUnit).comp
        ((computableInPolyTime_fst ea unaryUnit).comp
          ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl))
    have h2 : ComputableInPolyTime (encodeProdList (encodeProdList ea unaryUnit) unaryUnit)
        unaryUnit (fun p ↦ p.2) :=
      computableInPolyTime_snd (encodeProdList ea unaryUnit) unaryUnit
    exact (h1.prodMk h2).comp computableInPolyTime_list_getD
  have hsucc : ComputableInPolyTime (encodeProdList ea unaryUnit) unaryUnit (fun p ↦ p.2 + 1) :=
    (computableInPolyTime_snd ea unaryUnit).comp computableInPolyTime_succ_unary
  have hall : ComputableInPolyTime (encodeProdList ea unaryUnit) encodeBool
      (fun p ↦ (List.range (p.2 + 1)).all fun j ↦ (ea p.1).getD j false) :=
    hsucc.forall_lt hread
  -- Step 2: Count passing prefix positions, which equals `S.size` due to the delimiter at `S.size`.
  exact (hlen.count_lt hall).of_eq fun S ↦ by
    have hpref := getD_encodeFinRelStruct_prefix eP S
    have hmem (i : ℕ) (hi : i < (ea S).length) :
        ((List.range (i + 1)).all fun j ↦ (ea S).getD j false) = true ↔ i < S.size := by
      rw [List.all_eq_true]
      refine ⟨fun h ↦ ?_, fun h j hj ↦ hpref.1 j (by rw [List.mem_range] at hj; omega)⟩
      by_contra hge; push Not at hge
      have hfalse := h S.size (List.mem_range.mpr (by omega))
      rw [hpref.2] at hfalse; cases hfalse
    have hslt : S.size ≤ (ea S).length := by
      rw [show (ea S).length = encStructLen eP S.size from length_encodeFinRelStruct eP S,
        encStructLen]; omega
    have hfilt : (List.range (ea S).length).filter
        (fun i ↦ (List.range (i + 1)).all fun j ↦ (ea S).getD j false) = List.range S.size := by
      have hgo : ∀ (N : ℕ), N ≤ (ea S).length →
          (List.range N).filter (fun i ↦ (List.range (i + 1)).all fun j ↦ (ea S).getD j false) =
            List.range (min N S.size) := by
        intro N; induction N with
        | zero => intro _; simp
        | succ N ih =>
          intro hN
          rw [List.range_succ, List.filter_append, ih (by omega), List.filter_cons, List.filter_nil]
          by_cases hlt : N < S.size
          · have ht : ((List.range (N + 1)).all fun j ↦ (ea S).getD j false) = true :=
              (hmem N (by omega)).mpr hlt
            rw [ht]
            simp only [ite_true, Nat.min_eq_left (by omega : N ≤ S.size),
              Nat.min_eq_left (by omega : N + 1 ≤ S.size), List.range_succ]
          · have hf : ((List.range (N + 1)).all fun j ↦ (ea S).getD j false) = false :=
              Bool.eq_false_iff.mpr fun ht ↦ hlt ((hmem N (by omega)).mp ht)
            rw [hf]
            simp only [Bool.false_eq_true, ite_false, List.append_nil,
              Nat.min_eq_right (by omega : S.size ≤ N),
              Nat.min_eq_right (by omega : S.size ≤ N + 1)]
      rw [hgo (ea S).length le_rfl, Nat.min_eq_right hslt]
    rw [hfilt, List.length_range]

private def EnvT : ℕ → Type
  | 0 => Unit
  | r + 1 => EnvT r × ℕ

private def envEncAlpha : ℕ → Type
  | 0 => Unit
  | r + 1 => envEncAlpha r ⊕ Unit

private instance instFiniteEnvEncAlpha : ∀ r, Finite (envEncAlpha r)
  | 0 => inferInstanceAs (Finite Unit)
  | r + 1 => let _ := instFiniteEnvEncAlpha r; inferInstanceAs (Finite (envEncAlpha r ⊕ Unit))

private def envEncTyped : ∀ r : ℕ, EnvT r → List (envEncAlpha r)
  | 0, _ => []
  | r + 1, p => encodeProdList (envEncTyped r) unaryUnit p

private def envGet : ∀ {r : ℕ}, EnvT r → Fin r → ℕ
  | 0, _, i => Fin.elim0 i
  | _ + 1, p, i => Fin.lastCases p.2 (fun j ↦ envGet p.1 j) i

private def envOfFin {n : ℕ} : ∀ {r : ℕ}, (Fin r → Fin n) → EnvT r
  | 0, _ => ()
  | r + 1, xs => (envOfFin (Fin.init xs), (xs (Fin.last r)).1)

private lemma envGet_envOfFin {n : ℕ} :
    ∀ {r : ℕ} (xs : Fin r → Fin n) (i : Fin r), envGet (envOfFin xs) i = (xs i).1
  | 0, _, i => Fin.elim0 i
  | r + 1, xs, i => by
    induction i using Fin.lastCases with
    | last => simp [envGet, envOfFin]
    | cast j => simp [envGet, envOfFin, envGet_envOfFin (Fin.init xs) j, Fin.init]

private lemma envGet_poly : ∀ {r : ℕ} (i : Fin r),
    ComputableInPolyTime (envEncTyped r) unaryUnit (fun e ↦ envGet e i)
  | 0, i => Fin.elim0 i
  | r + 1, i => by
    induction i using Fin.lastCases with
    | last =>
      exact (computableInPolyTime_snd (envEncTyped r) unaryUnit).of_eq fun p ↦ by simp [envGet]
    | cast j =>
      exact ((computableInPolyTime_fst (envEncTyped r) unaryUnit).comp (envGet_poly j)).of_eq
        fun p ↦ by simp [envGet]

private def evalTupleNat (n : ℕ) : ∀ {a : ℕ}, (Fin a → ℕ) → ℕ
  | 0, _ => 0
  | _ + 1, v => v 0 + n * evalTupleNat n (Fin.tail v)

private lemma evalTupleNat_eq_tupleIdx {n : ℕ} :
    ∀ {a : ℕ} (t : Fin a → Fin n), evalTupleNat n (fun i ↦ (t i).1) = tupleIdx t
  | 0, _ => rfl
  | _ + 1, t => by
    simp only [evalTupleNat, tupleIdx]
    exact congrArg (fun k ↦ (t 0).1 + n * k) (evalTupleNat_eq_tupleIdx (Fin.tail t))

private lemma evalTupleNat_poly {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {fn : α → ℕ} (hfn : ComputableInPolyTime ea unaryUnit fn) :
    ∀ {a : ℕ} (fv : Fin a → α → ℕ), (∀ i, ComputableInPolyTime ea unaryUnit (fv i)) →
      ComputableInPolyTime ea unaryUnit (fun x ↦ evalTupleNat (fn x) (fun i ↦ fv i x))
  | 0, _, _ => computableInPolyTime_const ea unaryUnit 0
  | _ + 1, fv, hfv =>
    have htail := evalTupleNat_poly hfn (fun j ↦ fv j.succ) (fun j ↦ hfv j.succ)
    have hmul := (hfn.prodMk htail).comp computableInPolyTime_mul_unary
    ((hfv 0).prodMk hmul).comp computableInPolyTime_add_unary

private def esoTermVar {sig : RelSignature.{0}} {k : ℕ} {ar : Fin k → ℕ} {n : ℕ} :
    (relLanguageWithConst (sig.extend ar) Empty).Term (Empty ⊕ Fin n) → Fin n
  | .var (.inl e) => Empty.elim e
  | .var (.inr i) => i
  | .func (l := 0) (.inl e) _ | .func (l := _ + 1) (.inl e) _
  | .func (l := 0) (.inr e) _ => Empty.elim e
  | .func (l := _ + 1) (.inr e) _ => isEmptyElim e

private lemma esoTermVar_eq {sig : RelSignature.{0}} {k : ℕ} {ar : Fin k → ℕ} {n : ℕ}
    (t : (relLanguageWithConst (sig.extend ar) Empty).Term (Empty ⊕ Fin n)) :
    t = Term.var (.inr (esoTermVar t)) := by
  cases t with
  | var x => cases x with | inl e => exact Empty.elim e | inr _ => rfl
  | @func m f _ => cases m with
    | zero => cases f with | inl e => exact Empty.elim e | inr e => exact Empty.elim e
    | succ _ => cases f with | inl e => exact Empty.elim e | inr e => exact isEmptyElim e

private def witBlockOffset {k : ℕ} (ar : Fin k → ℕ) (n : ℕ) (p : Fin k) : ℕ :=
  ∑ j : Fin k with j.1 < p.1, n ^ ar j

private def evalEsoBF {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    {k : ℕ} (ar : Fin k → ℕ) :
    ∀ {r : ℕ}, (relLanguageWithConst (sig.extend ar) Empty).BoundedFormula Empty r →
      (FinRelStruct sig × List Bool) × EnvT r → Bool
  | _, .falsum, _ => false
  | _, .equal t₁ t₂, p => decide (envGet p.2 (esoTermVar t₁) = envGet p.2 (esoTermVar t₂))
  | _, .rel R ts, p =>
    match R with
    | .inl (.pred P) =>
      match P with
      | Sum.inl P₀ =>
        (encodeFinRelStruct eP p.1.1).getD
          (predBlockOffset eP p.1.1.size (eP P₀) +
            evalTupleNat p.1.1.size (fun i ↦ envGet p.2 (esoTermVar (ts i)))) false
      | Sum.inr q =>
        p.1.2.getD
          (witBlockOffset ar p.1.1.size q.down +
            evalTupleNat p.1.1.size (fun i ↦ envGet p.2 (esoTermVar (ts i)))) false
    | .inl .top => true
    | .inr e => Empty.elim e
  | _, .imp φ ψ, p => !(evalEsoBF eP ar φ p) || evalEsoBF eP ar ψ p
  | _, .all φ, p =>
    (List.range p.1.1.size).all fun x ↦ evalEsoBF eP ar φ (p.1, (p.2, x))

private lemma evalEsoBF_poly {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    {k : ℕ} (ar : Fin k → ℕ) :
    ∀ {r : ℕ} (φ : (relLanguageWithConst (sig.extend ar) Empty).BoundedFormula Empty r),
      ComputableInPolyTime
        (encodeProdList (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool))
          (envEncTyped r))
        encodeBool (evalEsoBF eP ar φ)
  | r, .falsum => computableInPolyTime_const _ encodeBool false
  | r, .equal t₁ t₂ =>
    let enc := encodeProdList
      (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool)) (envEncTyped r)
    have h1 : ComputableInPolyTime enc unaryUnit (fun p ↦ envGet p.2 (esoTermVar t₁)) :=
      (computableInPolyTime_snd _ _).comp (envGet_poly (esoTermVar t₁))
    have h2 : ComputableInPolyTime enc unaryUnit (fun p ↦ envGet p.2 (esoTermVar t₂)) :=
      (computableInPolyTime_snd _ _).comp (envGet_poly (esoTermVar t₂))
    (h1.prodMk h2).comp computableInPolyTime_eq_unary
  | r, .rel R ts => by
    let enc := encodeProdList
      (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool)) (envEncTyped r)
    have hS : ComputableInPolyTime enc (encodeFinRelStruct eP) (fun p ↦ p.1.1) :=
      (computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)
    have hSize : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.size) :=
      hS.comp (computableInPolyTime_structSize eP)
    have hEnv (i : Fin _) :
        ComputableInPolyTime enc unaryUnit (fun p ↦ envGet p.2 (esoTermVar (ts i))) :=
      (computableInPolyTime_snd _ _).comp (envGet_poly (esoTermVar (ts i)))
    have hTup := evalTupleNat_poly hSize (fun i p ↦ envGet p.2 (esoTermVar (ts i))) hEnv
    rcases R with ⟨P | ⟨⟩⟩ | e
    · rcases P with P₀ | q
      · -- Base predicate `P₀`: index into `encodeFinRelStruct eP S` at `predBlockOffset`.
        have hList : ComputableInPolyTime enc (id : List Bool → List Bool)
            (fun p ↦ encodeFinRelStruct eP p.1.1) :=
          hS.comp ((computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl)
        have hSum : ComputableInPolyTime enc unaryUnit
            (fun p ↦ ∑ j : Fin m, if j.1 < (eP P₀).1 then
              p.1.1.size ^ sig.arity (eP.symm j) else 0) :=
          computableInPolyTime_sum_unary _ fun j ↦ by
            by_cases hj : j.1 < (eP P₀).1
            · simpa [hj] using computableInPolyTime_pow_unary hSize (sig.arity (eP.symm j))
            · simpa [hj] using computableInPolyTime_const enc unaryUnit 0
        have hOff : ComputableInPolyTime enc unaryUnit
            (fun p ↦ predBlockOffset eP p.1.1.size (eP P₀)) :=
          (((hSize.comp computableInPolyTime_succ_unary).prodMk hSum).comp
            computableInPolyTime_add_unary).of_eq fun p ↦ by
              dsimp only [Function.comp_apply, predBlockOffset]
              rw [Finset.sum_filter]
        exact (hList.prodMk ((hOff.prodMk hTup).comp computableInPolyTime_add_unary)).comp
          computableInPolyTime_list_getD
      · -- Witness predicate `q`: index into the witness list `p.1.2` at `witBlockOffset`.
        have hWit : ComputableInPolyTime enc (id : List Bool → List Bool) (fun p ↦ p.1.2) :=
          (computableInPolyTime_fst _ _).comp (computableInPolyTime_snd _ _)
        have hSum : ComputableInPolyTime enc unaryUnit
            (fun p ↦ ∑ j : Fin k, if j.1 < q.down.1 then p.1.1.size ^ ar j else 0) :=
          computableInPolyTime_sum_unary _ fun j ↦ by
            by_cases hj : j.1 < q.down.1
            · simpa [hj] using computableInPolyTime_pow_unary hSize (ar j)
            · simpa [hj] using computableInPolyTime_const enc unaryUnit 0
        have hOff : ComputableInPolyTime enc unaryUnit
            (fun p ↦ witBlockOffset ar p.1.1.size q.down) :=
          hSum.of_eq fun p ↦ by dsimp only [witBlockOffset]; rw [Finset.sum_filter]
        exact (hWit.prodMk ((hOff.prodMk hTup).comp computableInPolyTime_add_unary)).comp
          computableInPolyTime_list_getD
    · exact computableInPolyTime_const enc encodeBool true
    · exact Empty.elim e
  | r, .imp φ ψ => (evalEsoBF_poly eP ar φ).not.or (evalEsoBF_poly eP ar ψ)
  | r, .all φ => by
    let enc := encodeProdList
      (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool)) (envEncTyped r)
    have hSize : ComputableInPolyTime enc unaryUnit (fun p ↦ p.1.1.size) :=
      ((computableInPolyTime_fst _ _).comp (computableInPolyTime_fst _ _)).comp
        (computableInPolyTime_structSize eP)
    have hStep : ComputableInPolyTime (encodeProdList enc unaryUnit)
        (encodeProdList (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool))
          (envEncTyped (r + 1)))
        (fun q : ((FinRelStruct sig × List Bool) × EnvT r) × ℕ ↦ (q.1.1, (q.1.2, q.2))) :=
      ((computableInPolyTime_fst enc unaryUnit).comp (computableInPolyTime_fst _ _)).prodMk
        (((computableInPolyTime_fst enc unaryUnit).comp (computableInPolyTime_snd _ _)).prodMk
          (computableInPolyTime_snd enc unaryUnit))
    exact hSize.forall_lt (hStep.comp (evalEsoBF_poly eP ar φ))

private def decodeWitnessRels {k : ℕ} (ar : Fin k → ℕ) (n : ℕ) (w : List Bool) :
    ∀ i : Fin k, Set (Fin (ar i) → Fin n) :=
  fun i ↦ {t | w.getD (witBlockOffset ar n i + tupleIdx t) false = true}

private lemma evalEsoBF_eq_true_iff {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    {k : ℕ} (ar : Fin k → ℕ) (S : FinRelStruct sig) (w : List Bool) :
    ∀ {r : ℕ} (φ : (relLanguageWithConst (sig.extend ar) Empty).BoundedFormula Empty r)
      (xs : Fin r → Fin S.size),
      evalEsoBF eP ar φ ((S, w), envOfFin xs) = true ↔
        @BoundedFormula.Realize _ (Fin S.size)
          (canonicalExtendStructure sig (fun P t ↦ S.rel P t = true)
            (decodeWitnessRels ar S.size w)) _ r φ Empty.elim xs
  | _, .falsum, _ => by
    let _ := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true)
      (decodeWitnessRels ar S.size w)
    simp [evalEsoBF, BoundedFormula.Realize]
  | _, .equal t₁ t₂, xs => by
    let _ := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true)
      (decodeWitnessRels ar S.size w)
    simp only [evalEsoBF, BoundedFormula.Realize, decide_eq_true_eq, envGet_envOfFin]
    conv_rhs => rw [esoTermVar_eq t₁, esoTermVar_eq t₂]
    simp only [Term.realize_var, Sum.elim_inr, Fin.ext_iff]
  | _, .rel R ts, xs => by
    let _ := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true)
      (decodeWitnessRels ar S.size w)
    have hreal : (fun i ↦ Term.realize (Sum.elim Empty.elim xs) (ts i)) =
        fun i ↦ xs (esoTermVar (ts i)) := funext fun i ↦ by rw [esoTermVar_eq (ts i)]; rfl
    rcases R with ⟨P | ⟨⟩⟩ | e
    · rcases P with P₀ | q
      · -- Base predicate `P₀`: compare encoded truth table bit with `S.rel P₀`.
        simp only [evalEsoBF, BoundedFormula.Realize, hreal]
        change (encodeFinRelStruct eP S).getD (predBlockOffset eP S.size (eP P₀) +
            evalTupleNat S.size (fun i ↦ envGet (envOfFin xs) (esoTermVar (ts i)))) false = true ↔
          S.rel P₀ (fun i ↦ xs (esoTermVar (ts i))) = true
        have hidx : evalTupleNat S.size (fun i ↦ envGet (envOfFin xs) (esoTermVar (ts i))) =
            tupleIdx (fun i ↦ xs (esoTermVar (ts i))) := by
          simp only [envGet_envOfFin]; exact evalTupleNat_eq_tupleIdx _
        rw [hidx]
        generalize hr : eP P₀ = r
        have hP : P₀ = eP.symm r := (eP.symm_apply_eq.mpr hr.symm).symm
        subst hP
        rw [getD_encodeFinRelStruct_pred eP S r (fun i ↦ xs (esoTermVar (ts i)))]
      · -- Witness predicate `q`: matches membership in `decodeWitnessRels`.
        simp only [evalEsoBF, BoundedFormula.Realize, hreal]
        change w.getD (witBlockOffset ar S.size q.down +
            evalTupleNat S.size (fun i ↦ envGet (envOfFin xs) (esoTermVar (ts i)))) false = true ↔
          w.getD (witBlockOffset ar S.size q.down +
            tupleIdx (fun i ↦ xs (esoTermVar (ts i)))) false = true
        have hidx : evalTupleNat S.size (fun i ↦ envGet (envOfFin xs) (esoTermVar (ts i))) =
            tupleIdx (fun i ↦ xs (esoTermVar (ts i))) := by
          simp only [envGet_envOfFin]; exact evalTupleNat_eq_tupleIdx _
        rw [hidx]
    · simp only [evalEsoBF, BoundedFormula.Realize]
      exact iff_of_true trivial trivial
    · exact Empty.elim e
  | _, .imp φ ψ, xs => by
    let _ := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true)
      (decodeWitnessRels ar S.size w)
    simp only [evalEsoBF, Bool.or_eq_true, Bool.not_eq_true', BoundedFormula.realize_imp,
      ← evalEsoBF_eq_true_iff eP ar S w φ xs, ← evalEsoBF_eq_true_iff eP ar S w ψ xs]
    cases evalEsoBF eP ar φ ((S, w), envOfFin xs) <;> simp
  | _, .all φ, xs => by
    let _ := canonicalExtendStructure sig (fun P t ↦ S.rel P t = true)
      (decodeWitnessRels ar S.size w)
    simp only [evalEsoBF, List.all_eq_true, List.mem_range, BoundedFormula.realize_all]
    refine ⟨fun h a ↦ ?_, fun h x hx ↦ ?_⟩
    · have ha := h a.1 a.2
      have hsnoc : envOfFin (Fin.snoc (α := fun _ ↦ Fin S.size) xs a) = (envOfFin xs, a.1) := by
        simp only [envOfFin, Fin.init_snoc, Fin.snoc_last]; rfl
      rw [← hsnoc] at ha
      exact (evalEsoBF_eq_true_iff eP ar S w φ (Fin.snoc xs a)).mp ha
    · have hsnoc : envOfFin (Fin.snoc (α := fun _ ↦ Fin S.size) xs ⟨x, hx⟩) = (envOfFin xs, x) := by
        simp only [envOfFin, Fin.init_snoc, Fin.snoc_last]; rfl
      rw [← hsnoc]
      exact (evalEsoBF_eq_true_iff eP ar S w φ (Fin.snoc xs ⟨x, hx⟩)).mpr (h ⟨x, hx⟩)

/-- Direction 1 of Fagin's theorem: every `ExistsSO`-definable class of finite relational
structures over a finite signature lies in `Computability.InNP`. -/
theorem existsSO_models_inNP {sig : RelSignature.{0}} {m : ℕ} (eP : sig.Pred ≃ Fin m)
    (Ψ : ExistsSO sig Empty) :
    Computability.InNP (encodeFinRelStruct eP)
      {S : FinRelStruct sig | Ψ.Models S.toRelInstance} := by
  classical
  rw [Computability.inNP_iff]
  -- Step 1: Build the polynomial witness-length bound and polynomial-time verifier `V`.
  let q : Polynomial ℕ := ∑ i : Fin Ψ.numFresh, Polynomial.X ^ Ψ.arities i
  let V : FinRelStruct sig × List Bool → Bool := fun p ↦ evalEsoBF eP Ψ.arities Ψ.body (p, ())
  have hV : ComputableInPolyTime
      (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool)) encodeBool V := by
    have hlift : ComputableInPolyTime
        (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool))
        (encodeProdList (encodeProdList (encodeFinRelStruct eP) (id : List Bool → List Bool))
          (envEncTyped 0))
        (fun p ↦ (p, ())) :=
      (computableInPolyTime_id _).prodMk (computableInPolyTime_const _ (envEncTyped 0) ())
    exact hlift.comp (evalEsoBF_poly eP Ψ.arities Ψ.body)
  refine ⟨q, V, hV, fun S ↦ ?_⟩
  simp only [Set.mem_ofPred_eq, S.models_existsSO_iff]
  constructor
  · -- Step 2: Completeness — serialize witnessing relations `Rs` into a witness bitstring `w`.
    rintro ⟨Rs, hRs⟩
    let w : List Bool := (List.finRange Ψ.numFresh).flatMap fun i ↦
      encodeRelTable S.size (Ψ.arities i) (fun t ↦ decide (t ∈ Rs i))
    have hwlen : w.length ≤ q.eval (encodeFinRelStruct eP S).length := by
      have hlen_w : w.length = ∑ i : Fin Ψ.numFresh, S.size ^ Ψ.arities i := by
        simp only [w, flatMap_len_finRange, length_encodeRelTable]
      have hle : S.size ≤ (encodeFinRelStruct eP S).length := by
        rw [length_encodeFinRelStruct, encStructLen]; omega
      rw [hlen_w, show q.eval (encodeFinRelStruct eP S).length =
          ∑ i : Fin Ψ.numFresh, (Polynomial.X ^ Ψ.arities i).eval
            (encodeFinRelStruct eP S).length from map_sum (Polynomial.evalRingHom _) _ _]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      rw [Polynomial.eval_pow, Polynomial.eval_X]
      exact Nat.pow_le_pow_left hle _
    have hdec : decodeWitnessRels Ψ.arities S.size w = Rs := funext fun i ↦ Set.ext fun t ↦ by
      have hlt : tupleIdx t < (encodeRelTable S.size (Ψ.arities i)
          (fun t ↦ decide (t ∈ Rs i))).length := by
        rw [length_encodeRelTable]; exact tupleIdx_lt t
      have h1 := getD_flatMap_finRange
        (fun j ↦ encodeRelTable S.size (Ψ.arities j) (fun t ↦ decide (t ∈ Rs j)))
        i (tupleIdx t) hlt
      simp only [decodeWitnessRels, Set.mem_ofPred_eq, witBlockOffset, w]
      simp only [length_encodeRelTable, getD_encodeRelTable] at h1
      rw [h1, decide_eq_true_iff]
    refine ⟨w, hwlen, ?_⟩
    dsimp only [V]
    rw [show (() : EnvT 0) = envOfFin Fin.elim0 from rfl,
      evalEsoBF_eq_true_iff eP Ψ.arities S w Ψ.body Fin.elim0, hdec]
    exact hRs
  · -- Step 3: Soundness — decode an accepted witness bitstring `w` back to fresh relations.
    rintro ⟨w, _, hw⟩
    refine ⟨decodeWitnessRels Ψ.arities S.size w, ?_⟩
    dsimp only [V] at hw
    rw [show (() : EnvT 0) = envOfFin Fin.elim0 from rfl,
      evalEsoBF_eq_true_iff eP Ψ.arities S w Ψ.body Fin.elim0] at hw
    exact hw

end PaperLib.Logic.SecondOrder
