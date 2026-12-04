/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Automata.PiecewiseExcluding
public import Mathlib.Computability.DFA
public import Mathlib.Computability.RegularExpressions
public import Mathlib.ModelTheory.Arithmetic.Presburger.Semilinear.Defs

import PaperLib.Computability.Automata.StateElimination
import Mathlib.Data.Fintype.Option

/-!
# Parikh Semilinearity of Regular Languages and Finite-Semigroup Product Fibers

This module proves Parikh's semilinearity theorem for regular expressions over arbitrary alphabets
and regular languages over finite alphabets, together with regularity and Parikh semilinearity of
finite-semigroup nonempty product fiber languages and sharpness counterexamples, all proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Parikh semilinearity**: additive identities for `List.countVec`, Parikh's theorem for
   arbitrary-alphabet regular expressions (`RegularExpression.isSemilinearSet_countVec`),
   and Parikh's theorem for regular languages over finite alphabets
   (`Language.IsRegular.isSemilinearSet_countVec`).
2. **Finite-semigroup product fibers**: left-associative semigroup fold
   `List.semigroupFold`, fiber language `Language.semigroupFiber`, deterministic
   recognizer `DFA.semigroupFiberDFA`, regularity
   `Language.isRegular_semigroupFiber`, and Parikh semilinearity
   `Language.isSemilinearSet_countVec_semigroupFiber`.
3. **Sharpness and membership witnesses**: membership and non-membership witnesses for
   `Language.semigroupFiber`, an infinite-alphabet regular language over `ℕ` whose Parikh
   image is not semilinear (`Language.exists_isRegular_not_isSemilinearSet_countVec`), and
   a finite-alphabet non-regular language over `Unit` whose Parikh image is not semilinear
   (`Language.exists_not_isSemilinearSet_countVec_fin`).

## Main definitions

* `List.semigroupFold`: left-associative nonempty semigroup product fold `List S → Option S`.
* `Language.semigroupFiber`: fiber language `{u : List S | u.semigroupFold = some b}`.
* `DFA.semigroupFiberDFA`: deterministic finite automaton over `Option S` recognizing
  `Language.semigroupFiber b`.

## Main results

* `List.countVec_append`, `List.countVec_cons`, `List.countVec_singleton`,
  `Language.image_countVec_zero`, `Language.image_countVec_one`,
  `Language.image_countVec_singleton_char`, `Language.image_countVec_add`,
  `Language.image_countVec_mul`, `Language.image_countVec_kstar`: Parikh map homomorphism laws.
* `RegularExpression.isSemilinearSet_countVec`, `Language.IsRegular.isSemilinearSet_countVec`:
  Parikh semilinearity of regular expressions and finite-alphabet regular languages.
* `Language.isRegular_semigroupFiber`, `Language.isSemilinearSet_countVec_semigroupFiber`:
  regularity and Parikh semilinearity of finite-semigroup product fibers.
* `Language.nil_notMem_semigroupFiber`, `Language.singleton_mem_semigroupFiber`,
  `Language.exists_isRegular_not_isSemilinearSet_countVec`,
  `Language.exists_not_isSemilinearSet_countVec_fin`: membership properties and sharpness
  counterexamples.

## References

* R. J. Parikh, *On context-free languages*, *J. ACM* 13 (1966), no. 4, 570–581,
  doi:10.1145/321356.321364, Zbl 0154.25801.
* S. Ginsburg and E. H. Spanier, *Semigroups, Presburger formulas, and languages*,
  *Pacific J. Math.* 16 (1966), no. 2, 285–296, doi:10.2140/pjm.1966.16.285.
* J. M. Howie, *Fundamentals of Semigroup Theory*, London Mathematical Society Monographs, New
  Series 12, Oxford University Press (1995), doi:10.1093/oso/9780198511946.001.0001,
  ISBN 0-19-851194-9.
* J. E. Hopcroft and J. D. Ullman, *Introduction to Automata Theory, Languages, and Computation*,
  Addison-Wesley, Reading, MA (1979), ISBN 0-201-02988-X, Zbl 0426.68001.

## Tags

Parikh theorem, semilinear set, regular language, regular expression, finite semigroup
-/

public section

open scoped Computability Pointwise

section ParikhSemilinearity

namespace List

variable {α : Type*}

/-- Letter-count vectors are additive under list concatenation. -/
@[simp, grind =]
theorem countVec_append [DecidableEq α] (u v : List α) :
    (u ++ v).countVec = u.countVec + v.countVec := by
  ext a
  simp [List.countVec_apply]

/-- Prepending a letter `a` adds the indicator vector `Pi.single a 1` to `u.countVec`. -/
@[simp, grind =]
theorem countVec_cons [DecidableEq α] (a : α) (u : List α) :
    (a :: u).countVec = Pi.single a 1 + u.countVec := by
  ext x
  rw [Pi.add_apply, List.countVec_apply, List.countVec_apply, List.count_cons, Pi.single_apply]
  by_cases h : x = a
  · subst h; simp [Nat.add_comm]
  · simp [h, beq_false_of_ne (Ne.symm h)]

/-- The letter-count vector of a singleton word `[a]` is `Pi.single a 1`. -/
theorem countVec_singleton [DecidableEq α] (a : α) :
    ([a] : List α).countVec = Pi.single a 1 := by
  simp

end List

namespace Language

variable {α : Type*}

/-- The Parikh image of the empty language `0 : Language α` is `∅`. -/
theorem image_countVec_zero [DecidableEq α] :
    List.countVec '' ((0 : Language α) : Set (List α)) = ∅ := by
  ext v; simp [Language.zero_def]

/-- The Parikh image of the unit language `1 : Language α` is `{0}`. -/
theorem image_countVec_one [DecidableEq α] :
    List.countVec '' ((1 : Language α) : Set (List α)) = {0} := by
  ext v; simp [Language.one_def]

/-- The Parikh image of a 1-letter singleton language `{[a]} : Language α` is
`{Pi.single a 1}`. -/
theorem image_countVec_singleton_char [DecidableEq α] (a : α) :
    List.countVec '' (({[a]} : Language α) : Set (List α)) = {Pi.single a 1} :=
  Set.image_singleton.trans (congrArg Set.singleton (List.countVec_singleton a))

/-- The Parikh image of a union `L₁ + L₂` is the union of the Parikh images of `L₁` and `L₂`. -/
theorem image_countVec_add [DecidableEq α] (L₁ L₂ : Language α) :
    List.countVec '' ((L₁ + L₂ : Language α) : Set (List α)) =
      List.countVec '' (L₁ : Set (List α)) ∪ List.countVec '' (L₂ : Set (List α)) :=
  Set.image_union _ _ _

/-- The Parikh image of a language concatenation `L₁ * L₂` is the pointwise sum of the Parikh
images of `L₁` and `L₂`. -/
theorem image_countVec_mul [DecidableEq α] (L₁ L₂ : Language α) :
    List.countVec '' ((L₁ * L₂ : Language α) : Set (List α)) =
      List.countVec '' (L₁ : Set (List α)) + List.countVec '' (L₂ : Set (List α)) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨w, hw, rfl⟩
    obtain ⟨u, hu, u', hu', rfl⟩ := Language.mem_mul.mp hw
    exact ⟨u.countVec, ⟨u, hu, rfl⟩, u'.countVec, ⟨u', hu', rfl⟩,
      (List.countVec_append u u').symm⟩
  · rintro _ ⟨_, ⟨u, hu, rfl⟩, _, ⟨u', hu', rfl⟩, rfl⟩
    exact ⟨u ++ u', Language.append_mem_mul hu hu', List.countVec_append u u'⟩

/-- The Parikh image of the Kleene star `L∗` equals the additive submonoid generated by the
Parikh image of `L`. -/
theorem image_countVec_kstar [DecidableEq α] (L : Language α) :
    List.countVec '' ((L∗ : Language α) : Set (List α)) =
      (AddSubmonoid.closure (List.countVec '' (L : Set (List α))) : Set (α → ℕ)) := by
  apply Set.Subset.antisymm
  · -- Step 1: every word in `L∗` flattens words from `L`, so its Parikh vector lies in closure.
    rintro _ ⟨w, hw, rfl⟩
    have hw' : w ∈ L∗ := hw
    rw [Language.mem_kstar] at hw'
    rcases hw' with ⟨S, rfl, hS⟩
    clear hw
    induction S with
    | nil => simp
    | cons y S ih =>
      rw [List.flatten_cons, List.countVec_append]
      exact AddSubmonoid.add_mem _
        (AddSubmonoid.subset_closure ⟨y, hS y List.mem_cons_self, rfl⟩)
        (ih fun z hz ↦ hS z (List.mem_cons_of_mem y hz))
  · -- Step 2: conversely, `AddSubmonoid.closure` is contained in the Parikh image of `L∗`.
    intro v hv
    induction hv using AddSubmonoid.closure_induction with
    | mem x hx =>
      rcases hx with ⟨w, hw, rfl⟩
      exact ⟨w, ⟨[w], by simp, fun y hy ↦ by
        rw [List.mem_singleton] at hy; subst hy; exact hw⟩, rfl⟩
    | zero => exact ⟨[], Language.nil_mem_kstar L, List.countVec_nil⟩
    | add x y _ _ ihx ihy =>
      rcases ihx with ⟨u, hu, rfl⟩
      rcases ihy with ⟨u', hu', rfl⟩
      obtain ⟨S₁, rfl, hS₁⟩ := Language.mem_kstar.mp hu
      obtain ⟨S₂, rfl, hS₂⟩ := Language.mem_kstar.mp hu'
      refine ⟨S₁.flatten ++ S₂.flatten, ⟨S₁ ++ S₂, by simp, fun z hz ↦ ?_⟩,
        List.countVec_append S₁.flatten S₂.flatten⟩
      rw [List.mem_append] at hz
      exact hz.elim (hS₁ z) (hS₂ z)

end Language

namespace RegularExpression

/-- **Parikh's Theorem for Regular Expressions**: over any alphabet `α` (possibly infinite), the
letter-count image `List.countVec '' P.matches'` of any regular expression `P` is a semilinear
subset of `α → ℕ`. -/
theorem isSemilinearSet_countVec {α : Type*} [DecidableEq α] (P : RegularExpression α) :
    IsSemilinearSet (List.countVec '' (P.matches' : Set (List α))) := by
  induction P with
  | zero =>
    rw [RegularExpression.zero_def, RegularExpression.matches'_zero, Language.image_countVec_zero]
    exact IsSemilinearSet.empty
  | epsilon =>
    rw [RegularExpression.one_def, RegularExpression.matches'_epsilon, Language.image_countVec_one]
    exact IsSemilinearSet.singleton 0
  | char a =>
    rw [RegularExpression.matches'_char, Language.image_countVec_singleton_char]
    exact IsSemilinearSet.singleton (Pi.single a 1)
  | plus P Q ihP ihQ =>
    rw [RegularExpression.plus_def, RegularExpression.matches'_add, Language.image_countVec_add]
    exact ihP.union ihQ
  | comp P Q ihP ihQ =>
    rw [RegularExpression.comp_def, RegularExpression.matches'_mul, Language.image_countVec_mul]
    exact ihP.add ihQ
  | star P ihP =>
    rw [RegularExpression.matches'_star, Language.image_countVec_kstar]
    exact ihP.closure

end RegularExpression

namespace Language

/-- **Parikh's Theorem for Regular Languages**: over any finite alphabet `α`, the Parikh image
`List.countVec '' L` of every regular language `L : Language α` is semilinear in `α → ℕ`. -/
theorem IsRegular.isSemilinearSet_countVec {α : Type*} [Finite α] [DecidableEq α] {L : Language α}
    (hL : L.IsRegular) : IsSemilinearSet (List.countVec '' (L : Set (List α))) := by
  obtain ⟨P, rfl⟩ := Language.isRegular_iff_exists_regularExpression.mp hL
  exact P.isSemilinearSet_countVec

end Language

section SemigroupProductFibers

namespace List

variable {S : Type*}

/-- Left-associative nonempty semigroup product fold `List S → Option S`, returning `none` on the
empty list and `some (s₁ * ⋯ * sₖ)` on nonempty lists `[s₁, …, sₖ]`. -/
@[expose] def semigroupFold [Mul S] : List S → Option S :=
  List.foldl (fun acc s ↦ match acc with | none => some s | some t => some (t * s)) none

/-- Definitional unfolding of `List.semigroupFold`. -/
theorem semigroupFold_def [Mul S] (u : List S) :
    u.semigroupFold =
      List.foldl (fun acc s ↦ match acc with | none => some s | some t => some (t * s)) none u :=
  rfl

/-- Folding `List.semigroupFold` over the empty list yields `none`. -/
@[simp, grind =]
theorem semigroupFold_nil [Mul S] : ([] : List S).semigroupFold = none := rfl

/-- Folding `List.semigroupFold` over a singleton list `[a]` yields `some a`. -/
@[simp, grind =]
theorem semigroupFold_singleton [Mul S] (a : S) : [a].semigroupFold = some a := rfl

private lemma foldl_semigroupStep_some_mul [Semigroup S] (x y : S) (v : List S) :
    List.foldl (fun acc s ↦ match acc with | none => some s | some t => some (t * s))
      (some (x * y)) v =
    (List.foldl (fun acc s ↦ match acc with | none => some s | some t => some (t * s))
      (some y) v).map (x * ·) := by
  induction v generalizing y with
  | nil => rfl
  | cons a v ih => simpa [List.foldl_cons, mul_assoc] using ih (y * a)

private lemma foldl_semigroupStep_some_ne_none [Mul S] (x : S) (v : List S) :
    List.foldl (fun acc s ↦ match acc with | none => some s | some t => some (t * s))
      (some x) v ≠ none := by
  induction v generalizing x with
  | nil => simp
  | cons a _ ih => exact ih (x * a)

/-- `u.semigroupFold = none` if and only if `u = []`. -/
@[simp, grind =]
theorem semigroupFold_eq_none_iff [Mul S] (u : List S) : u.semigroupFold = none ↔ u = [] := by
  cases u with
  | nil => simp
  | cons a u =>
    simp only [List.cons_ne_nil, iff_false]
    exact foldl_semigroupStep_some_ne_none a u

/-- On nonempty words `u ≠ []` and `v ≠ []` in a semigroup `S`, `List.semigroupFold` preserves
concatenation via `Option.map₂ (· * ·)`. -/
@[simp, grind =]
theorem semigroupFold_append_of_ne_nil [Semigroup S] {u v : List S} (hu : u ≠ []) (hv : v ≠ []) :
    (u ++ v).semigroupFold = Option.map₂ (· * ·) u.semigroupFold v.semigroupFold := by
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.mp ((semigroupFold_eq_none_iff u).not.mpr hu)
  cases v with
  | nil => exact (hv rfl).elim
  | cons a v' =>
    have hux : (u ++ a :: v').semigroupFold =
        List.foldl (fun acc s ↦ match acc with | none => some s | some t => some (t * s))
          (some x) (a :: v') := by
      rw [semigroupFold_def, List.foldl_append, ← semigroupFold_def, hx]
    have hy : (a :: v').semigroupFold =
        List.foldl (fun acc s ↦ match acc with | none => some s | some t => some (t * s))
          (some a) v' := rfl
    have hstep :
        List.foldl (fun acc s ↦ match acc with | none => some s | some t => some (t * s))
          (some x) (a :: v') = (a :: v').semigroupFold.map (x * ·) := by
      rw [List.foldl_cons, hy]
      exact foldl_semigroupStep_some_mul x a v'
    rw [hux, hstep, hx, Option.map₂_coe_left]

end List

namespace Language

variable {S : Type*}

/-- The fiber language `{u : List S | u.semigroupFold = some b}` of nonempty words over a
type `S` with multiplication multiplying to `b : S`. -/
@[expose] def semigroupFiber [Mul S] (b : S) : Language S :=
  {u : List S | u.semigroupFold = some b}

/-- Definitional unfolding of `Language.semigroupFiber`. -/
theorem semigroupFiber_def [Mul S] (b : S) :
    Language.semigroupFiber b = {u : List S | u.semigroupFold = some b} := rfl

/-- A word `u` lies in `Language.semigroupFiber b` iff `u.semigroupFold = some b`. -/
@[simp, grind =]
theorem mem_semigroupFiber_iff [Mul S] (b : S) (u : List S) :
    u ∈ Language.semigroupFiber b ↔ u.semigroupFold = some b := Iff.rfl

end Language

namespace DFA

variable {S : Type*}

/-- Deterministic finite automaton on state space `Option S` recognizing the product fiber
`Language.semigroupFiber b` of a type `S` with multiplication. -/
@[expose, simps] def semigroupFiberDFA [Mul S] (b : S) : DFA S (Option S) where
  step := fun acc s ↦ match acc with | none => some s | some t => some (t * s)
  start := none
  accept := {some b}

/-- Definitional unfolding of `DFA.semigroupFiberDFA`. -/
theorem semigroupFiberDFA_def [Mul S] (b : S) :
    DFA.semigroupFiberDFA b =
      { step := fun acc s ↦ match acc with | none => some s | some t => some (t * s)
        start := none
        accept := {some b} } := rfl

/-- Evaluating `DFA.semigroupFiberDFA b` on `u` returns `u.semigroupFold`. -/
@[simp]
theorem eval_semigroupFiberDFA [Mul S] (b : S) (u : List S) :
    (DFA.semigroupFiberDFA b).eval u = u.semigroupFold := rfl

/-- `DFA.semigroupFiberDFA b` accepts precisely `Language.semigroupFiber b`. -/
@[simp]
theorem accepts_semigroupFiberDFA [Mul S] (b : S) :
    (DFA.semigroupFiberDFA b).accepts = Language.semigroupFiber b := by
  ext u
  rw [DFA.mem_accepts, eval_semigroupFiberDFA, Language.mem_semigroupFiber_iff]
  rfl

end DFA

namespace Language

variable {S : Type*}

/-- For any finite type `S` with multiplication (in particular, any finite semigroup) and target
element `b : S`, the nonempty product fiber language `Language.semigroupFiber b` is regular. -/
theorem isRegular_semigroupFiber [Mul S] [Finite S] (b : S) :
    (Language.semigroupFiber b).IsRegular :=
  Language.isRegular_iff.mpr
    ⟨Option S, Fintype.ofFinite (Option S), DFA.semigroupFiberDFA b,
      DFA.accepts_semigroupFiberDFA b⟩

/-- For any finite type `S` with multiplication (in particular, any finite semigroup) and decidable
equality, and any target element `b : S`, the Parikh image
`List.countVec '' Language.semigroupFiber b` is semilinear in `S → ℕ`. -/
theorem isSemilinearSet_countVec_semigroupFiber [Mul S] [Finite S] [DecidableEq S] (b : S) :
    IsSemilinearSet (List.countVec '' (Language.semigroupFiber b : Set (List S))) :=
  (Language.isRegular_semigroupFiber b).isSemilinearSet_countVec

end Language

end SemigroupProductFibers

end ParikhSemilinearity

section SharpnessAndWitnesses

namespace Language

/-- The empty word never lies in `Language.semigroupFiber b`. -/
theorem nil_notMem_semigroupFiber {S : Type*} [Mul S] (b : S) :
    [] ∉ Language.semigroupFiber b := by
  simp

/-- The one-letter word `[b]` always lies in `Language.semigroupFiber b`. -/
theorem singleton_mem_semigroupFiber {S : Type*} [Mul S] (b : S) :
    [b] ∈ Language.semigroupFiber b := by
  simp

/-- Sharpness of `[Finite α]` in `Language.IsRegular.isSemilinearSet_countVec`: over the infinite
alphabet `ℕ`, the singleton-letter language `{w : List ℕ | w.length = 1}` is regular yet its
Parikh image is not semilinear. -/
theorem exists_isRegular_not_isSemilinearSet_countVec :
    ∃ L : Language ℕ, L.IsRegular ∧ ¬ IsSemilinearSet (List.countVec '' (L : Set (List ℕ))) := by
  -- Step 1: exhibit a 3-state DFA recognizing `{w : List ℕ | w.length = 1}`.
  let L : Language ℕ := {w : List ℕ | w.length = 1}
  let M : DFA ℕ (Fin 3) :=
    { step := fun s _ ↦ if s = 0 then 1 else 2
      start := 0
      accept := {1} }
  have htwo : ∀ u : List ℕ, M.evalFrom 2 u = 2 := fun u ↦ by
    induction u with
    | nil => rfl
    | cons a u ih => simpa [DFA.evalFrom_cons, M] using ih
  have hone : ∀ u : List ℕ, u ≠ [] → M.evalFrom 1 u = 2 := fun u hu ↦ by
    cases u with
    | nil => exact (hu rfl).elim
    | cons a u => simpa [DFA.evalFrom_cons, M] using htwo u
  have hmem : ∀ w : List ℕ, w ∈ L ↔ w.length = 1 := fun _ ↦ Iff.rfl
  have hreg : L.IsRegular := by
    refine ⟨Fin 3, inferInstance, M, ?_⟩
    ext w
    rw [hmem]
    rcases w with _ | ⟨a, _ | ⟨b, u⟩⟩
    · simp [DFA.mem_accepts, DFA.eval, M]
    · simp [DFA.mem_accepts, DFA.eval, M]
    · have hnot : M.eval (a :: b :: u) ≠ 1 := by
        have hs : M.step 0 a = 1 := rfl
        rw [DFA.eval, DFA.evalFrom_cons, hs, hone (b :: u) (List.cons_ne_nil _ _)]
        decide
      have hnot_acc : M.eval (a :: b :: u) ∉ M.accept := by simpa [M] using hnot
      simp [DFA.mem_accepts, hnot_acc]
  refine ⟨L, hreg, ?_⟩
  -- Step 2: compute `List.countVec '' L = Set.range (fun n ↦ Pi.single n 1)`.
  rintro ⟨T, hTfin, hTlin, hEq⟩
  have hS_eq : List.countVec '' (L : Set (List ℕ)) =
      Set.range (fun n : ℕ ↦ (Pi.single n 1 : ℕ → ℕ)) := by
    refine Set.ext fun f ↦ ?_
    rw [Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hlen : w.length = 1 := hw
      rcases w with _ | ⟨n, _ | ⟨b, u⟩⟩
      · simp at hlen
      · exact ⟨n, (List.countVec_singleton n).symm⟩
      · simp at hlen
    · rintro ⟨n, rfl⟩
      exact ⟨[n], rfl, List.countVec_singleton n⟩
  -- Step 3: every linear piece of `T` has zero periods, forcing `List.countVec '' L` finite.
  have hT_finite : ∀ t ∈ T, t.Finite := fun t ht ↦ by
    rcases hTlin t ht with ⟨a, p, -, rfl⟩
    have ha_mem : a ∈ List.countVec '' (L : Set (List ℕ)) := by
      rw [hEq]
      refine Set.mem_sUnion_of_mem ?_ ht
      rw [Set.mem_vadd_set]
      exact ⟨0, AddSubmonoid.zero_mem _, by simp⟩
    rw [hS_eq] at ha_mem
    rcases ha_mem with ⟨k, rfl⟩
    have hp_zero : ∀ v ∈ p, v = 0 := fun v hv ↦ by
      have hav : (Pi.single k 1 : ℕ → ℕ) + v ∈ List.countVec '' (L : Set (List ℕ)) := by
        rw [hEq]
        refine Set.mem_sUnion_of_mem ?_ ht
        rw [Set.mem_vadd_set]
        exact ⟨v, AddSubmonoid.subset_closure hv, rfl⟩
      rw [hS_eq] at hav
      rcases hav with ⟨m, hm⟩
      have hk : ((Pi.single k 1 : ℕ → ℕ) + v) k = (Pi.single m 1 : ℕ → ℕ) k :=
        congrFun hm.symm k
      simp only [Pi.add_apply, Pi.single_apply, ite_true] at hk
      have hmk : m = k := by
        by_contra hne
        rw [ite_eq_right (Ne.symm hne)] at hk
        omega
      subst hmk
      ext x
      have hx : ((Pi.single m 1 : ℕ → ℕ) + v) x = (Pi.single m 1 : ℕ → ℕ) x :=
        congrFun hm.symm x
      simp only [Pi.add_apply, Pi.zero_apply] at hx ⊢
      omega
    have hsub : (Pi.single k 1 : ℕ → ℕ) +ᵥ (AddSubmonoid.closure p : Set (ℕ → ℕ)) ⊆
        {Pi.single k 1} := by
      rintro x ⟨y, hy, rfl⟩
      have hy0 : y = 0 := by
        induction hy using AddSubmonoid.closure_induction with
        | mem z hz => exact hp_zero z hz
        | zero => rfl
        | add z₁ z₂ _ _ ih₁ ih₂ => simp [ih₁, ih₂]
      simp [hy0]
    exact (Set.finite_singleton _).subset hsub
  have hS_fin : (List.countVec '' (L : Set (List ℕ))).Finite := by
    rw [hEq]
    exact hTfin.sUnion hT_finite
  have hinj : Function.Injective (fun n : ℕ ↦ (Pi.single n 1 : ℕ → ℕ)) := fun m n hmn ↦ by
    have hm : (Pi.single m 1 : ℕ → ℕ) m = (Pi.single n 1 : ℕ → ℕ) m := congrFun hmn m
    simp only [Pi.single_apply, ite_true] at hm
    by_contra hne
    rw [ite_eq_right hne] at hm
    exact Nat.one_ne_zero hm
  have hinf : (List.countVec '' (L : Set (List ℕ))).Infinite := by
    rw [hS_eq]
    exact Set.infinite_range_of_injective hinj
  exact hinf hS_fin

/-- Over the finite alphabet `Unit`, the non-regular language `{List.replicate (n * n) () | n : ℕ}`
has non-semilinear Parikh image `{fun _ : Unit ↦ n * n | n : ℕ}`. -/
theorem exists_not_isSemilinearSet_countVec_fin :
    ∃ L : Language Unit, ¬ IsSemilinearSet (List.countVec '' (L : Set (List Unit))) := by
  let L : Language Unit := {w : List Unit | ∃ n : ℕ, w = List.replicate (n * n) ()}
  refine ⟨L, fun hsemi ↦ ?_⟩
  let ev : (Unit → ℕ) →+ ℕ :=
    { toFun := fun f ↦ f ()
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have himg : ev '' (List.countVec '' (L : Set (List Unit))) = {m : ℕ | ∃ n : ℕ, m = n * n} := by
    ext m
    simp only [Set.mem_image, Set.mem_ofPred_eq, ev, AddMonoidHom.coe_mk, ZeroHom.coe_mk, L]
    constructor
    · rintro ⟨_, ⟨w, ⟨n, rfl⟩, rfl⟩, rfl⟩
      exact ⟨n, by simp [List.countVec_apply]⟩
    · rintro ⟨n, rfl⟩
      exact ⟨(List.replicate (n * n) ()).countVec, ⟨List.replicate (n * n) (), ⟨n, rfl⟩, rfl⟩,
        by simp [List.countVec_apply]⟩
  have hsq : IsSemilinearSet {m : ℕ | ∃ n : ℕ, m = n * n} := by
    rw [← himg]
    exact hsemi.image ev
  obtain ⟨k, p, hp, hper⟩ := Nat.isSemilinearSet_iff_ultimately_periodic.mp hsq
  let n : ℕ := max k p + 1
  have hn_k : k ≤ n * n := by
    have hk : k ≤ n := le_trans (le_max_left k p) (Nat.le_succ _)
    exact le_trans hk (Nat.le_mul_self n)
  obtain ⟨m, hm⟩ := (hper (n * n) hn_k).mp ⟨n, rfl⟩
  have hnm : n < m := by
    by_contra hnot
    have hm_le : m ≤ n := Nat.le_of_not_lt hnot
    have hsq_le : m * m ≤ n * n := Nat.mul_le_mul hm_le hm_le
    omega
  have hle : (n + 1) * (n + 1) ≤ m * m := Nat.mul_le_mul hnm hnm
  have hexp : (n + 1) * (n + 1) = n * n + 2 * n + 1 := by
    calc (n + 1) * (n + 1)
      _ = n * n + n + (n + 1) := by rw [Nat.add_one_mul, Nat.mul_add_one]
      _ = n * n + 2 * n + 1 := by omega
  have hp_lt : p < n := Nat.lt_succ_of_le (le_max_right k p)
  omega

end Language

end SharpnessAndWitnesses
