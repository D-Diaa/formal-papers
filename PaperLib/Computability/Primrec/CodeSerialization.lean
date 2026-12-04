/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Primrec.Code
public import PaperLib.Computability.KolmogorovComplexity.Kraft

import Mathlib.Computability.Primrec.List
import Mathlib.Data.List.GetD
import Mathlib.Data.List.Infix
import Mathlib.InformationTheory.Coding.Kraft
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Polish Prefix-Free Serialization of Primitive Recursive Code Trees

This module constructs a 3-bit Polish prefix-free binary serialization `codeTreeBits` of
`Nat.Primrec.Code` abstract syntax trees with exact bit-length `3 * codeTreeSize c`, primitive
recursive streaming and whole-word decoders `decodeCodeTreeStep` and `decodeCodeTree`, Kraft sum
bounds, and a primitive recursive decidable prefix-freeness predicate `isPrefixFreeList` on finite
word lists under standard Lean axioms.

## Main declarations

- `PaperLib.codeTreeSize`, `PaperLib.codeTreeBits`: AST node count and 3-bit Polish prefix-free
  serialization of `Nat.Primrec.Code`, both primitive recursive via
  `Nat.Primrec.Code.primrec_recOn`.
- `PaperLib.decodeCodeTreeStep`, `PaperLib.decodeCodeTree`, `PaperLib.codeTreeBitsEquivRange`:
  primitive recursive streaming and whole-word Polish AST parsers, roundtrip lemmas, injectivity,
  prefix-freeness of `Set.range codeTreeBits`, equivalence onto the code range, and Kraft bounds.
- `PaperLib.isPrefixFreeList`, `PaperLib.primrecPred_isPrefixFreeList`,
  `PaperLib.isPrefixFreeList_map_of_isPrefixFree_range`,
  `PaperLib.isPrefixFreeList_map_codeTreeBits`: primitive recursive prefix-freeness predicate on
  finite lists of binary words and stability under mapping prefix-free encodings.
-/

public section

namespace PaperLib

open Computability InformationTheory Encodable
open scoped ENNReal

section PrivateHelpers

private lemma encode_le_of_suffix {α : Type*} [Encodable α] {u v : List α} (h : v <:+ u) :
    Encodable.encode v ≤ Encodable.encode u := by
  rcases h with ⟨pref, rfl⟩
  induction pref with
  | nil => simp
  | cons a pref ih =>
    rw [List.cons_append, Encodable.encode_list_cons]
    have hr := Nat.right_le_pair (Encodable.encode a) (Encodable.encode (pref ++ v))
    omega

private lemma encode_lt_cons {α : Type*} [Encodable α] (a : α) (l : List α) :
    Encodable.encode l < Encodable.encode (a :: l) := by
  rw [Encodable.encode_list_cons]
  have hr := Nat.right_le_pair (Encodable.encode a) (Encodable.encode l)
  omega

private lemma decodeCodeTreeBitsAux_step_cons (b₁ b₂ b₃ : Bool) (r : List Bool) :
    Encodable.encode r < Encodable.encode (b₁ :: b₂ :: b₃ :: r) :=
  (encode_lt_cons b₃ r).trans ((encode_lt_cons b₂ (b₃ :: r)).trans (encode_lt_cons b₁ _))

private lemma tsum_ennreal_two_inv_pow_of_inj {ι : Type*} (f : ι → List Bool)
    (hinj : Function.Injective f) (hpf : IsPrefixFree (Set.range f)) :
    (∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ (f i).length) ≤ 1 := by
  let e : ι ≃ Set.range f := Equiv.ofInjective f hinj
  have hsum : (∑' i : ι, (2 : ℝ≥0∞)⁻¹ ^ (f i).length) =
      ∑' u : Set.range f, (2 : ℝ≥0∞)⁻¹ ^ u.1.length := by
    rw [← e.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    simp [e]
  rw [hsum]
  exact hpf.tsum_ennreal_two_inv_pow_length_le_one

private lemma tsum_real_two_inv_pow_of_inj {ι : Type*} (f : ι → List Bool)
    (hinj : Function.Injective f) (hpf : IsPrefixFree (Set.range f)) :
    (∑' i : ι, (2 : ℝ)⁻¹ ^ (f i).length) ≤ 1 := by
  let e : ι ≃ Set.range f := Equiv.ofInjective f hinj
  have hsum : (∑' i : ι, (2 : ℝ)⁻¹ ^ (f i).length) =
      ∑' u : Set.range f, (2 : ℝ)⁻¹ ^ u.1.length := by
    rw [← e.tsum_eq]
    refine tsum_congr fun i ↦ ?_
    simp [e]
  rw [hsum]
  exact hpf.tsum_two_inv_pow_length_le_one

private def decodeCodeTreeAux : ℕ → List Bool → Option (Nat.Primrec.Code × List Bool)
  | 0, _ => none
  | _ + 1, false :: false :: false :: rest => some (.zero, rest)
  | _ + 1, false :: false :: true :: rest => some (.succ, rest)
  | _ + 1, false :: true :: false :: rest => some (.left, rest)
  | _ + 1, false :: true :: true :: rest => some (.right, rest)
  | fuel + 1, true :: false :: false :: rest =>
    match decodeCodeTreeAux fuel rest with
    | none => none
    | some (cf, r₁) =>
      match decodeCodeTreeAux fuel r₁ with
      | none => none
      | some (cg, r₂) => some (.pair cf cg, r₂)
  | fuel + 1, true :: false :: true :: rest =>
    match decodeCodeTreeAux fuel rest with
    | none => none
    | some (cf, r₁) =>
      match decodeCodeTreeAux fuel r₁ with
      | none => none
      | some (cg, r₂) => some (.comp cf cg, r₂)
  | fuel + 1, true :: true :: false :: rest =>
    match decodeCodeTreeAux fuel rest with
    | none => none
    | some (cf, r₁) =>
      match decodeCodeTreeAux fuel r₁ with
      | none => none
      | some (cg, r₂) => some (.prec cf cg, r₂)
  | _ + 1, _ => none

end PrivateHelpers

/-- Number of AST nodes in a `Nat.Primrec.Code` program tree. -/
def codeTreeSize : Nat.Primrec.Code → ℕ
  | .zero | .succ | .left | .right => 1
  | .pair cf cg | .comp cf cg | .prec cf cg => 1 + codeTreeSize cf + codeTreeSize cg

/-- Node count of `Code.zero`. -/
@[simp, grind =] lemma codeTreeSize_zero : codeTreeSize .zero = 1 := by rfl

/-- Node count of `Code.succ`. -/
@[simp, grind =] lemma codeTreeSize_succ : codeTreeSize .succ = 1 := by rfl

/-- Node count of `Code.left`. -/
@[simp, grind =] lemma codeTreeSize_left : codeTreeSize .left = 1 := by rfl

/-- Node count of `Code.right`. -/
@[simp, grind =] lemma codeTreeSize_right : codeTreeSize .right = 1 := by rfl

/-- Node count of `Code.pair cf cg`. -/
@[simp, grind =]
lemma codeTreeSize_pair (cf cg : Nat.Primrec.Code) :
    codeTreeSize (.pair cf cg) = 1 + codeTreeSize cf + codeTreeSize cg := by rfl

/-- Node count of `Code.comp cf cg`. -/
@[simp, grind =]
lemma codeTreeSize_comp (cf cg : Nat.Primrec.Code) :
    codeTreeSize (.comp cf cg) = 1 + codeTreeSize cf + codeTreeSize cg := by rfl

/-- Node count of `Code.prec cf cg`. -/
@[simp, grind =]
lemma codeTreeSize_prec (cf cg : Nat.Primrec.Code) :
    codeTreeSize (.prec cf cg) = 1 + codeTreeSize cf + codeTreeSize cg := by rfl

/-- Every `Nat.Primrec.Code` tree has size at least `1`. -/
theorem one_le_codeTreeSize (c : Nat.Primrec.Code) : 1 ≤ codeTreeSize c := by
  cases c <;> simp <;> omega

/-- `codeTreeSize` is primitive recursive. -/
theorem primrec_codeTreeSize : Primrec codeTreeSize := by
  have hadd :
      Primrec (fun a : Nat.Primrec.Code × Nat.Primrec.Code × Nat.Primrec.Code × ℕ × ℕ ↦
        1 + a.2.2.2.1 + a.2.2.2.2) :=
    Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 1)
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine (Nat.Primrec.Code.primrec_recOn (c := _root_.id) Primrec.id
    (Primrec.const 1) (Primrec.const 1) (Primrec.const 1) (Primrec.const 1)
    (pr := fun _ _ _ s₁ s₂ ↦ 1 + s₁ + s₂) hadd
    (co := fun _ _ _ s₁ s₂ ↦ 1 + s₁ + s₂) hadd
    (pc := fun _ _ _ s₁ s₂ ↦ 1 + s₁ + s₂) hadd).of_eq fun c ↦ ?_
  induction c <;> (dsimp only [_root_.id, Nat.Primrec.Code.recOn] at *; simp [*])

/-- 3-bit Polish prefix-free binary serialization of a `Nat.Primrec.Code` tree. -/
def codeTreeBits : Nat.Primrec.Code → List Bool
  | .zero => [false, false, false]
  | .succ => [false, false, true]
  | .left => [false, true, false]
  | .right => [false, true, true]
  | .pair cf cg => [true, false, false] ++ codeTreeBits cf ++ codeTreeBits cg
  | .comp cf cg => [true, false, true] ++ codeTreeBits cf ++ codeTreeBits cg
  | .prec cf cg => [true, true, false] ++ codeTreeBits cf ++ codeTreeBits cg

/-- Polish prefix bits of `Code.zero`. -/
@[simp, grind =] lemma codeTreeBits_zero : codeTreeBits .zero = [false, false, false] := by rfl

/-- Polish prefix bits of `Code.succ`. -/
@[simp, grind =] lemma codeTreeBits_succ : codeTreeBits .succ = [false, false, true] := by rfl

/-- Polish prefix bits of `Code.left`. -/
@[simp, grind =] lemma codeTreeBits_left : codeTreeBits .left = [false, true, false] := by rfl

/-- Polish prefix bits of `Code.right`. -/
@[simp, grind =] lemma codeTreeBits_right : codeTreeBits .right = [false, true, true] := by rfl

/-- Polish prefix bits of `Code.pair cf cg`. -/
@[simp, grind =]
lemma codeTreeBits_pair (cf cg : Nat.Primrec.Code) :
    codeTreeBits (.pair cf cg) = [true, false, false] ++ codeTreeBits cf ++ codeTreeBits cg := by
  rfl

/-- Polish prefix bits of `Code.comp cf cg`. -/
@[simp, grind =]
lemma codeTreeBits_comp (cf cg : Nat.Primrec.Code) :
    codeTreeBits (.comp cf cg) = [true, false, true] ++ codeTreeBits cf ++ codeTreeBits cg := by
  rfl

/-- Polish prefix bits of `Code.prec cf cg`. -/
@[simp, grind =]
lemma codeTreeBits_prec (cf cg : Nat.Primrec.Code) :
    codeTreeBits (.prec cf cg) = [true, true, false] ++ codeTreeBits cf ++ codeTreeBits cg := by
  rfl

/-- Exact bit-length `3 * codeTreeSize c` of `codeTreeBits c`. -/
@[simp, grind =]
lemma length_codeTreeBits (c : Nat.Primrec.Code) :
    (codeTreeBits c).length = 3 * codeTreeSize c := by
  induction c with
  | zero | succ | left | right => simp
  | pair cf cg ihf ihg =>
    simp only [codeTreeBits_pair, List.length_append, List.length_cons, List.length_nil, ihf, ihg,
      codeTreeSize_pair]
    omega
  | comp cf cg ihf ihg =>
    simp only [codeTreeBits_comp, List.length_append, List.length_cons, List.length_nil, ihf, ihg,
      codeTreeSize_comp]
    omega
  | prec cf cg ihf ihg =>
    simp only [codeTreeBits_prec, List.length_append, List.length_cons, List.length_nil, ihf, ihg,
      codeTreeSize_prec]
    omega

/-- `codeTreeBits` is primitive recursive via structural recursion on `Nat.Primrec.Code`. -/
theorem primrec_codeTreeBits : Primrec codeTreeBits := by
  have hstep (tag : List Bool) :
      Primrec (fun a : Nat.Primrec.Code × Nat.Primrec.Code × Nat.Primrec.Code ×
          List Bool × List Bool ↦
        tag ++ a.2.2.2.1 ++ a.2.2.2.2) :=
    Primrec.list_append.comp
      (Primrec.list_append.comp (Primrec.const tag)
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
      (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  refine (Nat.Primrec.Code.primrec_recOn (c := _root_.id) Primrec.id
    (Primrec.const [false, false, false])
    (Primrec.const [false, false, true])
    (Primrec.const [false, true, false])
    (Primrec.const [false, true, true])
    (pr := fun _ _ _ s₁ s₂ ↦ [true, false, false] ++ s₁ ++ s₂) (hstep [true, false, false])
    (co := fun _ _ _ s₁ s₂ ↦ [true, false, true] ++ s₁ ++ s₂) (hstep [true, false, true])
    (pc := fun _ _ _ s₁ s₂ ↦ [true, true, false] ++ s₁ ++ s₂) (hstep [true, true, false])).of_eq
    fun c ↦ ?_
  induction c with
  | zero | succ | left | right => rfl
  | pair cf cg ihf ihg | comp cf cg ihf ihg | prec cf cg ihf ihg =>
    dsimp only [_root_.id, Nat.Primrec.Code.recOn] at ihf ihg ⊢
    rw [ihf, ihg]
    rfl

private lemma decodeCodeTreeAux_append (c : Nat.Primrec.Code) (rest : List Bool) (fuel : ℕ)
    (hfuel : (codeTreeBits c ++ rest).length ≤ fuel) :
    decodeCodeTreeAux fuel (codeTreeBits c ++ rest) = some (c, rest) := by
  induction c generalizing rest fuel with
  | zero | succ | left | right =>
    rcases fuel with _ | fuel
    · simp at hfuel
    · simp [decodeCodeTreeAux]
  | pair cf cg ihf ihg =>
    rcases fuel with _ | fuel
    · simp at hfuel
    · have hf : (codeTreeBits cf ++ (codeTreeBits cg ++ rest)).length ≤ fuel := by
        simp only [codeTreeBits_pair, List.length_append, List.length_cons, List.length_nil]
          at hfuel ⊢; omega
      have hg : (codeTreeBits cg ++ rest).length ≤ fuel := by
        simp only [codeTreeBits_pair, List.length_append, List.length_cons, List.length_nil]
          at hfuel ⊢; omega
      simp only [codeTreeBits_pair, List.append_assoc, List.cons_append, List.nil_append]
      rw [decodeCodeTreeAux, ihf (codeTreeBits cg ++ rest) fuel hf]
      dsimp only
      rw [ihg rest fuel hg]
  | comp cf cg ihf ihg =>
    rcases fuel with _ | fuel
    · simp at hfuel
    · have hf : (codeTreeBits cf ++ (codeTreeBits cg ++ rest)).length ≤ fuel := by
        simp only [codeTreeBits_comp, List.length_append, List.length_cons, List.length_nil]
          at hfuel ⊢; omega
      have hg : (codeTreeBits cg ++ rest).length ≤ fuel := by
        simp only [codeTreeBits_comp, List.length_append, List.length_cons, List.length_nil]
          at hfuel ⊢; omega
      simp only [codeTreeBits_comp, List.append_assoc, List.cons_append, List.nil_append]
      rw [decodeCodeTreeAux, ihf (codeTreeBits cg ++ rest) fuel hf]
      dsimp only
      rw [ihg rest fuel hg]
  | prec cf cg ihf ihg =>
    rcases fuel with _ | fuel
    · simp at hfuel
    · have hf : (codeTreeBits cf ++ (codeTreeBits cg ++ rest)).length ≤ fuel := by
        simp only [codeTreeBits_prec, List.length_append, List.length_cons, List.length_nil]
          at hfuel ⊢; omega
      have hg : (codeTreeBits cg ++ rest).length ≤ fuel := by
        simp only [codeTreeBits_prec, List.length_append, List.length_cons, List.length_nil]
          at hfuel ⊢; omega
      simp only [codeTreeBits_prec, List.append_assoc, List.cons_append, List.nil_append]
      rw [decodeCodeTreeAux, ihf (codeTreeBits cg ++ rest) fuel hf]
      dsimp only
      rw [ihg rest fuel hg]

private lemma decodeCodeTreeAux_eq_some :
    ∀ (fuel : ℕ) (u : List Bool) (c : Nat.Primrec.Code) (rest : List Bool),
      decodeCodeTreeAux fuel u = some (c, rest) → u = codeTreeBits c ++ rest := by
  intro fuel
  induction fuel with
  | zero =>
    intro u c rest h
    simp [decodeCodeTreeAux] at h
  | succ fuel ih =>
    intro u c rest h
    rcases u with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, r⟩⟩⟩
    · simp [decodeCodeTreeAux] at h
    · simp [decodeCodeTreeAux] at h
    · simp [decodeCodeTreeAux] at h
    · cases b₁ <;> cases b₂ <;> cases b₃
      case true.true.true => simp [decodeCodeTreeAux] at h
      case false.false.false | false.false.true | false.true.false | false.true.true =>
        simp only [decodeCodeTreeAux, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩; simp
      all_goals
        rw [decodeCodeTreeAux] at h
        rcases h₁ : decodeCodeTreeAux fuel r with _ | ⟨cf, r₁⟩
        · simp [h₁] at h
        · simp only [h₁] at h
          rcases h₂ : decodeCodeTreeAux fuel r₁ with _ | ⟨cg, r₂⟩
          · simp [h₂] at h
          · simp only [h₂, Option.some.injEq, Prod.mk.injEq] at h
            rcases h with ⟨rfl, rfl⟩
            rw [ih r cf r₁ h₁, ih r₁ cg r₂ h₂]
            simp [List.append_assoc]

/-- Streaming Polish parser for `codeTreeBits`. -/
def decodeCodeTreeStep (u : List Bool) : Option (Nat.Primrec.Code × List Bool) :=
  decodeCodeTreeAux u.length u

/-- Exact streaming roundtrip `decodeCodeTreeStep (codeTreeBits c ++ rest) = some (c, rest)`. -/
@[simp, grind =]
lemma decodeCodeTreeStep_append (c : Nat.Primrec.Code) (rest : List Bool) :
    decodeCodeTreeStep (codeTreeBits c ++ rest) = some (c, rest) :=
  decodeCodeTreeAux_append c rest _ le_rfl

/-- Exact characterization of `decodeCodeTreeStep u = some (c, rest)`. -/
lemma decodeCodeTreeStep_eq_some_iff {u : List Bool} {c : Nat.Primrec.Code} {rest : List Bool} :
    decodeCodeTreeStep u = some (c, rest) ↔ u = codeTreeBits c ++ rest :=
  ⟨fun h ↦ decodeCodeTreeAux_eq_some u.length u c rest h, fun h ↦ by subst h; simp⟩

/-- Whole-word AST parser for `codeTreeBits`. -/
def decodeCodeTree (u : List Bool) : Option Nat.Primrec.Code :=
  match decodeCodeTreeStep u with
  | some (c, []) => some c
  | _ => none

/-- Definitional unfolding of `decodeCodeTree`. -/
lemma decodeCodeTree_def (u : List Bool) :
    decodeCodeTree u =
      match decodeCodeTreeStep u with
      | some (c, []) => some c
      | _ => none := by rfl

/-- Whole-word roundtrip `decodeCodeTree (codeTreeBits c) = some c`. -/
@[simp, grind =]
lemma decodeCodeTree_codeTreeBits (c : Nat.Primrec.Code) :
    decodeCodeTree (codeTreeBits c) = some c := by
  have h := decodeCodeTreeStep_append c []
  rw [List.append_nil] at h
  simp [decodeCodeTree_def, h]

/-- Exact characterization of `decodeCodeTree u = some c`. -/
lemma decodeCodeTree_eq_some_iff {u : List Bool} {c : Nat.Primrec.Code} :
    decodeCodeTree u = some c ↔ u = codeTreeBits c := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp⟩
  rw [decodeCodeTree_def] at h
  rcases hd : decodeCodeTreeStep u with _ | ⟨c', rest⟩
  · simp [hd] at h
  · cases rest with
    | nil =>
      simp only [hd, Option.some.injEq] at h
      subst h
      simpa using decodeCodeTreeStep_eq_some_iff.mp hd
    | cons _ _ => simp [hd] at h

/-- `codeTreeBits` is injective on `Nat.Primrec.Code`. -/
theorem codeTreeBits_injective : Function.Injective codeTreeBits := by
  intro c₁ c₂ h
  have hd := congr_arg decodeCodeTree h
  simp only [decodeCodeTree_codeTreeBits, Option.some.injEq] at hd
  exact hd

/-- Equality under `codeTreeBits` reduces to equality of `Nat.Primrec.Code` programs. -/
@[simp, grind =]
lemma codeTreeBits_inj {c₁ c₂ : Nat.Primrec.Code} :
    codeTreeBits c₁ = codeTreeBits c₂ ↔ c₁ = c₂ :=
  codeTreeBits_injective.eq_iff

/-- The image `Set.range codeTreeBits` is prefix-free. -/
theorem isPrefixFree_range_codeTreeBits : IsPrefixFree (Set.range codeTreeBits) := by
  rintro _ ⟨c₁, rfl⟩ _ ⟨c₂, rfl⟩ ⟨r, hr⟩
  have hd := congr_arg decodeCodeTreeStep hr
  rw [decodeCodeTreeStep_append, ← List.append_nil (codeTreeBits c₂),
    decodeCodeTreeStep_append] at hd
  simp only [Option.some.injEq, Prod.mk.injEq] at hd
  rw [hd.1]

private lemma decodeCodeTreeStep_bin_eq (b₂ b₃ : Bool)
    (mk : Nat.Primrec.Code → Nat.Primrec.Code → Nat.Primrec.Code)
    (hmk_code : ∀ cf cg, codeTreeBits (mk cf cg) =
      [true, b₂, b₃] ++ codeTreeBits cf ++ codeTreeBits cg)
    (hmk_tag : ∀ c r', (∃ rest', codeTreeBits c ++ r' = true :: b₂ :: b₃ :: rest') →
      ∃ cf cg, c = mk cf cg)
    (rest : List Bool) :
    decodeCodeTreeStep (true :: b₂ :: b₃ :: rest) =
      match decodeCodeTreeStep rest with
      | none => none
      | some (cf, r₁) =>
        match decodeCodeTreeStep r₁ with
        | none => none
        | some (cg, r₂) => some (mk cf cg, r₂) := by
  rcases h₁ : decodeCodeTreeStep rest with _ | ⟨cf, r₁⟩
  · rcases hne : decodeCodeTreeStep (true :: b₂ :: b₃ :: rest) with _ | ⟨c, r₂⟩
    · rfl
    · have heq := (decodeCodeTreeStep_eq_some_iff.mp hne).symm
      obtain ⟨c₁, c₂, rfl⟩ := hmk_tag c r₂ ⟨rest, heq⟩
      rw [hmk_code] at heq
      simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and,
        List.append_assoc] at heq
      have hstep : decodeCodeTreeStep rest = some (c₁, codeTreeBits c₂ ++ r₂) := by
        rw [← heq]; simp
      simp [h₁] at hstep
  · dsimp only
    rcases h₂ : decodeCodeTreeStep r₁ with _ | ⟨cg, r₂⟩
    · dsimp only
      rcases hne : decodeCodeTreeStep (true :: b₂ :: b₃ :: rest) with _ | ⟨c, r₂'⟩
      · rfl
      · have heq := (decodeCodeTreeStep_eq_some_iff.mp hne).symm
        obtain ⟨c₁, c₂, rfl⟩ := hmk_tag c r₂' ⟨rest, heq⟩
        rw [hmk_code] at heq
        simp only [List.cons_append, List.nil_append, List.cons.injEq, true_and,
          List.append_assoc] at heq
        have h1' := decodeCodeTreeStep_eq_some_iff.mp h₁
        have hstep : decodeCodeTreeStep (codeTreeBits c₁ ++ (codeTreeBits c₂ ++ r₂')) =
            some (c₁, codeTreeBits c₂ ++ r₂') := by simp
        rw [heq, h1'] at hstep
        simp only [decodeCodeTreeStep_append, Option.some.injEq, Prod.mk.injEq] at hstep
        rcases hstep with ⟨rfl, hr₁⟩
        have h2' : decodeCodeTreeStep r₁ = some (c₂, r₂') := by rw [hr₁]; simp
        simp [h₂] at h2'
    · dsimp only
      have h1' := decodeCodeTreeStep_eq_some_iff.mp h₁
      have h2' := decodeCodeTreeStep_eq_some_iff.mp h₂
      have hu : true :: b₂ :: b₃ :: rest = codeTreeBits (mk cf cg) ++ r₂ := by
        rw [hmk_code, h1', h2']; simp [List.append_assoc]
      exact decodeCodeTreeStep_eq_some_iff.mpr hu

/-- Public structural unfolding of `decodeCodeTreeStep`. -/
lemma decodeCodeTreeStep_def (u : List Bool) :
    decodeCodeTreeStep u =
      match u with
      | false :: false :: false :: rest => some (.zero, rest)
      | false :: false :: true :: rest => some (.succ, rest)
      | false :: true :: false :: rest => some (.left, rest)
      | false :: true :: true :: rest => some (.right, rest)
      | true :: false :: false :: rest =>
        match decodeCodeTreeStep rest with
        | none => none
        | some (cf, r₁) =>
          match decodeCodeTreeStep r₁ with
          | none => none
          | some (cg, r₂) => some (.pair cf cg, r₂)
      | true :: false :: true :: rest =>
        match decodeCodeTreeStep rest with
        | none => none
        | some (cf, r₁) =>
          match decodeCodeTreeStep r₁ with
          | none => none
          | some (cg, r₂) => some (.comp cf cg, r₂)
      | true :: true :: false :: rest =>
        match decodeCodeTreeStep rest with
        | none => none
        | some (cf, r₁) =>
          match decodeCodeTreeStep r₁ with
          | none => none
          | some (cg, r₂) => some (.prec cf cg, r₂)
      | _ => none := by
  rcases u with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, rest⟩⟩⟩
  · unfold decodeCodeTreeStep; simp [decodeCodeTreeAux]
  · unfold decodeCodeTreeStep; simp [decodeCodeTreeAux]
  · unfold decodeCodeTreeStep; simp [decodeCodeTreeAux]
  · cases b₁ <;> cases b₂ <;> cases b₃
    · rfl
    · rfl
    · rfl
    · rfl
    · exact decodeCodeTreeStep_bin_eq false false .pair codeTreeBits_pair
        (fun c r' ⟨rest', h⟩ ↦ by cases c <;> simp at h; exact ⟨_, _, rfl⟩) rest
    · exact decodeCodeTreeStep_bin_eq false true .comp codeTreeBits_comp
        (fun c r' ⟨rest', h⟩ ↦ by cases c <;> simp at h; exact ⟨_, _, rfl⟩) rest
    · exact decodeCodeTreeStep_bin_eq true false .prec codeTreeBits_prec
        (fun c r' ⟨rest', h⟩ ↦ by cases c <;> simp at h; exact ⟨_, _, rfl⟩) rest
    · unfold decodeCodeTreeStep; simp [decodeCodeTreeAux]

/-- `decodeCodeTreeStep` is primitive recursive via strong recursion on `Encodable.encode u`. -/
theorem primrec_decodeCodeTreeStep : Primrec decodeCodeTreeStep := by
  let f : Unit → ℕ → Option (Nat.Primrec.Code × List Bool) := fun _ n ↦
    match Encodable.decode₂ (List Bool) n with
    | none => none
    | some u => decodeCodeTreeStep u
  let binCode (b₂ b₃ : Bool) (cf cg : Nat.Primrec.Code) : Nat.Primrec.Code :=
    bif !b₂ then (bif !b₃ then .pair cf cg else .comp cf cg) else .prec cf cg
  let g : Unit → List (Option (Nat.Primrec.Code × List Bool)) →
      Option (Option (Nat.Primrec.Code × List Bool)) := fun _ L ↦
    match Encodable.decode₂ (List Bool) L.length with
    | none => some none
    | some u =>
      if u.length < 3 then some none
      else
        let b₁ := u.getD 0 false
        let b₂ := u.getD 1 false
        let b₃ := u.getD 2 false
        let rest := u.drop 3
        if !b₁ then
          some (some (bif !b₂ then (bif !b₃ then .zero else .succ)
            else (bif !b₃ then .left else .right), rest))
        else if b₂ && b₃ then
          some none
        else
          match L.getD (Encodable.encode rest) none with
          | none => some none
          | some (cf, r₁) =>
            match L.getD (Encodable.encode r₁) none with
            | none => some none
            | some (cg, r₂) => some (some (binCode b₂ b₃ cf cg, r₂))
  have hdec2 : Primrec (Encodable.decode₂ (List Bool)) := Primrec.decode₂
  have hbin : Primrec (fun p : (Bool × Bool) × (Nat.Primrec.Code × Nat.Primrec.Code) ↦
      binCode p.1.1 p.1.2 p.2.1 p.2.2) := by
    have hb2 : Primrec (fun p : (Bool × Bool) × (Nat.Primrec.Code × Nat.Primrec.Code) ↦ p.1.1) :=
      Primrec.fst.comp Primrec.fst
    have hb3 : Primrec (fun p : (Bool × Bool) × (Nat.Primrec.Code × Nat.Primrec.Code) ↦ p.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hcf : Primrec (fun p : (Bool × Bool) × (Nat.Primrec.Code × Nat.Primrec.Code) ↦ p.2.1) :=
      Primrec.fst.comp Primrec.snd
    have hcg : Primrec (fun p : (Bool × Bool) × (Nat.Primrec.Code × Nat.Primrec.Code) ↦ p.2.2) :=
      Primrec.snd.comp Primrec.snd
    exact Primrec.cond (Primrec.not.comp hb2)
      (Primrec.cond (Primrec.not.comp hb3)
        (Nat.Primrec.Code.primrec₂_pair.comp hcf hcg)
        (Nat.Primrec.Code.primrec₂_comp.comp hcf hcg))
      (Nat.Primrec.Code.primrec₂_prec.comp hcf hcg)
  have hg : Primrec₂ g := by
    refine Primrec₂.mk ?_
    have hL : Primrec (fun p : Unit × List (Option (Nat.Primrec.Code × List Bool)) ↦ p.2) :=
      Primrec.snd
    have huOpt : Primrec (fun p : Unit × List (Option (Nat.Primrec.Code × List Bool)) ↦
        Encodable.decode₂ (List Bool) p.2.length) :=
      hdec2.comp (Primrec.list_length.comp hL)
    let stepFn : (Unit × List (Option (Nat.Primrec.Code × List Bool))) → List Bool →
        Option (Nat.Primrec.Code × List Bool) := fun p u ↦
      if u.length < 3 then none
      else
        let b₁ := u.getD 0 false
        let b₂ := u.getD 1 false
        let b₃ := u.getD 2 false
        let rest := u.drop 3
        if !b₁ then
          some (bif !b₂ then (bif !b₃ then .zero else .succ)
            else (bif !b₃ then .left else .right), rest)
        else if b₂ && b₃ then
          none
        else
          (p.2.getD (Encodable.encode rest) none).bind fun p₁ ↦
            (p.2.getD (Encodable.encode p₁.2) none).map fun p₂ ↦
              (binCode b₂ b₃ p₁.1 p₂.1, p₂.2)
    have hstep : Primrec₂ stepFn := by
      refine Primrec₂.mk ?_
      have hLq : Primrec (fun q : (Unit × List (Option (Nat.Primrec.Code × List Bool))) ×
          List Bool ↦ q.1.2) := Primrec.snd.comp Primrec.fst
      have huq : Primrec (fun q : (Unit × List (Option (Nat.Primrec.Code × List Bool))) ×
          List Bool ↦ q.2) := Primrec.snd
      have hb₁ : Primrec (fun q : (Unit × List (Option (Nat.Primrec.Code × List Bool))) ×
          List Bool ↦ q.2.getD 0 false) :=
        (Primrec.list_getD false).comp huq (Primrec.const 0)
      have hb₂ : Primrec (fun q : (Unit × List (Option (Nat.Primrec.Code × List Bool))) ×
          List Bool ↦ q.2.getD 1 false) :=
        (Primrec.list_getD false).comp huq (Primrec.const 1)
      have hb₃ : Primrec (fun q : (Unit × List (Option (Nat.Primrec.Code × List Bool))) ×
          List Bool ↦ q.2.getD 2 false) :=
        (Primrec.list_getD false).comp huq (Primrec.const 2)
      have hrest : Primrec (fun q : (Unit × List (Option (Nat.Primrec.Code × List Bool))) ×
          List Bool ↦ q.2.drop 3) :=
        Primrec.list_drop.comp (Primrec.const 3) huq
      have hleaf : Primrec (fun q : (Unit × List (Option (Nat.Primrec.Code × List Bool))) ×
          List Bool ↦
          some (bif !(q.2.getD 1 false) then (bif !(q.2.getD 2 false) then Nat.Primrec.Code.zero
            else Nat.Primrec.Code.succ) else (bif !(q.2.getD 2 false) then Nat.Primrec.Code.left
            else Nat.Primrec.Code.right), q.2.drop 3)) :=
        Primrec.option_some.comp ((Primrec.cond (Primrec.not.comp hb₂)
          (Primrec.cond (Primrec.not.comp hb₃)
            (Primrec.const Nat.Primrec.Code.zero) (Primrec.const Nat.Primrec.Code.succ))
          (Primrec.cond (Primrec.not.comp hb₃)
            (Primrec.const Nat.Primrec.Code.left) (Primrec.const Nat.Primrec.Code.right))).pair
          hrest)
      have ho₁ : Primrec (fun q : (Unit × List (Option (Nat.Primrec.Code × List Bool))) ×
          List Bool ↦ q.1.2.getD (Encodable.encode (q.2.drop 3)) none) :=
        (Primrec.list_getD none).comp hLq (Primrec.encode.comp hrest)
      have ho₂ : Primrec₂ (fun q : (Unit × List (Option (Nat.Primrec.Code × List Bool))) ×
          List Bool ↦ fun p₁ : Nat.Primrec.Code × List Bool ↦
          q.1.2.getD (Encodable.encode p₁.2) none) :=
        Primrec₂.mk <| (Primrec.list_getD none).comp (hLq.comp Primrec.fst)
          (Primrec.encode.comp (Primrec.snd.comp Primrec.snd))
      have hcomb : Primrec₂ (fun qp₁ : ((Unit × List (Option (Nat.Primrec.Code × List Bool))) ×
          List Bool) × (Nat.Primrec.Code × List Bool) ↦ fun p₂ : Nat.Primrec.Code × List Bool ↦
          (binCode (qp₁.1.2.getD 1 false) (qp₁.1.2.getD 2 false) qp₁.2.1 p₂.1, p₂.2)) :=
        Primrec₂.mk <| (hbin.comp (((hb₂.comp (Primrec.fst.comp Primrec.fst)).pair
          (hb₃.comp (Primrec.fst.comp Primrec.fst))).pair
          ((Primrec.fst.comp (Primrec.snd.comp Primrec.fst)).pair
            (Primrec.fst.comp Primrec.snd)))).pair (Primrec.snd.comp Primrec.snd)
      have hbind : Primrec (fun q : (Unit × List (Option (Nat.Primrec.Code × List Bool))) ×
          List Bool ↦
          (q.1.2.getD (Encodable.encode (q.2.drop 3)) none).bind fun p₁ ↦
            (q.1.2.getD (Encodable.encode p₁.2) none).map fun p₂ ↦
              (binCode (q.2.getD 1 false) (q.2.getD 2 false) p₁.1 p₂.1, p₂.2)) :=
        Primrec.option_bind ho₁ <| Primrec₂.mk <|
          Primrec.option_map (ho₂.comp Primrec.fst Primrec.snd) hcomb
      exact Primrec.ite (Primrec.nat_lt.comp (Primrec.list_length.comp huq) (Primrec.const 3))
        (Primrec.const none)
        (Primrec.ite (Primrec.eq.comp (Primrec.not.comp hb₁) (Primrec.const true)) hleaf
          (Primrec.ite (Primrec.eq.comp (Primrec.and.comp hb₂ hb₃) (Primrec.const true))
            (Primrec.const none) hbind))
    have hout := Primrec.option_map huOpt hstep
    have hfin : Primrec (fun p : Unit × List (Option (Nat.Primrec.Code × List Bool)) ↦
        some (((Encodable.decode₂ (List Bool) p.2.length).map (stepFn p)).getD none)) :=
      Primrec.option_some.comp (Primrec.option_getD.comp hout (Primrec.const none))
    refine hfin.of_eq fun ⟨_, L⟩ ↦ ?_
    dsimp only [g, stepFn]
    rcases Encodable.decode₂ (List Bool) L.length with _ | u
    · simp
    · simp only [Option.map_some, Option.getD_some]
      split_ifs <;> try rfl
      rcases L.getD (Encodable.encode (u.drop 3)) none with _ | ⟨cf, r₁⟩
      · simp
      · simp only [Option.bind_some]
        rcases L.getD (Encodable.encode r₁) none with _ | ⟨cg, r₂⟩ <;> simp
  have hstrong : Primrec₂ f := by
    refine Primrec.nat_strong_rec f hg fun _ n ↦ ?_
    dsimp only [g, f]
    simp only [List.length_map, List.length_range]
    rcases hdn : Encodable.decode₂ (List Bool) n with _ | u
    · simp
    · have henc : Encodable.encode u = n := Encodable.decode₂_eq_some.mp hdn
      simp only
      rcases u with _ | ⟨b₁, _ | ⟨b₂, _ | ⟨b₃, rest⟩⟩⟩
      · simp [decodeCodeTreeStep_def]
      · simp [decodeCodeTreeStep_def]
      · simp [decodeCodeTreeStep_def]
      · have hlen3 : ¬ (b₁ :: b₂ :: b₃ :: rest).length < 3 := by simp
        have hdrop : (b₁ :: b₂ :: b₃ :: rest).drop 3 = rest := rfl
        have hr_lt : Encodable.encode rest < n := by
          rw [← henc]
          exact decodeCodeTreeBitsAux_step_cons b₁ b₂ b₃ rest
        have hget_rest : ((List.range n).map (f ())).getD (Encodable.encode rest) none =
            decodeCodeTreeStep rest := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr_lt]
          simp [f, Encodable.decode₂_encode]
        dsimp only [f] at hget_rest
        rw [ite_eq_right_iff.mpr fun h ↦ (hlen3 h).elim, hdrop]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
        cases b₁
        · cases b₂ <;> cases b₃ <;> simp [decodeCodeTreeStep_def]
        · cases b₂ <;> cases b₃
          case true.true => simp [decodeCodeTreeStep_def]
          all_goals
            simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, Bool.false_and,
              Bool.and_false]
            rw [hget_rest]
            conv_rhs => rw [decodeCodeTreeStep_def]
            dsimp only
            rcases hr1 : decodeCodeTreeStep rest with _ | ⟨cf, r₁⟩
            · rfl
            · dsimp only
              have hr1_suf : r₁ <:+ rest :=
                ⟨codeTreeBits cf, (decodeCodeTreeStep_eq_some_iff.mp hr1).symm⟩
              have hr1_lt : Encodable.encode r₁ < n :=
                (encode_le_of_suffix hr1_suf).trans_lt hr_lt
              have hget_r1 : ((List.range n).map (f ())).getD (Encodable.encode r₁) none =
                  decodeCodeTreeStep r₁ := by
                rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hr1_lt]
                simp [f, Encodable.decode₂_encode]
              dsimp only [f] at hget_r1
              rw [hget_r1]
              rcases decodeCodeTreeStep r₁ with _ | ⟨cg, r₂⟩ <;> rfl
  refine (hstrong.comp (Primrec.const ()) Primrec.encode).of_eq fun u ↦ ?_
  simp [f, Encodable.decode₂_encode]

/-- `decodeCodeTree` is primitive recursive. -/
theorem primrec_decodeCodeTree : Primrec decodeCodeTree := by
  have h1 : Primrec (fun u : List Bool ↦ (decodeCodeTreeStep u).isSome) :=
    Primrec.option_isSome.comp primrec_decodeCodeTreeStep
  have hp : Primrec (fun u : List Bool ↦
      (decodeCodeTreeStep u).getD (Nat.Primrec.Code.zero, [])) :=
    Primrec.option_getD.comp primrec_decodeCodeTreeStep
      (Primrec.const (Nat.Primrec.Code.zero, []))
  have hcond : PrimrecPred (fun u : List Bool ↦
      (decodeCodeTreeStep u).isSome = true ∧
        ((decodeCodeTreeStep u).getD (Nat.Primrec.Code.zero, [])).2 = []) :=
    (Primrec.eq.comp h1 (Primrec.const true)).and
      (Primrec.eq.comp (Primrec.snd.comp hp) (Primrec.const []))
  have hres : Primrec (fun u : List Bool ↦
      if (decodeCodeTreeStep u).isSome = true ∧
          ((decodeCodeTreeStep u).getD (Nat.Primrec.Code.zero, [])).2 = [] then
        some ((decodeCodeTreeStep u).getD (Nat.Primrec.Code.zero, [])).1
      else
        none) :=
    Primrec.ite hcond (Primrec.option_some.comp (Primrec.fst.comp hp)) (Primrec.const none)
  refine hres.of_eq fun u ↦ ?_
  rw [decodeCodeTree_def]
  rcases decodeCodeTreeStep u with _ | ⟨c, rest⟩
  · simp
  · cases rest <;> simp

/-- Kraft inequality in `ℝ≥0∞` for `codeTreeBits`. -/
theorem tsum_ennreal_two_inv_pow_codeTreeBits_le_one :
    (∑' c : Nat.Primrec.Code, (2 : ℝ≥0∞)⁻¹ ^ (codeTreeBits c).length) ≤ 1 :=
  tsum_ennreal_two_inv_pow_of_inj codeTreeBits codeTreeBits_injective
    isPrefixFree_range_codeTreeBits

/-- Kraft inequality in `ℝ` for `codeTreeBits`. -/
theorem tsum_real_two_inv_pow_codeTreeBits_le_one :
    (∑' c : Nat.Primrec.Code, (2 : ℝ)⁻¹ ^ (codeTreeBits c).length) ≤ 1 :=
  tsum_real_two_inv_pow_of_inj codeTreeBits codeTreeBits_injective
    isPrefixFree_range_codeTreeBits

/-- Constructive equivalence `Nat.Primrec.Code ≃ Set.range codeTreeBits`. -/
def codeTreeBitsEquivRange : Nat.Primrec.Code ≃ Set.range codeTreeBits where
  toFun c := ⟨codeTreeBits c, c, rfl⟩
  invFun u := (decodeCodeTree u.1).getD .zero
  left_inv c := by simp
  right_inv u := by
    rcases u with ⟨_, c, rfl⟩
    exact Subtype.ext (by simp)

/-- Forward evaluation of `codeTreeBitsEquivRange`. -/
@[simp, grind =]
lemma codeTreeBitsEquivRange_apply (c : Nat.Primrec.Code) :
    (codeTreeBitsEquivRange c : List Bool) = codeTreeBits c := by rfl

/-- Inverse evaluation of `codeTreeBitsEquivRange`. -/
@[simp, grind =]
lemma codeTreeBitsEquivRange_symm_apply (c : Nat.Primrec.Code) :
    codeTreeBitsEquivRange.symm ⟨codeTreeBits c, c, rfl⟩ = c :=
  codeTreeBitsEquivRange.left_inv c

/-- Decidable prefix-freeness predicate on a finite list `L : List (List Bool)` of binary words. -/
def isPrefixFreeList (L : List (List Bool)) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x <+: y → x = y

/-- Definitional unfolding of `isPrefixFreeList`. -/
lemma isPrefixFreeList_def (L : List (List Bool)) :
    isPrefixFreeList L = (∀ x ∈ L, ∀ y ∈ L, x <+: y → x = y) := by rfl

/-- Characterization of `isPrefixFreeList L` by `InformationTheory.IsPrefixFree` on
`{x | x ∈ L}`. -/
lemma isPrefixFreeList_iff_isPrefixFree (L : List (List Bool)) :
    isPrefixFreeList L ↔ IsPrefixFree {x : List Bool | x ∈ L} :=
  ⟨fun h x hx y hy hxy ↦ h x hx y hy hxy, fun h x hx y hy hxy ↦ h x hx y hy hxy⟩

/-- `isPrefixFreeList` is primitive recursive via `List.primrecRel_isPrefix`. -/
theorem primrecPred_isPrefixFreeList : PrimrecPred isPrefixFreeList := by
  have hrel : PrimrecRel (fun y x : List Bool ↦ x <+: y → x = y) :=
    Primrec.primrecPred <|
      (Primrec.ite (List.primrecRel_isPrefix.comp Primrec.snd Primrec.fst)
        (Primrec.ite (Primrec.eq.comp Primrec.snd Primrec.fst)
          (Primrec.const true) (Primrec.const false))
        (Primrec.const true)).of_eq fun p ↦ by
        by_cases h1 : p.2 <+: p.1 <;> by_cases h2 : p.2 = p.1 <;> simp [h1, h2]
  have hinner :
      PrimrecRel (fun (L : List (List Bool)) (x : List Bool) ↦ ∀ y ∈ L, x <+: y → x = y) :=
    PrimrecRel.forall_mem_list hrel
  have houter : PrimrecRel (fun (L₁ L₂ : List (List Bool)) ↦
      ∀ x ∈ L₁, ∀ y ∈ L₂, x <+: y → x = y) :=
    PrimrecRel.forall_mem_list (hinner.comp Primrec.snd Primrec.fst)
  let _instDec : DecidablePred isPrefixFreeList :=
    fun L ↦ decidable_of_iff (∀ x ∈ L, ∀ y ∈ L, x <+: y → x = y) (by rw [isPrefixFreeList_def])
  exact Primrec.primrecPred <|
    (houter.comp Primrec.id Primrec.id).decide.of_eq fun L ↦
      decide_eq_decide.mpr (by simp [isPrefixFreeList_def])

/-- Mapping any function with prefix-free range over a list produces a prefix-free list. -/
theorem isPrefixFreeList_map_of_isPrefixFree_range {α : Type*} {f : α → List Bool}
    (hf : IsPrefixFree (Set.range f)) (L : List α) :
    isPrefixFreeList (L.map f) :=
  (isPrefixFreeList_iff_isPrefixFree _).mpr <|
    hf.anti <| by
      rintro _ hx
      rcases List.mem_map.mp hx with ⟨a, _, rfl⟩
      exact ⟨a, rfl⟩

/-- Mapping `codeTreeBits` over any list of `Nat.Primrec.Code` programs yields a prefix-free
list. -/
theorem isPrefixFreeList_map_codeTreeBits (L : List Nat.Primrec.Code) :
    isPrefixFreeList (L.map codeTreeBits) :=
  isPrefixFreeList_map_of_isPrefixFree_range isPrefixFree_range_codeTreeBits L

end PaperLib
