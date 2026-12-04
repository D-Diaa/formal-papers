/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.BitChunkList
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine

import PaperLib.Computability.Complexity.OutputPolynomial.BoundedSim
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Basic.Finite.Sum

/-!
# Output-Polynomial Time Enumeration and Cutoff Decision

Develops a total polynomial-time scanner over `2`-bit-delimited bit-chunk streams
(`Computability.anyBitChunkSatisfies`), canonical multi-stack Turing machine (`Turing.FinTM2`)
notions of cardinality-based (`Computability.OutputPolyTimeEnumerableOn`) and output-size-based
(`Computability.OutputSizePolyTimeEnumerableOn`) output-polynomial time enumeration, their
equivalence under polynomially bounded solution bit-lengths, and cutoff decision theorems reducing
enumeration with a polynomial-time step cutoff on negative instances to polynomial-time decision.
All results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

* `Computability.anyBitChunkSatisfies`: total scanner testing a predicate over `2`-bit-delimited
  bit-chunk streams.
* `Computability.OutputPolyTimeEnumerableOn`, `Computability.OutputPolyTimeEnumerable`:
  cardinality-based output-polynomial time enumeration on a domain `dom` and on all of `α`.
* `Computability.OutputSizePolyTimeEnumerableOn`, `Computability.OutputSizePolyTimeEnumerable`:
  duplicate-free output-size-polynomial time enumeration on a domain `dom` and on all of `α`.

## Main results

* `Computability.anyBitChunkSatisfies_encodeBitChunks`,
  `Computability.computableInPolyTime_anyBitChunkSatisfies`: exact specification on
  `Computability.encodeBitChunks` and polynomial-time computability of the scanner.
* `Computability.OutputPolyTimeEnumerable.on`, `Computability.OutputSizePolyTimeEnumerable.on`,
  `Computability.outputPolyTimeEnumerableOn_of_outputSizePolyTimeEnumerableOn`,
  `Computability.outputSizePolyTimeEnumerableOn_of_outputPolyTimeEnumerableOn_nodup`: domain
  restriction and equivalence between cardinality-based and output-size-based enumeration under
  polynomially bounded solution bit-lengths.
* `Computability.exists_polyTime_decider_of_finTM2_cutoff`,
  `Computability.exists_polyTime_decider_of_outputPolyTimeEnumerableOn`: general and
  cardinality-bounded cutoff decision theorems reducing enumeration to polynomial-time decision.
* `Computability.outputPolyTimeEnumerable_of_computableInPolyTime`,
  `Computability.outputPolyTimeEnumerable_empty`,
  `Computability.outputPolyTimeEnumerable_singleton`: base witnesses for polynomial-time
  list-valued maps, the empty family, and the constant singleton family `{[]}`.

## References

* [M. M. Carneiro, *Formalizing Computability Theory via Partial Recursive Functions*][carneiro2019]
  (2019), 10th International Conference on Interactive Theorem Proving (ITP 2019), LIPIcs 141,
  12:1--12:17, Sections 2--4, doi:10.4230/lipics.itp.2019.12.

## Tags

computability, complexity, output-polynomial time, enumeration, Turing machine
-/

public section

namespace Computability

private lemma pfst {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma psnd {α β αΓ βΓ : Type} [Finite αΓ] [Finite βΓ]
    {ea : α → List αΓ} {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma pconst {α β αΓ βΓ : Type} [Finite αΓ] {ea : α → List αΓ} {eb : β → List βΓ}
    (b : β) : ComputableInPolyTime ea eb (fun _ ↦ b) := computableInPolyTime_const ea eb b

private lemma pgetD {α αΓ : Type} {ea : α → List αΓ} {L : α → List Bool} {i : α → ℕ}
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L)
    (hi : ComputableInPolyTime ea unaryUnit i) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (L x).getD (i x) false) :=
  (hL.prodMk hi).comp computableInPolyTime_list_getD

private lemma padd {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma pmul {α αΓ : Type} {ea : α → List αΓ} {f g : α → ℕ}
    (hf : ComputableInPolyTime ea unaryUnit f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma pcons {α αΓ : Type} {ea : α → List αΓ} {b : α → Bool} {L : α → List Bool}
    (hb : ComputableInPolyTime ea encodeBool b)
    (hL : ComputableInPolyTime ea (id : List Bool → List Bool) L) :
    ComputableInPolyTime ea (id : List Bool → List Bool) (fun x ↦ b x :: L x) :=
  (hb.prodMk hL).comp computableInPolyTime_list_cons

private lemma iterUnary_pair_shift {α : Type}
    (f : α → Bool → Bool → List Bool → List Bool) (s₀ : List Bool)
    (x : α) (b0 b1 : Bool) (rest : List Bool) (n : ℕ) :
    iterUnary (fun q : ((α × List Bool) × ℕ) × List Bool ↦
      f q.1.1.1 (q.1.1.2.getD (2 * q.1.2) false)
        (q.1.1.2.getD (2 * q.1.2 + 1) false) q.2)
      (fun _ ↦ s₀) (x, b0 :: b1 :: rest) (n + 1) =
    iterUnary (fun q : ((α × List Bool) × ℕ) × List Bool ↦
      f q.1.1.1 (q.1.1.2.getD (2 * q.1.2) false)
        (q.1.1.2.getD (2 * q.1.2 + 1) false) q.2)
      (fun _ ↦ f x b0 b1 s₀) (x, rest) n := by
  induction n with
  | zero => simp [iterUnary_succ, iterUnary_zero]
  | succ n ih =>
    rw [iterUnary_succ, ih, iterUnary_succ]
    have h1 : (b0 :: b1 :: rest).getD (2 * (n + 1)) false = rest.getD (2 * n) false := by
      rw [show 2 * (n + 1) = 2 * n + 2 by omega]; rfl
    have h2 : (b0 :: b1 :: rest).getD (2 * (n + 1) + 1) false = rest.getD (2 * n + 1) false := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega]; rfl
    rw [h1, h2]

/-! ### Section 1: Total Polynomial-Time Bit-Chunk Scanner -/

/-- Total scanner over `2`-bit-delimited bit-chunk streams: parses `raw` into pairs `(b₀, b₁)`,
accumulating payload bits while `b₀ = true` and testing `pred (x, w)` on each completed chunk when
`b₀ = false`, returning `true` iff at least one completed chunk satisfies `pred`. -/
def anyBitChunkSatisfies {α : Type} (pred : α × List Bool → Bool) (x : α)
    (raw : List Bool) : Bool :=
  (iterUnary
    (fun q : ((α × List Bool) × ℕ) × List Bool ↦
      if q.1.1.2.getD (2 * q.1.2) false then
        q.2.headD false :: q.1.1.2.getD (2 * q.1.2 + 1) false :: q.2.tail
      else [q.2.headD false || pred (q.1.1.1, q.2.tail.reverse)])
    (fun _ ↦ [false]) (x, raw) (raw.length / 2)).headD false

/-- Definitional unfolding of `Computability.anyBitChunkSatisfies`. -/
lemma anyBitChunkSatisfies_def {α : Type} (pred : α × List Bool → Bool) (x : α)
    (raw : List Bool) :
    anyBitChunkSatisfies pred x raw =
      (iterUnary
        (fun q : ((α × List Bool) × ℕ) × List Bool ↦
          if q.1.1.2.getD (2 * q.1.2) false then
            q.2.headD false :: q.1.1.2.getD (2 * q.1.2 + 1) false :: q.2.tail
          else [q.2.headD false || pred (q.1.1.1, q.2.tail.reverse)])
        (fun _ ↦ [false]) (x, raw) (raw.length / 2)).headD false := by rfl

/-- Exact specification of `anyBitChunkSatisfies` on valid `encodeBitChunks` encodings. -/
@[simp, grind =]
theorem anyBitChunkSatisfies_encodeBitChunks {α : Type} (pred : α × List Bool → Bool) (x : α)
    (L : List (List Bool)) :
    anyBitChunkSatisfies pred x (encodeBitChunks L) = L.any (fun w ↦ pred (x, w)) := by
  let f : α → Bool → Bool → List Bool → List Bool := fun a b0 b1 s ↦
    if b0 then s.headD false :: b1 :: s.tail else [s.headD false || pred (a, s.tail.reverse)]
  let step : ((α × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    f q.1.1.1 (q.1.1.2.getD (2 * q.1.2) false) (q.1.1.2.getD (2 * q.1.2 + 1) false) q.2
  -- Step 1: Scanning doubled payload pairs `(true, b)` reverses and pushes them onto `acc`.
  have hdbl : ∀ (ys rest acc : List Bool) (found : Bool) (n : ℕ),
      iterUnary step (fun _ ↦ found :: acc)
        (x, ys.flatMap (fun b ↦ [true, b]) ++ rest) (ys.length + n) =
      iterUnary step (fun _ ↦ found :: (ys.reverse ++ acc)) (x, rest) n := fun ys ↦ by
    induction ys with
    | nil => intro _ _ _ _; simp only [List.length_nil, Nat.zero_add, List.flatMap_nil,
        List.nil_append, List.reverse_nil]
    | cons b ys ih =>
      intro rest acc found n
      rw [List.length_cons, show ys.length + 1 + n = (ys.length + n) + 1 by omega,
        List.flatMap_cons, List.append_assoc, List.cons_append, List.cons_append, List.nil_append,
        iterUnary_pair_shift f]
      change iterUnary step (fun _ ↦ found :: b :: acc)
        (x, ys.flatMap (fun b ↦ [true, b]) ++ rest) (ys.length + n) = _
      rw [ih rest (b :: acc) found n, List.reverse_cons, List.append_assoc, List.singleton_append]
  -- Step 2: Induct over `M`, processing each chunk's `[false, false]` terminator.
  have hgo : ∀ (M : List (List Bool)) (found : Bool),
      (iterUnary step (fun _ ↦ [found]) (x, encodeBitChunks M)
        ((encodeBitChunks M).length / 2)).headD false =
      (found || M.any (fun w ↦ pred (x, w))) := fun M ↦ by
    induction M with
    | nil => intro _; simp only [encodeBitChunks_nil, List.length_nil, Nat.zero_div, iterUnary_zero,
        List.headD_cons, List.any_nil, Bool.or_false]
    | cons bs rest ih =>
      intro found
      have hlen : (encodeBitChunks (bs :: rest)).length / 2 =
          bs.length + ((encodeBitChunks rest).length / 2 + 1) := by
        rw [length_encodeBitChunks_cons]; omega
      rw [hlen, encodeBitChunks_cons, List.append_assoc, hdbl,
        List.cons_append, List.cons_append, List.nil_append, iterUnary_pair_shift f]
      change (iterUnary step (fun _ ↦ [found || pred (x, (bs.reverse ++ []).reverse)])
        (x, encodeBitChunks rest) ((encodeBitChunks rest).length / 2)).headD false = _
      simp only [List.append_nil, List.reverse_reverse, List.any_cons]; rw [ih, Bool.or_assoc]
  simpa only [anyBitChunkSatisfies_def, Bool.false_or, step, f] using hgo L false

/-- Scanning a raw bit-chunk stream with any polynomial-time predicate `pred` is computable in
polynomial time. -/
theorem computableInPolyTime_anyBitChunkSatisfies {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {pred : α × List Bool → Bool}
    (hpred : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      encodeBool pred) :
    ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool)) encodeBool
      (fun p ↦ anyBitChunkSatisfies pred p.1 p.2) := by
  let encP := encodeProdList ea (id : List Bool → List Bool)
  let encQ := encodeProdList (encodeProdList encP unaryUnit) (id : List Bool → List Bool)
  let step : ((α × List Bool) × ℕ) × List Bool → List Bool := fun q ↦
    if q.1.1.2.getD (2 * q.1.2) false then
      q.2.headD false :: q.1.1.2.getD (2 * q.1.2 + 1) false :: q.2.tail
    else [q.2.headD false || pred (q.1.1.1, q.2.tail.reverse)]
  -- Step 1: Bound the iteration count and show the single-step transition is in `FP`.
  have hbound : ComputableInPolyTime encP unaryUnit (fun p : α × List Bool ↦ p.2.length / 2) :=
    ((psnd.comp (computableInPolyTime_length id)).prodMk (pconst 2)).comp
      computableInPolyTime_div_unary
  have hstep : ComputableInPolyTime encQ (id : List Bool → List Bool) step := by
    have hx : ComputableInPolyTime encQ ea (fun q ↦ q.1.1.1) := (pfst.comp pfst).comp pfst
    have hraw : ComputableInPolyTime encQ (id : List Bool → List Bool) (fun q ↦ q.1.1.2) :=
      (pfst.comp pfst).comp psnd
    have hk : ComputableInPolyTime encQ unaryUnit (fun q ↦ q.1.2) := pfst.comp psnd
    have hfound : ComputableInPolyTime encQ encodeBool (fun q ↦ q.2.headD false) :=
      psnd.comp computableInPolyTime_list_headD
    have hacc : ComputableInPolyTime encQ (id : List Bool → List Bool) (fun q ↦ q.2.tail) :=
      psnd.comp computableInPolyTime_list_tail
    have hb0 := pgetD hraw (pmul (pconst 2) hk)
    have hb1 := pgetD hraw (padd (pmul (pconst 2) hk) (pconst 1))
    have hp := (hx.prodMk (hacc.comp computableInPolyTime_list_reverse)).comp hpred
    exact ComputableInPolyTime.ite hb0 (pcons hfound (pcons hb1 hacc))
      ((hfound.or hp).comp computableInPolyTime_list_encodeBool_to_list)
  -- Step 2: Bound the intermediate accumulator state length by `|(encP p)| + 1`.
  have hlen : ∀ (p : α × List Bool) (j : ℕ), j ≤ p.2.length / 2 →
      (iterUnary step (fun _ ↦ [false]) p j).length ≤
        (Polynomial.X + Polynomial.C 1).eval (encP p).length := by
    have hinv : ∀ (p : α × List Bool) (j : ℕ),
        1 ≤ (iterUnary step (fun _ ↦ [false]) p j).length ∧
        (iterUnary step (fun _ ↦ [false]) p j).length ≤ j + 1 := fun p j ↦ by
      induction j with
      | zero => simp only [iterUnary_zero, List.length_singleton, le_refl, zero_add, and_self]
      | succ j ih =>
        rw [iterUnary_succ]; set s := iterUnary step (fun _ ↦ [false]) p j
        have hstep_eq : step ((p, j), s) = if p.2.getD (2 * j) false then
            s.headD false :: p.2.getD (2 * j + 1) false :: s.tail
          else [s.headD false || pred (p.1, s.tail.reverse)] := rfl
        rw [hstep_eq]; split_ifs
        · simp only [List.length_cons, List.length_tail]; omega
        · simp only [List.length_singleton]; omega
    intro p j hj; have h := (hinv p j).2
    simp only [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C, encP,
      length_encodeProdList, id_eq]; omega
  -- Step 3: Apply bounded unary iteration and extract the leading flag bit.
  exact ((hbound.iterate_unary (pconst [false]) hstep (Polynomial.X + Polynomial.C 1) hlen).comp
    computableInPolyTime_list_headD).of_eq fun _ ↦ rfl

/-! ### Section 2: Output-Polynomial Time Enumeration and Cutoff Decision Theorems -/

/-- Output-polynomial time enumeration on a domain `dom ⊆ α`: a `Turing.FinTM2` enumerates
`sols x` (via `encodeBitChunks`) for every `x ∈ dom` in time polynomial in
`(ea x).length + (sols x).card`. -/
def OutputPolyTimeEnumerableOn {α αΓ : Type} (ea : α → List αΓ) (dom : Set α)
    (sols : α → Finset (List Bool)) : Prop :=
  ∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ αΓ) (eOut : tm.Γ tm.k₁ ≃ Bool) (P : Polynomial ℕ),
    ∀ x ∈ dom, ∃ L : List (List Bool), L.toFinset = sols x ∧
      Nonempty (Turing.TM2OutputsInTime tm ((ea x).map eIn.symm)
        (some ((encodeBitChunks L).map eOut.symm)) (P.eval ((ea x).length + (sols x).card)))

/-- Definitional unfolding of `Computability.OutputPolyTimeEnumerableOn`. -/
lemma outputPolyTimeEnumerableOn_def {α αΓ : Type} (ea : α → List αΓ) (dom : Set α)
    (sols : α → Finset (List Bool)) :
    OutputPolyTimeEnumerableOn ea dom sols =
      (∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ αΓ) (eOut : tm.Γ tm.k₁ ≃ Bool)
        (P : Polynomial ℕ), ∀ x ∈ dom, ∃ L : List (List Bool), L.toFinset = sols x ∧
          Nonempty (Turing.TM2OutputsInTime tm ((ea x).map eIn.symm)
            (some ((encodeBitChunks L).map eOut.symm))
            (P.eval ((ea x).length + (sols x).card)))) := by rfl

/-- Equivalence characterization of `Computability.OutputPolyTimeEnumerableOn`. -/
lemma outputPolyTimeEnumerableOn_iff {α αΓ : Type} {ea : α → List αΓ} {dom : Set α}
    {sols : α → Finset (List Bool)} :
    OutputPolyTimeEnumerableOn ea dom sols ↔
      ∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ αΓ) (eOut : tm.Γ tm.k₁ ≃ Bool)
        (P : Polynomial ℕ), ∀ x ∈ dom, ∃ L : List (List Bool), L.toFinset = sols x ∧
          Nonempty (Turing.TM2OutputsInTime tm ((ea x).map eIn.symm)
            (some ((encodeBitChunks L).map eOut.symm))
            (P.eval ((ea x).length + (sols x).card))) := Iff.rfl

/-- Total output-polynomial time enumeration on all of `α`. -/
def OutputPolyTimeEnumerable {α αΓ : Type} (ea : α → List αΓ)
    (sols : α → Finset (List Bool)) : Prop :=
  OutputPolyTimeEnumerableOn ea Set.univ sols

/-- Definitional unfolding of `Computability.OutputPolyTimeEnumerable`. -/
lemma outputPolyTimeEnumerable_def {α αΓ : Type} (ea : α → List αΓ)
    (sols : α → Finset (List Bool)) :
    OutputPolyTimeEnumerable ea sols = OutputPolyTimeEnumerableOn ea Set.univ sols := by rfl

/-- Equivalence characterization of `Computability.OutputPolyTimeEnumerable`. -/
lemma outputPolyTimeEnumerable_iff {α αΓ : Type} {ea : α → List αΓ}
    {sols : α → Finset (List Bool)} :
    OutputPolyTimeEnumerable ea sols ↔
      ∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ αΓ) (eOut : tm.Γ tm.k₁ ≃ Bool)
        (P : Polynomial ℕ), ∀ x : α, ∃ L : List (List Bool), L.toFinset = sols x ∧
          Nonempty (Turing.TM2OutputsInTime tm ((ea x).map eIn.symm)
            (some ((encodeBitChunks L).map eOut.symm))
            (P.eval ((ea x).length + (sols x).card))) := by
  simp only [outputPolyTimeEnumerable_def, outputPolyTimeEnumerableOn_iff, Set.mem_univ,
    forall_const]

/-- Restricting a total output-polynomial enumeration to any domain `dom ⊆ α`. -/
theorem OutputPolyTimeEnumerable.on {α αΓ : Type} {ea : α → List αΓ}
    {sols : α → Finset (List Bool)} (h : OutputPolyTimeEnumerable ea sols) (dom : Set α) :
    OutputPolyTimeEnumerableOn ea dom sols := by
  rcases outputPolyTimeEnumerable_iff.mp h with ⟨tm, eIn, eOut, P, hP⟩
  exact ⟨tm, eIn, eOut, P, fun x _ ↦ hP x⟩

/-- Duplicate-free output-size-polynomial time enumeration on `dom ⊆ α`: a `Turing.FinTM2` outputs
a duplicate-free listing `L` of `sols x` in time polynomial in
`(ea x).length + (encodeBitChunks L).length`. -/
def OutputSizePolyTimeEnumerableOn {α αΓ : Type} (ea : α → List αΓ) (dom : Set α)
    (sols : α → Finset (List Bool)) : Prop :=
  ∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ αΓ) (eOut : tm.Γ tm.k₁ ≃ Bool) (P : Polynomial ℕ),
    ∀ x ∈ dom, ∃ L : List (List Bool), L.Nodup ∧ L.toFinset = sols x ∧
      Nonempty (Turing.TM2OutputsInTime tm ((ea x).map eIn.symm)
        (some ((encodeBitChunks L).map eOut.symm))
        (P.eval ((ea x).length + (encodeBitChunks L).length)))

/-- Definitional unfolding of `Computability.OutputSizePolyTimeEnumerableOn`. -/
lemma outputSizePolyTimeEnumerableOn_def {α αΓ : Type} (ea : α → List αΓ) (dom : Set α)
    (sols : α → Finset (List Bool)) :
    OutputSizePolyTimeEnumerableOn ea dom sols =
      (∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ αΓ) (eOut : tm.Γ tm.k₁ ≃ Bool)
        (P : Polynomial ℕ), ∀ x ∈ dom, ∃ L : List (List Bool), L.Nodup ∧ L.toFinset = sols x ∧
          Nonempty (Turing.TM2OutputsInTime tm ((ea x).map eIn.symm)
            (some ((encodeBitChunks L).map eOut.symm))
            (P.eval ((ea x).length + (encodeBitChunks L).length)))) := by rfl

/-- Equivalence characterization of `Computability.OutputSizePolyTimeEnumerableOn`. -/
lemma outputSizePolyTimeEnumerableOn_iff {α αΓ : Type} {ea : α → List αΓ} {dom : Set α}
    {sols : α → Finset (List Bool)} :
    OutputSizePolyTimeEnumerableOn ea dom sols ↔
      ∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ αΓ) (eOut : tm.Γ tm.k₁ ≃ Bool)
        (P : Polynomial ℕ), ∀ x ∈ dom, ∃ L : List (List Bool), L.Nodup ∧ L.toFinset = sols x ∧
          Nonempty (Turing.TM2OutputsInTime tm ((ea x).map eIn.symm)
            (some ((encodeBitChunks L).map eOut.symm))
            (P.eval ((ea x).length + (encodeBitChunks L).length))) := Iff.rfl

/-- Total duplicate-free output-size-polynomial time enumeration on all of `α`. -/
def OutputSizePolyTimeEnumerable {α αΓ : Type} (ea : α → List αΓ)
    (sols : α → Finset (List Bool)) : Prop :=
  OutputSizePolyTimeEnumerableOn ea Set.univ sols

/-- Definitional unfolding of `Computability.OutputSizePolyTimeEnumerable`. -/
lemma outputSizePolyTimeEnumerable_def {α αΓ : Type} (ea : α → List αΓ)
    (sols : α → Finset (List Bool)) :
    OutputSizePolyTimeEnumerable ea sols = OutputSizePolyTimeEnumerableOn ea Set.univ sols := by rfl

/-- Equivalence characterization of `Computability.OutputSizePolyTimeEnumerable`. -/
lemma outputSizePolyTimeEnumerable_iff {α αΓ : Type} {ea : α → List αΓ}
    {sols : α → Finset (List Bool)} :
    OutputSizePolyTimeEnumerable ea sols ↔
      ∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ αΓ) (eOut : tm.Γ tm.k₁ ≃ Bool)
        (P : Polynomial ℕ), ∀ x : α, ∃ L : List (List Bool), L.Nodup ∧ L.toFinset = sols x ∧
          Nonempty (Turing.TM2OutputsInTime tm ((ea x).map eIn.symm)
            (some ((encodeBitChunks L).map eOut.symm))
            (P.eval ((ea x).length + (encodeBitChunks L).length))) := by
  simp only [outputSizePolyTimeEnumerable_def, outputSizePolyTimeEnumerableOn_iff, Set.mem_univ,
    forall_const]

/-- Restricting a total output-size-polynomial enumeration to any domain `dom ⊆ α`. -/
theorem OutputSizePolyTimeEnumerable.on {α αΓ : Type} {ea : α → List αΓ}
    {sols : α → Finset (List Bool)} (h : OutputSizePolyTimeEnumerable ea sols) (dom : Set α) :
    OutputSizePolyTimeEnumerableOn ea dom sols := by
  rcases outputSizePolyTimeEnumerable_iff.mp h with ⟨tm, eIn, eOut, P, hP⟩
  exact ⟨tm, eIn, eOut, P, fun x _ ↦ hP x⟩

/-- When solution bit-lengths are polynomially bounded in the input length, duplicate-free
output-size-polynomial enumeration implies cardinality-based output-polynomial enumeration. -/
theorem outputPolyTimeEnumerableOn_of_outputSizePolyTimeEnumerableOn
    {α αΓ : Type} {ea : α → List αΓ} {dom : Set α} {sols : α → Finset (List Bool)}
    (h : OutputSizePolyTimeEnumerableOn ea dom sols)
    (hlen : ∃ q : Polynomial ℕ, ∀ x ∈ dom, ∀ w ∈ sols x, w.length ≤ q.eval (ea x).length) :
    OutputPolyTimeEnumerableOn ea dom sols := by
  rcases h with ⟨tm, eIn, eOut, P, hP⟩; rcases hlen with ⟨q, hq⟩
  let R : Polynomial ℕ := Polynomial.C 3 * Polynomial.X + Polynomial.C 2 * Polynomial.X * q
  refine ⟨tm, eIn, eOut, P.comp R, fun x hx ↦ ?_⟩
  rcases hP x hx with ⟨L, hnodup, hfin, ⟨hout⟩⟩
  refine ⟨L, hfin, ⟨hout.mono ?_⟩⟩
  have hLlen : L.length = (sols x).card := by rw [← hfin, List.toFinset_card_of_nodup hnodup]
  have hsum : (L.map List.length).sum ≤ (sols x).card * q.eval (ea x).length := by
    have hle := List.sum_le_length_nsmul (L.map List.length) (q.eval (ea x).length) fun a ha ↦ by
      rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
      exact hq x hx w (by rw [← hfin]; exact List.mem_toFinset.mpr hw)
    simpa only [List.length_map, hLlen, smul_eq_mul] using hle
  set N := (ea x).length + (sols x).card
  have hmul : (sols x).card * q.eval (ea x).length ≤ N * q.eval N :=
    Nat.mul_le_mul (Nat.le_add_left _ _) (Polynomial.monotone_eval_nat q (Nat.le_add_right _ _))
  have hbound : (ea x).length + (encodeBitChunks L).length ≤ R.eval N := by
    rw [length_encodeBitChunks, hLlen]
    simp only [R, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    have h2 : 2 * (L.map List.length).sum ≤ 2 * (N * q.eval N) :=
      Nat.mul_le_mul_left 2 (hsum.trans hmul)
    rw [Nat.mul_assoc]; omega
  rw [Polynomial.eval_comp]; exact Polynomial.monotone_eval_nat P hbound

/-- Any duplicate-free cardinality-based output-polynomial enumerator is automatically an
output-size-polynomial enumerator, since `(sols x).card = L.length ≤ (encodeBitChunks L).length`.
-/
theorem outputSizePolyTimeEnumerableOn_of_outputPolyTimeEnumerableOn_nodup
    {α αΓ : Type} {ea : α → List αΓ} {dom : Set α} {sols : α → Finset (List Bool)}
    (h : ∃ (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ αΓ) (eOut : tm.Γ tm.k₁ ≃ Bool)
      (P : Polynomial ℕ), ∀ x ∈ dom, ∃ L : List (List Bool), L.Nodup ∧ L.toFinset = sols x ∧
        Nonempty (Turing.TM2OutputsInTime tm ((ea x).map eIn.symm)
          (some ((encodeBitChunks L).map eOut.symm)) (P.eval ((ea x).length + (sols x).card)))) :
    OutputSizePolyTimeEnumerableOn ea dom sols := by
  rcases h with ⟨tm, eIn, eOut, P, hP⟩
  refine ⟨tm, eIn, eOut, P, fun x hx ↦ ?_⟩
  rcases hP x hx with ⟨L, hnodup, hfin, ⟨hout⟩⟩
  refine ⟨L, hnodup, hfin, ⟨hout.mono ?_⟩⟩
  have hcard : (sols x).card ≤ (encodeBitChunks L).length := by
    rw [← hfin, List.toFinset_card_of_nodup hnodup]; exact length_le_length_encodeBitChunks L
  exact Polynomial.monotone_eval_nat P (Nat.add_le_add_left hcard _)

/-- General cutoff decision theorem for `Turing.FinTM2` enumerators: if a machine `tm` enumerates
`sols x` (via `encodeBitChunks`) on `dom` and halts within a polynomial-time computable unary step
bound `B x` whenever no solution in `sols x` satisfies a polynomial-time predicate `pred`, then
deciding `∃ w ∈ sols x, pred (x, w) = true` on `dom` is computable in polynomial time. -/
theorem exists_polyTime_decider_of_finTM2_cutoff {α αΓ : Type} [Finite αΓ]
    {ea : α → List αΓ} {dom : Set α} {sols : α → Finset (List Bool)}
    (tm : Turing.FinTM2) (eIn : tm.Γ tm.k₀ ≃ αΓ) (eOut : tm.Γ tm.k₁ ≃ Bool)
    {pred : α × List Bool → Bool}
    (hpred : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      encodeBool pred)
    {B : α → ℕ} (hB : ComputableInPolyTime ea unaryUnit B)
    (hspec : ∀ x ∈ dom, ∃ (L : List (List Bool)) (t : ℕ),
      L.toFinset = sols x ∧
      Nonempty (Turing.TM2OutputsInTime tm ((ea x).map eIn.symm)
        (some ((encodeBitChunks L).map eOut.symm)) t) ∧
      ((∀ w ∈ sols x, pred (x, w) = false) → t ≤ B x)) :
    ∃ dec : α → Bool,
      ComputableInPolyTime ea encodeBool dec ∧
        ∀ x ∈ dom, dec x = true ↔ ∃ w ∈ sols x, pred (x, w) = true := by
  -- Step 1: Simulate `tm` for `B x` steps and scan the output if it halts in time.
  obtain ⟨sim, hsimP, hsimSpec⟩ := exists_polyTime_bounded_sim_finTM2 tm eIn eOut hB
  let dec : α → Bool := fun x ↦ !(sim x).1 || anyBitChunkSatisfies pred x (sim x).2
  have hdecP : ComputableInPolyTime ea encodeBool dec :=
    ((hsimP.comp (computableInPolyTime_fst encodeBool id)).not).or
      (((computableInPolyTime_id ea).prodMk
        (hsimP.comp (computableInPolyTime_snd encodeBool id))).comp
        (computableInPolyTime_anyBitChunkSatisfies hpred))
  refine ⟨dec, hdecP, fun x hx ↦ ?_⟩
  rcases hspec x hx with ⟨L, t, hL, ⟨hout⟩, htle⟩
  obtain ⟨hhalted_of_le, hout_of_halted⟩ := hsimSpec x (encodeBitChunks L) t hout
  constructor
  · -- Step 2: Soundness (`dec x = true → ∃ w ∈ sols x, pred (x, w) = true`).
    intro hdec; by_contra hno
    have hall : ∀ w ∈ sols x, pred (x, w) = false := fun w hw ↦ by
      cases hp : pred (x, w)
      · rfl
      · exact (hno ⟨w, hw, hp⟩).elim
    have h1 : (sim x).1 = true := hhalted_of_le (htle hall)
    dsimp only [dec] at hdec
    rw [h1, hout_of_halted h1, anyBitChunkSatisfies_encodeBitChunks] at hdec
    simp only [Bool.not_true, Bool.false_or, List.any_eq_true] at hdec
    rcases hdec with ⟨w, hwL, hpw⟩
    exact hno ⟨w, by rw [← hL]; exact List.mem_toFinset.mpr hwL, hpw⟩
  · -- Step 3: Completeness (`(∃ w ∈ sols x, pred (x, w) = true) → dec x = true`).
    rintro ⟨w, hw, hpw⟩; dsimp only [dec]
    cases h1 : (sim x).1
    · simp only [Bool.not_false, Bool.true_or]
    · rw [hout_of_halted h1, anyBitChunkSatisfies_encodeBitChunks]
      simp only [Bool.not_true, Bool.false_or, List.any_eq_true]
      exact ⟨w, List.mem_toFinset.mp (by rwa [hL]), hpw⟩

/-- Master cutoff decision theorem: if `sols` is output-polynomial time enumerable on `dom`,
`pred` is a polynomial-time testable witness predicate, and `D` is a polynomial-time computable
unary upper bound on `(sols x).card` whenever no solution satisfies `pred`, then deciding
`∃ w ∈ sols x, pred (x, w) = true` on `dom` is computable in polynomial time. -/
theorem exists_polyTime_decider_of_outputPolyTimeEnumerableOn
    {α αΓ : Type} [Finite αΓ] {ea : α → List αΓ}
    {dom : Set α} {sols : α → Finset (List Bool)}
    (henum : OutputPolyTimeEnumerableOn ea dom sols)
    {pred : α × List Bool → Bool}
    (hpred : ComputableInPolyTime (encodeProdList ea (id : List Bool → List Bool))
      encodeBool pred)
    {D : α → ℕ} (hD : ComputableInPolyTime ea unaryUnit D)
    (hbound : ∀ x ∈ dom, (∀ w ∈ sols x, pred (x, w) = false) → (sols x).card ≤ D x) :
    ∃ dec : α → Bool,
      ComputableInPolyTime ea encodeBool dec ∧
        ∀ x ∈ dom, dec x = true ↔ ∃ w ∈ sols x, pred (x, w) = true := by
  rcases henum with ⟨tm, eIn, eOut, P, hP⟩
  let B : α → ℕ := fun x ↦ P.eval ((ea x).length + D x)
  have hB : ComputableInPolyTime ea unaryUnit B :=
    (padd (computableInPolyTime_length ea) hD).comp
      ((computableInPolyTime_evalPoly_unary unaryUnit P).of_eq
        (g := fun n ↦ P.eval n) fun n ↦ by simp only [length_unaryUnit])
  exact exists_polyTime_decider_of_finTM2_cutoff tm eIn eOut hpred hB fun x hx ↦ by
    rcases hP x hx with ⟨L, hL, hout⟩
    exact ⟨L, P.eval ((ea x).length + (sols x).card), hL, hout, fun hall ↦
      Polynomial.monotone_eval_nat P (Nat.add_le_add_left (hbound x hx hall) _)⟩

/-- Every polynomial-time computable list-valued map `f : α → List (List Bool)` yields a total
output-polynomial time enumerable family `fun x ↦ (f x).toFinset`. -/
theorem outputPolyTimeEnumerable_of_computableInPolyTime {α αΓ : Type}
    {ea : α → List αΓ} {f : α → List (List Bool)}
    (hf : ComputableInPolyTime ea encodeBitChunks f) :
    OutputPolyTimeEnumerable ea (fun x ↦ (f x).toFinset) := by
  rcases computableInPolyTime_iff.mp hf with ⟨M⟩
  refine outputPolyTimeEnumerable_iff.mpr ⟨M.tm, M.inputAlphabet, M.outputAlphabet, M.time, ?_⟩
  exact fun x ↦ ⟨f x, rfl, ⟨(M.outputsFun x).mono
    (Polynomial.monotone_eval_nat M.time (Nat.le_add_right _ _))⟩⟩

/-- Base-case witness: the empty solution family is output-polynomial time enumerable. -/
theorem outputPolyTimeEnumerable_empty {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    OutputPolyTimeEnumerable ea (fun _ ↦ ∅) := by
  simpa only [List.toFinset_nil] using outputPolyTimeEnumerable_of_computableInPolyTime
    (computableInPolyTime_const ea encodeBitChunks ([] : List (List Bool)))

/-- Base-case witness: the constant singleton family `{[]}` is output-polynomial time enumerable. -/
theorem outputPolyTimeEnumerable_singleton {α αΓ : Type} [Finite αΓ] (ea : α → List αΓ) :
    OutputPolyTimeEnumerable ea (fun _ ↦ {[]}) := by
  simpa only [List.toFinset_cons, List.toFinset_nil, insert_empty_eq] using
    outputPolyTimeEnumerable_of_computableInPolyTime
      (computableInPolyTime_const ea encodeBitChunks ([[]] : List (List Bool)))

end Computability
