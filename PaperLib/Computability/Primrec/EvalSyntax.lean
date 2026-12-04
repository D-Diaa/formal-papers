/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Logic.Equiv.List

/-!
# Multi-Arity Primitive Recursive Syntax, Certificate Trees, and Coded Evaluation

Unlike the unary code calculus `Nat.Primrec.Code` in `PaperLib.Computability.Primrec.Code`
(which packs pairs via Cantor pairing and has no arity side-condition), this module develops an
explicit multi-arity primitive recursive syntax `Nat.Primrec.PRCode` operating directly on lists
`List ℕ` of arguments, equipped with a computable arity checker `Nat.Primrec.PRCode.wellTyped`,
stack-machine evaluation certificate trees `Nat.Primrec.PREvalTree` with sound and complete
checking `Nat.Primrec.PREvalTree.check`, explicit Gödel encodings/decodings into `ℕ`, a total
arity-2 code decoder `Nat.Primrec.decodePRTotal` defaulting to `Nat.Primrec.constTruePRCode`, and
arithmetized evaluation predicates (`ValidPR`, `EvalCertPR`, `EvalPR`, `AllPR`, `BadRun`). All
results are proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main definitions

- `Nat.Primrec.PRCode`, `Nat.Primrec.PRCode.wellTyped`, `Nat.Primrec.PRCode.Arity`: multi-arity
  primitive recursive syntax and decidable arity typing.
- `Nat.Primrec.evalPRCode`: total evaluator on `List ℕ` defaulting missing entries to `0`.
- `Nat.Primrec.PREvalTree`, `Nat.Primrec.PREvalTree.check`: stack-machine evaluation certificate
  trees and their computable verifier.
- `Nat.Primrec.encodePRCode`, `Nat.Primrec.decodePRCode`, `Nat.Primrec.encodePREvalTree`,
  `Nat.Primrec.decodePREvalTree`: canonical Cantor-paired Gödel numberings and total decoders.
- `Nat.Primrec.constTruePRCode`, `Nat.Primrec.decodePRTotal`, `Nat.Primrec.ValidPR`,
  `Nat.Primrec.EvalCertPR`, `Nat.Primrec.EvalPR`, `Nat.Primrec.AllPR`, `Nat.Primrec.BadRun`:
  total arity-2 code decoding and arithmetized evaluation predicates.

## Main results

- `Nat.Primrec.PREvalTree.check_sound`, `Nat.Primrec.PREvalTree.exists_of_eval`: soundness and
  completeness of certificate-tree verification for `evalPRCode`.
- `Nat.Primrec.decodePRCode_encodePRCode`, `Nat.Primrec.encodePRCode_injective`,
  `Nat.Primrec.decodePREvalTree_encodePREvalTree`, `Nat.Primrec.encodePREvalTree_injective`:
  round-trip decoding identities, injectivity, and decidable equality for codes and trees.
- `Nat.Primrec.wellTyped_decodePRTotal`, `Nat.Primrec.decodePRTotal_of_validPR`,
  `Nat.Primrec.decodePRTotal_of_not_validPR`: arity-2 typing and fallback behavior of
  `decodePRTotal`.
- `Nat.Primrec.EvalCertPR.unique`, `Nat.Primrec.exists_evalCertPR`,
  `Nat.Primrec.evalPR_iff_evalPRCode`, `Nat.Primrec.EvalPR.unique`, `Nat.Primrec.exists_evalPR`:
  uniqueness, existence, and semantic characterization of certified and provable evaluation.
- `Nat.Primrec.allPR_iff_forall_evalPRCode_ne_zero`, `Nat.Primrec.allPR_iff_not_exists_badRun`:
  semantic and finite bad-run witness characterizations of universal acceptance `AllPR`.

## References

- K. Gödel, *Über formal unentscheidbare Sätze der Principia Mathematica und verwandter Systeme I*,
  Monatsh. Math. Phys. **38** (1931), 173–198, `doi:10.1007/bf01700692`.
- S. C. Kleene, *Introduction to Metamathematics*, North-Holland, Amsterdam, 1952,
  ISBN `0-7204-2103-9`, Zbl `0047.00703`.
- N. J. Cutland, *Computability: An Introduction to Recursive Function Theory*,
  Cambridge University Press, 1980, ISBN `978-0-521-29465-2`, Zbl `0448.03029`.
- P. Odifreddi, *Classical Recursion Theory: The Theory of Functions and Sets of Natural Numbers*,
  Elsevier, Amsterdam, 1989, ISBN `9780444872951`, Zbl `0661.03029`.

## Tags

computability, primitive recursive functions, multi-arity syntax, evaluation certificate trees,
Gödel numbering, arithmetization
-/

public section

namespace Nat.Primrec

/-! ### Multi-arity syntax and decidable arity typing -/

/-- Effective syntax for multi-arity primitive recursive functions operating on `List ℕ`. -/
inductive PRCode : Type
  /-- Unary constant zero code (arity `1`). -/
  | zero : PRCode
  /-- Unary successor code `[x] ↦ x + 1` (arity `1`). -/
  | succ : PRCode
  /-- Projection onto argument `idx` out of `arity` arguments. -/
  | proj (arity idx : ℕ) : PRCode
  /-- Composition of a `k`-ary outer code `f` with a list `gs` of `arity`-ary codes. -/
  | comp (arity k : ℕ) (f : PRCode) (gs : List PRCode) : PRCode
  /-- Primitive recursion at `arity = m + 1` with `m`-ary base `g` and `(m + 2)`-ary step `h`. -/
  | prec (arity : ℕ) (g h : PRCode) : PRCode

mutual
/-- Well-typedness checker verifying that a `PRCode` expression has arity `n`. -/
def PRCode.wellTyped (n : ℕ) : PRCode → Bool
  | .zero | .succ => decide (n = 1)
  | .proj arity idx => decide (n = arity ∧ idx < arity)
  | .comp arity k f gs =>
    decide (n = arity) && f.wellTyped k && decide (gs.length = k) && wellTypedList arity gs
  | .prec 0 _ _ => false
  | .prec (m + 1) g h => decide (n = m + 1) && g.wellTyped m && h.wellTyped (m + 2)

private def wellTypedList (n : ℕ) : List PRCode → Bool
  | [] => true
  | g :: gs => g.wellTyped n && wellTypedList n gs
end

private lemma wellTypedList_eq (n : ℕ) (gs : List PRCode) :
    wellTypedList n gs = gs.all (PRCode.wellTyped n) := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [wellTypedList, ih]

/-- Well-typedness of `PRCode.zero` at arity `n`. -/
@[simp] theorem PRCode.wellTyped_zero (n : ℕ) :
    PRCode.zero.wellTyped n = decide (n = 1) := by rfl

/-- Well-typedness of `PRCode.succ` at arity `n`. -/
@[simp] theorem PRCode.wellTyped_succ (n : ℕ) :
    PRCode.succ.wellTyped n = decide (n = 1) := by rfl

/-- Well-typedness of `PRCode.proj arity idx` at arity `n`. -/
@[simp] theorem PRCode.wellTyped_proj (n arity idx : ℕ) :
    (PRCode.proj arity idx).wellTyped n = decide (n = arity ∧ idx < arity) := by rfl

/-- Well-typedness of `PRCode.comp arity k f gs` at arity `n`. -/
@[simp] theorem PRCode.wellTyped_comp (n arity k : ℕ) (f : PRCode) (gs : List PRCode) :
    (PRCode.comp arity k f gs).wellTyped n =
      (decide (n = arity) && f.wellTyped k && decide (gs.length = k) &&
        gs.all (PRCode.wellTyped arity)) := by
  rw [PRCode.wellTyped, wellTypedList_eq]

/-- A `PRCode.prec` node with declared arity `0` is never well-typed. -/
@[simp] theorem PRCode.wellTyped_prec_zero (n : ℕ) (g h : PRCode) :
    (PRCode.prec 0 g h).wellTyped n = false := by rfl

/-- Well-typedness of `PRCode.prec (m + 1) g h` at arity `n`. -/
@[simp] theorem PRCode.wellTyped_prec_succ (n m : ℕ) (g h : PRCode) :
    (PRCode.prec (m + 1) g h).wellTyped n =
      (decide (n = m + 1) && g.wellTyped m && h.wellTyped (m + 2)) := by rfl

/-- Predicate asserting that `c` is a well-typed `k`-ary primitive recursive code. -/
def PRCode.Arity (k : ℕ) (c : PRCode) : Prop := c.wellTyped k = true

/-- Definitional equation for `PRCode.Arity`. -/
theorem PRCode.arity_def (k : ℕ) (c : PRCode) :
    PRCode.Arity k c = (c.wellTyped k = true) := by rfl

/-- Characterization of `PRCode.Arity` via `PRCode.wellTyped`. -/
@[simp] theorem PRCode.arity_iff (k : ℕ) (c : PRCode) :
    PRCode.Arity k c ↔ c.wellTyped k = true := by rfl

/-- Decidability of `PRCode.Arity k c`. -/
instance instDecidablePRCodeArity (k : ℕ) (c : PRCode) : Decidable (PRCode.Arity k c) :=
  decidable_of_iff (c.wellTyped k = true) (PRCode.arity_iff k c).symm

/-! ### Total evaluator on `List ℕ` -/

private def evalPrecLoop (step : List ℕ → ℕ) (base : ℕ) (rest : List ℕ) : ℕ → ℕ
  | 0 => base
  | y + 1 => step (y :: evalPrecLoop step base rest y :: rest)

mutual
/-- Total evaluator for `PRCode` on `List ℕ`, defaulting missing arguments to `0`. -/
def evalPRCode : PRCode → List ℕ → ℕ
  | .zero, _ => 0
  | .succ, args => args.headD 0 + 1
  | .proj _ idx, args => args.getD idx 0
  | .comp _ _ f gs, args => evalPRCode f (evalPRCodeList gs args)
  | .prec _ _ _, [] => 0
  | .prec _ g h, x :: rest => evalPrecLoop (evalPRCode h) (evalPRCode g rest) rest x

private def evalPRCodeList : List PRCode → List ℕ → List ℕ
  | [], _ => []
  | g :: gs, args => evalPRCode g args :: evalPRCodeList gs args
end

private lemma evalPRCodeList_eq (gs : List PRCode) (args : List ℕ) :
    evalPRCodeList gs args = gs.map fun g ↦ evalPRCode g args := by
  induction gs with
  | nil => rfl
  | cons g gs ih => simp [evalPRCodeList, ih]

/-- Evaluating `PRCode.zero` returns `0`. -/
@[simp] theorem evalPRCode_zero (args : List ℕ) : evalPRCode .zero args = 0 := by rfl

/-- Evaluating `PRCode.succ` increments the head argument (default `0`). -/
@[simp] theorem evalPRCode_succ (args : List ℕ) :
    evalPRCode .succ args = args.headD 0 + 1 := by rfl

/-- Evaluating `PRCode.proj` extracts the `idx`-th argument (default `0`). -/
@[simp] theorem evalPRCode_proj (arity idx : ℕ) (args : List ℕ) :
    evalPRCode (.proj arity idx) args = args.getD idx 0 := by rfl

/-- Evaluating `PRCode.comp` applies `f` to the list of evaluated argument codes `gs`. -/
@[simp] theorem evalPRCode_comp (arity k : ℕ) (f : PRCode) (gs : List PRCode) (args : List ℕ) :
    evalPRCode (.comp arity k f gs) args =
      evalPRCode f (gs.map fun g ↦ evalPRCode g args) := by
  change evalPRCode f (evalPRCodeList gs args) = _
  rw [evalPRCodeList_eq]

/-- Evaluating `PRCode.prec` on an empty argument list returns `0`. -/
@[simp] theorem evalPRCode_prec_nil (arity : ℕ) (g h : PRCode) :
    evalPRCode (.prec arity g h) [] = 0 := by rfl

/-- Base step of `evalPRCode` for `PRCode.prec` when the recursion counter is `0`. -/
@[simp] theorem evalPRCode_prec_zero (arity : ℕ) (g h : PRCode) (rest : List ℕ) :
    evalPRCode (.prec arity g h) (0 :: rest) = evalPRCode g rest := by rfl

/-- Inductive step of `evalPRCode` for `PRCode.prec` at `y + 1`. -/
@[simp] theorem evalPRCode_prec_succ (arity : ℕ) (g h : PRCode) (y : ℕ) (rest : List ℕ) :
    evalPRCode (.prec arity g h) ((y + 1) :: rest) =
      evalPRCode h (y :: evalPRCode (.prec arity g h) (y :: rest) :: rest) := by rfl

/-! ### Stack-machine evaluation certificate trees -/

/-- Step-by-step evaluation certificate tree for the stack-machine interpreter of `PRCode`. -/
inductive PREvalTree : Type
  /-- Leaf certificate for `PRCode.zero`. -/
  | zero : PREvalTree
  /-- Leaf certificate for `PRCode.succ`. -/
  | succ : PREvalTree
  /-- Leaf certificate for `PRCode.proj`. -/
  | proj : PREvalTree
  /-- Certificate node for composition storing `(val, tree)` argument pairs and head tree. -/
  | comp (argTrees : List (ℕ × PREvalTree)) (headTree : PREvalTree) : PREvalTree
  /-- Base-case certificate node for `PRCode.prec` (at `[]` or `0 :: rest`). -/
  | precZero (baseTree : PREvalTree) : PREvalTree
  /-- Step-case certificate node for `PRCode.prec` recording the previous value and subtrees. -/
  | precSucc (prevVal : ℕ) (prevTree stepTree : PREvalTree) : PREvalTree

mutual
/-- Computable verifier checking that evaluation tree `t` witnesses `evalPRCode c args = v`. -/
def PREvalTree.check : PRCode → List ℕ → ℕ → PREvalTree → Bool
  | .zero, _, v, .zero => decide (v = 0)
  | .succ, args, v, .succ => decide (v = args.headD 0 + 1)
  | .proj _ idx, args, v, .proj => decide (v = args.getD idx 0)
  | .comp _ _ f gs, args, v, .comp argTrees headTree =>
    checkArgList gs args argTrees && headTree.check f (argTrees.map Prod.fst) v
  | .prec _ _ _, [], v, .precZero _ => decide (v = 0)
  | .prec _ g _, 0 :: rest, v, .precZero bt => bt.check g rest v
  | .prec arity g h, (y + 1) :: rest, v, .precSucc pv pt st =>
    pt.check (.prec arity g h) (y :: rest) pv && st.check h (y :: pv :: rest) v
  | _, _, _, _ => false
termination_by _ _ _ t => sizeOf t

private def checkArgList : List PRCode → List ℕ → List (ℕ × PREvalTree) → Bool
  | [], _, [] => true
  | g :: gs, args, (v, t) :: ts => t.check g args v && checkArgList gs args ts
  | _, _, _ => false
termination_by _ _ ts => sizeOf ts
end

private lemma checkArgList_eq (gs : List PRCode) (args : List ℕ) (ts : List (ℕ × PREvalTree)) :
    checkArgList gs args ts = (decide (gs.length = ts.length) &&
      (gs.zip ts).all fun p ↦ p.2.2.check p.1 args p.2.1) := by
  induction gs generalizing ts with
  | nil => cases ts <;> simp [checkArgList]
  | cons _ _ ih =>
    cases ts with
    | nil => simp [checkArgList]
    | cons p _ =>
      rcases p with ⟨v, t⟩
      simp [checkArgList, ih, Bool.and_left_comm]

/-- Verification rule for `PREvalTree.zero` on `PRCode.zero`. -/
@[simp] theorem PREvalTree.check_zero (args : List ℕ) (v : ℕ) :
    PREvalTree.zero.check .zero args v = decide (v = 0) := by
  rw [PREvalTree.check]

/-- Verification rule for `PREvalTree.succ` on `PRCode.succ`. -/
@[simp] theorem PREvalTree.check_succ (args : List ℕ) (v : ℕ) :
    PREvalTree.succ.check .succ args v = decide (v = args.headD 0 + 1) := by
  rw [PREvalTree.check]

/-- Verification rule for `PREvalTree.proj` on `PRCode.proj`. -/
@[simp] theorem PREvalTree.check_proj (arity idx : ℕ) (args : List ℕ) (v : ℕ) :
    PREvalTree.proj.check (.proj arity idx) args v = decide (v = args.getD idx 0) := by
  rw [PREvalTree.check]

/-- Verification rule for `PREvalTree.comp` on `PRCode.comp`. -/
@[simp] theorem PREvalTree.check_comp (arity k : ℕ) (f : PRCode) (gs : List PRCode)
    (args : List ℕ) (v : ℕ) (argTrees : List (ℕ × PREvalTree)) (headTree : PREvalTree) :
    (PREvalTree.comp argTrees headTree).check (.comp arity k f gs) args v =
      (decide (gs.length = argTrees.length) &&
        ((gs.zip argTrees).all fun p ↦ p.2.2.check p.1 args p.2.1) &&
        headTree.check f (argTrees.map Prod.fst) v) := by
  rw [PREvalTree.check, checkArgList_eq]

/-- Verification rule for `PREvalTree.precZero` on `PRCode.prec` with empty arguments. -/
@[simp] theorem PREvalTree.check_precZero_nil (arity : ℕ) (g h : PRCode) (v : ℕ)
    (bt : PREvalTree) :
    (PREvalTree.precZero bt).check (.prec arity g h) [] v = decide (v = 0) := by
  rw [PREvalTree.check]

/-- Verification rule for `PREvalTree.precZero` on `PRCode.prec` with leading `0`. -/
@[simp] theorem PREvalTree.check_precZero_zero (arity : ℕ) (g h : PRCode) (rest : List ℕ)
    (v : ℕ) (bt : PREvalTree) :
    (PREvalTree.precZero bt).check (.prec arity g h) (0 :: rest) v = bt.check g rest v := by
  rw [PREvalTree.check]

/-- Verification rule for `PREvalTree.precSucc` on `PRCode.prec` with leading `y + 1`. -/
@[simp] theorem PREvalTree.check_precSucc (arity : ℕ) (g h : PRCode) (y : ℕ) (rest : List ℕ)
    (v pv : ℕ) (pt st : PREvalTree) :
    (PREvalTree.precSucc pv pt st).check (.prec arity g h) ((y + 1) :: rest) v =
      (pt.check (.prec arity g h) (y :: rest) pv && st.check h (y :: pv :: rest) v) := by
  rw [PREvalTree.check]

mutual
private lemma check_sound_aux : ∀ (t : PREvalTree) (c : PRCode) (args : List ℕ) (v : ℕ),
    t.check c args v = true → evalPRCode c args = v
  | .zero, c, args, v, h => by cases c <;> simp_all [PREvalTree.check]
  | .succ, c, args, v, h => by cases c <;> simp_all [PREvalTree.check]
  | .proj, c, args, v, h => by cases c <;> simp_all [PREvalTree.check]
  | .comp argTrees headTree, c, args, v, h => by
    cases c with
    | comp _ _ f gs =>
      rw [PREvalTree.check] at h
      simp only [Bool.and_eq_true] at h
      rw [evalPRCode_comp, ← checkArgList_sound argTrees gs args h.1]
      exact check_sound_aux headTree f (argTrees.map Prod.fst) v h.2
    | _ => simp [PREvalTree.check] at h
  | .precZero bt, c, args, v, h => by
    cases c with
    | prec _ g k =>
      cases args with
      | nil => simp_all
      | cons x rest =>
        cases x with
        | zero =>
          rw [PREvalTree.check_precZero_zero] at h
          exact check_sound_aux bt g rest v h
        | succ _ => simp [PREvalTree.check] at h
    | _ => simp [PREvalTree.check] at h
  | .precSucc pv pt st, c, args, v, h => by
    cases c with
    | prec arity g k =>
      cases args with
      | nil => simp [PREvalTree.check] at h
      | cons x rest =>
        cases x with
        | zero => simp [PREvalTree.check] at h
        | succ y =>
          rw [PREvalTree.check] at h
          simp only [Bool.and_eq_true] at h
          rw [evalPRCode_prec_succ, check_sound_aux pt (.prec arity g k) (y :: rest) pv h.1]
          exact check_sound_aux st k (y :: pv :: rest) v h.2
    | _ => simp [PREvalTree.check] at h
termination_by t _ _ _ => sizeOf t

private lemma checkArgList_sound :
    ∀ (ts : List (ℕ × PREvalTree)) (gs : List PRCode) (args : List ℕ),
      checkArgList gs args ts = true → ts.map Prod.fst = gs.map fun g ↦ evalPRCode g args
  | [], gs, _, h => by cases gs <;> simp_all [checkArgList]
  | (v, t) :: ts, gs, args, h => by
    cases gs with
    | nil => simp [checkArgList] at h
    | cons g gs =>
      simp only [checkArgList, Bool.and_eq_true] at h
      simp [check_sound_aux t g args v h.1, checkArgList_sound ts gs args h.2]
termination_by ts _ _ _ => sizeOf ts
end

/-- Soundness of `PREvalTree.check`: an accepted certificate uniquely determines `evalPRCode`. -/
theorem PREvalTree.check_sound {c : PRCode} {args : List ℕ} {v : ℕ} {t : PREvalTree}
    (ht : t.check c args v = true) : evalPRCode c args = v :=
  check_sound_aux t c args v ht

private lemma exists_checkArgList (gs : List PRCode) (args : List ℕ)
    (h : ∀ g ∈ gs, ∃ t : PREvalTree, t.check g args (evalPRCode g args) = true) :
    ∃ ts : List (ℕ × PREvalTree),
      ts.map Prod.fst = (gs.map fun g ↦ evalPRCode g args) ∧
      checkArgList gs args ts = true := by
  induction gs with
  | nil => exact ⟨[], rfl, by simp [checkArgList]⟩
  | cons g gs ih =>
    obtain ⟨t, ht⟩ := h g List.mem_cons_self
    obtain ⟨ts, hm, hc⟩ := ih fun g' hg' ↦ h g' (List.mem_cons_of_mem g hg')
    exact ⟨(evalPRCode g args, t) :: ts, by simp [hm], by simp [checkArgList, ht, hc]⟩

/-- Completeness of `PREvalTree.check`: every evaluation has a valid certificate tree. -/
theorem PREvalTree.exists_of_eval (c : PRCode) (args : List ℕ) :
    ∃ t : PREvalTree, t.check c args (evalPRCode c args) = true :=
  match c with
  | .zero => ⟨.zero, by simp⟩
  | .succ => ⟨.succ, by simp⟩
  | .proj _ _ => ⟨.proj, by simp⟩
  | .comp _ _ f gs => by
    obtain ⟨ts, hmap, hchk⟩ := exists_checkArgList gs args fun g _ ↦ exists_of_eval g args
    obtain ⟨ht, hht⟩ := exists_of_eval f (ts.map Prod.fst)
    refine ⟨.comp ts ht, ?_⟩
    rw [PREvalTree.check, Bool.and_eq_true]
    exact ⟨hchk, by rwa [evalPRCode_comp, ← hmap]⟩
  | .prec arity g h => by
    cases args with
    | nil => exact ⟨.precZero .zero, by simp⟩
    | cons x rest =>
      induction x with
      | zero => obtain ⟨bt, hbt⟩ := exists_of_eval g rest; exact ⟨.precZero bt, by simpa⟩
      | succ y ih =>
        obtain ⟨pt, hpt⟩ := ih
        obtain ⟨st, hst⟩ :=
          exists_of_eval h (y :: evalPRCode (.prec arity g h) (y :: rest) :: rest)
        exact ⟨.precSucc _ pt st, by simpa [Bool.and_eq_true] using ⟨hpt, hst⟩⟩
termination_by sizeOf c

/-! ### Canonical Gödel encodings and decoders -/

mutual
/-- Canonical natural-number encoding of `PRCode`. -/
def encodePRCode : PRCode → ℕ
  | .zero => Nat.pair 0 0 + 1
  | .succ => Nat.pair 1 0 + 1
  | .proj arity idx => Nat.pair 2 (Nat.pair arity idx) + 1
  | .comp arity k f gs =>
    Nat.pair 3 (Nat.pair arity (Nat.pair k (Nat.pair (encodePRCode f) (encodePRCodeList gs)))) + 1
  | .prec arity g h =>
    Nat.pair 4 (Nat.pair arity (Nat.pair (encodePRCode g) (encodePRCode h))) + 1

private def encodePRCodeList : List PRCode → ℕ
  | [] => 0
  | g :: gs => Nat.pair (encodePRCode g) (encodePRCodeList gs) + 1
end

private lemma encodePRCodeList_eq (gs : List PRCode) :
    encodePRCodeList gs = gs.foldr (fun g acc ↦ Nat.pair (encodePRCode g) acc + 1) 0 := by
  induction gs with
  | nil => rfl
  | cons _ _ ih => simp [encodePRCodeList, ih]

/-- Gödel code of `PRCode.zero`. -/
@[simp] theorem encodePRCode_zero : encodePRCode .zero = Nat.pair 0 0 + 1 := by rfl

/-- Gödel code of `PRCode.succ`. -/
@[simp] theorem encodePRCode_succ : encodePRCode .succ = Nat.pair 1 0 + 1 := by rfl

/-- Gödel code of `PRCode.proj`. -/
@[simp] theorem encodePRCode_proj (arity idx : ℕ) :
    encodePRCode (.proj arity idx) = Nat.pair 2 (Nat.pair arity idx) + 1 := by rfl

/-- Gödel code of `PRCode.comp`. -/
@[simp] theorem encodePRCode_comp (arity k : ℕ) (f : PRCode) (gs : List PRCode) :
    encodePRCode (.comp arity k f gs) = Nat.pair 3 (Nat.pair arity (Nat.pair k (Nat.pair
      (encodePRCode f) (gs.foldr (fun g acc ↦ Nat.pair (encodePRCode g) acc + 1) 0)))) + 1 := by
  change Nat.pair 3 (Nat.pair arity (Nat.pair k (Nat.pair _ (encodePRCodeList gs)))) + 1 = _
  rw [encodePRCodeList_eq]

/-- Gödel code of `PRCode.prec`. -/
@[simp] theorem encodePRCode_prec (arity : ℕ) (g h : PRCode) :
    encodePRCode (.prec arity g h) =
      Nat.pair 4 (Nat.pair arity (Nat.pair (encodePRCode g) (encodePRCode h))) + 1 := by rfl

mutual
/-- Total decoder from `ℕ` to `Option PRCode`. -/
def decodePRCode : ℕ → Option PRCode
  | 0 => none
  | m + 1 =>
    let b := m.unpair.2
    have hb : b ≤ m := Nat.unpair_right_le m
    match m.unpair.1 with
    | 0 => if b = 0 then some .zero else none
    | 1 => if b = 0 then some .succ else none
    | 2 => some (.proj b.unpair.1 b.unpair.2)
    | 3 =>
      let b1 := b.unpair.2
      let b2 := b1.unpair.2
      have _h2 : b2 ≤ m := (Nat.unpair_right_le _).trans ((Nat.unpair_right_le _).trans hb)
      match decodePRCode b2.unpair.1, decodePRCodeList b2.unpair.2 with
      | some f, some gs => some (.comp b.unpair.1 b1.unpair.1 f gs)
      | _, _ => none
    | 4 =>
      let b1 := b.unpair.2
      have _h1 : b1 ≤ m := (Nat.unpair_right_le _).trans hb
      match decodePRCode b1.unpair.1, decodePRCode b1.unpair.2 with
      | some g, some h => some (.prec b.unpair.1 g h)
      | _, _ => none
    | _ => none
termination_by n => n
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans _h2)
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans _h2)
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans _h1)
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans _h1)

private def decodePRCodeList : ℕ → Option (List PRCode)
  | 0 => some []
  | m + 1 =>
    match decodePRCode m.unpair.1, decodePRCodeList m.unpair.2 with
    | some g, some gs => some (g :: gs)
    | _, _ => none
termination_by n => n
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Nat.lt_succ_of_le (Nat.unpair_left_le _)
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)
end

/-- Round-trip decoding identity for `PRCode`. -/
@[simp] theorem decodePRCode_encodePRCode (c : PRCode) :
    decodePRCode (encodePRCode c) = some c := by
  induction c using PRCode.rec
    (motive_2 := fun gs ↦ decodePRCodeList (encodePRCodeList gs) = some gs) with
  | zero => rw [encodePRCode, decodePRCode.eq_2]; simp
  | succ => rw [encodePRCode, decodePRCode.eq_2]; simp
  | proj _ _ => rw [encodePRCode, decodePRCode.eq_2]; simp
  | comp _ _ _ _ ihf ihgs =>
    rw [encodePRCode, decodePRCode.eq_2]; simp only [Nat.unpair_pair, ihf, ihgs]
  | prec _ _ _ ihg ihh =>
    rw [encodePRCode, decodePRCode.eq_2]; simp only [Nat.unpair_pair, ihg, ihh]
  | nil => rw [encodePRCodeList, decodePRCodeList.eq_1]
  | cons _ _ ihg ihgs =>
    rw [encodePRCodeList, decodePRCodeList.eq_2]; simp only [Nat.unpair_pair, ihg, ihgs]

/-- Injectivity of `encodePRCode`. -/
theorem encodePRCode_injective : Function.Injective encodePRCode := fun _ _ h ↦ by
  have := congrArg decodePRCode h
  simpa using this

/-- Decidable equality on `PRCode`. -/
instance instDecidableEqPRCode : DecidableEq PRCode := fun a b ↦
  decidable_of_iff (encodePRCode a = encodePRCode b) encodePRCode_injective.eq_iff

mutual
/-- Canonical natural-number encoding of `PREvalTree`. -/
def encodePREvalTree : PREvalTree → ℕ
  | .zero => Nat.pair 0 0 + 1
  | .succ => Nat.pair 1 0 + 1
  | .proj => Nat.pair 2 0 + 1
  | .comp argTrees headTree =>
    Nat.pair 3 (Nat.pair (encodeArgTreeList argTrees) (encodePREvalTree headTree)) + 1
  | .precZero bt => Nat.pair 4 (encodePREvalTree bt) + 1
  | .precSucc pv pt st =>
    Nat.pair 5 (Nat.pair pv (Nat.pair (encodePREvalTree pt) (encodePREvalTree st))) + 1

private def encodeArgTreeList : List (ℕ × PREvalTree) → ℕ
  | [] => 0
  | (v, t) :: rest => Nat.pair (Nat.pair v (encodePREvalTree t)) (encodeArgTreeList rest) + 1
end

private lemma encodeArgTreeList_eq (L : List (ℕ × PREvalTree)) :
    encodeArgTreeList L =
      L.foldr (fun p acc ↦ Nat.pair (Nat.pair p.1 (encodePREvalTree p.2)) acc + 1) 0 := by
  induction L with
  | nil => rfl
  | cons _ _ ih => simp [encodeArgTreeList, ih]

/-- Gödel code of `PREvalTree.zero`. -/
@[simp] theorem encodePREvalTree_zero : encodePREvalTree .zero = Nat.pair 0 0 + 1 := by rfl

/-- Gödel code of `PREvalTree.succ`. -/
@[simp] theorem encodePREvalTree_succ : encodePREvalTree .succ = Nat.pair 1 0 + 1 := by rfl

/-- Gödel code of `PREvalTree.proj`. -/
@[simp] theorem encodePREvalTree_proj : encodePREvalTree .proj = Nat.pair 2 0 + 1 := by rfl

/-- Gödel code of `PREvalTree.comp`. -/
@[simp] theorem encodePREvalTree_comp (argTrees : List (ℕ × PREvalTree)) (headTree : PREvalTree) :
    encodePREvalTree (.comp argTrees headTree) = Nat.pair 3 (Nat.pair
      (argTrees.foldr (fun p acc ↦ Nat.pair (Nat.pair p.1 (encodePREvalTree p.2)) acc + 1) 0)
      (encodePREvalTree headTree)) + 1 := by
  change Nat.pair 3 (Nat.pair (encodeArgTreeList argTrees) (encodePREvalTree headTree)) + 1 = _
  rw [encodeArgTreeList_eq]

/-- Gödel code of `PREvalTree.precZero`. -/
@[simp] theorem encodePREvalTree_precZero (bt : PREvalTree) :
    encodePREvalTree (.precZero bt) = Nat.pair 4 (encodePREvalTree bt) + 1 := by rfl

/-- Gödel code of `PREvalTree.precSucc`. -/
@[simp] theorem encodePREvalTree_precSucc (pv : ℕ) (pt st : PREvalTree) :
    encodePREvalTree (.precSucc pv pt st) =
      Nat.pair 5 (Nat.pair pv (Nat.pair (encodePREvalTree pt) (encodePREvalTree st))) + 1 := by
  rfl

mutual
/-- Total decoder from `ℕ` to `Option PREvalTree`. -/
def decodePREvalTree : ℕ → Option PREvalTree
  | 0 => none
  | m + 1 =>
    let b := m.unpair.2
    have hb : b ≤ m := Nat.unpair_right_le m
    match m.unpair.1 with
    | 0 => if b = 0 then some .zero else none
    | 1 => if b = 0 then some .succ else none
    | 2 => if b = 0 then some .proj else none
    | 3 =>
      match decodeArgTreeList b.unpair.1, decodePREvalTree b.unpair.2 with
      | some argTrees, some headTree => some (.comp argTrees headTree)
      | _, _ => none
    | 4 => (decodePREvalTree b).map .precZero
    | 5 =>
      let b1 := b.unpair.2
      have _h1 : b1 ≤ m := (Nat.unpair_right_le _).trans hb
      match decodePREvalTree b1.unpair.1, decodePREvalTree b1.unpair.2 with
      | some pt, some st => some (.precSucc b.unpair.1 pt st)
      | _, _ => none
    | _ => none
termination_by n => n
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans hb)
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans hb)
    | exact Nat.lt_succ_of_le hb
    | exact Nat.lt_succ_of_le ((Nat.unpair_left_le _).trans _h1)
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans _h1)

private def decodeArgTreeList : ℕ → Option (List (ℕ × PREvalTree))
  | 0 => some []
  | m + 1 =>
    let hd := m.unpair.1
    have _hhd : hd ≤ m := Nat.unpair_left_le m
    match decodePREvalTree hd.unpair.2, decodeArgTreeList m.unpair.2 with
    | some t, some rest => some ((hd.unpair.1, t) :: rest)
    | _, _ => none
termination_by n => n
decreasing_by
  all_goals simp_wf
  all_goals first
    | exact Nat.lt_succ_of_le ((Nat.unpair_right_le _).trans _hhd)
    | exact Nat.lt_succ_of_le (Nat.unpair_right_le _)
end

/-- Round-trip decoding identity for `PREvalTree`. -/
@[simp] theorem decodePREvalTree_encodePREvalTree (t : PREvalTree) :
    decodePREvalTree (encodePREvalTree t) = some t := by
  induction t using PREvalTree.rec
    (motive_2 := fun L ↦ decodeArgTreeList (encodeArgTreeList L) = some L)
    (motive_3 := fun p ↦ decodePREvalTree (encodePREvalTree p.2) = some p.2) with
  | zero => rw [encodePREvalTree, decodePREvalTree.eq_2]; simp
  | succ => rw [encodePREvalTree, decodePREvalTree.eq_2]; simp
  | proj => rw [encodePREvalTree, decodePREvalTree.eq_2]; simp
  | comp _ _ iha ihh =>
    rw [encodePREvalTree, decodePREvalTree.eq_2]; simp only [Nat.unpair_pair, iha, ihh]
  | precZero _ ih =>
    rw [encodePREvalTree, decodePREvalTree.eq_2]
    simp only [Nat.unpair_pair, ih, Option.map_some]
  | precSucc _ _ _ ihp ihs =>
    rw [encodePREvalTree, decodePREvalTree.eq_2]; simp only [Nat.unpair_pair, ihp, ihs]
  | nil => rw [encodeArgTreeList, decodeArgTreeList.eq_1]
  | cons p _ ihp ihL =>
    rcases p with ⟨v, t⟩
    rw [encodeArgTreeList, decodeArgTreeList.eq_2]; simp only [Nat.unpair_pair, ihp, ihL]
  | mk _ _ ih => exact ih

/-- Injectivity of `encodePREvalTree`. -/
theorem encodePREvalTree_injective : Function.Injective encodePREvalTree := fun _ _ h ↦ by
  have := congrArg decodePREvalTree h
  simpa using this

/-- Decidable equality on `PREvalTree`. -/
instance instDecidableEqPREvalTree : DecidableEq PREvalTree := fun a b ↦
  decidable_of_iff (encodePREvalTree a = encodePREvalTree b) encodePREvalTree_injective.eq_iff

/-! ### Total arity-2 code decoding and arithmetized evaluation predicates -/

/-- Canonical arity-2 `PRCode` evaluating identically to `1` (constant true binary predicate). -/
def constTruePRCode : PRCode := .comp 2 1 .succ [.comp 2 1 .zero [.proj 2 0]]

/-- Definitional equation for `constTruePRCode`. -/
theorem constTruePRCode_def :
    constTruePRCode = .comp 2 1 .succ [.comp 2 1 .zero [.proj 2 0]] := by rfl

/-- `constTruePRCode` is well-typed of arity `2`. -/
@[simp] theorem wellTyped_constTruePRCode : constTruePRCode.wellTyped 2 = true := by
  simp [constTruePRCode_def]

/-- Evaluating `constTruePRCode` on any pair `[e, n]` produces `1`. -/
@[simp] theorem evalPRCode_constTruePRCode (e n : ℕ) :
    evalPRCode constTruePRCode [e, n] = 1 := by
  simp [constTruePRCode_def]

/-- Total decoder of arity-2 primitive recursive codes, defaulting to `constTruePRCode`. -/
def decodePRTotal (d : ℕ) : PRCode :=
  match decodePRCode d with
  | some c => if c.wellTyped 2 then c else constTruePRCode
  | none => constTruePRCode

/-- Definitional equation for `decodePRTotal`. -/
theorem decodePRTotal_def (d : ℕ) :
    decodePRTotal d = match decodePRCode d with
      | some c => if c.wellTyped 2 then c else constTruePRCode
      | none => constTruePRCode := by rfl

/-- Every output of `decodePRTotal` is well-typed of arity `2`. -/
theorem wellTyped_decodePRTotal (d : ℕ) : (decodePRTotal d).wellTyped 2 = true := by
  rw [decodePRTotal_def]
  cases decodePRCode d with
  | none => simp
  | some c =>
    dsimp only
    split_ifs with h <;> simp [h]

/-- Predicate asserting that `d` decodes to a well-typed arity-2 `PRCode`. -/
def ValidPR (d : ℕ) : Prop := ∃ c : PRCode, decodePRCode d = some c ∧ c.wellTyped 2 = true

/-- Definitional equation for `ValidPR`. -/
theorem validPR_def (d : ℕ) :
    ValidPR d = (∃ c : PRCode, decodePRCode d = some c ∧ c.wellTyped 2 = true) := by rfl

/-- Decider-oriented characterization of `ValidPR d`. -/
theorem validPR_iff (d : ℕ) :
    ValidPR d ↔ match decodePRCode d with
      | some c => c.wellTyped 2 = true
      | none => False := by
  cases h : decodePRCode d <;> simp [ValidPR, h]

/-- Decidability of `ValidPR d`. -/
instance instDecidableValidPR (d : ℕ) : Decidable (ValidPR d) :=
  match h : decodePRCode d with
  | none => isFalse (by simp [validPR_iff, h])
  | some c => decidable_of_iff (c.wellTyped 2 = true) (by simp [validPR_iff, h])

/-- `decodePRTotal d` recovers `c` whenever `d` validly encodes an arity-2 code `c`. -/
theorem decodePRTotal_of_validPR {d : ℕ} {c : PRCode} (hd : decodePRCode d = some c)
    (hc : c.wellTyped 2 = true) : decodePRTotal d = c := by
  simp [decodePRTotal_def, hd, hc]

/-- `decodePRTotal d` falls back to `constTruePRCode` whenever `¬ ValidPR d`. -/
theorem decodePRTotal_of_not_validPR {d : ℕ} (h : ¬ ValidPR d) :
    decodePRTotal d = constTruePRCode := by
  rw [decodePRTotal_def]
  cases hd : decodePRCode d with
  | none => rfl
  | some c =>
    cases hw : c.wellTyped 2 with
    | false => simp [hw]
    | true => exact absurd ⟨c, hd, hw⟩ h

/-- Certified Boolean evaluation relation `EvalCertPR d e n b w`: `w` encodes a valid
`PREvalTree` witnessing that `decodePRTotal d` on `[e, n]` returns a value with truth flag
`b ∈ {0, 1}`. -/
def EvalCertPR (d e n b w : ℕ) : Prop :=
  b ≤ 1 ∧ ∃ t : PREvalTree, decodePREvalTree w = some t ∧
    ∃ v : ℕ, t.check (decodePRTotal d) [e, n] v = true ∧ b = if v = 0 then 0 else 1

/-- Definitional equation for `EvalCertPR`. -/
theorem evalCertPR_def (d e n b w : ℕ) :
    EvalCertPR d e n b w = (b ≤ 1 ∧ ∃ t : PREvalTree, decodePREvalTree w = some t ∧
      ∃ v : ℕ, t.check (decodePRTotal d) [e, n] v = true ∧ b = if v = 0 then 0 else 1) := by
  rfl

/-- Decider-oriented characterization of `EvalCertPR d e n b w`. -/
theorem evalCertPR_iff (d e n b w : ℕ) :
    EvalCertPR d e n b w ↔ b ≤ 1 ∧ match decodePREvalTree w with
      | none => False
      | some t => let v := evalPRCode (decodePRTotal d) [e, n]
        t.check (decodePRTotal d) [e, n] v = true ∧ b = if v = 0 then 0 else 1 := by
  rw [evalCertPR_def]
  cases hw : decodePREvalTree w with
  | none => simp
  | some t =>
    simp only [Option.some.injEq, exists_eq_left', and_congr_right_iff]
    exact fun _ ↦
      ⟨fun ⟨v, hv, hb⟩ ↦ by obtain rfl := PREvalTree.check_sound hv; exact ⟨hv, hb⟩,
       fun ⟨hv, hb⟩ ↦ ⟨_, hv, hb⟩⟩

/-- Decidability of `EvalCertPR d e n b w`. -/
instance instDecidableEvalCertPR (d e n b w : ℕ) : Decidable (EvalCertPR d e n b w) :=
  match hw : decodePREvalTree w with
  | none => isFalse (by simp [evalCertPR_iff, hw])
  | some t => decidable_of_iff
      (b ≤ 1 ∧ let v := evalPRCode (decodePRTotal d) [e, n]
        t.check (decodePRTotal d) [e, n] v = true ∧ b = if v = 0 then 0 else 1)
      (by simp [evalCertPR_iff, hw])

private lemma evalCertPR_eq_flag {d e n b w : ℕ} (h : EvalCertPR d e n b w) :
    b = if evalPRCode (decodePRTotal d) [e, n] = 0 then 0 else 1 := by
  rw [evalCertPR_iff] at h
  rcases hw : decodePREvalTree w with _ | t <;> simp only [hw] at h
  · exact False.elim h.2
  · exact h.2.2

/-- Uniqueness of Boolean outputs certified by `EvalCertPR`. -/
theorem EvalCertPR.unique {d e n b₁ b₂ w₁ w₂ : ℕ}
    (h₁ : EvalCertPR d e n b₁ w₁) (h₂ : EvalCertPR d e n b₂ w₂) : b₁ = b₂ :=
  (evalCertPR_eq_flag h₁).trans (evalCertPR_eq_flag h₂).symm

/-- Existence of a certified evaluation outcome for every `(d, e, n)`. -/
theorem exists_evalCertPR (d e n : ℕ) : ∃ b w : ℕ, EvalCertPR d e n b w := by
  obtain ⟨t, ht⟩ := PREvalTree.exists_of_eval (decodePRTotal d) [e, n]
  let v := evalPRCode (decodePRTotal d) [e, n]
  refine ⟨if v = 0 then 0 else 1, encodePREvalTree t, ?_, t,
    decodePREvalTree_encodePREvalTree t, v, ht, rfl⟩
  split_ifs <;> omega

/-- Provable evaluation relation `EvalPR d e n b ↔ ∃ w, EvalCertPR d e n b w`. -/
def EvalPR (d e n b : ℕ) : Prop := ∃ w : ℕ, EvalCertPR d e n b w

/-- Definitional equation for `EvalPR`. -/
theorem evalPR_def (d e n b : ℕ) :
    EvalPR d e n b = (∃ w : ℕ, EvalCertPR d e n b w) := by rfl

/-- Existential certificate characterization of `EvalPR`. -/
theorem evalPR_iff (d e n b : ℕ) :
    EvalPR d e n b ↔ ∃ w : ℕ, EvalCertPR d e n b w := by rfl

/-- Semantic characterization of `EvalPR d e n b` via `evalPRCode`. -/
theorem evalPR_iff_evalPRCode (d e n b : ℕ) :
    EvalPR d e n b ↔ b = if evalPRCode (decodePRTotal d) [e, n] = 0 then 0 else 1 := by
  constructor
  · exact fun ⟨_, hw⟩ ↦ evalCertPR_eq_flag hw
  · intro hb
    obtain ⟨t, ht⟩ := PREvalTree.exists_of_eval (decodePRTotal d) [e, n]
    refine ⟨encodePREvalTree t, ?_⟩
    rw [evalCertPR_iff, decodePREvalTree_encodePREvalTree]
    refine ⟨?_, ht, hb⟩
    rw [hb]
    split_ifs <;> omega

/-- Uniqueness of Boolean outcomes satisfying `EvalPR`. -/
theorem EvalPR.unique {d e n b₁ b₂ : ℕ}
    (h₁ : EvalPR d e n b₁) (h₂ : EvalPR d e n b₂) : b₁ = b₂ := by
  obtain ⟨_, hw₁⟩ := h₁
  obtain ⟨_, hw₂⟩ := h₂
  exact hw₁.unique hw₂

/-- Every triple `(d, e, n)` admits an `EvalPR` outcome `b`. -/
theorem exists_evalPR (d e n : ℕ) : ∃ b : ℕ, EvalPR d e n b := by
  obtain ⟨b, w, hw⟩ := exists_evalCertPR d e n
  exact ⟨b, w, hw⟩

/-- Universal test success `AllPR d e ↔ ∀ n, EvalPR d e n 1`. -/
def AllPR (d e : ℕ) : Prop := ∀ n : ℕ, EvalPR d e n 1

/-- Definitional equation for `AllPR`. -/
theorem allPR_def (d e : ℕ) : AllPR d e = (∀ n : ℕ, EvalPR d e n 1) := by rfl

/-- Characterization of `AllPR d e` via universal quantification over `EvalPR`. -/
theorem allPR_iff (d e : ℕ) : AllPR d e ↔ ∀ n : ℕ, EvalPR d e n 1 := by rfl

/-- Semantic characterization of `AllPR d e` via `evalPRCode`. -/
theorem allPR_iff_forall_evalPRCode_ne_zero (d e : ℕ) :
    AllPR d e ↔ ∀ n : ℕ, evalPRCode (decodePRTotal d) [e, n] ≠ 0 := by
  simp only [allPR_iff, evalPR_iff_evalPRCode]
  refine forall_congr' fun n ↦ ?_
  split_ifs with h <;> simp [h]

/-- Bad-run witness `BadRun d e n u` recording `1`-certificates on `< n` and `0` at `n`. -/
def BadRun (d e n u : ℕ) : Prop :=
  ∃ us : List ℕ, Encodable.decode u = some us ∧ us.length = n + 1 ∧
    (∀ i < n, EvalCertPR d e i 1 (us.getD i 0)) ∧ EvalCertPR d e n 0 (us.getD n 0)

/-- Definitional equation for `BadRun`. -/
theorem badRun_def (d e n u : ℕ) : BadRun d e n u =
    (∃ us : List ℕ, Encodable.decode u = some us ∧ us.length = n + 1 ∧
      (∀ i < n, EvalCertPR d e i 1 (us.getD i 0)) ∧ EvalCertPR d e n 0 (us.getD n 0)) := by rfl

private lemma list_getD_eq_getElem {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  rw [List.getD_eq_getElem?_getD, getElem?_pos l i hi]
  rfl

/-- Decider-oriented characterization of `BadRun d e n u`. -/
theorem badRun_iff (d e n u : ℕ) : BadRun d e n u ↔
    match Encodable.decode (α := List ℕ) u with
    | none => False
    | some us => ∃ h : us.length = n + 1,
        (∀ i (hi : i < n), EvalCertPR d e i 1 (us[i]'(by omega))) ∧
        EvalCertPR d e n 0 (us[n]'(by omega)) := by
  rw [badRun_def]
  cases h : Encodable.decode (α := List ℕ) u with
  | none => simp
  | some us =>
    simp only [Option.some.injEq, exists_eq_left']
    exact ⟨fun ⟨hl, hlt, hn⟩ ↦ ⟨hl,
        fun i hi ↦ (list_getD_eq_getElem (l := us) (i := i) (by omega)).symm ▸ hlt i hi,
        (list_getD_eq_getElem (l := us) (i := n) (by omega)).symm ▸ hn⟩,
      fun ⟨hl, hlt, hn⟩ ↦ ⟨hl,
        fun i hi ↦ (list_getD_eq_getElem (l := us) (i := i) (by omega)) ▸ hlt i hi,
        (list_getD_eq_getElem (l := us) (i := n) (by omega)) ▸ hn⟩⟩

/-- Decidability of `BadRun d e n u`. -/
instance instDecidableBadRun (d e n u : ℕ) : Decidable (BadRun d e n u) :=
  match h : Encodable.decode (α := List ℕ) u with
  | none => isFalse (by rw [badRun_iff, h]; exact False.elim)
  | some us =>
    if hlen : us.length = n + 1 then
      decidable_of_iff
        ((∀ i : Fin n, EvalCertPR d e i.1 1 (us[i.1]'(by omega))) ∧
          EvalCertPR d e n 0 (us[n]'(by omega)))
        (by
          rw [badRun_iff, h]
          simp [hlen, Fin.forall_iff])
    else
      isFalse (by
        rw [badRun_iff, h]
        rintro ⟨hl, _⟩
        exact hlen hl)

/-- Equivalence between `AllPR d e` and non-existence of a finite `BadRun` witness. -/
theorem allPR_iff_not_exists_badRun (d e : ℕ) :
    AllPR d e ↔ ¬ ∃ n u : ℕ, BadRun d e n u := by
  constructor
  · -- Step 1: A `BadRun` witness certifies output `0` at `n`, contradicting `AllPR d e`.
    rintro hall ⟨n, u, hbad⟩
    rw [badRun_def] at hbad
    obtain ⟨us, _, _, _, hzero⟩ := hbad
    exact absurd ((hall n).unique ⟨us.getD n 0, hzero⟩) (by decide)
  · -- Step 2: From `¬ AllPR d e`, pick the least failing index `n` and its `0`-certificate `wn`.
    intro hnobad
    classical
    by_contra hnot
    rw [allPR_iff] at hnot
    push Not at hnot
    let n := Nat.find hnot
    have hn : ¬ EvalPR d e n 1 := Nat.find_spec hnot
    have hlt : ∀ i < n, EvalPR d e i 1 := fun i hi ↦ not_not.mp (Nat.find_min hnot hi)
    obtain ⟨b, wn, hbn⟩ := exists_evalCertPR d e n
    have hb0 : b = 0 := by
      have hble : b ≤ 1 := (evalCertPR_iff d e n b wn).mp hbn |>.1
      have hne : b ≠ 1 := fun h1 ↦ hn ⟨wn, h1 ▸ hbn⟩
      omega
    have hzero : EvalCertPR d e n 0 wn := hb0 ▸ hbn
    -- Step 3: Assemble `[w₀, ..., wₙ₋₁, wn]` and encode it as a `BadRun` witness.
    let pref : List ℕ := List.ofFn fun i : Fin n ↦ Classical.choose (hlt i.1 i.2)
    let us : List ℕ := pref ++ [wn]
    have hlen : us.length = n + 1 := by simp [us, pref]
    have hpref_getD : ∀ i (hi : i < n), us.getD i 0 = Classical.choose (hlt i hi) := by
      intro i hi
      rw [list_getD_eq_getElem (by omega)]
      have hi' : i < pref.length := by simp [pref, hi]
      rw [List.getElem_append_left hi']
      simp [pref]
    have hn_getD : us.getD n 0 = wn := by
      rw [list_getD_eq_getElem (by omega)]
      have hplen : pref.length ≤ n := by simp [pref]
      rw [List.getElem_append_right hplen]
      simp [pref]
    refine hnobad ⟨n, Encodable.encode us, ?_⟩
    rw [badRun_def]
    refine ⟨us, Encodable.encodek us, hlen, ?_, ?_⟩
    · intro i hi
      rw [hpref_getD i hi]
      exact Classical.choose_spec (hlt i hi)
    · rw [hn_getD]
      exact hzero

/-! ### Concrete positive and negative witnesses -/

/-- Positive witness: `constTruePRCode` has arity `2` and evaluates to `1` on `[3, 5]`. -/
theorem constTruePRCode_arity_eval_witness :
    constTruePRCode.Arity 2 ∧ evalPRCode constTruePRCode [3, 5] = 1 := by
  simp

/-- Positive certificate witness: an explicit `PREvalTree` verifying `constTruePRCode` on
`[3, 5]`. -/
theorem constTruePRCode_check_witness :
    (PREvalTree.comp [(0, .comp [(3, .proj)] .zero)] .succ).check
      constTruePRCode [3, 5] 1 = true := by
  simp [constTruePRCode_def]

/-- Positive coded certificate witness: `EvalCertPR` accepts the encoded tree for `constTruePRCode`
on `(3, 5)`. -/
theorem evalCertPR_constTruePRCode_witness :
    EvalCertPR (encodePRCode constTruePRCode) 3 5 1
      (encodePREvalTree (.comp [(0, .comp [(3, .proj)] .zero)] .succ)) := by
  rw [evalCertPR_iff, decodePREvalTree_encodePREvalTree]
  rw [decodePRTotal_of_validPR (decodePRCode_encodePRCode constTruePRCode)
    wellTyped_constTruePRCode]
  simp [constTruePRCode_def]

/-- Negative arity witness: `PRCode.prec 0 .zero .zero` is not well-typed of arity `1`. -/
theorem not_arity_prec_zero : ¬ (PRCode.prec 0 .zero .zero).Arity 1 := by
  simp

/-- Negative certificate witness: `PREvalTree.zero` fails to verify `PRCode.succ` on `[0]` with
claimed output `0`. -/
theorem check_zero_succ_eq_false : PREvalTree.zero.check .succ [0] 0 = false := by
  simp [PREvalTree.check]

/-- Negative validity witness: `0` does not decode to a valid arity-2 `PRCode`. -/
theorem not_validPR_zero : ¬ ValidPR 0 := by
  simp [validPR_iff, decodePRCode]

end Nat.Primrec
