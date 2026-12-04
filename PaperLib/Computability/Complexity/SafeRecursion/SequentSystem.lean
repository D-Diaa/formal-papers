/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Computability.Complexity.SafeRecursion.Defs

/-!
# Sequent Calculus Characterization of the Bellantoni–Cook Algebra

This module formalizes the two-sorted modal sequent system for Bellantoni and Cook's
safe-normal function algebra `Computability.BellantoniCook` unconditionally under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`). Sequents have the canonical left-normal,
right-safe form `□N^m, N^n ⇒ A` where `A` is either safe (`N`, `Computability.BCType.safe`) or
normal (`□N`, `Computability.BCType.normal`).

## Main definitions

* `Computability.BCType`: modal types `safe` (`N`) and `normal` (`□N`).
* `Computability.BCDerivation`: 15-rule inductive sequent system `□N^m, N^n ⇒ A` covering
  identity, zero, normal/safe weakening, adjacent normal/safe exchange, `□`-left and `□`-right,
  binary successors, normal/safe cut, normal/safe conditional, and safe recursion on notation.
* `Computability.BCDerivation.size`: total number of inference rule applications in a derivation.
* `Computability.BCDerivation.eval`: denotational semantics interpreting a derivation of
  `□N^m, N^n ⇒ A` as a two-sorted function `List.Vector ℕ m → List.Vector ℕ n → ℕ`.

## Main results

* `Computability.BCDerivation.size_pos`: every derivation has strictly positive size, accompanied by
  `@[simp]` size equations for all 15 rules.
* `Computability.BCDerivation.eval_id`, `...`, `Computability.BCDerivation.eval_srec`, and
  `Computability.BCDerivation.eval_{condSafe,condNormal,srec}_{zero,two_mul,two_mul_add_one}`:
  `@[simp]` reduction equations and explicit three-branch evaluation lemmas for conditionals and
  safe recursion.
* `Computability.BCDerivation.elimSafeOfModal`: safe-argument elimination for modal succedents,
  contracting any derivation `□N^m, N^n ⇒ □N` to `□N^m ⇒ □N` of no larger size (and strictly
  smaller size whenever `n > 0`) with identical denotation.
* `Computability.BCDerivation.bellantoniCook_eval`,
  `Computability.BellantoniCook.exists_bcDerivation_safe`,
  `Computability.bellantoniCook_iff_exists_bcDerivation`, and
  `Computability.bellantoniCook_iff_exists_bcDerivation_safe`: soundness, safe-conclusion
  completeness, and exact equivalence between sequent derivability and the Bellantoni–Cook algebra.

## References

* S. Bellantoni and S. Cook, *A new recursion-theoretic characterization of the polytime
  functions*, Computational Complexity **2** (1992), no. 2, 97–110,
  `doi:10.1007/BF01201998`.
* M. Hofmann, *A mixed modal/linear lambda calculus with applications to Bellantoni-Cook safe
  recursion*, Computer Science Logic (CSL '97), Lecture Notes in Computer Science 1414,
  Springer, 1998, pp. 275–294, `doi:10.1007/bfb0028020`.
* M. Hofmann, *Safe recursion with higher types and BCK-algebra*, Annals of Pure and Applied
  Logic **104** (2000), no. 1–3, 113–166, `doi:10.1016/s0168-0072(00)00010-5`.
* S. J. Bellantoni, K.-H. Niggl, and H. Schwichtenberg, *Higher type recursion, ramification and
  polynomial time*, Annals of Pure and Applied Logic **104** (2000), no. 1–3, 17–30,
  `doi:10.1016/s0168-0072(00)00006-3`.
* S. Cook and P. Nguyen, *Logical Foundations of Proof Complexity*, Cambridge University Press,
  2010, ISBN `978-0-521-51729-4`, `doi:10.1017/CBO9780511676277`.

## Tags

safe recursion, Bellantoni-Cook algebra, modal sequent calculus, implicit computational complexity
-/

public section

namespace Computability

/-! ### Section 1: Modal Types and Sequent Derivations -/

/-- Modal types of the Bellantoni-Cook sequent system: safe (`N`) and normal (`□N`). -/
inductive BCType : Type
  | safe
  | normal
  deriving DecidableEq, Repr

/-- Sequent derivations `□N^m, N^n ⇒ A` of the modal Bellantoni-Cook system, using the canonical
left-normal, right-safe context ordering. -/
inductive BCDerivation : ℕ → ℕ → BCType → Type
  | id : BCDerivation 0 1 .safe
  | wkSafe {m n : ℕ} {A : BCType} (d : BCDerivation m n A) : BCDerivation m (n + 1) A
  | wkNormal {m n : ℕ} {A : BCType} (d : BCDerivation m n A) : BCDerivation (m + 1) n A
  | exchSafe {m n : ℕ} {A : BCType} (k : ℕ) (hk : k + 1 < n) (d : BCDerivation m n A) :
      BCDerivation m n A
  | exchNormal {m n : ℕ} {A : BCType} (k : ℕ) (hk : k + 1 < m) (d : BCDerivation m n A) :
      BCDerivation m n A
  | boxLeft {m n : ℕ} {A : BCType} (d : BCDerivation m (n + 1) A) : BCDerivation (m + 1) n A
  | boxRight {m : ℕ} (d : BCDerivation m 0 .safe) : BCDerivation m 0 .normal
  | zero : BCDerivation 0 0 .safe
  | succ0 {m n : ℕ} {A : BCType} (d : BCDerivation m n A) : BCDerivation m n A
  | succ1 {m n : ℕ} {A : BCType} (d : BCDerivation m n A) : BCDerivation m n A
  | cutSafe {m n : ℕ} {A : BCType} (d₀ : BCDerivation m n .safe)
      (d₁ : BCDerivation m (n + 1) A) : BCDerivation m n A
  | cutNormal {m n : ℕ} {A : BCType} (d₀ : BCDerivation m n .normal)
      (d₁ : BCDerivation (m + 1) n A) : BCDerivation m n A
  | condSafe {m n : ℕ} (d₀ : BCDerivation m n .safe)
      (d₁ d₂ : BCDerivation m (n + 1) .safe) : BCDerivation m (n + 1) .safe
  | condNormal {m n : ℕ} (d₀ : BCDerivation m n .safe)
      (d₁ d₂ : BCDerivation (m + 1) n .safe) : BCDerivation (m + 1) n .safe
  | srec {m n : ℕ} (d₀ : BCDerivation m n .safe)
      (d₁ d₂ : BCDerivation (m + 1) (n + 1) .safe) : BCDerivation (m + 1) n .safe

namespace BCDerivation

/-! ### Section 2: Derivation Size -/

/-- Number of inference rule occurrences in a `Computability.BCDerivation`. -/
@[expose] def size {m n : ℕ} {A : BCType} : BCDerivation m n A → ℕ
  | .id => 1
  | .wkSafe d => d.size + 1
  | .wkNormal d => d.size + 1
  | .exchSafe _ _ d => d.size + 1
  | .exchNormal _ _ d => d.size + 1
  | .boxLeft d => d.size + 1
  | .boxRight d => d.size + 1
  | .zero => 1
  | .succ0 d => d.size + 1
  | .succ1 d => d.size + 1
  | .cutSafe d₀ d₁ => d₀.size + d₁.size + 1
  | .cutNormal d₀ d₁ => d₀.size + d₁.size + 1
  | .condSafe d₀ d₁ d₂ => d₀.size + d₁.size + d₂.size + 1
  | .condNormal d₀ d₁ d₂ => d₀.size + d₁.size + d₂.size + 1
  | .srec d₀ d₁ d₂ => d₀.size + d₁.size + d₂.size + 1

@[simp]
lemma size_id : (BCDerivation.id).size = 1 := by rfl

@[simp]
lemma size_wkSafe {m n : ℕ} {A : BCType} (d : BCDerivation m n A) :
    (BCDerivation.wkSafe d).size = d.size + 1 := by rfl

@[simp]
lemma size_wkNormal {m n : ℕ} {A : BCType} (d : BCDerivation m n A) :
    (BCDerivation.wkNormal d).size = d.size + 1 := by rfl

@[simp]
lemma size_exchSafe {m n : ℕ} {A : BCType} (k : ℕ) (hk : k + 1 < n) (d : BCDerivation m n A) :
    (BCDerivation.exchSafe k hk d).size = d.size + 1 := by rfl

@[simp]
lemma size_exchNormal {m n : ℕ} {A : BCType} (k : ℕ) (hk : k + 1 < m) (d : BCDerivation m n A) :
    (BCDerivation.exchNormal k hk d).size = d.size + 1 := by rfl

@[simp]
lemma size_boxLeft {m n : ℕ} {A : BCType} (d : BCDerivation m (n + 1) A) :
    (BCDerivation.boxLeft d).size = d.size + 1 := by rfl

@[simp]
lemma size_boxRight {m : ℕ} (d : BCDerivation m 0 .safe) :
    (BCDerivation.boxRight d).size = d.size + 1 := by rfl

@[simp]
lemma size_zero : (BCDerivation.zero).size = 1 := by rfl

@[simp]
lemma size_succ0 {m n : ℕ} {A : BCType} (d : BCDerivation m n A) :
    (BCDerivation.succ0 d).size = d.size + 1 := by rfl

@[simp]
lemma size_succ1 {m n : ℕ} {A : BCType} (d : BCDerivation m n A) :
    (BCDerivation.succ1 d).size = d.size + 1 := by rfl

@[simp]
lemma size_cutSafe {m n : ℕ} {A : BCType} (d₀ : BCDerivation m n .safe)
    (d₁ : BCDerivation m (n + 1) A) :
    (BCDerivation.cutSafe d₀ d₁).size = d₀.size + d₁.size + 1 := by rfl

@[simp]
lemma size_cutNormal {m n : ℕ} {A : BCType} (d₀ : BCDerivation m n .normal)
    (d₁ : BCDerivation (m + 1) n A) :
    (BCDerivation.cutNormal d₀ d₁).size = d₀.size + d₁.size + 1 := by rfl

@[simp]
lemma size_condSafe {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation m (n + 1) .safe) :
    (BCDerivation.condSafe d₀ d₁ d₂).size = d₀.size + d₁.size + d₂.size + 1 := by rfl

@[simp]
lemma size_condNormal {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation (m + 1) n .safe) :
    (BCDerivation.condNormal d₀ d₁ d₂).size = d₀.size + d₁.size + d₂.size + 1 := by rfl

@[simp]
lemma size_srec {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation (m + 1) (n + 1) .safe) :
    (BCDerivation.srec d₀ d₁ d₂).size = d₀.size + d₁.size + d₂.size + 1 := by rfl

/-- Every derivation has strictly positive size. -/
theorem size_pos {m n : ℕ} {A : BCType} (d : BCDerivation m n A) : 0 < d.size := by
  cases d <;> simp

/-! ### Section 3: Denotational Semantics -/

/-- Denotational semantics interpreting a derivation of `□N^m, N^n ⇒ A` as a two-sorted function
`List.Vector ℕ m → List.Vector ℕ n → ℕ`. -/
@[expose] def eval {m n : ℕ} {A : BCType} :
    BCDerivation m n A → List.Vector ℕ m → List.Vector ℕ n → ℕ
  | .id, _, ys => ys.head
  | .wkSafe d, xs, ys => d.eval xs (vecInit ys)
  | .wkNormal d, xs, ys => d.eval xs.tail ys
  | .exchSafe k hk d, xs, ys => d.eval xs (vecSwap k hk ys)
  | .exchNormal k hk d, xs, ys => d.eval (vecSwap k hk xs) ys
  | .boxLeft d, xs, ys => d.eval xs.tail (vecSnoc ys xs.head)
  | .boxRight d, xs, _ => d.eval xs List.Vector.nil
  | .zero, _, _ => 0
  | .succ0 d, xs, ys => bcSucc false (d.eval xs ys)
  | .succ1 d, xs, ys => bcSucc true (d.eval xs ys)
  | .cutSafe d₀ d₁, xs, ys => d₁.eval xs (vecSnoc ys (d₀.eval xs ys))
  | .cutNormal d₀ d₁, xs, ys => d₁.eval (d₀.eval xs ys ::ᵥ xs) ys
  | .condSafe d₀ d₁ d₂, xs, ys =>
      bcCond (vecLast ys) (d₀.eval xs (vecInit ys))
        (d₁.eval xs (vecSnoc (vecInit ys) (bcPred (vecLast ys))))
        (d₂.eval xs (vecSnoc (vecInit ys) (bcPred (vecLast ys))))
  | .condNormal d₀ d₁ d₂, xs, ys =>
      bcCond xs.head (d₀.eval xs.tail ys)
        (d₁.eval (bcPred xs.head ::ᵥ xs.tail) ys)
        (d₂.eval (bcPred xs.head ::ᵥ xs.tail) ys)
  | .srec d₀ d₁ d₂, xs, ys => safeRecOnNotation d₀.eval d₁.eval d₂.eval xs ys

@[simp]
lemma eval_id (xs : List.Vector ℕ 0) (ys : List.Vector ℕ 1) :
    (BCDerivation.id).eval xs ys = ys.head := by rfl

@[simp]
lemma eval_wkSafe {m n : ℕ} {A : BCType} (d : BCDerivation m n A)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ (n + 1)) :
    (BCDerivation.wkSafe d).eval xs ys = d.eval xs (vecInit ys) := by rfl

@[simp]
lemma eval_wkNormal {m n : ℕ} {A : BCType} (d : BCDerivation m n A)
    (xs : List.Vector ℕ (m + 1)) (ys : List.Vector ℕ n) :
    (BCDerivation.wkNormal d).eval xs ys = d.eval xs.tail ys := by rfl

@[simp]
lemma eval_exchSafe {m n : ℕ} {A : BCType} (k : ℕ) (hk : k + 1 < n) (d : BCDerivation m n A)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.exchSafe k hk d).eval xs ys = d.eval xs (vecSwap k hk ys) := by rfl

@[simp]
lemma eval_exchNormal {m n : ℕ} {A : BCType} (k : ℕ) (hk : k + 1 < m) (d : BCDerivation m n A)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.exchNormal k hk d).eval xs ys = d.eval (vecSwap k hk xs) ys := by rfl

@[simp]
lemma eval_boxLeft {m n : ℕ} {A : BCType} (d : BCDerivation m (n + 1) A)
    (xs : List.Vector ℕ (m + 1)) (ys : List.Vector ℕ n) :
    (BCDerivation.boxLeft d).eval xs ys = d.eval xs.tail (vecSnoc ys xs.head) := by rfl

@[simp]
lemma eval_boxRight {m : ℕ} (d : BCDerivation m 0 .safe)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ 0) :
    (BCDerivation.boxRight d).eval xs ys = d.eval xs List.Vector.nil := by rfl

@[simp]
lemma eval_zero (xs : List.Vector ℕ 0) (ys : List.Vector ℕ 0) :
    (BCDerivation.zero).eval xs ys = 0 := by rfl

@[simp]
lemma eval_succ0 {m n : ℕ} {A : BCType} (d : BCDerivation m n A)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.succ0 d).eval xs ys = bcSucc false (d.eval xs ys) := by rfl

@[simp]
lemma eval_succ1 {m n : ℕ} {A : BCType} (d : BCDerivation m n A)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.succ1 d).eval xs ys = bcSucc true (d.eval xs ys) := by rfl

@[simp]
lemma eval_cutSafe {m n : ℕ} {A : BCType} (d₀ : BCDerivation m n .safe)
    (d₁ : BCDerivation m (n + 1) A) (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.cutSafe d₀ d₁).eval xs ys = d₁.eval xs (vecSnoc ys (d₀.eval xs ys)) := by rfl

@[simp]
lemma eval_cutNormal {m n : ℕ} {A : BCType} (d₀ : BCDerivation m n .normal)
    (d₁ : BCDerivation (m + 1) n A) (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.cutNormal d₀ d₁).eval xs ys = d₁.eval (d₀.eval xs ys ::ᵥ xs) ys := by rfl

@[simp]
lemma eval_condSafe {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation m (n + 1) .safe)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ (n + 1)) :
    (BCDerivation.condSafe d₀ d₁ d₂).eval xs ys =
      bcCond (vecLast ys) (d₀.eval xs (vecInit ys))
        (d₁.eval xs (vecSnoc (vecInit ys) (bcPred (vecLast ys))))
        (d₂.eval xs (vecSnoc (vecInit ys) (bcPred (vecLast ys)))) := by rfl

@[simp]
lemma eval_condNormal {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation (m + 1) n .safe)
    (xs : List.Vector ℕ (m + 1)) (ys : List.Vector ℕ n) :
    (BCDerivation.condNormal d₀ d₁ d₂).eval xs ys =
      bcCond xs.head (d₀.eval xs.tail ys)
        (d₁.eval (bcPred xs.head ::ᵥ xs.tail) ys)
        (d₂.eval (bcPred xs.head ::ᵥ xs.tail) ys) := by rfl

@[simp]
lemma eval_srec {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation (m + 1) (n + 1) .safe)
    (xs : List.Vector ℕ (m + 1)) (ys : List.Vector ℕ n) :
    (BCDerivation.srec d₀ d₁ d₂).eval xs ys =
      safeRecOnNotation d₀.eval d₁.eval d₂.eval xs ys := by rfl

/-- Zero branch of safe conditional evaluation. -/
lemma eval_condSafe_zero {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation m (n + 1) .safe) (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.condSafe d₀ d₁ d₂).eval xs (vecSnoc ys 0) = d₀.eval xs ys := by
  simp

/-- Positive even branch of safe conditional evaluation. -/
lemma eval_condSafe_two_mul {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation m (n + 1) .safe) (xs : List.Vector ℕ m) (ys : List.Vector ℕ n)
    {x : ℕ} (hx : x ≠ 0) :
    (BCDerivation.condSafe d₀ d₁ d₂).eval xs (vecSnoc ys (2 * x)) =
      d₁.eval xs (vecSnoc ys x) := by
  have hp : bcPred (2 * x) = x := by rw [← bcSucc_false, bcPred_bcSucc]
  simp [bcCond_two_mul hx, hp]

/-- Odd branch of safe conditional evaluation. -/
lemma eval_condSafe_two_mul_add_one {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation m (n + 1) .safe) (xs : List.Vector ℕ m) (ys : List.Vector ℕ n)
    (x : ℕ) :
    (BCDerivation.condSafe d₀ d₁ d₂).eval xs (vecSnoc ys (2 * x + 1)) =
      d₂.eval xs (vecSnoc ys x) := by
  have hp : bcPred (2 * x + 1) = x := by rw [← bcSucc_true, bcPred_bcSucc]
  simp [hp]

/-- Zero branch of normal conditional evaluation. -/
lemma eval_condNormal_zero {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation (m + 1) n .safe) (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.condNormal d₀ d₁ d₂).eval (0 ::ᵥ xs) ys = d₀.eval xs ys := by
  simp

/-- Positive even branch of normal conditional evaluation. -/
lemma eval_condNormal_two_mul {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation (m + 1) n .safe) {x : ℕ} (hx : x ≠ 0)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.condNormal d₀ d₁ d₂).eval ((2 * x) ::ᵥ xs) ys =
      d₁.eval (x ::ᵥ xs) ys := by
  have hp : bcPred (2 * x) = x := by rw [← bcSucc_false, bcPred_bcSucc]
  simp [bcCond_two_mul hx, hp]

/-- Odd branch of normal conditional evaluation. -/
lemma eval_condNormal_two_mul_add_one {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation (m + 1) n .safe) (x : ℕ)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.condNormal d₀ d₁ d₂).eval ((2 * x + 1) ::ᵥ xs) ys =
      d₂.eval (x ::ᵥ xs) ys := by
  have hp : bcPred (2 * x + 1) = x := by rw [← bcSucc_true, bcPred_bcSucc]
  simp [hp]

/-- Base case of safe recursion evaluation. -/
lemma eval_srec_zero {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation (m + 1) (n + 1) .safe)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.srec d₀ d₁ d₂).eval (0 ::ᵥ xs) ys = d₀.eval xs ys := by
  simp

/-- Positive even recursion step of safe recursion evaluation. -/
lemma eval_srec_two_mul {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation (m + 1) (n + 1) .safe) {x : ℕ} (hx : x ≠ 0)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.srec d₀ d₁ d₂).eval ((2 * x) ::ᵥ xs) ys =
      d₁.eval (x ::ᵥ xs) (vecSnoc ys ((BCDerivation.srec d₀ d₁ d₂).eval (x ::ᵥ xs) ys)) := by
  simp [safeRecOnNotation_two_mul _ _ _ hx]

/-- Odd recursion step of safe recursion evaluation. -/
lemma eval_srec_two_mul_add_one {m n : ℕ} (d₀ : BCDerivation m n .safe)
    (d₁ d₂ : BCDerivation (m + 1) (n + 1) .safe) (x : ℕ)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (BCDerivation.srec d₀ d₁ d₂).eval ((2 * x + 1) ::ᵥ xs) ys =
      d₂.eval (x ::ᵥ xs) (vecSnoc ys ((BCDerivation.srec d₀ d₁ d₂).eval (x ::ᵥ xs) ys)) := by
  simp

/-! ### Section 4: Modal-Succedent Safe-Argument Elimination -/

/-- Every derivation of `□N^m, N^n ⇒ □N` admits a semantically equivalent derivation of
`□N^m ⇒ □N` of no larger size, and of strictly smaller size whenever `n > 0`. -/
theorem elimSafeOfModal {m n : ℕ} (d : BCDerivation m n .normal) :
    ∃ d' : BCDerivation m 0 .normal,
      d'.size ≤ d.size ∧ (0 < n → d'.size < d.size) ∧
      ∀ (xs : List.Vector ℕ m) (ys : List.Vector ℕ n),
        d.eval xs ys = d'.eval xs List.Vector.nil := by
  match d with
  | .wkSafe d₀ =>
    obtain ⟨d', hle, _, hev⟩ := elimSafeOfModal d₀
    refine ⟨d', by simp; omega, fun _ ↦ by simp; omega, fun xs ys ↦ ?_⟩
    simp [hev]
  | .wkNormal d₀ =>
    obtain ⟨d₀', hle, hlt, hev⟩ := elimSafeOfModal d₀
    refine ⟨.wkNormal d₀', by simp; omega, fun hn ↦ by have := hlt hn; simp; omega,
      fun xs ys ↦ ?_⟩
    simp [hev]
  | .exchSafe k hk d₀ =>
    obtain ⟨d', hle, _, hev⟩ := elimSafeOfModal d₀
    refine ⟨d', by simp; omega, fun _ ↦ by simp; omega, fun xs ys ↦ ?_⟩
    simp [hev]
  | .exchNormal k hk d₀ =>
    obtain ⟨d₀', hle, hlt, hev⟩ := elimSafeOfModal d₀
    refine ⟨.exchNormal k hk d₀', by simp; omega, fun hn ↦ by have := hlt hn; simp; omega,
      fun xs ys ↦ ?_⟩
    simp [hev]
  | .boxLeft d₀ =>
    obtain ⟨d₀', _, hlt, hev⟩ := elimSafeOfModal d₀
    have hlt' : d₀'.size < d₀.size := hlt (Nat.succ_pos _)
    refine ⟨.wkNormal d₀', by simp; omega, fun _ ↦ by simp; omega, fun xs ys ↦ ?_⟩
    simp [hev]
  | .boxRight d₀ =>
    refine ⟨.boxRight d₀, le_rfl, fun hn ↦ absurd hn (Nat.not_lt_zero _), fun xs ys ↦ ?_⟩
    simp
  | .succ0 d₀ =>
    obtain ⟨d₀', hle, hlt, hev⟩ := elimSafeOfModal d₀
    refine ⟨.succ0 d₀', by simp; omega, fun hn ↦ by have := hlt hn; simp; omega,
      fun xs ys ↦ ?_⟩
    simp [hev]
  | .succ1 d₀ =>
    obtain ⟨d₀', hle, hlt, hev⟩ := elimSafeOfModal d₀
    refine ⟨.succ1 d₀', by simp; omega, fun hn ↦ by have := hlt hn; simp; omega,
      fun xs ys ↦ ?_⟩
    simp [hev]
  | .cutSafe d₀ d₁ =>
    obtain ⟨d₁', _, hlt, hev⟩ := elimSafeOfModal d₁
    have hlt' : d₁'.size < d₁.size := hlt (Nat.succ_pos _)
    refine ⟨d₁', by simp; omega, fun _ ↦ by simp; omega, fun xs ys ↦ ?_⟩
    simp [hev]
  | .cutNormal d₀ d₁ =>
    obtain ⟨d₀', hle₀, hlt₀, hev₀⟩ := elimSafeOfModal d₀
    obtain ⟨d₁', hle₁, hlt₁, hev₁⟩ := elimSafeOfModal d₁
    refine ⟨.cutNormal d₀' d₁', by simp; omega,
      fun hn ↦ by have := hlt₀ hn; have := hlt₁ hn; simp; omega, fun xs ys ↦ ?_⟩
    simp [hev₀, hev₁]

/-! ### Section 5: Soundness of Sequent Derivations in `BellantoniCook` -/

private lemma bellantoniCook_vecLast {m n : ℕ} :
    BellantoniCook (fun (_ : List.Vector ℕ m) (ys : List.Vector ℕ (n + 1)) ↦ vecLast ys) :=
  (BellantoniCook.projSafe (m := m) (n := n + 1) (Fin.last n)).of_eq fun _ _ ↦ by
    rw [vecLast_def]

private lemma bellantoniCook_head {m n : ℕ} :
    BellantoniCook (fun (xs : List.Vector ℕ (m + 1)) (_ : List.Vector ℕ n) ↦ xs.head) :=
  (BellantoniCook.projNormal (m := m + 1) (n := n) 0).of_eq fun xs _ ↦ by
    simp [List.Vector.get_zero]

private lemma bellantoniCook_condSafe_branch {m n : ℕ}
    {f : List.Vector ℕ m → List.Vector ℕ (n + 1) → ℕ} (hf : BellantoniCook f) :
    BellantoniCook (fun xs (ys : List.Vector ℕ (n + 1)) ↦
      f xs (vecSnoc (vecInit ys) (bcPred (vecLast ys)))) := by
  let ts : Fin (n + 1) → List.Vector ℕ m → List.Vector ℕ (n + 1) → ℕ :=
    Fin.lastCases (fun _ ys ↦ bcPred (vecLast ys)) (fun j _ ys ↦ ys.get j.castSucc)
  have hts : ∀ j, BellantoniCook (ts j) := Fin.lastCases
    (by simpa [ts] using (bellantoniCook_vecLast (m := m) (n := n)).comp_bcPred)
    (fun i ↦ by simpa [ts] using (BellantoniCook.projSafe (m := m) (n := n + 1) i.castSucc))
  refine (BellantoniCook.comp hf
    (gs := fun i xs _ ↦ xs.get i) (fun i ↦ BellantoniCook.projNormal i) hts).of_eq fun xs ys ↦ ?_
  have h1 : List.Vector.ofFn (fun i : Fin m ↦ xs.get i) = xs := List.Vector.ofFn_get xs
  have h2 : List.Vector.ofFn (fun j ↦ ts j xs ys) =
      vecSnoc (vecInit ys) (bcPred (vecLast ys)) := by
    ext j
    refine Fin.lastCases ?_ ?_ j <;> simp [ts]
  rw [h1, h2]

private lemma bellantoniCook_condNormal_branch {m n : ℕ}
    {f : List.Vector ℕ (m + 1) → List.Vector ℕ n → ℕ} (hf : BellantoniCook f) :
    BellantoniCook (fun (xs : List.Vector ℕ (m + 1)) ys ↦
      f (bcPred xs.head ::ᵥ xs.tail) ys) := by
  let gs : Fin (m + 1) → List.Vector ℕ (m + 1) → List.Vector ℕ 0 → ℕ :=
    Fin.cases (fun xs _ ↦ bcPred xs.head) (fun i xs _ ↦ xs.get i.succ)
  have hgs : ∀ i, BellantoniCook (gs i) := Fin.cases
    (by simpa [gs] using (bellantoniCook_head (m := m) (n := 0)).comp_bcPred)
    (fun j ↦ by simpa [gs] using (BellantoniCook.projNormal (m := m + 1) (n := 0) j.succ))
  refine (BellantoniCook.comp hf hgs
    (ts := fun j _ ys ↦ ys.get j) (fun j ↦ BellantoniCook.projSafe j)).of_eq fun xs ys ↦ ?_
  have h1 : List.Vector.ofFn (fun i ↦ gs i xs List.Vector.nil) =
      bcPred xs.head ::ᵥ xs.tail := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [gs]
  rw [h1, List.Vector.ofFn_get ys]

/-- Every sequent derivation evaluates to a function in `Computability.BellantoniCook`. -/
theorem bellantoniCook_eval {m n : ℕ} {A : BCType} (d : BCDerivation m n A) :
    BellantoniCook d.eval := by
  induction d with
  | id =>
    exact (BellantoniCook.projSafe (m := 0) (n := 1) 0).of_eq fun _ ys ↦ by
      simp [List.Vector.get_zero]
  | wkSafe _ ih => exact ih.weakenSafe
  | wkNormal _ ih => exact ih.weakenNormal
  | exchSafe k hk _ ih => exact ih.swapSafe k hk
  | exchNormal k hk _ ih => exact ih.swapNormal k hk
  | boxLeft _ ih => exact ih.boxLeft
  | boxRight _ ih =>
    exact ih.of_eq fun xs ys ↦ by simp [List.Vector.eq_nil ys]
  | zero => exact BellantoniCook.zero
  | succ0 _ ih => exact ih.comp_bcSucc false
  | succ1 _ ih => exact ih.comp_bcSucc true
  | cutSafe _ _ ih₀ ih₁ => exact ih₁.compSafe ih₀
  | @cutNormal m n _ d₀ d₁ ih₀ ih₁ =>
    -- Contract `d₀` via `elimSafeOfModal` so its denotation ignores safe inputs.
    obtain ⟨d₀', _, _, hev⟩ := d₀.elimSafeOfModal
    have hg : BellantoniCook (fun (xs : List.Vector ℕ m) (_ : List.Vector ℕ 0) ↦
        d₀.eval xs (List.Vector.replicate n 0)) := by
      refine (BellantoniCook.comp ih₀
        (gs := fun i xs _ ↦ xs.get i) (fun i ↦ BellantoniCook.projNormal i)
        (ts := fun _ _ _ ↦ 0) (fun _ ↦ BellantoniCook.constZero m 0)).of_eq fun xs _ ↦ ?_
      have h2 : List.Vector.ofFn (fun _ : Fin n ↦ (0 : ℕ)) = List.Vector.replicate n 0 := by
        ext j; simp
      rw [List.Vector.ofFn_get xs, h2]
    refine (ih₁.compNormalHead hg).of_eq fun xs ys ↦ ?_
    have hconst : d₀.eval xs (List.Vector.replicate n 0) = d₀.eval xs ys := by
      rw [hev xs (List.Vector.replicate n 0), hev xs ys]
    simp [hconst]
  | condSafe _ _ _ ih₀ ih₁ ih₂ =>
    exact BellantoniCook.comp_bcCond bellantoniCook_vecLast ih₀.weakenSafe
      (bellantoniCook_condSafe_branch ih₁) (bellantoniCook_condSafe_branch ih₂)
  | condNormal _ _ _ ih₀ ih₁ ih₂ =>
    exact BellantoniCook.comp_bcCond bellantoniCook_head ih₀.weakenNormal
      (bellantoniCook_condNormal_branch ih₁) (bellantoniCook_condNormal_branch ih₂)
  | srec _ _ _ ih₀ ih₁ ih₂ =>
    exact BellantoniCook.srec ih₀ ih₁ ih₂

/-! ### Section 6: Completeness of Sequent Derivations for `BellantoniCook` -/

private def vecBubbleRight {α : Type*} {n : ℕ} :
    (k r : ℕ) → k + r < n → List.Vector α n → List.Vector α n
  | _, 0, _, v => v
  | k, r + 1, h, v =>
      vecBubbleRight (k + 1) r (by omega) (vecSwap k (by omega) v)

private lemma vecBubbleRight_get {α : Type*} {n : ℕ} :
    ∀ (k r : ℕ) (h : k + r < n) (v : List.Vector α n) (i : Fin n),
      (vecBubbleRight k r h v).get i =
        if h1 : i.1 < k then v.get i
        else if h2 : i.1 < k + r then v.get ⟨i.1 + 1, by omega⟩
        else if i.1 = k + r then v.get ⟨k, by omega⟩
        else v.get i
  | k, 0, h, v, i => by
    simp only [vecBubbleRight]
    split_ifs with h1 h2 h3
    · rfl
    · omega
    · congr 1; exact Fin.ext (by omega)
    · rfl
  | k, r + 1, h, v, i => by
    rw [vecBubbleRight, vecBubbleRight_get (k + 1) r (by omega) (vecSwap k (by omega) v) i]
    simp only [vecSwap_get]
    split_ifs <;> first | omega | rfl | (congr 1; exact Fin.ext (by dsimp; omega))

private def vecBubbleLeft {α : Type*} {n : ℕ} :
    (k r : ℕ) → k + r < n → List.Vector α n → List.Vector α n
  | _, 0, _, v => v
  | k, r + 1, h, v =>
      vecBubbleLeft k r (by omega) (vecSwap (k + r) (by omega) v)

private lemma vecBubbleLeft_get {α : Type*} {n : ℕ} :
    ∀ (k r : ℕ) (h : k + r < n) (v : List.Vector α n) (i : Fin n),
      (vecBubbleLeft k r h v).get i =
        if i.1 < k then v.get i
        else if i.1 = k then v.get ⟨k + r, h⟩
        else if i.1 ≤ k + r then v.get ⟨i.1 - 1, by omega⟩
        else v.get i
  | k, 0, h, v, i => by
    simp only [vecBubbleLeft]
    split_ifs with h1 h2 h3
    · rfl
    · congr 1; exact Fin.ext (by omega)
    · omega
    · rfl
  | k, r + 1, h, v, i => by
    rw [vecBubbleLeft, vecBubbleLeft_get k r (by omega) (vecSwap (k + r) (by omega) v) i]
    simp only [vecSwap_get]
    split_ifs <;> first | omega | rfl | (congr 1; exact Fin.ext (by dsimp; omega))

private def bubbleSafeRight {m n : ℕ} {A : BCType} :
    (k r : ℕ) → k + r < n → BCDerivation m n A → BCDerivation m n A
  | _, 0, _, d => d
  | k, r + 1, h, d => .exchSafe k (by omega) (bubbleSafeRight (k + 1) r (by omega) d)

private lemma eval_bubbleSafeRight {m n : ℕ} {A : BCType} :
    ∀ (k r : ℕ) (h : k + r < n) (d : BCDerivation m n A)
      (xs : List.Vector ℕ m) (ys : List.Vector ℕ n),
      (bubbleSafeRight k r h d).eval xs ys = d.eval xs (vecBubbleRight k r h ys)
  | _, 0, _, _, _, _ => rfl
  | k, r + 1, h, d, xs, ys => by
    rw [bubbleSafeRight, eval_exchSafe, eval_bubbleSafeRight, vecBubbleRight]

private def bubbleNormalLeft {m n : ℕ} {A : BCType} :
    (k r : ℕ) → k + r < m → BCDerivation m n A → BCDerivation m n A
  | _, 0, _, d => d
  | k, r + 1, h, d => .exchNormal (k + r) (by omega) (bubbleNormalLeft k r (by omega) d)

private lemma eval_bubbleNormalLeft {m n : ℕ} {A : BCType} :
    ∀ (k r : ℕ) (h : k + r < m) (d : BCDerivation m n A)
      (xs : List.Vector ℕ m) (ys : List.Vector ℕ n),
      (bubbleNormalLeft k r h d).eval xs ys = d.eval (vecBubbleLeft k r h xs) ys
  | _, 0, _, _, _, _ => rfl
  | k, r + 1, h, d, xs, ys => by
    rw [bubbleNormalLeft, eval_exchNormal, eval_bubbleNormalLeft, vecBubbleLeft]

private def wkSafeHead {m n : ℕ} {A : BCType} (d : BCDerivation m n A) :
    BCDerivation m (n + 1) A :=
  bubbleSafeRight 0 n (by omega) (.wkSafe d)

private lemma eval_wkSafeHead {m n : ℕ} {A : BCType} (d : BCDerivation m n A)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ (n + 1)) :
    (wkSafeHead d).eval xs ys = d.eval xs ys.tail := by
  rw [wkSafeHead, eval_bubbleSafeRight, eval_wkSafe]
  congr 1
  ext i
  simp only [vecInit_get, vecBubbleRight_get, Fin.val_castSucc, Nat.not_lt_zero,
    ↓reduceDIte, zero_add, i.isLt, List.Vector.get_tail]

private def wkNormalLast {m n : ℕ} {A : BCType} (d : BCDerivation m n A) :
    BCDerivation (m + 1) n A :=
  bubbleNormalLeft 0 m (by omega) (.wkNormal d)

private lemma eval_wkNormalLast {m n : ℕ} {A : BCType} (d : BCDerivation m n A)
    (xs : List.Vector ℕ (m + 1)) (ys : List.Vector ℕ n) :
    (wkNormalLast d).eval xs ys = d.eval (vecInit xs) ys := by
  rw [wkNormalLast, eval_bubbleNormalLeft, eval_wkNormal]
  congr 1
  ext i
  have h1 : ¬ (i.1 + 1 < 0) := by omega
  have h2 : i.1 + 1 ≠ 0 := by omega
  have h3 : i.1 + 1 ≤ 0 + m := by omega
  simp only [List.Vector.get_tail, vecBubbleLeft_get, h1, h2, h3,
    ↓reduceIte, Nat.add_sub_cancel, vecInit_get]
  rfl

private def wkNormalZero {n : ℕ} {A : BCType} :
    ∀ (m : ℕ), BCDerivation 0 n A → BCDerivation m n A
  | 0, d => d
  | m + 1, d => .wkNormal (wkNormalZero m d)

private lemma eval_wkNormalZero {n : ℕ} {A : BCType} :
    ∀ (m : ℕ) (d : BCDerivation 0 n A) (xs : List.Vector ℕ m) (ys : List.Vector ℕ n),
      (wkNormalZero m d).eval xs ys = d.eval List.Vector.nil ys
  | 0, d, xs, ys => by simp [wkNormalZero, List.Vector.eq_nil xs]
  | m + 1, d, xs, ys => by simp [wkNormalZero, eval_wkNormalZero m]

private def wkSafeZero {m : ℕ} {A : BCType} :
    ∀ (n : ℕ), BCDerivation m 0 A → BCDerivation m n A
  | 0, d => d
  | n + 1, d => .wkSafe (wkSafeZero n d)

private lemma eval_wkSafeZero {m : ℕ} {A : BCType} :
    ∀ (n : ℕ) (d : BCDerivation m 0 A) (xs : List.Vector ℕ m) (ys : List.Vector ℕ n),
      (wkSafeZero n d).eval xs ys = d.eval xs List.Vector.nil
  | 0, d, xs, ys => by simp [wkSafeZero, List.Vector.eq_nil ys]
  | n + 1, d, xs, ys => by simp [wkSafeZero, eval_wkSafeZero n]

private def projSafe0 : ∀ {n : ℕ}, Fin n → BCDerivation 0 n .safe
  | 0, j => j.elim0
  | 1, _ => .id
  | n + 2, j =>
      Fin.cases (.wkSafe (projSafe0 (n := n + 1) 0)) (fun i ↦ wkSafeHead (projSafe0 i)) j

private lemma eval_projSafe0 :
    ∀ {n : ℕ} (j : Fin n) (xs : List.Vector ℕ 0) (ys : List.Vector ℕ n),
      (projSafe0 j).eval xs ys = ys.get j
  | 0, j, _, _ => j.elim0
  | 1, j, xs, ys => by
    have hj : j = 0 := Fin.ext (by omega)
    subst hj
    simp [projSafe0, List.Vector.get_zero]
  | n + 2, j, xs, ys => by
    refine Fin.cases ?_ ?_ j
    · simp only [projSafe0, Fin.cases_zero, eval_wkSafe, eval_projSafe0, vecInit_get]
      rfl
    · intro i
      simp [projSafe0, eval_wkSafeHead, eval_projSafe0]

private def projNormal0 : ∀ {m : ℕ}, Fin m → BCDerivation m 0 .safe
  | 0, j => j.elim0
  | m + 1, j =>
      Fin.cases (.boxLeft (wkNormalZero m .id)) (fun i ↦ .wkNormal (projNormal0 i)) j

private lemma eval_projNormal0 :
    ∀ {m : ℕ} (j : Fin m) (xs : List.Vector ℕ m) (ys : List.Vector ℕ 0),
      (projNormal0 j).eval xs ys = xs.get j
  | 0, j, _, _ => j.elim0
  | m + 1, j, xs, ys => by
    refine Fin.cases ?_ ?_ j
    · simp only [projNormal0, Fin.cases_zero, eval_boxLeft, eval_wkNormalZero, eval_id,
        List.Vector.get_zero]
      rw [← List.Vector.get_zero]
      exact vecSnoc_get_last ys xs.head
    · intro i
      simp [projNormal0, eval_projNormal0]

private def predDeriv : BCDerivation 0 1 .safe :=
  .condSafe .zero .id .id

private lemma eval_predDeriv (xs : List.Vector ℕ 0) (ys : List.Vector ℕ 1) :
    predDeriv.eval xs ys = bcPred ys.head := by
  have hlast : vecLast ys = ys.head := by
    rw [vecLast_def, ← List.Vector.get_zero]
    rfl
  have hsnoc : (vecSnoc (vecInit ys) (bcPred ys.head)).head = bcPred ys.head := by
    rw [← List.Vector.get_zero]
    exact vecSnoc_get_last (vecInit ys) (bcPred ys.head)
  simp only [predDeriv, eval_condSafe, eval_zero, eval_id, hlast, hsnoc, bcCond_def]
  split_ifs with h
  · simp [h]
  · rfl
  · rfl

private def condDeriv : BCDerivation 0 4 .safe :=
  bubbleSafeRight 0 3 (by omega) (.condSafe (projSafe0 0) (projSafe0 1) (projSafe0 2))

private lemma eval_condDeriv (xs : List.Vector ℕ 0) (ys : List.Vector ℕ 4) :
    condDeriv.eval xs ys = bcCond (ys.get 0) (ys.get 1) (ys.get 2) (ys.get 3) := by
  rw [condDeriv, eval_bubbleSafeRight, eval_condSafe, eval_projSafe0, eval_projSafe0,
    eval_projSafe0]
  have hlast : vecLast (vecBubbleRight 0 3 (by omega) ys) = ys.get 0 := by
    rw [vecLast_def, vecBubbleRight_get]
    simp
  have h0 : (vecInit (vecBubbleRight 0 3 (by omega) ys)).get 0 = ys.get 1 := by
    rw [vecInit_get, vecBubbleRight_get]
    simp
  have h1 : (vecSnoc (vecInit (vecBubbleRight 0 3 (by omega) ys))
      (bcPred (vecLast (vecBubbleRight 0 3 (by omega) ys)))).get 1 = ys.get 2 := by
    have h1' : (1 : Fin 4) = (1 : Fin 3).castSucc := rfl
    rw [h1', vecSnoc_get_castSucc, vecInit_get, vecBubbleRight_get]
    simp
  have h2 : (vecSnoc (vecInit (vecBubbleRight 0 3 (by omega) ys))
      (bcPred (vecLast (vecBubbleRight 0 3 (by omega) ys)))).get 2 = ys.get 3 := by
    have h2' : (2 : Fin 4) = (2 : Fin 3).castSucc := rfl
    rw [h2', vecSnoc_get_castSucc, vecInit_get, vecBubbleRight_get]
    simp
  rw [h1, h2, hlast, h0]

private def vecTake {α : Type*} {n : ℕ} (k : ℕ) (hk : k ≤ n) (v : List.Vector α n) :
    List.Vector α k :=
  List.Vector.ofFn fun i : Fin k ↦ v.get ⟨i.1, by omega⟩

private def wkNormalFrontIter {m n : ℕ} {A : BCType} :
    ∀ (k : ℕ), BCDerivation m n A → BCDerivation (m + k) n A
  | 0, d => d
  | k + 1, d => .wkNormal (wkNormalFrontIter k d)

private lemma eval_wkNormalFrontIter {m n : ℕ} {A : BCType} :
    ∀ (k : ℕ) (d : BCDerivation m n A) (xs : List.Vector ℕ (m + k)) (ys : List.Vector ℕ n),
      (wkNormalFrontIter k d).eval xs ys =
        d.eval (List.Vector.ofFn fun i : Fin m ↦ xs.get ⟨k + i.1, by omega⟩) ys
  | 0, d, xs, ys => by
    simp only [wkNormalFrontIter]
    congr 1; ext i; simp
  | k + 1, d, xs, ys => by
    rw [wkNormalFrontIter, eval_wkNormal, eval_wkNormalFrontIter k]
    congr 1; ext i
    simp only [List.Vector.get_ofFn, List.Vector.get_tail]
    congr 1; exact Fin.ext (by dsimp; omega)

private def wkNormalLastIter {m n : ℕ} {A : BCType} :
    ∀ (k : ℕ), BCDerivation m n A → BCDerivation (m + k) n A
  | 0, d => d
  | k + 1, d => wkNormalLast (wkNormalLastIter k d)

private lemma eval_wkNormalLastIter {m n : ℕ} {A : BCType} :
    ∀ (k : ℕ) (d : BCDerivation m n A) (xs : List.Vector ℕ (m + k)) (ys : List.Vector ℕ n),
      (wkNormalLastIter k d).eval xs ys =
        d.eval (vecTake m (by omega) xs) ys
  | 0, d, xs, ys => by
    simp only [wkNormalLastIter]
    congr 1; ext i; simp [vecTake]
  | k + 1, d, xs, ys => by
    rw [wkNormalLastIter, eval_wkNormalLast, eval_wkNormalLastIter k]
    congr 1; ext i
    simp [vecTake]

private def wkSafeBackIter {m n : ℕ} {A : BCType} :
    ∀ (k : ℕ), BCDerivation m n A → BCDerivation m (n + k) A
  | 0, d => d
  | k + 1, d => .wkSafe (wkSafeBackIter k d)

private lemma eval_wkSafeBackIter {m n : ℕ} {A : BCType} :
    ∀ (k : ℕ) (d : BCDerivation m n A) (xs : List.Vector ℕ m) (ys : List.Vector ℕ (n + k)),
      (wkSafeBackIter k d).eval xs ys =
        d.eval xs (vecTake n (by omega) ys)
  | 0, d, xs, ys => by
    simp only [wkSafeBackIter]
    congr 1; ext i; simp [vecTake]
  | k + 1, d, xs, ys => by
    rw [wkSafeBackIter, eval_wkSafe, eval_wkSafeBackIter k]
    congr 1; ext i
    simp [vecTake]

private def wkSafeFrontIter {m n : ℕ} {A : BCType} :
    ∀ (k : ℕ), BCDerivation m n A → BCDerivation m (n + k) A
  | 0, d => d
  | k + 1, d => wkSafeHead (wkSafeFrontIter k d)

private lemma eval_wkSafeFrontIter {m n : ℕ} {A : BCType} :
    ∀ (k : ℕ) (d : BCDerivation m n A) (xs : List.Vector ℕ m) (ys : List.Vector ℕ (n + k)),
      (wkSafeFrontIter k d).eval xs ys =
        d.eval xs (List.Vector.ofFn fun j : Fin n ↦ ys.get ⟨k + j.1, by omega⟩)
  | 0, d, xs, ys => by
    simp only [wkSafeFrontIter]
    congr 1; ext j; simp
  | k + 1, d, xs, ys => by
    rw [wkSafeFrontIter, eval_wkSafeHead, eval_wkSafeFrontIter k]
    congr 1; ext j
    simp only [List.Vector.get_ofFn, List.Vector.get_tail]
    congr 1; exact Fin.ext (by dsimp; omega)

private def castDeriv {m m' n n' : ℕ} {A : BCType} (hm : m = m') (hn : n = n')
    (d : BCDerivation m n A) : BCDerivation m' n' A :=
  hm ▸ hn ▸ d

private lemma eval_castDeriv {m m' n n' : ℕ} {A : BCType} (hm : m = m') (hn : n = n')
    (d : BCDerivation m n A) (xs : List.Vector ℕ m') (ys : List.Vector ℕ n') :
    (castDeriv hm hn d).eval xs ys = d.eval (hm.symm ▸ xs) (hn.symm ▸ ys) := by
  subst hm; subst hn; rfl

private def vecConcat {α : Type*} {r m : ℕ} (u : List.Vector α r) (xs : List.Vector α m) :
    List.Vector α (m + r) :=
  List.Vector.ofFn fun i : Fin (m + r) ↦
    if h : i.1 < r then u.get ⟨i.1, h⟩ else xs.get ⟨i.1 - r, by omega⟩

private def vecJoin {α : Type*} {n s : ℕ} (ys : List.Vector α n) (v : List.Vector α s) :
    List.Vector α (n + s) :=
  List.Vector.ofFn fun i : Fin (n + s) ↦
    if h : i.1 < n then ys.get ⟨i.1, h⟩ else v.get ⟨i.1 - n, by omega⟩

private def cutNormals {m q : ℕ} :
    ∀ {r : ℕ}, (Fin r → BCDerivation m 0 .safe) →
      BCDerivation (m + r) q .safe → BCDerivation m q .safe
  | 0, _, d => d
  | r + 1, gs, d =>
      cutNormals (fun i ↦ gs i.succ)
        (.cutNormal (wkNormalFrontIter r (wkSafeZero q (.boxRight (gs 0)))) d)

private lemma eval_cutNormals {m q : ℕ} :
    ∀ {r : ℕ} (gs : Fin r → BCDerivation m 0 .safe) (d : BCDerivation (m + r) q .safe)
      (xs : List.Vector ℕ m) (ys : List.Vector ℕ q),
      (cutNormals gs d).eval xs ys =
        d.eval (vecConcat (List.Vector.ofFn fun i ↦ (gs i).eval xs List.Vector.nil) xs) ys
  | 0, gs, d, xs, ys => by
    simp only [cutNormals]
    congr 1; ext i; simp [vecConcat]
  | r + 1, gs, d, xs, ys => by
    rw [cutNormals, eval_cutNormals, eval_cutNormal, eval_wkNormalFrontIter, eval_wkSafeZero,
      eval_boxRight]
    have hdrop : (List.Vector.ofFn fun i : Fin m ↦
        (vecConcat (List.Vector.ofFn fun j : Fin r ↦ (gs j.succ).eval xs List.Vector.nil) xs).get
          ⟨r + i.1, by omega⟩) = xs := by
      ext i
      simp only [List.Vector.get_ofFn, vecConcat]
      have hlt : ¬ (r + i.1 < r) := by omega
      simp [hlt]
    rw [hdrop]
    congr 1
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [vecConcat]
    · intro j
      simp only [List.Vector.get_cons_succ, vecConcat, List.Vector.get_ofFn, Fin.val_succ]
      by_cases hj : j.1 < r
      · have hj' : j.1 + 1 < r + 1 := by omega
        simp [hj, hj']
      · have hj' : ¬ (j.1 + 1 < r + 1) := by omega
        simp [hj, hj']

private def cutSafes {m n : ℕ} :
    ∀ {s : ℕ}, (Fin s → BCDerivation m n .safe) →
      BCDerivation m (n + s) .safe → BCDerivation m n .safe
  | 0, _, d => d
  | s + 1, ts, d =>
      cutSafes (fun j ↦ ts j.castSucc) (.cutSafe (wkSafeBackIter s (ts (Fin.last s))) d)

private lemma eval_cutSafes {m n : ℕ} :
    ∀ {s : ℕ} (ts : Fin s → BCDerivation m n .safe) (d : BCDerivation m (n + s) .safe)
      (xs : List.Vector ℕ m) (ys : List.Vector ℕ n),
      (cutSafes ts d).eval xs ys =
        d.eval xs (vecJoin ys (List.Vector.ofFn fun j ↦ (ts j).eval xs ys))
  | 0, ts, d, xs, ys => by
    simp only [cutSafes]
    congr 1; ext j; simp [vecJoin]
  | s + 1, ts, d, xs, ys => by
    rw [cutSafes, eval_cutSafes, eval_cutSafe, eval_wkSafeBackIter]
    have htake : vecTake n (by omega)
        (vecJoin ys (List.Vector.ofFn fun j : Fin s ↦ (ts j.castSucc).eval xs ys)) = ys := by
      ext j
      simp [vecTake, vecJoin]
    rw [htake]
    congr 1
    ext j
    refine Fin.lastCases ?_ ?_ j
    · simp only [vecSnoc_get_last, vecJoin, List.Vector.get_ofFn, Fin.val_last]
      have hlt : ¬ (n + s < n) := by omega
      simp only [hlt, ↓reduceDIte, Nat.add_sub_cancel_left]
      rfl
    · intro k
      simp only [vecSnoc_get_castSucc, vecJoin, List.Vector.get_ofFn, Fin.val_castSucc]
      by_cases hk : k.1 < n
      · simp [hk]
      · simp only [hk, ↓reduceDIte]
        rfl

private def compDeriv {r s m n : ℕ} (h : BCDerivation r s .safe)
    (gs : Fin r → BCDerivation m 0 .safe) (ts : Fin s → BCDerivation m n .safe) :
    BCDerivation m n .safe :=
  cutSafes ts (cutNormals gs
    (castDeriv (Nat.add_comm r m) (Nat.add_comm s n)
      (wkSafeFrontIter n (wkNormalLastIter m h))))

private lemma eval_compDeriv {r s m n : ℕ} (h : BCDerivation r s .safe)
    (gs : Fin r → BCDerivation m 0 .safe) (ts : Fin s → BCDerivation m n .safe)
    (xs : List.Vector ℕ m) (ys : List.Vector ℕ n) :
    (compDeriv h gs ts).eval xs ys =
      h.eval (List.Vector.ofFn fun i ↦ (gs i).eval xs List.Vector.nil)
        (List.Vector.ofFn fun j ↦ (ts j).eval xs ys) := by
  rw [compDeriv, eval_cutSafes, eval_cutNormals, eval_castDeriv, eval_wkSafeFrontIter,
    eval_wkNormalLastIter]
  have hcast_get : ∀ {a b : ℕ} (hab : a = b) (v : List.Vector ℕ a) (i : Fin b),
      (hab ▸ v).get i = v.get ⟨i.1, hab ▸ i.2⟩ := by
    intro a b hab v i; subst hab; rfl
  congr 1
  · ext i
    simp only [vecTake, List.Vector.get_ofFn, hcast_get, vecConcat, i.isLt, ↓reduceDIte]
  · ext j
    simp only [List.Vector.get_ofFn, hcast_get, vecJoin]
    have hlt : ¬ (n + j.1 < n) := by omega
    simp [hlt]

end BCDerivation

/-- Every function in `Computability.BellantoniCook` is realized by a safe-conclusion derivation
in `Computability.BCDerivation`. -/
theorem BellantoniCook.exists_bcDerivation_safe {m n : ℕ}
    {f : List.Vector ℕ m → List.Vector ℕ n → ℕ} (hf : BellantoniCook f) :
    ∃ d : BCDerivation m n .safe, d.eval = f := by
  induction hf with
  | zero => exact ⟨.zero, rfl⟩
  | @projNormal m n j =>
    refine ⟨BCDerivation.wkSafeZero n (BCDerivation.projNormal0 j), ?_⟩
    funext xs ys
    rw [BCDerivation.eval_wkSafeZero, BCDerivation.eval_projNormal0]
  | @projSafe m n j =>
    refine ⟨BCDerivation.wkNormalZero m (BCDerivation.projSafe0 j), ?_⟩
    funext xs ys
    rw [BCDerivation.eval_wkNormalZero, BCDerivation.eval_projSafe0]
  | succ b =>
    cases b
    · exact ⟨.succ0 .id, rfl⟩
    · exact ⟨.succ1 .id, rfl⟩
  | pred =>
    refine ⟨BCDerivation.predDeriv, ?_⟩
    funext xs ys
    exact BCDerivation.eval_predDeriv xs ys
  | cond =>
    refine ⟨BCDerivation.condDeriv, ?_⟩
    funext xs ys
    exact BCDerivation.eval_condDeriv xs ys
  | comp _ _ _ ihh ihgs ihts =>
    -- Build derivations for the outer `h` and all argument tuples, then wire via `compDeriv`.
    obtain ⟨dh, rfl⟩ := ihh
    choose dgs hdgs using ihgs
    choose dts hdts using ihts
    refine ⟨BCDerivation.compDeriv dh dgs dts, ?_⟩
    funext xs ys
    rw [BCDerivation.eval_compDeriv]
    simp [hdgs, hdts]
  | srec _ _ _ ihg ihh₀ ihh₁ =>
    obtain ⟨dg, rfl⟩ := ihg
    obtain ⟨dh₀, rfl⟩ := ihh₀
    obtain ⟨dh₁, rfl⟩ := ihh₁
    exact ⟨.srec dg dh₀ dh₁, rfl⟩

/-- A two-sorted function belongs to `Computability.BellantoniCook` if and only if it is the
denotation of some derivation in `Computability.BCDerivation`. -/
theorem bellantoniCook_iff_exists_bcDerivation {m n : ℕ}
    (f : List.Vector ℕ m → List.Vector ℕ n → ℕ) :
    BellantoniCook f ↔ ∃ (A : BCType) (d : BCDerivation m n A), d.eval = f := by
  constructor
  · intro hf
    obtain ⟨d, hd⟩ := hf.exists_bcDerivation_safe
    exact ⟨.safe, d, hd⟩
  · rintro ⟨_, d, rfl⟩
    exact d.bellantoniCook_eval

/-- A two-sorted function belongs to `Computability.BellantoniCook` if and only if it is the
denotation of a safe-conclusion derivation in `Computability.BCDerivation`. -/
theorem bellantoniCook_iff_exists_bcDerivation_safe {m n : ℕ}
    (f : List.Vector ℕ m → List.Vector ℕ n → ℕ) :
    BellantoniCook f ↔ ∃ d : BCDerivation m n .safe, d.eval = f := by
  constructor
  · exact BellantoniCook.exists_bcDerivation_safe
  · rintro ⟨d, rfl⟩
    exact d.bellantoniCook_eval

end Computability

end
