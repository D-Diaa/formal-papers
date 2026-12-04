/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Stochastic

/-!
# Stochastic Automata: Word Probabilities, Transition Matrices, and Channel Realizations

This module develops the foundational theory of stochastic automata (stochastic transducers) over
finite state sets and finite output alphabets unconditionally under standard Lean axioms:

- **Stochastic automata (`PaperLib.Computability.Automata.StochasticAutomaton`)**: quadruples
  `(S, α, Ω, p)` with a nonempty finite state set `S`, input alphabet `α`, finite output alphabet
  `Ω`, and normalized nonnegative one-step conditional transition probabilities `p(b, s' ∣ a, s)`.
- **Extended word transition probabilities (`StochasticAutomaton.wordProb`)**: recursive extension
  `\hat{p}(y, s' ∣ x, s)` to input words `x : List α` and output words `y : List Ω`, verification
  that `\hat{p}(·, · ∣ x, s)` is a discrete probability distribution on `List Ω × S`
  (`sum_wordProb_eq_one`, `hasSum_wordProb`, `tsum_wordProb_eq_one`), and the Chapman–Kolmogorov
  concatenation identity (`wordProb_append`).
- **Substochastic and stochastic transition matrices**: one-step substochastic matrices
  `stepMatrix` (`P(b ∣ a)`), word transition matrices `wordMatrix` (`P(y ∣ x)`), multiplicative
  concatenation (`wordMatrix_append`, `wordMatrix_eq_prod_zipWith`), row-stochasticity of the
  marginal input matrices `inputMatrix` and `wordInputMatrix` (`P(x) = ∑ y, P(y ∣ x)`), and the
  bijective characterization of a stochastic automaton by its substochastic matrix family
  (`equivSubstochasticMatrices`).
- **Canonical channel realizations**: the binary symmetric channel (`binarySymmetricChannel`) and
  finite-state Markov-modulated channels (`markovModulatedChannel`).

## Main definitions

- `PaperLib.Computability.Automata.StochasticAutomaton`: stochastic automaton `(S, α, Ω, p)`
  with nonempty finite state set `S`, input alphabet `α`, and finite output alphabet `Ω`.
- `PaperLib.Computability.Automata.StochasticAutomaton.instFintypeLengthSubtype`: scoped
  `Fintype` instance on fixed-length output words `{ y : List Ω // y.length = k }`.
- `PaperLib.Computability.Automata.StochasticAutomaton.wordProb`: extended conditional word
  transition probability `\hat{p}(y, s' ∣ x, s)`.
- `PaperLib.Computability.Automata.StochasticAutomaton.stepMatrix`,
  `PaperLib.Computability.Automata.StochasticAutomaton.wordMatrix`,
  `PaperLib.Computability.Automata.StochasticAutomaton.inputMatrix`,
  `PaperLib.Computability.Automata.StochasticAutomaton.wordInputMatrix`: one-step, word, and
  marginal input transition matrices in `Matrix S S ℝ`.
- `PaperLib.Computability.Automata.StochasticAutomaton.equivSubstochasticMatrices`: canonical
  bijection between stochastic automata and row-stochastic-summed substochastic matrix families.
- `PaperLib.Computability.Automata.StochasticAutomaton.binarySymmetricChannel`,
  `PaperLib.Computability.Automata.StochasticAutomaton.markovModulatedChannel`: binary symmetric
  channel and finite-state Markov-modulated channel realizations.

## Main results

- `PaperLib.Computability.Automata.StochasticAutomaton.wordProb_of_length_ne`,
  `PaperLib.Computability.Automata.StochasticAutomaton.wordProb_append_singleton`,
  `PaperLib.Computability.Automata.StochasticAutomaton.wordProb_nonneg`,
  `PaperLib.Computability.Automata.StochasticAutomaton.wordProb_le_one`: length-vanishing,
  right-concatenation recurrence, and unit-interval bounds for `wordProb`.
- `PaperLib.Computability.Automata.StochasticAutomaton.sum_wordProb_eq_one`,
  `PaperLib.Computability.Automata.StochasticAutomaton.hasSum_wordProb`,
  `PaperLib.Computability.Automata.StochasticAutomaton.tsum_wordProb_eq_one`: finite and
  unconditional discrete probability normalization on `List Ω × S`.
- `PaperLib.Computability.Automata.StochasticAutomaton.wordProb_append`: Chapman–Kolmogorov
  concatenation identity for equal-length word pairs.
- `PaperLib.Computability.Automata.StochasticAutomaton.wordMatrix_append`,
  `PaperLib.Computability.Automata.StochasticAutomaton.wordMatrix_append_singleton`,
  `PaperLib.Computability.Automata.StochasticAutomaton.wordMatrix_cons_cons`,
  `PaperLib.Computability.Automata.StochasticAutomaton.wordMatrix_eq_prod_zipWith`:
  multiplicative concatenation and product decomposition of `wordMatrix`.
- `PaperLib.Computability.Automata.StochasticAutomaton.inputMatrix_mem_rowStochastic`,
  `PaperLib.Computability.Automata.StochasticAutomaton.wordInputMatrix_cons`,
  `PaperLib.Computability.Automata.StochasticAutomaton.wordInputMatrix_append`,
  `PaperLib.Computability.Automata.StochasticAutomaton.wordInputMatrix_mem_rowStochastic`,
  `PaperLib.Computability.Automata.StochasticAutomaton.tsum_wordMatrix_eq_wordInputMatrix`:
  multiplicativity, row-stochasticity, and infinite-sum identity for marginal input matrices.

## References

* J. W. Carlyle, *Reduced forms for stochastic sequential machines*, J. Math. Anal. Appl. **7**
  (1963), 167–175.
* Azaria Paz, *Introduction to Probabilistic Automata*, Academic Press, 1971.
* Peter H. Starke, *Abstract Automata*, North-Holland, 1972.
* [E. Seneta, *Non-negative Matrices and Markov Chains*][seneta2006] (2006), Springer, New York.
* T. M. Cover and J. A. Thomas, *Elements of Information Theory* (2006), Wiley-Interscience,
  Hoboken, NJ, Ch. 7, doi:10.1002/047174882x, ISBN 978-0-471-24195-9.
* [D. F. Holt, S. Rees, and C. E. Röver, *Groups, languages and automata*][HoltReesRover2017]
  (2017), London Mathematical Society Student Texts 88, Ch. 2, doi:10.1017/9781316588246,
  ISBN 978-1-107-15235-9.
* D. A. Levin, Y. Peres, and E. L. Wilmer, *Markov chains and mixing times* (2017), American
  Mathematical Society, Providence, RI, Ch. 1, doi:10.1090/mbk/107, ISBN 978-1-4704-2962-1,
  MR3726904.

## Tags

stochastic automaton, stochastic transducer, substochastic matrix, row-stochastic matrix,
Chapman–Kolmogorov, Markov-modulated channel
-/

public section

namespace PaperLib.Computability.Automata

open Finset

/-- A stochastic automaton (transducer) `A = (S, α, Ω, p)` with a nonempty finite state set `S`,
input alphabet `α`, finite output alphabet `Ω`, and conditional transition probabilities
`p b s' a s = p(b, s' ∣ a, s)`. -/
@[ext]
structure StochasticAutomaton (S α Ω : Type*) [Fintype S] [Fintype Ω] where
  /-- Nonemptiness of the finite state set `S`. -/
  nonempty : Nonempty S
  /-- One-step conditional probability `p(b, s' ∣ a, s)` of emitting `b` and entering `s'` from
  state `s` on input `a`. -/
  p : Ω → S → α → S → ℝ
  /-- All transition probabilities are nonnegative. -/
  nonneg : ∀ b s' a s, 0 ≤ p b s' a s
  /-- For every input symbol `a` and current state `s`, the transition probabilities sum to `1`. -/
  sum_prob : ∀ a s, ∑ b : Ω, ∑ s' : S, p b s' a s = 1

namespace StochasticAutomaton

/-- `Fintype` instance on words of fixed length over a finite alphabet. -/
scoped instance instFintypeLengthSubtype (Ω : Type*) [Fintype Ω] :
    ∀ k : ℕ, Fintype { y : List Ω // y.length = k }
  | 0 =>
    { elems := {⟨[], rfl⟩}
      complete := fun ⟨y, hy⟩ ↦ by cases y with | nil => simp | cons _ _ => simp at hy }
  | k + 1 =>
    have : Fintype { y : List Ω // y.length = k } := instFintypeLengthSubtype Ω k
    Fintype.ofEquiv (Ω × { y : List Ω // y.length = k })
      { toFun := fun ⟨b, ⟨y', hy'⟩⟩ ↦ ⟨b :: y', by simp [hy']⟩
        invFun := fun ⟨y, hy⟩ ↦ match y, hy with
          | b :: y', hy => (b, ⟨y', by simpa using hy⟩)
        left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨y, hy⟩ ↦ by cases y with | nil => simp at hy | cons _ _ => rfl }

private lemma sum_length_nil {Ω α M : Type*} [Fintype Ω] [AddCommMonoid M]
    (f : { y : List Ω // y.length = ([] : List α).length } → M) :
    ∑ y, f y = f ⟨[], rfl⟩ := by
  refine Fintype.sum_eq_single (⟨[], rfl⟩ : { y : List Ω // y.length = ([] : List α).length }) ?_
  intro y hy
  rcases y with ⟨_ | _, hlen⟩
  · exact (hy rfl).elim
  · simp at hlen

private lemma sum_length_cons {Ω α M : Type*} [Fintype Ω] [AddCommMonoid M]
    (a : α) (x : List α)
    (f : { y : List Ω // y.length = (a :: x).length } → M) :
    ∑ y, f y =
      ∑ b : Ω, ∑ y' : { y' : List Ω // y'.length = x.length },
        f ⟨b :: y'.1, by simp [y'.2]⟩ := by
  let e : Ω × { y' : List Ω // y'.length = x.length } ≃
      { y : List Ω // y.length = (a :: x).length } :=
    { toFun := fun ⟨b, ⟨y', hy'⟩⟩ ↦ ⟨b :: y', by simp [hy']⟩
      invFun := fun ⟨y, hy⟩ ↦ match y, hy with
        | b :: y', hy => (b, ⟨y', by simpa using hy⟩)
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨y, hy⟩ ↦ by cases y with | nil => simp at hy | cons _ _ => rfl }
  rw [← Fintype.sum_equiv e (fun p ↦ f ⟨p.1 :: p.2.1, by simp [p.2.2]⟩) f
    (fun ⟨_, ⟨_, _⟩⟩ ↦ rfl), Fintype.sum_prod_type]

section WordProb

variable {S α Ω : Type*} [Fintype S] [Fintype Ω]

/-- Extended conditional probability `\hat{p}(y, s' ∣ x, s)` of emitting output word `y` and
reaching state `s'` when starting in state `s` and reading input word `x`. -/
noncomputable def wordProb (A : StochasticAutomaton S α Ω) :
    List Ω → S → List α → S → ℝ
  | [], s', [], s => by classical exact if s = s' then 1 else 0
  | b :: y, s', a :: x, s => ∑ t : S, A.p b t a s * wordProb A y s' x t
  | _, _, _, _ => 0

variable (A : StochasticAutomaton S α Ω)

/-- Base case of `wordProb` on empty input and output words. -/
@[simp]
theorem wordProb_nil_nil [DecidableEq S] (s s' : S) :
    A.wordProb [] s' [] s = if s = s' then 1 else 0 := by
  classical
  simp [wordProb]

/-- `wordProb` vanishes when the output word is empty and the input word is nonempty. -/
@[simp]
theorem wordProb_nil_cons (s' : S) (a : α) (x : List α) (s : S) :
    A.wordProb [] s' (a :: x) s = 0 := by rfl

/-- `wordProb` vanishes when the output word is nonempty and the input word is empty. -/
@[simp]
theorem wordProb_cons_nil (b : Ω) (y : List Ω) (s' s : S) :
    A.wordProb (b :: y) s' [] s = 0 := by rfl

/-- Recursive step of `wordProb` on nonempty output and input words. -/
@[simp]
theorem wordProb_cons_cons (b : Ω) (y : List Ω) (s' : S) (a : α) (x : List α) (s : S) :
    A.wordProb (b :: y) s' (a :: x) s = ∑ t : S, A.p b t a s * A.wordProb y s' x t := by rfl

/-- If `x` and `y` have different lengths, then `\hat{p}(y, s' ∣ x, s) = 0`. -/
theorem wordProb_of_length_ne {x : List α} {y : List Ω} (h : x.length ≠ y.length) (s' s : S) :
    A.wordProb y s' x s = 0 := by
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil => exact (h rfl).elim
    | cons a x' => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      simp only [wordProb_cons_cons]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      rw [ih (fun heq ↦ h (by simp [heq])) t, mul_zero]

/-- Right-concatenation recurrence
`\hat{p}(yb, s' ∣ xa, s) = ∑ t, \hat{p}(y, t ∣ x, s) * p(b, s' ∣ a, t)`. -/
theorem wordProb_append_singleton (y : List Ω) (b : Ω) (s' : S) (x : List α) (a : α) (s : S) :
    A.wordProb (y ++ [b]) s' (x ++ [a]) s =
      ∑ t : S, A.wordProb y t x s * A.p b s' a t := by
  classical
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil => simp
    | cons a' x' =>
      simp only [List.nil_append, List.cons_append, wordProb_cons_cons, wordProb_nil_cons,
        zero_mul, Finset.sum_const_zero]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne : (x' ++ [a]).length ≠ ([] : List Ω).length := by simp
      rw [A.wordProb_of_length_ne hne, mul_zero]
  | cons b' y' ih =>
    cases x with
    | nil =>
      simp only [List.cons_append, List.nil_append, wordProb_cons_cons, wordProb_cons_nil,
        zero_mul, Finset.sum_const_zero]
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      have hne : ([] : List α).length ≠ (y' ++ [b]).length := by simp
      rw [A.wordProb_of_length_ne hne, mul_zero]
    | cons a' x' =>
      simp only [List.cons_append, wordProb_cons_cons, ih]
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

/-- Every extended transition probability `\hat{p}(y, s' ∣ x, s)` is nonnegative. -/
@[simp]
theorem wordProb_nonneg (y : List Ω) (s' : S) (x : List α) (s : S) :
    0 ≤ A.wordProb y s' x s := by
  classical
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil =>
      rw [wordProb_nil_nil]
      split_ifs <;> norm_num
    | cons _ _ => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      simp only [wordProb_cons_cons]
      exact Finset.sum_nonneg fun t _ ↦ mul_nonneg (A.nonneg b t a s) (ih x' t)

/-- Every extended transition probability `\hat{p}(y, s' ∣ x, s)` is at most `1`. -/
theorem wordProb_le_one (y : List Ω) (s' : S) (x : List α) (s : S) :
    A.wordProb y s' x s ≤ 1 := by
  classical
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil =>
      rw [wordProb_nil_nil]
      split_ifs <;> norm_num
    | cons _ _ => simp
  | cons b y' ih =>
    cases x with
    | nil => simp
    | cons a x' =>
      simp only [wordProb_cons_cons]
      calc ∑ t : S, A.p b t a s * A.wordProb y' s' x' t
          ≤ ∑ t : S, A.p b t a s * 1 := by
            refine Finset.sum_le_sum fun t _ ↦ ?_
            exact mul_le_mul_of_nonneg_left (ih x' t) (A.nonneg b t a s)
        _ ≤ ∑ b' : Ω, ∑ t : S, A.p b' t a s := by
            simp only [mul_one]
            exact Finset.single_le_sum
              (fun b' _ ↦ Finset.sum_nonneg fun t _ ↦ A.nonneg b' t a s) (Finset.mem_univ b)
        _ = 1 := A.sum_prob a s

/-- For each `(x, s)`, the extended probabilities `\hat{p}(y, s' ∣ x, s)` sum to `1` over all
output words `y` of length `x.length` and all states `s'`. -/
theorem sum_wordProb_eq_one (x : List α) (s : S) :
    ∑ y : { y : List Ω // y.length = x.length }, ∑ s' : S, A.wordProb y.1 s' x s = 1 := by
  classical
  induction x generalizing s with
  | nil =>
    rw [sum_length_nil]
    simp
  | cons a x' ih =>
    rw [sum_length_cons a x']
    simp only [wordProb_cons_cons]
    calc ∑ b : Ω, ∑ y' : { y' : List Ω // y'.length = x'.length },
            ∑ s' : S, ∑ t : S, A.p b t a s * A.wordProb y'.1 s' x' t
        = ∑ b : Ω, ∑ y' : { y' : List Ω // y'.length = x'.length },
            ∑ t : S, ∑ s' : S, A.p b t a s * A.wordProb y'.1 s' x' t := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun y' _ ↦ Finset.sum_comm
      _ = ∑ b : Ω, ∑ t : S, ∑ y' : { y' : List Ω // y'.length = x'.length },
            ∑ s' : S, A.p b t a s * A.wordProb y'.1 s' x' t := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_comm
      _ = ∑ b : Ω, ∑ t : S, A.p b t a s *
            ∑ y' : { y' : List Ω // y'.length = x'.length }, ∑ s' : S, A.wordProb y'.1 s' x' t := by
          refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun y' _ ↦ (Finset.mul_sum _ _ _).symm
      _ = ∑ b : Ω, ∑ t : S, A.p b t a s := by
          simp_rw [ih, mul_one]
      _ = 1 := A.sum_prob a s

/-- For each `(x, s)`, `\hat{p}(·, · ∣ x, s)` is a discrete probability distribution on
`List Ω × S` with total sum `1`. -/
theorem hasSum_wordProb (x : List α) (s : S) :
    HasSum (fun q : List Ω × S ↦ A.wordProb q.1 q.2 x s) 1 := by
  classical
  let f : ({ y : List Ω // y.length = x.length } × S) → List Ω × S := fun q ↦ (q.1.1, q.2)
  have hfin : (Finset.univ.image f : Finset (List Ω × S)).sum
      (fun q ↦ A.wordProb q.1 q.2 x s) = 1 := by
    rw [Finset.sum_image]
    · rw [Fintype.sum_prod_type]
      exact A.sum_wordProb_eq_one x s
    · intro q₁ _ q₂ _ hq
      exact Prod.ext
        (Subtype.ext (congrArg (fun p : List Ω × S ↦ p.1) hq))
        (congrArg (fun p : List Ω × S ↦ p.2) hq)
  rw [← hfin]
  refine hasSum_sum_of_ne_finset_zero fun q hq ↦ ?_
  have hlen : x.length ≠ q.1.length := by
    intro heq
    apply hq
    exact Finset.mem_image.mpr ⟨(⟨q.1, heq.symm⟩, q.2), Finset.mem_univ _, rfl⟩
  exact A.wordProb_of_length_ne hlen q.2 s

/-- The `tsum` over all output words `y : List Ω` and states `s' : S` of `\hat{p}(y, s' ∣ x, s)`
equals `1`. -/
theorem tsum_wordProb_eq_one (x : List α) (s : S) :
    ∑' q : List Ω × S, A.wordProb q.1 q.2 x s = 1 :=
  (A.hasSum_wordProb x s).tsum_eq

/-- Chapman–Kolmogorov concatenation identity: for `|x| = |y|`,
`\hat{p}(yy', s' ∣ xx', s) = ∑ t, \hat{p}(y, t ∣ x, s) * \hat{p}(y', s' ∣ x', t)`. -/
theorem wordProb_append {x x' : List α} {y y' : List Ω}
    (hlen : x.length = y.length) (s s' : S) :
    A.wordProb (y ++ y') s' (x ++ x') s =
      ∑ t : S, A.wordProb y t x s * A.wordProb y' s' x' t := by
  induction y generalizing x s with
  | nil =>
    cases x with
    | nil =>
      classical
      simp
    | cons _ _ => simp at hlen
  | cons b y₀ ih =>
    cases x with
    | nil => simp at hlen
    | cons a x₀ =>
      have hlen₀ : x₀.length = y₀.length := by simpa using hlen
      simp only [List.cons_append, wordProb_cons_cons, ih hlen₀]
      simp_rw [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      exact Finset.sum_comm

end WordProb

section Matrices

variable {S α Ω : Type*} [Fintype S] [Fintype Ω] (A : StochasticAutomaton S α Ω)

/-- One-step substochastic transition matrix `P(b ∣ a)` indexed by `S × S`. -/
@[expose] def stepMatrix (b : Ω) (a : α) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ A.p b s' a s

/-- Entrywise characterization of `stepMatrix`. -/
theorem stepMatrix_apply (b : Ω) (a : α) (s s' : S) :
    A.stepMatrix b a s s' = A.p b s' a s := by rfl

/-- Extended word transition matrix `P(y ∣ x)` indexed by `S × S`. -/
noncomputable def wordMatrix (y : List Ω) (x : List α) : Matrix S S ℝ :=
  Matrix.of fun s s' ↦ A.wordProb y s' x s

/-- Entrywise characterization of `wordMatrix`. -/
theorem wordMatrix_apply (y : List Ω) (x : List α) (s s' : S) :
    A.wordMatrix y x s s' = A.wordProb y s' x s := by rfl

/-- The word transition matrix on empty words is the identity matrix. -/
@[simp]
theorem wordMatrix_nil_nil [DecidableEq S] : A.wordMatrix [] [] = 1 := by
  ext s s'
  simp [wordMatrix_apply, Matrix.one_apply]

/-- If `|x| ≠ |y|`, then `P(y ∣ x) = 0`. -/
theorem wordMatrix_of_length_ne {x : List α} {y : List Ω} (h : x.length ≠ y.length) :
    A.wordMatrix y x = 0 := by
  ext s s'
  simp [wordMatrix_apply, A.wordProb_of_length_ne h]

/-- Multiplicative concatenation law `P(yy' ∣ xx') = P(y ∣ x) * P(y' ∣ x')` when `|x| = |y|`. -/
theorem wordMatrix_append {x x' : List α} {y y' : List Ω} (hlen : x.length = y.length) :
    A.wordMatrix (y ++ y') (x ++ x') = A.wordMatrix y x * A.wordMatrix y' x' := by
  ext s s'
  simp [wordMatrix_apply, Matrix.mul_apply, A.wordProb_append hlen]

/-- Right-extension formula `P(yb ∣ xa) = P(y ∣ x) * P(b ∣ a)`. -/
theorem wordMatrix_append_singleton (x : List α) (y : List Ω) (b : Ω) (a : α) :
    A.wordMatrix (y ++ [b]) (x ++ [a]) = A.wordMatrix y x * A.stepMatrix b a := by
  ext s s'
  simp [wordMatrix_apply, stepMatrix_apply, Matrix.mul_apply, A.wordProb_append_singleton]

/-- Left-extension formula `P(by ∣ ax) = P(b ∣ a) * P(y ∣ x)`. -/
theorem wordMatrix_cons_cons (b : Ω) (y : List Ω) (a : α) (x : List α) :
    A.wordMatrix (b :: y) (a :: x) = A.stepMatrix b a * A.wordMatrix y x := by
  ext s s'
  simp [wordMatrix_apply, stepMatrix_apply, Matrix.mul_apply]

/-- Product representation `P(y₁...yₖ ∣ x₁...xₖ) = P(y₁ ∣ x₁) * ... * P(yₖ ∣ xₖ)`. -/
theorem wordMatrix_eq_prod_zipWith [DecidableEq S] {y : List Ω} {x : List α}
    (hlen : y.length = x.length) :
    A.wordMatrix y x = (List.zipWith (fun b a ↦ A.stepMatrix b a) y x).prod := by
  induction y generalizing x with
  | nil =>
    cases x with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons b y' ih =>
    cases x with
    | nil => simp at hlen
    | cons a x' =>
      have hlen' : y'.length = x'.length := by simpa using hlen
      rw [List.zipWith_cons_cons, List.prod_cons, wordMatrix_cons_cons, ih hlen']

/-- Single-input stochastic transition matrix `P(a) = ∑ b, P(b ∣ a)`. -/
def inputMatrix (a : α) : Matrix S S ℝ :=
  ∑ b : Ω, A.stepMatrix b a

/-- Definitional unfolding of `inputMatrix`. -/
theorem inputMatrix_def (a : α) : A.inputMatrix a = ∑ b : Ω, A.stepMatrix b a := by rfl

/-- Entrywise characterization of `inputMatrix`. -/
theorem inputMatrix_apply (a : α) (s s' : S) :
    A.inputMatrix a s s' = ∑ b : Ω, A.p b s' a s := by
  simp only [inputMatrix, Matrix.sum_apply, stepMatrix_apply]

/-- For each input symbol `a`, `P(a)` is row-stochastic. -/
theorem inputMatrix_mem_rowStochastic [DecidableEq S] (a : α) :
    A.inputMatrix a ∈ Matrix.rowStochastic ℝ S := by
  rw [Matrix.mem_rowStochastic_iff_sum]
  refine ⟨fun s s' ↦ ?_, fun s ↦ ?_⟩
  · rw [inputMatrix_apply]
    exact Finset.sum_nonneg fun b _ ↦ A.nonneg b s' a s
  · simp_rw [inputMatrix_apply]
    rw [Finset.sum_comm]
    exact A.sum_prob a s

/-- Word-input transition matrix `P(x) = ∑_{|y| = |x|} P(y ∣ x)`. -/
noncomputable def wordInputMatrix (x : List α) : Matrix S S ℝ :=
  ∑ y : { y : List Ω // y.length = x.length }, A.wordMatrix y.1 x

/-- Definitional unfolding of `wordInputMatrix`. -/
theorem wordInputMatrix_def (x : List α) :
    A.wordInputMatrix x = ∑ y : { y : List Ω // y.length = x.length }, A.wordMatrix y.1 x := by
  rfl

/-- Entrywise characterization of `wordInputMatrix`. -/
theorem wordInputMatrix_apply (x : List α) (s s' : S) :
    A.wordInputMatrix x s s' =
      ∑ y : { y : List Ω // y.length = x.length }, A.wordProb y.1 s' x s := by
  simp only [wordInputMatrix, Matrix.sum_apply, wordMatrix_apply]

/-- The word-input transition matrix on the empty word is the identity matrix. -/
@[simp]
theorem wordInputMatrix_nil [DecidableEq S] : A.wordInputMatrix [] = 1 := by
  rw [wordInputMatrix_def, sum_length_nil]
  simp

/-- Multiplicative decomposition `P(ax) = P(a) * P(x)` of the word-input transition matrix. -/
theorem wordInputMatrix_cons (a : α) (x : List α) :
    A.wordInputMatrix (a :: x) = A.inputMatrix a * A.wordInputMatrix x := by
  rw [wordInputMatrix_def, sum_length_cons a x]
  simp_rw [wordMatrix_cons_cons, ← Finset.mul_sum, ← Finset.sum_mul, ← inputMatrix_def,
    ← wordInputMatrix_def]

/-- Multiplicative concatenation law `P(xx') = P(x) * P(x')` of the word-input transition
matrix. -/
theorem wordInputMatrix_append (x x' : List α) :
    A.wordInputMatrix (x ++ x') = A.wordInputMatrix x * A.wordInputMatrix x' := by
  classical
  induction x with
  | nil => simp
  | cons a x₀ ih =>
    rw [List.cons_append, wordInputMatrix_cons, wordInputMatrix_cons, ih, mul_assoc]

/-- For every input word `x : List α`, the matrix `P(x) = ∑_{y ∈ Ω^*} P(y ∣ x)` is
row-stochastic. -/
theorem wordInputMatrix_mem_rowStochastic [DecidableEq S] (x : List α) :
    A.wordInputMatrix x ∈ Matrix.rowStochastic ℝ S := by
  induction x with
  | nil =>
    rw [wordInputMatrix_nil]
    exact (Matrix.rowStochastic ℝ S).one_mem
  | cons a x' ih =>
    rw [wordInputMatrix_cons]
    exact (Matrix.rowStochastic ℝ S).mul_mem (A.inputMatrix_mem_rowStochastic a) ih

/-- Infinite-sum form `∑' y : List Ω, P(y ∣ x) = P(x)`. -/
theorem tsum_wordMatrix_eq_wordInputMatrix (x : List α) :
    ∑' y : List Ω, A.wordMatrix y x = A.wordInputMatrix x := by
  classical
  let f : { y : List Ω // y.length = x.length } → List Ω := Subtype.val
  have hsum : (Finset.univ.image f : Finset (List Ω)).sum (fun y ↦ A.wordMatrix y x) =
      A.wordInputMatrix x := by
    rw [Finset.sum_image]
    · simp [wordInputMatrix, f]
    · intro y₁ _ y₂ _ hy
      exact Subtype.ext hy
  rw [← hsum]
  refine tsum_eq_sum fun y hy ↦ ?_
  have hlen : x.length ≠ y.length := by
    intro heq
    apply hy
    exact Finset.mem_image.mpr ⟨⟨y, heq.symm⟩, Finset.mem_univ _, rfl⟩
  exact A.wordMatrix_of_length_ne hlen

end Matrices

section MatrixEquiv

/-- Each stochastic automaton is uniquely characterized by its family of substochastic matrices
`{ P(b ∣ a) ∣ a ∈ α, b ∈ Ω }` whose `Ω`-sums are row-stochastic. -/
def equivSubstochasticMatrices (S α Ω : Type*) [Fintype S] [Fintype Ω] [DecidableEq S]
    [Nonempty S] :
    StochasticAutomaton S α Ω ≃
      { M : Ω → α → Matrix S S ℝ //
        (∀ b a s s', 0 ≤ M b a s s') ∧ ∀ a, ∑ b : Ω, M b a ∈ Matrix.rowStochastic ℝ S } where
  toFun A :=
    ⟨A.stepMatrix,
      fun b a s s' ↦ A.nonneg b s' a s,
      fun a ↦ A.inputMatrix_mem_rowStochastic a⟩
  invFun M :=
    { nonempty := ‹Nonempty S›
      p := fun b s' a s ↦ M.1 b a s s'
      nonneg := fun b s' a s ↦ M.2.1 b a s s'
      sum_prob := fun a s ↦ by
        have h := (Matrix.mem_rowStochastic_iff_sum.1 (M.2.2 a)).2 s
        simp only [Matrix.sum_apply] at h
        rw [Finset.sum_comm]
        exact h }
  left_inv A := by ext; rfl
  right_inv M := by
    ext b a s s'
    rfl

/-- Forward action of `equivSubstochasticMatrices` extracts `stepMatrix`. -/
@[simp]
theorem equivSubstochasticMatrices_apply {S α Ω : Type*} [Fintype S] [Fintype Ω] [DecidableEq S]
    [Nonempty S] (A : StochasticAutomaton S α Ω) :
    (equivSubstochasticMatrices S α Ω A).1 = A.stepMatrix := by rfl

/-- Inverse action of `equivSubstochasticMatrices` recovers transition probabilities from matrix
entries. -/
@[simp]
theorem equivSubstochasticMatrices_symm_apply {S α Ω : Type*} [Fintype S] [Fintype Ω]
    [DecidableEq S] [Nonempty S]
    (M : { M : Ω → α → Matrix S S ℝ //
      (∀ b a s s', 0 ≤ M b a s s') ∧ ∀ a, ∑ b : Ω, M b a ∈ Matrix.rowStochastic ℝ S })
    (b : Ω) (s' : S) (a : α) (s : S) :
    ((equivSubstochasticMatrices S α Ω).symm M).p b s' a s = M.1 b a s s' := by rfl

end MatrixEquiv

section Channels

/-- Binary Symmetric Channel (BSC) with crossover probability `p ∈ [0, 1]`, modeled as a
one-state stochastic automaton over binary alphabets `Bool`. -/
def binarySymmetricChannel (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    StochasticAutomaton Unit Bool Bool where
  nonempty := ⟨()⟩
  p b _ a _ := if a = b then 1 - p else p
  nonneg b _ a _ := by
    split_ifs
    · linarith
    · exact hp0
  sum_prob a _ := by
    cases a <;> simp

/-- One-step transition probabilities of `binarySymmetricChannel`. -/
@[simp]
theorem binarySymmetricChannel_p (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (b : Bool) (s' : Unit) (a : Bool) (s : Unit) :
    (binarySymmetricChannel p hp0 hp1).p b s' a s = if a = b then 1 - p else p := by rfl

/-- Finite-state Markov-modulated channel with channel emission probabilities `pEmit b a s`
(`p'(b ∣ a, s)`) and Markov state transition kernel `pState s' s` (`p''(s' ∣ s)`). -/
def markovModulatedChannel {S α Ω : Type*} [Fintype S] [Fintype Ω] [Nonempty S]
    (pEmit : Ω → α → S → ℝ) (hEmitNonneg : ∀ b a s, 0 ≤ pEmit b a s)
    (hEmitSum : ∀ a s, ∑ b : Ω, pEmit b a s = 1)
    (pState : S → S → ℝ) (hStateNonneg : ∀ s' s, 0 ≤ pState s' s)
    (hStateSum : ∀ s, ∑ s' : S, pState s' s = 1) :
    StochasticAutomaton S α Ω where
  nonempty := ‹Nonempty S›
  p b s' a s := pEmit b a s * pState s' s
  nonneg b s' a s := mul_nonneg (hEmitNonneg b a s) (hStateNonneg s' s)
  sum_prob a s := by
    simp_rw [← Finset.mul_sum, hStateSum s, mul_one, hEmitSum a s]

/-- One-step transition probabilities of `markovModulatedChannel`. -/
@[simp]
theorem markovModulatedChannel_p {S α Ω : Type*} [Fintype S] [Fintype Ω] [Nonempty S]
    (pEmit : Ω → α → S → ℝ) (hEmitNonneg : ∀ b a s, 0 ≤ pEmit b a s)
    (hEmitSum : ∀ a s, ∑ b : Ω, pEmit b a s = 1)
    (pState : S → S → ℝ) (hStateNonneg : ∀ s' s, 0 ≤ pState s' s)
    (hStateSum : ∀ s, ∑ s' : S, pState s' s = 1) (b : Ω) (s' : S) (a : α) (s : S) :
    (markovModulatedChannel pEmit hEmitNonneg hEmitSum
      pState hStateNonneg hStateSum).p b s' a s = pEmit b a s * pState s' s := by rfl

/-- Backwards-compatible alias for `markovModulatedChannel`. Models a finite-state
Markov-modulated channel with fixed Markov state kernel `pState` (not an adversarial arbitrarily
varying channel). -/
def arbitrarilyVaryingChannel {S α Ω : Type*} [Fintype S] [Fintype Ω] [Nonempty S]
    (pEmit : Ω → α → S → ℝ) (hEmitNonneg : ∀ b a s, 0 ≤ pEmit b a s)
    (hEmitSum : ∀ a s, ∑ b : Ω, pEmit b a s = 1)
    (pState : S → S → ℝ) (hStateNonneg : ∀ s' s, 0 ≤ pState s' s)
    (hStateSum : ∀ s, ∑ s' : S, pState s' s = 1) :
    StochasticAutomaton S α Ω :=
  markovModulatedChannel pEmit hEmitNonneg hEmitSum pState hStateNonneg hStateSum

/-- One-step transition probabilities of `arbitrarilyVaryingChannel`. -/
@[simp]
theorem arbitrarilyVaryingChannel_p {S α Ω : Type*} [Fintype S] [Fintype Ω] [Nonempty S]
    (pEmit : Ω → α → S → ℝ) (hEmitNonneg : ∀ b a s, 0 ≤ pEmit b a s)
    (hEmitSum : ∀ a s, ∑ b : Ω, pEmit b a s = 1)
    (pState : S → S → ℝ) (hStateNonneg : ∀ s' s, 0 ≤ pState s' s)
    (hStateSum : ∀ s, ∑ s' : S, pState s' s = 1) (b : Ω) (s' : S) (a : α) (s : S) :
    (arbitrarilyVaryingChannel pEmit hEmitNonneg hEmitSum
      pState hStateNonneg hStateSum).p b s' a s = pEmit b a s * pState s' s := by rfl

end Channels

end StochasticAutomaton

-- Non-vacuity sanity checks on `binarySymmetricChannel` and a two-state Markov-modulated channel.
example :
    (StochasticAutomaton.binarySymmetricChannel (1 / 4) (by norm_num) (by norm_num)).wordProb
      [true, false] () [true, true] () = (3 / 4) * (1 / 4) := by
  simp only [StochasticAutomaton.wordProb_cons_cons, StochasticAutomaton.wordProb_nil_nil,
    StochasticAutomaton.binarySymmetricChannel_p, Fintype.univ_punit, Finset.sum_singleton,
    ite_true, mul_one]
  norm_num

example :
    let pEmit : Bool → Bool → Bool → ℝ :=
      fun b a s ↦ if s then (if a = b then 1 else 0) else 1 / 2
    let pState : Bool → Bool → ℝ := fun s' _ ↦ if s' then 1 / 3 else 2 / 3
    let A := StochasticAutomaton.markovModulatedChannel pEmit
      (fun b a s ↦ by dsimp only [pEmit]; cases s <;> split_ifs <;> norm_num)
      (fun a s ↦ by dsimp only [pEmit]; cases s <;> cases a <;> simp)
      pState
      (fun s' s ↦ by dsimp only [pState]; split_ifs <;> norm_num)
      (fun s ↦ by simp only [pState, Fintype.sum_bool, ite_true]; norm_num)
    A.inputMatrix true ∈ Matrix.rowStochastic ℝ Bool ∧
      (StochasticAutomaton.equivSubstochasticMatrices Bool Bool Bool A).1 = A.stepMatrix := by
  intro pEmit pState A
  exact ⟨A.inputMatrix_mem_rowStochastic true,
    StochasticAutomaton.equivSubstochasticMatrices_apply A⟩

end PaperLib.Computability.Automata
