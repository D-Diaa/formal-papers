/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Words.Morphic
public import PaperLib.Computability.Automata.Substitution

import PaperLib.Computability.AutomaticSequence.Basic
import Mathlib.Data.Fintype.Sigma

/-!
# Letter-to-Letter Transducers and Morphic Transduction Closure

Deterministic letter-to-letter transducers (Mealy machines), Allouche–Shallit Theorem 6.9.2, and
Dekking's theorem built on `WordMorphism` and `InfiniteWord.IsMorphic`, all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **`Computability.LetterTransducer`**: finite-word walks (`walkState`, `walkOut`), stream runs
   (`stateSeq`, `transduce`), accessible subtransducers (`reachableFrom`, `restrictReachable`),
   strong connectedness (`IsStronglyConnectedOn`), and eventual-periodicity preservation.
2. **Closure & sharpness**: Allouche–Shallit Theorem 6.9.2 (`isAutomatic_transduce`), Dekking's
   theorem (`isMorphic_transduce`), and separating examples (`parityTransducer`,
   `counterTransducer`).

## Main definitions

* `Computability.LetterTransducer`, `Computability.LetterTransducer.walkOut`,
  `Computability.LetterTransducer.walkState`, `Computability.LetterTransducer.stateSeq`,
  `Computability.LetterTransducer.transduce`, `Computability.LetterTransducer.reachableFrom`,
  `Computability.LetterTransducer.restrictReachable`,
  `Computability.LetterTransducer.IsStronglyConnectedOn`: deterministic letter-to-letter Mealy
  transducers, finite-word and stream evaluation, accessible restriction, and strong connectedness.
* `Computability.parityTransducer`, `Computability.counterTransducer`: two-state parity transducer
  and infinite-state counter transducer.

## Main results

* `Computability.LetterTransducer.walkState_append`,
  `Computability.LetterTransducer.walkOut_append`,
  `Computability.LetterTransducer.getElem_walkOut`,
  `Computability.LetterTransducer.stateSeq_add`,
  `Computability.LetterTransducer.map_range_transduce`,
  `Computability.LetterTransducer.transduce_restrictReachable_self`,
  `Computability.LetterTransducer.isEventuallyPeriodicSeq_transduce`,
  `Computability.LetterTransducer.isEventuallyPeriodicSeq_transduce_of_finite_reachable`:
  word-walk laws, shift commutation, accessible restriction, and eventual-periodicity preservation.
* `Computability.LetterTransducer.isAutomatic_stateSeq`,
  `Computability.LetterTransducer.isAutomatic_stateSeq_of_finite_reachable`,
  `Computability.LetterTransducer.isAutomatic_transduce`,
  `Computability.LetterTransducer.isAutomatic_transduce_of_finite_reachable`:
  Allouche–Shallit Theorem 6.9.2 (`k`-automaticity closure for `2 ≤ k`).
* `Computability.LetterTransducer.isMorphic_transduce`,
  `Computability.LetterTransducer.isMorphic_transduce_of_finite_reachable`:
  Dekking's theorem (morphicity closure under finite-reachable letter-to-letter transduction).
* `Computability.isStronglyConnectedOn_parityTransducer`,
  `Computability.isAutomatic_parityTransducer_const_true`,
  `Computability.isMorphic_parityTransducer_const_true`,
  `Computability.infinite_reachableFrom_counterTransducer`,
  `Computability.not_isEventuallyPeriodicSeq_counterTransducer_transduce`,
  `Computability.not_isAutomatic_counterTransducer_transduce`,
  `Computability.not_isMorphic_counterTransducer_transduce`: concrete parity-transducer and
  counter-transducer sharpness results.

## References

* J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, Sections 6.9 and 7.5 (Theorem 6.9.2), ISBN 978-0-521-82332-6,
  `doi:10.1017/cbo9780511546563`.
* F. M. Dekking, *Iteration of maps by an automaton*, Discrete Mathematics **126** (1994), 81–86,
  `doi:10.1016/0012-365x(94)90254-2`.
* J. Sakarovitch, *Elements of Automata Theory*, Cambridge University Press, 2009,
  ISBN 978-0-521-84425-3, `doi:10.1017/cbo9781139195218`.

## Tags

automatic sequence, morphic sequence, letter-to-letter transducer, Mealy machine, Dekking theorem
-/

public section

universe u v w

namespace Computability

private theorem exists_lt_map_eq_of_finite {X : Type*} [Finite X] (f : ℕ → X) :
    ∃ a b : ℕ, a < b ∧ f a = f b := by
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  rcases hij.lt_or_gt with hlt | hgt
  · exact ⟨i, j, hlt, heq⟩
  · exact ⟨j, i, hgt, heq.symm⟩

/-- A deterministic letter-to-letter transducer (Mealy machine) with state space `Q`, input
alphabet `I`, and output alphabet `O`. -/
@[ext]
structure LetterTransducer (Q : Type u) (I : Type v) (O : Type w) where
  /-- Next-state transition function reading a single input letter from the current state. -/
  step : Q → I → Q
  /-- Output letter emitted upon reading a single input letter from the current state. -/
  out : Q → I → O

namespace LetterTransducer

/-- Finite output word emitted by `T` starting at state `q` while reading `w : List I`. -/
def walkOut {Q : Type u} {I : Type v} {O : Type w} (T : LetterTransducer Q I O) (q : Q) :
    List I → List O
  | [] => []
  | a :: w => T.out q a :: walkOut T (T.step q a) w

section BasicWalks

variable {Q : Type u} {I : Type v} {O : Type w} (T : LetterTransducer Q I O)

/-- State reached by `T` from initial state `q` after reading the finite input word `w`. -/
def walkState (q : Q) (w : List I) : Q :=
  w.foldl T.step q

/-- Definitional unfolding of `LetterTransducer.walkState`. -/
theorem walkState_def (q : Q) (w : List I) : T.walkState q w = w.foldl T.step q := by
  rfl

/-- Walking the empty word leaves the state unchanged. -/
@[simp, grind =]
theorem walkState_nil (q : Q) : T.walkState q [] = q := by
  rfl

/-- Walking `a :: w` transitions on `a` then walks `w`. -/
@[simp, grind =]
theorem walkState_cons (q : Q) (a : I) (w : List I) :
    T.walkState q (a :: w) = T.walkState (T.step q a) w := by
  rfl

/-- Walking a singleton word `[a]` performs one step. -/
theorem walkState_singleton (q : Q) (a : I) : T.walkState q [a] = T.step q a := by
  rfl

/-- State-walk composition across word concatenation. -/
@[simp, grind =]
theorem walkState_append (q : Q) (u v : List I) :
    T.walkState q (u ++ v) = T.walkState (T.walkState q u) v :=
  List.foldl_append

/-- Output on the empty input word is empty. -/
@[simp, grind =]
theorem walkOut_nil (q : Q) : T.walkOut q [] = [] := by
  rfl

/-- Output on `a :: w` emits `T.out q a` followed by `T.walkOut (T.step q a) w`. -/
@[simp, grind =]
theorem walkOut_cons (q : Q) (a : I) (w : List I) :
    T.walkOut q (a :: w) = T.out q a :: T.walkOut (T.step q a) w := by
  rfl

/-- Output on a singleton word `[a]` is `[T.out q a]`. -/
theorem walkOut_singleton (q : Q) (a : I) : T.walkOut q [a] = [T.out q a] := by
  rfl

/-- Word-output law on a concatenation `u ++ v`. -/
@[simp, grind =]
theorem walkOut_append (q : Q) (u v : List I) :
    T.walkOut q (u ++ v) = T.walkOut q u ++ T.walkOut (T.walkState q u) v := by
  induction u generalizing q with
  | nil => simp
  | cons a u ih => simp [ih]

/-- Letter-to-letter transduction preserves finite-word length. -/
@[simp, grind =]
theorem length_walkOut (q : Q) (w : List I) : (T.walkOut q w).length = w.length := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- The `i`-th symbol of `T.walkOut q w` is emitted from the state after `w.take i` on `w[i]`. -/
theorem getElem_walkOut (q : Q) (w : List I) (i : ℕ) (hi : i < (T.walkOut q w).length) :
    (T.walkOut q w)[i] =
      T.out (T.walkState q (w.take i)) (w[i]'(T.length_walkOut q w ▸ hi)) := by
  induction w generalizing q i with
  | nil => simp at hi
  | cons a w ih =>
    cases i with
    | zero => simp
    | succ i => simpa using ih (T.step q a) i (by simpa [Nat.succ_lt_succ_iff] using hi)

/-- State sequence visited by `T` from initial state `q₀` along the infinite stream `x : ℕ → I`. -/
def stateSeq (q₀ : Q) (x : ℕ → I) (n : ℕ) : Q :=
  T.walkState q₀ ((List.range n).map x)

/-- Definitional unfolding of `LetterTransducer.stateSeq`. -/
theorem stateSeq_def (q₀ : Q) (x : ℕ → I) (n : ℕ) :
    T.stateSeq q₀ x n = T.walkState q₀ ((List.range n).map x) := by
  rfl

/-- At index `0`, the stream state sequence equals the initial state `q₀`. -/
@[simp, grind =]
theorem stateSeq_zero (q₀ : Q) (x : ℕ → I) : T.stateSeq q₀ x 0 = q₀ := by
  rfl

/-- Single-step recurrence for the stream state sequence `T.stateSeq q₀ x`. -/
@[simp, grind =]
theorem stateSeq_succ (q₀ : Q) (x : ℕ → I) (n : ℕ) :
    T.stateSeq q₀ x (n + 1) = T.step (T.stateSeq q₀ x n) (x n) := by
  simp [stateSeq_def, List.range_succ]

/-- Shift commutation for `T.stateSeq` across `m + n`. -/
theorem stateSeq_add (q₀ : Q) (x : ℕ → I) (m n : ℕ) :
    T.stateSeq q₀ x (m + n) = T.stateSeq (T.stateSeq q₀ x m) (fun k ↦ x (m + k)) n := by
  induction n with
  | zero => simp
  | succ n ih => rw [← add_assoc, stateSeq_succ, ih, stateSeq_succ]

/-- Infinite output stream produced by `T` from initial state `q₀` on `x : ℕ → I`. -/
def transduce (q₀ : Q) (x : ℕ → I) (n : ℕ) : O :=
  T.out (T.stateSeq q₀ x n) (x n)

/-- Pointwise evaluation of `LetterTransducer.transduce`. -/
@[simp, grind =]
theorem transduce_apply (q₀ : Q) (x : ℕ → I) (n : ℕ) :
    T.transduce q₀ x n = T.out (T.stateSeq q₀ x n) (x n) := by
  rfl

/-- Prefix bridge between `T.transduce` and `T.walkOut` on `(List.range n).map x`. -/
theorem map_range_transduce (q₀ : Q) (x : ℕ → I) (n : ℕ) :
    (List.range n).map (T.transduce q₀ x) = T.walkOut q₀ ((List.range n).map x) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.range_succ, ih, ← stateSeq_def]

/-- Shift commutation for `T.transduce` across `m + n`. -/
theorem transduce_add (q₀ : Q) (x : ℕ → I) (m n : ℕ) :
    T.transduce q₀ x (m + n) = T.transduce (T.stateSeq q₀ x m) (fun k ↦ x (m + k)) n := by
  simp [stateSeq_add]

/-- The set of states of `T` reachable from `q₀` along finite input words. -/
def reachableFrom (q₀ : Q) : Set Q :=
  {q | ∃ w : List I, T.walkState q₀ w = q}

/-- Definitional unfolding of `LetterTransducer.reachableFrom`. -/
theorem reachableFrom_def (q₀ : Q) :
    T.reachableFrom q₀ = {q | ∃ w : List I, T.walkState q₀ w = q} := by
  rfl

/-- Membership characterization for `T.reachableFrom q₀`. -/
@[simp, grind =]
theorem mem_reachableFrom_iff {q₀ q : Q} :
    q ∈ T.reachableFrom q₀ ↔ ∃ w : List I, T.walkState q₀ w = q :=
  Iff.rfl

/-- The initial state `q₀` belongs to `T.reachableFrom q₀`. -/
theorem self_mem_reachableFrom (q₀ : Q) : q₀ ∈ T.reachableFrom q₀ :=
  ⟨[], rfl⟩

/-- `T.reachableFrom q₀` is closed under single-letter transitions. -/
theorem step_mem_reachableFrom {q₀ q : Q} (hq : q ∈ T.reachableFrom q₀) (a : I) :
    T.step q a ∈ T.reachableFrom q₀ := by
  obtain ⟨w, rfl⟩ := hq
  exact ⟨w ++ [a], by simp⟩

/-- `T.reachableFrom q₀` is closed under finite-word walks. -/
theorem walkState_mem_reachableFrom {q₀ q : Q} (hq : q ∈ T.reachableFrom q₀) (w : List I) :
    T.walkState q w ∈ T.reachableFrom q₀ := by
  obtain ⟨u, rfl⟩ := hq
  exact ⟨u ++ w, by simp⟩

/-- Every visited state along any infinite stream belongs to `T.reachableFrom q₀`. -/
theorem stateSeq_mem_reachableFrom (q₀ : Q) (x : ℕ → I) (n : ℕ) :
    T.stateSeq q₀ x n ∈ T.reachableFrom q₀ :=
  ⟨(List.range n).map x, rfl⟩

/-- Accessible subtransducer restricting `T` to states reachable from `q₀`. -/
def restrictReachable (q₀ : Q) : LetterTransducer (T.reachableFrom q₀) I O where
  step q a := ⟨T.step q.1 a, T.step_mem_reachableFrom q.2 a⟩
  out q a := T.out q.1 a

/-- Definitional unfolding of `LetterTransducer.restrictReachable`. -/
theorem restrictReachable_def (q₀ : Q) :
    T.restrictReachable q₀ =
      ⟨fun q a ↦ ⟨T.step q.1 a, T.step_mem_reachableFrom q.2 a⟩, fun q a ↦ T.out q.1 a⟩ := by
  rfl

/-- Coercion compatibility for single transitions of `T.restrictReachable q₀`. -/
@[simp, grind =]
theorem coe_restrictReachable_step (q₀ : Q) (q : T.reachableFrom q₀) (a : I) :
    ((T.restrictReachable q₀).step q a : Q) = T.step q.1 a := by
  rfl

/-- Output compatibility for `T.restrictReachable q₀`. -/
@[simp, grind =]
theorem restrictReachable_out (q₀ : Q) (q : T.reachableFrom q₀) (a : I) :
    (T.restrictReachable q₀).out q a = T.out q.1 a := by
  rfl

/-- Coercion compatibility for finite-word state walks of `T.restrictReachable q₀`. -/
@[simp, grind =]
theorem coe_walkState_restrictReachable (q₀ : Q) (q : T.reachableFrom q₀) (w : List I) :
    ((T.restrictReachable q₀).walkState q w : Q) = T.walkState q.1 w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- Output-word compatibility for `T.restrictReachable q₀`. -/
@[simp, grind =]
theorem walkOut_restrictReachable (q₀ : Q) (q : T.reachableFrom q₀) (w : List I) :
    (T.restrictReachable q₀).walkOut q w = T.walkOut q.1 w := by
  induction w generalizing q with
  | nil => rfl
  | cons a w ih => simp [ih]

/-- Coercion compatibility for the stream state sequence of `T.restrictReachable q₀`. -/
@[simp, grind =]
theorem coe_stateSeq_restrictReachable (q₀ : Q) (q : T.reachableFrom q₀) (x : ℕ → I) (n : ℕ) :
    ((T.restrictReachable q₀).stateSeq q x n : Q) = T.stateSeq q.1 x n :=
  T.coe_walkState_restrictReachable q₀ q ((List.range n).map x)

/-- Transducing from any reachable state `q` in `T.restrictReachable q₀` agrees with `T`. -/
@[simp, grind =]
theorem transduce_restrictReachable (q₀ : Q) (q : T.reachableFrom q₀) (x : ℕ → I) :
    (T.restrictReachable q₀).transduce q x = T.transduce q.1 x := by
  funext n
  simp

/-- Transducing from `⟨q₀, T.self_mem_reachableFrom q₀⟩` in `T.restrictReachable q₀` recovers
`T.transduce q₀ x`. -/
theorem transduce_restrictReachable_self (q₀ : Q) (x : ℕ → I) :
    (T.restrictReachable q₀).transduce ⟨q₀, T.self_mem_reachableFrom q₀⟩ x = T.transduce q₀ x :=
  T.transduce_restrictReachable q₀ ⟨q₀, T.self_mem_reachableFrom q₀⟩ x

/-- Strong connectedness of `T` on `S ⊆ Q`: every ordered pair in `S` is connected by a word. -/
def IsStronglyConnectedOn (S : Set Q) : Prop :=
  ∀ p ∈ S, ∀ q ∈ S, ∃ w : List I, T.walkState p w = q

/-- Definitional unfolding of `LetterTransducer.IsStronglyConnectedOn`. -/
theorem isStronglyConnectedOn_def (S : Set Q) :
    T.IsStronglyConnectedOn S = (∀ p ∈ S, ∀ q ∈ S, ∃ w : List I, T.walkState p w = q) := by
  rfl

/-- Characterization of strong connectedness on a subset `S ⊆ Q`. -/
@[simp, grind =]
theorem isStronglyConnectedOn_iff {S : Set Q} :
    T.IsStronglyConnectedOn S ↔ ∀ p ∈ S, ∀ q ∈ S, ∃ w : List I, T.walkState p w = q :=
  Iff.rfl

/-- Over a finite state space `Q`, transducing an eventually periodic sequence produces an
eventually periodic sequence. -/
theorem isEventuallyPeriodicSeq_transduce [Finite Q] (q₀ : Q) {x : ℕ → I}
    (hx : Function.IsEventuallyPeriodicSeq x) :
    Function.IsEventuallyPeriodicSeq (T.transduce q₀ x) := by
  obtain ⟨N, m, hm, hper⟩ := Function.isEventuallyPeriodicSeq_iff.mp hx
  -- Step 1: Pigeonhole on `Q` along `{N + r * m}` yields a repeated state at `a < b`.
  obtain ⟨a, b, hab, hstate⟩ :=
    exists_lt_map_eq_of_finite (fun r : ℕ ↦ T.stateSeq q₀ x (N + r * m))
  let N₁ : ℕ := N + a * m
  let p : ℕ := (b - a) * m
  have hp : 0 < p := Nat.mul_pos (Nat.sub_pos_of_lt hab) hm
  have hN₁p : N₁ + p = N + b * m := by
    dsimp [N₁, p]
    rw [add_assoc, ← Nat.add_mul, Nat.add_sub_of_le hab.le]
  -- Step 2: `T.stateSeq q₀ x` becomes `p`-periodic from `N₁` onward.
  have hst_per : ∀ t : ℕ, T.stateSeq q₀ x (N₁ + t + p) = T.stateSeq q₀ x (N₁ + t) := by
    intro t
    induction t with
    | zero => simpa [hN₁p] using hstate.symm
    | succ t ih =>
      have hx_shift : x (N₁ + t + p) = x (N₁ + t) := by
        simpa [p] using Function.add_mul_eventually_period_eq hper (b - a)
          (show N ≤ N₁ + t by dsimp [N₁]; omega)
      rw [show N₁ + (t + 1) + p = (N₁ + t + p) + 1 by omega,
        T.stateSeq_succ, ih, hx_shift, ← add_assoc, ← T.stateSeq_succ]
  -- Step 3: Periodicity of the state sequence and input stream yields eventual periodicity.
  refine Function.isEventuallyPeriodicSeq_iff.mpr ⟨N₁, p, hp, fun n hn ↦ ?_⟩
  have hst : T.stateSeq q₀ x (n + p) = T.stateSeq q₀ x n := by
    simpa [Nat.add_sub_of_le hn] using hst_per (n - N₁)
  have hxp : x (n + p) = x n := by
    simpa [p] using Function.add_mul_eventually_period_eq hper (b - a)
      (show N ≤ n by dsimp [N₁] at hn; omega)
  rw [T.transduce_apply, T.transduce_apply, hst, hxp]

/-- If `T.reachableFrom q₀` is finite, transducing an eventually periodic stream yields an
eventually periodic stream. -/
theorem isEventuallyPeriodicSeq_transduce_of_finite_reachable (q₀ : Q)
    (hfin : (T.reachableFrom q₀).Finite) {x : ℕ → I} (hx : Function.IsEventuallyPeriodicSeq x) :
    Function.IsEventuallyPeriodicSeq (T.transduce q₀ x) := by
  have := hfin.to_subtype
  rw [← T.transduce_restrictReachable_self q₀ x]
  exact (T.restrictReachable q₀).isEventuallyPeriodicSeq_transduce
    ⟨q₀, T.self_mem_reachableFrom q₀⟩ hx

end BasicWalks

section AutomaticClosure

variable {Q : Type u} {I : Type v} {O : Type w} (T : LetterTransducer Q I O)

private def runBlocks {A : Type*} (q₀ : Q) (u : ℕ → A) (F : A → Q → Q) : ℕ → Q
  | 0 => q₀
  | m + 1 => F (u m) (runBlocks q₀ u F m)

/-- Over a finite state space `Q`, `T.stateSeq q₀ x` on a `k`-automatic input (`2 ≤ k`) is
`k`-automatic. -/
theorem isAutomatic_stateSeq {k : ℕ} [NeZero k] (hk : 2 ≤ k) [Finite Q] (q₀ : Q) {x : ℕ → I}
    (hx : TauCeti.IsAutomatic k x) : TauCeti.IsAutomatic k (T.stateSeq q₀ x) := by
  obtain ⟨A, _, μ, a₀, τ, hμ, hx_eq⟩ := hx.exists_uniformMorphism hk
  let u : ℕ → A := μ.fixedPoint a₀
  refine TauCeti.isAutomatic_of_finite_kernel hk ?_
  -- Step 1: Parameterize `k`-kernel elements by block- and remainder-transition maps.
  let Φ : ((A → Q → Q) × (A → Q → Q)) → (ℕ → Q) :=
    fun FG m ↦ FG.2 (u m) (runBlocks q₀ u FG.1 m)
  refine (Set.finite_range Φ).subset fun b hb ↦ ?_
  obtain ⟨e, r, hr, rfl⟩ := TauCeti.mem_kernel.mp hb
  let B : A → Q → Q := fun a q ↦ T.walkState q (((μ.pow e).wordBlock a).map τ)
  let R : A → Q → Q := fun a q ↦ T.walkState q ((((μ.pow e).wordBlock a).take r).map τ)
  -- Step 2: Express every length-`s` input block from `k^e * m` via `(μ.pow e).wordBlock (u m)`.
  have hprefix_eq : ∀ (m s : ℕ), s ≤ k ^ e →
      (List.range s).map (fun j ↦ x (k ^ e * m + j)) =
        (((μ.pow e).wordBlock (u m)).take s).map τ := by
    intro m s hs
    refine List.ext_getElem (by simp [hs]) fun j hj₁ _ ↦ ?_
    have hj_ke : j < k ^ e := lt_of_lt_of_le (by simpa using hj₁) hs
    simp only [List.getElem_map, List.getElem_range, List.getElem_take]
    rw [hx_eq, hμ.fixedPoint_pow_mul_add hk e m ⟨j, hj_ke⟩, (μ.pow e).getElem_wordBlock]
  -- Step 3: Track `T.stateSeq q₀ x (k^e * m)` via `runBlocks q₀ u B m`, then apply `R`.
  have hrun : ∀ m : ℕ, T.stateSeq q₀ x (k ^ e * m) = runBlocks q₀ u B m := by
    intro m
    induction m with
    | zero => simp [runBlocks]
    | succ m ih =>
      have htake : ((μ.pow e).wordBlock (u m)).take (k ^ e) = (μ.pow e).wordBlock (u m) :=
        List.take_of_length_le (by simp)
      rw [show k ^ e * (m + 1) = k ^ e * m + k ^ e by ring, T.stateSeq_add, T.stateSeq_def,
        hprefix_eq m (k ^ e) le_rfl, ih, htake]
      rfl
  refine ⟨(B, R), funext fun m ↦ ?_⟩
  dsimp [Φ, R]
  rw [T.stateSeq_add, T.stateSeq_def, hprefix_eq m r hr.le, hrun m]

/-- If `T.reachableFrom q₀` is finite, `T.stateSeq q₀ x` on a `k`-automatic input (`2 ≤ k`) is
`k`-automatic. -/
theorem isAutomatic_stateSeq_of_finite_reachable {k : ℕ} [NeZero k] (hk : 2 ≤ k) (q₀ : Q)
    (hfin : (T.reachableFrom q₀).Finite) {x : ℕ → I} (hx : TauCeti.IsAutomatic k x) :
    TauCeti.IsAutomatic k (T.stateSeq q₀ x) := by
  have := hfin.to_subtype
  simpa using ((T.restrictReachable q₀).isAutomatic_stateSeq hk
    ⟨q₀, T.self_mem_reachableFrom q₀⟩ hx).map Subtype.val

/-- **Allouche–Shallit Theorem 6.9.2** (finite state space): over a finite state space `Q` and base
`2 ≤ k`, letter-to-letter transduction preserves `k`-automaticity. -/
theorem isAutomatic_transduce {k : ℕ} [NeZero k] (hk : 2 ≤ k) [Finite Q] (q₀ : Q) {x : ℕ → I}
    (hx : TauCeti.IsAutomatic k x) : TauCeti.IsAutomatic k (T.transduce q₀ x) :=
  (T.isAutomatic_stateSeq hk q₀ hx).map₂ hx T.out

/-- **Allouche–Shallit Theorem 6.9.2**: for `2 ≤ k`, if `T.reachableFrom q₀` is finite and `x` is
`k`-automatic, then `T.transduce q₀ x` is `k`-automatic. -/
theorem isAutomatic_transduce_of_finite_reachable {k : ℕ} [NeZero k] (hk : 2 ≤ k) (q₀ : Q)
    (hfin : (T.reachableFrom q₀).Finite) {x : ℕ → I} (hx : TauCeti.IsAutomatic k x) :
    TauCeti.IsAutomatic k (T.transduce q₀ x) := by
  have := hfin.to_subtype
  rw [← T.transduce_restrictReachable_self q₀ x]
  exact (T.restrictReachable q₀).isAutomatic_transduce hk ⟨q₀, T.self_mem_reachableFrom q₀⟩ hx

end AutomaticClosure

section MorphicClosure

private lemma iterWord_pow_eq {A : Type*} (φ : WordMorphism A) (a₀ : A) (p m : ℕ) :
    (φ.pow p).iterWord a₀ m = φ.iterWord a₀ (p * m) := by
  rw [WordMorphism.iterWord_def, ← WordMorphism.pow_mul, WordMorphism.iterWord_def]

private lemma isProlongable_pow {A : Type*} {φ : WordMorphism A} {a₀ : A}
    (hφ : φ.IsProlongable a₀) {p : ℕ} (hp : 1 ≤ p) : (φ.pow p).IsProlongable a₀ := by
  refine ⟨?_, fun n ↦ ?_⟩
  · simpa [WordMorphism.iterWord_def] using hφ.iterWord_isPrefix_of_le (Nat.zero_le p)
  · obtain ⟨m, hm⟩ := hφ.2 n
    exact ⟨m, lt_of_lt_of_le hm (by
      rw [iterWord_pow_eq]
      exact (hφ.iterWord_isPrefix_of_le (Nat.le_mul_of_pos_left m hp)).length_le)⟩

private lemma fixedPoint_pow_eq {A : Type*} (φ : WordMorphism A) {a₀ : A}
    (hφ : φ.IsProlongable a₀) {p : ℕ} (hp : 1 ≤ p) :
    (φ.pow p).fixedPoint (isProlongable_pow hφ hp) = φ.fixedPoint hφ := by
  have hφp := isProlongable_pow hφ hp
  funext n
  obtain ⟨m, hm⟩ := hφp.2 n
  rw [← (φ.pow p).getElem_iterWord_eq_fixedPoint hφp m hm,
    ← φ.getElem_iterWord_eq_fixedPoint hφ (p * m) (by simpa [iterWord_pow_eq] using hm)]
  simp [iterWord_pow_eq]

private def evalWord {A S : Type*} (g : A → S → S) (w : List A) (s : S) : S :=
  w.foldl (fun q b ↦ g b q) s

private def pull {A S : Type*} (μ : WordMorphism A) (g : A → S → S) (a : A) (s : S) : S :=
  evalWord g (μ.mapLetter a) s

private theorem evalWord_expand {A S : Type*} (μ : WordMorphism A) (g : A → S → S)
    (w : List A) (s : S) : evalWord g (μ.expand w) s = evalWord (pull μ g) w s := by
  induction w generalizing s with
  | nil => rfl
  | cons c u ih =>
    rw [WordMorphism.expand_cons, evalWord, List.foldl_append, ← evalWord, ← evalWord, ih]
    rfl

private theorem pull_pow {A S : Type*} (φ : WordMorphism A) (m : ℕ) (g : A → S → S) :
    pull (φ.pow m) g = (pull φ)^[m] g := by
  induction m generalizing g with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, ← ih (pull φ g)]
    funext a s
    exact evalWord_expand φ g ((φ.pow m).mapLetter a) s

private theorem exists_iterate_two_mul_eq {X : Type*} [Finite X] (f : X → X) (x₀ : X) :
    ∃ P : ℕ, 1 ≤ P ∧ f^[2 * P] x₀ = f^[P] x₀ := by
  obtain ⟨a, b, hab, heq⟩ := exists_lt_map_eq_of_finite (fun k : ℕ ↦ f^[k + 1] x₀)
  let i : ℕ := a + 1
  let d : ℕ := b - a
  have hid : f^[i + d] x₀ = f^[i] x₀ := by
    rw [show i + d = b + 1 by dsimp [i, d]; omega]
    exact heq.symm
  have hstep : ∀ t : ℕ, i ≤ t → f^[t + d] x₀ = f^[t] x₀ := fun t ht ↦ by
    conv_lhs => rw [show t + d = (t - i) + (i + d) by omega, Function.iterate_add_apply, hid]
    conv_rhs => rw [show t = (t - i) + i by omega, Function.iterate_add_apply]
  have hmul : ∀ q t : ℕ, i ≤ t → f^[t + q * d] x₀ = f^[t] x₀ := by
    intro q
    induction q with
    | zero => simp
    | succ q ih =>
      intro t ht
      rw [show t + (q + 1) * d = (t + q * d) + d by ring, hstep _ (by omega), ih t ht]
  have hd : 1 ≤ d := Nat.sub_pos_of_lt hab
  exact ⟨i * d, Nat.mul_pos (Nat.succ_pos a) hd,
    two_mul (i * d) ▸ hmul i (i * d) (Nat.le_mul_of_pos_right i hd)⟩

private abbrev DekkingAlphabet {A : Type*} (Q : Type u) (ψ : WordMorphism A) : Type _ :=
  Σ c : A, Q × Fin (ψ.mapLetter c).length

private def dekkingMorphism {A : Type*} {Q : Type u} (ψ : WordMorphism A) (g : A → Q → Q) :
    WordMorphism (DekkingAlphabet Q ψ) where
  mapLetter := fun ⟨c, q, j⟩ ↦
    (List.finRange (ψ.mapLetter ((ψ.mapLetter c)[j])).length).map fun idx ↦
      ⟨(ψ.mapLetter c)[j], evalWord g ((ψ.mapLetter c).take j) q, idx⟩

private def dekkingCoding {A : Type*} {Q : Type u} {I : Type v} {O : Type w}
    (T : LetterTransducer Q I O) (ψ : WordMorphism A) (τ : A → I) :
    DekkingAlphabet Q ψ → O :=
  fun ⟨c, q, j⟩ ↦
    T.out (T.walkState q (((ψ.mapLetter c).take j).map τ)) (τ ((ψ.mapLetter c)[j]))

private def dekkingLiftWord {A : Type*} {Q : Type u} (ψ : WordMorphism A) (g : A → Q → Q) :
    List A → Q → List (DekkingAlphabet Q ψ)
  | [], _ => []
  | c :: u, q =>
    ((List.finRange (ψ.mapLetter c).length).map fun idx ↦ ⟨c, q, idx⟩) ++
      dekkingLiftWord ψ g u (g c q)

private theorem dekkingLiftWord_append {A : Type*} {Q : Type u} (ψ : WordMorphism A)
    (g : A → Q → Q) (u v : List A) (q : Q) :
    dekkingLiftWord ψ g (u ++ v) q =
      dekkingLiftWord ψ g u q ++ dekkingLiftWord ψ g v (evalWord g u q) := by
  induction u generalizing q with
  | nil => rfl
  | cons c u ih => simp [dekkingLiftWord, ih, evalWord]

private theorem dekkingMorphism_expand_dekkingLiftWord {A : Type*} {Q : Type u}
    (ψ : WordMorphism A) {g : A → Q → Q} (hg : pull ψ g = g) (w : List A) (q : Q) :
    (dekkingMorphism ψ g).expand (dekkingLiftWord ψ g w q) =
      dekkingLiftWord ψ g (ψ.expand w) q := by
  let piece : (L : List A) → Q → Fin L.length → List (DekkingAlphabet Q ψ) :=
    fun L q j ↦
      (List.finRange (ψ.mapLetter L[j]).length).map fun idx ↦
        ⟨L[j], evalWord g (L.take j) q, idx⟩
  have hpiece : ∀ (L : List A) (q : Q),
      (List.finRange L.length).flatMap (piece L q) = dekkingLiftWord ψ g L q := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons b L' ih =>
      intro q
      change (List.finRange (L'.length + 1)).flatMap (piece (b :: L') q) = _
      rw [List.finRange_succ, List.flatMap_cons, List.flatMap_map]
      exact congrArg (piece (b :: L') q 0 ++ ·) (ih (g b q))
  induction w generalizing q with
  | nil => rfl
  | cons c u ih =>
    simp only [dekkingLiftWord, WordMorphism.expand_append, WordMorphism.expand_cons]
    have hhead :
        (dekkingMorphism ψ g).expand
            ((List.finRange (ψ.mapLetter c).length).map fun idx ↦ ⟨c, q, idx⟩) =
          dekkingLiftWord ψ g (ψ.mapLetter c) q := by
      rw [WordMorphism.expand_def, List.flatMap_map]
      exact hpiece (ψ.mapLetter c) q
    have hg_cq : g c q = evalWord g (ψ.mapLetter c) q := congrFun (congrFun hg.symm c) q
    rw [hhead, ih (g c q), hg_cq, ← dekkingLiftWord_append]

private theorem dekkingMorphism_mapLetter_head {A : Type*} {Q : Type u}
    (ψ : WordMorphism A) (g : A → Q → Q) {a₀ : A} {u₀ : List A}
    (hu₀ : ψ.mapLetter a₀ = a₀ :: u₀) (q₀ : Q) :
    (dekkingMorphism ψ g).mapLetter
        ⟨a₀, q₀, ⟨0, by rw [hu₀]; exact Nat.succ_pos _⟩⟩ =
      dekkingLiftWord ψ g [a₀] q₀ := by
  have hlen₀ : 0 < (ψ.mapLetter a₀).length := by rw [hu₀]; exact Nat.succ_pos _
  have haux : ∀ x : A, x = a₀ →
      ((List.finRange (ψ.mapLetter x).length).map
        fun idx ↦ (⟨x, q₀, idx⟩ : DekkingAlphabet Q ψ)) =
      dekkingLiftWord ψ g [a₀] q₀ := by
    rintro x rfl
    simp [dekkingLiftWord]
  exact haux ((ψ.mapLetter a₀)[0]'hlen₀) (by simp [hu₀])

private theorem dekkingMorphism_iterWord_liftWord {A : Type*} {Q : Type u}
    (ψ : WordMorphism A) {g : A → Q → Q} (hg : pull ψ g = g) {a₀ : A} {u₀ : List A}
    (hu₀ : ψ.mapLetter a₀ = a₀ :: u₀) (q₀ : Q) (m : ℕ) :
    (dekkingMorphism ψ g).iterWord ⟨a₀, q₀, ⟨0, by rw [hu₀]; exact Nat.succ_pos _⟩⟩ (m + 1) =
      dekkingLiftWord ψ g (ψ.iterWord a₀ m) q₀ := by
  induction m with
  | zero =>
    simpa [WordMorphism.iterWord_one] using dekkingMorphism_mapLetter_head ψ g hu₀ q₀
  | succ m ih =>
    rw [WordMorphism.iterWord_succ, ih, dekkingMorphism_expand_dekkingLiftWord ψ hg,
      ← WordMorphism.iterWord_succ]

private theorem dekkingCoding_map_dekkingLiftWord {A : Type*} {Q : Type u} {I : Type v} {O : Type w}
    (T : LetterTransducer Q I O) (ψ : WordMorphism A) (τ : A → I) {g : A → Q → Q}
    (hg_walk : ∀ (c : A) (q : Q), g c q = T.walkState q ((ψ.mapLetter c).map τ))
    (w : List A) (q : Q) :
    (dekkingLiftWord ψ g w q).map (dekkingCoding T ψ τ) = T.walkOut q ((ψ.expand w).map τ) := by
  induction w generalizing q with
  | nil => rfl
  | cons c u ih =>
    simp only [dekkingLiftWord, List.map_append, WordMorphism.expand_cons, T.walkOut_append]
    rw [ih (g c q), hg_walk c q]
    refine congrArg
      (· ++ T.walkOut (T.walkState q ((ψ.mapLetter c).map τ)) ((ψ.expand u).map τ))
      (List.ext_getElem (by simp) fun j _ hj₂ ↦ ?_)
    simp only [List.getElem_map, List.getElem_finRange]
    rw [T.getElem_walkOut q ((ψ.mapLetter c).map τ) j hj₂, ← List.map_take, List.getElem_map]
    rfl

private theorem map_finRange_eq_cons {α : Type*} :
    ∀ {m : ℕ} (hm : 0 < m) (f : Fin m → α),
      ∃ tl : List α, (List.finRange m).map f = f ⟨0, hm⟩ :: tl
  | m + 1, _, f =>
    ⟨((List.finRange m).map Fin.succ).map f, by rw [List.finRange_succ, List.map_cons]; rfl⟩

private theorem isProlongable_dekkingMorphism {A : Type*} {Q : Type u} {I : Type v} {O : Type w}
    (T : LetterTransducer Q I O) (ψ : WordMorphism A) (τ : A → I)
    {g : A → Q → Q} (hg : pull ψ g = g)
    (hg_walk : ∀ (c : A) (q : Q), g c q = T.walkState q ((ψ.mapLetter c).map τ))
    {a₀ : A} (hψ : ψ.IsProlongable a₀) {u₀ : List A} (hu₀ : ψ.mapLetter a₀ = a₀ :: u₀)
    (q₀ : Q) :
    (dekkingMorphism ψ g).IsProlongable
      ⟨a₀, q₀, ⟨0, by rw [hu₀]; exact Nat.succ_pos _⟩⟩ := by
  have hlen₀ : 0 < (ψ.mapLetter a₀).length := by rw [hu₀]; exact Nat.succ_pos _
  let ahat₀ : DekkingAlphabet Q ψ := ⟨a₀, q₀, ⟨0, hlen₀⟩⟩
  refine ⟨?_, fun n ↦ ?_⟩
  · rw [dekkingMorphism_mapLetter_head ψ g hu₀ q₀,
      show dekkingLiftWord ψ g [a₀] q₀ =
        (List.finRange (ψ.mapLetter a₀).length).map fun idx ↦ (⟨a₀, q₀, idx⟩ : DekkingAlphabet Q ψ)
        by simp [dekkingLiftWord]]
    obtain ⟨tl, htl⟩ := map_finRange_eq_cons hlen₀ (fun idx ↦ (⟨a₀, q₀, idx⟩ : DekkingAlphabet Q ψ))
    rw [htl]
    exact ⟨tl, rfl⟩
  · obtain ⟨m, hm⟩ := hψ.2 n
    have hlen_iter :
        ((dekkingMorphism ψ g).iterWord ahat₀ (m + 1)).length =
          (ψ.iterWord a₀ (m + 1)).length := by
      have hlen_map := congrArg List.length
        (dekkingCoding_map_dekkingLiftWord T ψ τ hg_walk (ψ.iterWord a₀ m) q₀)
      rw [← dekkingMorphism_iterWord_liftWord ψ hg hu₀ q₀ m] at hlen_map
      simpa [WordMorphism.iterWord_succ] using hlen_map
    exact ⟨m + 1, by
      rw [hlen_iter]
      exact lt_of_lt_of_le hm (hψ.iterWord_isPrefix_succ m).length_le⟩

/-- **Dekking's theorem** (1994, finite state space): over a finite state space `Q`,
letter-to-letter transduction preserves morphicity. -/
theorem isMorphic_transduce {Q : Type u} [Finite Q] {I : Type v} {O : Type w}
    (T : LetterTransducer Q I O) (q₀ : Q) {x : ℕ → I} (hx : InfiniteWord.IsMorphic x) :
    InfiniteWord.IsMorphic (T.transduce q₀ x) := by
  obtain ⟨A, _, φ, a₀, hφ, τ, hx_eq⟩ := hx
  -- Step 1: Pass to an idempotent power `ψ := φ^P` (`P ≥ 1`) with `pull ψ g = g`.
  let g₀ : A → Q → Q := fun a q ↦ T.step q (τ a)
  have heval_g₀ : ∀ (w : List A) (q : Q), evalWord g₀ w q = T.walkState q (w.map τ) := fun w q ↦ by
    induction w generalizing q with
    | nil => rfl
    | cons c u ih =>
      change evalWord g₀ u (T.step q (τ c)) = _
      rw [ih]
      rfl
  obtain ⟨P, hP, hiterP⟩ := exists_iterate_two_mul_eq (pull φ) g₀
  let ψ : WordMorphism A := φ.pow P
  let g : A → Q → Q := pull ψ g₀
  have hψ : ψ.IsProlongable a₀ := isProlongable_pow hφ hP
  have hfp : ψ.fixedPoint hψ = φ.fixedPoint hφ := fixedPoint_pow_eq φ hφ hP
  have hg_pull : pull ψ g = g := by
    dsimp [g, ψ]
    rw [pull_pow, pull_pow, ← Function.iterate_add_apply, ← two_mul]
    exact hiterP
  have hg_walk : ∀ (c : A) (q : Q), g c q = T.walkState q ((ψ.mapLetter c).map τ) :=
    fun c q ↦ heval_g₀ (ψ.mapLetter c) q
  -- Step 2: Build the lifted prolongable morphism `dekkingMorphism ψ g` on `DekkingAlphabet Q ψ`.
  obtain ⟨u₀, hu₀⟩ := hψ.1
  have hu₀_eq : ψ.mapLetter a₀ = a₀ :: u₀ := hu₀.symm
  let ahat₀ : DekkingAlphabet Q ψ := ⟨a₀, q₀, ⟨0, by rw [hu₀_eq]; exact Nat.succ_pos _⟩⟩
  let ψhat := dekkingMorphism ψ g
  let τhat := dekkingCoding T ψ τ
  have hψhat : ψhat.IsProlongable ahat₀ :=
    isProlongable_dekkingMorphism T ψ τ hg_pull hg_walk hψ hu₀_eq q₀
  -- Step 3: Identify `T.transduce q₀ x` with `τhat ∘ ψhat.fixedPoint hψhat`.
  have htrans_eq : T.transduce q₀ x = τhat ∘ ψhat.fixedPoint hψhat := by
    funext n
    obtain ⟨m, hm⟩ := hψ.2 n
    have hiter_lift := dekkingMorphism_iterWord_liftWord ψ hg_pull hu₀_eq q₀ m
    have hmap_τhat := dekkingCoding_map_dekkingLiftWord T ψ τ hg_walk (ψ.iterWord a₀ m) q₀
    have hm1_hat : n < (ψhat.iterWord ahat₀ (m + 1)).length := by
      have hlen : (ψhat.iterWord ahat₀ (m + 1)).length = (ψ.iterWord a₀ (m + 1)).length := by
        simpa [ψhat, ahat₀, hiter_lift, WordMorphism.iterWord_succ] using
          congrArg List.length hmap_τhat
      rw [hlen]
      exact lt_of_lt_of_le hm (hψ.iterWord_isPrefix_succ m).length_le
    rw [Function.comp_apply, ← ψhat.getElem_iterWord_eq_fixedPoint hψhat (m + 1) hm1_hat]
    have hget : τhat (ψhat.iterWord ahat₀ (m + 1))[n] =
        ((ψhat.iterWord ahat₀ (m + 1)).map τhat)[n]'(by simpa using hm1_hat) :=
      (List.getElem_map _).symm
    have hpref' : (List.range (ψ.iterWord a₀ (m + 1)).length).map (ψ.fixedPoint hψ) =
        ψ.iterWord a₀ (m + 1) :=
      List.ext_getElem (by simp) fun i _ hi₂ ↦ by
        simp only [List.getElem_map, List.getElem_range]
        exact (ψ.getElem_iterWord_eq_fixedPoint hψ (m + 1) hi₂).symm
    have hout_eq : (ψhat.iterWord ahat₀ (m + 1)).map τhat =
        (List.range (ψ.iterWord a₀ (m + 1)).length).map (T.transduce q₀ x) := by
      rw [hiter_lift, hmap_τhat, ← WordMorphism.iterWord_succ]
      conv_lhs => rw [← hpref', List.map_map]
      rw [show τ ∘ ψ.fixedPoint hψ = x from hx_eq.symm ▸ congrArg (τ ∘ ·) hfp,
        ← T.map_range_transduce]
    rw [hget]
    simp [hout_eq]
  exact htrans_eq ▸ InfiniteWord.IsMorphic.of_finite ψhat hψhat τhat

/-- **Dekking's theorem** (1994): if `T.reachableFrom q₀` is finite and `x` is morphic, then
`T.transduce q₀ x` is morphic. -/
theorem isMorphic_transduce_of_finite_reachable {Q : Type u} {I : Type v} {O : Type w}
    (T : LetterTransducer Q I O) (q₀ : Q) (hfin : (T.reachableFrom q₀).Finite) {x : ℕ → I}
    (hx : InfiniteWord.IsMorphic x) : InfiniteWord.IsMorphic (T.transduce q₀ x) := by
  have := hfin.to_subtype
  rw [← T.transduce_restrictReachable_self q₀ x]
  exact (T.restrictReachable q₀).isMorphic_transduce ⟨q₀, T.self_mem_reachableFrom q₀⟩ hx

end MorphicClosure

end LetterTransducer

section Witnesses

/-- Two-state Boolean parity transducer flipping state on `true` and emitting `!(bne q b)`. -/
def parityTransducer : LetterTransducer Bool Bool Bool :=
  ⟨fun q b ↦ bne q b, fun q b ↦ !(bne q b)⟩

/-- The parity transducer is strongly connected on `Set.univ`. -/
theorem isStronglyConnectedOn_parityTransducer :
    parityTransducer.IsStronglyConnectedOn Set.univ := by
  intro p _ q _
  by_cases hpq : p = q
  · exact ⟨[], hpq⟩
  · exact ⟨[true], by cases p <;> cases q <;> simp at hpq ⊢ <;> rfl⟩

/-- Running `parityTransducer` from `false` on `fun _ ↦ true` produces a `2`-automatic sequence. -/
theorem isAutomatic_parityTransducer_const_true :
    TauCeti.IsAutomatic 2 (parityTransducer.transduce false (fun _ ↦ true)) :=
  parityTransducer.isAutomatic_transduce (by decide) false (TauCeti.isAutomatic_const true)

/-- Running `parityTransducer` from `false` on `fun _ ↦ true` produces a morphic sequence. -/
theorem isMorphic_parityTransducer_const_true :
    InfiniteWord.IsMorphic (parityTransducer.transduce false (fun _ ↦ true)) :=
  InfiniteWord.IsMorphic.of_isAutomatic (by decide) isAutomatic_parityTransducer_const_true

/-- At index `0`, `parityTransducer` from `false` on `fun _ ↦ true` outputs `false`. -/
theorem parityTransducer_transduce_zero :
    parityTransducer.transduce false (fun _ ↦ true) 0 = false := by
  rfl

/-- At index `1`, `parityTransducer` from `false` on `fun _ ↦ true` outputs `true`. -/
theorem parityTransducer_transduce_one :
    parityTransducer.transduce false (fun _ ↦ true) 1 = true := by
  rfl

/-- Infinite-state counter transducer on `ℕ` over `Unit`, incrementing state and outputting `n`. -/
def counterTransducer : LetterTransducer ℕ Unit ℕ :=
  ⟨fun n _ ↦ n + 1, fun n _ ↦ n⟩

@[simp]
private theorem counterTransducer_step (n : ℕ) (u : Unit) :
    counterTransducer.step n u = n + 1 := by
  rfl

@[simp]
private theorem counterTransducer_out (n : ℕ) (u : Unit) :
    counterTransducer.out n u = n := by
  rfl

/-- Along the constant `()` stream from `0`, `counterTransducer` visits state `n` at step `n`. -/
@[simp, grind =]
theorem counterTransducer_stateSeq (n : ℕ) :
    counterTransducer.stateSeq 0 (fun _ ↦ ()) n = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [ih]

/-- Along the constant `()` stream from `0`, `counterTransducer` outputs `n` at index `n`. -/
@[grind =]
theorem counterTransducer_transduce (n : ℕ) :
    counterTransducer.transduce 0 (fun _ ↦ ()) n = n := by
  simp

private theorem range_counterTransducer_transduce :
    Set.range (counterTransducer.transduce 0 (fun _ ↦ ())) = Set.univ := by
  ext n
  simp

/-- Every state in `ℕ` is reachable from `0` in `counterTransducer`. -/
theorem infinite_reachableFrom_counterTransducer :
    (counterTransducer.reachableFrom 0).Infinite := by
  have huniv : counterTransducer.reachableFrom 0 = Set.univ :=
    Set.eq_univ_of_forall fun n ↦ ⟨(List.range n).map (fun _ ↦ ()), counterTransducer_stateSeq n⟩
  exact huniv ▸ Set.infinite_univ

/-- Sharpness of `(T.reachableFrom q₀).Finite` for eventual periodicity. -/
theorem not_isEventuallyPeriodicSeq_counterTransducer_transduce :
    ¬ Function.IsEventuallyPeriodicSeq (counterTransducer.transduce 0 (fun _ ↦ ())) := by
  rw [Function.not_isEventuallyPeriodicSeq_iff]
  exact fun N m hm ↦ ⟨N, le_rfl, by simp; omega⟩

/-- Sharpness of `(T.reachableFrom q₀).Finite` in Allouche–Shallit Theorem 6.9.2. -/
theorem not_isAutomatic_counterTransducer_transduce :
    ¬ TauCeti.IsAutomatic 2 (counterTransducer.transduce 0 (fun _ ↦ ())) := fun ha ↦
  Set.infinite_univ (range_counterTransducer_transduce ▸ ha.finite_range)

/-- Sharpness of `(T.reachableFrom q₀).Finite` in Dekking's theorem. -/
theorem not_isMorphic_counterTransducer_transduce :
    ¬ InfiniteWord.IsMorphic (counterTransducer.transduce 0 (fun _ ↦ ())) := fun hm ↦ by
  obtain ⟨σ, hfin, _, _, _, τ, h⟩ := hm
  have hsub : Set.range (counterTransducer.transduce 0 (fun _ ↦ ())) ⊆ Set.range τ := by
    rintro _ ⟨n, rfl⟩
    exact ⟨_, (congrFun h n).symm⟩
  exact Set.infinite_univ (range_counterTransducer_transduce ▸ (Set.finite_range τ).subset hsub)

end Witnesses

end Computability
