/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.Ramsey.FiniteSums
public import PaperLib.Computability.TuringDegree.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import TauCeti.Computability.RecursiveIn

/-!
# Zero-Jump Joint-Return Extraction and Effective Auslander–Ellis Reduction

This module formalizes the zero-jump joint-return extraction engine and effective Auslander–Ellis
reduction for Hindman's Finite Sums Theorem following Furstenberg and Weiss (1978) and Blass,
Hirst, and Simpson (1987, §3). All definitions and theorems live in
`namespace PaperLib.Computability.TuringDegree.ProximalHindman` and are proved unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

Given a coloring $c : \mathbb{N} \to \alpha$ and a companion sequence $y : \mathbb{N} \to \alpha$
satisfying the joint-return condition `JointReturnProp c y` — asserting that for every threshold
$B$ and prefix length $M$ there exists $n > B$ on whose shifted window $[0, M)$ both $c(n + \cdot)$
and $y(n + \cdot)$ agree with $y$ — the greedy `Nat.find` recurrence (`jointReturnBound` and
`jointReturnSeq`) extracts a strictly increasing sequence $(x_k)_{k \in \mathbb{N}}$ of positive
integers without taking any additional Turing jump over the join of the graphs of $c$ and $y$, and
guarantees that both $c$ and $y$ take the constant value $y(0)$ across all nonempty finite sums of
$\{x_k : k \in \mathbb{N}\}$.

## Main definitions

- `shiftSeq`, `AgreesUpTo`, `IsJointReturnWindow`, `jointReturnWindowBool`, `JointReturnProp`:
  left shift, bounded prefix agreement, bounded joint-return windows, Boolean window test, and
  the unbounded joint-return property.
- `leastJointReturn`, `jointReturnBound`, `jointReturnSeq`: canonical `Nat.find` return-shift
  minimizer and the coupled greedy extraction recurrence $(S_k, x_k)_{k \in \mathbb{N}}$.
- `finColorGraph`: Cantor-paired graph `Set.funGraph fun n ↦ (f n).1` of `f : ℕ → Fin r`.
- `OneSidedReturnProp`, `dyadicSpikeColoring`, `zeroSpikeTarget`: one-sided return predicate and
  the dyadic spike counterexample pair separating one-sided return from joint return.

## Main results

- `shiftSeq_apply`, `agreesUpTo_iff`, `agreesUpTo_refl`, `isJointReturnWindow_iff_agreesUpTo`,
  `jointReturnWindowBool_eq_true_iff`, `exists_jointReturnWindowBool_eq_true`,
  `isJointReturnWindow_leastJointReturn`, `leastJointReturn_le_of_isJointReturnWindow`,
  `jointReturnBound_zero`, `jointReturnBound_succ`: basic window, Boolean, and minimizer laws.
- `isJointReturnWindow_jointReturnSeq`, `jointReturnBound_eq_one_add_sum`,
  `jointReturnBound_lt_seq`, `jointReturnSeq_pos`, `lt_jointReturnSeq_self`,
  `strictMono_jointReturnSeq`, `infinite_range_jointReturnSeq`, `jointReturnSeq_finset_sum_eq`,
  `pos_of_mem_range_jointReturnSeq`, `isHindmanSolution_range_jointReturnSeq`: rapid growth, strict
  monotonicity, simultaneous $(c, y)$-invariance on finite sums, and infinite Hindman solutions.
- `pair_mem_finColorGraph`, `computableIn_val_finColorGraph`, `computableIn_find_nat`,
  `computableIn_join_jointReturnSeq`, `range_jointReturnSeq_turingReducible_join`,
  `exists_isHindmanSolution_turingReducible_of_jointReturn`,
  `finColorGraph_turingReducible_omegaJump_jump`,
  `exists_isHindmanSolution_omegaJump_jump_of_jointReturn`: zero-jump oracle computability over
  `finColorGraph c` joined with `finColorGraph y`, general oracle transfer, and reduction of the
  $(\omega + 1)$-jump upper bound to joint-return existence below $c^{(\omega + 1)}$.
- `exists_isHindmanSolution_computable_of_le_one`, `jointReturnProp_self_of_periodic`,
  `exists_computable_isHindmanSolution_of_periodic`, `oneSidedReturnProp_dyadicSpike`,
  `oneSidedReturnProp_not_jointReturnProp_dyadicSpike`: trivial-palette and periodic base cases,
  and dyadic sharpness.

## References

* H. Furstenberg and B. Weiss, *Topological dynamics and combinatorial number theory*, J. Analyse
  Math. **34** (1978), 61–85.
* A. R. Blass, J. L. Hirst, and S. G. Simpson, *Logical analysis of some theorems of combinatorics
  and topological dynamics*, Contemp. Math. **65** (1987), 125–156, §3.
* [R. I. Soare, *Recursively enumerable sets and degrees*][soare1987] (1987), Perspectives in
  Mathematical Logic, Springer-Verlag, Berlin, doi:10.1007/978-3-662-02460-7, ISBN 3-540-15299-7,
  MR882921.

## Tags

Hindman theorem, Turing degree, joint return, Auslander–Ellis, computable combinatorics
-/

public section

open scoped Computability

namespace PaperLib.Computability.TuringDegree.ProximalHindman

/-! ### 1. Shifted prefix agreement, joint-return windows, and greedy `Nat.find` extraction -/

/-- Left shift of a sequence `f : ℕ → α` by `n` positions, sending `m` to `f (n + m)`. -/
@[expose] def shiftSeq {α : Type*} (n : ℕ) (f : ℕ → α) : ℕ → α :=
  fun m ↦ f (n + m)

/-- Evaluation of `shiftSeq n f` at index `m`. -/
theorem shiftSeq_apply {α : Type*} (n : ℕ) (f : ℕ → α) (m : ℕ) :
    shiftSeq n f m = f (n + m) :=
  rfl

/-- Prefix agreement of two sequences `f g : ℕ → α` on the initial window `{0, …, M - 1}`. -/
@[expose] def AgreesUpTo {α : Type*} (M : ℕ) (f g : ℕ → α) : Prop :=
  ∀ m < M, f m = g m

/-- Pointwise characterization of `AgreesUpTo M f g`. -/
theorem agreesUpTo_iff {α : Type*} {M : ℕ} {f g : ℕ → α} :
    AgreesUpTo M f g ↔ ∀ m < M, f m = g m :=
  Iff.rfl

/-- Reflexivity of bounded prefix agreement `AgreesUpTo M f f`. -/
theorem agreesUpTo_refl {α : Type*} (M : ℕ) (f : ℕ → α) : AgreesUpTo M f f :=
  fun _ _ ↦ rfl

/-- Bounded joint-return window predicate asserting that `n > B` and both `c (n + ·)` and
`y (n + ·)` agree with `y` across `{0, …, M - 1}`. -/
@[expose] def IsJointReturnWindow {α : Type*} (c y : ℕ → α) (B M n : ℕ) : Prop :=
  B < n ∧ (∀ m < M, c (n + m) = y m) ∧ (∀ m < M, y (n + m) = y m)

/-- Equivalence between `IsJointReturnWindow c y B M n` and simultaneous `AgreesUpTo M` of
`shiftSeq n c` and `shiftSeq n y` with `y` above threshold `B`. -/
theorem isJointReturnWindow_iff_agreesUpTo {α : Type*} {c y : ℕ → α} {B M n : ℕ} :
    IsJointReturnWindow c y B M n ↔
      B < n ∧ AgreesUpTo M (shiftSeq n c) y ∧ AgreesUpTo M (shiftSeq n y) y :=
  Iff.rfl

/-- Executable Boolean test deciding `IsJointReturnWindow c y B M n` over `List.range M`. -/
@[expose] def jointReturnWindowBool {α : Type*} [DecidableEq α] (c y : ℕ → α) (B M n : ℕ) : Bool :=
  decide (B < n) &&
    (List.range M).all (fun m ↦ decide (c (n + m) = y m)) &&
    (List.range M).all (fun m ↦ decide (y (n + m) = y m))

/-- The Boolean window check `jointReturnWindowBool c y B M n` evaluates to `true` if and only if
`IsJointReturnWindow c y B M n` holds. -/
@[scoped simp]
theorem jointReturnWindowBool_eq_true_iff {α : Type*} [DecidableEq α]
    (c y : ℕ → α) (B M n : ℕ) :
    jointReturnWindowBool c y B M n = true ↔ IsJointReturnWindow c y B M n := by
  unfold jointReturnWindowBool IsJointReturnWindow
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range]
  exact and_assoc

/-- The Auslander–Ellis joint-return property for a coloring `c : ℕ → α` and companion
`y : ℕ → α`: for every threshold `B` and window length `M`, some shift `n > B` aligns both `c`
and `y` with `y` on `{0, …, M - 1}`. -/
@[expose] def JointReturnProp {α : Type*} (c y : ℕ → α) : Prop :=
  ∀ B M : ℕ, ∃ n : ℕ, IsJointReturnWindow c y B M n

/-- Under `JointReturnProp c y`, for every `B` and `M` there exists `n : ℕ` at which
`jointReturnWindowBool c y B M n = true`. -/
theorem exists_jointReturnWindowBool_eq_true {α : Type*} [DecidableEq α] {c y : ℕ → α}
    (hjr : JointReturnProp c y) (B M : ℕ) :
    ∃ n : ℕ, jointReturnWindowBool c y B M n = true := by
  obtain ⟨n, hn⟩ := hjr B M
  exact ⟨n, (jointReturnWindowBool_eq_true_iff c y B M n).mpr hn⟩

/-- Least shift `n` satisfying `jointReturnWindowBool c y B M n = true`, extracted via `Nat.find`
using standard `Bool` decidability. -/
def leastJointReturn {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) (B M : ℕ) : ℕ :=
  Nat.find (exists_jointReturnWindowBool_eq_true (c := c) (y := y) hjr B M)

/-- The canonical minimizer `leastJointReturn c y hjr B M` satisfies `IsJointReturnWindow`. -/
theorem isJointReturnWindow_leastJointReturn {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) (B M : ℕ) :
    IsJointReturnWindow c y B M (leastJointReturn c y hjr B M) := by
  have hspec := Nat.find_spec (exists_jointReturnWindowBool_eq_true hjr B M)
  exact (jointReturnWindowBool_eq_true_iff c y B M (leastJointReturn c y hjr B M)).mp hspec

/-- Minimality of `leastJointReturn`: every valid joint-return shift `n` for `(B, M)` is at least
`leastJointReturn c y hjr B M`. -/
theorem leastJointReturn_le_of_isJointReturnWindow {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) {B M n : ℕ} (hn : IsJointReturnWindow c y B M n) :
    leastJointReturn c y hjr B M ≤ n := by
  have hbool : jointReturnWindowBool c y B M n = true :=
    (jointReturnWindowBool_eq_true_iff c y B M n).mpr hn
  exact Nat.find_min' (exists_jointReturnWindowBool_eq_true hjr B M) hbool

/-- Cumulative prefix bound `S_k` of the greedy joint-return extraction recurrence, initialized
at `S_0 = 1` and updated by `S_{k + 1} = S_k + x_k` where `x_k` is the least joint-return shift
for `(S_k, S_k)`. -/
@[expose] def jointReturnBound {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let b := jointReturnBound c y hjr k
    b + leastJointReturn c y hjr b b

/-- Greedy joint-return block sequence `x_k`, defined at stage `k` as the least shift satisfying
`IsJointReturnWindow c y S_k S_k` for `S_k = jointReturnBound c y hjr k`. -/
@[expose] def jointReturnSeq {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) (k : ℕ) : ℕ :=
  leastJointReturn c y hjr (jointReturnBound c y hjr k) (jointReturnBound c y hjr k)

/-- Initial condition `S_0 = 1` of `jointReturnBound`. -/
@[scoped simp]
theorem jointReturnBound_zero {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) :
    jointReturnBound c y hjr 0 = 1 :=
  rfl

/-- Step recurrence `S_{k + 1} = S_k + x_k` connecting `jointReturnBound` and `jointReturnSeq`. -/
@[scoped simp]
theorem jointReturnBound_succ {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) (k : ℕ) :
    jointReturnBound c y hjr (k + 1) =
      jointReturnBound c y hjr k + jointReturnSeq c y hjr k :=
  rfl

/-! ### 2. Growth bounds, strict monotonicity, and finite-sums monochromaticity -/

/-- Every extracted term `x_k = jointReturnSeq c y hjr k` satisfies the bounded joint-return
window condition at threshold `S_k` and agreement length `S_k`. -/
theorem isJointReturnWindow_jointReturnSeq {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) (k : ℕ) :
    IsJointReturnWindow c y (jointReturnBound c y hjr k) (jointReturnBound c y hjr k)
      (jointReturnSeq c y hjr k) :=
  isJointReturnWindow_leastJointReturn c y hjr
    (jointReturnBound c y hjr k) (jointReturnBound c y hjr k)

/-- Closed partial-sum formula `S_k = 1 + ∑ j ∈ Finset.range k, x_j` for the cumulative prefix
bound `jointReturnBound`. -/
theorem jointReturnBound_eq_one_add_sum {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) (k : ℕ) :
    jointReturnBound c y hjr k =
      1 + ∑ j ∈ Finset.range k, jointReturnSeq c y hjr j := by
  induction k with
  | zero =>
    simp [jointReturnBound_zero]
  | succ k ih =>
    rw [jointReturnBound_succ, ih, Finset.sum_range_succ, Nat.add_assoc]

/-- At every stage `k`, the extracted shift `x_k` strictly exceeds the cumulative bound `S_k`. -/
theorem jointReturnBound_lt_seq {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) (k : ℕ) :
    jointReturnBound c y hjr k < jointReturnSeq c y hjr k :=
  (isJointReturnWindow_jointReturnSeq c y hjr k).1

private lemma jointReturnBound_pos {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) (k : ℕ) :
    0 < jointReturnBound c y hjr k := by
  rw [jointReturnBound_eq_one_add_sum]
  omega

/-- Every term `x_k` of `jointReturnSeq` is strictly positive. -/
theorem jointReturnSeq_pos {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) (k : ℕ) :
    0 < jointReturnSeq c y hjr k :=
  lt_trans (jointReturnBound_pos c y hjr k) (jointReturnBound_lt_seq c y hjr k)

private lemma lt_jointReturnBound_self {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) (k : ℕ) :
    k < jointReturnBound c y hjr k := by
  induction k with
  | zero =>
    rw [jointReturnBound_zero]
    exact Nat.zero_lt_one
  | succ k ih =>
    have hpos : 0 < jointReturnSeq c y hjr k := jointReturnSeq_pos c y hjr k
    rw [jointReturnBound_succ]
    omega

/-- Every extracted term `x_k` strictly exceeds its stage index `k`. -/
theorem lt_jointReturnSeq_self {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) (k : ℕ) :
    k < jointReturnSeq c y hjr k :=
  lt_trans (lt_jointReturnBound_self c y hjr k) (jointReturnBound_lt_seq c y hjr k)

/-- The greedy return sequence `jointReturnSeq c y hjr` is strictly increasing. -/
theorem strictMono_jointReturnSeq {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) :
    StrictMono (jointReturnSeq c y hjr) := by
  refine strictMono_nat_of_lt_succ fun k ↦ ?_
  have hb_pos : 0 < jointReturnBound c y hjr k := jointReturnBound_pos c y hjr k
  have hlt_next : jointReturnBound c y hjr (k + 1) < jointReturnSeq c y hjr (k + 1) :=
    jointReturnBound_lt_seq c y hjr (k + 1)
  rw [jointReturnBound_succ] at hlt_next
  omega

/-- The range of `jointReturnSeq c y hjr` is an infinite subset of `ℕ`. -/
theorem infinite_range_jointReturnSeq {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) :
    (Set.range (jointReturnSeq c y hjr)).Infinite :=
  Set.infinite_range_of_injective (strictMono_jointReturnSeq c y hjr).injective

private lemma jointReturnSeq_sum_card_eq {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) :
    ∀ (n : ℕ) {I : Finset ℕ}, I.card = n → I.Nonempty →
      c (∑ k ∈ I, jointReturnSeq c y hjr k) = y 0 ∧
        y (∑ k ∈ I, jointReturnSeq c y hjr k) = y 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro I hcard hI
    -- Step 1: peel off the largest index `kMax = I.max' hI` from `I`.
    let kMax : ℕ := I.max' hI
    let I' : Finset ℕ := I.erase kMax
    have hkMax : kMax ∈ I := Finset.max'_mem I hI
    have hsplit :
        ∑ k ∈ I, jointReturnSeq c y hjr k =
          jointReturnSeq c y hjr kMax + ∑ j ∈ I', jointReturnSeq c y hjr j :=
      (Finset.add_sum_erase I (jointReturnSeq c y hjr) hkMax).symm
    have hwin := isJointReturnWindow_jointReturnSeq c y hjr kMax
    -- Step 2: evaluate both `c` and `y` via the joint-return window at `kMax`.
    rcases I'.eq_empty_or_nonempty with hEmpty | hNe
    · have hsum_zero : ∑ j ∈ I', jointReturnSeq c y hjr j = 0 := by
        rw [hEmpty, Finset.sum_empty]
      have hb_pos : 0 < jointReturnBound c y hjr kMax := jointReturnBound_pos c y hjr kMax
      have hc0 : c (jointReturnSeq c y hjr kMax + 0) = y 0 := hwin.2.1 0 hb_pos
      have hy0 : y (jointReturnSeq c y hjr kMax + 0) = y 0 := hwin.2.2 0 hb_pos
      rw [hsplit, hsum_zero]
      exact ⟨hc0, hy0⟩
    · have hcard_lt : I'.card < n := by
        rw [← hcard]
        exact Finset.card_erase_lt_of_mem hkMax
      have hsub_ih := ih I'.card hcard_lt rfl hNe
      have hsub_range : I' ⊆ Finset.range kMax := by
        intro j hj
        have hj_erase := Finset.mem_erase.mp hj
        have hj_le : j ≤ kMax := Finset.le_max' I j hj_erase.2
        exact Finset.mem_range.mpr (lt_of_le_of_ne hj_le hj_erase.1)
      have hsum_le :
          ∑ j ∈ I', jointReturnSeq c y hjr j ≤
            ∑ j ∈ Finset.range kMax, jointReturnSeq c y hjr j :=
        Finset.sum_le_sum_of_subset hsub_range
      have hsum_lt :
          ∑ j ∈ I', jointReturnSeq c y hjr j < jointReturnBound c y hjr kMax := by
        rw [jointReturnBound_eq_one_add_sum]
        omega
      have hc_step :
          c (jointReturnSeq c y hjr kMax + ∑ j ∈ I', jointReturnSeq c y hjr j) = y 0 := by
        rw [hwin.2.1 _ hsum_lt, hsub_ih.2]
      have hy_step :
          y (jointReturnSeq c y hjr kMax + ∑ j ∈ I', jointReturnSeq c y hjr j) = y 0 := by
        rw [hwin.2.2 _ hsum_lt, hsub_ih.2]
      rw [hsplit]
      exact ⟨hc_step, hy_step⟩

/-- **Simultaneous finite-sums invariance**: for every nonempty finite index set `I : Finset ℕ`,
both `c` and `y` evaluate to `y 0` at `∑ k ∈ I, jointReturnSeq c y hjr k`. -/
theorem jointReturnSeq_finset_sum_eq {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) {I : Finset ℕ} (hI : I.Nonempty) :
    c (∑ k ∈ I, jointReturnSeq c y hjr k) = y 0 ∧
      y (∑ k ∈ I, jointReturnSeq c y hjr k) = y 0 :=
  jointReturnSeq_sum_card_eq c y hjr I.card rfl hI

/-- Every element in `Set.range (jointReturnSeq c y hjr)` is strictly positive. -/
theorem pos_of_mem_range_jointReturnSeq {α : Type*} [DecidableEq α] (c y : ℕ → α)
    (hjr : JointReturnProp c y) :
    ∀ a ∈ Set.range (jointReturnSeq c y hjr), 0 < a := by
  rintro a ⟨k, rfl⟩
  exact jointReturnSeq_pos c y hjr k

/-- **Joint-Return Hindman Solution Theorem**: for any palette size `r : ℕ`, coloring
`c : ℕ → Fin r`, companion `y : ℕ → Fin r`, and `hjr : JointReturnProp c y`, the range
`Set.range (jointReturnSeq c y hjr)` is an infinite Hindman solution for `c`. -/
theorem isHindmanSolution_range_jointReturnSeq {r : ℕ} (c y : ℕ → Fin r)
    (hjr : JointReturnProp c y) :
    Combinatorics.IsHindmanSolution c (Set.range (jointReturnSeq c y hjr)) := by
  refine Combinatorics.isHindmanSolution_iff.mpr
    ⟨infinite_range_jointReturnSeq c y hjr, y 0, fun z hz ↦ ?_⟩
  obtain ⟨F, hFH, hne, rfl⟩ := Set.mem_finiteSums_iff.mp hz
  classical
  let x : ℕ → ℕ := jointReturnSeq c y hjr
  let idx : ℕ → ℕ := fun a ↦ if ha : a ∈ Set.range x then ha.choose else 0
  have hidx_spec : ∀ a ∈ F, x (idx a) = a := by
    intro a haF
    have haH : a ∈ Set.range x := hFH haF
    dsimp only [idx]
    split_ifs
    exact haH.choose_spec
  have hidx_inj : Set.InjOn idx F := by
    intro a₁ ha₁ a₂ ha₂ heq
    rw [← hidx_spec a₁ ha₁, ← hidx_spec a₂ ha₂, heq]
  have hsum_eq : ∑ a ∈ F, a = ∑ k ∈ F.image idx, x k := by
    rw [Finset.sum_image hidx_inj]
    exact Finset.sum_congr rfl fun a ha ↦ (hidx_spec a ha).symm
  rw [hsum_eq]
  exact (jointReturnSeq_finset_sum_eq c y hjr (hne.image idx)).1

/-! ### 3. Zero-jump Turing reducibility over `C₀ ⊕ Y` and $(\omega + 1)$-jump reduction -/

/-- Cantor-paired graph `Set.funGraph (fun n ↦ (f n).1)` of a finite-palette sequence
`f : ℕ → Fin r`. -/
@[expose] def finColorGraph {r : ℕ} (f : ℕ → Fin r) : Set ℕ :=
  Set.funGraph fun n ↦ (f n).1

/-- A Cantor pair `Nat.pair n v` belongs to `finColorGraph f` if and only if `v = (f n).1`. -/
@[scoped simp]
theorem pair_mem_finColorGraph {r : ℕ} (f : ℕ → Fin r) (n v : ℕ) :
    Nat.pair n v ∈ finColorGraph f ↔ v = (f n).1 :=
  Set.pair_mem_funGraph (fun m ↦ (f m).1) n v

/-- The underlying value function `n ↦ (f n).1` of `f : ℕ → Fin r` is computable in the oracle
`(finColorGraph f).oracle`. -/
theorem computableIn_val_finColorGraph {r : ℕ} (f : ℕ → Fin r) :
    ComputableIn {(finColorGraph f).oracle} (fun n ↦ (f n).1) :=
  Set.turingReducible_oracle_funGraph fun n ↦ (f n).1

/-- **Oracle-relative `Nat.find` closure**: if a total Boolean relation `p` on `ℕ × ℕ` is
computable in `O` and for every `a : ℕ` there exists `n : ℕ` with `p a n = true`, then
`a ↦ Nat.find (hex a)` is computable in `O`. -/
theorem computableIn_find_nat {O : Set (ℕ →. ℕ)} {p : ℕ → ℕ → Bool}
    (hp : ComputableIn₂ O p) (hex : ∀ a : ℕ, ∃ n : ℕ, p a n = true) :
    ComputableIn O (fun a ↦ Nat.find (hex a)) := by
  have hcond_prim : Primrec (fun b : Bool ↦ cond b (0 : ℕ) 1) :=
    Primrec.cond Primrec.id (Primrec.const 0) (Primrec.const 1)
  have hinv : ComputableIn₂ O (fun a n : ℕ ↦ cond (p a n) (0 : ℕ) 1) :=
    hcond_prim.computableIn.comp hp
  have hinv_nat : Nat.RecursiveIn O
      (fun q : ℕ ↦ Part.some (cond (p q.unpair.1 q.unpair.2) (0 : ℕ) 1)) :=
    ComputableIn₂.iff_nat.mp hinv
  refine RecursiveIn.iff_nat.mpr (hinv_nat.rfind.of_eq_tot fun a ↦ ?_)
  refine Nat.mem_rfind.mpr ⟨?_, fun {m} hm ↦ ?_⟩
  · have htrue : p a (Nat.find (hex a)) = true := Nat.find_spec (hex a)
    simp [htrue]
  · have hnot : p a m ≠ true := Nat.find_min (hex a) hm
    have hfalse : p a m = false := Bool.eq_false_iff.mpr hnot
    simp [hfalse]

private lemma computableIn_range_all {α : Type*} [Primcodable α] {O : Set (ℕ →. ℕ)}
    {g : α → ℕ} {p : α → ℕ → Bool} (hg : ComputableIn O g) (hp : ComputableIn₂ O p) :
    ComputableIn O (fun a : α ↦ (List.range (g a)).all (p a)) := by
  have hmap : ComputableIn O (fun a : α ↦ (List.range (g a)).map (p a)) :=
    (ComputableIn₂.list_range_map hp).comp (Primrec.id.computableIn.pair hg)
  have hall_id : Primrec (fun bs : List Bool ↦ bs.all id) :=
    Primrec.list_all Primrec.id Primrec₂.right
  refine (hall_id.computableIn.comp hmap).of_eq fun a ↦ ?_
  simp [List.all_map]

private lemma computableIn_shiftEqBool {r : ℕ} {O : Set (ℕ →. ℕ)} {f g : ℕ → Fin r}
    (hf : ComputableIn O fun n ↦ (f n).1) (hg : ComputableIn O fun n ↦ (g n).1) :
    ComputableIn₂ O (fun p : ℕ × ℕ ↦ fun m : ℕ ↦ decide (f (p.2 + m) = g m)) := by
  have hshift_idx : ComputableIn O (fun q : (ℕ × ℕ) × ℕ ↦ q.1.2 + q.2) :=
    (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd).computableIn
  have hraw : ComputableIn O
      (fun q : (ℕ × ℕ) × ℕ ↦ decide ((f (q.1.2 + q.2)).1 = (g q.2).1)) :=
    Primrec.eq.decide.computableIn.comp
      ((hf.comp hshift_idx).pair (hg.comp Primrec.snd.computableIn))
  refine hraw.of_eq fun q ↦ ?_
  simp [Fin.ext_iff]

private lemma computableIn₂_leastJointReturn_join {r : ℕ} (c y : ℕ → Fin r)
    (hjr : JointReturnProp c y) :
    ComputableIn₂ {((finColorGraph c).join (finColorGraph y)).oracle}
      (leastJointReturn c y hjr) := by
  let J : Set ℕ := (finColorGraph c).join (finColorGraph y)
  -- Step 1: recover `c` and `y` values from the parity join `J` and test prefix agreement.
  have hc_val : ComputableIn {J.oracle} (fun n ↦ (c n).1) :=
    ComputableIn.mono_oracle Set.turingReducible_join_left (computableIn_val_finColorGraph c)
  have hy_val : ComputableIn {J.oracle} (fun n ↦ (y n).1) :=
    ComputableIn.mono_oracle Set.turingReducible_join_right (computableIn_val_finColorGraph y)
  have hM_proj : ComputableIn {J.oracle} (fun p : ℕ × ℕ ↦ p.1.unpair.2) :=
    (Primrec.snd.comp (Primrec.unpair.comp Primrec.fst)).computableIn
  have hall_c : ComputableIn {J.oracle}
      (fun p : ℕ × ℕ ↦
        (List.range p.1.unpair.2).all (fun m ↦ decide (c (p.2 + m) = y m))) :=
    computableIn_range_all hM_proj (computableIn_shiftEqBool hc_val hy_val)
  have hall_y : ComputableIn {J.oracle}
      (fun p : ℕ × ℕ ↦
        (List.range p.1.unpair.2).all (fun m ↦ decide (y (p.2 + m) = y m))) :=
    computableIn_range_all hM_proj (computableIn_shiftEqBool hy_val hy_val)
  have hgt_B : ComputableIn {J.oracle} (fun p : ℕ × ℕ ↦ decide (p.1.unpair.1 < p.2)) :=
    (Primrec.nat_lt.decide.comp
      (Primrec.fst.comp (Primrec.unpair.comp Primrec.fst)) Primrec.snd).computableIn
  -- Step 2: assemble `jointReturnWindowBool` and apply `computableIn_find_nat`.
  have hwin_pair : ComputableIn₂ {J.oracle}
      (fun u n : ℕ ↦ jointReturnWindowBool c y u.unpair.1 u.unpair.2 n) :=
    (Primrec.and.computableIn.comp
      ((Primrec.and.computableIn.comp (hgt_B.pair hall_c)).pair hall_y)).of_eq
      fun _ ↦ rfl
  have hex_pair : ∀ u : ℕ,
      ∃ n : ℕ, jointReturnWindowBool c y u.unpair.1 u.unpair.2 n = true :=
    fun u ↦ exists_jointReturnWindowBool_eq_true hjr u.unpair.1 u.unpair.2
  have hfind_pair : ComputableIn {J.oracle} (fun u : ℕ ↦ Nat.find (hex_pair u)) :=
    computableIn_find_nat hwin_pair hex_pair
  have heq_find : ∀ p : ℕ × ℕ,
      Nat.find (hex_pair (Nat.pair p.1 p.2)) = leastJointReturn c y hjr p.1 p.2 := by
    intro p
    apply Nat.find_congr'
    intro n
    rw [Nat.unpair_pair]
  exact (hfind_pair.comp Primrec₂.natPair.computableIn).of_eq fun p ↦
    congr_arg Part.some (heq_find p)

/-- **Zero-jump computability of `jointReturnSeq`**: for `c y : ℕ → Fin r` and
`hjr : JointReturnProp c y`, the greedy sequence `jointReturnSeq c y hjr` is computable in the
parity join `(finColorGraph c).join (finColorGraph y)`. -/
theorem computableIn_join_jointReturnSeq {r : ℕ} (c y : ℕ → Fin r)
    (hjr : JointReturnProp c y) :
    ComputableIn {((finColorGraph c).join (finColorGraph y)).oracle}
      (jointReturnSeq c y hjr) := by
  let J : Set ℕ := (finColorGraph c).join (finColorGraph y)
  have hleast : ComputableIn₂ {J.oracle} (leastJointReturn c y hjr) :=
    computableIn₂_leastJointReturn_join c y hjr
  have hb_proj : ComputableIn {J.oracle} (fun p : ℕ × (ℕ × ℕ) ↦ p.2.2) :=
    (Primrec.snd.comp Primrec.snd).computableIn
  have hstep : ComputableIn₂ {J.oracle}
      (fun (_ : ℕ) (q : ℕ × ℕ) ↦ q.2 + leastJointReturn c y hjr q.2 q.2) :=
    Primrec.nat_add.computableIn.comp (hb_proj.pair (hleast.comp (hb_proj.pair hb_proj)))
  have hbound_rec : ComputableIn {J.oracle}
      (fun k : ℕ ↦ Nat.rec (motive := fun _ ↦ ℕ) 1
        (fun _ b ↦ b + leastJointReturn c y hjr b b) k) :=
    ComputableIn.nat_rec Primrec.id.computableIn (Primrec.const 1).computableIn hstep
  have hrec_eq : ∀ k : ℕ,
      Nat.rec (motive := fun _ ↦ ℕ) 1 (fun _ b ↦ b + leastJointReturn c y hjr b b) k =
        jointReturnBound c y hjr k := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih =>
      dsimp only
      rw [ih]
      rfl
  have hbound : ComputableIn {J.oracle} (jointReturnBound c y hjr) :=
    hbound_rec.of_eq fun k ↦ congr_arg Part.some (hrec_eq k)
  exact (hleast.comp (hbound.pair hbound)).of_eq fun _ ↦ rfl

/-- The oracle of `Set.range (jointReturnSeq c y hjr)` is Turing reducible directly to the parity
join `((finColorGraph c).join (finColorGraph y)).oracle` without taking any jump. -/
theorem range_jointReturnSeq_turingReducible_join {r : ℕ} (c y : ℕ → Fin r)
    (hjr : JointReturnProp c y) :
    (Set.range (jointReturnSeq c y hjr)).oracle ≤ᵀ
      ((finColorGraph c).join (finColorGraph y)).oracle := by
  let J : Set ℕ := (finColorGraph c).join (finColorGraph y)
  let x : ℕ → ℕ := jointReturnSeq c y hjr
  rw [Set.turingReducible_iff_computableIn_indicator]
  -- Step 1: check `x k = a` across `k < a + 1` in `J.oracle` using `k < x k`.
  have hx : ComputableIn {J.oracle} x := computableIn_join_jointReturnSeq c y hjr
  have hneq : ComputableIn₂ {J.oracle} (fun a k : ℕ ↦ decide (x k ≠ a)) :=
    (Primrec.not.comp Primrec.eq.decide).computableIn.comp
      ((hx.comp Primrec.snd.computableIn).pair Primrec.fst.computableIn)
  have hall_neq : ComputableIn {J.oracle}
      (fun a : ℕ ↦ (List.range (a + 1)).all (fun k ↦ decide (x k ≠ a))) :=
    computableIn_range_all Primrec.succ.computableIn hneq
  have hflip : Primrec (fun b : Bool ↦ cond (!b) (1 : ℕ) 0) :=
    Primrec.cond Primrec.not (Primrec.const 1) (Primrec.const 0)
  -- Step 2: identify the bounded search output with `(Set.range x).indicator 1 a`.
  have hind_eq : ∀ a : ℕ,
      cond (!((List.range (a + 1)).all (fun j ↦ decide (x j ≠ a)))) (1 : ℕ) 0 =
        (Set.range x).indicator (1 : ℕ → ℕ) a := by
    intro a
    by_cases hmem : a ∈ Set.range x
    · rcases hmem with ⟨k, hxk⟩
      have hmem' : a ∈ Set.range x := ⟨k, hxk⟩
      have hk_lt : k < a + 1 := by
        have hk_le : k < x k := lt_jointReturnSeq_self c y hjr k
        omega
      have hall_false : (List.range (a + 1)).all (fun j ↦ decide (x j ≠ a)) = false := by
        refine List.all_eq_false.mpr ⟨k, List.mem_range.mpr hk_lt, ?_⟩
        simp [hxk]
      rw [hall_false, Set.indicator_of_mem hmem']
      rfl
    · have hall_true : (List.range (a + 1)).all (fun j ↦ decide (x j ≠ a)) = true := by
        refine List.all_eq_true.mpr fun j _ ↦ ?_
        exact decide_eq_true (fun hxj ↦ hmem ⟨j, hxj⟩)
      rw [hall_true, Set.indicator_of_notMem hmem]
      rfl
  exact (hflip.computableIn.comp hall_neq).of_eq fun a ↦ congr_arg Part.some (hind_eq a)

/-- **General Oracle Transfer Theorem**: if both `finColorGraph c` and `finColorGraph y` are
Turing reducible to an oracle `Z : Set ℕ` and `JointReturnProp c y` holds, then `c` admits an
infinite positive Hindman solution Turing reducible to `Z`. -/
theorem exists_isHindmanSolution_turingReducible_of_jointReturn {r : ℕ} (c y : ℕ → Fin r)
    {Z : Set ℕ} (hc : (finColorGraph c).oracle ≤ᵀ Z.oracle)
    (hy : (finColorGraph y).oracle ≤ᵀ Z.oracle) (hjr : JointReturnProp c y) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      H.oracle ≤ᵀ Z.oracle := by
  refine ⟨Set.range (jointReturnSeq c y hjr), pos_of_mem_range_jointReturnSeq c y hjr,
    isHindmanSolution_range_jointReturnSeq c y hjr, ?_⟩
  exact (range_jointReturnSeq_turingReducible_join c y hjr).trans (Set.join_turingReducible hc hy)

/-- For every coloring `c : ℕ → Fin r`, the graph `finColorGraph c` is Turing reducible to its
$(\omega + 1)$-jump `(finColorGraph c).omegaJump.jump`. -/
theorem finColorGraph_turingReducible_omegaJump_jump {r : ℕ} (c : ℕ → Fin r) :
    (finColorGraph c).oracle ≤ᵀ (finColorGraph c).omegaJump.jump.oracle := by
  have h0 : (Set.jump^[0] (finColorGraph c)).oracle ≤ᵀ (finColorGraph c).omegaJump.oracle :=
    (finColorGraph c).turingReducible_iterate_jump_omegaJump 0
  rw [Function.iterate_zero_apply] at h0
  exact h0.trans (finColorGraph c).omegaJump.turingReducible_jump

/-- **Effective Auslander–Ellis Reduction for the $(\omega + 1)$-Jump Upper Bound**: if `c`
admits a companion `y : ℕ → Fin r` satisfying `JointReturnProp c y` whose graph is Turing
reducible to `(Set.funGraph fun n ↦ (c n).1).omegaJump.jump`, then `c` admits an infinite
positive Hindman solution Turing reducible to `(Set.funGraph fun n ↦ (c n).1).omegaJump.jump`. -/
theorem exists_isHindmanSolution_omegaJump_jump_of_jointReturn {r : ℕ} (c : ℕ → Fin r)
    (hy : ∃ y : ℕ → Fin r, JointReturnProp c y ∧
      (Set.funGraph fun n ↦ (y n).1).oracle ≤ᵀ
        (Set.funGraph fun n ↦ (c n).1).omegaJump.jump.oracle) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      H.oracle ≤ᵀ (Set.funGraph fun n ↦ (c n).1).omegaJump.jump.oracle := by
  obtain ⟨y, hjr, hy_red⟩ := hy
  exact exists_isHindmanSolution_turingReducible_of_jointReturn c y
    (finColorGraph_turingReducible_omegaJump_jump c) hy_red hjr

/-! ### 4. Trivial-palette and periodic base cases, step states, and one-sided sharpness -/

/-- For palette sizes `r ≤ 1`, every coloring `c : ℕ → Fin r` admits a computable infinite
positive Hindman solution. -/
theorem exists_isHindmanSolution_computable_of_le_one {r : ℕ} (hr : r ≤ 1)
    (c : ℕ → Fin r) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      ComputablePred (· ∈ H) := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hr with rfl | rfl
  · exact (c 0).elim0
  · let H : Set ℕ := {x : ℕ | 0 < x}
    have hHc : Hᶜ = {0} := by
      ext x
      simp [H, Nat.pos_iff_ne_zero]
    have hinf : H.Infinite :=
      Set.infinite_of_forall_exists_gt fun n ↦ ⟨n + 1, Nat.succ_pos n, Nat.lt_succ_self n⟩
    have hcomp : ComputablePred (· ∈ H) :=
      Set.computablePred_of_cofinite (hHc ▸ Set.finite_singleton 0)
    refine ⟨H, fun _ hx ↦ hx,
      Combinatorics.isHindmanSolution_iff.mpr
        ⟨hinf, ⟨0, Nat.zero_lt_one⟩, fun x _ ↦ ?_⟩,
      hcomp⟩
    exact Fin.ext (Nat.lt_one_iff.mp (c x).isLt)

/-- Every `p`-periodic sequence `c : ℕ → α` with positive period `0 < p` satisfies the
self-return property `JointReturnProp c c`. -/
theorem jointReturnProp_self_of_periodic {α : Type*} {c : ℕ → α} {p : ℕ}
    (hp : 0 < p) (hper : ∀ n : ℕ, c (n + p) = c n) :
    JointReturnProp c c := by
  have hmul : ∀ k m : ℕ, c (k * p + m) = c m := by
    intro k
    induction k with
    | zero =>
      intro m
      simp
    | succ k ih =>
      intro m
      have hcalc : (k + 1) * p + m = k * p + m + p := by
        rw [Nat.add_one_mul]
        omega
      rw [hcalc, hper (k * p + m), ih m]
  intro B M
  refine ⟨(B + 1) * p, ?_, ?_, ?_⟩
  · have hle : B + 1 ≤ (B + 1) * p := Nat.le_mul_of_pos_right (B + 1) hp
    omega
  · intro m _
    exact hmul (B + 1) m
  · intro m _
    exact hmul (B + 1) m

/-- Every computable periodic coloring `c : ℕ → Fin r` with positive period `0 < p` admits a
computable infinite positive Hindman solution via zero-jump joint-return extraction. -/
theorem exists_computable_isHindmanSolution_of_periodic {r : ℕ} (c : ℕ → Fin r) {p : ℕ}
    (hp : 0 < p) (hper : ∀ n : ℕ, c (n + p) = c n) (hc : Computable fun n ↦ (c n).1) :
    ∃ H : Set ℕ, (∀ x ∈ H, 0 < x) ∧ Combinatorics.IsHindmanSolution c H ∧
      ComputablePred (· ∈ H) := by
  have hc_emp : (finColorGraph c).oracle ≤ᵀ (∅ : Set ℕ).oracle :=
    (Set.oracle_funGraph_turingReducible (fun n ↦ (c n).1)).trans hc.partrec.turingReducible
  obtain ⟨H, hpos, hsol, hred⟩ :=
    exists_isHindmanSolution_turingReducible_of_jointReturn c c hc_emp hc_emp
      (jointReturnProp_self_of_periodic hp hper)
  exact ⟨H, hpos, hsol, (Set.turingReducible_empty_iff H).mp hred⟩

private def parityColoring (n : ℕ) : Fin 2 :=
  ⟨n % 2, Nat.mod_lt n Nat.zero_lt_two⟩

private lemma parityColoring_add_two (n : ℕ) : parityColoring (n + 2) = parityColoring n := by
  apply Fin.ext
  dsimp only [parityColoring]
  omega

private lemma jointReturnProp_parityColoring :
    JointReturnProp parityColoring parityColoring :=
  jointReturnProp_self_of_periodic Nat.zero_lt_two parityColoring_add_two

private lemma leastJointReturn_parityColoring_eq (B : ℕ) (hB : B % 2 = 1) :
    leastJointReturn parityColoring parityColoring jointReturnProp_parityColoring B B =
      B + 1 := by
  apply Nat.le_antisymm
  · refine leastJointReturn_le_of_isJointReturnWindow parityColoring parityColoring
      jointReturnProp_parityColoring ⟨by omega, ?_, ?_⟩ <;>
    · intro m _
      apply Fin.ext
      dsimp only [parityColoring]
      omega
  · have hgt : B < leastJointReturn parityColoring parityColoring
        jointReturnProp_parityColoring B B :=
      (isJointReturnWindow_leastJointReturn parityColoring parityColoring
        jointReturnProp_parityColoring B B).1
    omega

example :
    jointReturnBound parityColoring parityColoring jointReturnProp_parityColoring 0 = 1 ∧
      jointReturnSeq parityColoring parityColoring jointReturnProp_parityColoring 0 = 2 ∧
      jointReturnBound parityColoring parityColoring jointReturnProp_parityColoring 1 = 3 ∧
      jointReturnSeq parityColoring parityColoring jointReturnProp_parityColoring 1 = 4 ∧
      jointReturnBound parityColoring parityColoring jointReturnProp_parityColoring 2 = 7 := by
  have hb0 :
      jointReturnBound parityColoring parityColoring jointReturnProp_parityColoring 0 = 1 :=
    jointReturnBound_zero parityColoring parityColoring jointReturnProp_parityColoring
  have hx0 :
      jointReturnSeq parityColoring parityColoring jointReturnProp_parityColoring 0 = 2 := by
    dsimp only [jointReturnSeq]
    rw [hb0]
    exact leastJointReturn_parityColoring_eq 1 rfl
  have hb1 :
      jointReturnBound parityColoring parityColoring jointReturnProp_parityColoring 1 = 3 := by
    rw [jointReturnBound_succ, hb0, hx0]
  have hx1 :
      jointReturnSeq parityColoring parityColoring jointReturnProp_parityColoring 1 = 4 := by
    dsimp only [jointReturnSeq]
    rw [hb1]
    exact leastJointReturn_parityColoring_eq 3 rfl
  have hb2 :
      jointReturnBound parityColoring parityColoring jointReturnProp_parityColoring 2 = 7 := by
    rw [jointReturnBound_succ, hb1, hx1]
  exact ⟨hb0, hx0, hb1, hx1, hb2⟩

/-- Weakened one-sided return property retaining `AgreesUpTo M (shiftSeq n c) y` above every
threshold `B` while omitting the self-return condition `AgreesUpTo M (shiftSeq n y) y`. -/
@[expose] def OneSidedReturnProp {α : Type*} (c y : ℕ → α) : Prop :=
  ∀ B M : ℕ, ∃ n : ℕ, B < n ∧ AgreesUpTo M (shiftSeq n c) y

/-- Dyadic spike `2`-coloring sending positive powers of `2` to color `0` and all other natural
numbers to color `1`. -/
@[expose] def dyadicSpikeColoring (n : ℕ) : Fin 2 :=
  if (List.range (n + 1)).any (fun k ↦ decide (1 ≤ k ∧ n = 2 ^ k)) = true then
    ⟨0, Nat.zero_lt_two⟩
  else
    ⟨1, Nat.one_lt_two⟩

/-- Isolated-zero target sequence sending `0` to `0` and every `m ≥ 1` to `1`. -/
@[expose] def zeroSpikeTarget (m : ℕ) : Fin 2 :=
  if m = 0 then ⟨0, Nat.zero_lt_two⟩ else ⟨1, Nat.one_lt_two⟩

private lemma any_range_pow_two_eq_true_iff (n : ℕ) :
    (List.range (n + 1)).any (fun k ↦ decide (1 ≤ k ∧ n = 2 ^ k)) = true ↔
      ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  rw [List.any_eq_true]
  constructor
  · rintro ⟨k, -, hk⟩
    exact ⟨k, decide_eq_true_eq.mp hk⟩
  · rintro ⟨k, hk1, rfl⟩
    refine ⟨k, List.mem_range.mpr ?_, decide_eq_true ⟨hk1, rfl⟩⟩
    have hlt : k < 2 ^ k := Nat.lt_two_pow_self
    omega

private lemma any_range_pow_two_add_eq_false {k m : ℕ} (hm_pos : 0 < m) (hm_lt : m < 2 ^ k) :
    (List.range (2 ^ k + m + 1)).any
        (fun r ↦ decide (1 ≤ r ∧ 2 ^ k + m = 2 ^ r)) = false := by
  apply Bool.eq_false_iff.mpr
  intro htrue
  obtain ⟨r, -, heq⟩ := (any_range_pow_two_eq_true_iff (2 ^ k + m)).mp htrue
  rcases le_or_gt r k with hr_le | hr_gt
  · have hpow_le : 2 ^ r ≤ 2 ^ k := Nat.pow_le_pow_right Nat.zero_lt_two hr_le
    omega
  · have hpow_ge : 2 ^ (k + 1) ≤ 2 ^ r := Nat.pow_le_pow_right Nat.zero_lt_two hr_gt
    rw [Nat.pow_succ] at hpow_ge
    omega

private lemma dyadicSpikeColoring_eq_zero_iff (n : ℕ) :
    dyadicSpikeColoring n = ⟨0, Nat.zero_lt_two⟩ ↔ ∃ k : ℕ, 1 ≤ k ∧ n = 2 ^ k := by
  dsimp only [dyadicSpikeColoring]
  by_cases h : (List.range (n + 1)).any (fun k ↦ decide (1 ≤ k ∧ n = 2 ^ k)) = true
  · simp only [h, ↓reduceIte, true_iff]
    exact (any_range_pow_two_eq_true_iff n).mp h
  · simp only [h]
    constructor
    · intro hval
      exact absurd (congr_arg Fin.val hval) (by decide)
    · intro hex
      exact absurd ((any_range_pow_two_eq_true_iff n).mpr hex) h

example : dyadicSpikeColoring 2 = ⟨0, Nat.zero_lt_two⟩ :=
  rfl

private lemma zeroSpikeTarget_zero : zeroSpikeTarget 0 = ⟨0, Nat.zero_lt_two⟩ :=
  rfl

/-- The dyadic spike pair `(dyadicSpikeColoring, zeroSpikeTarget)` satisfies
`OneSidedReturnProp`. -/
theorem oneSidedReturnProp_dyadicSpike :
    OneSidedReturnProp dyadicSpikeColoring zeroSpikeTarget := by
  intro B M
  let k : ℕ := B + M + 1
  refine ⟨2 ^ k, ?_, ?_⟩
  · have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
    omega
  · intro m hm
    by_cases hm0 : m = 0
    · subst hm0
      rw [shiftSeq_apply, Nat.add_zero, zeroSpikeTarget_zero]
      exact (dyadicSpikeColoring_eq_zero_iff (2 ^ k)).mpr ⟨k, by omega, rfl⟩
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
      have hk_lt : k < 2 ^ k := Nat.lt_two_pow_self
      have hm_pow : m < 2 ^ k := by omega
      have hp2 :
          (List.range (2 ^ k + m + 1)).any
            (fun r ↦ decide (1 ≤ r ∧ 2 ^ k + m = 2 ^ r)) = false :=
        any_range_pow_two_add_eq_false hm_pos hm_pow
      rw [shiftSeq_apply]
      dsimp only [dyadicSpikeColoring, zeroSpikeTarget]
      rw [hp2]
      simp [hm0]

/-- **Sharpness of the Self-Return Clause in `JointReturnProp`**: the pair
`(dyadicSpikeColoring, zeroSpikeTarget)` satisfies `OneSidedReturnProp` yet violates
`JointReturnProp`, and no infinite subset `H ⊆ ℕ` achieves constant color `zeroSpikeTarget 0` on
`H.finiteSums`. -/
theorem oneSidedReturnProp_not_jointReturnProp_dyadicSpike :
    OneSidedReturnProp dyadicSpikeColoring zeroSpikeTarget ∧
      ¬ JointReturnProp dyadicSpikeColoring zeroSpikeTarget ∧
      ¬ ∃ H : Set ℕ, H.Infinite ∧
        ∀ x ∈ H.finiteSums, dyadicSpikeColoring x = zeroSpikeTarget 0 := by
  have hz0 : zeroSpikeTarget 0 = ⟨0, Nat.zero_lt_two⟩ := zeroSpikeTarget_zero
  refine ⟨oneSidedReturnProp_dyadicSpike, ?_, ?_⟩
  · -- Step 1: refute `JointReturnProp` at `(B, M) = (0, 1)` since `zeroSpikeTarget n = 1` for
    -- `n > 0`.
    intro hjr
    obtain ⟨n, hn_pos, -, hy_ret⟩ := hjr 0 1
    have h0 := hy_ret 0 Nat.zero_lt_one
    have hn_ne : n + 0 ≠ 0 := by omega
    dsimp only [zeroSpikeTarget] at h0
    simp only [hn_ne, ↓reduceIte] at h0
    exact absurd (congr_arg Fin.val h0) (by decide)
  · -- Step 2: two distinct elements `a, b ∈ H` give `2 ^ i + 2 ^ j = 2 ^ q`, impossible for
    -- `i ≠ j`.
    rintro ⟨H, hinf, hcol⟩
    obtain ⟨a, ha⟩ := hinf.nonempty
    obtain ⟨b, hbH, hab_ne⟩ := (hinf.sdiff (Set.finite_singleton a)).nonempty
    have hab : a ≠ b := fun heq ↦ hab_ne (Set.mem_singleton_iff.mpr heq.symm)
    have hca : dyadicSpikeColoring a = ⟨0, Nat.zero_lt_two⟩ :=
      hz0 ▸ hcol a (Set.mem_finiteSums_of_mem ha)
    have hcb : dyadicSpikeColoring b = ⟨0, Nat.zero_lt_two⟩ :=
      hz0 ▸ hcol b (Set.mem_finiteSums_of_mem hbH)
    have hcab : dyadicSpikeColoring (a + b) = ⟨0, Nat.zero_lt_two⟩ :=
      hz0 ▸ hcol (a + b) (Set.add_mem_finiteSums ha hbH hab)
    obtain ⟨i, -, rfl⟩ := (dyadicSpikeColoring_eq_zero_iff a).mp hca
    obtain ⟨j, -, rfl⟩ := (dyadicSpikeColoring_eq_zero_iff b).mp hcb
    obtain ⟨q, hq1, hsum_pow⟩ := (dyadicSpikeColoring_eq_zero_iff (2 ^ i + 2 ^ j)).mp hcab
    have hij : i ≠ j := fun heq ↦ hab (heq ▸ rfl)
    clear ha hbH hab_ne hab hca hcb hcab
    wlog hij_lt : i < j generalizing i j
    · exact this j i (Nat.add_comm (2 ^ i) (2 ^ j) ▸ hsum_pow) hij.symm
        (lt_of_le_of_ne (not_lt.mp hij_lt) hij.symm)
    · have hi_lt : 2 ^ i < 2 ^ j := Nat.pow_lt_pow_right (by omega) hij_lt
      have hf :
          (List.range (2 ^ j + 2 ^ i + 1)).any
            (fun r ↦ decide (1 ≤ r ∧ 2 ^ j + 2 ^ i = 2 ^ r)) = false :=
        any_range_pow_two_add_eq_false (Nat.two_pow_pos i) hi_lt
      have ht :
          (List.range (2 ^ j + 2 ^ i + 1)).any
            (fun r ↦ decide (1 ≤ r ∧ 2 ^ j + 2 ^ i = 2 ^ r)) = true :=
        (any_range_pow_two_eq_true_iff (2 ^ j + 2 ^ i)).mpr ⟨q, hq1, by omega⟩
      rw [ht] at hf
      cases hf

end PaperLib.Computability.TuringDegree.ProximalHindman
