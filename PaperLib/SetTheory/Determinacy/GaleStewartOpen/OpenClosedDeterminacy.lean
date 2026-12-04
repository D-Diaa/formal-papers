module

public import PaperLib.SetTheory.Descriptive.PrunedTree

import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.List.Basic
import Mathlib.Data.List.TakeDrop
import Mathlib.Data.Set.Countable
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Gale–Stewart Open, Closed, and Finite-Horizon Determinacy on Pruned Trees

This module develops infinite two-player Gale–Stewart games on arbitrary pruned descriptive trees,
together with Gale–Stewart open, closed, finite-horizon, and continuous-payoff determinacy:

1. **Pruned-tree Gale–Stewart games, strategies, quasistrategies, and first-move duality**:
   `GaleStewartGame`, legal strategies `StrategyOne` and `StrategyTwo`, unique strategic plays
   `playAgainst`, winning predicates `IsWinningOne`, `IsWinningTwo`, and `IsDetermined`, mutual
   exclusivity `not_isWinningOne_and_isWinningTwo`, payoff monotonicity/antitonicity,
   quasistrategies `IsQuasistrategyOne` and `IsQuasistrategyTwo` with full strategy-quasistrategy
   equivalences, and subgame / first-move duality (`GaleStewartGame.compl`,
   `GaleStewartGame.subgame`, `GaleStewartGame.firstMoveDual`).
2. **Open, closed, finite-horizon, and continuous-payoff determinacy**:
   `galeStewart_openPayoff_determined` on arbitrary pruned game trees over discrete alphabets,
   `galeStewart_closedPayoff_determined` via first-move duality, Zermelo's finite-horizon
   determinacy `zermelo_finiteHorizon_determined`, and clopen / continuous Boolean payoff
   determinacy.
-/

public section

universe u

open Filter Function PiNat Set TopologicalSpace Topology

namespace SetTheory.KonigDeltaDeterminacy

section GaleStewartGames

variable {A : Type u}

/-- A two-player infinite Gale–Stewart game of perfect information played along the infinite
branches of a pruned descriptive tree `tree : Descriptive.tree A` containing `[]`, with winning
payoff set `payoff ⊆ Descriptive.Tree.body tree` for Player I. -/
@[ext]
structure GaleStewartGame (A : Type u) where
  /-- The pruned descriptive tree of legal finite histories. -/
  tree : Descriptive.tree A
  /-- Every legal finite history admits at least one legal one-step extension. -/
  isPruned : Descriptive.Tree.IsPruned tree
  /-- The empty history `[]` is a legal position in `tree`. -/
  root_mem : ([] : List A) ∈ tree
  /-- The set of infinite plays in `body tree` won by Player I. -/
  payoff : Set (Descriptive.Tree.body tree)

/-- The body of the underlying pruned tree of any Gale–Stewart game is nonempty. -/
theorem GaleStewartGame.nonempty_body (G : GaleStewartGame A) :
    (Descriptive.Tree.body G.tree).Nonempty :=
  G.isPruned.nonempty_body G.root_mem

/-- Replace the payoff set of a Gale–Stewart game `G` while keeping the same game tree. -/
@[expose]
def GaleStewartGame.withPayoff (G : GaleStewartGame A)
    (P : Set (Descriptive.Tree.body G.tree)) : GaleStewartGame A where
  tree := G.tree
  isPruned := G.isPruned
  root_mem := G.root_mem
  payoff := P

lemma GaleStewartGame.withPayoff_def (G : GaleStewartGame A)
    (P : Set (Descriptive.Tree.body G.tree)) :
    G.withPayoff P = ⟨G.tree, G.isPruned, G.root_mem, P⟩ := rfl

@[simp, grind =]
lemma GaleStewartGame.withPayoff_tree (G : GaleStewartGame A)
    (P : Set (Descriptive.Tree.body G.tree)) : (G.withPayoff P).tree = G.tree := rfl

@[simp, grind =]
lemma GaleStewartGame.withPayoff_payoff (G : GaleStewartGame A)
    (P : Set (Descriptive.Tree.body G.tree)) : (G.withPayoff P).payoff = P := rfl

@[simp, grind =]
lemma GaleStewartGame.withPayoff_self (G : GaleStewartGame A) :
    G.withPayoff G.payoff = G := rfl

/-- Legal even-length histories in `G.tree`, at which Player I is to move. -/
@[expose]
def EvenNode (G : GaleStewartGame A) : Type u :=
  {u : List A // u ∈ G.tree ∧ Even u.length}

/-- Legal odd-length histories in `G.tree`, at which Player II is to move. -/
@[expose]
def OddNode (G : GaleStewartGame A) : Type u :=
  {u : List A // u ∈ G.tree ∧ Odd u.length}

/-- A legal strategy for Player I in `G`, selecting for each even-length node `u ∈ G.tree` a
symbol `a : A` such that `u ++ [a] ∈ G.tree`. -/
@[expose]
def StrategyOne (G : GaleStewartGame A) : Type u :=
  ∀ u : EvenNode G, {a : A // u.1 ++ [a] ∈ G.tree}

/-- A legal strategy for Player II in `G`, selecting for each odd-length node `u ∈ G.tree` a
symbol `b : A` such that `u ++ [b] ∈ G.tree`. -/
@[expose]
def StrategyTwo (G : GaleStewartGame A) : Type u :=
  ∀ u : OddNode G, {b : A // u.1 ++ [b] ∈ G.tree}

/-- A canonical legal strategy for Player I obtained from prunedness of `G.tree`. -/
noncomputable def defaultStrategyOne (G : GaleStewartGame A) : StrategyOne G :=
  fun u ↦ ⟨(G.isPruned u.2.1).choose, (G.isPruned u.2.1).choose_spec⟩

/-- A canonical legal strategy for Player II obtained from prunedness of `G.tree`. -/
noncomputable def defaultStrategyTwo (G : GaleStewartGame A) : StrategyTwo G :=
  fun u ↦ ⟨(G.isPruned u.2.1).choose, (G.isPruned u.2.1).choose_spec⟩

/-- Every Gale–Stewart game on a pruned tree admits at least one legal strategy for Player I. -/
instance instNonemptyStrategyOne (G : GaleStewartGame A) : Nonempty (StrategyOne G) :=
  ⟨defaultStrategyOne G⟩

/-- Every Gale–Stewart game on a pruned tree admits at least one legal strategy for Player II. -/
instance instNonemptyStrategyTwo (G : GaleStewartGame A) : Nonempty (StrategyTwo G) :=
  ⟨defaultStrategyTwo G⟩

lemma even_length_seqPrefix_two_mul (x : ℕ → A) (k : ℕ) :
    Even (Descriptive.seqPrefix x (2 * k)).length :=
  ⟨k, by simp [two_mul]⟩

lemma odd_length_seqPrefix_two_mul_add_one (x : ℕ → A) (k : ℕ) :
    Odd (Descriptive.seqPrefix x (2 * k + 1)).length :=
  ⟨k, by simp⟩

private lemma strategyOne_congr {G : GaleStewartGame A} (σ : StrategyOne G)
    {u v : EvenNode G} (h : u.1 = v.1) : (σ u).1 = (σ v).1 := by
  cases u; cases v; simp only at h; subst h; rfl

private lemma strategyTwo_congr {G : GaleStewartGame A} (τ : StrategyTwo G)
    {u v : OddNode G} (h : u.1 = v.1) : (τ u).1 = (τ v).1 := by
  cases u; cases v; simp only at h; subst h; rfl

/-- A legal play `x : Descriptive.Tree.body G.tree` **follows** Player I's strategy `σ` if at
every even turn `2 * k`, `x (2 * k)` agrees with the move prescribed by `σ`. -/
@[expose]
def FollowsStrategyOne (G : GaleStewartGame A) (σ : StrategyOne G)
    (x : Descriptive.Tree.body G.tree) : Prop :=
  ∀ k : ℕ, x.1 (2 * k) =
    (σ ⟨Descriptive.seqPrefix x.1 (2 * k), x.2 (2 * k),
      even_length_seqPrefix_two_mul x.1 k⟩).1

lemma followsStrategyOne_def (G : GaleStewartGame A) (σ : StrategyOne G)
    (x : Descriptive.Tree.body G.tree) :
    FollowsStrategyOne G σ x =
      (∀ k : ℕ, x.1 (2 * k) =
        (σ ⟨Descriptive.seqPrefix x.1 (2 * k), x.2 (2 * k),
          even_length_seqPrefix_two_mul x.1 k⟩).1) := rfl

@[simp, grind =]
lemma followsStrategyOne_iff {G : GaleStewartGame A} {σ : StrategyOne G}
    {x : Descriptive.Tree.body G.tree} :
    FollowsStrategyOne G σ x ↔
      ∀ k : ℕ, x.1 (2 * k) =
        (σ ⟨Descriptive.seqPrefix x.1 (2 * k), x.2 (2 * k),
          even_length_seqPrefix_two_mul x.1 k⟩).1 := Iff.rfl

/-- A legal play `x : Descriptive.Tree.body G.tree` **follows** Player II's strategy `τ` if at
every odd turn `2 * k + 1`, `x (2 * k + 1)` agrees with the move prescribed by `τ`. -/
@[expose]
def FollowsStrategyTwo (G : GaleStewartGame A) (τ : StrategyTwo G)
    (x : Descriptive.Tree.body G.tree) : Prop :=
  ∀ k : ℕ, x.1 (2 * k + 1) =
    (τ ⟨Descriptive.seqPrefix x.1 (2 * k + 1), x.2 (2 * k + 1),
      odd_length_seqPrefix_two_mul_add_one x.1 k⟩).1

lemma followsStrategyTwo_def (G : GaleStewartGame A) (τ : StrategyTwo G)
    (x : Descriptive.Tree.body G.tree) :
    FollowsStrategyTwo G τ x =
      (∀ k : ℕ, x.1 (2 * k + 1) =
        (τ ⟨Descriptive.seqPrefix x.1 (2 * k + 1), x.2 (2 * k + 1),
          odd_length_seqPrefix_two_mul_add_one x.1 k⟩).1) := rfl

@[simp, grind =]
lemma followsStrategyTwo_iff {G : GaleStewartGame A} {τ : StrategyTwo G}
    {x : Descriptive.Tree.body G.tree} :
    FollowsStrategyTwo G τ x ↔
      ∀ k : ℕ, x.1 (2 * k + 1) =
        (τ ⟨Descriptive.seqPrefix x.1 (2 * k + 1), x.2 (2 * k + 1),
          odd_length_seqPrefix_two_mul_add_one x.1 k⟩).1 := Iff.rfl

/-- Finite legal history of length `n` generated by pitting `σ` against `τ`. -/
@[expose]
def playAgainstHist (G : GaleStewartGame A) (σ : StrategyOne G) (τ : StrategyTwo G) :
    ∀ n : ℕ, {u : List A // u ∈ G.tree ∧ u.length = n}
  | 0 => ⟨[], G.root_mem, rfl⟩
  | n + 1 =>
    let p := playAgainstHist G σ τ n
    if hn : Even n then
      let mv := σ ⟨p.1, p.2.1, p.2.2.symm ▸ hn⟩
      ⟨p.1 ++ [mv.1], mv.2, by simp [p.2.2]⟩
    else
      let mv := τ ⟨p.1, p.2.1, p.2.2.symm ▸ Nat.not_even_iff_odd.mp hn⟩
      ⟨p.1 ++ [mv.1], mv.2, by simp [p.2.2]⟩

/-- The raw infinite sequence of moves in `ℕ → A` generated by pitting `σ` against `τ`. -/
@[expose]
def playAgainstSeq (G : GaleStewartGame A) (σ : StrategyOne G)
    (τ : StrategyTwo G) (n : ℕ) : A :=
  let p := playAgainstHist G σ τ n
  if hn : Even n then (σ ⟨p.1, p.2.1, p.2.2.symm ▸ hn⟩).1
  else (τ ⟨p.1, p.2.1, p.2.2.symm ▸ Nat.not_even_iff_odd.mp hn⟩).1

private lemma seqPrefix_playAgainstSeq (G : GaleStewartGame A) (σ : StrategyOne G)
    (τ : StrategyTwo G) (n : ℕ) :
    Descriptive.seqPrefix (playAgainstSeq G σ τ) n = (playAgainstHist G σ τ n).1 := by
  induction n with
  | zero => simp [playAgainstHist]
  | succ n ih =>
    rw [Descriptive.seqPrefix_succ, ih]
    dsimp [playAgainstHist, playAgainstSeq]
    split_ifs <;> rfl

lemma playAgainstSeq_mem_body (G : GaleStewartGame A) (σ : StrategyOne G)
    (τ : StrategyTwo G) : playAgainstSeq G σ τ ∈ Descriptive.Tree.body G.tree := fun n ↦ by
  rw [seqPrefix_playAgainstSeq]; exact (playAgainstHist G σ τ n).2.1

/-- The unique infinite legal play in `Descriptive.Tree.body G.tree` generated by pitting Player I's
strategy `σ` against Player II's strategy `τ`. -/
@[expose]
def playAgainst (G : GaleStewartGame A) (σ : StrategyOne G) (τ : StrategyTwo G) :
    Descriptive.Tree.body G.tree :=
  ⟨playAgainstSeq G σ τ, playAgainstSeq_mem_body G σ τ⟩

lemma playAgainst_def (G : GaleStewartGame A) (σ : StrategyOne G) (τ : StrategyTwo G) :
    playAgainst G σ τ = ⟨playAgainstSeq G σ τ, playAgainstSeq_mem_body G σ τ⟩ := rfl

@[simp, grind =]
lemma seqPrefix_playAgainst (G : GaleStewartGame A) (σ : StrategyOne G)
    (τ : StrategyTwo G) (n : ℕ) :
    Descriptive.seqPrefix (playAgainst G σ τ).1 n = (playAgainstHist G σ τ n).1 :=
  seqPrefix_playAgainstSeq G σ τ n

@[simp, grind =]
lemma playAgainst_two_mul (G : GaleStewartGame A) (σ : StrategyOne G)
    (τ : StrategyTwo G) (k : ℕ) :
    (playAgainst G σ τ).1 (2 * k) =
      (σ ⟨Descriptive.seqPrefix (playAgainst G σ τ).1 (2 * k),
        (playAgainst G σ τ).2 (2 * k),
        even_length_seqPrefix_two_mul (playAgainst G σ τ).1 k⟩).1 := by
  dsimp [playAgainst, playAgainstSeq]
  rw [dite_eq_left ⟨k, two_mul k⟩]
  exact strategyOne_congr σ (seqPrefix_playAgainstSeq G σ τ (2 * k)).symm

@[simp, grind =]
lemma playAgainst_two_mul_add_one (G : GaleStewartGame A) (σ : StrategyOne G)
    (τ : StrategyTwo G) (k : ℕ) :
    (playAgainst G σ τ).1 (2 * k + 1) =
      (τ ⟨Descriptive.seqPrefix (playAgainst G σ τ).1 (2 * k + 1),
        (playAgainst G σ τ).2 (2 * k + 1),
        odd_length_seqPrefix_two_mul_add_one (playAgainst G σ τ).1 k⟩).1 := by
  dsimp [playAgainst, playAgainstSeq]
  rw [dite_eq_right (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩)]
  exact strategyTwo_congr τ (seqPrefix_playAgainstSeq G σ τ (2 * k + 1)).symm

/-- The strategic play `playAgainst G σ τ` follows Player I's strategy `σ`. -/
theorem followsStrategyOne_playAgainst (G : GaleStewartGame A) (σ : StrategyOne G)
    (τ : StrategyTwo G) : FollowsStrategyOne G σ (playAgainst G σ τ) :=
  playAgainst_two_mul G σ τ

/-- The strategic play `playAgainst G σ τ` follows Player II's strategy `τ`. -/
theorem followsStrategyTwo_playAgainst (G : GaleStewartGame A) (σ : StrategyOne G)
    (τ : StrategyTwo G) : FollowsStrategyTwo G τ (playAgainst G σ τ) :=
  playAgainst_two_mul_add_one G σ τ

/-- **Uniqueness of strategic play**: any legal play `x` following both `σ` and `τ` coincides
with `playAgainst G σ τ`. -/
theorem eq_playAgainst_of_followsStrategyOne_of_followsStrategyTwo {G : GaleStewartGame A}
    {σ : StrategyOne G} {τ : StrategyTwo G} {x : Descriptive.Tree.body G.tree}
    (h₁ : FollowsStrategyOne G σ x) (h₂ : FollowsStrategyTwo G τ x) :
    x = playAgainst G σ τ := by
  have hpref (n : ℕ) :
      Descriptive.seqPrefix x.1 n = Descriptive.seqPrefix (playAgainst G σ τ).1 n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Descriptive.seqPrefix_succ, Descriptive.seqPrefix_succ, ih]
      congr 2
      rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
      · rw [h₁ k, playAgainst_two_mul]; apply strategyOne_congr; exact ih
      · rw [h₂ k, playAgainst_two_mul_add_one]; apply strategyTwo_congr; exact ih
  ext n
  have hget := congrArg (fun l : List A ↦ l[n]?) (hpref (n + 1))
  have h1 : (Descriptive.seqPrefix x.1 (n + 1))[n]? = some (x.1 n) := by simp
  have h2 : (Descriptive.seqPrefix (playAgainst G σ τ).1 (n + 1))[n]? =
      some ((playAgainst G σ τ).1 n) := by simp [-seqPrefix_playAgainst]
  exact Option.some.inj (h1.symm.trans (hget.trans h2))

/-- For every pair `(σ, τ)` of legal strategies, there exists a unique legal play in
`Descriptive.Tree.body G.tree` following both `σ` and `τ`. -/
theorem existsUnique_followsStrategyOne_and_followsStrategyTwo (G : GaleStewartGame A)
    (σ : StrategyOne G) (τ : StrategyTwo G) :
    ∃! x : Descriptive.Tree.body G.tree,
      FollowsStrategyOne G σ x ∧ FollowsStrategyTwo G τ x :=
  ⟨playAgainst G σ τ,
    ⟨followsStrategyOne_playAgainst G σ τ, followsStrategyTwo_playAgainst G σ τ⟩,
    fun _ hx ↦ eq_playAgainst_of_followsStrategyOne_of_followsStrategyTwo hx.1 hx.2⟩

/-- Every legal play `x : Descriptive.Tree.body G.tree` follows at least one Player II strategy. -/
theorem exists_strategyTwo_followsStrategyTwo_of_mem_body (G : GaleStewartGame A)
    (x : Descriptive.Tree.body G.tree) :
    ∃ τ : StrategyTwo G, FollowsStrategyTwo G τ x := by
  classical
  refine ⟨fun u ↦ if h : u.1 = Descriptive.seqPrefix x.1 u.1.length then
      ⟨x.1 u.1.length, by
        have hseq : u.1 ++ [x.1 u.1.length] = Descriptive.seqPrefix x.1 (u.1.length + 1) := by
          rw [Descriptive.seqPrefix_succ, ← h]
        rw [hseq]
        exact x.2 (u.1.length + 1)⟩
    else defaultStrategyTwo G u, fun k ↦ ?_⟩
  have hlen : (Descriptive.seqPrefix x.1 (2 * k + 1)).length = 2 * k + 1 := by simp
  dsimp only
  rw [dite_eq_left (congrArg (Descriptive.seqPrefix x.1) hlen.symm)]
  dsimp only
  rw [hlen]

/-- Every legal play `x : Descriptive.Tree.body G.tree` follows at least one Player I strategy. -/
theorem exists_strategyOne_followsStrategyOne_of_mem_body (G : GaleStewartGame A)
    (x : Descriptive.Tree.body G.tree) :
    ∃ σ : StrategyOne G, FollowsStrategyOne G σ x := by
  classical
  refine ⟨fun u ↦ if h : u.1 = Descriptive.seqPrefix x.1 u.1.length then
      ⟨x.1 u.1.length, by
        have hseq : u.1 ++ [x.1 u.1.length] = Descriptive.seqPrefix x.1 (u.1.length + 1) := by
          rw [Descriptive.seqPrefix_succ, ← h]
        rw [hseq]
        exact x.2 (u.1.length + 1)⟩
    else defaultStrategyOne G u, fun k ↦ ?_⟩
  have hlen : (Descriptive.seqPrefix x.1 (2 * k)).length = 2 * k := by simp
  dsimp only
  rw [dite_eq_left (congrArg (Descriptive.seqPrefix x.1) hlen.symm)]
  dsimp only
  rw [hlen]

/-- A strategy `σ : StrategyOne G` is **winning for Player I** if every legal play following `σ`
belongs to `G.payoff`. -/
@[expose]
def IsWinningOne (G : GaleStewartGame A) (σ : StrategyOne G) : Prop :=
  ∀ ⦃x : Descriptive.Tree.body G.tree⦄, FollowsStrategyOne G σ x → x ∈ G.payoff

lemma isWinningOne_def (G : GaleStewartGame A) (σ : StrategyOne G) :
    IsWinningOne G σ =
      (∀ ⦃x : Descriptive.Tree.body G.tree⦄, FollowsStrategyOne G σ x → x ∈ G.payoff) := rfl

@[simp, grind =]
lemma isWinningOne_iff {G : GaleStewartGame A} {σ : StrategyOne G} :
    IsWinningOne G σ ↔
      ∀ ⦃x : Descriptive.Tree.body G.tree⦄, FollowsStrategyOne G σ x → x ∈ G.payoff := Iff.rfl

/-- Player I's strategy `σ` is winning iff `playAgainst G σ τ ∈ G.payoff` for all legal `τ`. -/
theorem isWinningOne_iff_forall_playAgainst {G : GaleStewartGame A} {σ : StrategyOne G} :
    IsWinningOne G σ ↔ ∀ τ : StrategyTwo G, playAgainst G σ τ ∈ G.payoff := by
  refine ⟨fun h τ ↦ h (followsStrategyOne_playAgainst G σ τ), fun h x hx ↦ ?_⟩
  obtain ⟨τ, hτ⟩ := exists_strategyTwo_followsStrategyTwo_of_mem_body G x
  rw [eq_playAgainst_of_followsStrategyOne_of_followsStrategyTwo hx hτ]
  exact h τ

/-- A strategy `τ : StrategyTwo G` is **winning for Player II** if every legal play following `τ`
avoids `G.payoff`. -/
@[expose]
def IsWinningTwo (G : GaleStewartGame A) (τ : StrategyTwo G) : Prop :=
  ∀ ⦃x : Descriptive.Tree.body G.tree⦄, FollowsStrategyTwo G τ x → x ∉ G.payoff

lemma isWinningTwo_def (G : GaleStewartGame A) (τ : StrategyTwo G) :
    IsWinningTwo G τ =
      (∀ ⦃x : Descriptive.Tree.body G.tree⦄, FollowsStrategyTwo G τ x → x ∉ G.payoff) := rfl

@[simp, grind =]
lemma isWinningTwo_iff {G : GaleStewartGame A} {τ : StrategyTwo G} :
    IsWinningTwo G τ ↔
      ∀ ⦃x : Descriptive.Tree.body G.tree⦄, FollowsStrategyTwo G τ x → x ∉ G.payoff := Iff.rfl

/-- Player II's strategy `τ` is winning iff `playAgainst G σ τ ∉ G.payoff` for all legal `σ`. -/
theorem isWinningTwo_iff_forall_playAgainst {G : GaleStewartGame A} {τ : StrategyTwo G} :
    IsWinningTwo G τ ↔ ∀ σ : StrategyOne G, playAgainst G σ τ ∉ G.payoff := by
  refine ⟨fun h σ ↦ h (followsStrategyTwo_playAgainst G σ τ), fun h x hx ↦ ?_⟩
  obtain ⟨σ, hσ⟩ := exists_strategyOne_followsStrategyOne_of_mem_body G x
  rw [eq_playAgainst_of_followsStrategyOne_of_followsStrategyTwo hσ hx]
  exact h σ

/-- A Gale–Stewart game `G` is **determined** if either Player I or Player II has a legal
winning strategy in `G`. -/
@[expose]
def IsDetermined (G : GaleStewartGame A) : Prop :=
  (∃ σ : StrategyOne G, IsWinningOne G σ) ∨ (∃ τ : StrategyTwo G, IsWinningTwo G τ)

lemma isDetermined_def (G : GaleStewartGame A) :
    IsDetermined G =
      ((∃ σ : StrategyOne G, IsWinningOne G σ) ∨ (∃ τ : StrategyTwo G, IsWinningTwo G τ)) := rfl

@[simp, grind =]
lemma isDetermined_iff {G : GaleStewartGame A} :
    IsDetermined G ↔
      (∃ σ : StrategyOne G, IsWinningOne G σ) ∨ (∃ τ : StrategyTwo G, IsWinningTwo G τ) := Iff.rfl

lemma IsWinningOne.isDetermined {G : GaleStewartGame A} {σ : StrategyOne G}
    (hσ : IsWinningOne G σ) : IsDetermined G := Or.inl ⟨σ, hσ⟩

lemma IsWinningTwo.isDetermined {G : GaleStewartGame A} {τ : StrategyTwo G}
    (hτ : IsWinningTwo G τ) : IsDetermined G := Or.inr ⟨τ, hτ⟩

/-- A winning strategy for Player I precludes any winning strategy for Player II in the same game.
-/
theorem IsWinningOne.not_isWinningTwo {G : GaleStewartGame A} {σ : StrategyOne G}
    (hσ : IsWinningOne G σ) {τ : StrategyTwo G} : ¬ IsWinningTwo G τ :=
  fun hτ ↦ hτ (followsStrategyTwo_playAgainst G σ τ) (hσ (followsStrategyOne_playAgainst G σ τ))

/-- **Mutual exclusivity of winning strategies**: Players I and II cannot both possess winning
strategies in the same Gale–Stewart game `G`. -/
theorem not_isWinningOne_and_isWinningTwo (G : GaleStewartGame A) :
    ¬ ((∃ σ : StrategyOne G, IsWinningOne G σ) ∧
        (∃ τ : StrategyTwo G, IsWinningTwo G τ)) :=
  fun ⟨⟨_, hσ⟩, ⟨_, hτ⟩⟩ ↦ hσ.not_isWinningTwo hτ

/-- Monotonicity of Player I winning strategies under enlarging the payoff set on the same tree.
-/
lemma IsWinningOne.mono_withPayoff {G : GaleStewartGame A}
    {P Q : Set (Descriptive.Tree.body G.tree)} (hPQ : P ⊆ Q)
    {σ : StrategyOne G} (hσ : IsWinningOne (G.withPayoff P) σ) :
    IsWinningOne (G.withPayoff Q) σ :=
  fun _ hx ↦ hPQ (hσ hx)

/-- Antitonicity of Player II winning strategies under enlarging the payoff set on the same tree.
-/
lemma IsWinningTwo.anti_withPayoff {G : GaleStewartGame A}
    {P Q : Set (Descriptive.Tree.body G.tree)} (hPQ : P ⊆ Q)
    {τ : StrategyTwo G} (hτ : IsWinningTwo (G.withPayoff Q) τ) :
    IsWinningTwo (G.withPayoff P) τ :=
  fun _ hx hp ↦ hτ hx (hPQ hp)

/-- Monotonicity of Player I winning strategies across games with identical trees and nested
payoffs. -/
theorem IsWinningOne.mono {G₁ G₂ : GaleStewartGame A} (htree : G₁.tree = G₂.tree)
    (hpay : ∀ x : Descriptive.Tree.body G₁.tree, x ∈ G₁.payoff →
      (⟨x.1, htree ▸ x.2⟩ : Descriptive.Tree.body G₂.tree) ∈ G₂.payoff)
    {σ₁ : StrategyOne G₁} (hσ₁ : IsWinningOne G₁ σ₁) :
    ∃ σ₂ : StrategyOne G₂, IsWinningOne G₂ σ₂ := by
  rcases G₁ with ⟨T₁, hp₁, hr₁, P₁⟩
  rcases G₂ with ⟨T₂, hp₂, hr₂, P₂⟩
  dsimp only at htree
  subst htree
  exact ⟨σ₁, fun x hx ↦ hpay x (hσ₁ hx)⟩

/-- Antitonicity of Player II winning strategies across games with identical trees and nested
payoffs. -/
theorem IsWinningTwo.anti {G₁ G₂ : GaleStewartGame A} (htree : G₁.tree = G₂.tree)
    (hpay : ∀ x : Descriptive.Tree.body G₁.tree, x ∈ G₁.payoff →
      (⟨x.1, htree ▸ x.2⟩ : Descriptive.Tree.body G₂.tree) ∈ G₂.payoff)
    {τ₂ : StrategyTwo G₂} (hτ₂ : IsWinningTwo G₂ τ₂) :
    ∃ τ₁ : StrategyTwo G₁, IsWinningTwo G₁ τ₁ := by
  rcases G₁ with ⟨T₁, hp₁, hr₁, P₁⟩
  rcases G₂ with ⟨T₂, hp₂, hr₂, P₂⟩
  dsimp only at htree
  subst htree
  exact ⟨τ₂, fun x hx hmem ↦ hτ₂ hx (hpay x hmem)⟩

/-! ### Quasistrategies -/

/-- A subtree `S ≤ G.tree` is a **quasistrategy for Player I** if `[] ∈ S`, every even-length node
in `S` admits at least one extension in `S`, and every odd-length node in `S` retains all legal
extensions from `G.tree`. -/
@[expose]
def IsQuasistrategyOne (G : GaleStewartGame A) (S : Descriptive.tree A) : Prop :=
  S ≤ G.tree ∧ [] ∈ S ∧
    (∀ ⦃u : List A⦄, u ∈ S → Even u.length → ∃ a : A, u ++ [a] ∈ S) ∧
    (∀ ⦃u : List A⦄, u ∈ S → Odd u.length → ∀ ⦃b : A⦄, u ++ [b] ∈ G.tree → u ++ [b] ∈ S)

lemma isQuasistrategyOne_def (G : GaleStewartGame A) (S : Descriptive.tree A) :
    IsQuasistrategyOne G S =
      (S ≤ G.tree ∧ [] ∈ S ∧
        (∀ ⦃u : List A⦄, u ∈ S → Even u.length → ∃ a : A, u ++ [a] ∈ S) ∧
        (∀ ⦃u : List A⦄, u ∈ S → Odd u.length → ∀ ⦃b : A⦄, u ++ [b] ∈ G.tree → u ++ [b] ∈ S)) :=
  rfl

@[simp, grind =]
lemma isQuasistrategyOne_iff {G : GaleStewartGame A} {S : Descriptive.tree A} :
    IsQuasistrategyOne G S ↔
      S ≤ G.tree ∧ [] ∈ S ∧
        (∀ ⦃u : List A⦄, u ∈ S → Even u.length → ∃ a : A, u ++ [a] ∈ S) ∧
        (∀ ⦃u : List A⦄, u ∈ S → Odd u.length → ∀ ⦃b : A⦄, u ++ [b] ∈ G.tree → u ++ [b] ∈ S) :=
  Iff.rfl

/-- Every Player I quasistrategy in `G` is a pruned tree. -/
theorem IsQuasistrategyOne.isPruned {G : GaleStewartGame A} {S : Descriptive.tree A}
    (hS : IsQuasistrategyOne G S) : Descriptive.Tree.IsPruned S := by
  intro u hu
  rcases Nat.even_or_odd u.length with hev | hodd
  · exact hS.2.2.1 hu hev
  · obtain ⟨b, hb⟩ := G.isPruned (hS.1 hu)
    exact ⟨b, hS.2.2.2 hu hodd hb⟩

/-- A subtree `S ≤ G.tree` is a **quasistrategy for Player II** if `[] ∈ S`, every even-length node
in `S` retains all legal extensions from `G.tree`, and every odd-length node in `S` admits at least
one extension in `S`. -/
@[expose]
def IsQuasistrategyTwo (G : GaleStewartGame A) (S : Descriptive.tree A) : Prop :=
  S ≤ G.tree ∧ [] ∈ S ∧
    (∀ ⦃u : List A⦄, u ∈ S → Even u.length → ∀ ⦃a : A⦄, u ++ [a] ∈ G.tree → u ++ [a] ∈ S) ∧
    (∀ ⦃u : List A⦄, u ∈ S → Odd u.length → ∃ b : A, u ++ [b] ∈ S)

lemma isQuasistrategyTwo_def (G : GaleStewartGame A) (S : Descriptive.tree A) :
    IsQuasistrategyTwo G S =
      (S ≤ G.tree ∧ [] ∈ S ∧
        (∀ ⦃u : List A⦄, u ∈ S → Even u.length → ∀ ⦃a : A⦄, u ++ [a] ∈ G.tree → u ++ [a] ∈ S) ∧
        (∀ ⦃u : List A⦄, u ∈ S → Odd u.length → ∃ b : A, u ++ [b] ∈ S)) :=
  rfl

@[simp, grind =]
lemma isQuasistrategyTwo_iff {G : GaleStewartGame A} {S : Descriptive.tree A} :
    IsQuasistrategyTwo G S ↔
      S ≤ G.tree ∧ [] ∈ S ∧
        (∀ ⦃u : List A⦄, u ∈ S → Even u.length → ∀ ⦃a : A⦄, u ++ [a] ∈ G.tree → u ++ [a] ∈ S) ∧
        (∀ ⦃u : List A⦄, u ∈ S → Odd u.length → ∃ b : A, u ++ [b] ∈ S) :=
  Iff.rfl

/-- Every Player II quasistrategy in `G` is a pruned tree. -/
theorem IsQuasistrategyTwo.isPruned {G : GaleStewartGame A} {S : Descriptive.tree A}
    (hS : IsQuasistrategyTwo G S) : Descriptive.Tree.IsPruned S := by
  intro u hu
  rcases Nat.even_or_odd u.length with hev | hodd
  · obtain ⟨a, ha⟩ := G.isPruned (hS.1 hu)
    exact ⟨a, hS.2.2.1 hu hev ha⟩
  · exact hS.2.2.2 hu hodd

/-- A Player I quasistrategy `S` is **winning** if every infinite branch of `S` lies in `G.payoff`.
-/
@[expose]
def IsWinningQuasistrategyOne (G : GaleStewartGame A) (S : Descriptive.tree A) : Prop :=
  IsQuasistrategyOne G S ∧
    ∀ ⦃x : Descriptive.Tree.body G.tree⦄, x.1 ∈ Descriptive.Tree.body S → x ∈ G.payoff

lemma isWinningQuasistrategyOne_def (G : GaleStewartGame A) (S : Descriptive.tree A) :
    IsWinningQuasistrategyOne G S =
      (IsQuasistrategyOne G S ∧
        ∀ ⦃x : Descriptive.Tree.body G.tree⦄, x.1 ∈ Descriptive.Tree.body S → x ∈ G.payoff) :=
  rfl

@[simp, grind =]
lemma isWinningQuasistrategyOne_iff {G : GaleStewartGame A} {S : Descriptive.tree A} :
    IsWinningQuasistrategyOne G S ↔
      IsQuasistrategyOne G S ∧
        ∀ ⦃x : Descriptive.Tree.body G.tree⦄, x.1 ∈ Descriptive.Tree.body S → x ∈ G.payoff :=
  Iff.rfl

/-- A Player II quasistrategy `S` is **winning** if every infinite branch of `S` avoids `G.payoff`.
-/
@[expose]
def IsWinningQuasistrategyTwo (G : GaleStewartGame A) (S : Descriptive.tree A) : Prop :=
  IsQuasistrategyTwo G S ∧
    ∀ ⦃x : Descriptive.Tree.body G.tree⦄, x.1 ∈ Descriptive.Tree.body S → x ∉ G.payoff

lemma isWinningQuasistrategyTwo_def (G : GaleStewartGame A) (S : Descriptive.tree A) :
    IsWinningQuasistrategyTwo G S =
      (IsQuasistrategyTwo G S ∧
        ∀ ⦃x : Descriptive.Tree.body G.tree⦄, x.1 ∈ Descriptive.Tree.body S → x ∉ G.payoff) :=
  rfl

@[simp, grind =]
lemma isWinningQuasistrategyTwo_iff {G : GaleStewartGame A} {S : Descriptive.tree A} :
    IsWinningQuasistrategyTwo G S ↔
      IsQuasistrategyTwo G S ∧
        ∀ ⦃x : Descriptive.Tree.body G.tree⦄, x.1 ∈ Descriptive.Tree.body S → x ∉ G.payoff :=
  Iff.rfl

private lemma even_length_take_two_mul {u : List A} {k : ℕ} (hk : 2 * k ≤ u.length) :
    Even (u.take (2 * k)).length :=
  ⟨k, by rw [List.length_take, Nat.min_eq_left hk, two_mul]⟩

private lemma odd_length_take_two_mul_add_one {u : List A} {k : ℕ}
    (hk : 2 * k + 1 ≤ u.length) :
    Odd (u.take (2 * k + 1)).length :=
  ⟨k, by rw [List.length_take, Nat.min_eq_left hk]⟩

private def ConsistentOnePred (G : GaleStewartGame A) (σ : StrategyOne G) (u : List A) : Prop :=
  ∃ hu : u ∈ G.tree, ∀ (k : ℕ) (hk : 2 * k < u.length),
    u[2 * k] = (σ ⟨u.take (2 * k),
      Descriptive.Tree.mem_of_prefix (u.take_prefix (2 * k)) hu,
      even_length_take_two_mul hk.le⟩).1

/-- The canonical Player I quasistrategy tree generated by a legal Player I strategy `σ`. -/
def quasistrategyOfStrategyOne (G : GaleStewartGame A) (σ : StrategyOne G) :
    Descriptive.tree A where
  val := {u : List A | ConsistentOnePred G σ u}
  property := by
    rintro u a ⟨hua, hcons⟩
    refine ⟨G.tree.prop hua, fun k hk ↦ ?_⟩
    have hk' : 2 * k < (u ++ [a]).length := by simp; omega
    have hstep := hcons k hk'
    rw [List.getElem_append_left hk] at hstep
    exact hstep.trans (strategyOne_congr σ (List.take_append_of_le_length hk.le))

/-- A winning strategy for Player I induces a winning quasistrategy for Player I. -/
theorem isWinningQuasistrategyOne_of_isWinningOne {G : GaleStewartGame A}
    {σ : StrategyOne G} (hσ : IsWinningOne G σ) :
    IsWinningQuasistrategyOne G (quasistrategyOfStrategyOne G σ) := by
  refine ⟨⟨fun _ hu ↦ hu.1, ⟨G.root_mem, fun _ hk ↦ by simp at hk⟩, ?_, ?_⟩, ?_⟩
  · rintro u ⟨hu, hcons⟩ hev
    let mv := σ ⟨u, hu, hev⟩
    refine ⟨mv.1, mv.2, fun k hk ↦ ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
    · rw [List.getElem_append_left hlt]
      exact (hcons k hlt).trans (strategyOne_congr σ (List.take_append_of_le_length hlt.le).symm)
    · have hlen : u.length ≤ 2 * k := heq.symm.le
      rw [List.getElem_append_right hlen]
      simp only [List.getElem_singleton]
      exact strategyOne_congr σ (by simp [heq])
  · rintro u ⟨hu, hcons⟩ hodd b hub
    refine ⟨hub, fun k hk ↦ ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    have hne : 2 * k ≠ u.length := fun heq ↦
      (Nat.not_even_iff_odd.mpr hodd) ⟨k, by rw [← heq, two_mul]⟩
    have hlt : 2 * k < u.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hne
    rw [List.getElem_append_left hlt]
    exact (hcons k hlt).trans (strategyOne_congr σ (List.take_append_of_le_length hlt.le).symm)
  · intro x hx
    refine hσ fun k ↦ ?_
    rcases hx (2 * k + 1) with ⟨_, hcons⟩
    have hstep := hcons k (by simp)
    have hget : (Descriptive.seqPrefix x.1 (2 * k + 1))[2 * k] = x.1 (2 * k) := by simp
    rw [hget] at hstep
    exact hstep.trans (strategyOne_congr σ (by simp))

/-- Every winning quasistrategy for Player I yields a legal winning strategy for Player I. -/
theorem exists_isWinningOne_of_isWinningQuasistrategyOne {G : GaleStewartGame A}
    {S : Descriptive.tree A} (hS : IsWinningQuasistrategyOne G S) :
    ∃ σ : StrategyOne G, IsWinningOne G σ := by
  classical
  let σ : StrategyOne G := fun u ↦
    if hu : u.1 ∈ S then
      ⟨(hS.1.2.2.1 hu u.2.2).choose, hS.1.1 (hS.1.2.2.1 hu u.2.2).choose_spec⟩
    else defaultStrategyOne G u
  refine ⟨σ, fun x hx ↦ hS.2 fun n ↦ ?_⟩
  induction n with
  | zero => simpa using hS.1.2.1
  | succ n ih =>
    rw [Descriptive.seqPrefix_succ]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rw [hx k]; dsimp only [σ]; rw [dite_eq_left ih]
      exact (hS.1.2.2.1 ih (even_length_seqPrefix_two_mul x.1 k)).choose_spec
    · refine hS.1.2.2.2 ih (odd_length_seqPrefix_two_mul_add_one x.1 k) ?_
      rw [← Descriptive.seqPrefix_succ]; exact x.2 (2 * k + 2)

/-- **Strategy–quasistrategy equivalence for Player I**: Player I has a winning strategy in `G`
if and only if Player I has a winning quasistrategy in `G`. -/
theorem exists_winningStrategyOne_iff_exists_winningQuasistrategyOne (G : GaleStewartGame A) :
    (∃ σ : StrategyOne G, IsWinningOne G σ) ↔
      ∃ S : Descriptive.tree A, IsWinningQuasistrategyOne G S :=
  ⟨fun ⟨σ, hσ⟩ ↦ ⟨quasistrategyOfStrategyOne G σ, isWinningQuasistrategyOne_of_isWinningOne hσ⟩,
    fun ⟨_, hS⟩ ↦ exists_isWinningOne_of_isWinningQuasistrategyOne hS⟩

private def ConsistentTwoPred (G : GaleStewartGame A) (τ : StrategyTwo G) (u : List A) : Prop :=
  ∃ hu : u ∈ G.tree, ∀ (k : ℕ) (hk : 2 * k + 1 < u.length),
    u[2 * k + 1] = (τ ⟨u.take (2 * k + 1),
      Descriptive.Tree.mem_of_prefix (u.take_prefix (2 * k + 1)) hu,
      odd_length_take_two_mul_add_one hk.le⟩).1

/-- The canonical Player II quasistrategy tree generated by a legal Player II strategy `τ`. -/
def quasistrategyOfStrategyTwo (G : GaleStewartGame A) (τ : StrategyTwo G) :
    Descriptive.tree A where
  val := {u : List A | ConsistentTwoPred G τ u}
  property := by
    rintro u a ⟨hua, hcons⟩
    refine ⟨G.tree.prop hua, fun k hk ↦ ?_⟩
    have hk' : 2 * k + 1 < (u ++ [a]).length := by simp; omega
    have hstep := hcons k hk'
    rw [List.getElem_append_left hk] at hstep
    exact hstep.trans (strategyTwo_congr τ (List.take_append_of_le_length hk.le))

/-- A winning strategy for Player II induces a winning quasistrategy for Player II. -/
theorem isWinningQuasistrategyTwo_of_isWinningTwo {G : GaleStewartGame A}
    {τ : StrategyTwo G} (hτ : IsWinningTwo G τ) :
    IsWinningQuasistrategyTwo G (quasistrategyOfStrategyTwo G τ) := by
  refine ⟨⟨fun _ hu ↦ hu.1, ⟨G.root_mem, fun _ hk ↦ by simp at hk⟩, ?_, ?_⟩, ?_⟩
  · rintro u ⟨hu, hcons⟩ hev a hua
    refine ⟨hua, fun k hk ↦ ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    have hne : 2 * k + 1 ≠ u.length := fun heq ↦
      (Nat.not_even_iff_odd.mpr ⟨k, heq.symm⟩) hev
    have hlt : 2 * k + 1 < u.length := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hne
    rw [List.getElem_append_left hlt]
    exact (hcons k hlt).trans (strategyTwo_congr τ (List.take_append_of_le_length hlt.le).symm)
  · rintro u ⟨hu, hcons⟩ hodd
    let mv := τ ⟨u, hu, hodd⟩
    refine ⟨mv.1, mv.2, fun k hk ↦ ?_⟩
    simp only [List.length_append, List.length_singleton] at hk
    rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hk) with hlt | heq
    · rw [List.getElem_append_left hlt]
      exact (hcons k hlt).trans (strategyTwo_congr τ (List.take_append_of_le_length hlt.le).symm)
    · have hlen : u.length ≤ 2 * k + 1 := heq.symm.le
      rw [List.getElem_append_right hlen]
      simp only [List.getElem_singleton]
      exact strategyTwo_congr τ (by simp [heq])
  · intro x hx
    refine hτ fun k ↦ ?_
    rcases hx (2 * k + 2) with ⟨_, hcons⟩
    have hstep := hcons k (by simp)
    have hget : (Descriptive.seqPrefix x.1 (2 * k + 2))[2 * k + 1] = x.1 (2 * k + 1) := by simp
    rw [hget] at hstep
    exact hstep.trans (strategyTwo_congr τ (by simp))

/-- Every winning quasistrategy for Player II yields a legal winning strategy for Player II. -/
theorem exists_isWinningTwo_of_isWinningQuasistrategyTwo {G : GaleStewartGame A}
    {S : Descriptive.tree A} (hS : IsWinningQuasistrategyTwo G S) :
    ∃ τ : StrategyTwo G, IsWinningTwo G τ := by
  classical
  let τ : StrategyTwo G := fun u ↦
    if hu : u.1 ∈ S then
      ⟨(hS.1.2.2.2 hu u.2.2).choose, hS.1.1 (hS.1.2.2.2 hu u.2.2).choose_spec⟩
    else defaultStrategyTwo G u
  refine ⟨τ, fun x hx ↦ hS.2 fun n ↦ ?_⟩
  induction n with
  | zero => simpa using hS.1.2.1
  | succ n ih =>
    rw [Descriptive.seqPrefix_succ]
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · refine hS.1.2.2.1 ih (even_length_seqPrefix_two_mul x.1 k) ?_
      rw [← Descriptive.seqPrefix_succ]; exact x.2 (2 * k + 1)
    · rw [hx k]; dsimp only [τ]; rw [dite_eq_left ih]
      exact (hS.1.2.2.2 ih (odd_length_seqPrefix_two_mul_add_one x.1 k)).choose_spec

/-- **Strategy–quasistrategy equivalence for Player II**: Player II has a winning strategy in `G`
if and only if Player II has a winning quasistrategy in `G`. -/
theorem exists_winningStrategyTwo_iff_exists_winningQuasistrategyTwo (G : GaleStewartGame A) :
    (∃ τ : StrategyTwo G, IsWinningTwo G τ) ↔
      ∃ S : Descriptive.tree A, IsWinningQuasistrategyTwo G S :=
  ⟨fun ⟨τ, hτ⟩ ↦ ⟨quasistrategyOfStrategyTwo G τ, isWinningQuasistrategyTwo_of_isWinningTwo hτ⟩,
    fun ⟨_, hS⟩ ↦ exists_isWinningTwo_of_isWinningQuasistrategyTwo hS⟩

/-! ### Complemented Games, Subgames, and First-Move Duality -/

/-- The complemented game `G.compl` on the same pruned tree with payoff `G.payoffᶜ`. -/
@[expose]
def GaleStewartGame.compl (G : GaleStewartGame A) : GaleStewartGame A where
  tree := G.tree
  isPruned := G.isPruned
  root_mem := G.root_mem
  payoff := G.payoffᶜ

lemma GaleStewartGame.compl_def (G : GaleStewartGame A) :
    G.compl = ⟨G.tree, G.isPruned, G.root_mem, G.payoffᶜ⟩ := rfl

@[simp, grind =]
lemma GaleStewartGame.compl_tree (G : GaleStewartGame A) : G.compl.tree = G.tree := rfl

@[simp, grind =]
lemma GaleStewartGame.compl_payoff (G : GaleStewartGame A) : G.compl.payoff = G.payoffᶜ := rfl

@[simp, grind =]
lemma GaleStewartGame.compl_compl (G : GaleStewartGame A) : G.compl.compl = G := by
  cases G; dsimp [GaleStewartGame.compl]; congr 1; exact _root_.compl_compl _

/-- The residual subgame of `G` rooted at a legal history `u ∈ G.tree`, exchanging player roles
when `u.length` is odd so that Player I of `G.subgame u hu` corresponds to the player whose
turn it is at `u` in `G`. -/
@[expose]
def GaleStewartGame.subgame (G : GaleStewartGame A) (u : List A) (hu : u ∈ G.tree) :
    GaleStewartGame A where
  tree := Descriptive.Tree.subAt G.tree u
  isPruned := G.isPruned.subAt u
  root_mem := by simpa using hu
  payoff :=
    if Even u.length then
      {y : Descriptive.Tree.body (Descriptive.Tree.subAt G.tree u) |
        (⟨PiNat.prependWord u y.1,
          (Descriptive.Tree.body_subAt G.tree u).subset y.2⟩ :
            Descriptive.Tree.body G.tree) ∈ G.payoff}
    else
      {y : Descriptive.Tree.body (Descriptive.Tree.subAt G.tree u) |
        (⟨PiNat.prependWord u y.1,
          (Descriptive.Tree.body_subAt G.tree u).subset y.2⟩ :
            Descriptive.Tree.body G.tree) ∉ G.payoff}

@[simp, grind =]
lemma GaleStewartGame.subgame_tree (G : GaleStewartGame A) (u : List A) (hu : u ∈ G.tree) :
    (G.subgame u hu).tree = Descriptive.Tree.subAt G.tree u := rfl

/-- The role-swapped subgame `G.firstMoveDual a₀ ha₀` after Player I opens with `a₀`
(`[a₀] ∈ G.tree`), in which the original Player II moves first and wins iff the resulting play
avoids `G.payoff`. -/
@[expose]
def GaleStewartGame.firstMoveDual (G : GaleStewartGame A) (a₀ : A) (ha₀ : [a₀] ∈ G.tree) :
    GaleStewartGame A where
  tree := Descriptive.Tree.subAt G.tree [a₀]
  isPruned := G.isPruned.subAt [a₀]
  root_mem := by simpa using ha₀
  payoff := {y : Descriptive.Tree.body (Descriptive.Tree.subAt G.tree [a₀]) |
    (⟨PiNat.prependWord [a₀] y.1,
      (Descriptive.Tree.body_subAt G.tree [a₀]).subset y.2⟩ :
        Descriptive.Tree.body G.tree) ∉ G.payoff}

@[simp, grind =]
lemma GaleStewartGame.firstMoveDual_tree (G : GaleStewartGame A) (a₀ : A)
    (ha₀ : [a₀] ∈ G.tree) :
    (G.firstMoveDual a₀ ha₀).tree = Descriptive.Tree.subAt G.tree [a₀] := rfl

@[simp, grind =]
lemma GaleStewartGame.firstMoveDual_payoff (G : GaleStewartGame A) (a₀ : A)
    (ha₀ : [a₀] ∈ G.tree) :
    (G.firstMoveDual a₀ ha₀).payoff =
      {y : Descriptive.Tree.body (Descriptive.Tree.subAt G.tree [a₀]) |
        (⟨PiNat.prependWord [a₀] y.1,
          (Descriptive.Tree.body_subAt G.tree [a₀]).subset y.2⟩ :
            Descriptive.Tree.body G.tree) ∉ G.payoff} := rfl

/-- The subgame at the singleton history `[a₀]` coincides with `G.firstMoveDual a₀ ha₀`. -/
lemma GaleStewartGame.subgame_singleton_eq_firstMoveDual (G : GaleStewartGame A) (a₀ : A)
    (ha₀ : [a₀] ∈ G.tree) :
    G.subgame [a₀] ha₀ = G.firstMoveDual a₀ ha₀ := by
  simp [GaleStewartGame.subgame, GaleStewartGame.firstMoveDual]

private lemma seqPrefix_prependWord_singleton_succ (a₀ : A) (y : ℕ → A) (n : ℕ) :
    Descriptive.seqPrefix (PiNat.prependWord [a₀] y) (n + 1) =
      a₀ :: Descriptive.seqPrefix y n := by
  refine List.ext_getElem (by simp) fun i hi _ ↦ ?_
  rw [Descriptive.getElem_seqPrefix]
  rcases i with _ | i
  · simp [PiNat.prependWord_apply_of_lt (show 0 < ([a₀] : List A).length by simp)]
  · rw [PiNat.prependWord_apply_of_le (show ([a₀] : List A).length ≤ i + 1 by simp)]; simp

private lemma prependWord_singleton_tail {x : ℕ → A} {a₀ : A} (hx0 : x 0 = a₀) :
    PiNat.prependWord [a₀] (fun n ↦ x (1 + n)) = x :=
  PiNat.prependWord_eq_self (w := [a₀]) (y := x) fun i hi ↦ by
    obtain rfl : i = 0 := by simpa using hi
    simpa using hx0

private def consBody (G : GaleStewartGame A) (a₀ : A)
    (y : Descriptive.Tree.body (Descriptive.Tree.subAt G.tree [a₀])) :
    Descriptive.Tree.body G.tree :=
  ⟨PiNat.prependWord [a₀] y.1, (Descriptive.Tree.body_subAt G.tree [a₀]).subset y.2⟩

private def tailBody (G : GaleStewartGame A) (a₀ : A)
    (x : Descriptive.Tree.body G.tree) (hx0 : x.1 0 = a₀) :
    Descriptive.Tree.body (Descriptive.Tree.subAt G.tree [a₀]) :=
  ⟨fun n ↦ x.1 (1 + n), by
    rw [Descriptive.Tree.body_subAt, Set.mem_preimage, prependWord_singleton_tail hx0]
    exact x.2⟩

private lemma consBody_tailBody (G : GaleStewartGame A) (a₀ : A)
    (x : Descriptive.Tree.body G.tree) (hx0 : x.1 0 = a₀) :
    consBody G a₀ (tailBody G a₀ x hx0) = x :=
  Subtype.ext (prependWord_singleton_tail hx0)

/-- **First-move duality for Player I**: Player I wins `G` if and only if there exists a legal
opening move `a₀` (`[a₀] ∈ G.tree`) such that Player II wins `G.firstMoveDual a₀ ha₀`. -/
theorem exists_isWinningOne_iff_exists_firstMoveDual (G : GaleStewartGame A) :
    (∃ σ : StrategyOne G, IsWinningOne G σ) ↔
      ∃ (a₀ : A) (ha₀ : [a₀] ∈ G.tree),
        ∃ τ : StrategyTwo (G.firstMoveDual a₀ ha₀),
          IsWinningTwo (G.firstMoveDual a₀ ha₀) τ := by
  classical
  constructor
  · rintro ⟨σ, hσ⟩
    let mv₀ := σ ⟨[], G.root_mem, Even.zero⟩
    let a₀ := mv₀.1
    have ha₀ : [a₀] ∈ G.tree := mv₀.2
    refine ⟨a₀, ha₀, fun v ↦ ?_, fun y hy hy_mem ↦ ?_⟩
    · have hv_mem : a₀ :: v.1 ∈ G.tree := by simpa [Descriptive.Tree.mem_subAt] using v.2.1
      have hv_even : Even (a₀ :: v.1).length := by
        rcases v.2.2 with ⟨k, hk⟩; exact ⟨k + 1, by simp [hk, two_mul]; omega⟩
      let mv := σ ⟨a₀ :: v.1, hv_mem, hv_even⟩
      exact ⟨mv.1, by simpa [Descriptive.Tree.mem_subAt, List.cons_append] using mv.2⟩
    · apply hy_mem
      refine hσ fun k ↦ ?_
      rcases k with _ | k
      · dsimp [consBody]; rw [PiNat.prependWord_apply_of_lt (by simp)]; rfl
      · have hpref : Descriptive.seqPrefix (consBody G a₀ y).1 (2 * (k + 1)) =
            a₀ :: Descriptive.seqPrefix y.1 (2 * k + 1) := by
          rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
          exact seqPrefix_prependWord_singleton_succ a₀ y.1 (2 * k + 1)
        have hcoord : (consBody G a₀ y).1 (2 * (k + 1)) = y.1 (2 * k + 1) := by
          dsimp [consBody]
          rw [show 2 * (k + 1) = ([a₀] : List A).length + (2 * k + 1) by simp; omega]
          exact PiNat.prependWord_apply_length_add [a₀] y.1 (2 * k + 1)
        change (consBody G a₀ y).1 (2 * (k + 1)) = _
        rw [hcoord, hy k]
        exact strategyOne_congr σ (by exact hpref.symm)
  · rintro ⟨a₀, ha₀, τ, hτ⟩
    let σ : StrategyOne G := fun u ↦
      match hlist : u.1 with
      | [] => ⟨a₀, ha₀⟩
      | c :: t =>
        if hca : c = a₀ then
          have ht_mem : t ∈ Descriptive.Tree.subAt G.tree [a₀] := by
            have hct : c :: t ∈ G.tree := hlist ▸ u.2.1
            simpa [Descriptive.Tree.mem_subAt, hca] using hct
          have ht_odd : Odd t.length := by
            have hev := u.2.2; rw [hlist, List.length_cons] at hev
            rcases hev with ⟨k, hk⟩; rcases k with _ | k <;> [omega; exact ⟨k, by omega⟩]
          let mv := τ ⟨t, ht_mem, ht_odd⟩
          ⟨mv.1, by
            have hsub : [a₀] ++ (t ++ [mv.1]) ∈ G.tree := by
              simpa [Descriptive.Tree.mem_subAt, List.append_assoc] using mv.2
            simpa [hca] using hsub⟩
        else ⟨(G.isPruned (hlist ▸ u.2.1)).choose, (G.isPruned (hlist ▸ u.2.1)).choose_spec⟩
    refine ⟨σ, fun x hx ↦ ?_⟩
    have hx0 : x.1 0 = a₀ :=
      (hx 0).trans (strategyOne_congr σ
        (u := ⟨Descriptive.seqPrefix x.1 (2 * 0), x.2 (2 * 0),
          even_length_seqPrefix_two_mul x.1 0⟩)
        (v := ⟨[], G.root_mem, Even.zero⟩) (by simp))
    let y := tailBody G a₀ x hx0
    have hy : FollowsStrategyTwo (G.firstMoveDual a₀ ha₀) τ y := fun k ↦ by
      have hpref : Descriptive.seqPrefix x.1 (2 * (k + 1)) =
          a₀ :: Descriptive.seqPrefix y.1 (2 * k + 1) := by
        rw [← consBody_tailBody G a₀ x hx0, show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
        exact seqPrefix_prependWord_singleton_succ a₀ y.1 (2 * k + 1)
      have hstep := hx (k + 1)
      have hev : Even (a₀ :: Descriptive.seqPrefix y.1 (2 * k + 1)).length :=
        hpref ▸ even_length_seqPrefix_two_mul x.1 (k + 1)
      have hsub := strategyOne_congr σ
        (u := ⟨Descriptive.seqPrefix x.1 (2 * (k + 1)), x.2 (2 * (k + 1)),
          even_length_seqPrefix_two_mul x.1 (k + 1)⟩)
        (v := ⟨a₀ :: Descriptive.seqPrefix y.1 (2 * k + 1), hpref ▸ x.2 (2 * (k + 1)), hev⟩)
        hpref
      have hcoord : y.1 (2 * k + 1) = x.1 (2 * (k + 1)) := congrArg x.1 (by omega)
      rw [hcoord, hstep, hsub]
      dsimp only [σ]
      rw [dite_eq_left rfl]
    have hnot := hτ hy
    rw [GaleStewartGame.firstMoveDual_payoff] at hnot
    change ¬ (consBody G a₀ y ∉ G.payoff) at hnot
    rw [not_not, consBody_tailBody G a₀ x hx0] at hnot
    exact hnot

/-- **First-move duality for Player II**: Player II wins `G` if and only if for every legal
opening move `a₀` (`[a₀] ∈ G.tree`), Player I wins `G.firstMoveDual a₀ ha₀`. -/
theorem exists_isWinningTwo_iff_forall_firstMoveDual (G : GaleStewartGame A) :
    (∃ τ : StrategyTwo G, IsWinningTwo G τ) ↔
      ∀ (a₀ : A) (ha₀ : [a₀] ∈ G.tree),
        ∃ σ : StrategyOne (G.firstMoveDual a₀ ha₀),
          IsWinningOne (G.firstMoveDual a₀ ha₀) σ := by
  classical
  constructor
  · rintro ⟨τ, hτ⟩ a₀ ha₀
    refine ⟨fun v ↦ ?_, fun y hy ↦ ?_⟩
    · have hv_mem : a₀ :: v.1 ∈ G.tree := by simpa [Descriptive.Tree.mem_subAt] using v.2.1
      have hv_odd : Odd (a₀ :: v.1).length := by
        rcases v.2.2 with ⟨k, hk⟩; exact ⟨k, by simp [hk, two_mul]⟩
      let mv := τ ⟨a₀ :: v.1, hv_mem, hv_odd⟩
      exact ⟨mv.1, by simpa [Descriptive.Tree.mem_subAt, List.cons_append] using mv.2⟩
    · rw [GaleStewartGame.firstMoveDual_payoff]
      change consBody G a₀ y ∉ G.payoff
      refine hτ fun k ↦ ?_
      have hpref : Descriptive.seqPrefix (consBody G a₀ y).1 (2 * k + 1) =
          a₀ :: Descriptive.seqPrefix y.1 (2 * k) :=
        seqPrefix_prependWord_singleton_succ a₀ y.1 (2 * k)
      have hcoord : (consBody G a₀ y).1 (2 * k + 1) = y.1 (2 * k) := by
        dsimp [consBody]
        rw [show 2 * k + 1 = ([a₀] : List A).length + 2 * k by simp; omega]
        exact PiNat.prependWord_apply_length_add [a₀] y.1 (2 * k)
      rw [hcoord, hy k]
      exact strategyTwo_congr τ (by exact hpref.symm)
  · intro hall
    choose F hF using hall
    let τ : StrategyTwo G := fun u ↦
      match hlist : u.1 with
      | [] => by exfalso; rcases u.2.2 with ⟨k, hk⟩; simp [hlist] at hk
      | a₀ :: t =>
        have hct : a₀ :: t ∈ G.tree := hlist ▸ u.2.1
        have ha₀ : [a₀] ∈ G.tree := Descriptive.Tree.singleton_mem G.tree hct
        have ht_mem : t ∈ Descriptive.Tree.subAt G.tree [a₀] := by
          simpa [Descriptive.Tree.mem_subAt] using hct
        have ht_even : Even t.length := by
          have hodd := u.2.2; rw [hlist, List.length_cons] at hodd
          rcases hodd with ⟨k, hk⟩; exact ⟨k, by omega⟩
        let mv := F a₀ ha₀ ⟨t, ht_mem, ht_even⟩
        ⟨mv.1, by simpa [Descriptive.Tree.mem_subAt, List.cons_append] using mv.2⟩
    refine ⟨τ, fun x hx ↦ ?_⟩
    let a₀ := x.1 0
    have ha₀ : [a₀] ∈ G.tree := by simpa using x.2 1
    let y := tailBody G a₀ x rfl
    have hy : FollowsStrategyOne (G.firstMoveDual a₀ ha₀) (F a₀ ha₀) y := fun k ↦ by
      have hpref : Descriptive.seqPrefix x.1 (2 * k + 1) =
          a₀ :: Descriptive.seqPrefix y.1 (2 * k) := by
        rw [← consBody_tailBody G a₀ x rfl]
        exact seqPrefix_prependWord_singleton_succ a₀ y.1 (2 * k)
      have hstep := hx k
      have hodd : Odd (a₀ :: Descriptive.seqPrefix y.1 (2 * k)).length :=
        hpref ▸ odd_length_seqPrefix_two_mul_add_one x.1 k
      have hsub := strategyTwo_congr τ
        (u := ⟨Descriptive.seqPrefix x.1 (2 * k + 1), x.2 (2 * k + 1),
          odd_length_seqPrefix_two_mul_add_one x.1 k⟩)
        (v := ⟨a₀ :: Descriptive.seqPrefix y.1 (2 * k), hpref ▸ x.2 (2 * k + 1), hodd⟩)
        hpref
      have hcoord : y.1 (2 * k) = x.1 (2 * k + 1) := congrArg x.1 (by omega)
      rw [hcoord, hstep, hsub]
    have hmem := hF a₀ ha₀ hy
    rw [GaleStewartGame.firstMoveDual_payoff] at hmem
    change consBody G a₀ y ∉ G.payoff at hmem
    rwa [consBody_tailBody G a₀ x rfl] at hmem

/-- **First-move determinacy reduction**: if every role-swapped first-move subgame
`G.firstMoveDual a₀ ha₀` is determined, then `G` is determined. -/
theorem isDetermined_of_forall_firstMoveDual (G : GaleStewartGame A)
    (h : ∀ (a₀ : A) (ha₀ : [a₀] ∈ G.tree), IsDetermined (G.firstMoveDual a₀ ha₀)) :
    IsDetermined G := by
  by_cases hex : ∃ (a₀ : A) (ha₀ : [a₀] ∈ G.tree),
      ∃ τ : StrategyTwo (G.firstMoveDual a₀ ha₀),
        IsWinningTwo (G.firstMoveDual a₀ ha₀) τ
  · exact Or.inl ((exists_isWinningOne_iff_exists_firstMoveDual G).mpr hex)
  · refine Or.inr ((exists_isWinningTwo_iff_forall_firstMoveDual G).mpr fun a₀ ha₀ ↦ ?_)
    exact (h a₀ ha₀).resolve_right fun hτ ↦ hex ⟨a₀, ha₀, hτ⟩

end GaleStewartGames

/-! ### Gale–Stewart Open, Closed, Finite-Horizon, and Continuous Determinacy -/

section OpenClosedDeterminacy

variable {A : Type u}

/-- A legal play `x` **follows `σ` from position `u`** if `x` extends `u` and agrees with `σ` at
every even turn `2 * k ≥ u.length`. -/
@[expose]
def FollowsStrategyOneFrom (G : GaleStewartGame A) (u : List A) (σ : StrategyOne G)
    (x : Descriptive.Tree.body G.tree) : Prop :=
  x.1 ∈ PiNat.wordCylinder u ∧
    ∀ k : ℕ, u.length ≤ 2 * k →
      x.1 (2 * k) =
        (σ ⟨Descriptive.seqPrefix x.1 (2 * k), x.2 (2 * k),
          even_length_seqPrefix_two_mul x.1 k⟩).1

lemma followsStrategyOneFrom_def (G : GaleStewartGame A) (u : List A) (σ : StrategyOne G)
    (x : Descriptive.Tree.body G.tree) :
    FollowsStrategyOneFrom G u σ x =
      (x.1 ∈ PiNat.wordCylinder u ∧
        ∀ k : ℕ, u.length ≤ 2 * k →
          x.1 (2 * k) =
            (σ ⟨Descriptive.seqPrefix x.1 (2 * k), x.2 (2 * k),
              even_length_seqPrefix_two_mul x.1 k⟩).1) := rfl

@[simp, grind =]
lemma followsStrategyOneFrom_iff {G : GaleStewartGame A} {u : List A} {σ : StrategyOne G}
    {x : Descriptive.Tree.body G.tree} :
    FollowsStrategyOneFrom G u σ x ↔
      x.1 ∈ PiNat.wordCylinder u ∧
        ∀ k : ℕ, u.length ≤ 2 * k →
          x.1 (2 * k) =
            (σ ⟨Descriptive.seqPrefix x.1 (2 * k), x.2 (2 * k),
              even_length_seqPrefix_two_mul x.1 k⟩).1 := Iff.rfl

/-- Strategy `σ` is **winning for Player I from position `u`** if every legal play following `σ`
from `u` belongs to `G.payoff`. -/
@[expose]
def IsWinningOneFrom (G : GaleStewartGame A) (u : List A) (σ : StrategyOne G) : Prop :=
  ∀ ⦃x : Descriptive.Tree.body G.tree⦄, FollowsStrategyOneFrom G u σ x → x ∈ G.payoff

lemma isWinningOneFrom_def (G : GaleStewartGame A) (u : List A) (σ : StrategyOne G) :
    IsWinningOneFrom G u σ =
      (∀ ⦃x : Descriptive.Tree.body G.tree⦄, FollowsStrategyOneFrom G u σ x → x ∈ G.payoff) := rfl

@[simp, grind =]
lemma isWinningOneFrom_iff {G : GaleStewartGame A} {u : List A} {σ : StrategyOne G} :
    IsWinningOneFrom G u σ ↔
      ∀ ⦃x : Descriptive.Tree.body G.tree⦄, FollowsStrategyOneFrom G u σ x → x ∈ G.payoff :=
  Iff.rfl

/-- Winning from the empty history `[]` coincides with `IsWinningOne`. -/
lemma isWinningOneFrom_nil_iff {G : GaleStewartGame A} {σ : StrategyOne G} :
    IsWinningOneFrom G [] σ ↔ IsWinningOne G σ := by
  simp [IsWinningOneFrom, FollowsStrategyOneFrom, IsWinningOne, FollowsStrategyOne]

private lemma eq_of_append_singleton_prefix {u w : List A} {b₁ b₂ : A}
    (h₁ : u ++ [b₁] <+: w) (h₂ : u ++ [b₂] <+: w) : b₁ = b₂ := by
  have e₁ := h₁.getElem (i := u.length) (by simp)
  have e₂ := h₂.getElem (i := u.length) (by simp)
  simp only [List.getElem_append_right le_rfl, List.getElem_singleton] at e₁ e₂
  exact e₁.trans e₂.symm

private lemma dep_strategyOne_congr {G : GaleStewartGame A} {u : List A}
    (F : ∀ b : A, u ++ [b] ∈ G.tree → StrategyOne G) {b₁ b₂ : A} (hb : b₁ = b₂)
    (h₁ : u ++ [b₁] ∈ G.tree) (h₂ : u ++ [b₂] ∈ G.tree) (w : EvenNode G) :
    (F b₁ h₁ w).1 = (F b₂ h₂ w).1 := by
  subst hb; rfl

private lemma not_exists_isWinningOneFrom_append_of_even {G : GaleStewartGame A}
    {u : List A} (hu_even : Even u.length)
    (hnot : ¬ ∃ σ : StrategyOne G, IsWinningOneFrom G u σ)
    {a : A} (hua : u ++ [a] ∈ G.tree) :
    ¬ ∃ σ : StrategyOne G, IsWinningOneFrom G (u ++ [a]) σ := by
  classical
  rintro ⟨σ', hσ'⟩
  let σ : StrategyOne G := fun w ↦ if hw : w.1 = u then ⟨a, hw ▸ hua⟩ else σ' w
  refine hnot ⟨σ, fun x hx ↦ hσ' ⟨?_, ?_⟩⟩
  · obtain ⟨k, hk⟩ := hu_even
    have hk_len : u.length = 2 * k := by omega
    have hpref_u : Descriptive.seqPrefix x.1 u.length = u :=
      Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp hx.1
    have hx_move : x.1 u.length = a := by
      rw [hk_len, hx.2 k hk_len.le]
      have hseq : Descriptive.seqPrefix x.1 (2 * k) = u := by simpa [hk_len] using hpref_u
      dsimp only [σ]; rw [dite_eq_left hseq]
    rw [Descriptive.mem_wordCylinder_iff_seqPrefix_eq, List.length_append,
      List.length_singleton, Descriptive.seqPrefix_succ, hpref_u, hx_move]
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    have hne : Descriptive.seqPrefix x.1 (2 * k) ≠ u := fun heq ↦ by
      have hlen := congrArg List.length heq
      simp only [Descriptive.length_seqPrefix] at hlen; omega
    rw [hx.2 k (by omega)]; dsimp only [σ]; rw [dite_eq_right hne]

private lemma exists_not_exists_isWinningOneFrom_append_of_odd {G : GaleStewartGame A}
    {u : List A} (_hu : u ∈ G.tree) (_hu_odd : Odd u.length)
    (hnot : ¬ ∃ σ : StrategyOne G, IsWinningOneFrom G u σ) :
    ∃ (b : A) (_hub : u ++ [b] ∈ G.tree),
      ¬ ∃ σ : StrategyOne G, IsWinningOneFrom G (u ++ [b]) σ := by
  classical
  by_contra! hall
  choose F hF using hall
  let σ : StrategyOne G := fun w ↦
    if hw : ∃ (b : A) (hub : u ++ [b] ∈ G.tree), u ++ [b] <+: w.1 then
      F hw.choose hw.choose_spec.choose w
    else defaultStrategyOne G w
  refine hnot ⟨σ, fun x hx ↦ ?_⟩
  let b := x.1 u.length
  have hpref_u : Descriptive.seqPrefix x.1 u.length = u :=
    Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp hx.1
  have hpref_ub : Descriptive.seqPrefix x.1 (u.length + 1) = u ++ [b] := by
    rw [Descriptive.seqPrefix_succ, hpref_u]
  have hub : u ++ [b] ∈ G.tree := hpref_ub ▸ x.2 (u.length + 1)
  refine hF b hub ⟨?_, ?_⟩
  · rw [Descriptive.mem_wordCylinder_iff_seqPrefix_eq, List.length_append,
      List.length_singleton, hpref_ub]
  · intro k hk
    simp only [List.length_append, List.length_singleton] at hk
    have hpref_le : u ++ [b] <+: Descriptive.seqPrefix x.1 (2 * k) :=
      hpref_ub ▸ Descriptive.seqPrefix_prefix_of_le x.1 hk
    have hex : ∃ (b' : A) (hub' : u ++ [b'] ∈ G.tree),
        u ++ [b'] <+: Descriptive.seqPrefix x.1 (2 * k) := ⟨b, hub, hpref_le⟩
    rw [hx.2 k (by omega)]; dsimp only [σ]; rw [dite_eq_left hex]
    exact dep_strategyOne_congr F
      (eq_of_append_singleton_prefix hex.choose_spec.choose_spec hpref_le) _ hub _

/-- Characterization of open subsets of a tree body `Descriptive.Tree.body T` in terms of basic
word cylinders over a discrete alphabet `A`. -/
theorem isOpen_body_iff_forall_wordCylinder [TopologicalSpace A] [DiscreteTopology A]
    (T : Descriptive.tree A) (P : Set (Descriptive.Tree.body T)) :
    IsOpen P ↔
      ∀ x ∈ P, ∃ n : ℕ, ∀ y : Descriptive.Tree.body T,
        y.1 ∈ PiNat.wordCylinder (Descriptive.seqPrefix x.1 n) → y ∈ P := by
  constructor
  · intro hP x hx
    rw [isOpen_induced_iff] at hP
    rcases hP with ⟨U, hU, rfl⟩
    obtain ⟨n, hn⟩ := Descriptive.exists_wordCylinder_seqPrefix_subset hU hx
    exact ⟨n, fun y hy ↦ hn hy⟩
  · intro h
    choose n hn using h
    have hEq : P = ⋃ x : P,
        (Subtype.val : Descriptive.Tree.body T → ℕ → A) ⁻¹'
          PiNat.wordCylinder (Descriptive.seqPrefix x.1.1 (n x.1 x.2)) := by
      ext y
      simp only [Set.mem_iUnion, Set.mem_preimage]
      exact ⟨fun hy ↦ ⟨⟨y, hy⟩, Descriptive.self_mem_wordCylinder_seqPrefix y.1 _⟩,
        fun ⟨⟨x, hx⟩, hy⟩ ↦ hn x hx y hy⟩
    rw [hEq]
    exact isOpen_iUnion fun _ ↦ (PiNat.isOpen_wordCylinder _).preimage continuous_subtype_val

/-- **Gale–Stewart Open Determinacy Theorem**: on any pruned descriptive tree over a discrete
alphabet `A`, every Gale–Stewart game with open payoff in the subspace topology on
`Descriptive.Tree.body G.tree` is determined. -/
theorem galeStewart_openPayoff_determined [TopologicalSpace A] [DiscreteTopology A]
    (G : GaleStewartGame A) (hOpen : IsOpen G.payoff) : IsDetermined G := by
  classical
  by_cases h1 : ∃ σ : StrategyOne G, IsWinningOne G σ
  · exact Or.inl h1
  · have hnot0 : ¬ ∃ σ : StrategyOne G, IsWinningOneFrom G [] σ := by
      simpa [isWinningOneFrom_nil_iff] using h1
    let τ : StrategyTwo G := fun u ↦
      if hu : ¬ ∃ σ : StrategyOne G, IsWinningOneFrom G u.1 σ then
        let hex := exists_not_exists_isWinningOneFrom_append_of_odd u.2.1 u.2.2 hu
        ⟨hex.choose, hex.choose_spec.choose⟩
      else defaultStrategyTwo G u
    refine Or.inr ⟨τ, fun x hx hx_pay ↦ ?_⟩
    have hinv (n : ℕ) :
        ¬ ∃ σ : StrategyOne G, IsWinningOneFrom G (Descriptive.seqPrefix x.1 n) σ := by
      induction n with
      | zero => simpa using hnot0
      | succ n ih =>
        rw [Descriptive.seqPrefix_succ]
        rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
        · exact not_exists_isWinningOneFrom_append_of_even
            (even_length_seqPrefix_two_mul x.1 k) ih
            (by rw [← Descriptive.seqPrefix_succ]; exact x.2 (2 * k + 1))
        · have hx_step := hx k
          dsimp only [τ] at hx_step
          rw [dite_eq_left ih] at hx_step
          rw [hx_step]
          exact (exists_not_exists_isWinningOneFrom_append_of_odd (x.2 (2 * k + 1))
            (odd_length_seqPrefix_two_mul_add_one x.1 k) ih).choose_spec.choose_spec
    obtain ⟨n, hn⟩ := (isOpen_body_iff_forall_wordCylinder G.tree G.payoff).mp hOpen x hx_pay
    exact hinv n ⟨defaultStrategyOne G, fun y hy ↦ hn y hy.1⟩

/-- If `G.payoff` is closed in `Descriptive.Tree.body G.tree`, then every role-swapped first-move
subgame `G.firstMoveDual a₀ ha₀` has open payoff. -/
theorem isOpen_firstMoveDual_of_isClosed [TopologicalSpace A] (G : GaleStewartGame A)
    (hClosed : IsClosed G.payoff) (a₀ : A) (ha₀ : [a₀] ∈ G.tree) :
    IsOpen (G.firstMoveDual a₀ ha₀).payoff := by
  let f : Descriptive.Tree.body (Descriptive.Tree.subAt G.tree [a₀]) →
      Descriptive.Tree.body G.tree :=
    fun y ↦ ⟨PiNat.prependWord [a₀] y.1,
      (Descriptive.Tree.body_subAt G.tree [a₀]).subset y.2⟩
  have hf_cont : Continuous f :=
    Continuous.subtype_mk
      ((PiNat.continuous_prependWord [a₀]).comp continuous_subtype_val) _
  exact hClosed.isOpen_compl.preimage hf_cont

/-- **Gale–Stewart Closed Determinacy Theorem**: on any pruned descriptive tree over a discrete
alphabet `A`, every Gale–Stewart game with closed payoff in `Descriptive.Tree.body G.tree` is
determined. -/
theorem galeStewart_closedPayoff_determined [TopologicalSpace A] [DiscreteTopology A]
    (G : GaleStewartGame A) (hClosed : IsClosed G.payoff) : IsDetermined G :=
  isDetermined_of_forall_firstMoveDual G fun a₀ ha₀ ↦
    galeStewart_openPayoff_determined (G.firstMoveDual a₀ ha₀)
      (isOpen_firstMoveDual_of_isClosed G hClosed a₀ ha₀)

/-- **Gale–Stewart Clopen Determinacy**: every Gale–Stewart game with clopen payoff over a
discrete alphabet is determined. -/
theorem galeStewart_clopenPayoff_determined [TopologicalSpace A] [DiscreteTopology A]
    (G : GaleStewartGame A) (hClopen : IsClopen G.payoff) : IsDetermined G :=
  galeStewart_openPayoff_determined G hClopen.isOpen

/-- Any payoff set on `Descriptive.Tree.body G.tree` that depends only on the first `N` moves
is clopen over a discrete alphabet. -/
theorem isClopen_of_finiteHorizon [TopologicalSpace A] [DiscreteTopology A]
    (G : GaleStewartGame A) (N : ℕ)
    (hN : ∀ x y : Descriptive.Tree.body G.tree,
      Descriptive.seqPrefix x.1 N = Descriptive.seqPrefix y.1 N →
        (x ∈ G.payoff ↔ y ∈ G.payoff)) :
    IsClopen G.payoff := by
  have hOpen : IsOpen G.payoff := by
    refine (isOpen_body_iff_forall_wordCylinder G.tree G.payoff).mpr fun x hx ↦
      ⟨N, fun y hy ↦ ?_⟩
    have hpref : Descriptive.seqPrefix y.1 N = Descriptive.seqPrefix x.1 N := by
      simpa using Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp hy
    exact (hN y x hpref).mpr hx
  have hClosed : IsClosed G.payoff := by
    rw [← isOpen_compl_iff]
    refine (isOpen_body_iff_forall_wordCylinder G.tree G.payoffᶜ).mpr fun x hx ↦
      ⟨N, fun y hy hmem ↦ hx ?_⟩
    have hpref : Descriptive.seqPrefix y.1 N = Descriptive.seqPrefix x.1 N := by
      simpa using Descriptive.mem_wordCylinder_iff_seqPrefix_eq.mp hy
    exact (hN y x hpref).mp hmem
  exact ⟨hClosed, hOpen⟩

/-- **Zermelo Finite-Horizon Determinacy**: if `G.payoff` depends only on the first `N` moves,
then `G` is determined. -/
theorem zermelo_finiteHorizon_determined [TopologicalSpace A] [DiscreteTopology A]
    (G : GaleStewartGame A) (N : ℕ)
    (hN : ∀ x y : Descriptive.Tree.body G.tree,
      Descriptive.seqPrefix x.1 N = Descriptive.seqPrefix y.1 N →
        (x ∈ G.payoff ↔ y ∈ G.payoff)) :
    IsDetermined G :=
  galeStewart_clopenPayoff_determined G (isClopen_of_finiteHorizon G N hN)

/-- Finite-horizon determinacy for payoffs defined by membership of the `N`-move prefix in a
target set `S : Set (List A)`. -/
theorem zermelo_prefixSet_determined [TopologicalSpace A] [DiscreteTopology A]
    (G : GaleStewartGame A) (N : ℕ) (S : Set (List A))
    (hS : G.payoff = {x : Descriptive.Tree.body G.tree | Descriptive.seqPrefix x.1 N ∈ S}) :
    IsClopen G.payoff ∧ IsDetermined G := by
  have hcl : IsClopen G.payoff :=
    isClopen_of_finiteHorizon G N fun x y hxy ↦ by simp [hS, hxy]
  exact ⟨hcl, galeStewart_clopenPayoff_determined G hcl⟩

/-- For any continuous Boolean-valued payoff function `f : Descriptive.Tree.body G.tree → Bool`,
the accepting set `{x | f x = true}` is clopen. -/
theorem isClopen_continuousBoolPreimage [TopologicalSpace A] (G : GaleStewartGame A)
    (f : Descriptive.Tree.body G.tree → Bool) (hf : Continuous f) :
    IsClopen {x : Descriptive.Tree.body G.tree | f x = true} :=
  ⟨(isClosed_discrete ({true} : Set Bool)).preimage hf,
    (isOpen_discrete ({true} : Set Bool)).preimage hf⟩

/-- **Continuous Boolean-Payoff Determinacy**: if `G.payoff = {x | f x = true}` for a continuous
function `f : Descriptive.Tree.body G.tree → Bool`, then `G` is determined. -/
theorem galeStewart_continuousPayoff_determined [TopologicalSpace A] [DiscreteTopology A]
    (G : GaleStewartGame A) (f : Descriptive.Tree.body G.tree → Bool) (hf : Continuous f)
    (hpay : G.payoff = {x : Descriptive.Tree.body G.tree | f x = true}) :
    IsDetermined G :=
  galeStewart_clopenPayoff_determined G
    (hpay ▸ isClopen_continuousBoolPreimage G f hf)

end OpenClosedDeterminacy

end SetTheory.KonigDeltaDeterminacy
