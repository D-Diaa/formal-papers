module

public import PaperLib.Order.LinearOrder.BakerGame.Game
public import PaperLib.Order.LinearOrder.BakerGame.SigmaWellOrdered
public import Mathlib.Order.Prod.Lex.Basic
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Data.Rat.Denumerable
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Arithmetic
import TauCeti.SetTheory.Cardinal.AlephOne

/-!
# Partition-Calculus and Ordered-Block Theorems for the Baker Game

This module bridges $\sigma$-well-ordered chains
(`PaperLib.Order.LinearOrder.BakerGame.SigmaWellOrdered`) and the Baker--Cantor game $BG(X, S)$
(`PaperLib.Order.LinearOrder.BakerGame.Game`), establishing:

1. **Countable unions and interval clamping**: closure of
   `PaperLib.Order.HasWinningBakerStrategyII` under empty sets, countable unions
   (`PaperLib.Order.hasWinningBakerStrategyII_iUnion_nat`), binary unions
   (`PaperLib.Order.HasWinningBakerStrategyII.union`), and upper-bounded intersections
   (`PaperLib.Order.HasWinningBakerStrategyII.inter_Iio`).
2. **$\sigma$-well-ordered chains**: Player II has a winning strategy on every
   $\sigma$-well-ordered subset
   (`PaperLib.Order.hasWinningBakerStrategyII_of_isSigmaWellOrderedSet`) and on the ambient space
   whenever $X$ is $\sigma$-well-ordered
   (`PaperLib.Order.hasWinningBakerStrategyII_of_isSigmaWellOrdered`).
3. **Ordered-block transfer theorems**: if $S = \bigcup_{i \in \iota} S_i$ is decomposed into
   order-separated blocks ($S_i <_s S_j$ for $i < j$) on each of which Player II wins, and $\iota$
   is either well-ordered
   (`PaperLib.Order.hasWinningBakerStrategyII_iUnion_of_ltSet_wellFoundedLT`) or converse
   well-ordered (`PaperLib.Order.hasWinningBakerStrategyII_iUnion_of_ltSet_wellFoundedGT`), then
   Player II has a winning strategy on $S$ (along with the dual decreasing-block version
   `PaperLib.Order.hasWinningBakerStrategyII_iUnion_of_gtSet_wellFoundedGT`).
4. **Converse $\sigma$-well-ordered and $\sigma$-scattered $\omega_1$-free chains**: via
   Todorčević's theorem and order duality, Player II wins on any subset whose dual is
   $\sigma$-well-ordered
   (`PaperLib.Order.hasWinningBakerStrategyII_of_isSigmaWellOrderedSet_dual`), and in particular on
   any $\sigma$-scattered, $\omega_1$-free subset
   (`PaperLib.Order.hasWinningBakerStrategyII_of_isSigmaScatteredSet_of_omega1Free`).
5. **Lexicographic products $\kappa \cdot L$ and cardinality constructions**: Player II wins on
   every subset of $\kappa \timesₗ L$ when $\kappa$ is well-ordered and Player II wins on every
   subset of $L$ (`PaperLib.Order.hasWinningBakerStrategyII_lex_prod`,
   `PaperLib.Order.hasWinningBakerStrategyII_lex_prod_rat`), yielding densely ordered linear
   orders without endpoints of every infinite cardinality $\kappa$ on which Player II wins on
   every subset (`PaperLib.Order.exists_denselyOrdered_card_eq_forall_hasWinningBakerStrategyII`),
   together with concrete witnesses (`PaperLib.Order.hasWinningBakerStrategyII_rat_real`,
   `PaperLib.Order.hasWinningBakerStrategyII_omega1Dual_lex_rat`,
   `PaperLib.Order.isEmpty_bakerPlayerTwoStrategy_unitInterval`).

## Main declarations

- `PaperLib.Order.hasWinningBakerStrategyII_empty`,
  `PaperLib.Order.hasWinningBakerStrategyII_iUnion_nat`,
  `PaperLib.Order.HasWinningBakerStrategyII.iUnion_nat`,
  `PaperLib.Order.HasWinningBakerStrategyII.union`,
  `PaperLib.Order.HasWinningBakerStrategyII.inter_Iio`
- `PaperLib.Order.hasWinningBakerStrategyII_of_isSigmaWellOrderedSet`,
  `PaperLib.Order.hasWinningBakerStrategyII_of_isSigmaWellOrdered`
- `PaperLib.Order.hasWinningBakerStrategyII_iUnion_of_ltSet_wellFoundedLT`,
  `PaperLib.Order.hasWinningBakerStrategyII_iUnion_of_ltSet_wellFoundedGT`,
  `PaperLib.Order.hasWinningBakerStrategyII_iUnion_of_gtSet_wellFoundedGT`
- `PaperLib.Order.hasWinningBakerStrategyII_of_isSigmaWellOrderedSet_dual`,
  `PaperLib.Order.hasWinningBakerStrategyII_of_isSigmaScatteredSet_of_omega1Free`,
  `PaperLib.Order.hasWinningBakerStrategyII_of_isSigmaScatteredSet_of_ambient_omega1Free`
- `PaperLib.Order.hasWinningBakerStrategyII_lex_prod`,
  `PaperLib.Order.hasWinningBakerStrategyII_lex_prod_rat`,
  `PaperLib.Order.exists_denselyOrdered_card_eq_forall_hasWinningBakerStrategyII`
- `PaperLib.Order.hasWinningBakerStrategyII_rat_real`,
  `PaperLib.Order.hasWinningBakerStrategyII_omega1Dual_lex_rat`,
  `PaperLib.Order.isEmpty_bakerPlayerTwoStrategy_unitInterval`

## References

- M. H. Baker, *Uncountable Sets and an Infinite Real Number Game* (2007),
  doi:10.1080/0025570x.2007.11953513.
- S. Todorčević, *Partition relations for partially ordered sets* (1985),
  doi:10.1007/bf02392535.
- J. G. Rosenstein, *Linear Orderings*, Academic Press, 1982, ISBN 978-0-12-597680-0.
- T. Jech, *Set Theory*, Springer-Verlag, 2003, doi:10.1007/3-540-44761-x.
-/

public section

universe u v

open Cardinal Ordinal OrderDual Set

namespace PaperLib.Order

section CountableUnionsAndClamping

private lemma list_ofFn_succ_eq {α : Type*} (f : ℕ → α) (k : ℕ) :
    (List.ofFn fun i : Fin (k + 1) ↦ f i) = (List.ofFn fun i : Fin k ↦ f i) ++ [f k] := by
  simpa using List.ofFn_succ' (f := fun i : Fin (k + 1) ↦ f i)

private lemma list_ofFn_succ_two_eq {α : Type*} (f : ℕ → α) (k : ℕ) :
    (List.ofFn fun i : Fin (k + 2) ↦ f i) =
      (List.ofFn fun i : Fin k ↦ f i) ++ [f k, f (k + 1)] := by
  rw [List.ofFn_succ']
  have h1 := congrArg (· ++ [f (k + 1)]) (List.ofFn_succ' (f := fun i : Fin (k + 1) ↦ f i))
  simpa [List.append_assoc] using h1

private lemma list_ofFn_succ_reverse {α : Type*} (f : ℕ → α) (k : ℕ) :
    (List.ofFn fun i : Fin (k + 1) ↦ f i).reverse =
      f k :: (List.ofFn fun i : Fin k ↦ f i).reverse := by
  rw [list_ofFn_succ_eq]
  simp [List.reverse_append]

private lemma list_ofFn_succ_two_reverse {α : Type*} (f : ℕ → α) (k : ℕ) :
    (List.ofFn fun i : Fin (k + 2) ↦ f i).reverse =
      f (k + 1) :: f k :: (List.ofFn fun i : Fin k ↦ f i).reverse := by
  rw [list_ofFn_succ_two_eq]
  simp [List.reverse_append]

/-- Player II has a winning strategy on the empty set in any nonempty densely ordered linear
order without maximal element. -/
theorem hasWinningBakerStrategyII_empty (X : Type*) [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] :
    HasWinningBakerStrategyII (∅ : Set X) :=
  hasWinningBakerStrategyII_of_countable countable_empty

private noncomputable def iUnionNatBound {X : Type*} [LinearOrder X] [Nonempty X]
    (τ : ℕ → BakerPlayerTwoStrategy X) : List X → X
  | [] => Classical.arbitrary X
  | a :: rest =>
    Finset.univ.inf' Finset.univ_nonempty fun i : Fin (a :: rest).length ↦
      (τ i.1).move ((a :: rest).drop i.1)

private lemma iUnionNatBound_le {X : Type*} [LinearOrder X] [Nonempty X]
    (τ : ℕ → BakerPlayerTwoStrategy X) {l : List X} {n : ℕ} (hn : n < l.length) :
    iUnionNatBound τ l ≤ (τ n).move (l.drop n) := by
  cases l with
  | nil => simp at hn
  | cons a rest =>
    dsimp [iUnionNatBound]
    exact Finset.inf'_le (fun i : Fin (a :: rest).length ↦ (τ i.1).move ((a :: rest).drop i.1))
      (Finset.mem_univ (⟨n, hn⟩ : Fin (a :: rest).length))

private lemma iUnionNatBound_singleton_gt {X : Type*} [LinearOrder X] [Nonempty X]
    (τ : ℕ → BakerPlayerTwoStrategy X) (a : X) :
    a < iUnionNatBound τ [a] := by
  dsimp [iUnionNatBound]
  rw [Finset.lt_inf'_iff]
  intro i _
  have hi0 : i.1 = 0 := Nat.lt_one_iff.mp i.2
  simpa [hi0] using (τ 0).move_singleton_gt a

private lemma iUnionNatBound_concat_gt {X : Type*} [LinearOrder X] [Nonempty X]
    (τ : ℕ → BakerPlayerTwoStrategy X) (h : List X) (aPrev a : X)
    (h1 : aPrev < a) (h2 : a < iUnionNatBound τ (h ++ [aPrev])) :
    a < iUnionNatBound τ (h ++ [aPrev, a]) := by
  have hlt_all :
      ∀ i : Fin (h ++ [aPrev, a]).length,
        a < (τ i.1).move ((h ++ [aPrev, a]).drop i.1) := by
    intro i
    have hi : i.1 < h.length + 2 := by simpa using i.2
    by_cases hi_last : i.1 = h.length + 1
    · let k : ℕ := i.1
      have hdrop : (h ++ [aPrev, a]).drop k = [a] := by
        have hlen : (h ++ [aPrev]).length = k := by simp [k, hi_last]
        have hl' : h ++ [aPrev, a] = (h ++ [aPrev]) ++ [a] := by simp
        rw [hl', ← hlen, List.drop_left]
      change a < (τ i.1).move ((h ++ [aPrev, a]).drop k)
      rw [hdrop]
      exact (τ i.1).move_singleton_gt a
    · have hi_lt : i.1 < (h ++ [aPrev]).length := by
        simp only [List.length_append, List.length_cons, List.length_nil]
        omega
      have hi_le : i.1 ≤ h.length := by omega
      have h2i : a < (τ i.1).move ((h ++ [aPrev]).drop i.1) :=
        lt_of_lt_of_le h2 (iUnionNatBound_le τ hi_lt)
      have hdrop1 : (h ++ [aPrev]).drop i.1 = h.drop i.1 ++ [aPrev] :=
        List.drop_append_of_le_length hi_le
      have hdrop2 : (h ++ [aPrev, a]).drop i.1 = h.drop i.1 ++ [aPrev, a] :=
        List.drop_append_of_le_length hi_le
      rw [hdrop1] at h2i
      rw [hdrop2]
      exact ((τ i.1).move_concat_between (h.drop i.1) aPrev a h1 h2i).1
  cases h with
  | nil =>
    dsimp [iUnionNatBound]
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hlt_all i
  | cons a₀ t =>
    dsimp [iUnionNatBound]
    rw [Finset.lt_inf'_iff]
    intro i _
    exact hlt_all i

private noncomputable def iUnionNatMoveRev {X : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] (τ : ℕ → BakerPlayerTwoStrategy X) : List X → X
  | [] => Classical.arbitrary X
  | [a] => Classical.choose (exists_between (iUnionNatBound_singleton_gt τ a))
  | a :: aPrev :: rest =>
    let prevRev := aPrev :: rest
    let bPrev := iUnionNatMoveRev τ prevRev
    let bound := iUnionNatBound τ (a :: prevRev).reverse
    @dite _ (aPrev < a ∧ a < bPrev) (Classical.propDecidable _)
      (fun h ↦
        @dite _ (a < bound) (Classical.propDecidable _)
          (fun hb ↦ Classical.choose (exists_between (lt_min h.2 hb)))
          (fun _ ↦ Classical.choose (exists_between h.2)))
      (fun _ ↦ Classical.choose (exists_gt a))

private lemma iUnionNatMoveRev_gt {X : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] (τ : ℕ → BakerPlayerTwoStrategy X) (lRev : List X) (a : X) :
    a < iUnionNatMoveRev τ (a :: lRev) := by
  cases lRev with
  | nil => exact (Classical.choose_spec (exists_between (iUnionNatBound_singleton_gt τ a))).1
  | cons aPrev rest =>
    dsimp [iUnionNatMoveRev]
    split_ifs with h hb
    · exact (Classical.choose_spec (exists_between (lt_min h.2 hb))).1
    · exact (Classical.choose_spec (exists_between h.2)).1
    · exact Classical.choose_spec (exists_gt a)

/-- If $X$ is a nonempty densely ordered linear order without maximal element and
$(S_n)_{n \in \mathbb{N}}$ is a countable family of subsets on each of which Player II has a
winning strategy, then Player II has a winning strategy on $\bigcup_{n \in \mathbb{N}} S_n$. -/
theorem hasWinningBakerStrategyII_iUnion_nat {X : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] (S : ℕ → Set X)
    (hwin : ∀ n : ℕ, HasWinningBakerStrategyII (S n)) :
    HasWinningBakerStrategyII (⋃ n, S n) := by
  classical
  let τ : ℕ → BakerPlayerTwoStrategy X :=
    fun n ↦ Classical.choose (hasWinningBakerStrategyII_iff.mp (hwin n))
  have hτ : ∀ n, (τ n).IsWinningFor (S n) :=
    fun n ↦ Classical.choose_spec (hasWinningBakerStrategyII_iff.mp (hwin n))
  let moveRev := iUnionNatMoveRev τ
  refine hasWinningBakerStrategyII_iff.mpr ⟨{
    move := fun l ↦ moveRev l.reverse
    move_singleton_gt := fun a ↦ iUnionNatMoveRev_gt τ [] a
    move_concat_between := fun h a_prev a h1 h2 ↦ by
      have hrev2 : (h ++ [a_prev, a]).reverse = a :: a_prev :: h.reverse := by
        simp [List.reverse_append]
      have hrev1 : (h ++ [a_prev]).reverse = a_prev :: h.reverse := by
        simp [List.reverse_append]
      refine ⟨?_, ?_⟩
      · rw [hrev2]
        exact iUnionNatMoveRev_gt τ (a_prev :: h.reverse) a
      · rw [hrev2, hrev1]
        have h2' : a < moveRev (a_prev :: h.reverse) := by
          rw [← hrev1]
          exact h2
        dsimp [moveRev, iUnionNatMoveRev]
        rw [dite_eq_left_of_eq_true (eq_true (And.intro h1 h2'))]
        split_ifs with hb
        · exact lt_of_lt_of_le (Classical.choose_spec (exists_between (lt_min h2' hb))).2
            (min_le_left _ _)
        · exact (Classical.choose_spec (exists_between h2')).2
  }, BakerPlayerTwoStrategy.isWinningFor_iff.mpr fun a ha ⟨x, hxU, hx⟩ ↦ ?_⟩
  have ha' := BakerPlayerTwoStrategy.isLegalPlay_iff.mp ha
  let b : ℕ → X := fun n ↦ moveRev (List.ofFn fun i : Fin (n + 1) ↦ a i).reverse
  have hb_bound :
      ∀ n : ℕ, b n < iUnionNatBound τ (List.ofFn fun i : Fin (n + 1) ↦ a i) := by
    intro n
    induction n with
    | zero =>
      exact (Classical.choose_spec (exists_between (iUnionNatBound_singleton_gt τ (a 0)))).2
    | succ k ih =>
      have hk := ha' k
      have hprev := list_ofFn_succ_eq a k
      have hcurr := list_ofFn_succ_two_eq a k
      have hrev_curr := list_ofFn_succ_two_reverse a k
      have hrev_prev := list_ofFn_succ_reverse a k
      have h2_bound : a (k + 1) < iUnionNatBound τ ((List.ofFn fun i : Fin k ↦ a i) ++ [a k]) := by
        rw [← hprev]
        exact hk.2.trans ih
      have hb_next :
          a (k + 1) < iUnionNatBound τ (List.ofFn fun i : Fin (k + 2) ↦ a i) := by
        rw [hcurr]
        exact iUnionNatBound_concat_gt τ _ (a k) (a (k + 1)) hk.1 h2_bound
      have hrev_eq :
          (a (k + 1) :: a k :: (List.ofFn fun i : Fin k ↦ a i).reverse).reverse =
            List.ofFn fun i : Fin (k + 2) ↦ a i := by
        rw [← hrev_curr, List.reverse_reverse]
      have hk2 : a (k + 1) < moveRev (a k :: (List.ofFn fun i : Fin k ↦ a i).reverse) := by
        rw [← hrev_prev]
        exact hk.2
      have hb_next' :
          a (k + 1) < iUnionNatBound τ
            (a (k + 1) :: a k :: (List.ofFn fun i : Fin k ↦ a i).reverse).reverse :=
        hrev_eq.symm ▸ hb_next
      dsimp [b, moveRev]
      rw [hrev_curr]
      dsimp [iUnionNatMoveRev]
      rw [dite_eq_left_of_eq_true (eq_true (And.intro hk.1 hk2)),
        dite_eq_left_of_eq_true (eq_true hb_next')]
      have hres := lt_of_lt_of_le
        (Classical.choose_spec (exists_between (lt_min hk2 hb_next'))).2
        (min_le_right _ _)
      simpa [hrev_eq] using hres
  obtain ⟨n, hxSn⟩ := mem_iUnion.mp hxU
  have hdrop :
      ∀ n m : ℕ, ∀ f : ℕ → X,
        (List.ofFn fun i : Fin (n + m) ↦ f i).drop n =
          List.ofFn fun i : Fin m ↦ f (n + i) := by
    intro n m f
    induction m with
    | zero => simp
    | succ m ih =>
      rw [← Nat.add_assoc, List.ofFn_succ', List.concat_eq_append]
      have hlen : n ≤ (List.ofFn fun i : Fin (n + m) ↦ f i.castSucc).length := by simp
      rw [List.drop_append_of_le_length hlen]
      have hcast :
          (List.ofFn fun i : Fin (n + m) ↦ f i.castSucc) =
            List.ofFn fun i : Fin (n + m) ↦ f i := rfl
      rw [hcast, ih]
      simpa using (List.ofFn_succ' (f := fun i : Fin (m + 1) ↦ f (n + i))).symm
  have hb_tau :
      ∀ k : ℕ, b (n + k) < (τ n).move (List.ofFn fun i : Fin (k + 1) ↦ a (n + i)) := by
    intro k
    have hlen : n < (List.ofFn fun i : Fin (n + (k + 1)) ↦ a i).length := by simp
    have hle := iUnionNatBound_le τ hlen
    rw [hdrop n (k + 1) a] at hle
    exact (hb_bound (n + k)).trans_le (by simpa [Nat.add_assoc] using hle)
  have ha_sub : (τ n).IsLegalPlay (fun k ↦ a (n + k)) :=
    BakerPlayerTwoStrategy.isLegalPlay_iff.mpr fun k ↦ by
      have hk := ha' (n + k)
      refine ⟨by simpa [Nat.add_assoc] using hk.1, ?_⟩
      have h2 := hk.2.trans (hb_tau k)
      simpa [Nat.add_assoc] using h2
  refine BakerPlayerTwoStrategy.isWinningFor_iff.mp (hτ n)
    (fun k ↦ a (n + k)) ha_sub ⟨x, hxSn, fun k ↦ ?_⟩
  exact ⟨(hx (n + k)).1, (hx (n + k)).2.trans (hb_tau k)⟩

/-- Dot-notation wrapper for `PaperLib.Order.hasWinningBakerStrategyII_iUnion_nat`. -/
theorem HasWinningBakerStrategyII.iUnion_nat {X : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] {S : ℕ → Set X}
    (hwin : ∀ n : ℕ, HasWinningBakerStrategyII (S n)) :
    HasWinningBakerStrategyII (⋃ n, S n) :=
  hasWinningBakerStrategyII_iUnion_nat S hwin

/-- If Player II has winning strategies on $S_1$ and $S_2$, then Player II has a winning strategy
on $S_1 \cup S_2$. -/
theorem HasWinningBakerStrategyII.union {X : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] {S₁ S₂ : Set X}
    (h1 : HasWinningBakerStrategyII S₁) (h2 : HasWinningBakerStrategyII S₂) :
    HasWinningBakerStrategyII (S₁ ∪ S₂) := by
  let F : ℕ → Set X := fun n ↦ if n = 0 then S₁ else S₂
  have hF : ∀ n : ℕ, HasWinningBakerStrategyII (F n) := fun n ↦ by
    cases n with
    | zero => exact h1
    | succ _ => exact h2
  refine (hasWinningBakerStrategyII_iUnion_nat F hF).mono ?_
  rintro x (hx₁ | hx₂)
  · exact mem_iUnion.mpr ⟨0, hx₁⟩
  · exact mem_iUnion.mpr ⟨1, hx₂⟩

private noncomputable def familyStrategy {X : Type*} [LinearOrder X] [Nonempty X]
    (strat : X → BakerPlayerTwoStrategy X) : BakerPlayerTwoStrategy X where
  move
    | [] => Classical.arbitrary X
    | a₀ :: rest => (strat a₀).move (a₀ :: rest)
  move_singleton_gt a₀ := (strat a₀).move_singleton_gt a₀
  move_concat_between h a_prev a h1 h2 := by
    cases h with
    | nil => exact (strat a_prev).move_concat_between [] a_prev a h1 h2
    | cons a₀ t => exact (strat a₀).move_concat_between (a₀ :: t) a_prev a h1 h2

private lemma familyStrategy_move_ofFn {X : Type*} [LinearOrder X] [Nonempty X]
    (strat : X → BakerPlayerTwoStrategy X) (a : ℕ → X) (n : ℕ) :
    (familyStrategy strat).move (List.ofFn fun i : Fin (n + 1) ↦ a i) =
      (strat (a 0)).move (List.ofFn fun i : Fin (n + 1) ↦ a i) := by
  rw [List.ofFn_succ]
  rfl

private lemma familyStrategy_isLegalPlay_iff {X : Type*} [LinearOrder X] [Nonempty X]
    (strat : X → BakerPlayerTwoStrategy X) (a : ℕ → X) :
    (familyStrategy strat).IsLegalPlay a ↔ (strat (a 0)).IsLegalPlay a := by
  simp only [BakerPlayerTwoStrategy.isLegalPlay_iff, familyStrategy_move_ofFn]

private noncomputable def clampBelowRunRev {X : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] (τ : BakerPlayerTwoStrategy X) (u : X) : List X → X
  | [] => Classical.arbitrary X
  | [a₀] =>
    @dite _ (a₀ < u) (Classical.propDecidable _)
      (fun h ↦ Classical.choose (exists_between (lt_min h (τ.move_singleton_gt a₀))))
      (fun _ ↦ Classical.choose (exists_gt a₀))
  | a :: aPrev :: rest =>
    let prevRev := aPrev :: rest
    let bPrev := clampBelowRunRev τ u prevRev
    @dite _ (aPrev < a ∧ a < bPrev) (Classical.propDecidable _)
      (fun h ↦
        let bStar := τ.move (a :: prevRev).reverse
        @dite _ (a < bStar) (Classical.propDecidable _)
          (fun hab ↦ Classical.choose (exists_between (lt_min h.2 hab)))
          (fun _ ↦ Classical.choose (exists_between h.2)))
      (fun _ ↦ Classical.choose (exists_gt a))

private lemma clampBelowRunRev_gt {X : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] (τ : BakerPlayerTwoStrategy X) (u : X)
    (lRev : List X) (a : X) :
    a < clampBelowRunRev τ u (a :: lRev) := by
  cases lRev with
  | nil =>
    dsimp [clampBelowRunRev]
    split_ifs with h
    · exact (Classical.choose_spec (exists_between (lt_min h (τ.move_singleton_gt a)))).1
    · exact Classical.choose_spec (exists_gt a)
  | cons aPrev rest =>
    dsimp [clampBelowRunRev]
    split_ifs with h hab
    · exact (Classical.choose_spec (exists_between (lt_min h.2 hab))).1
    · exact (Classical.choose_spec (exists_between h.2)).1
    · exact Classical.choose_spec (exists_gt a)

private noncomputable def clampBelowStrategy {X : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] (τ : BakerPlayerTwoStrategy X) (u : X) :
    BakerPlayerTwoStrategy X where
  move l := clampBelowRunRev τ u l.reverse
  move_singleton_gt a := clampBelowRunRev_gt τ u [] a
  move_concat_between h a_prev a h1 h2 := by
    have hrev2 : (h ++ [a_prev, a]).reverse = a :: a_prev :: h.reverse := by
      simp [List.reverse_append]
    have hrev1 : (h ++ [a_prev]).reverse = a_prev :: h.reverse := by
      simp [List.reverse_append]
    refine ⟨?_, ?_⟩
    · rw [hrev2]
      exact clampBelowRunRev_gt τ u (a_prev :: h.reverse) a
    · rw [hrev2, hrev1]
      have h2' : a < clampBelowRunRev τ u (a_prev :: h.reverse) := by
        rw [← hrev1]
        exact h2
      dsimp [clampBelowRunRev]
      rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2'⟩)]
      split_ifs with hab
      · exact lt_of_lt_of_le (Classical.choose_spec (exists_between (lt_min h2' hab))).2
          (min_le_left _ _)
      · exact (Classical.choose_spec (exists_between h2')).2

private lemma clampBelowStrategy_move_singleton_lt {X : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] (τ : BakerPlayerTwoStrategy X) {u a₀ : X} (ha₀ : a₀ < u) :
    (clampBelowStrategy τ u).move [a₀] < u := by
  change clampBelowRunRev τ u [a₀] < u
  dsimp [clampBelowRunRev]
  rw [dite_eq_left_of_eq_true (eq_true ha₀)]
  exact lt_of_lt_of_le
    (Classical.choose_spec (exists_between (lt_min ha₀ (τ.move_singleton_gt a₀)))).2
    (min_le_left _ _)

private lemma clampBelowStrategy_isWinningFor {X : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] {τ : BakerPlayerTwoStrategy X} {S : Set X}
    (hτ : τ.IsWinningFor S) (u : X) :
    (clampBelowStrategy τ u).IsWinningFor (S ∩ Iio u) := by
  rw [BakerPlayerTwoStrategy.isWinningFor_iff]
  intro a ha ⟨x, ⟨hxS, hxu⟩, hx⟩
  have ha' := BakerPlayerTwoStrategy.isLegalPlay_iff.mp ha
  by_cases ha₀ : a 0 < u
  · let b : ℕ → X := fun n ↦ (clampBelowStrategy τ u).move (List.ofFn fun i : Fin (n + 1) ↦ a i)
    have hb_lt :
        ∀ n : ℕ, b n < τ.move (List.ofFn fun i : Fin (n + 1) ↦ a i) := by
      intro n
      induction n with
      | zero =>
        change clampBelowRunRev τ u [a 0] < τ.move [a 0]
        dsimp [clampBelowRunRev]
        rw [dite_eq_left_of_eq_true (eq_true ha₀)]
        exact lt_of_lt_of_le
          (Classical.choose_spec (exists_between (lt_min ha₀ (τ.move_singleton_gt (a 0))))).2
          (min_le_right _ _)
      | succ k ih =>
        have hk := ha' k
        have hprev := list_ofFn_succ_eq a k
        have hcurr := list_ofFn_succ_two_eq a k
        have hrev_curr := list_ofFn_succ_two_reverse a k
        have hrev_prev := list_ofFn_succ_reverse a k
        have hrev_eq :
            (a (k + 1) :: a k :: (List.ofFn fun i : Fin k ↦ a i).reverse).reverse =
              List.ofFn fun i : Fin (k + 2) ↦ a i := by
          rw [← hrev_curr, List.reverse_reverse]
        have hab :
            a (k + 1) <
              τ.move (a (k + 1) :: a k :: (List.ofFn fun i : Fin k ↦ a i).reverse).reverse := by
          rw [hrev_eq, hcurr]
          have h2' : a (k + 1) < τ.move ((List.ofFn fun i : Fin k ↦ a i) ++ [a k]) := by
            rw [← hprev]
            exact hk.2.trans ih
          exact (τ.move_concat_between _ (a k) (a (k + 1)) hk.1 h2').1
        have hk2 :
            a (k + 1) < clampBelowRunRev τ u (a k :: (List.ofFn fun i : Fin k ↦ a i).reverse) := by
          rw [← hrev_prev]
          exact hk.2
        change clampBelowRunRev τ u (List.ofFn fun i : Fin (k + 2) ↦ a i).reverse <
          τ.move (List.ofFn fun i : Fin (k + 2) ↦ a i)
        rw [hrev_curr]
        dsimp [clampBelowRunRev]
        rw [dite_eq_left_of_eq_true (eq_true ⟨hk.1, hk2⟩),
          dite_eq_left_of_eq_true (eq_true hab)]
        have hres := lt_of_lt_of_le
          (Classical.choose_spec (exists_between (lt_min hk2 hab))).2
          (min_le_right _ _)
        simpa [hrev_eq] using hres
    have ha_τ : τ.IsLegalPlay a :=
      BakerPlayerTwoStrategy.isLegalPlay_iff.mpr fun n ↦ ⟨(ha' n).1, (ha' n).2.trans (hb_lt n)⟩
    exact BakerPlayerTwoStrategy.isWinningFor_iff.mp hτ a ha_τ
      ⟨x, hxS, fun n ↦ ⟨(hx n).1, (hx n).2.trans (hb_lt n)⟩⟩
  · exact (not_lt.mp ha₀).not_gt ((hx 0).1.trans hxu)

/-- If Player II has a winning strategy on $S$, then Player II has a winning strategy on
$S \cap (-\infty, u)$ for every $u \in X$. -/
theorem HasWinningBakerStrategyII.inter_Iio {X : Type*} [LinearOrder X] [DenselyOrdered X]
    [NoMaxOrder X] [Nonempty X] {S : Set X} (hS : HasWinningBakerStrategyII S) (u : X) :
    HasWinningBakerStrategyII (S ∩ Iio u) :=
  let ⟨_, hτ⟩ := hasWinningBakerStrategyII_iff.mp hS
  hasWinningBakerStrategyII_iff.mpr ⟨_, clampBelowStrategy_isWinningFor hτ u⟩

end CountableUnionsAndClamping

section SigmaWellOrderedChains

private lemma wellFoundedLT_of_orderEmbedding {α β : Type*} [Preorder α] [Preorder β]
    [WellFoundedLT β] (f : α ↪o β) : WellFoundedLT α :=
  f.ltEmbedding.wellFounded wellFounded_lt

/-- **Proposition** (`prop:baker-sigma-well-ordered`): if $X$ is a nonempty densely ordered linear
order without maximal element and $S \subseteq X$ is $\sigma$-well-ordered, then Player II has a
winning strategy on $S$. -/
theorem hasWinningBakerStrategyII_of_isSigmaWellOrderedSet {X : Type*} [LinearOrder X]
    [DenselyOrdered X] [NoMaxOrder X] [Nonempty X] {S : Set X}
    (hS : IsSigmaWellOrderedSet S) :
    HasWinningBakerStrategyII S := by
  classical
  obtain ⟨A, hcov, hwf⟩ := isSigmaWellOrdered_iff.mp (isSigmaWellOrderedSet_iff.mp hS)
  let B : ℕ → Set X := fun n ↦ Subtype.val '' A n
  have hsub : S ⊆ ⋃ n, B n := fun x hx ↦ by
    have hxU : (⟨x, hx⟩ : ↥S) ∈ ⋃ n, A n := hcov ▸ mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxU
    exact mem_iUnion.mpr ⟨n, ⟨x, hx⟩, hn, rfl⟩
  have hwfB : ∀ n, WellFoundedLT ↥(B n) := fun n ↦ by
    have := hwf n
    exact wellFoundedLT_of_orderEmbedding
      (OrderEmbedding.ofStrictMono
        (fun x : ↥(B n) ↦ (⟨x.2.choose, x.2.choose_spec.1⟩ : ↥(A n)))
        fun x y hlt ↦ by
          change x.2.choose.1 < y.2.choose.1
          rw [x.2.choose_spec.2, y.2.choose_spec.2]
          exact hlt)
  exact hasWinningBakerStrategyII_of_iUnion_wellFoundedLT B hsub hwfB

/-- If $X$ is a nonempty $\sigma$-well-ordered densely ordered linear order without maximal
element, then Player II has a winning strategy on `Set.univ`. -/
theorem hasWinningBakerStrategyII_of_isSigmaWellOrdered (X : Type*) [LinearOrder X]
    [DenselyOrdered X] [NoMaxOrder X] [Nonempty X] (hX : IsSigmaWellOrdered X) :
    HasWinningBakerStrategyII (Set.univ : Set X) := by
  apply hasWinningBakerStrategyII_of_isSigmaWellOrderedSet
  rw [isSigmaWellOrderedSet_iff]
  let e : X ≃o ↥(Set.univ : Set X) :=
    { toFun := fun x ↦ ⟨x, trivial⟩
      invFun := Subtype.val
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact (OrderIso.isSigmaWellOrdered_iff e).mp hX

end SigmaWellOrderedChains

section OrderedBlocks

/-- **Theorem** (`thm:baker-ordered-blocks`, Case 1): if $X$ is a nonempty densely ordered linear
order without maximal element, $\iota$ is a well-ordered linear order, and $(S_i)_{i \in \iota}$
is a family of subsets of $X$ such that Player II has a winning strategy on each $S_i$ and
$S_i <_s S_j$ whenever $i < j$, then Player II has a winning strategy on
$\bigcup_{i \in \iota} S_i$. -/
theorem hasWinningBakerStrategyII_iUnion_of_ltSet_wellFoundedLT {X : Type*} [LinearOrder X]
    [DenselyOrdered X] [NoMaxOrder X] [Nonempty X]
    {ι : Type*} [LinearOrder ι] [WellFoundedLT ι]
    (S : ι → Set X) (hwin : ∀ i, HasWinningBakerStrategyII (S i))
    (hlt : ∀ ⦃i j : ι⦄, i < j → Set.LtSet (S i) (S j)) :
    HasWinningBakerStrategyII (⋃ i, S i) := by
  classical
  by_cases hne : Nonempty ι
  · let τ : ι → BakerPlayerTwoStrategy X :=
      fun i ↦ Classical.choose (hasWinningBakerStrategyII_iff.mp (hwin i))
    have hτ : ∀ i, (τ i).IsWinningFor (S i) :=
      fun i ↦ Classical.choose_spec (hasWinningBakerStrategyII_iff.mp (hwin i))
    let I₀ : X → Set ι := fun a₀ ↦ {α : ι | (S α ∩ Ioi a₀).Nonempty}
    let I₁ : X → ι → Set ι := fun a₀ α₀ ↦ {β : ι | α₀ < β ∧ β ∈ I₀ a₀}
    let strat : X → BakerPlayerTwoStrategy X := fun a₀ ↦
      @dite _ (I₀ a₀).Nonempty (Classical.propDecidable _)
        (fun h0 ↦
          let α₀ := (wellFounded_lt (α := ι)).min (I₀ a₀) h0
          @dite _ (I₁ a₀ α₀).Nonempty (Classical.propDecidable _)
            (fun h1 ↦
              let α₁ := (wellFounded_lt (α := ι)).min (I₁ a₀ α₀) h1
              let h1_mem := (wellFounded_lt (α := ι)).min_mem (I₁ a₀ α₀) h1
              let u := h1_mem.2.choose
              let σ := Classical.choose
                (hasWinningBakerStrategyII_iff.mp ((hwin α₀).union (hwin α₁)))
              clampBelowStrategy σ u)
            (fun _ ↦ τ α₀))
        (fun _ ↦ τ (Classical.arbitrary ι))
    refine hasWinningBakerStrategyII_iff.mpr
      ⟨familyStrategy strat, BakerPlayerTwoStrategy.isWinningFor_iff.mpr
        fun a ha ⟨x, hxU, hx⟩ ↦ ?_⟩
    have ha' := BakerPlayerTwoStrategy.isLegalPlay_iff.mp ha
    obtain ⟨j, hxSj⟩ := mem_iUnion.mp hxU
    let a₀ := a 0
    have ha₀x : a₀ < x := (ha' 0).1.trans (hx 1).1
    have hj0 : j ∈ I₀ a₀ := ⟨x, hxSj, ha₀x⟩
    have h0 : (I₀ a₀).Nonempty := ⟨j, hj0⟩
    let α₀ := (wellFounded_lt (α := ι)).min (I₀ a₀) h0
    have hα₀_le : α₀ ≤ j := le_of_not_gt fun hlt' ↦
      WellFounded.not_lt_min (H := wellFounded_lt (α := ι)) (I₀ a₀) (x := j) hj0 hlt'
    by_cases h1 : (I₁ a₀ α₀).Nonempty
    · let α₁ := (wellFounded_lt (α := ι)).min (I₁ a₀ α₀) h1
      have h1_mem := (wellFounded_lt (α := ι)).min_mem (I₁ a₀ α₀) h1
      let u := h1_mem.2.choose
      have huS : u ∈ S α₁ := h1_mem.2.choose_spec.1
      have ha₀u : a₀ < u := h1_mem.2.choose_spec.2
      let σ := Classical.choose (hasWinningBakerStrategyII_iff.mp ((hwin α₀).union (hwin α₁)))
      have hσ : σ.IsWinningFor (S α₀ ∪ S α₁) :=
        Classical.choose_spec (hasWinningBakerStrategyII_iff.mp ((hwin α₀).union (hwin α₁)))
      have hstrat_eq : strat a₀ = clampBelowStrategy σ u := by
        dsimp [strat]
        rw [dite_eq_left_of_eq_true (eq_true h0)]
        exact dite_eq_left_of_eq_true (eq_true h1)
      have hxb₀ : x < (clampBelowStrategy σ u).move [a₀] := by
        have h0' := (hx 0).2
        rw [familyStrategy_move_ofFn] at h0'
        simpa [a₀, hstrat_eq] using h0'
      have hxu : x < u := hxb₀.trans (clampBelowStrategy_move_singleton_lt σ ha₀u)
      have hx_union : x ∈ S α₀ ∪ S α₁ := by
        rcases eq_or_lt_of_le hα₀_le with rfl | hα₀j
        · exact Or.inl hxSj
        · have hj1 : j ∈ I₁ a₀ α₀ := ⟨hα₀j, hj0⟩
          have hα₁_le : α₁ ≤ j := le_of_not_gt fun hlt' ↦
            WellFounded.not_lt_min (H := wellFounded_lt (α := ι)) (I₁ a₀ α₀) (x := j) hj1 hlt'
          rcases eq_or_lt_of_le hα₁_le with rfl | hα₁j
          · exact Or.inr hxSj
          · exact False.elim ((hlt hα₁j).lt huS hxSj |>.not_gt hxu)
      have ha_sub : (clampBelowStrategy σ u).IsLegalPlay a :=
        hstrat_eq ▸ (familyStrategy_isLegalPlay_iff strat a).mp ha
      refine BakerPlayerTwoStrategy.isWinningFor_iff.mp (clampBelowStrategy_isWinningFor hσ u)
        a ha_sub ⟨x, ⟨hx_union, hxu⟩, fun n ↦ ?_⟩
      have hn := hx n
      rw [familyStrategy_move_ofFn, hstrat_eq] at hn
      exact hn
    · have hstrat_eq : strat a₀ = τ α₀ := by
        dsimp [strat]
        rw [dite_eq_left_of_eq_true (eq_true h0)]
        exact dite_eq_right_of_eq_false (eq_false h1)
      have hj_eq : j = α₀ := le_antisymm
        (le_of_not_gt fun hα₀j ↦ h1 ⟨j, hα₀j, hj0⟩) hα₀_le
      have ha_sub : (τ α₀).IsLegalPlay a :=
        hstrat_eq ▸ (familyStrategy_isLegalPlay_iff strat a).mp ha
      refine BakerPlayerTwoStrategy.isWinningFor_iff.mp (hτ α₀) a ha_sub
        ⟨x, hj_eq ▸ hxSj, fun n ↦ ?_⟩
      have hn := hx n
      rw [familyStrategy_move_ofFn, hstrat_eq] at hn
      exact hn
  · have hemp : (⋃ i, S i) = ∅ := by
      ext x
      simp only [mem_iUnion, mem_empty_iff_false, iff_false, not_exists]
      intro i
      exact False.elim (hne ⟨i⟩)
    rw [hemp]
    exact hasWinningBakerStrategyII_empty X

/-- **Theorem** (`thm:baker-ordered-blocks`, Case 2): if $X$ is a nonempty densely ordered linear
order without maximal element, $\iota$ is a conversely well-ordered linear order, and
$(S_i)_{i \in \iota}$ is a family of subsets of $X$ such that Player II has a winning strategy on
each $S_i$ and $S_i <_s S_j$ whenever $i < j$, then Player II has a winning strategy on
$\bigcup_{i \in \iota} S_i$. -/
theorem hasWinningBakerStrategyII_iUnion_of_ltSet_wellFoundedGT {X : Type*} [LinearOrder X]
    [DenselyOrdered X] [NoMaxOrder X] [Nonempty X]
    {ι : Type*} [LinearOrder ι] [WellFoundedGT ι]
    (S : ι → Set X) (hwin : ∀ i, HasWinningBakerStrategyII (S i))
    (hlt : ∀ ⦃i j : ι⦄, i < j → Set.LtSet (S i) (S j)) :
    HasWinningBakerStrategyII (⋃ i, S i) := by
  have : WellFoundedLT ιᵒᵈ := inferInstance
  refine (hasWinningBakerStrategyII_iUnion_of_ltSet (ι := ιᵒᵈ)
    (fun i ↦ S (OrderDual.ofDual i))
    (fun i ↦ hwin (OrderDual.ofDual i))
    (fun i j hij ↦ hlt (OrderDual.ofDual_lt_ofDual.mpr hij))).mono ?_
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨OrderDual.toDual i, hi⟩

/-- Dual form of ordered-block transfer: if $\iota$ is conversely well-ordered and $S_j <_s S_i$
whenever $i < j$, then Player II has a winning strategy on $\bigcup_{i \in \iota} S_i$. -/
theorem hasWinningBakerStrategyII_iUnion_of_gtSet_wellFoundedGT {X : Type*} [LinearOrder X]
    [DenselyOrdered X] [NoMaxOrder X] [Nonempty X]
    {ι : Type*} [LinearOrder ι] [WellFoundedGT ι]
    (S : ι → Set X) (hwin : ∀ i, HasWinningBakerStrategyII (S i))
    (hgt : ∀ ⦃i j : ι⦄, i < j → Set.LtSet (S j) (S i)) :
    HasWinningBakerStrategyII (⋃ i, S i) := by
  have : WellFoundedLT ιᵒᵈ := inferInstance
  refine (hasWinningBakerStrategyII_iUnion_of_ltSet_wellFoundedLT (ι := ιᵒᵈ)
    (fun i ↦ S (OrderDual.ofDual i))
    (fun i ↦ hwin (OrderDual.ofDual i))
    (fun i j hij ↦ hgt (OrderDual.ofDual_lt_ofDual.mpr hij))).mono ?_
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp hx
  exact mem_iUnion.mpr ⟨OrderDual.toDual i, hi⟩

end OrderedBlocks

section ConverseSigmaWellOrderedAndScattered

/-- **Corollary** (`cor:baker-converse-well-ordered`(2)): if $X$ is a nonempty densely ordered
linear order without maximal element and $S \subseteq X$ has $\sigma$-well-ordered dual
$(S, \le|_S)^{\mathrm{op}}$, then Player II has a winning strategy on $S$. -/
theorem hasWinningBakerStrategyII_of_isSigmaWellOrderedSet_dual {X : Type*} [LinearOrder X]
    [DenselyOrdered X] [NoMaxOrder X] [Nonempty X] {S : Set X}
    (hS : IsSigmaWellOrdered (↥S)ᵒᵈ) :
    HasWinningBakerStrategyII S := by
  classical
  obtain ⟨A, hcov, hwf⟩ := isSigmaWellOrdered_iff.mp hS
  let B : ℕ → Set X := fun n ↦ {x : X | ∃ hx : x ∈ S, OrderDual.toDual ⟨x, hx⟩ ∈ A n}
  have hsub : S ⊆ ⋃ n, B n := fun x hx ↦ by
    have hxU : OrderDual.toDual (⟨x, hx⟩ : ↥S) ∈ ⋃ n, A n := hcov ▸ mem_univ _
    obtain ⟨n, hn⟩ := mem_iUnion.mp hxU
    exact mem_iUnion.mpr ⟨n, ⟨hx, hn⟩⟩
  have hwinB : ∀ n, HasWinningBakerStrategyII (B n) := fun n ↦ by
    have hwf_dual : WellFoundedLT (↥(B n))ᵒᵈ := by
      have := hwf n
      exact wellFoundedLT_of_orderEmbedding
        (OrderEmbedding.ofStrictMono
          (fun x : (↥(B n))ᵒᵈ ↦
            (⟨OrderDual.toDual ⟨(OrderDual.ofDual x).1, (OrderDual.ofDual x).2.choose⟩,
              (OrderDual.ofDual x).2.choose_spec⟩ : ↥(A n)))
          fun x y hlt ↦ by
            change OrderDual.toDual (⟨(OrderDual.ofDual x).1, _⟩ : ↥S) <
              OrderDual.toDual (⟨(OrderDual.ofDual y).1, _⟩ : ↥S)
            rw [OrderDual.toDual_lt_toDual]
            exact OrderDual.ofDual_lt_ofDual.mp hlt)
    exact hasWinningBakerStrategyII_of_wellFoundedGT hwf_dual
  exact (hasWinningBakerStrategyII_iUnion_nat B hwinB).mono hsub

/-- **Corollary** (`cor:baker-converse-well-ordered`(2) via Todorčević's theorem): if $X$ is a
nonempty densely ordered linear order without maximal element and $S \subseteq X$ is
$\sigma$-scattered and $\omega_1$-free, then Player II has a winning strategy on $S$. -/
theorem hasWinningBakerStrategyII_of_isSigmaScatteredSet_of_omega1Free {X : Type*}
    [LinearOrder X] [DenselyOrdered X] [NoMaxOrder X] [Nonempty X] {S : Set X}
    (hscat : IsSigmaScatteredSet S)
    (hfree : IsOrderTypeFree (Cardinal.aleph.{v} 1).ord.ToType ↥S) :
    HasWinningBakerStrategyII S := by
  obtain ⟨A, hcov, hscA⟩ := isSigmaScattered_iff.mp (isSigmaScatteredSet_iff.mp hscat)
  let B : ℕ → Set (↥S)ᵒᵈ := fun n ↦ OrderDual.ofDual ⁻¹' A n
  have hcovB : (⋃ n, B n) = Set.univ := by
    ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    exact mem_iUnion.mp (hcov ▸ mem_univ (OrderDual.ofDual x))
  have hscB : ∀ n, PaperLib.Order.IsScattered ↥(B n) := fun n ↦ by
    have hsc_n : PaperLib.Order.IsScattered ↥(A n) := hscA n
    have hsc_dual : PaperLib.Order.IsScattered (↥(A n))ᵒᵈ :=
      @PaperLib.Order.instIsScatteredOrderDual _ _ hsc_n
    let e : ↥(B n) ≃o (↥(A n))ᵒᵈ :=
      { toFun := fun x ↦ OrderDual.toDual ⟨OrderDual.ofDual x.1, x.2⟩
        invFun := fun y ↦ ⟨OrderDual.toDual (OrderDual.ofDual y).1, (OrderDual.ofDual y).2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := fun {x y} ↦
          OrderDual.toDual_le_toDual
            (a := (⟨OrderDual.ofDual x.1, x.2⟩ : ↥(A n)))
            (b := (⟨OrderDual.ofDual y.1, y.2⟩ : ↥(A n))) }
    exact (@PaperLib.Order.OrderIso.isScattered_iff _ _ _ _ e).mpr hsc_dual
  have hscat_dual : IsSigmaScattered (↥S)ᵒᵈ := isSigmaScattered_iff.mpr ⟨B, hcovB, hscB⟩
  have hfree_dual : IsOrderTypeFree ((Cardinal.aleph.{v} 1).ord.ToType)ᵒᵈ (↥S)ᵒᵈ :=
    (isOrderTypeFree_orderDual_iff _ _).mpr hfree
  exact hasWinningBakerStrategyII_of_isSigmaWellOrderedSet_dual
    (isSigmaWellOrdered_iff_isSigmaScattered_and_omega1DualFree_univ.mpr ⟨hscat_dual, hfree_dual⟩)

/-- Ambient $\omega_1$-freeness variant: if $X$ is $\omega_1$-free, nonempty, densely ordered, and
without maximal element, then Player II has a winning strategy on every $\sigma$-scattered subset
$S \subseteq X$. -/
theorem hasWinningBakerStrategyII_of_isSigmaScatteredSet_of_ambient_omega1Free {X : Type*}
    [LinearOrder X] [DenselyOrdered X] [NoMaxOrder X] [Nonempty X]
    (hfree : IsOrderTypeFree (Cardinal.aleph.{v} 1).ord.ToType X)
    {S : Set X} (hscat : IsSigmaScatteredSet S) :
    HasWinningBakerStrategyII S :=
  hasWinningBakerStrategyII_of_isSigmaScatteredSet_of_omega1Free hscat
    (hfree.of_orderEmbedding (OrderEmbedding.subtype (· ∈ S)))

end ConverseSigmaWellOrderedAndScattered

section LexicographicProducts

private noncomputable def stayInLexBlockMoveRev {κ L : Type*} [LinearOrder κ] [LinearOrder L]
    [DenselyOrdered L] [NoMaxOrder L] [Nonempty κ] [Nonempty L]
    (γ₀ : κ) : List (κ ×ₗ L) → κ ×ₗ L
  | [] => Classical.arbitrary (κ ×ₗ L)
  | [a₀] =>
    @dite _ ((ofLex a₀).1 = γ₀) (Classical.propDecidable _)
      (fun _ ↦ toLex (γ₀, Classical.choose (exists_gt (ofLex a₀).2)))
      (fun _ ↦ Classical.choose (exists_gt a₀))
  | a :: aPrev :: rest =>
    let bPrev := stayInLexBlockMoveRev γ₀ (aPrev :: rest)
    @dite _ (aPrev < a ∧ a < bPrev) (Classical.propDecidable _)
      (fun h ↦ Classical.choose (exists_between h.2))
      (fun _ ↦ Classical.choose (exists_gt a))

private lemma stayInLexBlockMoveRev_gt {κ L : Type*} [LinearOrder κ] [LinearOrder L]
    [DenselyOrdered L] [NoMaxOrder L] [Nonempty κ] [Nonempty L]
    (γ₀ : κ) (lRev : List (κ ×ₗ L)) (a : κ ×ₗ L) :
    a < stayInLexBlockMoveRev γ₀ (a :: lRev) := by
  cases lRev with
  | nil =>
    dsimp [stayInLexBlockMoveRev]
    split_ifs with hγ
    · rw [Prod.Lex.lt_iff]
      exact Or.inr ⟨hγ, Classical.choose_spec (exists_gt (ofLex a).2)⟩
    · exact Classical.choose_spec (exists_gt a)
  | cons aPrev rest =>
    dsimp [stayInLexBlockMoveRev]
    split_ifs with h
    · exact (Classical.choose_spec (exists_between h.2)).1
    · exact Classical.choose_spec (exists_gt a)

private noncomputable def stayInLexBlockStrategy {κ L : Type*} [LinearOrder κ] [LinearOrder L]
    [DenselyOrdered L] [NoMaxOrder L] [Nonempty κ] [Nonempty L]
    (γ₀ : κ) : BakerPlayerTwoStrategy (κ ×ₗ L) where
  move l := stayInLexBlockMoveRev γ₀ l.reverse
  move_singleton_gt a := stayInLexBlockMoveRev_gt γ₀ [] a
  move_concat_between h a_prev a h1 h2 := by
    have hrev2 : (h ++ [a_prev, a]).reverse = a :: a_prev :: h.reverse := by
      simp [List.reverse_append]
    have hrev1 : (h ++ [a_prev]).reverse = a_prev :: h.reverse := by
      simp [List.reverse_append]
    refine ⟨?_, ?_⟩
    · rw [hrev2]
      exact stayInLexBlockMoveRev_gt γ₀ (a_prev :: h.reverse) a
    · rw [hrev2, hrev1]
      have h2' : a < stayInLexBlockMoveRev γ₀ (a_prev :: h.reverse) := by
        rw [← hrev1]
        exact h2
      dsimp [stayInLexBlockMoveRev]
      rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2'⟩)]
      exact (Classical.choose_spec (exists_between h2')).2

private noncomputable def projectLexVal {L : Type*} [LinearOrder L] [DenselyOrdered L]
    (y₁ y₂ yStar : L) (h12 : y₁ < y₂) (h13 : y₁ < yStar) : L :=
  Classical.choose (exists_between (lt_min h12 h13))

private lemma projectLexVal_gt {L : Type*} [LinearOrder L] [DenselyOrdered L]
    {y₁ y₂ yStar : L} (h12 : y₁ < y₂) (h13 : y₁ < yStar) :
    y₁ < projectLexVal y₁ y₂ yStar h12 h13 :=
  (Classical.choose_spec (exists_between (lt_min h12 h13))).1

private lemma projectLexVal_lt_left {L : Type*} [LinearOrder L] [DenselyOrdered L]
    {y₁ y₂ yStar : L} (h12 : y₁ < y₂) (h13 : y₁ < yStar) :
    projectLexVal y₁ y₂ yStar h12 h13 < y₂ :=
  lt_of_lt_of_le (Classical.choose_spec (exists_between (lt_min h12 h13))).2 (min_le_left _ _)

private lemma projectLexVal_lt_right {L : Type*} [LinearOrder L] [DenselyOrdered L]
    {y₁ y₂ yStar : L} (h12 : y₁ < y₂) (h13 : y₁ < yStar) :
    projectLexVal y₁ y₂ yStar h12 h13 < yStar :=
  lt_of_lt_of_le (Classical.choose_spec (exists_between (lt_min h12 h13))).2 (min_le_right _ _)

private lemma prodLex_snd_lt {κ L : Type*} [LinearOrder κ] [LinearOrder L]
    {a b : κ ×ₗ L} (h2 : a < b) (heq : (ofLex a).1 = (ofLex b).1) :
    (ofLex a).2 < (ofLex b).2 := by
  rcases Prod.Lex.lt_iff.mp h2 with hlt | ⟨_, hlt⟩
  · exact absurd heq hlt.ne
  · exact hlt

private noncomputable def projectLexStep {κ L : Type*} [LinearOrder κ] [LinearOrder L]
    [DenselyOrdered L] (a bPrev : κ ×ₗ L) (yStar : L)
    (h2 : a < bPrev) (heq : (ofLex a).1 = (ofLex bPrev).1) (hy : (ofLex a).2 < yStar) :
    κ ×ₗ L :=
  toLex ((ofLex a).1,
    projectLexVal (ofLex a).2 (ofLex bPrev).2 yStar (prodLex_snd_lt h2 heq) hy)

private lemma projectLexStep_gt {κ L : Type*} [LinearOrder κ] [LinearOrder L]
    [DenselyOrdered L] (a bPrev : κ ×ₗ L) (yStar : L)
    (h2 : a < bPrev) (heq : (ofLex a).1 = (ofLex bPrev).1) (hy : (ofLex a).2 < yStar) :
    a < projectLexStep a bPrev yStar h2 heq hy := by
  dsimp [projectLexStep]
  rw [Prod.Lex.lt_iff]
  exact Or.inr ⟨rfl, projectLexVal_gt (prodLex_snd_lt h2 heq) hy⟩

private lemma projectLexStep_lt {κ L : Type*} [LinearOrder κ] [LinearOrder L]
    [DenselyOrdered L] (a bPrev : κ ×ₗ L) (yStar : L)
    (h2 : a < bPrev) (heq : (ofLex a).1 = (ofLex bPrev).1) (hy : (ofLex a).2 < yStar) :
    projectLexStep a bPrev yStar h2 heq hy < bPrev := by
  dsimp [projectLexStep]
  rw [Prod.Lex.lt_iff]
  exact Or.inr ⟨heq, projectLexVal_lt_left (prodLex_snd_lt h2 heq) hy⟩

private lemma projectLexStep_snd_lt {κ L : Type*} [LinearOrder κ] [LinearOrder L]
    [DenselyOrdered L] (a bPrev : κ ×ₗ L) (yStar : L)
    (h2 : a < bPrev) (heq : (ofLex a).1 = (ofLex bPrev).1) (hy : (ofLex a).2 < yStar) :
    (ofLex (projectLexStep a bPrev yStar h2 heq hy)).2 < yStar :=
  projectLexVal_lt_right (prodLex_snd_lt h2 heq) hy

private noncomputable def projectLexMoveRev {κ L : Type*} [LinearOrder κ] [LinearOrder L]
    [DenselyOrdered L] [NoMaxOrder L] [Nonempty κ] [Nonempty L]
    (τ : BakerPlayerTwoStrategy L) : List (κ ×ₗ L) → κ ×ₗ L
  | [] => Classical.arbitrary (κ ×ₗ L)
  | [a₀] =>
    let y := Classical.choose (exists_between (τ.move_singleton_gt (ofLex a₀).2))
    toLex ((ofLex a₀).1, y)
  | a :: aPrev :: rest =>
    let prevRev := aPrev :: rest
    let bPrev := projectLexMoveRev τ prevRev
    @dite _ (aPrev < a ∧ a < bPrev) (Classical.propDecidable _)
      (fun h ↦
        @dite _ ((ofLex a).1 = (ofLex bPrev).1) (Classical.propDecidable _)
          (fun heq ↦
            let ys := (a :: prevRev).reverse.map fun p ↦ (ofLex p).2
            let yStar := τ.move ys
            @dite _ ((ofLex a).2 < yStar) (Classical.propDecidable _)
              (fun hy ↦ projectLexStep a bPrev yStar h.2 heq hy)
              (fun _ ↦ Classical.choose (exists_between h.2)))
          (fun _ ↦ Classical.choose (exists_between h.2)))
      (fun _ ↦ Classical.choose (exists_gt a))

private lemma projectLexMoveRev_gt {κ L : Type*} [LinearOrder κ] [LinearOrder L]
    [DenselyOrdered L] [NoMaxOrder L] [Nonempty κ] [Nonempty L]
    (τ : BakerPlayerTwoStrategy L) (lRev : List (κ ×ₗ L)) (a : κ ×ₗ L) :
    a < projectLexMoveRev τ (a :: lRev) := by
  cases lRev with
  | nil =>
    dsimp [projectLexMoveRev]
    rw [Prod.Lex.lt_iff]
    exact Or.inr ⟨rfl, (Classical.choose_spec (exists_between (τ.move_singleton_gt (ofLex a).2))).1⟩
  | cons aPrev rest =>
    dsimp [projectLexMoveRev]
    split_ifs with h heq hy
    · exact projectLexStep_gt a _ _ h.2 heq hy
    · exact (Classical.choose_spec (exists_between h.2)).1
    · exact (Classical.choose_spec (exists_between h.2)).1
    · exact Classical.choose_spec (exists_gt a)

private noncomputable def projectLexStrategy {κ L : Type*} [LinearOrder κ] [LinearOrder L]
    [DenselyOrdered L] [NoMaxOrder L] [Nonempty κ] [Nonempty L]
    (τ : BakerPlayerTwoStrategy L) : BakerPlayerTwoStrategy (κ ×ₗ L) where
  move l := projectLexMoveRev τ l.reverse
  move_singleton_gt a := projectLexMoveRev_gt τ [] a
  move_concat_between h a_prev a h1 h2 := by
    have hrev2 : (h ++ [a_prev, a]).reverse = a :: a_prev :: h.reverse := by
      simp [List.reverse_append]
    have hrev1 : (h ++ [a_prev]).reverse = a_prev :: h.reverse := by
      simp [List.reverse_append]
    refine ⟨?_, ?_⟩
    · rw [hrev2]
      exact projectLexMoveRev_gt τ (a_prev :: h.reverse) a
    · rw [hrev2, hrev1]
      have h2' : a < projectLexMoveRev τ (a_prev :: h.reverse) := by
        rw [← hrev1]
        exact h2
      dsimp [projectLexMoveRev]
      rw [dite_eq_left_of_eq_true (eq_true ⟨h1, h2'⟩)]
      split_ifs with heq hy
      · exact projectLexStep_lt a _ _ h2' heq hy
      · exact (Classical.choose_spec (exists_between h2')).2
      · exact (Classical.choose_spec (exists_between h2')).2

private lemma hasWinningBakerStrategyII_lex_block {κ L : Type*} [LinearOrder κ] [LinearOrder L]
    [DenselyOrdered L] [NoMaxOrder L] [Nonempty κ] [Nonempty L]
    (S : Set (κ ×ₗ L)) (γ : κ)
    (hwin : HasWinningBakerStrategyII {y : L | toLex (γ, y) ∈ S}) :
    HasWinningBakerStrategyII {p : κ ×ₗ L | p ∈ S ∧ (ofLex p).1 = γ} := by
  classical
  obtain ⟨τ, hτ⟩ := hasWinningBakerStrategyII_iff.mp hwin
  let strat : κ ×ₗ L → BakerPlayerTwoStrategy (κ ×ₗ L) := fun a₀ ↦
    if (ofLex a₀).1 = γ then projectLexStrategy τ else stayInLexBlockStrategy (ofLex a₀).1
  refine hasWinningBakerStrategyII_iff.mpr
    ⟨familyStrategy strat, BakerPlayerTwoStrategy.isWinningFor_iff.mpr
      fun a ha ⟨x, ⟨hxS, hxγ⟩, hx⟩ ↦ ?_⟩
  by_cases ha₀ : (ofLex (a 0)).1 = γ
  · have hstrat_eq : strat (a 0) = projectLexStrategy τ := by
      dsimp [strat]
      rw [ite_eq_left]
      exact ha₀
    have ha_proj : (projectLexStrategy τ).IsLegalPlay a :=
      hstrat_eq ▸ (familyStrategy_isLegalPlay_iff strat a).mp ha
    let y : ℕ → L := fun n ↦ (ofLex (a n)).2
    have hrun :
        ∀ n : ℕ,
          (ofLex (a n)).1 = γ ∧
            (ofLex (projectLexMoveRev τ (List.ofFn fun i : Fin (n + 1) ↦ a i).reverse)).1 = γ ∧
            (ofLex (projectLexMoveRev τ (List.ofFn fun i : Fin (n + 1) ↦ a i).reverse)).2 <
              τ.move (List.ofFn fun i : Fin (n + 1) ↦ y i) := by
      intro n
      induction n with
      | zero =>
        dsimp [projectLexMoveRev, y]
        exact ⟨ha₀, ha₀,
          (Classical.choose_spec (exists_between (τ.move_singleton_gt (ofLex (a 0)).2))).2⟩
      | succ k ih =>
        obtain ⟨hakγ, hbkγ, hbk_lt⟩ := ih
        have hk := (BakerPlayerTwoStrategy.isLegalPlay_iff.mp ha_proj) k
        have hk2_move :
            a (k + 1) <
              projectLexMoveRev τ (List.ofFn fun i : Fin (k + 1) ↦ a i).reverse :=
          hk.2
        have hak_lt_ak1 : y k < y (k + 1) := by
          rcases Prod.Lex.lt_iff.mp hk.1 with hlt | ⟨_, hlt⟩
          · have hle : (ofLex (a (k + 1))).1 ≤ γ :=
              hbkγ ▸ Prod.Lex.monotone_fst _ _ hk2_move.le
            exact absurd (hakγ ▸ hlt) hle.not_gt
          · exact hlt
        have hak1_lt_bk :
            y (k + 1) <
              (ofLex (projectLexMoveRev τ (List.ofFn fun i : Fin (k + 1) ↦ a i).reverse)).2 := by
          rcases Prod.Lex.lt_iff.mp hk2_move with hlt | ⟨_, hlt⟩
          · have hle : γ ≤ (ofLex (a (k + 1))).1 :=
              hakγ ▸ Prod.Lex.monotone_fst _ _ hk.1.le
            exact absurd (hbkγ ▸ hlt) hle.not_gt
          · exact hlt
        have hak1γ : (ofLex (a (k + 1))).1 = γ :=
          le_antisymm (hbkγ ▸ Prod.Lex.monotone_fst _ _ hk2_move.le)
            (hakγ ▸ Prod.Lex.monotone_fst _ _ hk.1.le)
        have hrev_curr := list_ofFn_succ_two_reverse a k
        have hrev_prev := list_ofFn_succ_reverse a k
        have hmap_ys :
            ((a (k + 1) :: a k :: (List.ofFn fun i : Fin k ↦ a i).reverse).reverse.map
              fun p ↦ (ofLex p).2) = List.ofFn fun i : Fin (k + 2) ↦ y i := by
          rw [← hrev_curr, List.reverse_reverse, List.map_ofFn]
          rfl
        have hy_cond :
            (ofLex (a (k + 1))).2 <
              τ.move ((a (k + 1) :: a k :: (List.ofFn fun i : Fin k ↦ a i).reverse).reverse.map
                fun p ↦ (ofLex p).2) := by
          rw [hmap_ys, list_ofFn_succ_two_eq y k]
          have h2y : y (k + 1) < τ.move ((List.ofFn fun i : Fin k ↦ y i) ++ [y k]) := by
            rw [← list_ofFn_succ_eq y k]
            exact hak1_lt_bk.trans hbk_lt
          exact (τ.move_concat_between _ (y k) (y (k + 1)) hak_lt_ak1 h2y).1
        have hk2 :
            a (k + 1) < projectLexMoveRev τ (a k :: (List.ofFn fun i : Fin k ↦ a i).reverse) := by
          rw [← hrev_prev]
          exact hk2_move
        have heq_fst :
            (ofLex (a (k + 1))).1 =
              (ofLex (projectLexMoveRev τ (a k :: (List.ofFn fun i : Fin k ↦ a i).reverse))).1 := by
          rw [← hrev_prev]
          exact hak1γ.trans hbkγ.symm
        rw [hrev_curr]
        dsimp [projectLexMoveRev]
        rw [dite_eq_left_of_eq_true (eq_true ⟨hk.1, hk2⟩),
          dite_eq_left_of_eq_true (eq_true heq_fst),
          dite_eq_left_of_eq_true (eq_true hy_cond)]
        refine ⟨hak1γ, hak1γ, ?_⟩
        exact hmap_ys ▸ projectLexStep_snd_lt _ _ _ hk2 heq_fst hy_cond
    have hy_legal : τ.IsLegalPlay y :=
      BakerPlayerTwoStrategy.isLegalPlay_iff.mpr fun n ↦ by
        obtain ⟨hanγ, hbnγ, hbn_lt⟩ := hrun n
        have hn := (BakerPlayerTwoStrategy.isLegalPlay_iff.mp ha_proj) n
        have hn2 :
            a (n + 1) < projectLexMoveRev τ (List.ofFn fun i : Fin (n + 1) ↦ a i).reverse :=
          hn.2
        have h1 : y n < y (n + 1) := by
          rcases Prod.Lex.lt_iff.mp hn.1 with hlt | ⟨_, hlt⟩
          · have hle : (ofLex (a (n + 1))).1 ≤ γ :=
              hbnγ ▸ Prod.Lex.monotone_fst _ _ hn2.le
            exact absurd (hanγ ▸ hlt) hle.not_gt
          · exact hlt
        have h2 :
            y (n + 1) <
              (ofLex (projectLexMoveRev τ (List.ofFn fun i : Fin (n + 1) ↦ a i).reverse)).2 := by
          rcases Prod.Lex.lt_iff.mp hn2 with hlt | ⟨_, hlt⟩
          · have hle : γ ≤ (ofLex (a (n + 1))).1 :=
              hanγ ▸ Prod.Lex.monotone_fst _ _ hn.1.le
            exact absurd (hbnγ ▸ hlt) hle.not_gt
          · exact hlt
        exact ⟨h1, h2.trans hbn_lt⟩
    have hx_in_T : (ofLex x).2 ∈ {y : L | toLex (γ, y) ∈ S} := by
      have hx_eq : toLex (γ, (ofLex x).2) = x :=
        ofLex.injective (Prod.ext hxγ.symm rfl)
      simpa [hx_eq] using hxS
    refine BakerPlayerTwoStrategy.isWinningFor_iff.mp hτ y hy_legal
      ⟨(ofLex x).2, hx_in_T, fun n ↦ ?_⟩
    obtain ⟨hanγ, hbnγ, hbn_lt⟩ := hrun n
    have hn := hx n
    rw [familyStrategy_move_ofFn, hstrat_eq] at hn
    have hn2 : x < projectLexMoveRev τ (List.ofFn fun i : Fin (n + 1) ↦ a i).reverse :=
      hn.2
    have h1 : y n < (ofLex x).2 := by
      rcases Prod.Lex.lt_iff.mp hn.1 with hlt | ⟨_, hlt⟩
      · rw [hanγ, hxγ] at hlt
        exact absurd hlt (lt_irrefl γ)
      · exact hlt
    have h2 :
        (ofLex x).2 <
          (ofLex (projectLexMoveRev τ (List.ofFn fun i : Fin (n + 1) ↦ a i).reverse)).2 := by
      rcases Prod.Lex.lt_iff.mp hn2 with hlt | ⟨_, hlt⟩
      · rw [hxγ, hbnγ] at hlt
        exact absurd hlt (lt_irrefl γ)
      · exact hlt
    exact ⟨h1, h2.trans hbn_lt⟩
  · have hstrat_eq : strat (a 0) = stayInLexBlockStrategy (ofLex (a 0)).1 := by
      dsimp [strat]
      rw [ite_eq_right]
      exact ha₀
    have h0 := hx 0
    rw [familyStrategy_move_ofFn, hstrat_eq] at h0
    have hb₀_fst :
        (ofLex ((stayInLexBlockStrategy (ofLex (a 0)).1).move [a 0])).1 = (ofLex (a 0)).1 := by
      change (ofLex (stayInLexBlockMoveRev (ofLex (a 0)).1 [a 0])).1 = (ofLex (a 0)).1
      dsimp [stayInLexBlockMoveRev]
      rw [ite_eq_left]
      · rfl
      · rfl
    have hle1 : (ofLex (a 0)).1 ≤ (ofLex x).1 := Prod.Lex.monotone_fst _ _ h0.1.le
    have hle2 : (ofLex x).1 ≤ (ofLex (a 0)).1 :=
      hb₀_fst ▸ Prod.Lex.monotone_fst _ _ h0.2.le
    exact ha₀ ((le_antisymm hle1 hle2).trans hxγ)

/-- **Corollary** (`cor:baker-kappa-product`): let $(L, \le_L)$ be a nonempty densely ordered linear
order without maximal element such that Player II has a winning strategy on every subset
$T \subseteq L$, and let $\kappa$ be a nonempty well-ordered linear order. Then Player II has a
winning strategy on every subset $S \subseteq \kappa \timesₗ L$ of the lexicographic product. -/
theorem hasWinningBakerStrategyII_lex_prod {κ L : Type*} [LinearOrder κ] [WellFoundedLT κ]
    [Nonempty κ] [LinearOrder L] [DenselyOrdered L] [NoMaxOrder L] [Nonempty L]
    (hL : ∀ T : Set L, HasWinningBakerStrategyII T) (S : Set (κ ×ₗ L)) :
    HasWinningBakerStrategyII S := by
  have : Nonempty (κ ×ₗ L) := ⟨toLex (Classical.arbitrary κ, Classical.arbitrary L)⟩
  let B : κ → Set (κ ×ₗ L) := fun γ ↦ {p : κ ×ₗ L | p ∈ S ∧ (ofLex p).1 = γ}
  have hS_eq : S = ⋃ γ, B γ := by
    ext p
    simp [B]
  rw [hS_eq]
  refine hasWinningBakerStrategyII_iUnion_of_ltSet_wellFoundedLT B
    (fun γ ↦ hasWinningBakerStrategyII_lex_block S γ (hL _))
    (fun γ₁ γ₂ hγ p₁ hp₁ p₂ hp₂ ↦ ?_)
  rw [Prod.Lex.lt_iff]
  exact Or.inl (hp₁.2 ▸ hp₂.2 ▸ hγ)

/-- Specialization of `PaperLib.Order.hasWinningBakerStrategyII_lex_prod` to $L = \mathbb{Q}$. -/
theorem hasWinningBakerStrategyII_lex_prod_rat {κ : Type*} [LinearOrder κ] [WellFoundedLT κ]
    [Nonempty κ] (S : Set (κ ×ₗ ℚ)) :
    HasWinningBakerStrategyII S :=
  hasWinningBakerStrategyII_lex_prod
    (fun T ↦ hasWinningBakerStrategyII_of_countable (Set.to_countable T)) S

private structure RatLift : Type u where
  val : ℚ

private instance : LinearOrder RatLift.{u} :=
  LinearOrder.lift' RatLift.val fun a b h ↦ by
    cases a
    cases b
    congr

private instance : Nonempty RatLift.{u} := ⟨⟨0⟩⟩

private instance : Countable RatLift.{u} :=
  Function.Injective.countable (f := RatLift.val) fun a b h ↦ by
    cases a
    cases b
    congr

private instance : DenselyOrdered RatLift.{u} where
  dense a b hab := by
    obtain ⟨q, haq, hqb⟩ := exists_between (show a.val < b.val from hab)
    exact ⟨⟨q⟩, haq, hqb⟩

private instance : NoMinOrder RatLift.{u} where
  exists_lt a := by
    obtain ⟨q, hqa⟩ := exists_lt a.val
    exact ⟨⟨q⟩, hqa⟩

private instance : NoMaxOrder RatLift.{u} where
  exists_gt a := by
    obtain ⟨q, haq⟩ := exists_gt a.val
    exact ⟨⟨q⟩, haq⟩

/-- **Corollary** (`cor:baker-kappa-product` / `cor:any_kappa`): for every infinite cardinal
$\kappa \ge \aleph_0$ in universe $u$, there exists a nonempty densely ordered linear order
$(X, \le)$ without endpoints of cardinality $\#X = \kappa$ such that Player II has a winning
strategy in $BG(X, S)$ for every subset $S \subseteq X$. -/
theorem exists_denselyOrdered_card_eq_forall_hasWinningBakerStrategyII
    (κ : Cardinal.{u}) (hκ : Cardinal.aleph0 ≤ κ) :
    ∃ (X : Type u) (_ : LinearOrder X) (_ : DenselyOrdered X) (_ : NoMinOrder X)
      (_ : NoMaxOrder X) (_ : Nonempty X),
      #X = κ ∧ ∀ S : Set X, HasWinningBakerStrategyII S := by
  have hκ_pos : 0 < κ := Cardinal.aleph0_pos.trans_le hκ
  have : Nonempty κ.ord.ToType := Cardinal.mk_ne_zero_iff.mp (by simpa using hκ_pos.ne')
  have : Nonempty (κ.ord.ToType ×ₗ RatLift.{u}) :=
    ⟨toLex (Classical.arbitrary κ.ord.ToType, Classical.arbitrary RatLift.{u})⟩
  refine ⟨κ.ord.ToType ×ₗ RatLift.{u}, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, ?_, fun S ↦ hasWinningBakerStrategyII_lex_prod
      (fun T ↦ hasWinningBakerStrategyII_of_countable (Set.to_countable T)) S⟩
  have hrat_card : #RatLift.{u} = Cardinal.aleph0 := by
    let e : RatLift.{u} ≃ ULift.{u} ℚ :=
      { toFun := fun x ↦ ⟨x.val⟩
        invFun := fun x ↦ ⟨x.down⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Cardinal.mk_congr e, Cardinal.mk_uLift, Cardinal.mk_denumerable, Cardinal.lift_aleph0]
  calc
    #(κ.ord.ToType ×ₗ RatLift.{u})
        = #(κ.ord.ToType × RatLift.{u}) := Cardinal.mk_congr ofLex
    _ = #κ.ord.ToType * #RatLift.{u} := by simp
    _ = κ * Cardinal.aleph0 := by rw [Cardinal.mk_ord_toType, hrat_card]
    _ = κ := Cardinal.mul_aleph0_eq hκ

end LexicographicProducts

section ConcreteWitnesses

/-- Positive witness: Player II has a winning strategy on $\mathbb{Q} \subseteq \mathbb{R}$. -/
theorem hasWinningBakerStrategyII_rat_real :
    HasWinningBakerStrategyII (Set.range ((↑) : ℚ → ℝ)) :=
  hasWinningBakerStrategyII_of_countable (Set.countable_range _)

/-- Positive witness: Player II has a winning strategy on all of
$(\omega_1^{\mathrm{op}}) \timesₗ \mathbb{Q}$, an uncountable dense linear order that is not
$\sigma$-well-ordered. -/
theorem hasWinningBakerStrategyII_omega1Dual_lex_rat :
    HasWinningBakerStrategyII
      (Set.univ : Set (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ×ₗ ℚ)) := by
  let ι := ((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ
  have hpos : (0 : Cardinal.{u}) < Cardinal.aleph.{u} 1 :=
    Cardinal.aleph0_pos.trans_le (Cardinal.aleph0_le_aleph 1)
  have : Nonempty (Cardinal.aleph.{u} 1).ord.ToType :=
    Cardinal.mk_ne_zero_iff.mp (by simpa using hpos.ne')
  have : Nonempty ι := ⟨OrderDual.toDual (Classical.arbitrary _)⟩
  have : Nonempty (ι ×ₗ ℚ) := ⟨toLex (Classical.arbitrary ι, Classical.arbitrary ℚ)⟩
  let B : ι → Set (ι ×ₗ ℚ) := fun γ ↦ {p : ι ×ₗ ℚ | (ofLex p).1 = γ}
  have huniv : (Set.univ : Set (ι ×ₗ ℚ)) = ⋃ γ, B γ := by
    ext p
    simp [B]
  rw [huniv]
  refine hasWinningBakerStrategyII_iUnion_of_ltSet_wellFoundedGT B
    (fun γ ↦ hasWinningBakerStrategyII_of_countable ?_)
    (fun γ₁ γ₂ hγ p₁ hp₁ p₂ hp₂ ↦ ?_)
  · have hinj : Function.Injective (fun p : ↥(B γ) ↦ (ofLex p.1).2) := by
      intro p₁ p₂ h
      exact Subtype.ext (ofLex.injective (Prod.ext (p₁.2.trans p₂.2.symm) h))
    exact hinj.countable
  · rw [Prod.Lex.lt_iff]
    exact Or.inl (hp₁ ▸ hp₂ ▸ hγ)

private noncomputable def unitIntervalPlayerOnePair : List ℝ → ℝ × ℝ
  | [] => (1 / 4, 3 / 4)
  | b :: rest =>
    let p := unitIntervalPlayerOnePair rest
    @dite _ (p.1 < b) (Classical.propDecidable _)
      (fun _ ↦
        let u := min b p.2
        ((2 * p.1 + u) / 3, (p.1 + 2 * u) / 3))
      (fun _ ↦ (p.1 + 1, p.1 + 2))

private lemma unitIntervalPlayerOnePair_lt (l : List ℝ) :
    (unitIntervalPlayerOnePair l).1 < (unitIntervalPlayerOnePair l).2 := by
  induction l with
  | nil =>
    dsimp [unitIntervalPlayerOnePair]
    norm_num
  | cons b rest ih =>
    dsimp [unitIntervalPlayerOnePair]
    split_ifs with hb
    · have hu : (unitIntervalPlayerOnePair rest).1 < min b (unitIntervalPlayerOnePair rest).2 :=
        lt_min hb ih
      linarith
    · linarith

private noncomputable def unitIntervalPlayerOneStrategy : BakerPlayerOneStrategy ℝ where
  move h := (unitIntervalPlayerOnePair h.reverse).1
  move_concat_between h b hb := by
    have hrev : (h ++ [b]).reverse = b :: h.reverse := by simp [List.reverse_append]
    change (unitIntervalPlayerOnePair h.reverse).1 <
        (unitIntervalPlayerOnePair (h ++ [b]).reverse).1 ∧
      (unitIntervalPlayerOnePair (h ++ [b]).reverse).1 < b
    rw [hrev]
    dsimp [unitIntervalPlayerOnePair]
    rw [dite_eq_left_of_eq_true (eq_true hb)]
    have hlt := unitIntervalPlayerOnePair_lt h.reverse
    have hu_gt :
        (unitIntervalPlayerOnePair h.reverse).1 < min b (unitIntervalPlayerOnePair h.reverse).2 :=
      lt_min hb hlt
    have hu_le : min b (unitIntervalPlayerOnePair h.reverse).2 ≤ b := min_le_left _ _
    constructor <;> linarith

/-- Sharpness witness: Player II has no winning strategy on $[0, 1] \subseteq \mathbb{R}$, since
Player I has a winning strategy in $BG(\mathbb{R}, [0, 1])$. -/
theorem isEmpty_bakerPlayerTwoStrategy_unitInterval :
    ¬ HasWinningBakerStrategyII (Set.Icc (0 : ℝ) 1) := by
  refine fun hII ↦ not_hasWinningBakerStrategyI_and_two (Set.Icc (0 : ℝ) 1)
    ⟨hasWinningBakerStrategyI_iff.mpr ⟨unitIntervalPlayerOneStrategy,
      BakerPlayerOneStrategy.isWinningFor_iff.mpr ?_⟩, hII⟩
  intro b hb
  have hb' := BakerPlayerOneStrategy.isLegalPlay_iff.mp hb
  let a : ℕ → ℝ := fun n ↦ (unitIntervalPlayerOnePair (List.ofFn fun i : Fin n ↦ b i).reverse).1
  let c : ℕ → ℝ := fun n ↦ (unitIntervalPlayerOnePair (List.ofFn fun i : Fin n ↦ b i).reverse).2
  have ha0 : a 0 = 1 / 4 := rfl
  have hc0 : c 0 = 3 / 4 := rfl
  have hstep :
      ∀ n : ℕ, a n < a (n + 1) ∧ a (n + 1) < c (n + 1) ∧ c (n + 1) < c n ∧ c (n + 1) < b n := by
    intro n
    have hn : a n < b n := by
      cases n with
      | zero => exact hb'.1
      | succ m => exact (hb'.2 m).1
    have hprev :
        (List.ofFn fun i : Fin (n + 1) ↦ b i) =
          (List.ofFn fun i : Fin n ↦ b i) ++ [b n] := by
      simpa using List.ofFn_succ' (f := fun i : Fin (n + 1) ↦ b i)
    have hrev :
        (List.ofFn fun i : Fin (n + 1) ↦ b i).reverse =
          b n :: (List.ofFn fun i : Fin n ↦ b i).reverse := by
      rw [hprev]
      simp [List.reverse_append]
    have hlt_n : a n < c n := unitIntervalPlayerOnePair_lt _
    dsimp [a, c]
    rw [hrev]
    dsimp [unitIntervalPlayerOnePair]
    rw [dite_eq_left_of_eq_true (eq_true hn)]
    have hu_gt : a n < min (b n) (c n) := lt_min hn hlt_n
    have hu_b : min (b n) (c n) ≤ b n := min_le_left _ _
    have hu_c : min (b n) (c n) ≤ c n := min_le_right _ _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> linarith
  have ha_mono : StrictMono a := strictMono_nat_of_lt_succ fun n ↦ (hstep n).1
  have hc_anti : Antitone c := antitone_nat_of_succ_le fun n ↦ (hstep n).2.2.1.le
  have ha_lt_c : ∀ m n : ℕ, a m < c n := by
    intro m n
    rcases le_total m n with hmn | hnm
    · exact (ha_mono.monotone hmn).trans_lt (unitIntervalPlayerOnePair_lt _)
    · exact (unitIntervalPlayerOnePair_lt _).trans_le (hc_anti hnm)
  have hbdd : BddAbove (Set.range a) :=
    ⟨3 / 4, fun y ⟨m, hm⟩ ↦ hm ▸ (ha_lt_c m 0).le.trans hc0.le⟩
  let x : ℝ := ⨆ m : ℕ, a m
  have hx_le_c : ∀ n : ℕ, x ≤ c n := fun n ↦ ciSup_le fun m ↦ (ha_lt_c m n).le
  have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := by
    have h0x : (0 : ℝ) ≤ x := by
      have h1 : (0 : ℝ) ≤ a 0 := by rw [ha0]; norm_num
      exact h1.trans (le_ciSup hbdd 0)
    have hx1 : x ≤ 1 := (hx_le_c 0).trans (by rw [hc0]; norm_num)
    exact ⟨h0x, hx1⟩
  refine ⟨x, hx_mem, fun n ↦ ⟨?_, ?_⟩⟩
  · exact (hstep n).1.trans_le (le_ciSup hbdd (n + 1))
  · exact (hx_le_c (n + 1)).trans_lt (hstep n).2.2.2

end ConcreteWitnesses

end PaperLib.Order
