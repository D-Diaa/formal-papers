/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Data.Nat.Pairing
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Logic.Encodable.Basic
public import Mathlib.Logic.Function.Basic

/-!
# Almost-Disjoint Uncountable Family of Subsets of `ℕ`

Constructs an uncountable index type `Γ := ℕ → Bool` and an explicit map `almostDisjointSet :
(ℕ → Bool) → Set ℕ` such that each `almostDisjointSet α` is infinite, and for `α ≠ β` the set
difference `almostDisjointSet α \ almostDisjointSet β` is infinite.
-/

@[expose] public section

namespace NormedSpace

namespace JohnsonSzankowski

/-- Encodes a finite prefix of `α : ℕ → Bool` of length `k` as a natural number. -/
def prefixCode (α : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | k + 1 => Nat.pair (prefixCode α k) (if α k then 2 else 1)

theorem prefixCode_pos_of_succ (α : ℕ → Bool) (k : ℕ) : 0 < prefixCode α (k + 1) := by
  have h1 : 1 ≤ (if α k then 2 else 1) := by split_ifs <;> omega
  have hle : (if α k then 2 else 1) ≤ Nat.pair (prefixCode α k) (if α k then 2 else 1) :=
    Nat.right_le_pair _ _
  change 0 < Nat.pair (prefixCode α k) (if α k then 2 else 1)
  omega

theorem prefixCode_lt_succ (α : ℕ → Bool) (k : ℕ) :
    prefixCode α k < prefixCode α (k + 1) := by
  let a := prefixCode α k
  let b := if α k then 2 else 1
  have hb : 1 ≤ b := by dsimp [b]; split_ifs <;> omega
  change a < Nat.pair a b
  rw [Nat.pair]
  split_ifs with h
  · have hb2 : b ≤ b * b := Nat.le_mul_self b
    omega
  · have ha : a ≤ a * a := Nat.le_mul_self a
    omega

theorem prefixCode_strictMono (α : ℕ → Bool) : StrictMono (prefixCode α) :=
  strictMono_nat_of_lt_succ (prefixCode_lt_succ α)

theorem prefixCode_inj (α β : ℕ → Bool) {k m : ℕ}
    (h : prefixCode α (k + 1) = prefixCode β (m + 1)) :
    k = m ∧ ∀ i ≤ k, α i = β i := by
  induction k generalizing m with
  | zero =>
    cases m with
    | zero =>
      have hpair := congrArg Nat.unpair h
      simp only [prefixCode, Nat.unpair_pair] at hpair
      have h2 := congrArg Prod.snd hpair
      refine ⟨rfl, fun i hi ↦ ?_⟩
      have hi0 : i = 0 := Nat.le_zero.mp hi
      subst hi0
      cases hα : α 0 <;> cases hβ : β 0 <;> simp_all
    | succ m =>
      exfalso
      have hpair := congrArg Nat.unpair h
      simp only [prefixCode, Nat.unpair_pair] at hpair
      have h1 : 0 = prefixCode β (m + 1) := congrArg Prod.fst hpair
      have hpos := prefixCode_pos_of_succ β m
      omega
  | succ k ih =>
    cases m with
    | zero =>
      exfalso
      have hpair := congrArg Nat.unpair h
      simp only [prefixCode, Nat.unpair_pair] at hpair
      have h1 : prefixCode α (k + 1) = 0 := congrArg Prod.fst hpair
      have hpos := prefixCode_pos_of_succ α k
      omega
    | succ m =>
      have hpair := congrArg Nat.unpair h
      simp only [prefixCode, Nat.unpair_pair] at hpair
      have h1 : prefixCode α (k + 1) = prefixCode β (m + 1) := congrArg Prod.fst hpair
      have h2 := congrArg Prod.snd hpair
      obtain ⟨hkm, hpref⟩ := ih h1
      subst hkm
      refine ⟨rfl, fun i hi ↦ ?_⟩
      rcases Nat.eq_or_lt_of_le hi with rfl | hilt
      · cases hα : α (k + 1) <;> cases hβ : β (k + 1) <;> simp_all
      · exact hpref i (Nat.lt_succ_iff.mp hilt)

/-- The infinite set of positive prefix codes associated to `α : ℕ → Bool`. -/
def almostDisjointSet (α : ℕ → Bool) : Set ℕ :=
  Set.range (fun k : ℕ ↦ prefixCode α (k + 1))

theorem almostDisjointSet_infinite (α : ℕ → Bool) : (almostDisjointSet α).Infinite := by
  refine Set.infinite_range_of_injective fun k m h ↦ ?_
  exact (prefixCode_inj α α h).1

theorem almostDisjointSet_diff_infinite {α β : ℕ → Bool} (hαβ : α ≠ β) :
    (almostDisjointSet α \ almostDisjointSet β).Infinite := by
  have hne : ∃ n, α n ≠ β n := by
    by_contra! hall
    exact hαβ (funext hall)
  obtain ⟨n₀, hn₀⟩ := hne
  have hsub : Set.range (fun k : ℕ ↦ prefixCode α (k + n₀ + 1)) ⊆
      almostDisjointSet α \ almostDisjointSet β := by
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨k + n₀, rfl⟩, ?_⟩
    rintro ⟨m, hm⟩
    obtain ⟨_, hpref⟩ := prefixCode_inj α β hm.symm
    exact hn₀ (hpref n₀ (Nat.le_add_left n₀ k))
  have hinf : (Set.range (fun k : ℕ ↦ prefixCode α (k + n₀ + 1))).Infinite := by
    refine Set.infinite_range_of_injective fun k m h ↦ ?_
    have hkm := (prefixCode_inj α α h).1
    omega
  exact hinf.mono hsub

end JohnsonSzankowski

end NormedSpace
