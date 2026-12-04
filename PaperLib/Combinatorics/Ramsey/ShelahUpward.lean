module

public import PaperLib.Combinatorics.Ramsey.HalesJewett
public import Mathlib.Algebra.BigOperators.Group.Finset.Defs

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.Prod
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Shelah's Upward Block-Interval Theorem and Primitive-Recursive Hales--Jewett Bound

This module develops Shelah's block-interval invariance argument and the resulting
primitive-recursive upper bound on `Combinatorics.halesJewettNumber`:

1. **Interval-substituted block words (`Combinatorics.shelahIntervalWord`)**: words assigning
   `α` before `k i`, `γ i` on `[k i, l i)`, and `β` from `l i` onward inside block `i < r`,
   together with the heterogeneous block-interval invariance theorem
   `Combinatorics.exists_shelahBlockIntervals_invariant` when block lengths dominate
   `|C| ^ (|Λ| ^ (r - 1 - i + ∑_{j < i} m_j))`.
2. **Tower sequences and primitive-recursive bound**: `Combinatorics.shelahUpwardExp`,
   `Combinatorics.shelahUpwardBlock`, `Combinatorics.shelahUpwardTotal`,
   `Combinatorics.shelahPrimRecHJ`, the upward inductive step
   `Combinatorics.shelahUpwardTotal_isHalesJewett_succ`, and the bound
   `Combinatorics.halesJewettNumber_le_shelahPrimRecHJ`.

## Main declarations

- `Combinatorics.shelahIntervalWord`, `Combinatorics.shelahIntervalWord_def`,
  `Combinatorics.shelahIntervalWord_apply`, `Combinatorics.shelahIntervalWord_lt`,
  `Combinatorics.shelahIntervalWord_mem`, `Combinatorics.shelahIntervalWord_ge`
- `Combinatorics.exists_shelahBlockIntervals_invariant`
- `Combinatorics.shelahUpwardExp`, `Combinatorics.shelahUpwardExp_eq_sum`,
  `Combinatorics.shelahUpwardBlock`, `Combinatorics.shelahUpwardTotal`,
  `Combinatorics.shelahPrimRecHJ`, `Combinatorics.shelahUpwardTotal_isHalesJewett_succ`,
  `Combinatorics.halesJewettNumber_le_shelahPrimRecHJ`
-/

public section

open scoped Finset

namespace Combinatorics

section ShelahUpward

/-- Block-interval word assigning `α` before `k i`, `γ i` on `[k i, l i)`, and `β` from
`l i` onward within block `i`. -/
def shelahIntervalWord {Λ : Type*} {r : ℕ} {m : Fin r → ℕ} (α β : Λ)
    (k l : Fin r → ℕ) (γ : Fin r → Λ) (i : Fin r) (q : Fin (m i)) : Λ :=
  if q.1 < k i then α else if q.1 < l i then γ i else β

/-- Definitional equality for `Combinatorics.shelahIntervalWord`. -/
theorem shelahIntervalWord_def {Λ : Type*} {r : ℕ} {m : Fin r → ℕ} (α β : Λ)
    (k l : Fin r → ℕ) (γ : Fin r → Λ) (i : Fin r) (q : Fin (m i)) :
    shelahIntervalWord α β k l γ i q =
      if q.1 < k i then α else if q.1 < l i then γ i else β := by
  rfl

/-- Pointwise evaluation formula for `Combinatorics.shelahIntervalWord`. -/
theorem shelahIntervalWord_apply {Λ : Type*} {r : ℕ} {m : Fin r → ℕ} (α β : Λ)
    (k l : Fin r → ℕ) (γ : Fin r → Λ) (i : Fin r) (q : Fin (m i)) :
    shelahIntervalWord α β k l γ i q =
      if q.1 < k i then α else if q.1 < l i then γ i else β := by
  rfl

/-- Prefix evaluation of `Combinatorics.shelahIntervalWord` (`q < k i`). -/
@[simp] theorem shelahIntervalWord_lt {Λ : Type*} {r : ℕ} {m : Fin r → ℕ} {α β : Λ}
    {k l : Fin r → ℕ} {γ : Fin r → Λ} {i : Fin r} {q : Fin (m i)} (hq : q.1 < k i) :
    shelahIntervalWord (m := m) α β k l γ i q = α := by
  simp [shelahIntervalWord, hq]

/-- Middle-interval evaluation of `Combinatorics.shelahIntervalWord` (`k i ≤ q < l i`). -/
@[simp] theorem shelahIntervalWord_mem {Λ : Type*} {r : ℕ} {m : Fin r → ℕ} {α β : Λ}
    {k l : Fin r → ℕ} {γ : Fin r → Λ} {i : Fin r} {q : Fin (m i)}
    (hk : k i ≤ q.1) (hl : q.1 < l i) :
    shelahIntervalWord (m := m) α β k l γ i q = γ i := by
  have hnot : ¬ q.1 < k i := Nat.not_lt.mpr hk
  simp [shelahIntervalWord, hnot, hl]

/-- Suffix evaluation of `Combinatorics.shelahIntervalWord` (`l i ≤ q` with `k i ≤ l i`). -/
@[simp] theorem shelahIntervalWord_ge {Λ : Type*} {r : ℕ} {m : Fin r → ℕ} {α β : Λ}
    {k l : Fin r → ℕ} {γ : Fin r → Λ} {i : Fin r} {q : Fin (m i)}
    (hl : l i ≤ q.1) (hkl : k i ≤ l i) :
    shelahIntervalWord (m := m) α β k l γ i q = β := by
  have hk : ¬ q.1 < k i := by omega
  have hl' : ¬ q.1 < l i := Nat.not_lt.mpr hl
  simp [shelahIntervalWord, hk, hl']

private lemma exists_shelahBlockIntervals_invariant_type {Λ C : Type} [Fintype Λ] [Fintype C]
    [Nonempty C] (α β : Λ) (r : ℕ) (m : Fin r → ℕ)
    (hm : ∀ i : Fin r,
      (Fintype.card C) ^
        ((Fintype.card Λ) ^ (r - 1 - i.1 + ∑ j : Fin i.1, m ⟨j.1, lt_trans j.2 i.2⟩)) ≤
        m i)
    (c : (∀ i : Fin r, Fin (m i) → Λ) → C) :
    ∃ k l : Fin r → ℕ, (∀ i, k i < l i ∧ l i ≤ m i) ∧
      ∀ γ₁ γ₂ : Fin r → Λ,
        (∀ i, γ₁ i = γ₂ i ∨ (γ₁ i = α ∨ γ₁ i = β) ∧ (γ₂ i = α ∨ γ₂ i = β)) →
        c (shelahIntervalWord α β k l γ₁) = c (shelahIntervalWord α β k l γ₂) := by
  induction r generalizing C with
  | zero =>
    refine ⟨Fin.elim0, Fin.elim0, fun i ↦ Fin.elim0 i, fun _ _ _ ↦ ?_⟩
    congr 1; funext i; exact Fin.elim0 i
  | succ r ih =>
    classical
    let mP : Fin r → ℕ := fun i ↦ m i.castSucc
    let P := ∀ i : Fin r, Fin (mP i) → Λ
    let last := Fin.last r
    let w : Fin (m last + 1) → Fin (m last) → Λ := fun t q ↦ if q.1 < t.1 then α else β
    let join : P → (Fin (m last) → Λ) → ∀ i : Fin (r + 1), Fin (m i) → Λ :=
      Fin.snoc (α := fun i : Fin (r + 1) ↦ Fin (m i) → Λ)
    let G : Fin (m last + 1) → (P → C) := fun t ν ↦ c (join ν (w t))
    have hsum : ∑ j : Fin r, mP j =
        ∑ j : Fin last.1, m ⟨j.1, lt_trans j.2 last.2⟩ := rfl
    have hcardP : Fintype.card (P → C) ≤ m last := by
      have hcard : Fintype.card P = (Fintype.card Λ) ^ (∑ j : Fin r, mP j) := by
        calc Fintype.card P = ∏ j : Fin r, Fintype.card (Fin (mP j) → Λ) := Fintype.card_pi
          _ = ∏ j : Fin r, (Fintype.card Λ) ^ mP j :=
            Finset.prod_congr rfl fun j _ ↦ by simp
          _ = (Fintype.card Λ) ^ (∑ j : Fin r, mP j) :=
            Finset.prod_pow_eq_pow_sum _ _ _
      have hpow : (Fintype.card C) ^ (Fintype.card P) ≤ m last := by
        simpa [hcard, hsum, last] using hm last
      simpa [Fintype.card_fun] using hpow
    have hcard : Fintype.card (P → C) < Fintype.card (Fin (m last + 1)) := by
      simp only [Fintype.card_fin]; omega
    obtain ⟨t₁, t₂, htne, hteq⟩ := Fintype.exists_ne_map_eq_of_card_lt G hcard
    wlog hlt : t₁ < t₂ generalizing t₁ t₂
    · exact this t₂ t₁ htne.symm hteq.symm (lt_of_le_of_ne (not_lt.mp hlt) htne.symm)
    let subst : Λ → Fin (m last) → Λ := fun a q ↦
      if q.1 < t₁.1 then α else if q.1 < t₂.1 then a else β
    have hsubst_α : subst α = w t₂ := by
      funext q
      by_cases h1 : q.1 < t₁.1
      · simp [subst, w, h1, lt_trans h1 hlt]
      · by_cases h2 : q.1 < t₂.1 <;> simp [subst, w, h1, h2]
    have hsubst_β : subst β = w t₁ := by
      funext q
      by_cases h1 : q.1 < t₁.1 <;> by_cases h2 : q.1 < t₂.1 <;> simp [subst, w, h1, h2]
    let c' : P → (Λ → C) := fun ν a ↦ c (join ν (subst a))
    have hc'_eq : ∀ ν : P, c' ν α = c' ν β := fun ν ↦ by
      have h := congrFun hteq ν
      simpa [c', G, hsubst_α, hsubst_β] using h.symm
    have hm' : ∀ i : Fin r,
        (Fintype.card (Λ → C)) ^
          ((Fintype.card Λ) ^ (r - 1 - i.1 + ∑ j : Fin i.1, mP ⟨j.1, lt_trans j.2 i.2⟩)) ≤
          mP i := by
      intro i
      have hi1 : r - 1 - i.1 + 1 = (r + 1) - 1 - i.castSucc.1 := by
        simp only [Fin.val_castSucc]; omega
      have hsum_i : ∑ j : Fin i.1, mP ⟨j.1, lt_trans j.2 i.2⟩ =
          ∑ j : Fin i.castSucc.1, m ⟨j.1, lt_trans j.2 i.castSucc.2⟩ := rfl
      have hcardC : Fintype.card (Λ → C) = (Fintype.card C) ^ (Fintype.card Λ) :=
        Fintype.card_fun
      rw [hcardC, ← pow_mul, mul_comm (Fintype.card Λ), ← pow_succ,
        Nat.add_right_comm, hsum_i, hi1]
      exact hm i.castSucc
    obtain ⟨k', l', hkl', hinv'⟩ := ih mP hm' c'
    refine ⟨Fin.snoc k' t₁.1, Fin.snoc l' t₂.1, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [Fin.snoc_last]
        exact ⟨Fin.lt_def.mp hlt, Nat.le_of_lt_succ t₂.2⟩
      · simpa [Fin.snoc_castSucc, mP] using hkl' j
    · intro γ₁ γ₂ hγ
      have hjoin : ∀ γ : Fin (r + 1) → Λ,
          shelahIntervalWord α β (Fin.snoc k' t₁.1) (Fin.snoc l' t₂.1) γ =
            join (shelahIntervalWord α β k' l' fun j ↦ γ j.castSucc) (subst (γ last)) := by
        intro γ; funext i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · funext q; simp [join, shelahIntervalWord, subst, Fin.snoc_last, last]
        · funext q; simp [join, shelahIntervalWord, Fin.snoc_castSucc, mP]
      rw [hjoin γ₁, hjoin γ₂]
      change c' (shelahIntervalWord α β k' l' fun j ↦ γ₁ j.castSucc) (γ₁ last) =
        c' (shelahIntervalWord α β k' l' fun j ↦ γ₂ j.castSucc) (γ₂ last)
      have hp : c' (shelahIntervalWord α β k' l' fun j ↦ γ₁ j.castSucc) =
          c' (shelahIntervalWord α β k' l' fun j ↦ γ₂ j.castSucc) :=
        hinv' _ _ (fun j ↦ hγ j.castSucc)
      have hlast :
          c' (shelahIntervalWord α β k' l' fun j ↦ γ₁ j.castSucc) (γ₁ last) =
          c' (shelahIntervalWord α β k' l' fun j ↦ γ₁ j.castSucc) (γ₂ last) := by
        rcases hγ last with heq | ⟨h1, h2⟩
        · rw [heq]
        · rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
          · exact hc'_eq _
          · exact (hc'_eq _).symm
      exact hlast.trans (congrFun hp (γ₂ last))

/-- Given block lengths `m : Fin r → ℕ` dominating `|C| ^ (|Λ| ^ (r - 1 - i + ∑ j < i, m j))`
at every block `i < r`, any coloring of `∀ i : Fin r, Fin (m i) → Λ` admits intervals
`k i < l i ≤ m i` whose interval-substituted words are `{α, β}`-invariant. -/
theorem exists_shelahBlockIntervals_invariant {Λ C : Type*} [Fintype Λ] [Fintype C]
    [Nonempty C] (α β : Λ) (r : ℕ) (m : Fin r → ℕ)
    (hm : ∀ i : Fin r,
      (Fintype.card C) ^
        ((Fintype.card Λ) ^ (r - 1 - i.1 + ∑ j : Fin i.1, m ⟨j.1, lt_trans j.2 i.2⟩)) ≤
        m i)
    (c : (∀ i : Fin r, Fin (m i) → Λ) → C) :
    ∃ k l : Fin r → ℕ, (∀ i, k i < l i ∧ l i ≤ m i) ∧
      ∀ γ₁ γ₂ : Fin r → Λ,
        (∀ i, γ₁ i = γ₂ i ∨ (γ₁ i = α ∨ γ₁ i = β) ∧ (γ₂ i = α ∨ γ₂ i = β)) →
        c (shelahIntervalWord α β k l γ₁) = c (shelahIntervalWord α β k l γ₂) := by
  let n := Fintype.card Λ
  let ℓ := Fintype.card C
  let eΛ : Λ ≃ Fin n := Fintype.equivFin Λ
  let eC : C ≃ Fin ℓ := Fintype.equivFin C
  have : Nonempty (Fin ℓ) := ⟨eC (Classical.arbitrary C)⟩
  let c' : (∀ i : Fin r, Fin (m i) → Fin n) → Fin ℓ :=
    fun ν ↦ eC (c fun i q ↦ eΛ.symm (ν i q))
  have hm' : ∀ i : Fin r,
      (Fintype.card (Fin ℓ)) ^
        ((Fintype.card (Fin n)) ^ (r - 1 - i.1 + ∑ j : Fin i.1, m ⟨j.1, lt_trans j.2 i.2⟩)) ≤
        m i := by
    simpa [n, ℓ] using hm
  obtain ⟨k, l, hkl, hinv⟩ :=
    exists_shelahBlockIntervals_invariant_type (eΛ α) (eΛ β) r m hm' c'
  refine ⟨k, l, hkl, fun γ₁ γ₂ hγ ↦ ?_⟩
  have htrans : ∀ γ : Fin r → Λ,
      shelahIntervalWord (m := m) α β k l γ =
        fun i q ↦ eΛ.symm (shelahIntervalWord (m := m) (eΛ α) (eΛ β) k l (eΛ ∘ γ) i q) := by
    intro γ; funext i q; dsimp [shelahIntervalWord]
    split_ifs <;> simp
  rw [htrans γ₁, htrans γ₂]
  have hγ' : ∀ i, (eΛ ∘ γ₁) i = (eΛ ∘ γ₂) i ∨
      ((eΛ ∘ γ₁) i = eΛ α ∨ (eΛ ∘ γ₁) i = eΛ β) ∧
        ((eΛ ∘ γ₂) i = eΛ α ∨ (eΛ ∘ γ₂) i = eΛ β) := by
    intro i
    rcases hγ i with heq | ⟨h1, h2⟩
    · left; simp [heq]
    · right
      refine ⟨?_, ?_⟩
      · rcases h1 with h | h <;> simp [h]
      · rcases h2 with h | h <;> simp [h]
  exact eC.injective (hinv (eΛ ∘ γ₁) (eΛ ∘ γ₂) hγ')

/-- Tower-exponent sequence `s_i = r - 1 - i + ∑_{j < i} ℓ ^ (n ^ s_j)` in Shelah's bound. -/
def shelahUpwardExp (n ℓ r : ℕ) : ℕ → ℕ
  | 0 => r - 1
  | i + 1 => shelahUpwardExp n ℓ r i - 1 + ℓ ^ (n ^ shelahUpwardExp n ℓ r i)

/-- Base value of `Combinatorics.shelahUpwardExp`. -/
@[simp] theorem shelahUpwardExp_zero (n ℓ r : ℕ) :
    shelahUpwardExp n ℓ r 0 = r - 1 := by
  rfl

/-- Successor recurrence for `Combinatorics.shelahUpwardExp`. -/
@[simp] theorem shelahUpwardExp_succ (n ℓ r i : ℕ) :
    shelahUpwardExp n ℓ r (i + 1) =
      shelahUpwardExp n ℓ r i - 1 + ℓ ^ (n ^ shelahUpwardExp n ℓ r i) := by
  rfl

/-- Block lengths `m_i = ℓ ^ (n ^ s_i)` in Shelah's upward Hales--Jewett step. -/
def shelahUpwardBlock (n ℓ r : ℕ) (i : Fin r) : ℕ :=
  ℓ ^ (n ^ shelahUpwardExp n ℓ r i.1)

/-- Definitional formula for `Combinatorics.shelahUpwardBlock`. -/
theorem shelahUpwardBlock_def (n ℓ r : ℕ) (i : Fin r) :
    shelahUpwardBlock n ℓ r i = ℓ ^ (n ^ shelahUpwardExp n ℓ r i.1) := by
  rfl

/-- Total dimension `∑_{i < r} ℓ ^ (n ^ s_i)` in Shelah's upward Hales--Jewett step. -/
def shelahUpwardTotal (n ℓ r : ℕ) : ℕ :=
  ∑ i : Fin r, shelahUpwardBlock n ℓ r i

/-- Definitional formula for `Combinatorics.shelahUpwardTotal`. -/
theorem shelahUpwardTotal_def (n ℓ r : ℕ) :
    shelahUpwardTotal n ℓ r = ∑ i : Fin r, shelahUpwardBlock n ℓ r i := by
  rfl

/-- Closed-sum identity `s_i = r - 1 - i + ∑_{j < i} m_j` for `i < r` when `1 ≤ ℓ`. -/
theorem shelahUpwardExp_eq_sum {n ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (i : ℕ) (hi : i < r) :
    shelahUpwardExp n ℓ r i =
      r - 1 - i + ∑ j : Fin i, shelahUpwardBlock n ℓ r ⟨j.1, lt_trans j.2 hi⟩ := by
  induction i with
  | zero => simp
  | succ i ih =>
    have hi' : i < r := Nat.lt_of_succ_lt hi
    have h1 : 1 ≤ ℓ ^ (n ^ shelahUpwardExp n ℓ r i) := Nat.one_le_pow _ _ hℓ
    have h2 : 1 ≤ r - 1 - i := by omega
    have hcast :
        ∑ j : Fin i, shelahUpwardBlock n ℓ r ⟨(Fin.castSucc j).1,
          lt_trans (Fin.castSucc j).2 hi⟩ =
        ∑ j : Fin i, shelahUpwardBlock n ℓ r ⟨j.1, lt_trans j.2 hi'⟩ := rfl
    have hlast :
        shelahUpwardBlock n ℓ r ⟨(Fin.last i).1, lt_trans (Fin.last i).2 hi⟩ =
        ℓ ^ (n ^ shelahUpwardExp n ℓ r i) := by
      simp [shelahUpwardBlock_def]
    rw [shelahUpwardExp_succ, Fin.sum_univ_castSucc, hcast, hlast, ih hi']
    omega

/-- Shelah's primitive-recursive upper bound on `halesJewettNumber n ℓ`. -/
def shelahPrimRecHJ : ℕ → ℕ → ℕ
  | _, 0 => 0
  | 0, _ + 1 => 1
  | 1, _ + 1 => 1
  | n' + 2, ℓ + 1 => shelahUpwardTotal (n' + 2) (ℓ + 1) (shelahPrimRecHJ (n' + 1) (ℓ + 1))

/-- Zero-color boundary equation for `Combinatorics.shelahPrimRecHJ`. -/
@[simp] theorem shelahPrimRecHJ_zero_right (n : ℕ) : shelahPrimRecHJ n 0 = 0 := by
  cases n <;> rfl

/-- Empty-alphabet equation for `Combinatorics.shelahPrimRecHJ`. -/
@[simp] theorem shelahPrimRecHJ_zero_succ (ℓ : ℕ) : shelahPrimRecHJ 0 (ℓ + 1) = 1 := by
  rfl

/-- Singleton-alphabet equation for `Combinatorics.shelahPrimRecHJ`. -/
@[simp] theorem shelahPrimRecHJ_one_succ (ℓ : ℕ) : shelahPrimRecHJ 1 (ℓ + 1) = 1 := by
  rfl

/-- Inductive step equation for `Combinatorics.shelahPrimRecHJ`. -/
@[simp] theorem shelahPrimRecHJ_add_two_succ (n' ℓ : ℕ) :
    shelahPrimRecHJ (n' + 2) (ℓ + 1) =
      shelahUpwardTotal (n' + 2) (ℓ + 1) (shelahPrimRecHJ (n' + 1) (ℓ + 1)) := by
  rfl

/-- Shelah's upward Hales--Jewett theorem: an `(n, ℓ)`-Hales--Jewett threshold `r` yields an
`(n + 1, ℓ)`-Hales--Jewett threshold `shelahUpwardTotal (n + 1) ℓ r`. -/
theorem shelahUpwardTotal_isHalesJewett_succ {n ℓ r : ℕ} (h : IsHalesJewett n ℓ r) :
    IsHalesJewett (n + 1) ℓ (shelahUpwardTotal (n + 1) ℓ r) := by
  rw [isHalesJewett_iff_fin]
  intro c
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact Fin.elim0 (c (fun _ ↦ 0))
  have hr : 1 ≤ r := le_trans (halesJewettNumber_pos n hℓ) (halesJewettNumber_le h)
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hpos : 1 ≤ shelahUpwardTotal 1 ℓ r := by
      have hmem : shelahUpwardBlock 1 ℓ r ⟨0, hr⟩ ≤ shelahUpwardTotal 1 ℓ r := by
        rw [shelahUpwardTotal_def]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, hr⟩ : Fin r))
      have h1 : 1 ≤ shelahUpwardBlock 1 ℓ r ⟨0, hr⟩ := by
        rw [shelahUpwardBlock_def]
        exact Nat.one_le_pow _ _ hℓ
      omega
    exact isHalesJewett_iff_fin.mp (halesJewettNumber_le_iff.mp
      (by simpa [halesJewettNumber_one_left hℓ] using hpos)) c
  let m : Fin r → ℕ := shelahUpwardBlock (n + 1) ℓ r
  let T := shelahUpwardTotal (n + 1) ℓ r
  let e : ((i : Fin r) × Fin (m i)) ≃ Fin T := finSigmaFinEquiv
  let α : Fin (n + 1) := ⟨0, Nat.succ_pos n⟩
  let β : Fin (n + 1) := Fin.last n
  let ι : Fin n → Fin (n + 1) := Fin.castSucc
  have hια : ι ⟨0, hn⟩ = α := Fin.ext rfl
  let cBlock : (∀ i : Fin r, Fin (m i) → Fin (n + 1)) → Fin ℓ :=
    fun ν ↦ c fun p ↦ ν (e.symm p).1 (e.symm p).2
  have hm : ∀ i : Fin r,
      (Fintype.card (Fin ℓ)) ^
        ((Fintype.card (Fin (n + 1))) ^
          (r - 1 - i.1 + ∑ j : Fin i.1, m ⟨j.1, lt_trans j.2 i.2⟩)) ≤ m i := by
    intro i
    simp only [Fintype.card_fin, m]
    rw [← shelahUpwardExp_eq_sum hℓ i.1 i.2, shelahUpwardBlock_def]
  have : Nonempty (Fin ℓ) := ⟨⟨0, hℓ⟩⟩
  obtain ⟨k, l, hkl, hinv⟩ := exists_shelahBlockIntervals_invariant α β r m hm cBlock
  let c₀ : (Fin r → Fin n) → Fin ℓ := fun γ₀ ↦
    cBlock (shelahIntervalWord α β k l (ι ∘ γ₀))
  obtain ⟨L₀, hL₀, hmono₀⟩ := isHalesJewett_iff_fin.mp h c₀
  obtain ⟨u₀, ⟨i₀, hi₀⟩, η₀, rfl⟩ := isCombinatorialLine_iff.mp hL₀
  let u : Set (Fin T) := {p | (e.symm p).1 ∈ u₀ ∧ k (e.symm p).1 ≤ (e.symm p).2.1 ∧
    (e.symm p).2.1 < l (e.symm p).1}
  let p₀ : Fin T := e ⟨i₀, ⟨k i₀, lt_of_lt_of_le (hkl i₀).1 (hkl i₀).2⟩⟩
  have hp₀ : p₀ ∈ u := by
    have hsymm : e.symm p₀ = ⟨i₀, ⟨k i₀, lt_of_lt_of_le (hkl i₀).1 (hkl i₀).2⟩⟩ :=
      Equiv.symm_apply_apply e _
    dsimp only [u, Set.mem_ofPred_eq]
    rw [hsymm]
    exact ⟨hi₀, le_rfl, (hkl i₀).1⟩
  classical
  let η : {p : Fin T // p ∉ u} → Fin (n + 1) := fun ⟨p, hp⟩ ↦
    let i := (e.symm p).1
    let q := (e.symm p).2
    if hqk : q.1 < k i then α
    else if hql : q.1 < l i then
      ι (η₀ ⟨i, fun hi ↦ hp ⟨hi, Nat.not_lt.mp hqk, hql⟩⟩)
    else β
  refine ⟨combLineSet u η, isCombinatorialLine_iff.mpr ⟨u, ⟨p₀, hp₀⟩, η, rfl⟩, ?_⟩
  have hl_lift : ∀ ρ ∈ combLineSet u η, ∃ γ₀ ∈ combLineSet u₀ η₀, c ρ = c₀ γ₀ := by
    intro ρ hρ
    obtain ⟨hf, hc⟩ := mem_combLineSet_iff.mp hρ
    let x := ρ p₀
    let γ : Fin r → Fin (n + 1) := fun i ↦ if hi : i ∈ u₀ then x else ι (η₀ ⟨i, hi⟩)
    have hρ : ρ = fun p ↦ shelahIntervalWord α β k l γ (e.symm p).1 (e.symm p).2 := by
      funext p
      by_cases hp : p ∈ u
      · rw [hc p hp p₀ hp₀, shelahIntervalWord_mem hp.2.1 hp.2.2]
        simp [γ, hp.1, x]
      · rw [hf p hp]
        dsimp only [η]
        rw [shelahIntervalWord_apply]
        split_ifs with h1 h2
        · rfl
        · have hi : (e.symm p).1 ∉ u₀ := fun hi ↦ hp ⟨hi, Nat.not_lt.mp h1, h2⟩
          simp [γ, hi]
        · rfl
    let γ₀ : Fin r → Fin n := fun i ↦
      if hi : i ∈ u₀ then
        if hx : x = β then ⟨0, hn⟩ else ⟨x.1, by
          have hxlt := x.2
          by_contra! hge
          exact hx (Fin.ext (by simp [β, Fin.val_last]; omega))⟩
      else η₀ ⟨i, hi⟩
    refine ⟨γ₀, mem_combLineSet_iff.mpr
      ⟨fun i hi ↦ by simp [γ₀, hi], fun i hi j hj ↦ by simp [γ₀, hi, hj]⟩, ?_⟩
    have hγeq : ∀ i, γ i = ι (γ₀ i) ∨ (γ i = α ∨ γ i = β) ∧ (ι (γ₀ i) = α ∨ ι (γ₀ i) = β) := by
      intro i
      by_cases hi : i ∈ u₀
      · by_cases hx : x = β
        · right; simp [γ, γ₀, hi, hx, hια]
        · left; ext; simp [γ, γ₀, hi, hx, ι]
      · left; simp [γ, γ₀, hi]
    calc c ρ = cBlock (shelahIntervalWord α β k l γ) := congrArg c hρ
      _ = cBlock (shelahIntervalWord α β k l (ι ∘ γ₀)) := hinv γ (ι ∘ γ₀) hγeq
      _ = c₀ γ₀ := rfl
  intro ρ₁ h₁ ρ₂ h₂
  obtain ⟨γ₁, hγ₁, hc₁⟩ := hl_lift ρ₁ h₁
  obtain ⟨γ₂, hγ₂, hc₂⟩ := hl_lift ρ₂ h₂
  exact hc₁.trans ((hmono₀ hγ₁ hγ₂).trans hc₂.symm)

/-- Shelah's primitive-recursive upper bound on `Combinatorics.halesJewettNumber n ℓ`. -/
theorem halesJewettNumber_le_shelahPrimRecHJ (n ℓ : ℕ) :
    halesJewettNumber n ℓ ≤ shelahPrimRecHJ n ℓ := by
  rw [halesJewettNumber_le_iff]
  cases ℓ with
  | zero =>
    simpa [shelahPrimRecHJ] using
      halesJewettNumber_le_iff.mp (le_of_eq (halesJewettNumber_zero_right n))
  | succ ℓ' =>
    induction n with
    | zero =>
      simpa [shelahPrimRecHJ] using
        halesJewettNumber_le_iff.mp (le_of_eq (halesJewettNumber_zero_left (Nat.succ_pos ℓ')))
    | succ n ih =>
      cases n with
      | zero =>
        simpa [shelahPrimRecHJ] using
          halesJewettNumber_le_iff.mp (le_of_eq (halesJewettNumber_one_left (Nat.succ_pos ℓ')))
      | succ n' =>
        simpa [shelahPrimRecHJ] using shelahUpwardTotal_isHalesJewett_succ ih

end ShelahUpward

end Combinatorics
