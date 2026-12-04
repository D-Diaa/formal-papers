/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.GroupTheory.Finite.FriedlanderGordonMiller.RotationalOrtho

import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Even-Order Four-Point Double-Swap Splice Theorems

This module establishes the two even-order four-point double-swap (`4B`) splice theorems built on
`RotationalOrtho`:

1. **Direct-product splice (`exists_evenFourSplice_prod`)**: if `Q` is a finite
   additive commutative group of even cardinality `8 ≤ Fintype.card Q` admitting `α` with
   `IsAddRotationalOrtho α ∧ HasEvenFourSplice α`, and `H` is any finite nontrivial additively
   R-sequenceable commutative group, then `Q × H` admits `Φ` with
   `IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ` (and hence `IsAddRSequenceable (Q × H)`).
2. **Klein-four extension splice (`exists_evenFourSplice_of_klein_ext`)**: if `S` is a
   (possibly non-split) central extension of `Q` (`8 ≤ Fintype.card Q`, `Even (Fintype.card Q)`,
   `IsAddRotationalOrtho α ∧ HasEvenFourSplice α`) by `ZMod 2 × ZMod 2`, then `S` admits `Φ` with
   `IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ`.
-/

public section

namespace PaperLib.FriedlanderGordonMiller

section BundleFramework

/-- Ordered product of fiber permutations `γ ((α ^ k) q₀)` along an `α`-orbit starting at `q₀`. -/
@[expose]
def fiberProdChain {Q H : Type*} (α : Equiv.Perm Q) (γ : Q → Equiv.Perm H) (q₀ : Q) :
    ℕ → Equiv.Perm H
  | 0 => 1
  | k + 1 => γ ((α ^ k) q₀) * fiberProdChain α γ q₀ k

@[simp]
theorem fiberProdChain_zero {Q H : Type*} (α : Equiv.Perm Q) (γ : Q → Equiv.Perm H) (q₀ : Q) :
    fiberProdChain α γ q₀ 0 = 1 :=
  rfl

@[simp]
theorem fiberProdChain_succ {Q H : Type*} (α : Equiv.Perm Q) (γ : Q → Equiv.Perm H) (q₀ : Q)
    (k : ℕ) :
    fiberProdChain α γ q₀ (k + 1) = γ ((α ^ k) q₀) * fiberProdChain α γ q₀ k :=
  rfl

/-- Bundle permutation `(q, h) ↦ (α q, γ q h)` on `Q × H`. -/
@[expose]
def bundlePerm {Q H : Type*} (α : Equiv.Perm Q) (γ : Q → Equiv.Perm H) : Equiv.Perm (Q × H) where
  toFun p := (α p.1, γ p.1 p.2)
  invFun p := (α⁻¹ p.1, (γ (α⁻¹ p.1))⁻¹ p.2)
  left_inv p := by
    rcases p with ⟨q, h⟩
    simp
  right_inv p := by
    rcases p with ⟨q, h⟩
    simp

@[simp]
theorem bundlePerm_apply {Q H : Type*} (α : Equiv.Perm Q) (γ : Q → Equiv.Perm H) (p : Q × H) :
    bundlePerm α γ p = (α p.1, γ p.1 p.2) :=
  rfl

theorem bundlePerm_pow_apply {Q H : Type*} (α : Equiv.Perm Q) (γ : Q → Equiv.Perm H) (q₀ : Q) :
    ∀ (k : ℕ) (h : H),
      ((bundlePerm α γ) ^ k) (q₀, h) = ((α ^ k) q₀, fiberProdChain α γ q₀ k h)
  | 0, _ => rfl
  | k + 1, h => by
    rw [pow_succ', Equiv.Perm.mul_apply, bundlePerm_pow_apply α γ q₀ k h, bundlePerm_apply,
      pow_succ', Equiv.Perm.mul_apply, fiberProdChain_succ, Equiv.Perm.mul_apply]

/-- Given `IsAddRotationalOrtho α` on `Q` with `2 ≤ Fintype.card Q` and `q₀ ≠ 0`, the forward orbit
`k ↦ (α ^ k) q₀` on `0 .. Fintype.card Q - 2` is bijective onto `Q \ {0}` and wraps at
`M = Fintype.card Q - 1`. -/
theorem orbit_bijective_of_isAddRotationalOrtho {Q : Type*} [AddCommGroup Q] [Fintype Q]
    {α : Equiv.Perm Q} (hα : IsAddRotationalOrtho α) (_hcard : 2 ≤ Fintype.card Q) {q₀ : Q}
    (hq₀ : q₀ ≠ 0) :
    let M := Fintype.card Q - 1
    (∀ a b : ℕ, a < M → b < M → (α ^ a) q₀ = (α ^ b) q₀ → a = b) ∧
    (∀ q : Q, q ≠ 0 → ∃ k < M, (α ^ k) q₀ = q) ∧
    (α ^ M) q₀ = q₀ := by
  intro M
  classical
  let S := {q : Q // q ≠ 0}
  have hmem : ∀ q : Q, α q ≠ 0 ↔ q ≠ 0 :=
    fun q ↦ ⟨fun h h0 ↦ h (h0 ▸ hα.1), hα.apply_ne_zero⟩
  let P : Equiv.Perm S := α.subtypePerm hmem
  have hP_pow : ∀ (k : ℕ) (s : S), ((P ^ k) s).1 = (α ^ k) s.1 := by
    intro k s
    induction k generalizing s with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
      exact congrArg α (ih s)
  have hfull : P.IsFullCycle := by
    rw [Equiv.Perm.isFullCycle_iff_forall_exists_pow_apply_eq]
    intro x y
    obtain ⟨k, hk⟩ := hα.2.2 x.1 y.1 x.2 y.2
    exact ⟨k, Subtype.ext (by rw [hP_pow, hk])⟩
  have hcardS : Fintype.card S = M := by
    simp [S, M]
  let s₀ : S := ⟨q₀, hq₀⟩
  refine ⟨?_, ?_, ?_⟩
  · intro a b ha hb hab
    have ha' : a < Fintype.card S := by omega
    have hb' : b < Fintype.card S := by omega
    have heqS : (fun k : Fin (Fintype.card S) ↦ (P ^ k.1) s₀) ⟨a, ha'⟩ =
        (fun k : Fin (Fintype.card S) ↦ (P ^ k.1) s₀) ⟨b, hb'⟩ :=
      Subtype.ext (by rw [hP_pow, hP_pow, hab])
    have hfin := hfull.injective_pow_apply s₀ heqS
    exact congrArg Fin.val hfin
  · intro q hq
    obtain ⟨k, hk⟩ := hfull.surjective_pow_apply s₀ ⟨q, hq⟩
    dsimp only at hk
    refine ⟨k.1, by omega, ?_⟩
    rw [← hP_pow k.1 s₀, hk]
  · have hwrap := congrArg Subtype.val (hfull.pow_card_apply s₀)
    rwa [hP_pow, hcardS] at hwrap

/-- If `α` is an additive orthomorphism on `Q` and `γ q` is an additive orthomorphism on `H` for
every `q : Q`, then `bundlePerm α γ` is an additive orthomorphism on `Q × H`. -/
theorem isAddOrtho_bundlePerm {Q H : Type*} [AddCommGroup Q] [AddCommGroup H] {α : Equiv.Perm Q}
    (hα : IsAddOrtho α) {γ : Q → Equiv.Perm H} (hγ : ∀ q : Q, IsAddOrtho (γ q)) :
    IsAddOrtho (bundlePerm α γ) := by
  refine ⟨fun x y hxy ↦ ?_, fun d ↦ ?_⟩
  · dsimp only at hxy
    have h1 : α x.1 - x.1 = α y.1 - y.1 := congrArg Prod.fst hxy
    have hq : x.1 = y.1 := hα.1 h1
    have h2 : γ x.1 x.2 - x.2 = γ y.1 y.2 - y.2 := congrArg Prod.snd hxy
    rw [hq] at h2
    exact Prod.ext hq ((hγ y.1).1 h2)
  · obtain ⟨q, hq⟩ := hα.2 d.1
    dsimp only at hq
    obtain ⟨h, hh⟩ := (hγ q).2 d.2
    dsimp only at hh
    refine ⟨(q, h), ?_⟩
    ext
    · exact hq
    · exact hh

private def indexChain {H : Type*} (σ : ℕ → Equiv.Perm H) : ℕ → Equiv.Perm H
  | 0 => 1
  | k + 1 => σ k * indexChain σ k

private theorem indexChain_congr {H : Type*} {σ₁ σ₂ : ℕ → Equiv.Perm H} :
    ∀ {n : ℕ}, (∀ k < n, σ₁ k = σ₂ k) → indexChain σ₁ n = indexChain σ₂ n
  | 0, _ => rfl
  | n + 1, h => by
    simp only [indexChain]
    rw [h n (Nat.lt_succ_self n), indexChain_congr fun k hk ↦ h k (Nat.lt_succ_of_lt hk)]

private theorem indexChain_alt_even {H : Type*} (β : Equiv.Perm H) (σ : ℕ → Equiv.Perm H)
    {base : ℕ} (hbase : Even base)
    (h_init : indexChain σ base = 1) :
    ∀ u : ℕ,
      (∀ k, base ≤ k → k < base + 2 * u → σ k = if Even k then β else β⁻¹) →
      indexChain σ (base + 2 * u) = 1
  | 0, _ => by simpa using h_init
  | u + 1, hσ => by
    have ih := indexChain_alt_even β σ hbase h_init u fun k hlo hhi ↦
      hσ k hlo (by omega)
    have heq : base + 2 * (u + 1) = (base + 2 * u + 1) + 1 := by omega
    rw [heq, indexChain, indexChain]
    have h_even0 : Even (base + 2 * u) := by
      rw [Nat.even_iff] at hbase ⊢
      omega
    have h_not_even1 : ¬ Even (base + 2 * u + 1) := by
      rw [Nat.even_iff] at hbase ⊢
      omega
    have hs0 : σ (base + 2 * u) = β := by
      rw [hσ (base + 2 * u) (by omega) (by omega)]
      simp [h_even0]
    have hs1 : σ (base + 2 * u + 1) = β⁻¹ := by
      rw [hσ (base + 2 * u + 1) (by omega) (by omega)]
      simp [h_not_even1]
    rw [hs1, hs0, ih, mul_one, inv_mul_cancel]

private def expSeqCaseA2 (r k : ℕ) : ℤ :=
  if k = 0 then 1
  else if k = 1 ∨ k = 2 then 0
  else if r ≤ 5 then
    if k = r then 1
    else if k ≤ 5 then -1
    else if Even k then 1 else -1
  else
    if k = 3 ∨ k = 4 then -1
    else if k < r then (if Odd k then 1 else -1)
    else if k = r then 1
    else if Even k then 1 else -1

private def expSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k + 1 => f k + expSum f k

private theorem expSum_alt_from_even (f : ℕ → ℤ) {base : ℕ} (hbase : Even base)
    (h_init : expSum f base = 0) :
    ∀ u : ℕ,
      (∀ k, base ≤ k → k < base + 2 * u → f k = if Even k then 1 else -1) →
      expSum f (base + 2 * u) = 0
  | 0, _ => by simpa using h_init
  | u + 1, hf => by
    have ih := expSum_alt_from_even f hbase h_init u fun k hlo hhi ↦ hf k hlo (by omega)
    have heq : base + 2 * (u + 1) = (base + 2 * u + 1) + 1 := by omega
    rw [heq, expSum, expSum]
    have h_even0 : Even (base + 2 * u) := by
      rw [Nat.even_iff] at hbase ⊢
      omega
    have h_not_even1 : ¬ Even (base + 2 * u + 1) := by
      rw [Nat.even_iff] at hbase ⊢
      omega
    have hf1 : f (base + 2 * u + 1) = -1 := by
      rw [hf (base + 2 * u + 1) (by omega) (by omega)]
      simp [h_not_even1]
    have hf0 : f (base + 2 * u) = 1 := by
      rw [hf (base + 2 * u) (by omega) (by omega)]
      simp [h_even0]
    rw [hf1, hf0, ih]
    omega

private theorem expSum_alt_from_odd (f : ℕ → ℤ) {base : ℕ} (hbase : Odd base) :
    ∀ t : ℕ,
      (∀ k, base ≤ k → k < base + t → f k = if Odd k then 1 else -1) →
      expSum f (base + t) = expSum f base + (if Odd t then 1 else 0)
  | 0, _ => by simp
  | t + 1, hf => by
    have ih := expSum_alt_from_odd f hbase t fun k hlo hhi ↦ hf k hlo (by omega)
    have heq : base + (t + 1) = (base + t) + 1 := by omega
    rw [heq, expSum, ih, hf (base + t) (by omega) (by omega)]
    rw [Nat.odd_iff] at hbase
    by_cases ht : Odd t
    · have h1 : ¬ Odd (base + t) := by
        rw [Nat.odd_iff] at ht ⊢
        omega
      have h2 : ¬ Odd (t + 1) := by
        rw [Nat.odd_iff] at ht ⊢
        omega
      simp only [h1, ht, h2, ↓reduceIte]
      omega
    · have h1 : Odd (base + t) := by
        rw [Nat.odd_iff] at ht ⊢
        omega
      have h2 : Odd (t + 1) := by
        rw [Nat.odd_iff] at ht ⊢
        omega
      simp only [h1, ht, h2, ↓reduceIte]
      omega

private theorem expSum_even_tail (f : ℕ → ℤ) {start : ℕ} :
    ∀ t : ℕ,
      (∀ k, start ≤ k → k < start + t → f k = if Even k then 1 else -1) →
      expSum f (start + t) = expSum f start +
        (if Odd t then (if Even start then 1 else -1) else 0)
  | 0, _ => by simp
  | t + 1, hf => by
    have ih := expSum_even_tail f t fun k hlo hhi ↦ hf k hlo (by omega)
    have heq : start + (t + 1) = (start + t) + 1 := by omega
    rw [heq, expSum, ih, hf (start + t) (by omega) (by omega)]
    by_cases hs : Even start
    · by_cases ht : Odd t
      · have h1 : ¬ Even (start + t) := by
          rw [Nat.even_iff] at hs ⊢
          rw [Nat.odd_iff] at ht
          omega
        have h2 : ¬ Odd (t + 1) := by
          rw [Nat.odd_iff] at ht ⊢
          omega
        simp only [h1, ht, hs, h2, ↓reduceIte]
        omega
      · have h1 : Even (start + t) := by
          rw [Nat.even_iff] at hs ⊢
          rw [Nat.odd_iff] at ht
          omega
        have h2 : Odd (t + 1) := by
          rw [Nat.odd_iff] at ht ⊢
          omega
        simp only [h1, ht, h2, hs, ↓reduceIte]
        omega
    · by_cases ht : Odd t
      · have h1 : Even (start + t) := by
          rw [Nat.even_iff] at hs ⊢
          rw [Nat.odd_iff] at ht
          omega
        have h2 : ¬ Odd (t + 1) := by
          rw [Nat.odd_iff] at ht ⊢
          omega
        simp only [h1, ht, hs, h2, ↓reduceIte]
        omega
      · have h1 : ¬ Even (start + t) := by
          rw [Nat.even_iff] at hs ⊢
          rw [Nat.odd_iff] at ht
          omega
        have h2 : Odd (t + 1) := by
          rw [Nat.odd_iff] at ht ⊢
          omega
        simp only [h1, ht, h2, hs, ↓reduceIte]
        omega

private theorem expSum_caseA2_eq_zero {M r : ℕ} (hM7 : 7 ≤ M) (hModd : Odd M)
    (hr3 : 3 ≤ r) (hrM : r ≤ M - 2) :
    expSum (expSeqCaseA2 r) (M - 1) = 0 := by
  rcases hModd with ⟨u, rfl⟩
  by_cases hr5 : r ≤ 5
  · have h6 : expSum (expSeqCaseA2 r) 6 = 0 := by
      have hr_cases : r = 3 ∨ r = 4 ∨ r = 5 := by omega
      rcases hr_cases with rfl | rfl | rfl
      · decide
      · decide
      · decide
    have hM1 : 2 * u + 1 - 1 = 6 + 2 * (u - 3) := by omega
    rw [hM1]
    exact expSum_alt_from_even (expSeqCaseA2 r) ⟨3, rfl⟩ h6 (u - 3) fun k hlo _ ↦ by
      simp only [expSeqCaseA2]
      have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      have hk2 : k ≠ 2 := by omega
      have hkr : k ≠ r := by omega
      have hk5 : ¬ k ≤ 5 := by omega
      simp [hk0, hk1, hk2, hr5, hkr, hk5]
  · have h5 : expSum (expSeqCaseA2 r) 5 = -1 := by
      simp [expSum, expSeqCaseA2, hr5]
    have h_to_r : expSum (expSeqCaseA2 r) r = -1 + (if Odd (r - 5) then 1 else 0) := by
      have hr_eq : expSum (expSeqCaseA2 r) r = expSum (expSeqCaseA2 r) (5 + (r - 5)) :=
        congrArg (expSum (expSeqCaseA2 r)) (by omega)
      rw [hr_eq,
        expSum_alt_from_odd (expSeqCaseA2 r) (base := 5) ⟨2, rfl⟩ (r - 5) (fun k hlo hhi ↦ by
        simp only [expSeqCaseA2]
        have hk0 : k ≠ 0 := by omega
        have hk1 : k ≠ 1 := by omega
        have hk2 : k ≠ 2 := by omega
        have hk3 : k ≠ 3 := by omega
        have hk4 : k ≠ 4 := by omega
        have hkr : k < r := by omega
        simp [hk0, hk1, hk2, hr5, hk3, hk4, hkr]), h5]
    have h_at_r1 : expSum (expSeqCaseA2 r) (r + 1) = (if Odd (r - 5) then 1 else 0) := by
      rw [expSum, h_to_r]
      have hr_val : expSeqCaseA2 r r = 1 := by
        simp only [expSeqCaseA2]
        have hr0 : r ≠ 0 := by omega
        have hr1 : r ≠ 1 := by omega
        have hr2 : r ≠ 2 := by omega
        have hr3' : r ≠ 3 := by omega
        have hr4 : r ≠ 4 := by omega
        simp [hr0, hr1, hr2, hr5, hr3', hr4]
      rw [hr_val]
      omega
    have hM1 : 2 * u + 1 - 1 = (r + 1) + (2 * u - r - 1) := by omega
    rw [hM1, expSum_even_tail (expSeqCaseA2 r) (2 * u - r - 1) (fun k hlo _ ↦ by
      simp only [expSeqCaseA2]
      have hk0 : k ≠ 0 := by omega
      have hk1 : k ≠ 1 := by omega
      have hk2 : k ≠ 2 := by omega
      have hk3 : k ≠ 3 := by omega
      have hk4 : k ≠ 4 := by omega
      have hklt : ¬ k < r := by omega
      have hkne : k ≠ r := by omega
      simp [hk0, hk1, hk2, hr5, hk3, hk4, hklt, hkne]),
      h_at_r1]
    by_cases hr_even : Even r
    · have h_odd1 : Odd (r - 5) := by
        rw [Nat.even_iff] at hr_even
        rw [Nat.odd_iff]
        omega
      have h_odd2 : Odd (2 * u - r - 1) := by
        rw [Nat.even_iff] at hr_even
        rw [Nat.odd_iff]
        omega
      have h_not_ev : ¬ Even (r + 1) := by
        rw [Nat.even_iff] at hr_even ⊢
        omega
      simp only [h_odd1, h_odd2, h_not_ev, ↓reduceIte]
      omega
    · have h_not_odd1 : ¬ Odd (r - 5) := by
        rw [Nat.even_iff] at hr_even
        rw [Nat.odd_iff]
        omega
      have h_not_odd2 : ¬ Odd (2 * u - r - 1) := by
        rw [Nat.even_iff] at hr_even
        rw [Nat.odd_iff]
        omega
      simp only [h_not_odd1, h_not_odd2, ↓reduceIte]
      omega

private theorem indexChain_caseA2 {H : Type*} (β g₁ : Equiv.Perm H) {M r : ℕ}
    (hM7 : 7 ≤ M) (hModd : Odd M) (hr3 : 3 ≤ r) (hrM : r ≤ M - 2) :
    let σ : ℕ → Equiv.Perm H := fun k ↦
      if k = 1 then g₁
      else if k = 2 then g₁⁻¹
      else β ^ (expSeqCaseA2 r k)
    indexChain σ (M - 1) = 1 := by
  intro σ
  have hchain : ∀ k : ℕ, 3 ≤ k → indexChain σ k = β ^ (expSum (expSeqCaseA2 r) k) := by
    intro k hk
    induction k with
    | zero => omega
    | succ n ih =>
      by_cases hn3 : 3 ≤ n
      · rw [indexChain, ih hn3, expSum]
        have hn1 : n ≠ 1 := by omega
        have hn2 : n ≠ 2 := by omega
        have hσn : σ n = β ^ (expSeqCaseA2 r n) := by simp [σ, hn1, hn2]
        rw [hσn, ← zpow_add]
      · have hn_eq : n = 2 := by omega
        subst hn_eq
        simp only [indexChain, σ]
        have h_sum3 : expSum (expSeqCaseA2 r) 3 = 1 := by
          simp [expSum, expSeqCaseA2]
        rw [h_sum3, zpow_one]
        simp [expSeqCaseA2]
  rw [hchain (M - 1) (by omega), expSum_caseA2_eq_zero hM7 hModd hr3 hrM, zpow_zero]

/-- Constructs a cancelling fiber assignment `γ : Q → Equiv.Perm H` for the even-order double-swap
splice on `Q` (`8 ≤ Fintype.card Q`, `Even (Fintype.card Q)`). -/
theorem exists_cancelling_fiber_map {Q H : Type*} [AddCommGroup Q] [Fintype Q] [AddCommGroup H]
    {α : Equiv.Perm Q} (hα : IsAddRotationalOrtho α)
    (hcardQ : 8 ≤ Fintype.card Q) (hevenQ : Even (Fintype.card Q))
    {q₂ : Q} (hq₂0 : q₂ ≠ 0) (hq₁0 : α q₂ ≠ 0) (hq₃0 : q₂ - α q₂ ≠ 0)
    (hq₃1 : q₂ - α q₂ ≠ α q₂)
    {β g₁ : Equiv.Perm H} (hβ : IsAddOrtho β) (hg₁ : IsAddOrtho g₁) (h_star : H) :
    ∃ (q_start : Q) (c_tau : H) (m₂ : ℕ) (γ : Q → Equiv.Perm H),
      q_start ≠ 0 ∧
      m₂ < Fintype.card Q - 1 ∧
      γ 0 = β ∧
      γ q₂ = β ∧
      γ (α q₂) = g₁ ∧
      γ (q₂ - α q₂) = β ∧
      (∀ q : Q, IsAddOrtho (γ q)) ∧
      fiberProdChain α γ q_start (Fintype.card Q - 1) = transConjPerm c_tau β ∧
      ((bundlePerm α γ) ^ m₂) (q_start, c_tau) = (q₂, h_star) := by
  classical
  let M := Fintype.card Q - 1
  have hM7 : 7 ≤ M := by omega
  have hModd : Odd M := by
    rcases hevenQ with ⟨u, hu⟩
    exact ⟨u - 1, by omega⟩
  let q₁ := α q₂
  let q₃ := q₂ - q₁
  have hq₃2 : q₃ ≠ q₂ := fun h ↦ hq₁0 (sub_eq_self.mp h)
  obtain ⟨hinj₂, hsurj₂, hwrap₂⟩ :=
    orbit_bijective_of_isAddRotationalOrtho hα (by omega) hq₂0
  obtain ⟨r, hrM, hr_eq⟩ := hsurj₂ q₃ hq₃0
  have hr_ne0 : r ≠ 0 := fun h0 ↦ hq₃2 (by simpa [h0] using hr_eq.symm)
  have hr_ne1 : r ≠ 1 := fun h1 ↦ hq₃1 (by simpa [h1, q₁] using hr_eq.symm)
  by_cases hr_last : r = M - 1
  · have haq₃ : α q₃ = q₂ := by
      calc
        α q₃ = α ((α ^ (M - 1)) q₂) := by rw [← hr_last, hr_eq]
        _ = (α ^ M) q₂ := by
          have hM_eq : M = (M - 1) + 1 := by omega
          conv_rhs => rw [hM_eq, pow_succ', Equiv.Perm.mul_apply]
        _ = q₂ := hwrap₂
    obtain ⟨hinj₃, hsurj₃, _⟩ :=
      orbit_bijective_of_isAddRotationalOrtho hα (by omega) hq₃0
    let c_tau := β⁻¹ h_star
    let σ : ℕ → Equiv.Perm H := fun k ↦
      if k = 0 then β
      else if k = 1 then β
      else if k = 2 then g₁
      else if k = 3 then g₁⁻¹
      else if k = 4 then β⁻¹
      else if k = 5 then β⁻¹
      else if k = M - 1 then transConjPerm c_tau β
      else if Even k then β else β⁻¹
    let γ : Q → Equiv.Perm H := fun q ↦
      if hq : q = 0 then β
      else σ (Nat.find (hsurj₃ q hq))
    have hγ_orb : ∀ k < M, γ ((α ^ k) q₃) = σ k := by
      intro k hk
      have hne0 : (α ^ k) q₃ ≠ 0 := by
        induction k with
        | zero => exact hq₃0
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hα.apply_ne_zero (ih (by omega))
      simp only [γ, hne0, ↓reduceDIte]
      congr 1
      exact hinj₃ _ k (Nat.find_spec (hsurj₃ _ hne0)).1 hk (Nat.find_spec (hsurj₃ _ hne0)).2
    have hchain_eq : ∀ k ≤ M, fiberProdChain α γ q₃ k = indexChain σ k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ n ih =>
        rw [fiberProdChain_succ, indexChain, ih (by omega), hγ_orb n (by omega)]
    have h6 : indexChain σ 6 = 1 := by
      simp [indexChain, σ]
    have hM1_one : indexChain σ (M - 1) = 1 := by
      rcases hModd with ⟨u, hu⟩
      have hM_split : M - 1 = 6 + 2 * (u - 3) := by omega
      rw [hM_split]
      exact indexChain_alt_even β σ ⟨3, rfl⟩ h6 (u - 3) fun k hlo hhi ↦ by
        have hk0 : k ≠ 0 := by omega
        have hk1 : k ≠ 1 := by omega
        have hk2 : k ≠ 2 := by omega
        have hk3 : k ≠ 3 := by omega
        have hk4 : k ≠ 4 := by omega
        have hk5 : k ≠ 5 := by omega
        have hkM : k ≠ M - 1 := by omega
        simp [σ, hk0, hk1, hk2, hk3, hk4, hk5, hkM]
    refine ⟨q₃, c_tau, 1, γ, hq₃0, by omega, by simp [γ], ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h1 : (α ^ 1) q₃ = q₂ := by simpa using haq₃
      rw [← h1, hγ_orb 1 (by omega)]
      simp [σ]
    · change γ q₁ = g₁
      have h2 : (α ^ 2) q₃ = q₁ := by
        rw [pow_succ', pow_one, Equiv.Perm.mul_apply, haq₃]
      rw [← h2, hγ_orb 2 (by omega)]
      simp [σ]
    · change γ q₃ = β
      have h0 : (α ^ 0) q₃ = q₃ := rfl
      rw [← h0, hγ_orb 0 (by omega)]
      simp [σ]
    · intro q
      by_cases hq : q = 0
      · have hγq : γ q = β := by simp [γ, hq]
        rw [hγq]
        exact hβ
      · simp only [γ, hq, ↓reduceDIte]
        simp only [σ]
        split_ifs
        · exact hβ
        · exact hβ
        · exact hg₁
        · exact hg₁.inv
        · exact hβ.inv
        · exact hβ.inv
        · exact hβ.transConj c_tau
        · exact hβ
        · exact hβ.inv
    · change fiberProdChain α γ q₃ M = transConjPerm c_tau β
      have hM_pos : M = (M - 1) + 1 := by omega
      conv_lhs => rw [hM_pos]
      rw [fiberProdChain_succ, hchain_eq (M - 1) (by omega), hM1_one, mul_one,
        hγ_orb (M - 1) (by omega)]
      have hne : M - 1 ≠ 0 ∧ M - 1 ≠ 1 ∧ M - 1 ≠ 2 ∧ M - 1 ≠ 3 ∧ M - 1 ≠ 4 ∧ M - 1 ≠ 5 := by
        omega
      simp [σ, hne.1, hne.2.1, hne.2.2.1, hne.2.2.2.1, hne.2.2.2.2.1, hne.2.2.2.2.2]
    · rw [pow_one, bundlePerm_apply, haq₃]
      have h0 : (α ^ 0) q₃ = q₃ := rfl
      have hγ3 : γ q₃ = β := by
        rw [← h0, hγ_orb 0 (by omega)]
        simp [σ]
      rw [hγ3]
      simp [c_tau, β.apply_symm_apply]
  · have hr_le : r ≤ M - 2 := by omega
    let σ : ℕ → Equiv.Perm H := fun k ↦
      if k = M - 1 then transConjPerm h_star β
      else if r = 2 then
        if k = 0 then β
        else if k = 1 then g₁
        else if k = 2 then β
        else if k = 3 then β⁻¹
        else if k = 4 then g₁⁻¹
        else if k = 5 then β⁻¹
        else if Even k then β else β⁻¹
      else
        if k = 1 then g₁
        else if k = 2 then g₁⁻¹
        else β ^ (expSeqCaseA2 r k)
    let γ : Q → Equiv.Perm H := fun q ↦
      if hq : q = 0 then β
      else σ (Nat.find (hsurj₂ q hq))
    have hγ_orb : ∀ k < M, γ ((α ^ k) q₂) = σ k := by
      intro k hk
      have hne0 : (α ^ k) q₂ ≠ 0 := by
        induction k with
        | zero => exact hq₂0
        | succ n ih =>
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact hα.apply_ne_zero (ih (by omega))
      simp only [γ, hne0, ↓reduceDIte]
      congr 1
      exact hinj₂ _ k (Nat.find_spec (hsurj₂ _ hne0)).1 hk (Nat.find_spec (hsurj₂ _ hne0)).2
    have hchain_eq : ∀ k ≤ M, fiberProdChain α γ q₂ k = indexChain σ k := by
      intro k hk
      induction k with
      | zero => rfl
      | succ n ih =>
        rw [fiberProdChain_succ, indexChain, ih (by omega), hγ_orb n (by omega)]
    have hM1_one : indexChain σ (M - 1) = 1 := by
      by_cases hr2 : r = 2
      · let σ₂ : ℕ → Equiv.Perm H := fun k ↦
          if k = 0 then β
          else if k = 1 then g₁
          else if k = 2 then β
          else if k = 3 then β⁻¹
          else if k = 4 then g₁⁻¹
          else if k = 5 then β⁻¹
          else if Even k then β else β⁻¹
        have hcongr : indexChain σ (M - 1) = indexChain σ₂ (M - 1) :=
          indexChain_congr fun k hk ↦ by
            have hkM : k ≠ M - 1 := by omega
            simp [σ, σ₂, hkM, hr2]
        rw [hcongr]
        have h6 : indexChain σ₂ 6 = 1 := by
          simp [indexChain, σ₂]
        rcases hModd with ⟨u, hu⟩
        have hM_split : M - 1 = 6 + 2 * (u - 3) := by omega
        rw [hM_split]
        exact indexChain_alt_even β σ₂ ⟨3, rfl⟩ h6 (u - 3) fun k hlo _ ↦ by
          have hk0 : k ≠ 0 := by omega
          have hk1 : k ≠ 1 := by omega
          have hk2 : k ≠ 2 := by omega
          have hk3 : k ≠ 3 := by omega
          have hk4 : k ≠ 4 := by omega
          have hk5 : k ≠ 5 := by omega
          simp [σ₂, hk0, hk1, hk2, hk3, hk4, hk5]
      · have hr3 : 3 ≤ r := by omega
        let σ₃ : ℕ → Equiv.Perm H := fun k ↦
          if k = 1 then g₁
          else if k = 2 then g₁⁻¹
          else β ^ (expSeqCaseA2 r k)
        have hcongr : indexChain σ (M - 1) = indexChain σ₃ (M - 1) :=
          indexChain_congr fun k hk ↦ by
            have hkM : k ≠ M - 1 := by omega
            simp [σ, σ₃, hkM, hr2]
        rw [hcongr]
        exact indexChain_caseA2 β g₁ hM7 hModd hr3 hr_le
    refine ⟨q₂, h_star, 0, γ, hq₂0, by omega, by simp [γ], ?_, ?_, ?_, ?_, ?_, rfl⟩
    · have h0 : (α ^ 0) q₂ = q₂ := rfl
      rw [← h0, hγ_orb 0 (by omega)]
      have h0M : (0 : ℕ) ≠ M - 1 := by omega
      by_cases hr2 : r = 2
      · simp [σ, h0M, hr2]
      · simp [σ, h0M, hr2, expSeqCaseA2]
    · change γ q₁ = g₁
      have h1 : (α ^ 1) q₂ = q₁ := pow_one α ▸ rfl
      rw [← h1, hγ_orb 1 (by omega)]
      have h1M : (1 : ℕ) ≠ M - 1 := by omega
      by_cases hr2 : r = 2
      · simp [σ, h1M, hr2]
      · simp [σ, h1M, hr2]
    · change γ q₃ = β
      rw [← hr_eq, hγ_orb r (by omega)]
      have hrM' : r ≠ M - 1 := by omega
      by_cases hr2 : r = 2
      · subst hr2
        simp [σ, hrM']
      · have hr_ne1' : r ≠ 1 := by omega
        simp only [σ, hrM', hr2, hr_ne1', ↓reduceIte]
        have hexp : expSeqCaseA2 r r = 1 := by
          simp only [expSeqCaseA2]
          have hr0' : r ≠ 0 := by omega
          have hr1' : r ≠ 1 := by omega
          have hr2' : r ≠ 2 := by omega
          by_cases hr5 : r ≤ 5
          · simp [hr0', hr1', hr2', hr5]
          · have hr3' : r ≠ 3 := by omega
            have hr4' : r ≠ 4 := by omega
            simp [hr0', hr1', hr2', hr5, hr3', hr4']
        rw [hexp, zpow_one]
    · intro q
      by_cases hq : q = 0
      · have hγq : γ q = β := by simp [γ, hq]
        rw [hγq]
        exact hβ
      · simp only [γ, hq, ↓reduceDIte]
        set k := Nat.find (hsurj₂ q hq)
        have hortho_one : IsAddOrtho (β ^ (1 : ℤ)) := by simpa using hβ
        have hortho_neg_one : IsAddOrtho (β ^ (-1 : ℤ)) := by simpa using hβ.inv
        simp only [σ]
        by_cases hkM : k = M - 1
        · simp only [hkM, ↓reduceIte]
          exact hβ.transConj h_star
        · simp only [hkM, ↓reduceIte]
          by_cases hr2 : r = 2
          · simp only [hr2, ↓reduceIte]
            split_ifs
            · exact hβ
            · exact hg₁
            · exact hβ
            · exact hβ.inv
            · exact hg₁.inv
            · exact hβ.inv
            · exact hβ
            · exact hβ.inv
          · simp only [hr2, ↓reduceIte]
            by_cases hk1 : k = 1
            · simp only [hk1, ↓reduceIte]
              exact hg₁
            · simp only [hk1, ↓reduceIte]
              by_cases hk2 : k = 2
              · simp only [hk2, ↓reduceIte]
                exact hg₁.inv
              · simp only [hk2, ↓reduceIte, expSeqCaseA2, hk1, or_self]
                split_ifs
                · exact hortho_one
                · exact hortho_one
                · exact hortho_neg_one
                · exact hortho_one
                · exact hortho_neg_one
                · exact hortho_neg_one
                · exact hortho_one
                · exact hortho_neg_one
                · exact hortho_one
                · exact hortho_one
                · exact hortho_neg_one
    · change fiberProdChain α γ q₂ M = transConjPerm h_star β
      have hM_pos : M = (M - 1) + 1 := by omega
      conv_lhs => rw [hM_pos]
      rw [fiberProdChain_succ, hchain_eq (M - 1) (by omega), hM1_one, mul_one,
        hγ_orb (M - 1) (by omega)]
      simp [σ]

/-- Three-orbit decomposition of `(Q × H) \ {(0, 0)}` under `bundlePerm α γ` when
`fiberProdChain α γ q_start M = transConjPerm c_tau β`. -/
theorem bundlePerm_three_orbits {Q H : Type*} [AddCommGroup Q] [Fintype Q] [AddCommGroup H]
    [Finite H] {α : Equiv.Perm Q} (hα : IsAddRotationalOrtho α)
    (hcardQ : 8 ≤ Fintype.card Q) {β : Equiv.Perm H} (hβ : IsAddRotationalOrtho β)
    {q_start q₂ q₃ : Q} {c_tau h_star h₃ : H} {m₂ : ℕ} {γ : Q → Equiv.Perm H}
    (hq_start : q_start ≠ 0) (hm₂ : m₂ < Fintype.card Q - 1)
    (hγ0 : γ 0 = β) (hγ_q₂ : γ q₂ = β)
    (hchainM : fiberProdChain α γ q_start (Fintype.card Q - 1) = transConjPerm c_tau β)
    (hm₂_apply : ((bundlePerm α γ) ^ m₂) (q_start, c_tau) = (q₂, h_star))
    (hh_star : h_star ≠ 0) (hq₂_ne0 : q₂ ≠ 0) (hq₃_ne0 : q₃ ≠ 0) :
    let Φ₀ := bundlePerm α γ
    let p₀ : Q × H := (0, h_star)
    let p₁ : Q × H := (α q₂, h_star)
    let p₂ : Q × H := (q₂, h_star)
    let p₃ : Q × H := (q₃, h₃)
    ¬ Φ₀.SameCycle p₀ p₁ ∧
    ¬ Φ₀.SameCycle p₀ p₂ ∧
    ¬ Φ₀.SameCycle p₀ p₃ ∧
    ¬ Φ₀.SameCycle p₁ p₂ ∧
    ∀ x : Q × H, x ≠ (0, 0) → Φ₀.SameCycle p₀ x ∨ Φ₀.SameCycle p₁ x ∨ Φ₀.SameCycle p₂ x := by
  intro Φ₀ p₀ p₁ p₂ p₃
  let M := Fintype.card Q - 1
  have hM_pos : 0 < M := by omega
  obtain ⟨hinj, hsurj, hwrap⟩ :=
    orbit_bijective_of_isAddRotationalOrtho hα (by omega) hq_start
  have hΦ₀_zero_pow : ∀ (k : ℕ) (h : H), (Φ₀ ^ k) (0, h) = (0, (β ^ k) h) := by
    intro k h
    induction k generalizing h with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ih, bundlePerm_apply, hα.1, hγ0,
        pow_succ', Equiv.Perm.mul_apply]
  have hnot_p0 : ∀ (q : Q) (h : H), q ≠ 0 → ¬ Φ₀.SameCycle p₀ (q, h) := by
    intro q h hq hsc
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    rw [hΦ₀_zero_pow] at hk
    exact hq (congrArg Prod.fst hk).symm
  have hq₁_ne0 : α q₂ ≠ 0 := hα.apply_ne_zero hq₂_ne0
  have hlap : ∀ (t : ℕ) (y : H),
      (Φ₀ ^ (t * M)) (q_start, y) = (q_start, ((transConjPerm c_tau β) ^ t) y) := by
    intro t y
    induction t generalizing y with
    | zero => simp
    | succ s ih =>
      have hsplit : (s + 1) * M = M + s * M := by ring
      rw [hsplit, pow_add, Equiv.Perm.mul_apply, ih y, bundlePerm_pow_apply, hwrap, hchainM,
        pow_succ', Equiv.Perm.mul_apply]
  have htau_fix : transConjPerm c_tau β c_tau = c_tau := by
    simp [hβ.1]
  have hlap_fix : ∀ t : ℕ, (Φ₀ ^ (t * M)) (q_start, c_tau) = (q_start, c_tau) := by
    intro t
    rw [hlap]
    induction t with
    | zero => rfl
    | succ s ih =>
      have ih' : (transConjPerm c_tau β ^ s) c_tau = c_tau := congrArg Prod.snd ih
      rw [pow_succ', Equiv.Perm.mul_apply, ih', htau_fix]
  have hmod_orb : ∀ n : ℕ,
      (Φ₀ ^ n) (q_start, c_tau) = (Φ₀ ^ (n % M)) (q_start, c_tau) := by
    intro n
    have hdiv : n = n % M + (n / M) * M := by rw [mul_comm, Nat.mod_add_div]
    conv_lhs => rw [hdiv]
    rw [pow_add, Equiv.Perm.mul_apply, hlap_fix]
  have hp₂_from_start : Φ₀.SameCycle (q_start, c_tau) p₂ :=
    ⟨(m₂ : ℤ), by simpa [Φ₀, p₂] using hm₂_apply⟩
  have h_step_p₂ : (Φ₀ ^ (m₂ + 1)) (q_start, c_tau) = (α q₂, β h_star) := by
    rw [pow_succ', Equiv.Perm.mul_apply, hm₂_apply, bundlePerm_apply, hγ_q₂]
  have hnot_12 : ¬ Φ₀.SameCycle p₁ p₂ := by
    intro hsc12
    have hsc_start_p₁ : Φ₀.SameCycle (q_start, c_tau) p₁ := hp₂_from_start.trans hsc12.symm
    obtain ⟨n, hn⟩ := hsc_start_p₁.exists_nat_pow_eq
    rw [hmod_orb n] at hn
    have hmod_m21 : (Φ₀ ^ ((m₂ + 1) % M)) (q_start, c_tau) = (α q₂, β h_star) := by
      rw [← hmod_orb (m₂ + 1)]
      exact h_step_p₂
    have h_eq_idx : n % M = (m₂ + 1) % M := by
      have hf1 : (α ^ (n % M)) q_start = α q₂ := by
        rw [bundlePerm_pow_apply] at hn
        exact congrArg Prod.fst hn
      have hf2 : (α ^ ((m₂ + 1) % M)) q_start = α q₂ := by
        rw [bundlePerm_pow_apply] at hmod_m21
        exact congrArg Prod.fst hmod_m21
      exact hinj (n % M) ((m₂ + 1) % M) (Nat.mod_lt n hM_pos) (Nat.mod_lt _ hM_pos)
        (hf1.trans hf2.symm)
    rw [h_eq_idx] at hn
    have heq_pair : (α q₂, β h_star) = p₁ := hmod_m21.symm.trans hn
    exact hβ.apply_ne_self hh_star (congrArg Prod.snd heq_pair)
  refine ⟨hnot_p0 _ _ hq₁_ne0, hnot_p0 _ _ hq₂_ne0, hnot_p0 _ _ hq₃_ne0, hnot_12, ?_⟩
  have horb_to_start : ∀ (q : Q) (h : H), q ≠ 0 →
      ∃ y : H, Φ₀.SameCycle (q_start, y) (q, h) := by
    intro q h hq
    obtain ⟨k, _, hk⟩ := hsurj q hq
    refine ⟨(fiberProdChain α γ q_start k)⁻¹ h, (k : ℤ), ?_⟩
    rw [zpow_natCast, bundlePerm_pow_apply, hk, Equiv.Perm.inv_def,
      (fiberProdChain α γ q_start k).apply_symm_apply]
  obtain ⟨y₁, hy₁_sc⟩ := horb_to_start (α q₂) h_star hq₁_ne0
  have hy₁_ne : y₁ ≠ c_tau := by
    intro heq_y
    subst heq_y
    exact hnot_12 (hy₁_sc.symm.trans hp₂_from_start)
  intro x hx
  rcases x with ⟨q, h⟩
  by_cases hq0 : q = 0
  · subst hq0
    have hh0 : h ≠ 0 := fun hh ↦ hx (Prod.ext rfl hh)
    obtain ⟨k, hk⟩ := hβ.2.2 h_star h hh_star hh0
    exact Or.inl ⟨(k : ℤ), by rw [zpow_natCast, hΦ₀_zero_pow, hk]⟩
  · obtain ⟨y, hy_sc⟩ := horb_to_start q h hq0
    by_cases hy_eq : y = c_tau
    · subst hy_eq
      exact Or.inr (Or.inr (hp₂_from_start.symm.trans hy_sc))
    · have hd₁ : y₁ - c_tau ≠ 0 := sub_ne_zero.mpr hy₁_ne
      have hdy : y - c_tau ≠ 0 := sub_ne_zero.mpr hy_eq
      obtain ⟨t, ht⟩ := hβ.2.2 (y₁ - c_tau) (y - c_tau) hd₁ hdy
      have h_t : (Φ₀ ^ (t * M)) (q_start, y₁) = (q_start, y) := by
        rw [hlap, transConjPerm_pow_apply, ht, sub_add_cancel]
      have hsc_y1_y : Φ₀.SameCycle (q_start, y₁) (q_start, y) :=
        ⟨((t * M : ℕ) : ℤ), by exact_mod_cast h_t⟩
      exact Or.inr (Or.inl (hy₁_sc.symm.trans (hsc_y1_y.trans hy_sc)))

end BundleFramework

section DirectProductSplice

/-- **Direct-Product Even Four-Point Splice**: if `Q` (`8 ≤ Fintype.card Q`,
`Even (Fintype.card Q)`) admits `α` with `IsAddRotationalOrtho α ∧ HasEvenFourSplice α`, and `H` is
any finite nontrivial additively R-sequenceable commutative group, then `Q × H` admits `Φ` with
`IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ`. -/
theorem exists_evenFourSplice_prod {Q H : Type*} [AddCommGroup Q] [Fintype Q]
    [AddCommGroup H] [Finite H] [Nontrivial H]
    (hcardQ : 8 ≤ Fintype.card Q) (hevenQ : Even (Fintype.card Q))
    {α : Equiv.Perm Q} (hα : IsAddRotationalOrtho α) (hsp : HasEvenFourSplice α)
    (hH : IsAddRSequenceable H) :
    ∃ Φ : Equiv.Perm (Q × H), IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  classical
  obtain ⟨β, hβ⟩ := IsAddRSequenceable.exists_isAddRotationalOrtho hH
  obtain ⟨h_star, hh_star⟩ := exists_ne (0 : H)
  obtain ⟨q₂, hq₂0, hq₁0, hq₃0, hq₃1, heq_sp⟩ := hsp
  let q₁ := α q₂
  let q₃ := q₂ - q₁
  have hq₃2 : q₃ ≠ q₂ := fun h ↦ hq₁0 (sub_eq_self.mp h)
  obtain ⟨q_start, c_tau, m₂, γ, hq_start, hm₂, hγ0, hγ_q₂, hγ_q₁, hγ_q₃, hγ_ortho,
      hchainM, hm₂_apply⟩ :=
    exists_cancelling_fiber_map hα hcardQ hevenQ hq₂0 hq₁0 hq₃0 hq₃1 hβ.2.1 hβ.2.1 h_star
  let Φ₀ := bundlePerm α γ
  have hΦ₀_ortho : IsAddOrtho Φ₀ := isAddOrtho_bundlePerm hα.2.1 hγ_ortho
  let p₀ : Q × H := (0, h_star)
  let p₁ : Q × H := (q₁, h_star)
  let p₂ : Q × H := (q₂, h_star)
  let p₃ : Q × H := (q₃, h_star)
  let Φ : Equiv.Perm (Q × H) := Φ₀ * doubleSwapPerm p₀ p₁ p₂ p₃
  have hp0_ne0 : p₀ ≠ (0, 0) := fun h ↦ hh_star (congrArg Prod.snd h)
  have hp3_ne0 : p₃ ≠ (0, 0) := fun h ↦ hq₃0 (congrArg Prod.fst h)
  have hp01 : p₀ ≠ p₁ := fun h ↦ hq₁0 (congrArg Prod.fst h).symm
  have hp02 : p₀ ≠ p₂ := fun h ↦ hq₂0 (congrArg Prod.fst h).symm
  have hp31 : p₃ ≠ p₁ := fun h ↦ hq₃1 (congrArg Prod.fst h)
  have hp32 : p₃ ≠ p₂ := fun h ↦ hq₃2 (congrArg Prod.fst h)
  have hΦ_00 : Φ (0, 0) = (0, 0) := by
    have hn0 : (0, 0) ≠ p₀ := hp0_ne0.symm
    have hn1 : (0, 0) ≠ p₁ := fun h ↦ hq₁0 (congrArg Prod.fst h).symm
    have hn2 : (0, 0) ≠ p₂ := fun h ↦ hq₂0 (congrArg Prod.fst h).symm
    have hn3 : (0, 0) ≠ p₃ := hp3_ne0.symm
    simp [Φ, Φ₀, doubleSwapPerm_apply_outside hn0 hn1 hn2 hn3, hα.1, hγ0, hβ.1]
  have hΦ_p0 : Φ p₀ = Φ₀ p₃ := by simp [Φ, doubleSwapPerm_apply_zero hp01 hp02]
  have hΦ_p3 : Φ p₃ = Φ₀ p₀ := by simp [Φ, doubleSwapPerm_apply_three hp31 hp32]
  have hΦ_p1 : Φ p₁ = Φ₀ p₂ := by
    simp [Φ, doubleSwapPerm_apply_one hp02.symm hp32.symm]
  have hΦ_p2 : Φ p₂ = Φ₀ p₁ := by
    simp [Φ, doubleSwapPerm_apply_two hp01.symm hp31.symm]
  let P_tup : Fin 4 → Q × H := ![p₀, p₁, p₂, p₃]
  let π_4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hΦ_ortho : IsAddOrtho Φ := by
    refine isAddOrtho_of_four_perm hΦ₀_ortho P_tup ?_ π_4 ?_
    · intro x hx
      have hx0 : x ≠ p₀ := by simpa [P_tup] using hx 0
      have hx1 : x ≠ p₁ := by simpa [P_tup] using hx 1
      have hx2 : x ≠ p₂ := by simpa [P_tup] using hx 2
      have hx3 : x ≠ p₃ := by simpa [P_tup] using hx 3
      simp [Φ, doubleSwapPerm_apply_outside hx0 hx1 hx2 hx3]
    · intro i
      fin_cases i
      · change Φ (P_tup 0) - P_tup 0 = Φ₀ (P_tup (π_4 0)) - P_tup (π_4 0)
        have hπ : π_4 0 = 1 := by decide
        rw [hπ]
        change Φ p₀ - p₀ = Φ₀ p₁ - p₁
        rw [hΦ_p0]
        ext
        · simp only [Prod.fst_sub, Φ₀, bundlePerm_apply, p₀, p₁, p₃, q₁, q₃, sub_zero]
          exact heq_sp
        · simp only [Prod.snd_sub, Φ₀, bundlePerm_apply, p₀, p₁, p₃]
          rw [hγ_q₃, hγ_q₁]
      · change Φ (P_tup 1) - P_tup 1 = Φ₀ (P_tup (π_4 1)) - P_tup (π_4 1)
        have hπ : π_4 1 = 0 := by decide
        rw [hπ]
        change Φ p₁ - p₁ = Φ₀ p₀ - p₀
        rw [hΦ_p1]
        ext
        · simp only [Prod.fst_sub, Φ₀, bundlePerm_apply, p₀, p₁, p₂, q₁, hα.1, sub_self]
        · simp only [Prod.snd_sub, Φ₀, bundlePerm_apply, p₀, p₁, p₂]
          rw [hγ_q₂, hγ0]
      · change Φ (P_tup 2) - P_tup 2 = Φ₀ (P_tup (π_4 2)) - P_tup (π_4 2)
        have hπ : π_4 2 = 3 := by decide
        rw [hπ]
        change Φ p₂ - p₂ = Φ₀ p₃ - p₃
        rw [hΦ_p2]
        ext
        · simp only [Prod.fst_sub, Φ₀, bundlePerm_apply, p₁, p₂, p₃, q₁, q₃, heq_sp]
          abel
        · simp only [Prod.snd_sub, Φ₀, bundlePerm_apply, p₁, p₂, p₃]
          rw [hγ_q₁, hγ_q₃]
      · change Φ (P_tup 3) - P_tup 3 = Φ₀ (P_tup (π_4 3)) - P_tup (π_4 3)
        have hπ : π_4 3 = 2 := by decide
        rw [hπ]
        change Φ p₃ - p₃ = Φ₀ p₂ - p₂
        rw [hΦ_p3]
        ext
        · simp only [Prod.fst_sub, Φ₀, bundlePerm_apply, p₀, p₂, p₃, q₁, q₃, hα.1]
          abel
        · simp only [Prod.snd_sub, Φ₀, bundlePerm_apply, p₀, p₂, p₃]
          rw [hγ0, hγ_q₂]
  obtain ⟨h01, h02, h03, h12, hcover⟩ :=
    bundlePerm_three_orbits hα hcardQ hβ hq_start hm₂ hγ0 hγ_q₂ hchainM hm₂_apply hh_star hq₂0
      hq₃0 (h₃ := h_star)
  have hcyc : ∀ x y : Q × H, x ≠ 0 → y ≠ 0 → ∃ k : ℕ, (Φ ^ k) x = y :=
    pow_eq_of_doubleSwap_three_orbits hp3_ne0 h01 h02 h03 h12 hp31 hp32 hcover
  have hΦ_rot : IsAddRotationalOrtho Φ := ⟨hΦ_00, hΦ_ortho, hcyc⟩
  have h_untouched_zero : ∀ q : Q, γ q = β → Φ (q, 0) = (α q, 0) := by
    intro q hγq
    have hn0 : (q, (0 : H)) ≠ p₀ := fun h ↦ hh_star (congrArg Prod.snd h).symm
    have hn1 : (q, (0 : H)) ≠ p₁ := fun h ↦ hh_star (congrArg Prod.snd h).symm
    have hn2 : (q, (0 : H)) ≠ p₂ := fun h ↦ hh_star (congrArg Prod.snd h).symm
    have hn3 : (q, (0 : H)) ≠ p₃ := fun h ↦ hh_star (congrArg Prod.snd h).symm
    simp [Φ, Φ₀, doubleSwapPerm_apply_outside hn0 hn1 hn2 hn3, hγq, hβ.1]
  have hΦ_q₂0 : Φ (q₂, 0) = (q₁, 0) := h_untouched_zero q₂ hγ_q₂
  have hΦ_q₁0 : Φ (q₁, 0) = (α q₁, 0) := h_untouched_zero q₁ hγ_q₁
  have hΦ_q₃0 : Φ (q₃, 0) = (α q₃, 0) := h_untouched_zero q₃ hγ_q₃
  have hsp_out : HasEvenFourSplice Φ := by
    refine ⟨(q₂, 0), ?_, ?_, ?_, ?_, ?_⟩
    · exact fun h ↦ hq₂0 (congrArg Prod.fst h)
    · rw [hΦ_q₂0]
      exact fun h ↦ hq₁0 (congrArg Prod.fst h)
    · rw [hΦ_q₂0]
      exact fun h ↦ hq₃0 (congrArg Prod.fst h)
    · rw [hΦ_q₂0]
      exact fun h ↦ hq₃1 (congrArg Prod.fst h)
    · have hsub_q : (q₂, (0 : H)) - Φ (q₂, 0) = (q₃, 0) := by
        rw [hΦ_q₂0]
        ext
        · rfl
        · simp
      rw [hsub_q, hΦ_q₃0, hΦ_q₂0, hΦ_q₁0]
      ext
      · exact heq_sp
      · simp
  exact ⟨Φ, hΦ_rot, hsp_out⟩

end DirectProductSplice

section KleinExtensionSplice

/-- Linear rotational orthomorphism `(u, v) ↦ (v, u + v)` of `ZMod 2 × ZMod 2`. -/
@[expose]
def kleinRotPerm : Equiv.Perm (ZMod 2 × ZMod 2) where
  toFun p := (p.2, p.1 + p.2)
  invFun p := (p.2 - p.1, p.1)
  left_inv p := by
    rcases p with ⟨u, v⟩
    ext
    · dsimp only
      abel
    · rfl
  right_inv p := by
    rcases p with ⟨u, v⟩
    ext
    · rfl
    · dsimp only
      abel

@[simp]
theorem kleinRotPerm_apply (p : ZMod 2 × ZMod 2) :
    kleinRotPerm p = (p.2, p.1 + p.2) :=
  rfl

private theorem klein_add_self (x : ZMod 2 × ZMod 2) : x + x = 0 := by
  decide +revert

private theorem kleinRotPerm_add (x y : ZMod 2 × ZMod 2) :
    kleinRotPerm (x + y) = kleinRotPerm x + kleinRotPerm y := by
  decide +revert

private theorem kleinRotPerm_isAddRotationalOrtho : IsAddRotationalOrtho kleinRotPerm := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [isAddOrtho_iff_injective]
    decide
  · intro x y hx hy
    have hpow : ∀ a b : ZMod 2 × ZMod 2, a ≠ 0 → b ≠ 0 →
        a = b ∨ kleinRotPerm a = b ∨ kleinRotPerm (kleinRotPerm a) = b := by
      decide
    rcases hpow x y hx hy with h0 | h1 | h2
    · exact ⟨0, h0⟩
    · exact ⟨1, by simpa using h1⟩
    · refine ⟨2, ?_⟩
      rw [pow_succ', pow_one, Equiv.Perm.mul_apply]
      exact h2

/-- **Klein-Four Central Extension Even Four-Point Splice**: if `S` has an injective additive
homomorphism `ι : ZMod 2 × ZMod 2 →+ S`, a projection `π : S →+ Q`, and a zero-preserving section
`sec : Q → S` (`π (sec q) = q`, `π (ι v) = 0`, `∀ x : S, ∃ v, x = sec (π x) + ι v`), where `Q`
(`8 ≤ Fintype.card Q`, `Even (Fintype.card Q)`) admits `α` with
`IsAddRotationalOrtho α ∧ HasEvenFourSplice α`, then `S` admits `Φ` with
`IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ`. -/
theorem exists_evenFourSplice_of_klein_ext {Q S : Type*} [AddCommGroup Q] [Fintype Q]
    [AddCommGroup S] [Finite S]
    (hcardQ : 8 ≤ Fintype.card Q) (hevenQ : Even (Fintype.card Q))
    {α : Equiv.Perm Q} (hα : IsAddRotationalOrtho α) (hsp : HasEvenFourSplice α)
    (ι : ZMod 2 × ZMod 2 →+ S) (hι_inj : Function.Injective ι)
    (π : S →+ Q) (sec : Q → S)
    (hsec0 : sec 0 = 0)
    (hπ_sec : ∀ q : Q, π (sec q) = q)
    (hπ_ι : ∀ v : ZMod 2 × ZMod 2, π (ι v) = 0)
    (hdecomp : ∀ x : S, ∃ v : ZMod 2 × ZMod 2, x = sec (π x) + ι v) :
    ∃ Φ : Equiv.Perm S, IsAddRotationalOrtho Φ ∧ HasEvenFourSplice Φ := by
  classical
  have hker : ∀ x : S, π x = 0 → ∃ v : ZMod 2 × ZMod 2, x = ι v := by
    intro x hx0
    obtain ⟨v, hv⟩ := hdecomp x
    rw [hx0, hsec0, zero_add] at hv
    exact ⟨v, hv⟩
  have hι_neg : ∀ v : ZMod 2 × ZMod 2, -ι v = ι v := by
    intro v
    have h2 : ι v + ι v = 0 := by rw [← map_add, klein_add_self, map_zero]
    exact neg_eq_iff_add_eq_zero.mpr h2
  let eDecomp : Q × (ZMod 2 × ZMod 2) ≃ S :=
    { toFun := fun p ↦ sec p.1 + ι p.2
      invFun := fun x ↦ (π x, Classical.choose (hdecomp x))
      left_inv := fun ⟨q, v⟩ ↦ by
        have hπ_eq : π (sec q + ι v) = q := by
          rw [map_add, hπ_sec, hπ_ι, add_zero]
        have hv_spec := Classical.choose_spec (hdecomp (sec q + ι v))
        have hv_spec' : sec q + ι v =
            sec q + ι (Classical.choose (hdecomp (sec q + ι v))) :=
          hv_spec.trans (congrArg (· + ι (Classical.choose (hdecomp (sec q + ι v))))
            (congrArg sec hπ_eq))
        have hv_eq : Classical.choose (hdecomp (sec q + ι v)) = v :=
          hι_inj (add_left_cancel hv_spec'.symm)
        exact Prod.ext hπ_eq hv_eq
      right_inv := fun x ↦ (Classical.choose_spec (hdecomp x)).symm }
  have heDecomp_00 : eDecomp (0, 0) = 0 := by
    change sec 0 + ι 0 = 0
    rw [hsec0, map_zero, add_zero]
  obtain ⟨q₂, hq₂0, hq₁0, hq₃0, hq₃1, heq_sp⟩ := hsp
  let q₁ := α q₂
  let q₃ := q₂ - q₁
  let a₁ := α q₁
  let a₃ := α q₃
  have hq₃2 : q₃ ≠ q₂ := fun h ↦ hq₁0 (sub_eq_self.mp h)
  have hπ_K₁ : π (sec a₃ - (sec a₁ - sec q₁)) = 0 := by
    simp only [map_sub, hπ_sec, a₃, a₁, q₃, q₁]
    rw [heq_sp, sub_self]
  have hπ_K₂ : π (-sec q₃ - (sec q₁ - sec q₂)) = 0 := by
    simp only [map_sub, map_neg, hπ_sec, q₃]
    abel
  obtain ⟨K₁, hK₁⟩ := hker _ hπ_K₁
  obtain ⟨K₂, hK₂⟩ := hker _ hπ_K₂
  have hK₃ : (sec a₁ - sec q₂) - (sec a₃ - sec q₃) = ι (K₁ + K₂) := by
    have hsum0 : (sec a₃ - (sec a₁ - sec q₁)) + (-sec q₃ - (sec q₁ - sec q₂)) +
        ((sec a₁ - sec q₂) - (sec a₃ - sec q₃)) = 0 := by abel
    rw [hK₁, hK₂, ← map_add] at hsum0
    have heq_neg : (sec a₁ - sec q₂) - (sec a₃ - sec q₃) = -ι (K₁ + K₂) :=
      eq_neg_of_add_eq_zero_right hsum0
    rwa [hι_neg] at heq_neg
  let h_star : ZMod 2 × ZMod 2 := if K₂ = (1, 0) then (0, 1) else (1, 0)
  have hh_star : h_star ≠ 0 := by
    simp only [h_star]
    split_ifs
    · decide
    · decide
  have hh_star_ne_K₂ : h_star ≠ K₂ := by
    simp only [h_star]
    split_ifs with h
    · rw [h]
      decide
    · exact Ne.symm h
  let h₃ := h_star + K₂
  have hh₃_ne0 : h₃ ≠ 0 := by
    intro h0
    change h_star + K₂ = 0 at h0
    have heq : h_star = K₂ := by
      have h1 : h_star + (K₂ + K₂) = h_star := by rw [klein_add_self, add_zero]
      rw [← add_assoc, h0, zero_add] at h1
      exact h1.symm
    exact hh_star_ne_K₂ heq
  let β := kleinRotPerm
  have hβ : IsAddRotationalOrtho β := kleinRotPerm_isAddRotationalOrtho
  let b₁ := K₁ + β K₂
  let g₁ := addConstPerm b₁ β
  have hg₁ : IsAddOrtho g₁ := hβ.2.1.addConst b₁
  obtain ⟨q_start, c_tau, m₂, γ, hq_start, hm₂, hγ0, hγ_q₂, hγ_q₁, hγ_q₃, hγ_ortho,
      hchainM, hm₂_apply⟩ :=
    exists_cancelling_fiber_map hα hcardQ hevenQ hq₂0 hq₁0 hq₃0 hq₃1 hβ.2.1 hg₁ h_star
  let Φ₀_prod := bundlePerm α γ
  let p₀_prod : Q × (ZMod 2 × ZMod 2) := (0, h_star)
  let p₁_prod : Q × (ZMod 2 × ZMod 2) := (q₁, h_star)
  let p₂_prod : Q × (ZMod 2 × ZMod 2) := (q₂, h_star)
  let p₃_prod : Q × (ZMod 2 × ZMod 2) := (q₃, h₃)
  let Φ_prod := Φ₀_prod * doubleSwapPerm p₀_prod p₁_prod p₂_prod p₃_prod
  have hp0_ne0 : p₀_prod ≠ (0, 0) := fun h ↦ hh_star (congrArg Prod.snd h)
  have hp3_ne0 : p₃_prod ≠ (0, 0) := fun h ↦ hq₃0 (congrArg Prod.fst h)
  have hp01 : p₀_prod ≠ p₁_prod := fun h ↦ hq₁0 (congrArg Prod.fst h).symm
  have hp02 : p₀_prod ≠ p₂_prod := fun h ↦ hq₂0 (congrArg Prod.fst h).symm
  have hp31 : p₃_prod ≠ p₁_prod := fun h ↦ hq₃1 (congrArg Prod.fst h)
  have hp32 : p₃_prod ≠ p₂_prod := fun h ↦ hq₃2 (congrArg Prod.fst h)
  have hΦ_prod_00 : Φ_prod (0, 0) = (0, 0) := by
    have hn0 : (0, (0 : ZMod 2 × ZMod 2)) ≠ p₀_prod := hp0_ne0.symm
    have hn1 : (0, (0 : ZMod 2 × ZMod 2)) ≠ p₁_prod := fun h ↦ hq₁0 (congrArg Prod.fst h).symm
    have hn2 : (0, (0 : ZMod 2 × ZMod 2)) ≠ p₂_prod := fun h ↦ hq₂0 (congrArg Prod.fst h).symm
    have hn3 : (0, (0 : ZMod 2 × ZMod 2)) ≠ p₃_prod := hp3_ne0.symm
    have hβ0 : β 0 = 0 := rfl
    simp [Φ_prod, Φ₀_prod, doubleSwapPerm_apply_outside hn0 hn1 hn2 hn3,
      hα.1, hγ0, hβ0]
  obtain ⟨h01, h02, h03, h12, hcover⟩ :=
    bundlePerm_three_orbits hα hcardQ hβ hq_start hm₂ hγ0 hγ_q₂ hchainM hm₂_apply
      hh_star hq₂0 hq₃0 (h₃ := h₃)
  have hcyc_prod : ∀ x y : Q × (ZMod 2 × ZMod 2), x ≠ (0, 0) → y ≠ (0, 0) →
      ∃ k : ℕ, (Φ_prod ^ k) x = y :=
    pow_eq_of_doubleSwap_three_orbits hp3_ne0 h01 h02 h03 h12 hp31 hp32 hcover
  let Φ₀_S : Equiv.Perm S := eDecomp.permCongr Φ₀_prod
  let Φ_S : Equiv.Perm S := eDecomp.permCongr Φ_prod
  have hΦ₀_S_apply : ∀ (q : Q) (v : ZMod 2 × ZMod 2),
      Φ₀_S (sec q + ι v) = sec (α q) + ι (γ q v) := by
    intro q v
    change eDecomp (Φ₀_prod (eDecomp.symm (eDecomp (q, v)))) = _
    rw [eDecomp.symm_apply_apply]
    rfl
  have hΦ₀_S_ortho : IsAddOrtho Φ₀_S := by
    rw [isAddOrtho_iff_surjective]
    intro d
    obtain ⟨q, hq⟩ := hα.2.1.2 (π d)
    dsimp only at hq
    have hπ_rem : π (d - (sec (α q) - sec q)) = 0 := by
      rw [map_sub, map_sub, hπ_sec, hπ_sec, hq, sub_self]
    obtain ⟨w, hw⟩ := hker _ hπ_rem
    obtain ⟨v, hv⟩ := (hγ_ortho q).2 w
    dsimp only at hv
    refine ⟨sec q + ι v, ?_⟩
    dsimp only
    rw [hΦ₀_S_apply]
    have hsub : (sec (α q) + ι (γ q v)) - (sec q + ι v) =
        (sec (α q) - sec q) + ι (γ q v - v) := by
      rw [map_sub]
      abel
    rw [hsub, hv, ← hw]
    abel
  let P₀ := eDecomp p₀_prod
  let P₁ := eDecomp p₁_prod
  let P₂ := eDecomp p₂_prod
  let P₃ := eDecomp p₃_prod
  have hΦ_S_outside : ∀ p : Q × (ZMod 2 × ZMod 2),
      p ≠ p₀_prod → p ≠ p₁_prod → p ≠ p₂_prod → p ≠ p₃_prod →
      Φ_S (eDecomp p) = Φ₀_S (eDecomp p) := by
    intro p hn0 hn1 hn2 hn3
    change eDecomp (Φ_prod (eDecomp.symm (eDecomp p))) =
      eDecomp (Φ₀_prod (eDecomp.symm (eDecomp p)))
    rw [eDecomp.symm_apply_apply]
    simp [Φ_prod, doubleSwapPerm_apply_outside hn0 hn1 hn2 hn3]
  have hΦ_S_P0 : Φ_S P₀ = Φ₀_S P₃ := by
    change eDecomp (Φ_prod (eDecomp.symm (eDecomp p₀_prod))) =
      eDecomp (Φ₀_prod (eDecomp.symm (eDecomp p₃_prod)))
    rw [eDecomp.symm_apply_apply, eDecomp.symm_apply_apply]
    simp [Φ_prod, doubleSwapPerm_apply_zero hp01 hp02]
  have hΦ_S_P3 : Φ_S P₃ = Φ₀_S P₀ := by
    change eDecomp (Φ_prod (eDecomp.symm (eDecomp p₃_prod))) =
      eDecomp (Φ₀_prod (eDecomp.symm (eDecomp p₀_prod)))
    rw [eDecomp.symm_apply_apply, eDecomp.symm_apply_apply]
    simp [Φ_prod, doubleSwapPerm_apply_three hp31 hp32]
  have hΦ_S_P1 : Φ_S P₁ = Φ₀_S P₂ := by
    change eDecomp (Φ_prod (eDecomp.symm (eDecomp p₁_prod))) =
      eDecomp (Φ₀_prod (eDecomp.symm (eDecomp p₂_prod)))
    rw [eDecomp.symm_apply_apply, eDecomp.symm_apply_apply]
    simp [Φ_prod, doubleSwapPerm_apply_one hp02.symm hp32.symm]
  have hΦ_S_P2 : Φ_S P₂ = Φ₀_S P₁ := by
    change eDecomp (Φ_prod (eDecomp.symm (eDecomp p₂_prod))) =
      eDecomp (Φ₀_prod (eDecomp.symm (eDecomp p₁_prod)))
    rw [eDecomp.symm_apply_apply, eDecomp.symm_apply_apply]
    simp [Φ_prod, doubleSwapPerm_apply_two hp01.symm hp31.symm]
  let P_tup : Fin 4 → S := ![P₀, P₁, P₂, P₃]
  let π_4 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
  have hΦ_S_ortho : IsAddOrtho Φ_S := by
    refine isAddOrtho_of_four_perm hΦ₀_S_ortho P_tup ?_ π_4 ?_
    · intro x hx
      let p := eDecomp.symm x
      have hxp : x = eDecomp p := (eDecomp.apply_symm_apply x).symm
      rw [hxp]
      exact hΦ_S_outside p
        (fun h ↦ hx 0 (by simpa [P_tup, P₀] using hxp.trans (congrArg eDecomp h)))
        (fun h ↦ hx 1 (by simpa [P_tup, P₁] using hxp.trans (congrArg eDecomp h)))
        (fun h ↦ hx 2 (by simpa [P_tup, P₂] using hxp.trans (congrArg eDecomp h)))
        (fun h ↦ hx 3 (by simpa [P_tup, P₃] using hxp.trans (congrArg eDecomp h)))
    · intro i
      fin_cases i
      · change Φ_S (P_tup 0) - P_tup 0 = Φ₀_S (P_tup (π_4 0)) - P_tup (π_4 0)
        have hπ : π_4 0 = 1 := by decide
        rw [hπ]
        change Φ_S P₀ - P₀ = Φ₀_S P₁ - P₁
        rw [hΦ_S_P0]
        change Φ₀_S (sec q₃ + ι h₃) - (sec 0 + ι h_star) =
          Φ₀_S (sec q₁ + ι h_star) - (sec q₁ + ι h_star)
        rw [hΦ₀_S_apply, hΦ₀_S_apply, hsec0, zero_add, hγ_q₃, hγ_q₁, addConstPerm_apply]
        have hβ_h3 : β h₃ = β h_star + β K₂ := kleinRotPerm_add h_star K₂
        have h_sec : sec a₃ = (sec a₁ - sec q₁) + ι K₁ := sub_eq_iff_eq_add'.mp hK₁
        change (sec a₃ + ι (β h₃)) - ι h_star =
          (sec a₁ + ι (β h_star + b₁)) - (sec q₁ + ι h_star)
        rw [h_sec, hβ_h3]
        simp only [b₁, map_add]
        abel
      · change Φ_S (P_tup 1) - P_tup 1 = Φ₀_S (P_tup (π_4 1)) - P_tup (π_4 1)
        have hπ : π_4 1 = 0 := by decide
        rw [hπ]
        change Φ_S P₁ - P₁ = Φ₀_S P₀ - P₀
        rw [hΦ_S_P1]
        change Φ₀_S (sec q₂ + ι h_star) - (sec q₁ + ι h_star) =
          Φ₀_S (sec 0 + ι h_star) - (sec 0 + ι h_star)
        rw [hΦ₀_S_apply, hΦ₀_S_apply, hα.1, hsec0, zero_add, zero_add, hγ_q₂, hγ0]
        change (sec q₁ + ι (β h_star)) - (sec q₁ + ι h_star) = ι (β h_star) - ι h_star
        abel
      · change Φ_S (P_tup 2) - P_tup 2 = Φ₀_S (P_tup (π_4 2)) - P_tup (π_4 2)
        have hπ : π_4 2 = 3 := by decide
        rw [hπ]
        change Φ_S P₂ - P₂ = Φ₀_S P₃ - P₃
        rw [hΦ_S_P2]
        change Φ₀_S (sec q₁ + ι h_star) - (sec q₂ + ι h_star) =
          Φ₀_S (sec q₃ + ι h₃) - (sec q₃ + ι h₃)
        rw [hΦ₀_S_apply, hΦ₀_S_apply, hγ_q₁, hγ_q₃, addConstPerm_apply]
        have hβ_h3 : β h₃ = β h_star + β K₂ := kleinRotPerm_add h_star K₂
        have h_sec : sec a₁ - sec q₂ = (sec a₃ - sec q₃) + ι (K₁ + K₂) := sub_eq_iff_eq_add'.mp hK₃
        change (sec a₁ + ι (β h_star + b₁)) - (sec q₂ + ι h_star) =
          (sec a₃ + ι (β h₃)) - (sec q₃ + ι h₃)
        have hlhs : (sec a₁ + ι (β h_star + b₁)) - (sec q₂ + ι h_star) =
            (sec a₁ - sec q₂) + (ι (β h_star + b₁) - ι h_star) := by abel
        have hrhs : (sec a₃ + ι (β h₃)) - (sec q₃ + ι h₃) =
            (sec a₃ - sec q₃) + (ι (β h₃) - ι h₃) := by abel
        rw [hlhs, hrhs, h_sec, hβ_h3]
        simp only [b₁, h₃, map_add]
        have hnegK : ι K₂ = -ι K₂ := (hι_neg K₂).symm
        have h2K1 : ι K₁ + ι K₁ = 0 := by rw [← map_add, klein_add_self, map_zero]
        calc
          sec a₃ - sec q₃ + (ι K₁ + ι K₂) +
              (ι (β h_star) + (ι K₁ + ι (β K₂)) - ι h_star) =
              sec a₃ - sec q₃ + (ι (β h_star) + ι (β K₂) - ι h_star + ι K₂) +
                (ι K₁ + ι K₁) := by abel
          _ = sec a₃ - sec q₃ + (ι (β h_star) + ι (β K₂) - ι h_star + (-ι K₂)) := by
              rw [h2K1, add_zero]
              conv_lhs => rw [hnegK]
          _ = sec a₃ - sec q₃ + (ι (β h_star) + ι (β K₂) - (ι h_star + ι K₂)) := by abel
      · change Φ_S (P_tup 3) - P_tup 3 = Φ₀_S (P_tup (π_4 3)) - P_tup (π_4 3)
        have hπ : π_4 3 = 2 := by decide
        rw [hπ]
        change Φ_S P₃ - P₃ = Φ₀_S P₂ - P₂
        rw [hΦ_S_P3]
        change Φ₀_S (sec 0 + ι h_star) - (sec q₃ + ι h₃) =
          Φ₀_S (sec q₂ + ι h_star) - (sec q₂ + ι h_star)
        rw [hΦ₀_S_apply, hΦ₀_S_apply, hα.1, hsec0, zero_add, hγ0, hγ_q₂]
        have h_sec : -sec q₃ = (sec q₁ - sec q₂) + ι K₂ := sub_eq_iff_eq_add'.mp hK₂
        change ι (β h_star) - (sec q₃ + ι h₃) =
          (sec q₁ + ι (β h_star)) - (sec q₂ + ι h_star)
        have hlhs : ι (β h_star) - (sec q₃ + ι h₃) =
            (-sec q₃) + (ι (β h_star) - ι h₃) := by abel
        rw [hlhs, h_sec]
        simp only [h₃, map_add]
        calc
          sec q₁ - sec q₂ + ι K₂ + (ι (β h_star) - (ι h_star + ι K₂)) =
              sec q₁ - sec q₂ + ι (β h_star) - ι h_star + (ι K₂ - ι K₂) := by abel
          _ = (sec q₁ + ι (β h_star)) - (sec q₂ + ι h_star) := by abel
  have hΦ_S_0 : Φ_S 0 = 0 := by
    rw [← heDecomp_00]
    change eDecomp (Φ_prod (eDecomp.symm (eDecomp (0, 0)))) = eDecomp (0, 0)
    rw [eDecomp.symm_apply_apply, hΦ_prod_00]
  have hΦ_S_cyc : ∀ x y : S, x ≠ 0 → y ≠ 0 → ∃ k : ℕ, (Φ_S ^ k) x = y := by
    intro x y hx hy
    have hx' : eDecomp.symm x ≠ (0, 0) := fun h0 ↦
      hx (by rw [← eDecomp.apply_symm_apply x, h0, heDecomp_00])
    have hy' : eDecomp.symm y ≠ (0, 0) := fun h0 ↦
      hy (by rw [← eDecomp.apply_symm_apply y, h0, heDecomp_00])
    obtain ⟨k, hk⟩ := hcyc_prod _ _ hx' hy'
    refine ⟨k, ?_⟩
    have hpow : Φ_S ^ k = eDecomp.permCongr (Φ_prod ^ k) :=
      (map_pow (Equiv.permCongrHom eDecomp) Φ_prod k).symm
    rw [hpow, Equiv.permCongr_apply, hk, eDecomp.apply_symm_apply]
  have hΦ_S_rot : IsAddRotationalOrtho Φ_S := ⟨hΦ_S_0, hΦ_S_ortho, hΦ_S_cyc⟩
  -- Verify `HasEvenFourSplice Φ_S` at `X₂ = sec q₂`:
  have h_sec_eq : ∀ q : Q, sec q = eDecomp (q, 0) := fun q ↦ by
    change sec q = sec q + ι 0
    rw [map_zero, add_zero]
  have hΦ_q₂ : Φ_S (sec q₂) = sec q₁ := by
    rw [h_sec_eq q₂]
    have h_out := hΦ_S_outside (q₂, 0)
      (fun h ↦ hh_star (congrArg Prod.snd h).symm)
      (fun h ↦ hh_star (congrArg Prod.snd h).symm)
      (fun h ↦ hh_star (congrArg Prod.snd h).symm)
      (fun h ↦ hh₃_ne0 (congrArg Prod.snd h).symm)
    rw [h_out]
    change Φ₀_S (sec q₂ + ι 0) = sec q₁
    rw [hΦ₀_S_apply, hγ_q₂]
    have hβ0 : β 0 = 0 := rfl
    rw [hβ0, map_zero, add_zero]
  have hΦ_q₁ : Φ_S (sec q₁) = sec a₁ + ι b₁ := by
    rw [h_sec_eq q₁]
    have h_out := hΦ_S_outside (q₁, 0)
      (fun h ↦ hh_star (congrArg Prod.snd h).symm)
      (fun h ↦ hh_star (congrArg Prod.snd h).symm)
      (fun h ↦ hh_star (congrArg Prod.snd h).symm)
      (fun h ↦ hh₃_ne0 (congrArg Prod.snd h).symm)
    rw [h_out]
    change Φ₀_S (sec q₁ + ι 0) = sec a₁ + ι b₁
    rw [hΦ₀_S_apply, hγ_q₁, addConstPerm_apply]
    have hβ0 : β 0 = 0 := rfl
    rw [hβ0, zero_add]
  have hX₃_eq : sec q₂ - sec q₁ = sec q₃ + ι K₂ := by
    have h1 : -sec q₃ - (sec q₁ - sec q₂) = ι K₂ := hK₂
    have h2 : sec q₂ - sec q₁ = sec q₃ + (-sec q₃ - (sec q₁ - sec q₂)) := by abel
    rw [h2, h1]
  have hΦ_X₃ : Φ_S (sec q₃ + ι K₂) = sec a₃ + ι (β K₂) := by
    have heq_d : sec q₃ + ι K₂ = eDecomp (q₃, K₂) := rfl
    rw [heq_d]
    have hK₂_ne_h₃ : K₂ ≠ h₃ := by
      intro h
      have h0 : h_star = 0 := by
        have h1 : K₂ + K₂ = (h_star + K₂) + K₂ := congrArg (· + K₂) h
        rw [klein_add_self, add_assoc, klein_add_self, add_zero] at h1
        exact h1.symm
      exact hh_star h0
    have h_out := hΦ_S_outside (q₃, K₂)
      (fun h ↦ hq₃0 (congrArg Prod.fst h))
      (fun h ↦ hq₃1 (congrArg Prod.fst h))
      (fun h ↦ hq₃2 (congrArg Prod.fst h))
      (fun h ↦ hK₂_ne_h₃ (congrArg Prod.snd h))
    rw [h_out]
    exact hΦ₀_S_apply q₃ K₂ ▸ (by rw [hγ_q₃])
  refine ⟨Φ_S, hΦ_S_rot, sec q₂, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    exact hq₂0 (by rw [← hπ_sec q₂, h0, map_zero])
  · rw [hΦ_q₂]
    intro h0
    have hq₁_eq : q₁ = 0 := by rw [← hπ_sec q₁, h0, map_zero]
    exact hq₁0 hq₁_eq
  · rw [hΦ_q₂, hX₃_eq]
    intro h0
    have hπ0 : π (sec q₃ + ι K₂) = q₃ := by rw [map_add, hπ_sec, hπ_ι, add_zero]
    rw [h0, map_zero] at hπ0
    exact hq₃0 hπ0.symm
  · rw [hΦ_q₂, hX₃_eq]
    intro h1
    have hπ1 : π (sec q₃ + ι K₂) = q₃ := by rw [map_add, hπ_sec, hπ_ι, add_zero]
    rw [h1, hπ_sec] at hπ1
    exact hq₃1 hπ1.symm
  · rw [hΦ_q₂, hX₃_eq, hΦ_X₃, hΦ_q₁]
    have h_sec_a3 : sec a₁ - sec q₁ = sec a₃ - ι K₁ := by
      have h1 := hK₁
      calc
        sec a₁ - sec q₁ = sec a₃ - (sec a₃ - (sec a₁ - sec q₁)) := by abel
        _ = sec a₃ - ι K₁ := by rw [h1]
    have hnegK1 : -ι K₁ = ι K₁ := hι_neg K₁
    have h2K1 : ι K₁ + ι K₁ = 0 := by rw [← map_add, klein_add_self, map_zero]
    simp only [b₁, map_add]
    calc
      sec a₃ + ι (β K₂) = sec a₃ + (ι K₁ + ι K₁) + ι (β K₂) := by rw [h2K1, add_zero]
      _ = (sec a₃ - ι K₁) + ι K₁ + ι (β K₂) := by
          rw [sub_eq_add_neg, hnegK1]
          abel
      _ = (sec a₁ - sec q₁) + ι K₁ + ι (β K₂) := by rw [← h_sec_a3]
      _ = (sec a₁ + (ι K₁ + ι (β K₂))) - sec q₁ := by abel

end KleinExtensionSplice

end PaperLib.FriedlanderGordonMiller
