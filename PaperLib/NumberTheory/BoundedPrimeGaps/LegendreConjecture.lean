module

public import Mathlib.NumberTheory.PrimeCounting

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Legendre's Conjecture

This module defines the canonical open-conjecture predicates `Nat.LegendreConjectureAt` and
`Nat.LegendreConjecture`, together with unconditional base cases, sharpness at `m = 0`, and
an equivalence in terms of Mathlib's prime-counting function `Nat.primeCounting`.

Adrien-Marie Legendre conjectured that for every positive integer `m ≥ 1`, there exists at least
one prime number `p` strictly between `m ^ 2` and `(m + 1) ^ 2`.

## Main declarations

* `Nat.LegendreConjectureAt`: pointwise predicate asserting the existence of a prime `p` with
  `m ^ 2 < p` and `p < (m + 1) ^ 2`.
* `Nat.legendreConjectureAt_def`, `Nat.legendreConjectureAt_iff`: unfolding lemmas for
  `Nat.LegendreConjectureAt`.
* `Nat.LegendreConjecture`: Legendre's conjecture (`∀ m : ℕ, 1 ≤ m → LegendreConjectureAt m`).
* `Nat.legendreConjecture_def`, `Nat.legendreConjecture_iff`, `Nat.LegendreConjecture.at`:
  unfolding and specialization API for `Nat.LegendreConjecture`.
* `Nat.not_legendreConjectureAt_zero`: unconditional sharpness at `m = 0` (no prime lies in
  `(0, 1)`).
* `Nat.legendreConjectureAt_one`, `Nat.legendreConjectureAt_two`,
  `Nat.legendreConjectureAt_three`, `Nat.legendreConjectureAt_four`,
  `Nat.legendreConjectureAt_five`: unconditional verification of `LegendreConjectureAt m` for
  `1 ≤ m ≤ 5`.
* `Nat.legendreConjecture_iff_primeCounting`: equivalence between `Nat.LegendreConjecture` and
  strict growth `Nat.primeCounting (m ^ 2) < Nat.primeCounting ((m + 1) ^ 2)` for all `m ≥ 1`.
-/

@[expose] public section

namespace Nat

section LegendreConjecture

/-- Pointwise Legendre condition at `m : ℕ`: there exists a prime `p` strictly between `m ^ 2`
and `(m + 1) ^ 2`. -/
def LegendreConjectureAt (m : ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2

/-- Definitional equality for `Nat.LegendreConjectureAt`. -/
theorem legendreConjectureAt_def (m : ℕ) :
    LegendreConjectureAt m = ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2 :=
  rfl

/-- Unfolding characterization of `Nat.LegendreConjectureAt`. -/
@[grind =]
theorem legendreConjectureAt_iff (m : ℕ) :
    LegendreConjectureAt m ↔ ∃ p : ℕ, p.Prime ∧ m ^ 2 < p ∧ p < (m + 1) ^ 2 :=
  Iff.rfl

/-- **Legendre's Conjecture**: for every positive integer `m ≥ 1`, there exists a prime number `p`
strictly between `m ^ 2` and `(m + 1) ^ 2`. -/
def LegendreConjecture : Prop :=
  ∀ m : ℕ, 1 ≤ m → LegendreConjectureAt m

/-- Definitional equality for `Nat.LegendreConjecture`. -/
theorem legendreConjecture_def :
    LegendreConjecture = ∀ m : ℕ, 1 ≤ m → LegendreConjectureAt m :=
  rfl

/-- Unfolding characterization of `Nat.LegendreConjecture`. -/
@[grind =]
theorem legendreConjecture_iff :
    LegendreConjecture ↔ ∀ m : ℕ, 1 ≤ m → LegendreConjectureAt m :=
  Iff.rfl

/-- Specialize `Nat.LegendreConjecture` to a positive integer `m ≥ 1`. -/
theorem LegendreConjecture.at (h : LegendreConjecture) {m : ℕ} (hm : 1 ≤ m) :
    LegendreConjectureAt m :=
  h m hm

/-- Sharpness at `m = 0`: there is no prime strictly between `0 ^ 2 = 0` and `1 ^ 2 = 1`, so the
hypothesis `1 ≤ m` in `Nat.LegendreConjecture` cannot be weakened to `0 ≤ m`. -/
theorem not_legendreConjectureAt_zero : ¬ LegendreConjectureAt 0 := by
  rw [legendreConjectureAt_iff]
  rintro ⟨p, _, hlo, hhi⟩
  omega

/-- Unconditional case `m = 1` of Legendre's conjecture, witnessed by `p = 2`. -/
theorem legendreConjectureAt_one : LegendreConjectureAt 1 :=
  ⟨2, by decide, by norm_num, by norm_num⟩

/-- Unconditional case `m = 2` of Legendre's conjecture, witnessed by `p = 5`. -/
theorem legendreConjectureAt_two : LegendreConjectureAt 2 :=
  ⟨5, by decide, by norm_num, by norm_num⟩

/-- Unconditional case `m = 3` of Legendre's conjecture, witnessed by `p = 11`. -/
theorem legendreConjectureAt_three : LegendreConjectureAt 3 :=
  ⟨11, by decide, by norm_num, by norm_num⟩

/-- Unconditional case `m = 4` of Legendre's conjecture, witnessed by `p = 17`. -/
theorem legendreConjectureAt_four : LegendreConjectureAt 4 :=
  ⟨17, by decide, by norm_num, by norm_num⟩

/-- Unconditional case `m = 5` of Legendre's conjecture, witnessed by `p = 29`. -/
theorem legendreConjectureAt_five : LegendreConjectureAt 5 :=
  ⟨29, by decide, by norm_num, by norm_num⟩

/-- Equivalence between `Nat.LegendreConjecture` and strict increase of `Nat.primeCounting` from
`m ^ 2` to `(m + 1) ^ 2` for every `m ≥ 1`. -/
theorem legendreConjecture_iff_primeCounting :
    LegendreConjecture ↔
      ∀ m : ℕ, 1 ≤ m → Nat.primeCounting (m ^ 2) < Nat.primeCounting ((m + 1) ^ 2) := by
  rw [legendreConjecture_iff]
  refine ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · rcases h m hm with ⟨p, hp, hlo, hhi⟩
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting]
    refine Finset.card_lt_card ⟨fun q hq ↦ ?_, fun hsub ↦ ?_⟩
    · rw [Nat.mem_primesLE] at hq ⊢
      exact ⟨hq.1.trans (by nlinarith), hq.2⟩
    · have hp_hi : p ∈ Nat.primesLE ((m + 1) ^ 2) :=
        Nat.mem_primesLE.mpr ⟨le_of_lt hhi, hp⟩
      have hp_lo : p ≤ m ^ 2 := (Nat.mem_primesLE.mp (hsub hp_hi)).1
      omega
  · have hlt := h m hm
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting] at hlt
    have hsub : Nat.primesLE (m ^ 2) ⊆ Nat.primesLE ((m + 1) ^ 2) := by
      intro p hp
      rw [Nat.mem_primesLE] at hp ⊢
      exact ⟨hp.1.trans (by nlinarith), hp.2⟩
    have hssub : Nat.primesLE (m ^ 2) ⊂ Nat.primesLE ((m + 1) ^ 2) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ by simp [heq] at hlt⟩
    rcases Finset.exists_of_ssubset hssub with ⟨p, hp_hi, hp_not_lo⟩
    rw [Nat.mem_primesLE] at hp_hi hp_not_lo
    have hgt : m ^ 2 < p := by
      by_contra hle
      exact hp_not_lo ⟨not_lt.mp hle, hp_hi.2⟩
    have hne : p ≠ (m + 1) ^ 2 := by
      rintro rfl
      exact hp_hi.2.not_isSquare ⟨m + 1, sq (m + 1)⟩
    exact ⟨p, hp_hi.2, hgt, lt_of_le_of_ne hp_hi.1 hne⟩

end LegendreConjecture

end Nat
