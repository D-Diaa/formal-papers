module

public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Coprime.Basic

import Mathlib.Data.ZMod.Units
import Mathlib.FieldTheory.Finite.Basic

/-!
# Dyadic Power Lifting, Multiplicative Order Modulo `2 ^ (k + b)`, and Odd Prime-Power Congruences

Every odd integer `t ∈ ℤ \ {±1}` separates from both `+1` and `-1` at a uniquely determined finite
2-adic precision `2 ^ b` with `b ≥ 3`. Once this threshold `b` is crossed, squaring eliminates the
residue ambiguity modulo `4` and yields the exact 2-adic lifting congruences
`t ^ 2 ≡ 2 ^ b + 1 [ZMOD 2 ^ (b + 1)]` and `t ^ (2 ^ k) ≡ 2 ^ (k + b - 1) + 1 [ZMOD 2 ^ (k + b)]`
for `k ≥ 1`. Consequently, the residue class of `t ^ 2` generates a cyclic subgroup of
`(ZMod (2 ^ (k + b)))ˣ` of exact multiplicative order `2 ^ k`, and the exact integer quotients
`((t ^ 2) ^ i - 1) / 2 ^ b` vary with exact period `2 ^ k` modulo `2 ^ k`. Combined with
prime-power absorption at primes dividing `t` and half-totient periodicity modulo odd prime powers
coprime to `t`, these congruences govern the periodicity of `(t ^ 2) ^ i` across composite moduli.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

* `PaperLib.Int.IsLeastNonPmOneModTwoPow`, `PaperLib.Int.leastNonPmOneModTwoPow`: predicate and
  canonical threshold function for the least positive exponent `b : ℕ` such that
  `t ≢ ±1 [ZMOD 2 ^ b]` (taking the value `0` at `t = ±1`).
* `PaperLib.ZMod.sqUnitModTwoPow`: canonical unit in `(ZMod (2 ^ N))ˣ` representing
  `((t ^ 2 : ℤ) : ZMod (2 ^ N))` for odd `t : ℤ`.

## Main results

* `PaperLib.Int.existsUnique_isLeastNonPmOneModTwoPow`,
  `PaperLib.Int.IsLeastNonPmOneModTwoPow.three_le`,
  `PaperLib.Int.IsLeastNonPmOneModTwoPow.modEq_two_pow_pred_add_or_sub_one`: existence, uniqueness,
  lower bound `3 ≤ b`, and residue dichotomy `t ≡ 2 ^ (b - 1) ± 1 [ZMOD 2 ^ b]` for odd `t ≠ ±1`.
* `PaperLib.Int.sq_modEq_two_pow_add_one`, `PaperLib.Int.pow_two_pow_modEq`,
  `PaperLib.Int.sq_pow_two_pow_modEq_two_pow_add_one`: 2-adic square and dyadic power lifting
  congruences.
* `PaperLib.ZMod.orderOf_sqUnitModTwoPow`, `PaperLib.Int.sq_pow_modEq_iff_two_pow_dvd_sub`,
  `PaperLib.Int.sq_pow_modEq_iff_two_pow_dvd_int_sub`,
  `PaperLib.Int.sq_pow_sub_one_ediv_two_pow_modEq_iff`: exact multiplicative order `2 ^ k` in
  `(ZMod (2 ^ (k + b)))ˣ`, congruence periodicity, and exact quotient periodicity modulo `2 ^ k`.
* `PaperLib.Int.prime_pow_dvd_sq_pow_of_prime_pow_dvd`,
  `PaperLib.Nat.totient_odd_prime_pow_eq_two_mul`,
  `PaperLib.Int.sq_pow_totient_div_two_modEq_one`,
  `PaperLib.Int.sq_pow_modEq_of_totient_div_two_dvd_sub`: prime-power absorption and odd
  prime-power half-totient congruences for powers of `t ^ 2`.

## References

* [K. Ireland and M. Rosen, *A Classical Introduction to Modern Number Theory*][IrelandRosen1990]
  (1990), Graduate Texts in Mathematics 84, Ch. 3, Section 3; Ch. 4, Section 1 (The Structure of
  U(Z/p^n Z)), doi:10.1007/978-1-4757-2103-4, ISBN 0-387-97329-X.

## Tags

dyadic lifting, multiplicative order, modular arithmetic, Euler totient, residue ring
-/

public section

namespace PaperLib

section DyadicThreshold

namespace Int

/-- For `t : ℤ` and `b : ℕ`, `PaperLib.Int.IsLeastNonPmOneModTwoPow t b` states that `b` is the
smallest positive exponent such that `¬ t ≡ 1 [ZMOD (2 : ℤ) ^ b]` and
`¬ t ≡ -1 [ZMOD (2 : ℤ) ^ b]`. -/
def IsLeastNonPmOneModTwoPow (t : ℤ) (b : ℕ) : Prop :=
  0 < b ∧ ¬ t ≡ 1 [ZMOD (2 : ℤ) ^ b] ∧ ¬ t ≡ -1 [ZMOD (2 : ℤ) ^ b] ∧
    ∀ b' : ℕ, 0 < b' → b' < b → (t ≡ 1 [ZMOD (2 : ℤ) ^ b'] ∨ t ≡ -1 [ZMOD (2 : ℤ) ^ b'])

/-- Logical characterization of `PaperLib.Int.IsLeastNonPmOneModTwoPow`. -/
theorem isLeastNonPmOneModTwoPow_iff {t : ℤ} {b : ℕ} :
    IsLeastNonPmOneModTwoPow t b ↔
      0 < b ∧ ¬ t ≡ 1 [ZMOD (2 : ℤ) ^ b] ∧ ¬ t ≡ -1 [ZMOD (2 : ℤ) ^ b] ∧
        ∀ b' : ℕ, 0 < b' → b' < b →
          (t ≡ 1 [ZMOD (2 : ℤ) ^ b'] ∨ t ≡ -1 [ZMOD (2 : ℤ) ^ b']) :=
  Iff.rfl

/-- If `b` is the least positive exponent with `t ≢ ±1 [ZMOD 2 ^ b]`, then `0 < b`. -/
theorem IsLeastNonPmOneModTwoPow.pos {t : ℤ} {b : ℕ} (hb : IsLeastNonPmOneModTwoPow t b) :
    0 < b :=
  hb.1

/-- If `b` is the least positive exponent with `t ≢ ±1 [ZMOD 2 ^ b]`, then
`¬ t ≡ 1 [ZMOD (2 : ℤ) ^ b]`. -/
theorem IsLeastNonPmOneModTwoPow.not_modEq_one {t : ℤ} {b : ℕ}
    (hb : IsLeastNonPmOneModTwoPow t b) : ¬ t ≡ 1 [ZMOD (2 : ℤ) ^ b] :=
  hb.2.1

/-- If `b` is the least positive exponent with `t ≢ ±1 [ZMOD 2 ^ b]`, then
`¬ t ≡ -1 [ZMOD (2 : ℤ) ^ b]`. -/
theorem IsLeastNonPmOneModTwoPow.not_modEq_neg_one {t : ℤ} {b : ℕ}
    (hb : IsLeastNonPmOneModTwoPow t b) : ¬ t ≡ -1 [ZMOD (2 : ℤ) ^ b] :=
  hb.2.2.1

/-- Minimality projection: if `b` is the least positive exponent with `t ≢ ±1 [ZMOD 2 ^ b]`, then
for every `b'` with `0 < b' < b` either `t ≡ 1 [ZMOD (2 : ℤ) ^ b']` or
`t ≡ -1 [ZMOD (2 : ℤ) ^ b']`. -/
theorem IsLeastNonPmOneModTwoPow.modEq_one_or_neg_one_of_lt {t : ℤ} {b b' : ℕ}
    (hb : IsLeastNonPmOneModTwoPow t b) (hb'0 : 0 < b') (hb' : b' < b) :
    t ≡ 1 [ZMOD (2 : ℤ) ^ b'] ∨ t ≡ -1 [ZMOD (2 : ℤ) ^ b'] :=
  hb.2.2.2 b' hb'0 hb'

/-- If `b` is the least positive exponent with `t ≢ ±1 [ZMOD 2 ^ b]`, then `t ≠ 1`. -/
theorem IsLeastNonPmOneModTwoPow.ne_one {t : ℤ} {b : ℕ}
    (hb : IsLeastNonPmOneModTwoPow t b) : t ≠ 1 := by
  rintro rfl
  exact hb.not_modEq_one _root_.Int.ModEq.rfl

/-- If `b` is the least positive exponent with `t ≢ ±1 [ZMOD 2 ^ b]`, then `t ≠ -1`. -/
theorem IsLeastNonPmOneModTwoPow.ne_neg_one {t : ℤ} {b : ℕ}
    (hb : IsLeastNonPmOneModTwoPow t b) : t ≠ -1 := by
  rintro rfl
  exact hb.not_modEq_neg_one _root_.Int.ModEq.rfl

/-- Uniqueness of the least positive exponent `b` with `t ≢ ±1 [ZMOD 2 ^ b]`. -/
theorem IsLeastNonPmOneModTwoPow.eq_of_isLeastNonPmOneModTwoPow {t : ℤ} {b₁ b₂ : ℕ}
    (hb₁ : IsLeastNonPmOneModTwoPow t b₁) (hb₂ : IsLeastNonPmOneModTwoPow t b₂) :
    b₁ = b₂ := by
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · rcases hb₂.modEq_one_or_neg_one_of_lt hb₁.pos hlt with h1 | h2
    · exact False.elim (hb₁.not_modEq_one h1)
    · exact False.elim (hb₁.not_modEq_neg_one h2)
  · rfl
  · rcases hb₁.modEq_one_or_neg_one_of_lt hb₂.pos hgt with h1 | h2
    · exact False.elim (hb₂.not_modEq_one h1)
    · exact False.elim (hb₂.not_modEq_neg_one h2)

/-- Negation invariance: if `b` is the least positive exponent with `t ≢ ±1 [ZMOD 2 ^ b]`, then
`b` is also the least positive exponent for `-t`. -/
theorem IsLeastNonPmOneModTwoPow.neg {t : ℤ} {b : ℕ}
    (hb : IsLeastNonPmOneModTwoPow t b) : IsLeastNonPmOneModTwoPow (-t) b := by
  refine isLeastNonPmOneModTwoPow_iff.mpr ⟨hb.pos, ?_, ?_, fun b' hb'0 hb'lt ↦ ?_⟩
  · intro h
    exact hb.not_modEq_neg_one (by simpa only [neg_neg] using h.neg)
  · intro h
    exact hb.not_modEq_one (by simpa only [neg_neg] using h.neg)
  · rcases hb.modEq_one_or_neg_one_of_lt hb'0 hb'lt with h1 | h2
    · exact Or.inr (by simpa only [neg_neg] using h1.neg)
    · exact Or.inl (by simpa only [neg_neg] using h2.neg)

/-- Negation equivalence for `PaperLib.Int.IsLeastNonPmOneModTwoPow`. -/
@[simp, grind =]
theorem isLeastNonPmOneModTwoPow_neg_iff {t : ℤ} {b : ℕ} :
    IsLeastNonPmOneModTwoPow (-t) b ↔ IsLeastNonPmOneModTwoPow t b :=
  ⟨fun h ↦ by simpa only [neg_neg] using h.neg, IsLeastNonPmOneModTwoPow.neg⟩

/-- For every nonzero integer `x : ℤ`, `2 ^ x.natAbs` does not divide `x`. -/
theorem not_two_pow_dvd_of_ne_zero {x : ℤ} (hx : x ≠ 0) :
    ¬ ((2 : ℤ) ^ x.natAbs ∣ x) := by
  intro hdvd
  have h1 : 2 ^ x.natAbs ∣ x.natAbs :=
    _root_.Int.natCast_dvd.mp (by push_cast; exact hdvd)
  have h2 : 2 ^ x.natAbs ≤ x.natAbs := Nat.le_of_dvd (_root_.Int.natAbs_pos.mpr hx) h1
  exact Nat.not_lt.mpr h2 Nat.lt_two_pow_self

/-- For every integer `t : ℤ` with `t ≠ 1` and `t ≠ -1`, there exists a positive exponent `b : ℕ`
such that `¬ t ≡ 1 [ZMOD (2 : ℤ) ^ b]` and `¬ t ≡ -1 [ZMOD (2 : ℤ) ^ b]`. -/
theorem exists_non_pm_one_mod_two_pow {t : ℤ} (ht1 : t ≠ 1) (ht_neg1 : t ≠ -1) :
    ∃ b : ℕ, 0 < b ∧ ¬ t ≡ 1 [ZMOD (2 : ℤ) ^ b] ∧ ¬ t ≡ -1 [ZMOD (2 : ℤ) ^ b] := by
  let b := (1 - t).natAbs + (-1 - t).natAbs + 1
  refine ⟨b, by omega, ?_, ?_⟩
  · intro h1
    rw [_root_.Int.modEq_iff_dvd] at h1
    have hdvd : ((2 : ℤ) ^ (1 - t).natAbs) ∣ (1 - t) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h1
    exact not_two_pow_dvd_of_ne_zero (sub_ne_zero.mpr ht1.symm) hdvd
  · intro h2
    rw [_root_.Int.modEq_iff_dvd] at h2
    have hdvd : ((2 : ℤ) ^ (-1 - t).natAbs) ∣ (-1 - t) :=
      dvd_trans (pow_dvd_pow (2 : ℤ) (by omega)) h2
    exact not_two_pow_dvd_of_ne_zero (sub_ne_zero.mpr ht_neg1.symm) hdvd

/-- The canonical least positive exponent `b : ℕ` with `t ≢ ±1 [ZMOD (2 : ℤ) ^ b]` for `t ≠ ±1`,
taking the value `0` when `t = 1` or `t = -1`. -/
noncomputable def leastNonPmOneModTwoPow (t : ℤ) : ℕ :=
  sInf {b : ℕ | 0 < b ∧ ¬ t ≡ 1 [ZMOD (2 : ℤ) ^ b] ∧ ¬ t ≡ -1 [ZMOD (2 : ℤ) ^ b]}

/-- Specification of `PaperLib.Int.leastNonPmOneModTwoPow` when `t ≠ 1` and `t ≠ -1`. -/
theorem leastNonPmOneModTwoPow_spec {t : ℤ} (ht1 : t ≠ 1) (ht_neg1 : t ≠ -1) :
    IsLeastNonPmOneModTwoPow t (leastNonPmOneModTwoPow t) := by
  let S : Set ℕ := {b : ℕ | 0 < b ∧ ¬ t ≡ 1 [ZMOD (2 : ℤ) ^ b] ∧ ¬ t ≡ -1 [ZMOD (2 : ℤ) ^ b]}
  have hne : S.Nonempty := exists_non_pm_one_mod_two_pow ht1 ht_neg1
  have hmem : sInf S ∈ S := Nat.sInf_mem hne
  refine isLeastNonPmOneModTwoPow_iff.mpr ⟨hmem.1, hmem.2.1, hmem.2.2, fun b' hb'0 hb'lt ↦ ?_⟩
  have hnot : b' ∉ S := Nat.notMem_of_lt_sInf hb'lt
  by_contra h
  push Not at h
  exact hnot ⟨hb'0, h.1, h.2⟩

/-- For every integer `t : ℤ` with `t ≠ 1` and `t ≠ -1`, there exists a positive exponent `b : ℕ`
satisfying `PaperLib.Int.IsLeastNonPmOneModTwoPow t b`. -/
theorem exists_isLeastNonPmOneModTwoPow_of_ne {t : ℤ} (ht1 : t ≠ 1) (ht_neg1 : t ≠ -1) :
    ∃ b : ℕ, IsLeastNonPmOneModTwoPow t b :=
  ⟨leastNonPmOneModTwoPow t, leastNonPmOneModTwoPow_spec ht1 ht_neg1⟩

/-- For every integer `t : ℤ` with `t ≠ 1` and `t ≠ -1`, there exists a unique `b : ℕ` satisfying
`PaperLib.Int.IsLeastNonPmOneModTwoPow t b`. -/
theorem existsUnique_isLeastNonPmOneModTwoPow {t : ℤ} (ht1 : t ≠ 1) (ht_neg1 : t ≠ -1) :
    ∃! b : ℕ, IsLeastNonPmOneModTwoPow t b := by
  rcases exists_isLeastNonPmOneModTwoPow_of_ne ht1 ht_neg1 with ⟨b, hb⟩
  exact ⟨b, hb, fun b' hb' ↦ hb'.eq_of_isLeastNonPmOneModTwoPow hb⟩

/-- Any exponent `b` satisfying `PaperLib.Int.IsLeastNonPmOneModTwoPow t b` coincides with
`PaperLib.Int.leastNonPmOneModTwoPow t`. -/
theorem leastNonPmOneModTwoPow_eq {t : ℤ} {b : ℕ} (hb : IsLeastNonPmOneModTwoPow t b) :
    b = leastNonPmOneModTwoPow t :=
  hb.eq_of_isLeastNonPmOneModTwoPow (leastNonPmOneModTwoPow_spec hb.ne_one hb.ne_neg_one)

/-- Positivity of `PaperLib.Int.leastNonPmOneModTwoPow t` when `t ≠ 1` and `t ≠ -1`. -/
theorem leastNonPmOneModTwoPow_pos {t : ℤ} (ht1 : t ≠ 1) (ht_neg1 : t ≠ -1) :
    0 < leastNonPmOneModTwoPow t :=
  (leastNonPmOneModTwoPow_spec ht1 ht_neg1).pos

/-- At `t = 1`, the canonical threshold `PaperLib.Int.leastNonPmOneModTwoPow` evaluates to `0`. -/
@[simp, grind =]
theorem leastNonPmOneModTwoPow_one : leastNonPmOneModTwoPow 1 = 0 := by
  have hempty :
      {b : ℕ | 0 < b ∧ ¬ (1 : ℤ) ≡ 1 [ZMOD (2 : ℤ) ^ b] ∧
        ¬ (1 : ℤ) ≡ -1 [ZMOD (2 : ℤ) ^ b]} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ h.2.1 _root_.Int.ModEq.rfl
  rw [leastNonPmOneModTwoPow, hempty, Nat.sInf_empty]

/-- At `t = -1`, the canonical threshold `PaperLib.Int.leastNonPmOneModTwoPow` evaluates to `0`. -/
@[grind =]
theorem leastNonPmOneModTwoPow_neg_one : leastNonPmOneModTwoPow (-1) = 0 := by
  have hempty :
      {b : ℕ | 0 < b ∧ ¬ (-1 : ℤ) ≡ 1 [ZMOD (2 : ℤ) ^ b] ∧
        ¬ (-1 : ℤ) ≡ -1 [ZMOD (2 : ℤ) ^ b]} = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ h ↦ h.2.2 _root_.Int.ModEq.rfl
  rw [leastNonPmOneModTwoPow, hempty, Nat.sInf_empty]

/-- The canonical threshold `PaperLib.Int.leastNonPmOneModTwoPow t` equals `0` if and only if
`t = 1` or `t = -1`. -/
theorem leastNonPmOneModTwoPow_eq_zero_iff {t : ℤ} :
    leastNonPmOneModTwoPow t = 0 ↔ t = 1 ∨ t = -1 := by
  constructor
  · intro h
    by_contra hne
    push Not at hne
    exact (leastNonPmOneModTwoPow_pos hne.1 hne.2).ne' h
  · rintro (rfl | rfl)
    · exact leastNonPmOneModTwoPow_one
    · exact leastNonPmOneModTwoPow_neg_one

/-- Negation invariance of the canonical threshold function
`PaperLib.Int.leastNonPmOneModTwoPow`. -/
@[simp, grind =]
theorem leastNonPmOneModTwoPow_neg (t : ℤ) :
    leastNonPmOneModTwoPow (-t) = leastNonPmOneModTwoPow t := by
  by_cases ht1 : t = 1
  · subst ht1
    rw [leastNonPmOneModTwoPow_neg_one, leastNonPmOneModTwoPow_one]
  · by_cases ht_neg1 : t = -1
    · subst ht_neg1
      rw [neg_neg, leastNonPmOneModTwoPow_one, leastNonPmOneModTwoPow_neg_one]
    · exact (leastNonPmOneModTwoPow_eq ((leastNonPmOneModTwoPow_spec ht1 ht_neg1).neg)).symm

/-- Concrete evaluation: for `t = 3`, the least positive exponent `b` with `t ≢ ±1 [ZMOD 2 ^ b]`
is `b = 3` (`2 ^ 3 = 8`). -/
theorem isLeastNonPmOneModTwoPow_three : IsLeastNonPmOneModTwoPow 3 3 := by
  refine isLeastNonPmOneModTwoPow_iff.mpr ⟨by decide, by decide, by decide, fun b' hb'0 hb'lt ↦ ?_⟩
  have hb'12 : b' = 1 ∨ b' = 2 := by omega
  rcases hb'12 with rfl | rfl <;> decide

/-- Concrete evaluation: for `t = 5`, the least positive exponent `b` with `t ≢ ±1 [ZMOD 2 ^ b]`
is `b = 3` (`2 ^ 3 = 8`). -/
theorem isLeastNonPmOneModTwoPow_five : IsLeastNonPmOneModTwoPow 5 3 := by
  refine isLeastNonPmOneModTwoPow_iff.mpr ⟨by decide, by decide, by decide, fun b' hb'0 hb'lt ↦ ?_⟩
  have hb'12 : b' = 1 ∨ b' = 2 := by omega
  rcases hb'12 with rfl | rfl <;> decide

/-- Evaluation of the canonical threshold function at `t = 3`. -/
theorem leastNonPmOneModTwoPow_three : leastNonPmOneModTwoPow 3 = 3 :=
  (leastNonPmOneModTwoPow_eq isLeastNonPmOneModTwoPow_three).symm

/-- Evaluation of the canonical threshold function at `t = 5`. -/
theorem leastNonPmOneModTwoPow_five : leastNonPmOneModTwoPow 5 = 3 :=
  (leastNonPmOneModTwoPow_eq isLeastNonPmOneModTwoPow_five).symm

/-- For `t = 1`, no exponent `b : ℕ` satisfies `PaperLib.Int.IsLeastNonPmOneModTwoPow 1 b`. -/
theorem not_isLeastNonPmOneModTwoPow_one (b : ℕ) : ¬ IsLeastNonPmOneModTwoPow 1 b :=
  fun hb ↦ hb.ne_one rfl

/-- For `t = -1`, no exponent `b : ℕ` satisfies
`PaperLib.Int.IsLeastNonPmOneModTwoPow (-1) b`. -/
theorem not_isLeastNonPmOneModTwoPow_neg_one (b : ℕ) : ¬ IsLeastNonPmOneModTwoPow (-1) b :=
  fun hb ↦ hb.ne_neg_one rfl

/-- Every odd integer `a : ℤ` is nonzero. -/
theorem ne_zero_of_odd {a : ℤ} (ha : Odd a) : a ≠ 0 :=
  fun h ↦ _root_.Int.not_odd_zero (h ▸ ha)

/-- For every odd integer `a : ℤ` and every exponent `k : ℕ`, `a.natAbs` is coprime to `2 ^ k`. -/
theorem coprime_natAbs_two_pow_of_odd {a : ℤ} (ha : Odd a) (k : ℕ) :
    Nat.Coprime a.natAbs (2 ^ k) := by
  have hodd_nat : Odd a.natAbs := _root_.Int.natAbs_odd.mpr ha
  rcases hodd_nat with ⟨m, hm⟩
  have hnot_dvd : ¬ 2 ∣ a.natAbs := by omega
  exact ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr hnot_dvd).symm.pow_right k

/-- Every odd integer `t : ℤ` satisfies `t ≡ 1 [ZMOD (2 : ℤ) ^ 1]`. -/
theorem odd_modEq_one_two {t : ℤ} (ht : Odd t) : t ≡ 1 [ZMOD (2 : ℤ) ^ 1] := by
  rcases ht with ⟨k, rfl⟩
  rw [_root_.Int.modEq_iff_dvd]
  exact ⟨-k, by ring⟩

/-- Every odd integer `t : ℤ` satisfies `t ≡ 1 [ZMOD (2 : ℤ) ^ 2]` or
`t ≡ -1 [ZMOD (2 : ℤ) ^ 2]`. -/
theorem odd_modEq_one_or_neg_one_four {t : ℤ} (ht : Odd t) :
    t ≡ 1 [ZMOD (2 : ℤ) ^ 2] ∨ t ≡ -1 [ZMOD (2 : ℤ) ^ 2] := by
  rcases ht with ⟨k, rfl⟩
  rcases _root_.Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · left
    rw [_root_.Int.modEq_iff_dvd]
    exact ⟨-m, by ring⟩
  · right
    rw [_root_.Int.modEq_iff_dvd]
    exact ⟨-(m + 1), by ring⟩

/-- Lifting dichotomy modulo powers of `2`: if `t ≡ r [ZMOD (2 : ℤ) ^ m]`, then either
`t ≡ r [ZMOD (2 : ℤ) ^ (m + 1)]` or `t ≡ (2 : ℤ) ^ m + r [ZMOD (2 : ℤ) ^ (m + 1)]`. -/
theorem modEq_two_pow_succ_of_modEq_two_pow {t r : ℤ} {m : ℕ}
    (h : t ≡ r [ZMOD (2 : ℤ) ^ m]) :
    t ≡ r [ZMOD (2 : ℤ) ^ (m + 1)] ∨ t ≡ (2 : ℤ) ^ m + r [ZMOD (2 : ℤ) ^ (m + 1)] := by
  rw [_root_.Int.modEq_iff_dvd] at h
  rcases h with ⟨k, hk⟩
  rcases _root_.Int.even_or_odd k with ⟨c, rfl⟩ | ⟨c, rfl⟩
  · left
    rw [_root_.Int.modEq_iff_dvd]
    refine ⟨c, ?_⟩
    calc r - t = (2 : ℤ) ^ m * (c + c) := hk
      _ = (2 : ℤ) ^ (m + 1) * c := by ring
  · right
    rw [_root_.Int.modEq_iff_dvd]
    refine ⟨c + 1, ?_⟩
    calc (2 : ℤ) ^ m + r - t = (2 : ℤ) ^ m + (r - t) := by ring
      _ = (2 : ℤ) ^ m + (2 : ℤ) ^ m * (2 * c + 1) := by rw [hk]
      _ = (2 : ℤ) ^ (m + 1) * (c + 1) := by ring

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then `3 ≤ b`. -/
theorem IsLeastNonPmOneModTwoPow.three_le {t : ℤ} {b : ℕ}
    (hb : IsLeastNonPmOneModTwoPow t b) (ht : Odd t) : 3 ≤ b := by
  by_contra hlt
  have hpos : 0 < b := hb.pos
  have hb12 : b = 1 ∨ b = 2 := by omega
  rcases hb12 with rfl | rfl
  · exact hb.not_modEq_one (odd_modEq_one_two ht)
  · rcases odd_modEq_one_or_neg_one_four ht with h1 | h2
    · exact hb.not_modEq_one h1
    · exact hb.not_modEq_neg_one h2

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then either `t ≡ (2 : ℤ) ^ (b - 1) + 1 [ZMOD (2 : ℤ) ^ b]` or
`t ≡ (2 : ℤ) ^ (b - 1) - 1 [ZMOD (2 : ℤ) ^ b]`. -/
theorem IsLeastNonPmOneModTwoPow.modEq_two_pow_pred_add_or_sub_one {t : ℤ} {b : ℕ}
    (hb : IsLeastNonPmOneModTwoPow t b) (ht : Odd t) :
    t ≡ (2 : ℤ) ^ (b - 1) + 1 [ZMOD (2 : ℤ) ^ b] ∨
      t ≡ (2 : ℤ) ^ (b - 1) - 1 [ZMOD (2 : ℤ) ^ b] := by
  have hb3 : 3 ≤ b := hb.three_le ht
  have hb_succ : b - 1 + 1 = b := by omega
  have hprev : t ≡ 1 [ZMOD (2 : ℤ) ^ (b - 1)] ∨ t ≡ -1 [ZMOD (2 : ℤ) ^ (b - 1)] :=
    hb.modEq_one_or_neg_one_of_lt (by omega) (by omega)
  rcases hprev with h1 | h2
  · rcases modEq_two_pow_succ_of_modEq_two_pow h1 with h1_even | h1_odd
    · rw [hb_succ] at h1_even
      exact False.elim (hb.not_modEq_one h1_even)
    · rw [hb_succ] at h1_odd
      exact Or.inl h1_odd
  · rcases modEq_two_pow_succ_of_modEq_two_pow h2 with h2_even | h2_odd
    · rw [hb_succ] at h2_even
      exact False.elim (hb.not_modEq_neg_one h2_even)
    · rw [hb_succ] at h2_odd
      exact Or.inr (by simpa only [sub_eq_add_neg] using h2_odd)

end Int

end DyadicThreshold

section DyadicSquareAndPowerLifting

namespace Int

/-- 2-adic squaring lifting step: for `m ≥ 3`, if `x ≡ (2 : ℤ) ^ (m - 1) + 1 [ZMOD (2 : ℤ) ^ m]`
or `x ≡ (2 : ℤ) ^ (m - 1) - 1 [ZMOD (2 : ℤ) ^ m]`, then
`x ^ 2 ≡ (2 : ℤ) ^ m + 1 [ZMOD (2 : ℤ) ^ (m + 1)]`. -/
theorem sq_modEq_two_pow_succ_of_modEq_two_pow_pred {x : ℤ} {m : ℕ} (hm : 3 ≤ m)
    (hx : x ≡ (2 : ℤ) ^ (m - 1) + 1 [ZMOD (2 : ℤ) ^ m] ∨
      x ≡ (2 : ℤ) ^ (m - 1) - 1 [ZMOD (2 : ℤ) ^ m]) :
    x ^ 2 ≡ (2 : ℤ) ^ m + 1 [ZMOD (2 : ℤ) ^ (m + 1)] := by
  obtain ⟨d, rfl⟩ : ∃ d, m = d + 3 := ⟨m - 3, by omega⟩
  rcases hx with hpos | hneg
  · rw [_root_.Int.modEq_iff_dvd] at hpos ⊢
    rcases hpos with ⟨c, hc⟩
    have hx_eq : x = (2 : ℤ) ^ (d + 2) + 1 - (2 : ℤ) ^ (d + 3) * c := by
      have hm1 : d + 3 - 1 = d + 2 := by omega
      rw [hm1] at hc
      omega
    refine ⟨(2 : ℤ) ^ (d + 2) * c - (2 : ℤ) ^ (d + 2) * c ^ 2 - (2 : ℤ) ^ d + c, ?_⟩
    rw [hx_eq]
    ring
  · rw [_root_.Int.modEq_iff_dvd] at hneg ⊢
    rcases hneg with ⟨c, hc⟩
    have hx_eq : x = (2 : ℤ) ^ (d + 2) - 1 - (2 : ℤ) ^ (d + 3) * c := by
      have hm1 : d + 3 - 1 = d + 2 := by omega
      rw [hm1] at hc
      omega
    refine ⟨(2 : ℤ) ^ (d + 2) * c - (2 : ℤ) ^ (d + 2) * c ^ 2 - (2 : ℤ) ^ d - c + 1, ?_⟩
    rw [hx_eq]
    ring

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then `t ^ 2 ≡ (2 : ℤ) ^ b + 1 [ZMOD (2 : ℤ) ^ (b + 1)]`. -/
theorem sq_modEq_two_pow_add_one {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : IsLeastNonPmOneModTwoPow t b) :
    t ^ 2 ≡ (2 : ℤ) ^ b + 1 [ZMOD (2 : ℤ) ^ (b + 1)] :=
  sq_modEq_two_pow_succ_of_modEq_two_pow_pred (hb.three_le ht)
    (hb.modEq_two_pow_pred_add_or_sub_one ht)

private lemma modEq_one_of_modEq_two_pow_add_one {x : ℤ} {n : ℕ}
    (h : x ≡ (2 : ℤ) ^ n + 1 [ZMOD (2 : ℤ) ^ (n + 1)]) :
    x ≡ 1 [ZMOD (2 : ℤ) ^ n] :=
  (h.of_dvd (pow_dvd_pow (2 : ℤ) (Nat.le_succ n))).trans
    (_root_.Int.modulus_add_modEq_iff.mpr _root_.Int.ModEq.rfl)

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then `t ^ 2 ≡ 1 [ZMOD (2 : ℤ) ^ b]`. -/
theorem sq_modEq_one_two_pow {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : IsLeastNonPmOneModTwoPow t b) :
    t ^ 2 ≡ 1 [ZMOD (2 : ℤ) ^ b] :=
  modEq_one_of_modEq_two_pow_add_one (sq_modEq_two_pow_add_one ht hb)

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then `(2 : ℤ) ^ b ∣ (t ^ 2 - 1)`. -/
theorem two_pow_dvd_sq_sub_one {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : IsLeastNonPmOneModTwoPow t b) :
    ((2 : ℤ) ^ b) ∣ (t ^ 2 - 1) :=
  (sq_modEq_one_two_pow ht hb).symm.dvd

private lemma not_modEq_one_of_modEq_two_pow_add_one {x : ℤ} {n : ℕ}
    (h : x ≡ (2 : ℤ) ^ n + 1 [ZMOD (2 : ℤ) ^ (n + 1)]) :
    ¬ x ≡ 1 [ZMOD (2 : ℤ) ^ (n + 1)] := by
  intro h1
  have hdvd : ((2 : ℤ) ^ (n + 1)) ∣ (2 : ℤ) ^ n := by
    simpa only [add_sub_cancel_right] using (h.symm.trans h1).symm.dvd
  have hpos : (0 : ℤ) < (2 : ℤ) ^ n := by positivity
  have hle : (2 : ℤ) ^ (n + 1) ≤ (2 : ℤ) ^ n := _root_.Int.le_of_dvd hpos hdvd
  have hlt : (2 : ℤ) ^ n < (2 : ℤ) ^ (n + 1) := pow_lt_pow_right₀ (by omega) (by omega)
  exact not_lt_of_ge hle hlt

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then `¬ ((2 : ℤ) ^ (b + 1)) ∣ (t ^ 2 - 1)`. -/
theorem two_pow_succ_not_dvd_sq_sub_one {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : IsLeastNonPmOneModTwoPow t b) :
    ¬ (((2 : ℤ) ^ (b + 1)) ∣ (t ^ 2 - 1)) := by
  intro hdvd
  have h1 : t ^ 2 ≡ 1 [ZMOD (2 : ℤ) ^ (b + 1)] :=
    (_root_.Int.modEq_iff_dvd.mpr hdvd).symm
  exact not_modEq_one_of_modEq_two_pow_add_one (sq_modEq_two_pow_add_one ht hb) h1

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then `((2 : ℤ) ^ b) ∣ ((t ^ 2) ^ n - 1)` for every `n : ℕ`. -/
theorem two_pow_dvd_sq_pow_sub_one {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : IsLeastNonPmOneModTwoPow t b) (n : ℕ) :
    ((2 : ℤ) ^ b) ∣ ((t ^ 2) ^ n - 1) := by
  have hpow : (t ^ 2) ^ n ≡ 1 ^ n [ZMOD (2 : ℤ) ^ b] := (sq_modEq_one_two_pow ht hb).pow n
  rw [one_pow] at hpow
  exact hpow.symm.dvd

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then for every `k ≥ 1`, `t ^ (2 ^ k) ≡ (2 : ℤ) ^ (k + b - 1) + 1 [ZMOD (2 : ℤ) ^ (k + b)]`. -/
theorem pow_two_pow_modEq {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : IsLeastNonPmOneModTwoPow t b) {k : ℕ} (hk : 1 ≤ k) :
    t ^ (2 ^ k) ≡ (2 : ℤ) ^ (k + b - 1) + 1 [ZMOD (2 : ℤ) ^ (k + b)] := by
  have hb3 : 3 ≤ b := hb.three_le ht
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero =>
    rw [zero_add, pow_one, Nat.add_comm 1 b, Nat.add_sub_cancel]
    exact sq_modEq_two_pow_add_one ht hb
  | succ m ih =>
    have ih' := ih (by omega)
    have hpow : t ^ (2 ^ (m + 1 + 1)) = (t ^ (2 ^ (m + 1))) ^ 2 := by
      rw [← pow_mul, pow_succ]
    rw [hpow]
    have hstep := sq_modEq_two_pow_succ_of_modEq_two_pow_pred (m := m + 1 + b) (by omega)
      (Or.inl ih')
    have hexp1 : m + 1 + 1 + b - 1 = m + 1 + b := by omega
    have hexp2 : m + 1 + 1 + b = m + 1 + b + 1 := by omega
    rwa [hexp1, hexp2]

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then for every `k : ℕ`, `(t ^ 2) ^ (2 ^ k) ≡ (2 : ℤ) ^ (k + b) + 1 [ZMOD (2 : ℤ) ^ (k + b + 1)]`.
-/
theorem sq_pow_two_pow_modEq_two_pow_add_one {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : IsLeastNonPmOneModTwoPow t b) (k : ℕ) :
    (t ^ 2) ^ (2 ^ k) ≡ (2 : ℤ) ^ (k + b) + 1 [ZMOD (2 : ℤ) ^ (k + b + 1)] := by
  have h := pow_two_pow_modEq ht hb (k := k + 1) (by omega)
  have hpow : (t ^ 2) ^ (2 ^ k) = t ^ (2 ^ (k + 1)) := by
    rw [← pow_mul, ← pow_succ']
  have hexp1 : k + 1 + b - 1 = k + b := by omega
  have hexp2 : k + 1 + b = k + b + 1 := by omega
  rwa [← hpow, hexp1, hexp2] at h

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then for every `k : ℕ`, `(t ^ 2) ^ (2 ^ k) ≡ 1 [ZMOD (2 : ℤ) ^ (k + b)]`. -/
theorem sq_pow_two_pow_modEq_one {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : IsLeastNonPmOneModTwoPow t b) (k : ℕ) :
    (t ^ 2) ^ (2 ^ k) ≡ 1 [ZMOD (2 : ℤ) ^ (k + b)] :=
  modEq_one_of_modEq_two_pow_add_one (sq_pow_two_pow_modEq_two_pow_add_one ht hb k)

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then for every `k ≥ 1`, `¬ (t ^ 2) ^ (2 ^ (k - 1)) ≡ 1 [ZMOD (2 : ℤ) ^ (k + b)]`. -/
theorem sq_pow_two_pow_pred_not_modEq_one {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : IsLeastNonPmOneModTwoPow t b) {k : ℕ} (hk : 1 ≤ k) :
    ¬ (t ^ 2) ^ (2 ^ (k - 1)) ≡ 1 [ZMOD (2 : ℤ) ^ (k + b)] := by
  have h := pow_two_pow_modEq ht hb hk
  have hpow : (t ^ 2) ^ (2 ^ (k - 1)) = t ^ (2 ^ k) := by
    rw [← pow_mul]
    have hk_eq : 2 * 2 ^ (k - 1) = 2 ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk, pow_succ']
    rw [hk_eq]
  have hb_pos : 0 < b := hb.pos
  have hexp : k + b - 1 + 1 = k + b := by omega
  rw [← hpow] at h
  rw [← hexp] at h ⊢
  exact not_modEq_one_of_modEq_two_pow_add_one h

/-- For any odd integer `t : ℤ` and `N : ℕ`, `((2 ^ N : ℕ) : ℤ)` and `t ^ 2` are coprime in `ℤ`.
-/
theorem isCoprime_two_pow_sq_of_odd {t : ℤ} (ht : Odd t) (N : ℕ) :
    IsCoprime ((2 ^ N : ℕ) : ℤ) (t ^ 2) := by
  push_cast
  exact ht.isCoprime_two.symm.pow_left.pow_right

end Int

namespace ZMod

/-- For an odd integer `t : ℤ` and `N : ℕ`, `PaperLib.ZMod.sqUnitModTwoPow t ht N` is the
canonical unit in `(ZMod (2 ^ N))ˣ` whose underlying residue class is
`((t ^ 2 : ℤ) : ZMod (2 ^ N))`. -/
def sqUnitModTwoPow (t : ℤ) (ht : Odd t) (N : ℕ) : (_root_.ZMod (2 ^ N))ˣ :=
  _root_.ZMod.unitOfIsCoprime (t ^ 2) (Int.isCoprime_two_pow_sq_of_odd ht N).symm

/-- Coercion of `PaperLib.ZMod.sqUnitModTwoPow t ht N` to `ZMod (2 ^ N)` equals
`((t ^ 2 : ℤ) : ZMod (2 ^ N))`. -/
@[simp, grind =]
theorem val_sqUnitModTwoPow (t : ℤ) (ht : Odd t) (N : ℕ) :
    ((sqUnitModTwoPow t ht N : (_root_.ZMod (2 ^ N))ˣ) : _root_.ZMod (2 ^ N)) =
      ((t ^ 2 : ℤ) : _root_.ZMod (2 ^ N)) := by
  rfl

/-- The subgroup of `(ZMod (2 ^ N))ˣ` generated by `PaperLib.ZMod.sqUnitModTwoPow t ht N` is
cyclic. -/
theorem isCyclic_zpowers_sqUnitModTwoPow (t : ℤ) (ht : Odd t) (N : ℕ) :
    IsCyclic (Subgroup.zpowers (sqUnitModTwoPow t ht N)) :=
  Subgroup.isCyclic_zpowers _

/-- Equality of powers of `PaperLib.ZMod.sqUnitModTwoPow t ht N` in `(ZMod (2 ^ N))ˣ` holds if and
only if `(t ^ 2) ^ i ≡ (t ^ 2) ^ j [ZMOD (2 : ℤ) ^ N]`. -/
theorem sqUnitModTwoPow_pow_eq_pow_iff (t : ℤ) (ht : Odd t) (N i j : ℕ) :
    sqUnitModTwoPow t ht N ^ i = sqUnitModTwoPow t ht N ^ j ↔
      (t ^ 2) ^ i ≡ (t ^ 2) ^ j [ZMOD (2 : ℤ) ^ N] := by
  rw [Units.ext_iff, Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, val_sqUnitModTwoPow]
  have hcast_i : (((t ^ 2 : ℤ) : _root_.ZMod (2 ^ N)) ^ i) =
      (((t ^ 2) ^ i : ℤ) : _root_.ZMod (2 ^ N)) := by
    push_cast
    rfl
  have hcast_j : (((t ^ 2 : ℤ) : _root_.ZMod (2 ^ N)) ^ j) =
      (((t ^ 2) ^ j : ℤ) : _root_.ZMod (2 ^ N)) := by
    push_cast
    rfl
  rw [hcast_i, hcast_j, _root_.ZMod.intCast_eq_intCast_iff]
  push_cast
  rfl

/-- For an odd integer `t : ℤ` and `N n : ℕ`, `sqUnitModTwoPow t ht N ^ n = 1` in
`(ZMod (2 ^ N))ˣ` if and only if `(t ^ 2) ^ n ≡ 1 [ZMOD (2 : ℤ) ^ N]`. -/
theorem sqUnitModTwoPow_pow_eq_one_iff (t : ℤ) (ht : Odd t) (N n : ℕ) :
    sqUnitModTwoPow t ht N ^ n = 1 ↔ (t ^ 2) ^ n ≡ 1 [ZMOD (2 : ℤ) ^ N] := by
  simpa only [pow_zero] using sqUnitModTwoPow_pow_eq_pow_iff t ht N n 0

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then for every `k : ℕ` the multiplicative order of `PaperLib.ZMod.sqUnitModTwoPow t ht (k + b)` in
`(ZMod (2 ^ (k + b)))ˣ` is `2 ^ k`. -/
theorem orderOf_sqUnitModTwoPow {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : Int.IsLeastNonPmOneModTwoPow t b) (k : ℕ) :
    orderOf (sqUnitModTwoPow t ht (k + b)) = 2 ^ k := by
  rcases k with _ | k
  · rw [pow_zero, orderOf_eq_one_iff, ← pow_one (sqUnitModTwoPow t ht (0 + b)),
      sqUnitModTwoPow_pow_eq_one_iff]
    simpa only [zero_add, pow_one] using Int.sq_modEq_one_two_pow ht hb
  · refine orderOf_eq_prime_pow ?_ ?_
    · rw [sqUnitModTwoPow_pow_eq_one_iff]
      exact Int.sq_pow_two_pow_pred_not_modEq_one ht hb (k := k + 1) (by omega)
    · rw [sqUnitModTwoPow_pow_eq_one_iff]
      exact Int.sq_pow_two_pow_modEq_one ht hb (k + 1)

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then for every `k : ℕ` the cyclic subgroup generated by
`PaperLib.ZMod.sqUnitModTwoPow t ht (k + b)` in `(ZMod (2 ^ (k + b)))ˣ` has cardinality `2 ^ k`.
-/
theorem natCard_zpowers_sqUnitModTwoPow {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : Int.IsLeastNonPmOneModTwoPow t b) (k : ℕ) :
    _root_.Nat.card (Subgroup.zpowers (sqUnitModTwoPow t ht (k + b))) = 2 ^ k := by
  rw [_root_.Nat.card_zpowers, orderOf_sqUnitModTwoPow ht hb k]

end ZMod

namespace Int

/-- If `t : ℤ` is odd and `b : ℕ` is the least positive exponent such that `t ≢ ±1 [ZMOD 2 ^ b]`,
then for any `k i j : ℕ` with `i ≤ j` we have
`(t ^ 2) ^ i ≡ (t ^ 2) ^ j [ZMOD (2 : ℤ) ^ (k + b)] ↔ 2 ^ k ∣ (j - i)` in `ℕ`. -/
theorem sq_pow_modEq_iff_two_pow_dvd_sub {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : IsLeastNonPmOneModTwoPow t b) (k : ℕ) {i j : ℕ} (hij : i ≤ j) :
    (t ^ 2) ^ i ≡ (t ^ 2) ^ j [ZMOD (2 : ℤ) ^ (k + b)] ↔ 2 ^ k ∣ (j - i) := by
  rw [← ZMod.sqUnitModTwoPow_pow_eq_pow_iff t ht (k + b) i j, pow_eq_pow_iff_modEq,
    ZMod.orderOf_sqUnitModTwoPow ht hb k, Nat.modEq_iff_dvd' hij]

/-- Symmetric signed-difference periodicity modulo `2 ^ (k + b)`: for an odd integer `t : ℤ` with
least positive 2-adic non-`±1` exponent `b` and any `k i j : ℕ`,
`(t ^ 2) ^ i ≡ (t ^ 2) ^ j [ZMOD (2 : ℤ) ^ (k + b)] ↔ ((2 : ℤ) ^ k) ∣ ((j : ℤ) - (i : ℤ))`
in `ℤ`. -/
theorem sq_pow_modEq_iff_two_pow_dvd_int_sub {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : IsLeastNonPmOneModTwoPow t b) (k i j : ℕ) :
    (t ^ 2) ^ i ≡ (t ^ 2) ^ j [ZMOD (2 : ℤ) ^ (k + b)] ↔
      ((2 : ℤ) ^ k) ∣ ((j : ℤ) - (i : ℤ)) := by
  rw [← ZMod.sqUnitModTwoPow_pow_eq_pow_iff t ht (k + b) i j, pow_eq_pow_iff_modEq,
    ZMod.orderOf_sqUnitModTwoPow ht hb k, ← _root_.Int.natCast_modEq_iff,
    _root_.Int.modEq_iff_dvd]
  push_cast
  rfl

/-- For any `x y : ℤ` and `b m : ℕ` such that `(2 : ℤ) ^ b ∣ x` and `(2 : ℤ) ^ b ∣ y`, we have
`x ≡ y [ZMOD (2 : ℤ) ^ b * (m : ℤ)] ↔ x / (2 : ℤ) ^ b ≡ y / (2 : ℤ) ^ b [ZMOD (m : ℤ)]`. -/
theorem ediv_two_pow_modEq_iff {x y : ℤ} {b m : ℕ}
    (hx : ((2 : ℤ) ^ b) ∣ x) (hy : ((2 : ℤ) ^ b) ∣ y) :
    x ≡ y [ZMOD (2 : ℤ) ^ b * (m : ℤ)] ↔
      x / (2 : ℤ) ^ b ≡ y / (2 : ℤ) ^ b [ZMOD (m : ℤ)] := by
  rcases hx with ⟨x', rfl⟩
  rcases hy with ⟨y', rfl⟩
  have h2b : (2 : ℤ) ^ b ≠ 0 := pow_ne_zero b (by decide)
  rw [_root_.Int.mul_ediv_cancel_left _ h2b, _root_.Int.mul_ediv_cancel_left _ h2b]
  exact _root_.Int.ModEq.mul_left_cancel_iff' h2b

/-- Exact quotient periodicity modulo `2 ^ k`: for an odd integer `t : ℤ` with least positive
2-adic non-`±1` exponent `b` and any `k i j : ℕ` with `i ≤ j`, we have
`((t ^ 2) ^ i - 1) / (2 : ℤ) ^ b ≡ ((t ^ 2) ^ j - 1) / (2 : ℤ) ^ b [ZMOD (2 : ℤ) ^ k] ↔
2 ^ k ∣ (j - i)`. -/
theorem sq_pow_sub_one_ediv_two_pow_modEq_iff {t : ℤ} {b : ℕ} (ht : Odd t)
    (hb : IsLeastNonPmOneModTwoPow t b) (k : ℕ) {i j : ℕ} (hij : i ≤ j) :
    ((t ^ 2) ^ i - 1) / (2 : ℤ) ^ b ≡ ((t ^ 2) ^ j - 1) / (2 : ℤ) ^ b [ZMOD (2 : ℤ) ^ k] ↔
      2 ^ k ∣ (j - i) := by
  have hdiv := ediv_two_pow_modEq_iff (m := 2 ^ k)
    (two_pow_dvd_sq_pow_sub_one ht hb i) (two_pow_dvd_sq_pow_sub_one ht hb j)
  push_cast at hdiv
  rw [← hdiv]
  have hmod : (2 : ℤ) ^ b * (2 : ℤ) ^ k = (2 : ℤ) ^ (k + b) := by
    rw [← pow_add, Nat.add_comm]
  rw [hmod]
  have hsub : ((t ^ 2) ^ i - 1 ≡ (t ^ 2) ^ j - 1 [ZMOD (2 : ℤ) ^ (k + b)]) ↔
      ((t ^ 2) ^ i ≡ (t ^ 2) ^ j [ZMOD (2 : ℤ) ^ (k + b)]) := by
    simp only [_root_.Int.modEq_iff_dvd, sub_sub_sub_cancel_right]
  rw [hsub, sq_pow_modEq_iff_two_pow_dvd_sub ht hb k hij]

end Int

end DyadicSquareAndPowerLifting

section PrimePowTotientCongruences

namespace Int

/-- If `((p : ℤ) ^ e) ∣ t` in `ℤ` and `y ≤ 2 * e * i`, then `((p : ℤ) ^ y) ∣ (t ^ 2) ^ i`. -/
theorem prime_pow_dvd_sq_pow_of_prime_pow_dvd {t : ℤ} {p e i y : ℕ}
    (hpe : ((p : ℤ) ^ e) ∣ t) (hy : y ≤ 2 * e * i) :
    ((p : ℤ) ^ y) ∣ (t ^ 2) ^ i := by
  have hsq : ((p : ℤ) ^ (2 * e)) ∣ t ^ 2 := by
    rw [mul_comm 2 e, pow_mul]
    exact pow_dvd_pow_of_dvd hpe 2
  have hpow : ((p : ℤ) ^ (2 * e * i)) ∣ (t ^ 2) ^ i := by
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd hsq i
  exact dvd_trans (pow_dvd_pow (p : ℤ) hy) hpow

/-- If `((p : ℤ) ^ e) ∣ t` in `ℤ` and `y ≤ 2 * e * i`, then
`(t ^ 2) ^ i ≡ 0 [ZMOD (p : ℤ) ^ y]`. -/
theorem sq_pow_modEq_zero_of_prime_pow_dvd {t : ℤ} {p e i y : ℕ}
    (hpe : ((p : ℤ) ^ e) ∣ t) (hy : y ≤ 2 * e * i) :
    (t ^ 2) ^ i ≡ 0 [ZMOD (p : ℤ) ^ y] := by
  rw [_root_.Int.modEq_zero_iff_dvd]
  exact prime_pow_dvd_sq_pow_of_prime_pow_dvd hpe hy

/-- If `((p : ℤ) ^ e) ∣ t` in `ℤ`, `i ≤ j`, and `y ≤ 2 * e * i`, then
`(t ^ 2) ^ i ≡ (t ^ 2) ^ j [ZMOD (p : ℤ) ^ y]`. -/
theorem sq_pow_modEq_of_prime_pow_dvd {t : ℤ} {p e i j y : ℕ}
    (hpe : ((p : ℤ) ^ e) ∣ t) (hij : i ≤ j) (hy : y ≤ 2 * e * i) :
    (t ^ 2) ^ i ≡ (t ^ 2) ^ j [ZMOD (p : ℤ) ^ y] := by
  have hi : (t ^ 2) ^ i ≡ 0 [ZMOD (p : ℤ) ^ y] := sq_pow_modEq_zero_of_prime_pow_dvd hpe hy
  have hj : (t ^ 2) ^ j ≡ 0 [ZMOD (p : ℤ) ^ y] :=
    sq_pow_modEq_zero_of_prime_pow_dvd hpe (le_trans hy (Nat.mul_le_mul_left (2 * e) hij))
  exact hi.trans hj.symm

end Int

namespace Nat

/-- For every odd prime `q > 2` and positive exponent `z ≥ 1`, Euler's totient satisfies
`(q ^ z).totient = 2 * (q ^ (z - 1) * (q - 1) / 2)`. -/
theorem totient_odd_prime_pow_eq_two_mul {q z : ℕ} (hq : q.Prime) (hq2 : 2 < q) (hz : 1 ≤ z) :
    (q ^ z).totient = 2 * (q ^ (z - 1) * (q - 1) / 2) := by
  rw [_root_.Nat.totient_prime_pow hq (by omega)]
  have hodd : Odd q := hq.odd_of_ne_two (by omega)
  rcases hodd with ⟨k, hk⟩
  have hdvd : 2 ∣ q ^ (z - 1) * (q - 1) := by
    refine dvd_mul_of_dvd_right ?_ _
    exact ⟨k, by omega⟩
  exact (_root_.Nat.mul_div_cancel' hdvd).symm

end Nat

namespace Int

/-- If `q : ℕ` is an odd prime (`2 < q`) coprime to `t : ℤ` and `1 ≤ z`, then
`(t ^ 2) ^ (q ^ (z - 1) * (q - 1) / 2) ≡ 1 [ZMOD (q : ℤ) ^ z]`. -/
theorem sq_pow_totient_div_two_modEq_one {t : ℤ} {q z : ℕ}
    (hq : q.Prime) (hq2 : 2 < q) (hcop : IsCoprime (q : ℤ) t) (hz : 1 ≤ z) :
    (t ^ 2) ^ (q ^ (z - 1) * (q - 1) / 2) ≡ 1 [ZMOD (q : ℤ) ^ z] := by
  have hcop_qz : IsCoprime (((q ^ z : ℕ) : ℤ)) t := by
    push_cast
    exact hcop.pow_left
  let u : (_root_.ZMod (q ^ z))ˣ := _root_.ZMod.unitOfIsCoprime t hcop_qz.symm
  have htot := Nat.totient_odd_prime_pow_eq_two_mul hq hq2 hz
  have hpow : u ^ (q ^ z).totient = 1 := _root_.ZMod.pow_totient u
  have hpow_val : (t : _root_.ZMod (q ^ z)) ^ (q ^ z).totient = 1 := by
    have hcongr := congr_arg (Units.val : (_root_.ZMod (q ^ z))ˣ → _root_.ZMod (q ^ z)) hpow
    rwa [Units.val_pow_eq_pow_val, Units.val_one, _root_.ZMod.coe_unitOfIsCoprime] at hcongr
  rw [htot, pow_mul] at hpow_val
  have hcast : (((t ^ 2) ^ (q ^ (z - 1) * (q - 1) / 2) : ℤ) : _root_.ZMod (q ^ z)) =
      ((1 : ℤ) : _root_.ZMod (q ^ z)) := by
    push_cast
    exact hpow_val
  rw [_root_.ZMod.intCast_eq_intCast_iff] at hcast
  push_cast at hcast
  exact hcast

/-- If `q : ℕ` is an odd prime (`2 < q`) coprime to `t : ℤ`, `1 ≤ z`, `i ≤ j`, and
`(q ^ (z - 1) * (q - 1) / 2) ∣ (j - i)`, then `(t ^ 2) ^ i ≡ (t ^ 2) ^ j [ZMOD (q : ℤ) ^ z]`. -/
theorem sq_pow_modEq_of_totient_div_two_dvd_sub {t : ℤ} {q z i j : ℕ}
    (hq : q.Prime) (hq2 : 2 < q) (hcop : IsCoprime (q : ℤ) t) (hz : 1 ≤ z)
    (hij : i ≤ j) (hdvd : (q ^ (z - 1) * (q - 1) / 2) ∣ (j - i)) :
    (t ^ 2) ^ i ≡ (t ^ 2) ^ j [ZMOD (q : ℤ) ^ z] := by
  rcases hdvd with ⟨c, hc⟩
  have h1 := (sq_pow_totient_div_two_modEq_one hq hq2 hcop hz).pow c
  rw [← pow_mul, ← hc, one_pow] at h1
  have hmul : (t ^ 2) ^ i * 1 ≡ (t ^ 2) ^ i * (t ^ 2) ^ (j - i) [ZMOD (q : ℤ) ^ z] :=
    _root_.Int.ModEq.rfl.mul h1.symm
  rwa [mul_one, ← pow_add, _root_.Nat.add_sub_of_le hij] at hmul

end Int

end PrimePowTotientCongruences

end PaperLib

end
