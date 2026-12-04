module

public import Mathlib.Data.EReal.Basic

import TauCeti.Data.EReal.Quantale

/-!
# Natural-Number Level Sets, Monotone Thresholds, and Shift Formulas in `EReal`

This module analyzes `sInf` and `sSup` of subsets of `EReal` cut out by natural-number predicates
`P : ℕ → Prop`, establishing the well-ordering dichotomy between attained minimum and `⊤`,
top/bottom boundary characterizations, monotonicity in `P`, unconditional `+ n` and `+ 1` shift
identities, and exact non-strict and strict threshold recovery for general, monotone, and antitone
predicates. All results are proved under standard Lean axioms.

## Main results

* `PaperLib.EReal.sInf_natCast_eq_coe_or_eq_top`: well-ordering dichotomy for
  `sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)}`.
* `PaperLib.EReal.sInf_natCast_eq_top_iff`, `PaperLib.EReal.sInf_natCast_ne_top_iff`,
  `PaperLib.EReal.sInf_natCast_lt_top_iff`, `PaperLib.EReal.sInf_natCast_nonneg`,
  `PaperLib.EReal.sInf_natCast_ne_bot`: boundary and nonnegativity properties of natural-number
  infima in `EReal`.
* `PaperLib.EReal.sSup_natCast_eq_bot_iff`, `PaperLib.EReal.sSup_natCast_ne_bot_iff`,
  `PaperLib.EReal.bot_lt_sSup_natCast_iff`, `PaperLib.EReal.sSup_natCast_eq_top_iff`: bottom and
  top characterizations for natural-number suprema in `EReal`.
* `PaperLib.EReal.sInf_natCast_le_sInf_natCast`, `PaperLib.EReal.sSup_natCast_le_sSup_natCast`,
  `PaperLib.EReal.sInf_natCast_le_sSup_natCast`: predicate monotonicity/antitonicity and
  nonempty `sInf ≤ sSup` comparison.
* `PaperLib.EReal.sInf_natCast_add`, `PaperLib.EReal.sInf_natCast_add_one`,
  `PaperLib.EReal.sSup_natCast_add`, `PaperLib.EReal.sSup_natCast_add_one`: unconditional `+ n`
  and `+ 1` translation identities for natural-number infima and suprema in `EReal`.
* `PaperLib.EReal.sInf_natCast_le_natCast_iff`, `PaperLib.EReal.natCast_le_sInf_natCast_iff`,
  `PaperLib.EReal.sInf_natCast_le_natCast_iff_of_monotone`,
  `PaperLib.EReal.natCast_le_sSup_natCast_iff`, `PaperLib.EReal.sSup_natCast_le_natCast_iff`,
  `PaperLib.EReal.natCast_le_sSup_natCast_iff_of_antitone`,
  `PaperLib.EReal.sInf_natCast_lt_natCast_iff`, `PaperLib.EReal.natCast_lt_sInf_natCast_iff`,
  `PaperLib.EReal.natCast_lt_sSup_natCast_iff`, `PaperLib.EReal.sSup_natCast_lt_natCast_iff`:
  non-strict and strict threshold equivalences for general, monotone, and antitone predicates on
  `ℕ`.

## References

* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), McGraw-Hill Book Company, Ch. 1
  (Extended Real Number System), ISBN 0-07-100276-6.
* [B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*][davey_priestley] (2002),
  Cambridge University Press, Ch. 2 (Lattices and Complete Lattices), doi:10.1017/cbo9780511809088,
  ISBN 0-521-78451-4, MR1902334.

## Tags

EReal, natCast, sInf, sSup, monotone, antitone, threshold
-/

public section

namespace PaperLib.EReal

open _root_.EReal

section InfBoundariesAndShifts

/-- Well-ordering dichotomy for a natural-number infimum in `EReal`: either `P` holds for a least
natural number `n` and the infimum equals `(n : EReal)`, or `P` never holds and the infimum is `⊤`.
-/
theorem sInf_natCast_eq_coe_or_eq_top (P : ℕ → Prop) :
    (∃ n : ℕ, P n ∧ (∀ m : ℕ, P m → n ≤ m) ∧
      sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} = (n : EReal)) ∨
    ((∀ k : ℕ, ¬ P k) ∧ sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} = ⊤) := by
  by_cases h : ∃ k : ℕ, P k
  · classical
    refine Or.inl ⟨Nat.find h, Nat.find_spec h, fun m hm ↦ Nat.find_min' h hm, ?_⟩
    apply le_antisymm
    · exact sInf_le ⟨Nat.find h, Nat.find_spec h, rfl⟩
    · refine le_sInf ?_
      rintro _ ⟨k, hk, rfl⟩
      exact natCast_le_iff.2 (Nat.find_min' h hk)
  · push Not at h
    refine Or.inr ⟨h, ?_⟩
    rw [sInf_eq_top]
    rintro _ ⟨k, hk, rfl⟩
    exact (h k hk).elim

/-- The `EReal` infimum over `{k : ℕ | P k}` equals `⊤` if and only if `P` holds nowhere. -/
theorem sInf_natCast_eq_top_iff (P : ℕ → Prop) :
    sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} = ⊤ ↔ ∀ k : ℕ, ¬ P k := by
  rcases sInf_natCast_eq_coe_or_eq_top P with ⟨n, hn, _, hEq⟩ | ⟨hno, hEq⟩
  · rw [hEq]
    exact ⟨fun h ↦ (natCast_ne_top n h).elim, fun h ↦ (h n hn).elim⟩
  · exact ⟨fun _ ↦ hno, fun _ ↦ hEq⟩

/-- The `EReal` infimum over `{k : ℕ | P k}` is not `⊤` if and only if `P` holds for some `k`. -/
theorem sInf_natCast_ne_top_iff (P : ℕ → Prop) :
    sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ≠ ⊤ ↔ ∃ k : ℕ, P k := by
  rw [ne_eq, sInf_natCast_eq_top_iff, not_forall]
  simp only [not_not]

/-- The `EReal` infimum over `{k : ℕ | P k}` is strictly less than `⊤` if and only if `P` holds
for some `k`. -/
theorem sInf_natCast_lt_top_iff (P : ℕ → Prop) :
    sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} < ⊤ ↔ ∃ k : ℕ, P k :=
  lt_top_iff_ne_top.trans (sInf_natCast_ne_top_iff P)

/-- The `EReal` infimum of any set of natural numbers is nonnegative. -/
theorem sInf_natCast_nonneg (P : ℕ → Prop) :
    (0 : EReal) ≤ sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} := by
  refine le_sInf ?_
  rintro _ ⟨k, _, rfl⟩
  rw [← coe_coe_eq_natCast]
  exact _root_.EReal.coe_nonneg.2 (Nat.cast_nonneg k)

/-- The `EReal` infimum of any set of natural numbers is never `⊥`. -/
theorem sInf_natCast_ne_bot (P : ℕ → Prop) :
    sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ≠ ⊥ :=
  ne_bot_of_le_ne_bot zero_ne_bot (sInf_natCast_nonneg P)

/-- The `EReal` infimum over `{k : ℕ | P k}` is antitone with respect to pointwise implication
on predicates `P`. -/
theorem sInf_natCast_le_sInf_natCast {P Q : ℕ → Prop} (h : ∀ k : ℕ, Q k → P k) :
    sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ≤
      sInf {x : EReal | ∃ k : ℕ, Q k ∧ x = (k : EReal)} := by
  refine le_sInf ?_
  rintro _ ⟨k, hk, rfl⟩
  exact sInf_le ⟨k, h k hk, rfl⟩

/-- Shifting each natural-number witness by `+ n` shifts the `EReal` infimum by `+(n : EReal)`
unconditionally (including when `P` is empty, where both sides equal `⊤`). -/
theorem sInf_natCast_add (P : ℕ → Prop) (n : ℕ) :
    sInf {x : EReal | ∃ k : ℕ, P k ∧ x = ((k + n : ℕ) : EReal)} =
      sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} + (n : EReal) := by
  rcases sInf_natCast_eq_coe_or_eq_top P with ⟨m, hm, hmin, hEq⟩ | ⟨hno, hEq⟩
  · rw [hEq, ← Nat.cast_add]
    apply le_antisymm
    · exact sInf_le ⟨m, hm, rfl⟩
    · refine le_sInf ?_
      rintro _ ⟨k, hk, rfl⟩
      exact natCast_le_iff.2 (Nat.add_le_add_right (hmin k hk) n)
  · rw [hEq, top_add_of_ne_bot (natCast_ne_bot n), sInf_eq_top]
    rintro _ ⟨k, hk, rfl⟩
    exact (hno k hk).elim

/-- Shifting each natural-number witness by `+ 1` shifts the `EReal` infimum by `+ 1`. -/
theorem sInf_natCast_add_one (P : ℕ → Prop) :
    sInf {x : EReal | ∃ k : ℕ, P k ∧ x = ((k + 1 : ℕ) : EReal)} =
      sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} + 1 := by
  simpa only [Nat.cast_one] using sInf_natCast_add P 1

end InfBoundariesAndShifts

section SupBoundariesAndShifts

/-- The `EReal` supremum over `{k : ℕ | P k}` equals `⊥` if and only if `P` holds nowhere. -/
theorem sSup_natCast_eq_bot_iff (P : ℕ → Prop) :
    sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} = ⊥ ↔ ∀ k : ℕ, ¬ P k := by
  rw [sSup_eq_bot]
  constructor
  · intro h k hk
    exact natCast_ne_bot k (h (k : EReal) ⟨k, hk, rfl⟩)
  · rintro h _ ⟨k, hk, rfl⟩
    exact (h k hk).elim

/-- The `EReal` supremum over `{k : ℕ | P k}` is not `⊥` if and only if `P` holds for some `k`. -/
theorem sSup_natCast_ne_bot_iff (P : ℕ → Prop) :
    sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ≠ ⊥ ↔ ∃ k : ℕ, P k := by
  rw [ne_eq, sSup_natCast_eq_bot_iff, not_forall]
  simp only [not_not]

/-- The `EReal` supremum over `{k : ℕ | P k}` is strictly greater than `⊥` if and only if `P`
holds for some `k`. -/
theorem bot_lt_sSup_natCast_iff (P : ℕ → Prop) :
    ⊥ < sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ↔ ∃ k : ℕ, P k :=
  bot_lt_iff_ne_bot.trans (sSup_natCast_ne_bot_iff P)

/-- The `EReal` supremum over `{k : ℕ | P k}` is monotone with respect to pointwise implication
on predicates `P`. -/
theorem sSup_natCast_le_sSup_natCast {P Q : ℕ → Prop} (h : ∀ k : ℕ, P k → Q k) :
    sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ≤
      sSup {x : EReal | ∃ k : ℕ, Q k ∧ x = (k : EReal)} := by
  refine sSup_le ?_
  rintro _ ⟨k, hk, rfl⟩
  exact le_sSup ⟨k, h k hk, rfl⟩

/-- Whenever `P` holds for at least one natural number, its `EReal` infimum is at most its
`EReal` supremum. -/
theorem sInf_natCast_le_sSup_natCast {P : ℕ → Prop} (h : ∃ k : ℕ, P k) :
    sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ≤
      sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} := by
  obtain ⟨k, hk⟩ := h
  have hmem : (k : EReal) ∈ {x : EReal | ∃ m : ℕ, P m ∧ x = (m : EReal)} := ⟨k, hk, rfl⟩
  exact (sInf_le hmem).trans (le_sSup hmem)

/-- The `EReal` supremum over `{k : ℕ | P k}` is at most `(N : EReal)` if and only if every `k`
satisfying `P k` satisfies `k ≤ N`. -/
theorem sSup_natCast_le_natCast_iff {P : ℕ → Prop} {N : ℕ} :
    sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ≤ (N : EReal) ↔ ∀ k : ℕ, P k → k ≤ N := by
  constructor
  · intro hs k hk
    have hmem : (k : EReal) ∈ {x : EReal | ∃ m : ℕ, P m ∧ x = (m : EReal)} := ⟨k, hk, rfl⟩
    exact natCast_le_iff.1 ((le_sSup hmem).trans hs)
  · intro h
    refine sSup_le ?_
    rintro _ ⟨k, hk, rfl⟩
    exact natCast_le_iff.2 (h k hk)

/-- The `EReal` supremum over `{k : ℕ | P k}` equals `⊤` if and only if `P` holds for arbitrarily
large natural numbers. -/
theorem sSup_natCast_eq_top_iff (P : ℕ → Prop) :
    sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} = ⊤ ↔
      ∀ N : ℕ, ∃ k : ℕ, P k ∧ N ≤ k := by
  constructor
  · intro hs N
    by_contra! h
    have hle : sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ≤ (N : EReal) :=
      sSup_natCast_le_natCast_iff.2 fun k hk ↦ (h k hk).le
    rw [hs, top_le_iff] at hle
    exact natCast_ne_top N hle
  · intro h
    rw [eq_top_iff_forall_lt]
    intro y
    obtain ⟨N, hN⟩ := exists_nat_gt y
    obtain ⟨k, hk, hNk⟩ := h N
    have hyN : (y : EReal) < (N : EReal) := by
      rw [← coe_coe_eq_natCast]
      exact _root_.EReal.coe_lt_coe_iff.2 hN
    exact hyN.trans_le ((natCast_le_iff.2 hNk).trans (le_sSup ⟨k, hk, rfl⟩))

/-- Shifting each natural-number witness by `+ n` shifts the `EReal` supremum by `+(n : EReal)`
unconditionally (including when `P` is empty, where both sides equal `⊥`). -/
theorem sSup_natCast_add (P : ℕ → Prop) (n : ℕ) :
    sSup {x : EReal | ∃ k : ℕ, P k ∧ x = ((k + n : ℕ) : EReal)} =
      sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} + (n : EReal) := by
  rw [sSup_add_distrib]
  apply le_antisymm
  · refine sSup_le ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [Nat.cast_add]
    exact le_iSup₂_of_le (k : EReal) ⟨k, hk, rfl⟩ le_rfl
  · refine iSup₂_le ?_
    rintro _ ⟨k, hk, rfl⟩
    rw [← Nat.cast_add]
    exact le_sSup ⟨k, hk, rfl⟩

/-- Shifting each natural-number witness by `+ 1` shifts the `EReal` supremum by `+ 1`. -/
theorem sSup_natCast_add_one (P : ℕ → Prop) :
    sSup {x : EReal | ∃ k : ℕ, P k ∧ x = ((k + 1 : ℕ) : EReal)} =
      sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} + 1 := by
  simpa only [Nat.cast_one] using sSup_natCast_add P 1

end SupBoundariesAndShifts

section Thresholds

/-- The `EReal` infimum over `{k : ℕ | P k}` is at most `(N : EReal)` if and only if `P k` holds
for some `k ≤ N`. -/
theorem sInf_natCast_le_natCast_iff {P : ℕ → Prop} {N : ℕ} :
    sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ≤ (N : EReal) ↔ ∃ k ≤ N, P k := by
  rcases sInf_natCast_eq_coe_or_eq_top P with ⟨n, hn, hmin, hEq⟩ | ⟨hno, hEq⟩
  · rw [hEq, natCast_le_iff]
    exact ⟨fun h ↦ ⟨n, h, hn⟩, fun ⟨k, hkN, hk⟩ ↦ (hmin k hk).trans hkN⟩
  · rw [hEq]
    exact ⟨fun h ↦ (natCast_ne_top N (top_le_iff.1 h)).elim,
      fun ⟨k, _, hk⟩ ↦ (hno k hk).elim⟩

/-- `(N : EReal)` is at most the `EReal` infimum over `{k : ℕ | P k}` if and only if every `k`
satisfying `P k` satisfies `N ≤ k`. -/
theorem natCast_le_sInf_natCast_iff {P : ℕ → Prop} {N : ℕ} :
    (N : EReal) ≤ sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ↔ ∀ k : ℕ, P k → N ≤ k := by
  constructor
  · intro h k hk
    exact natCast_le_iff.1 (h.trans (sInf_le ⟨k, hk, rfl⟩))
  · intro h
    refine le_sInf ?_
    rintro _ ⟨k, hk, rfl⟩
    exact natCast_le_iff.2 (h k hk)

/-- For a monotone predicate `P : ℕ → Prop`, the `EReal` infimum over `{k : ℕ | P k}` is at most
`(N : EReal)` if and only if `P N` holds. -/
theorem sInf_natCast_le_natCast_iff_of_monotone {P : ℕ → Prop} (hP : Monotone P) (N : ℕ) :
    sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ≤ (N : EReal) ↔ P N := by
  rw [sInf_natCast_le_natCast_iff]
  exact ⟨fun ⟨k, hkN, hk⟩ ↦ hP hkN hk, fun hN ↦ ⟨N, le_rfl, hN⟩⟩

/-- `(N : EReal)` is at most the `EReal` supremum over `{k : ℕ | P k}` if and only if `P k` holds
for some `k` with `N ≤ k`. -/
theorem natCast_le_sSup_natCast_iff {P : ℕ → Prop} {N : ℕ} :
    (N : EReal) ≤ sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ↔
      ∃ k : ℕ, N ≤ k ∧ P k := by
  constructor
  · intro h
    by_contra! hno
    cases N with
    | zero =>
      have hbot : sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} = ⊥ :=
        (sSup_natCast_eq_bot_iff P).2 fun k ↦ hno k (Nat.zero_le k)
      rw [hbot, Nat.cast_zero, le_bot_iff] at h
      exact zero_ne_bot h
    | succ m =>
      have hle : sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ≤ (m : EReal) :=
        sSup_natCast_le_natCast_iff.2 fun k hk ↦
          Nat.lt_succ_iff.1 (lt_of_not_ge fun hmk ↦ hno k hmk hk)
      exact Nat.not_succ_le_self m (natCast_le_iff.1 (h.trans hle))
  · rintro ⟨k, hNk, hk⟩
    exact (natCast_le_iff.2 hNk).trans (le_sSup ⟨k, hk, rfl⟩)

/-- For an antitone predicate `P : ℕ → Prop`, `(N : EReal)` is at most the `EReal` supremum over
`{k : ℕ | P k}` if and only if `P N` holds. -/
theorem natCast_le_sSup_natCast_iff_of_antitone {P : ℕ → Prop} (hP : Antitone P) (N : ℕ) :
    (N : EReal) ≤ sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ↔ P N := by
  rw [natCast_le_sSup_natCast_iff]
  exact ⟨fun ⟨k, hNk, hk⟩ ↦ hP hNk hk, fun hN ↦ ⟨N, le_rfl, hN⟩⟩

/-- `(N : EReal)` is strictly less than the `EReal` infimum over `{k : ℕ | P k}` if and only if
every `k` satisfying `P k` satisfies `N < k`. -/
theorem natCast_lt_sInf_natCast_iff {P : ℕ → Prop} {N : ℕ} :
    (N : EReal) < sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ↔ ∀ k : ℕ, P k → N < k := by
  rw [← not_le, sInf_natCast_le_natCast_iff]
  constructor
  · intro h k hk
    exact lt_of_not_ge fun hle ↦ h ⟨k, hle, hk⟩
  · rintro h ⟨k, hle, hk⟩
    exact (h k hk).not_ge hle

/-- The `EReal` infimum over `{k : ℕ | P k}` is strictly less than `(N : EReal)` if and only if
`P k` holds for some `k < N`. -/
theorem sInf_natCast_lt_natCast_iff {P : ℕ → Prop} {N : ℕ} :
    sInf {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} < (N : EReal) ↔ ∃ k < N, P k := by
  rw [← not_le, natCast_le_sInf_natCast_iff]
  constructor
  · intro h
    push Not at h
    rcases h with ⟨k, hk, hkN⟩
    exact ⟨k, hkN, hk⟩
  · rintro ⟨k, hkN, hk⟩ h
    exact hkN.not_ge (h k hk)

/-- `(N : EReal)` is strictly less than the `EReal` supremum over `{k : ℕ | P k}` if and only if
`P k` holds for some `k` with `N < k`. -/
theorem natCast_lt_sSup_natCast_iff {P : ℕ → Prop} {N : ℕ} :
    (N : EReal) < sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} ↔
      ∃ k : ℕ, N < k ∧ P k := by
  rw [← not_le, sSup_natCast_le_natCast_iff]
  constructor
  · intro h
    push Not at h
    rcases h with ⟨k, hk, hNk⟩
    exact ⟨k, hNk, hk⟩
  · rintro ⟨k, hNk, hk⟩ h
    exact hNk.not_ge (h k hk)

/-- The `EReal` supremum over `{k : ℕ | P k}` is strictly less than `(N : EReal)` if and only if
every `k` satisfying `P k` satisfies `k < N` (holding unconditionally at `N = 0` because
`sSup ∅ = ⊥ < 0`). -/
theorem sSup_natCast_lt_natCast_iff {P : ℕ → Prop} {N : ℕ} :
    sSup {x : EReal | ∃ k : ℕ, P k ∧ x = (k : EReal)} < (N : EReal) ↔ ∀ k : ℕ, P k → k < N := by
  rw [← not_le, natCast_le_sSup_natCast_iff]
  constructor
  · intro h k hk
    exact lt_of_not_ge fun hle ↦ h ⟨k, hle, hk⟩
  · rintro h ⟨k, hle, hk⟩
    exact (h k hk).not_ge hle

end Thresholds

section Witnesses

-- Sharp empty-predicate boundary witness in `EReal`: for the empty downward-closed predicate
-- `fun _ : ℕ ↦ False`, the `EReal` supremum equals `⊥` and therefore fails `(0 : EReal) ≤ sSup …`,
-- so `PaperLib.EReal.natCast_le_sSup_natCast_iff_of_antitone` needs no nonemptiness hypothesis at
-- `0`.
example :
    sSup {x : EReal | ∃ k : ℕ, False ∧ x = (k : EReal)} = ⊥ ∧
      ¬ ((0 : EReal) ≤ sSup {x : EReal | ∃ k : ℕ, False ∧ x = (k : EReal)}) := by
  have hbot : sSup {x : EReal | ∃ k : ℕ, False ∧ x = (k : EReal)} = ⊥ :=
    (sSup_natCast_eq_bot_iff fun _ ↦ False).2 fun _ h ↦ h
  exact ⟨hbot, by rw [hbot, le_bot_iff]; exact zero_ne_bot⟩

-- Non-vacuous threshold witnesses for nontrivial monotone and antitone predicates on `ℕ`.
example :
    sInf {x : EReal | ∃ k : ℕ, (3 ≤ k) ∧ x = (k : EReal)} ≤ (3 : EReal) ∧
      ¬ (sInf {x : EReal | ∃ k : ℕ, (3 ≤ k) ∧ x = (k : EReal)} ≤ (2 : EReal)) := by
  have hmono : Monotone (fun k : ℕ ↦ 3 ≤ k) := fun _ _ h h3 ↦ h3.trans h
  refine ⟨?_, fun h ↦ ?_⟩
  · simpa only [Nat.cast_ofNat] using (sInf_natCast_le_natCast_iff_of_monotone hmono 3).2 le_rfl
  · have h2 : 3 ≤ 2 := (sInf_natCast_le_natCast_iff_of_monotone hmono 2).1 (by
      simpa only [Nat.cast_ofNat] using h)
    omega

example :
    (3 : EReal) ≤ sSup {x : EReal | ∃ k : ℕ, (k ≤ 3) ∧ x = (k : EReal)} ∧
      ¬ ((4 : EReal) ≤ sSup {x : EReal | ∃ k : ℕ, (k ≤ 3) ∧ x = (k : EReal)}) := by
  have hanti : Antitone (fun k : ℕ ↦ k ≤ 3) := fun _ _ h h3 ↦ h.trans h3
  refine ⟨?_, fun h ↦ ?_⟩
  · simpa only [Nat.cast_ofNat] using (natCast_le_sSup_natCast_iff_of_antitone hanti 3).2 le_rfl
  · have h4 : 4 ≤ 3 := (natCast_le_sSup_natCast_iff_of_antitone hanti 4).1 (by
      simpa only [Nat.cast_ofNat] using h)
    omega

end Witnesses

end PaperLib.EReal

end
