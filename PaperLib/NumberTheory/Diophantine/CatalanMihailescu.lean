module

public import PaperLib.Meta.Megatheorem
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.Set.Insert

import PaperLib.NumberTheory.Diophantine.ConsecutivePowers
import Mathlib.Tactic.NormNum.Prime

import PaperLib.NumberTheory.ExponentialEquation.Catalan

/-!
# Catalan's Conjecture and Mihăilescu's Theorem (`CatalanMihailescu`)

This module records Preda Mihăilescu's theorem (2004) resolving Catalan's conjecture (1844) as a
canonical `PaperLib` missing-pillar `megatheorem`, together with standard Lean axioms
proper-power carriers,
standard `@[megatheorem_corollary]` formulations over `ℕ` and `ℤ`, unconditional standard Lean
axioms base-2
and square cases, and hypothesis-sharpness counterexamples:

1. **Proper perfect powers** (`Nat.IsProperPower`, `Nat.properPowers`): the canonical predicate
   `∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ x = m ^ n` and set `{m ^ n | m ≥ 2, n ≥ 2}` of proper powers, with
   lower bounds, non-proper-power criteria for small numbers and primes, exponent uniqueness for
   `8 = 2 ^ 3` and `9 = 3 ^ 2`, and the non-uniqueness witness `64 = 2 ^ 6 = 4 ^ 3 = 8 ^ 2`.
2. **Canonical megatheorem pillar** (`Nat.catalanMihailescu`, Mihăilescu 2004): for natural numbers
   `a, m, b, n ≥ 2`, if `a ^ m + 1 = b ^ n`, then `(a, m, b, n) = (2, 3, 3, 2)`.
3. **Standard corollaries over `ℕ` and `ℤ`** (`Nat.catalanMihailescu_iff`,
   `Nat.catalanMihailescu_sub_eq_one_iff`, `Nat.catalanMihailescu_abs_sub_eq_one_iff`,
   `Nat.catalanMihailescu_abs_sub_eq_one_set_iff`, `Nat.IsProperPower.abs_sub_eq_one_iff`,
   `Nat.properPowers_abs_sub_eq_one_iff`, `Int.catalanMihailescu_of_two_le`,
   `Int.catalanMihailescu_natAbs`, `Int.catalanMihailescu_natAbs_sub_eq_one_iff`), all tagged
   `@[megatheorem_corollary]`, including the exact set-equality formulation on `Nat.properPowers`:
   for `a, b ∈ {m ^ n | m ≥ 2, n ≥ 2}`, `|a - b| = 1 ↔ {a, b} = {2 ^ 3, 3 ^ 2}`.
4. **Unmarked base cases (under standard Lean axioms), sharpness counterexamples, and
   intended-domain witnesses**:
   unconditional base-2 consecutive-power classifications (`Nat.catalan_two_left`,
   `Nat.catalan_two_right`, `Nat.two_pow_abs_sub_pow_eq_one_set_iff`) proved via Zsigmondy's
   theorem in `PaperLib.NumberTheory.Diophantine.ConsecutivePowers`, elementary consecutive
   square impossibility (`Nat.sq_add_one_ne_sq`), sharpness witnesses for dropping each `≥ 2` bound
   or integer positivity (`Nat.exists_catalan_solution_of_left_exp_eq_one`,
   `Nat.forall_two_le_exists_catalan_right_exp_eq_one`, `Nat.catalan_right_exp_one_witness`,
   `Nat.catalan_zero_one_eq`, `Nat.exists_catalan_small_base_witness`,
   `Int.catalan_neg_base_witness`), and concrete proper-power witnesses
   (`Nat.properPowers_eight_nine_abs_sub`, `Nat.properPowers_sixteen_twentySeven_abs_sub`).

## Main declarations

- `Nat.IsProperPower`, `Nat.isProperPower_def`, `Nat.isProperPower_iff`, `Nat.properPowers`,
  `Nat.properPowers_def`, `Nat.mem_properPowers_iff`, `Nat.mem_properPowers_iff_exists`,
  `Nat.IsProperPower.four_le`, `Nat.IsProperPower.pos`, `Nat.IsProperPower.ne_zero`,
  `Nat.IsProperPower.ne_one`, `Nat.not_isProperPower_of_lt_four`, `Nat.not_isProperPower_zero`,
  `Nat.not_isProperPower_one`, `Nat.not_isProperPower_two`, `Nat.not_isProperPower_three`,
  `Nat.not_isProperPower_six`, `Nat.not_isProperPower_prime`, `Nat.pow_isProperPower`,
  `Nat.pow_mem_properPowers`, `Nat.isProperPower_four`, `Nat.isProperPower_eight`,
  `Nat.isProperPower_nine`, `Nat.isProperPower_sixteen`, `Nat.eq_two_and_three_of_pow_eq_eight`,
  `Nat.eq_three_and_two_of_pow_eq_nine`, `Nat.exists_nonunique_properPower_repr`
- `Nat.catalanMihailescu`
- `Nat.catalanMihailescu_iff`, `Nat.catalanMihailescu_sub_eq_one_iff`,
  `Nat.catalanMihailescu_abs_sub_eq_one_iff`, `Nat.catalanMihailescu_abs_sub_eq_one_set_iff`,
  `Nat.IsProperPower.abs_sub_eq_one_iff`, `Nat.properPowers_abs_sub_eq_one_iff`,
  `Int.catalanMihailescu_of_two_le`, `Int.catalanMihailescu_natAbs`,
  `Int.catalanMihailescu_natAbs_sub_eq_one_iff`
- `Nat.catalan_two_left`, `Nat.catalan_two_right`, `Nat.two_pow_abs_sub_pow_eq_one_set_iff`,
  `Nat.sq_add_one_ne_sq`, `Nat.exists_catalan_solution_of_left_exp_eq_one`,
  `Nat.forall_two_le_exists_catalan_right_exp_eq_one`, `Nat.catalan_right_exp_one_witness`,
  `Nat.catalan_zero_one_eq`, `Nat.exists_catalan_small_base_witness`,
  `Int.catalan_neg_base_witness`, `Nat.properPowers_eight_nine_abs_sub`,
  `Nat.properPowers_sixteen_twentySeven_abs_sub`
-/

public section

namespace Nat

/-! ### 1. proper perfect powers (under standard Lean axioms)-/

/-- A natural number `x` is a **proper power** if `x = m ^ n` for some natural numbers `m ≥ 2` and
`n ≥ 2`. -/
@[expose] def IsProperPower (x : ℕ) : Prop :=
  ∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ x = m ^ n

/-- Definitional equality for `Nat.IsProperPower`. -/
lemma isProperPower_def (x : ℕ) :
    IsProperPower x = (∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ x = m ^ n) :=
  rfl

/-- Existential characterization of `Nat.IsProperPower`. -/
theorem isProperPower_iff {x : ℕ} :
    IsProperPower x ↔ ∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ x = m ^ n :=
  Iff.rfl

/-- The set `{m ^ n | m ≥ 2, n ≥ 2}` of proper perfect powers in `ℕ`. -/
@[expose] def properPowers : Set ℕ :=
  {x | IsProperPower x}

/-- Definitional equality for `Nat.properPowers`. -/
theorem properPowers_def : properPowers = {x | IsProperPower x} :=
  rfl

/-- Membership in `Nat.properPowers` is equivalent to `Nat.IsProperPower`. -/
@[simp, grind =]
theorem mem_properPowers_iff {x : ℕ} : x ∈ properPowers ↔ IsProperPower x :=
  Iff.rfl

/-- Explicit existential membership criterion for `Nat.properPowers`. -/
theorem mem_properPowers_iff_exists {x : ℕ} :
    x ∈ properPowers ↔ ∃ m n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ x = m ^ n :=
  Iff.rfl

/-- Every proper power is at least `4`. -/
theorem IsProperPower.four_le {x : ℕ} (hx : IsProperPower x) : 4 ≤ x := by
  rcases hx with ⟨m, n, hm, hn, rfl⟩
  calc 4 = 2 ^ 2 := by decide
    _ ≤ m ^ 2 := Nat.pow_le_pow_left hm 2
    _ ≤ m ^ n := Nat.pow_le_pow_right (by omega) hn

/-- Every proper power is strictly positive. -/
theorem IsProperPower.pos {x : ℕ} (hx : IsProperPower x) : 0 < x := by
  have h4 := hx.four_le
  omega

/-- Every proper power is nonzero. -/
theorem IsProperPower.ne_zero {x : ℕ} (hx : IsProperPower x) : x ≠ 0 := by
  have h4 := hx.four_le
  omega

/-- Every proper power is distinct from `1`. -/
theorem IsProperPower.ne_one {x : ℕ} (hx : IsProperPower x) : x ≠ 1 := by
  have h4 := hx.four_le
  omega

/-- No natural number strictly below `4` is a proper power. -/
theorem not_isProperPower_of_lt_four {x : ℕ} (hx : x < 4) : ¬ IsProperPower x :=
  fun h ↦ by
    have h4 := h.four_le
    omega

/-- `0` is not a proper power. -/
@[simp] theorem not_isProperPower_zero : ¬ IsProperPower 0 :=
  not_isProperPower_of_lt_four (by decide)

/-- `1` is not a proper power. -/
@[simp] theorem not_isProperPower_one : ¬ IsProperPower 1 :=
  not_isProperPower_of_lt_four (by decide)

/-- `2` is not a proper power. -/
@[simp] theorem not_isProperPower_two : ¬ IsProperPower 2 :=
  not_isProperPower_of_lt_four (by decide)

/-- `3` is not a proper power. -/
@[simp] theorem not_isProperPower_three : ¬ IsProperPower 3 :=
  not_isProperPower_of_lt_four (by decide)

/-- The composite number `6` is not a proper power. -/
theorem not_isProperPower_six : ¬ IsProperPower 6 := by
  rintro ⟨m, n, hm, hn, h6⟩
  by_cases hm3 : 3 ≤ m
  · have h9 : 9 ≤ m ^ n := calc
      9 = 3 ^ 2 := by decide
      _ ≤ m ^ 2 := Nat.pow_le_pow_left hm3 2
      _ ≤ m ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  · have hm2 : m = 2 := by omega
    subst hm2
    by_cases hn3 : 3 ≤ n
    · have h8 : 8 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn3
      omega
    · have hn2 : n = 2 := by omega
      subst hn2
      omega

/-- No prime number is a proper power. -/
theorem not_isProperPower_prime {p : ℕ} (hp : p.Prime) : ¬ IsProperPower p := by
  rintro ⟨m, n, hm, hn, hp_eq⟩
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 2 := ⟨n - 2, by omega⟩
  have hdvd : m ∣ p := ⟨m ^ (k + 1), by rw [hp_eq, pow_succ']⟩
  rcases hp.eq_one_or_self_of_dvd m hdvd with hm1 | hmp
  · omega
  · subst hmp
    have hlt : m < m ^ (k + 2) :=
      lt_of_le_of_lt (by simp) (Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < k + 2))
    omega

/-- Any power `m ^ n` with `m ≥ 2` and `n ≥ 2` is a proper power. -/
theorem pow_isProperPower {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : IsProperPower (m ^ n) :=
  ⟨m, n, hm, hn, rfl⟩

/-- Any power `m ^ n` with `m ≥ 2` and `n ≥ 2` belongs to `Nat.properPowers`. -/
theorem pow_mem_properPowers {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) : m ^ n ∈ properPowers :=
  pow_isProperPower hm hn

/-- `4 = 2 ^ 2` is a proper power. -/
theorem isProperPower_four : IsProperPower 4 := ⟨2, 2, by decide, by decide, by decide⟩

/-- `8 = 2 ^ 3` is a proper power. -/
theorem isProperPower_eight : IsProperPower 8 := ⟨2, 3, by decide, by decide, by decide⟩

/-- `9 = 3 ^ 2` is a proper power. -/
theorem isProperPower_nine : IsProperPower 9 := ⟨3, 2, by decide, by decide, by decide⟩

/-- `16 = 2 ^ 4` is a proper power. -/
theorem isProperPower_sixteen : IsProperPower 16 := ⟨2, 4, by decide, by decide, by decide⟩

/-- The proper power `8` admits the unique proper-power representation `2 ^ 3`. -/
theorem eq_two_and_three_of_pow_eq_eight {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : m ^ n = 8) :
    m = 2 ∧ n = 3 := by
  by_cases hm3 : 3 ≤ m
  · have h9 : 9 ≤ m ^ n := calc
      9 = 3 ^ 2 := by decide
      _ ≤ m ^ 2 := Nat.pow_le_pow_left hm3 2
      _ ≤ m ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  · have hm2 : m = 2 := by omega
    subst hm2
    exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 2) (show 2 ^ n = 2 ^ 3 by omega)⟩

/-- The proper power `9` admits the unique proper-power representation `3 ^ 2`. -/
theorem eq_three_and_two_of_pow_eq_nine {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n) (h : m ^ n = 9) :
    m = 3 ∧ n = 2 := by
  by_cases hm4 : 4 ≤ m
  · have h16 : 16 ≤ m ^ n := calc
      16 = 4 ^ 2 := by decide
      _ ≤ m ^ 2 := Nat.pow_le_pow_left hm4 2
      _ ≤ m ^ n := Nat.pow_le_pow_right (by omega) hn
    omega
  · interval_cases m
    · by_cases hn4 : 4 ≤ n
      · have h16 : 16 ≤ 2 ^ n := Nat.pow_le_pow_right (by decide : 0 < 2) hn4
        omega
      · interval_cases n <;> omega
    · exact ⟨rfl, Nat.pow_right_injective (by decide : 2 ≤ 3) (show 3 ^ n = 3 ^ 2 by omega)⟩

/-- Proper-power representations need not be unique in general: `64 = 2 ^ 6 = 4 ^ 3 = 8 ^ 2`. -/
theorem exists_nonunique_properPower_repr :
    ∃ x : ℕ, 2 ^ 6 = x ∧ 4 ^ 3 = x ∧ 8 ^ 2 = x :=
  ⟨64, by decide, by decide, by decide⟩

/-! ### 2. Canonical megatheorem pillar (Mihăilescu 2004) -/

/-- **Mihăilescu's Theorem (Catalan's Conjecture)** (Mihăilescu 2004): if `a, m, b, n` are natural
numbers with `a ≥ 2`, `m ≥ 2`, `b ≥ 2`, `n ≥ 2` satisfying `a ^ m + 1 = b ^ n`, then
`(a, m, b, n) = (2, 3, 3, 2)`. -/
@[megatheorem_corollary]
theorem catalanMihailescu {a m b n : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) (hb : 2 ≤ b) (hn : 2 ≤ n)
    (h : a ^ m + 1 = b ^ n) : a = 2 ∧ m = 3 ∧ b = 3 ∧ n = 2 :=
  have ⟨hb3, ha2, hn2, hm3⟩ := mihailescu_catalan hb ha hn hm h.symm
  ⟨ha2, hm3, hb3, hn2⟩

/-! ### 3. Corollaries over `ℕ` and `ℤ` -/

/-- Biconditional additive form of Mihăilescu's theorem on `ℕ`: for `a, m, b, n ≥ 2`,
`a ^ m + 1 = b ^ n` if and only if `(a, m, b, n) = (2, 3, 3, 2)`. -/
@[megatheorem_corollary]
theorem catalanMihailescu_iff {a m b n : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) (hb : 2 ≤ b)
    (hn : 2 ≤ n) :
    a ^ m + 1 = b ^ n ↔ a = 2 ∧ m = 3 ∧ b = 3 ∧ n = 2 := by
  refine ⟨catalanMihailescu ha hm hb hn, ?_⟩
  rintro ⟨rfl, rfl, rfl, rfl⟩
  decide

/-- Natural subtraction form of Mihăilescu's theorem (`b ^ n - a ^ m = 1`; safe against `ℕ`
truncation because `1 > 0`). -/
@[megatheorem_corollary]
theorem catalanMihailescu_sub_eq_one_iff {a m b n : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) (hb : 2 ≤ b)
    (hn : 2 ≤ n) :
    b ^ n - a ^ m = 1 ↔ a = 2 ∧ m = 3 ∧ b = 3 ∧ n = 2 := by
  have hiff : b ^ n - a ^ m = 1 ↔ a ^ m + 1 = b ^ n := by omega
  rw [hiff, catalanMihailescu_iff ha hm hb hn]

private lemma natAbs_sub_eq_one_iff' (x y : ℕ) :
    Int.natAbs ((x : ℤ) - (y : ℤ)) = 1 ↔ x + 1 = y ∨ y + 1 = x := by
  rw [Int.natAbs_eq_iff]
  constructor <;> (rintro (h | h) <;> [right; left] <;> omega)

/-- Symmetric absolute-difference form of Mihăilescu's theorem on exponents and bases: for
`m₁, n₁, m₂, n₂ ≥ 2`, `|m₁ ^ n₁ - m₂ ^ n₂| = 1` if and only if either
`(m₁, n₁, m₂, n₂) = (2, 3, 3, 2)` or `(m₁, n₁, m₂, n₂) = (3, 2, 2, 3)`. -/
@[megatheorem_corollary]
theorem catalanMihailescu_abs_sub_eq_one_iff {m₁ n₁ m₂ n₂ : ℕ}
    (hm₁ : 2 ≤ m₁) (hn₁ : 2 ≤ n₁) (hm₂ : 2 ≤ m₂) (hn₂ : 2 ≤ n₂) :
    Int.natAbs ((m₁ ^ n₁ : ℤ) - m₂ ^ n₂) = 1 ↔
      (m₁ = 2 ∧ n₁ = 3 ∧ m₂ = 3 ∧ n₂ = 2) ∨ (m₁ = 3 ∧ n₁ = 2 ∧ m₂ = 2 ∧ n₂ = 3) := by
  have hcast :
      Int.natAbs ((m₁ ^ n₁ : ℤ) - m₂ ^ n₂) =
        Int.natAbs (((m₁ ^ n₁ : ℕ) : ℤ) - ((m₂ ^ n₂ : ℕ) : ℤ)) := by
    push_cast; rfl
  rw [hcast, natAbs_sub_eq_one_iff', catalanMihailescu_iff hm₁ hn₁ hm₂ hn₂,
    catalanMihailescu_iff hm₂ hn₂ hm₁ hn₁]
  tauto

private lemma pair_set_eq_eight_nine_iff {α : Type*} {x y a b : α} (hab : a ≠ b) :
    ({x, y} : Set α) = {a, b} ↔ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  constructor
  · intro h
    have hx : x = a ∨ x = b := by
      have : x ∈ ({a, b} : Set α) := h ▸ Set.mem_insert x {y}
      simpa using this
    have hy : y = a ∨ y = b := by
      have : y ∈ ({a, b} : Set α) := h ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)
      simpa using this
    have ha' : a = x ∨ a = y := by
      have : a ∈ ({x, y} : Set α) := h.symm ▸ Set.mem_insert a {b}
      simpa using this
    have hb' : b = x ∨ b = y := by
      have : b ∈ ({x, y} : Set α) := h.symm ▸ Set.mem_insert_of_mem a (Set.mem_singleton b)
      simpa using this
    rcases hx with rfl | rfl
    · rcases hy with rfl | rfl
      · rcases hb' with hbx | hbx <;> exact False.elim (hab hbx.symm)
      · exact Or.inl ⟨rfl, rfl⟩
    · rcases hy with rfl | rfl
      · exact Or.inr ⟨rfl, rfl⟩
      · rcases ha' with hax | hax <;> exact False.elim (hab hax)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact Set.pair_comm x y

/-- Unordered set-equality form of Mihăilescu's theorem on exponents and bases: for
`m₁, n₁, m₂, n₂ ≥ 2`, `|m₁ ^ n₁ - m₂ ^ n₂| = 1` if and only if
`{m₁ ^ n₁, m₂ ^ n₂} = {2 ^ 3, 3 ^ 2}`. -/
@[megatheorem_corollary]
theorem catalanMihailescu_abs_sub_eq_one_set_iff {m₁ n₁ m₂ n₂ : ℕ}
    (hm₁ : 2 ≤ m₁) (hn₁ : 2 ≤ n₁) (hm₂ : 2 ≤ m₂) (hn₂ : 2 ≤ n₂) :
    Int.natAbs ((m₁ ^ n₁ : ℤ) - m₂ ^ n₂) = 1 ↔
      ({m₁ ^ n₁, m₂ ^ n₂} : Set ℕ) = {2 ^ 3, 3 ^ 2} := by
  rw [catalanMihailescu_abs_sub_eq_one_iff hm₁ hn₁ hm₂ hn₂,
    pair_set_eq_eight_nine_iff (by decide : (2 ^ 3 : ℕ) ≠ 3 ^ 2)]
  constructor
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, rfl⟩
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · obtain ⟨rfl, rfl⟩ := eq_two_and_three_of_pow_eq_eight hm₁ hn₁ h1
      obtain ⟨rfl, rfl⟩ := eq_three_and_two_of_pow_eq_nine hm₂ hn₂ h2
      exact Or.inl ⟨rfl, rfl, rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := eq_three_and_two_of_pow_eq_nine hm₁ hn₁ h1
      obtain ⟨rfl, rfl⟩ := eq_two_and_three_of_pow_eq_eight hm₂ hn₂ h2
      exact Or.inr ⟨rfl, rfl, rfl, rfl⟩

/-- Proper-power predicate form of Mihăilescu's theorem: if `a` and `b` are proper powers, then
`|a - b| = 1` if and only if `{a, b} = {2 ^ 3, 3 ^ 2}`. -/
@[megatheorem_corollary]
theorem IsProperPower.abs_sub_eq_one_iff {a b : ℕ} (ha : IsProperPower a) (hb : IsProperPower b) :
    Int.natAbs ((a : ℤ) - b) = 1 ↔ ({a, b} : Set ℕ) = {2 ^ 3, 3 ^ 2} := by
  rcases ha with ⟨m₁, n₁, hm₁, hn₁, rfl⟩
  rcases hb with ⟨m₂, n₂, hm₂, hn₂, rfl⟩
  simpa using catalanMihailescu_abs_sub_eq_one_set_iff hm₁ hn₁ hm₂ hn₂

/-- Set-membership form of Mihăilescu's theorem: if `a, b ∈ properPowers`, then
`|a - b| = 1` if and only if `{a, b} = {2 ^ 3, 3 ^ 2}`. -/
@[megatheorem_corollary]
theorem properPowers_abs_sub_eq_one_iff {a b : ℕ} (ha : a ∈ properPowers) (hb : b ∈ properPowers) :
    Int.natAbs ((a : ℤ) - b) = 1 ↔ ({a, b} : Set ℕ) = {2 ^ 3, 3 ^ 2} :=
  IsProperPower.abs_sub_eq_one_iff ha hb

end Nat

namespace Int

/-- Positive-integer form of Mihăilescu's theorem: for integers `a ≥ 2`, `b ≥ 2` and exponents
`m ≥ 2`, `n ≥ 2`, `a ^ m + 1 = b ^ n` implies `(a, m, b, n) = (2, 3, 3, 2)`. -/
@[megatheorem_corollary]
theorem catalanMihailescu_of_two_le {a b : ℤ} {m n : ℕ}
    (ha : 2 ≤ a) (hm : 2 ≤ m) (hb : 2 ≤ b) (hn : 2 ≤ n) (h : a ^ m + 1 = b ^ n) :
    a = 2 ∧ m = 3 ∧ b = 3 ∧ n = 2 := by
  lift a to ℕ using by omega
  lift b to ℕ using by omega
  have ha' : 2 ≤ a := by omega
  have hb' : 2 ≤ b := by omega
  have hnat : a ^ m + 1 = b ^ n := by exact_mod_cast h
  obtain ⟨rfl, rfl, rfl, rfl⟩ := Nat.catalanMihailescu ha' hm hb' hn hnat
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Signed-integer form of Mihăilescu's theorem: for integers `a, b` with `|a| ≥ 2`, `|b| ≥ 2` and
exponents `m ≥ 2`, `n ≥ 2`, `a ^ m + 1 = b ^ n` implies `a = 2`, `m = 3`, `b ∈ {3, -3}`, and
`n = 2` (accounting for the even-exponent sign symmetry `2 ^ 3 + 1 = (-3) ^ 2`). -/
@[megatheorem_corollary]
theorem catalanMihailescu_natAbs {a b : ℤ} {m n : ℕ}
    (ha : 2 ≤ a.natAbs) (hm : 2 ≤ m) (hb : 2 ≤ b.natAbs) (hn : 2 ≤ n)
    (h : a ^ m + 1 = b ^ n) :
    a = 2 ∧ m = 3 ∧ (b = 3 ∨ b = -3) ∧ n = 2 := by
  rcases le_or_gt 0 a with ha0 | ha_neg
  · have ha2 : 2 ≤ a := by omega
    have hbm_pos : 0 < b ^ n := by
      have : 0 ≤ a ^ m := pow_nonneg ha0 m
      linarith
    rcases le_or_gt 0 b with hb0 | hb_neg
    · have hb2 : 2 ≤ b := by omega
      obtain ⟨rfl, rfl, rfl, rfl⟩ := catalanMihailescu_of_two_le ha2 hm hb2 hn h
      exact ⟨rfl, rfl, Or.inl rfl, rfl⟩
    · rcases Nat.even_or_odd n with hn_even | hn_odd
      · have hneg : a ^ m + 1 = (-b) ^ n := by
          rw [hn_even.neg_pow]
          exact h
        have hb2 : 2 ≤ -b := by omega
        obtain ⟨rfl, rfl, hnb, rfl⟩ := catalanMihailescu_of_two_le ha2 hm hb2 hn hneg
        exact ⟨rfl, rfl, Or.inr (by omega), rfl⟩
      · exfalso
        have hb_pow_neg : b ^ n < 0 := Odd.pow_neg hn_odd hb_neg
        linarith
  · rcases Nat.even_or_odd m with hm_even | hm_odd
    · exfalso
      have hneg_a : (-a) ^ m + 1 = b ^ n := by
        rw [hm_even.neg_pow]
        exact h
      have ha2 : 2 ≤ -a := by omega
      have hbm_pos : 0 < b ^ n := by
        have : 0 ≤ (-a) ^ m := pow_nonneg (by omega) m
        linarith
      rcases le_or_gt 0 b with hb0 | hb_neg
      · have hb2 : 2 ≤ b := by omega
        obtain ⟨_, hm3, _, _⟩ := catalanMihailescu_of_two_le ha2 hm hb2 hn hneg_a
        subst hm3
        exact absurd hm_even (by decide)
      · rcases Nat.even_or_odd n with hn_even | hn_odd
        · have hneg_ab : (-a) ^ m + 1 = (-b) ^ n := by
            rw [hn_even.neg_pow]
            exact hneg_a
          have hb2 : 2 ≤ -b := by omega
          obtain ⟨_, hm3, _, _⟩ := catalanMihailescu_of_two_le ha2 hm hb2 hn hneg_ab
          subst hm3
          exact absurd hm_even (by decide)
        · have hb_pow_neg : b ^ n < 0 := Odd.pow_neg hn_odd hb_neg
          linarith
    · exfalso
      have ha_le : a ^ m ≤ -8 := by
        have h1 : 8 ≤ (-a) ^ m := calc
          8 = (2 : ℤ) ^ 3 := by decide
          _ ≤ (-a) ^ 3 := pow_le_pow_left₀ (by omega) (by omega : 2 ≤ -a) 3
          _ ≤ (-a) ^ m := pow_le_pow_right₀ (by omega : 1 ≤ -a) (by
            rcases hm_odd with ⟨k, rfl⟩
            omega)
        rw [hm_odd.neg_pow] at h1
        linarith
      have hbn_neg : b ^ n < 0 := by linarith
      rcases le_or_gt 0 b with hb0 | hb_neg
      · have : 0 ≤ b ^ n := pow_nonneg hb0 n
        linarith
      · rcases Nat.even_or_odd n with hn_even | hn_odd
        · have : 0 ≤ b ^ n := hn_even.pow_nonneg b
          linarith
        · have hsym : (-b) ^ n + 1 = (-a) ^ m := by
            rw [hn_odd.neg_pow, hm_odd.neg_pow]
            linarith
          have hb2 : 2 ≤ -b := by omega
          have ha2 : 2 ≤ -a := by omega
          obtain ⟨_, _, _, hm2⟩ := catalanMihailescu_of_two_le hb2 hn ha2 hm hsym
          rw [hm2] at hm_odd
          exact absurd hm_odd (by decide)

/-- Signed-integer unordered set form of Mihăilescu's theorem: for integers `a, b` with
`|a| ≥ 2`, `|b| ≥ 2` and exponents `m ≥ 2`, `n ≥ 2`, `|a ^ m - b ^ n| = 1` if and only if
`{a ^ m, b ^ n} = {2 ^ 3, 3 ^ 2}`. -/
@[megatheorem_corollary]
theorem catalanMihailescu_natAbs_sub_eq_one_iff {a b : ℤ} {m n : ℕ}
    (ha : 2 ≤ a.natAbs) (hm : 2 ≤ m) (hb : 2 ≤ b.natAbs) (hn : 2 ≤ n) :
    Int.natAbs (a ^ m - b ^ n) = 1 ↔ ({a ^ m, b ^ n} : Set ℤ) = {2 ^ 3, 3 ^ 2} := by
  constructor
  · intro h
    rw [Int.natAbs_eq_iff] at h
    rcases h with h1 | h1
    · have hadd : b ^ n + 1 = a ^ m := by omega
      obtain ⟨rfl, rfl, ha_cases, rfl⟩ := catalanMihailescu_natAbs hb hn ha hm hadd
      rcases ha_cases with rfl | rfl <;> exact Set.pair_comm (9 : ℤ) 8
    · have hadd : a ^ m + 1 = b ^ n := by omega
      obtain ⟨rfl, rfl, hb_cases, rfl⟩ := catalanMihailescu_natAbs ha hm hb hn hadd
      rcases hb_cases with rfl | rfl <;> rfl
  · intro hset
    have hmem : a ^ m ∈ ({2 ^ 3, 3 ^ 2} : Set ℤ) ∧ b ^ n ∈ ({2 ^ 3, 3 ^ 2} : Set ℤ) :=
      ⟨hset ▸ Set.mem_insert (a ^ m) {b ^ n},
        hset ▸ Set.mem_insert_of_mem (a ^ m) (Set.mem_singleton (b ^ n))⟩
    have h8 : (8 : ℤ) ∈ ({a ^ m, b ^ n} : Set ℤ) := hset.symm ▸ Set.mem_insert 8 {9}
    have h9 : (9 : ℤ) ∈ ({a ^ m, b ^ n} : Set ℤ) :=
      hset.symm ▸ Set.mem_insert_of_mem 8 (Set.mem_singleton 9)
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem h8 h9
    omega

end Int

/-! ### 4. Unmarked base cases (under standard Lean axioms), hypothesis-sharpness counterexamples,
  and witnesses -/

namespace Nat

/-- Unconditional standard Lean axioms base-`2` case on the left: if `b ≥ 2`, `n ≥ 2`, and
`2 ^ m + 1 = b ^ n`, then `(m, b, n) = (3, 3, 2)`. -/
theorem catalan_two_left {m b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n)
    (h : 2 ^ m + 1 = b ^ n) : m = 3 ∧ b = 3 ∧ n = 2 := by
  have hsub : b ^ n - 1 = 2 ^ m := Nat.sub_eq_of_eq_add h.symm
  obtain ⟨rfl, rfl, rfl⟩ := (pow_sub_one_eq_two_pow_iff hb hn).mp hsub
  exact ⟨rfl, rfl, rfl⟩

/-- Unconditional standard Lean axioms base-`2` case on the right: there are no natural numbers `a ≥
  2`,
`m ≥ 2` satisfying `a ^ m + 1 = 2 ^ n`. -/
theorem catalan_two_right {a m n : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) :
    a ^ m + 1 ≠ 2 ^ n :=
  pow_add_one_ne_two_pow ha hm

/-- Unconditional standard Lean axioms base-`2` set-equality form: for `u ≥ 2`, `y ≥ 2`, `v ≥ 2`,
`|2 ^ u - y ^ v| = 1` if and only if `{2 ^ u, y ^ v} = {2 ^ 3, 3 ^ 2}`. -/
theorem two_pow_abs_sub_pow_eq_one_set_iff {u y v : ℕ} (hu : 2 ≤ u) (hy : 2 ≤ y) (hv : 2 ≤ v) :
    Int.natAbs ((2 ^ u : ℤ) - y ^ v) = 1 ↔ ({2 ^ u, y ^ v} : Set ℕ) = {2 ^ 3, 3 ^ 2} := by
  rw [abs_two_pow_sub_pow_eq_one_iff hy hv]
  constructor
  · rintro ⟨rfl, rfl, rfl⟩
    rfl
  · intro hset
    rcases (pair_set_eq_eight_nine_iff (by decide : (2 ^ 3 : ℕ) ≠ 3 ^ 2)).mp hset with
      ⟨h1, h2⟩ | ⟨h1, _⟩
    · have hu3 : u = 3 := Nat.pow_right_injective (by decide : 2 ≤ 2) h1
      obtain ⟨rfl, rfl⟩ := eq_three_and_two_of_pow_eq_nine hy hv h2
      exact ⟨hu3, rfl, rfl⟩
    · exfalso
      obtain ⟨h23, _⟩ := eq_three_and_two_of_pow_eq_nine (by decide : 2 ≤ 2) hu h1
      omega

/-- Elementary standard Lean axioms exponent-`2` case: for `a ≥ 1`, `a ^ 2 + 1` is never a square.
-/
theorem sq_add_one_ne_sq {a b : ℕ} (ha : 1 ≤ a) : a ^ 2 + 1 ≠ b ^ 2 := by
  intro h
  rcases le_or_gt b a with hba | hab
  · have hle : b ^ 2 ≤ a ^ 2 := Nat.pow_le_pow_left hba 2
    omega
  · have hge : (a + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
    nlinarith

/-- Sharpness of `2 ≤ m`: when `m = 1`, every `b ≥ 2` and `n ≥ 2` yields a solution
`a = b ^ n - 1 ≥ 3` to `a ^ 1 + 1 = b ^ n` (for instance `3 ^ 1 + 1 = 2 ^ 2`). -/
theorem exists_catalan_solution_of_left_exp_eq_one {b n : ℕ} (hb : 2 ≤ b) (hn : 2 ≤ n) :
    ∃ a : ℕ, 3 ≤ a ∧ a ^ 1 + 1 = b ^ n := by
  have h4 : 4 ≤ b ^ n := (pow_isProperPower hb hn).four_le
  refine ⟨b ^ n - 1, by omega, ?_⟩
  rw [pow_one]
  omega

/-- Sharpness of `2 ≤ n`: when `n = 1`, every `a ≥ 2` and `m ≥ 2` yields a solution
`b = a ^ m + 1 ≥ 5` to `a ^ m + 1 = b ^ 1`. -/
theorem forall_two_le_exists_catalan_right_exp_eq_one {a m : ℕ} (ha : 2 ≤ a) (hm : 2 ≤ m) :
    ∃ b : ℕ, 5 ≤ b ∧ a ^ m + 1 = b ^ 1 := by
  refine ⟨a ^ m + 1, ?_, by simp⟩
  have h4 : 4 ≤ a ^ m := (pow_isProperPower ha hm).four_le
  omega

/-- Concrete `n = 1` sharpness witness: `2 ^ 2 + 1 = 5 ^ 1`. -/
theorem catalan_right_exp_one_witness : (2 : ℕ) ^ 2 + 1 = 5 ^ 1 := by decide

/-- Sharpness of `2 ≤ a` and `2 ≤ b`: `0 ^ m + 1 = 1 ^ n` holds for every `m ≥ 1` and every
`n ∈ ℕ`. -/
theorem catalan_zero_one_eq {m : ℕ} (hm : 1 ≤ m) (n : ℕ) : (0 : ℕ) ^ m + 1 = 1 ^ n := by
  rw [zero_pow (by omega), zero_add, one_pow]

/-- Concrete small-base sharpness witness with both exponents `≥ 2`: `(a, m, b, n) = (0, 2, 1, 2)`
satisfies `0 ^ 2 + 1 = 1 ^ 2`. -/
theorem exists_catalan_small_base_witness :
    ∃ a m b n : ℕ, 2 ≤ m ∧ 2 ≤ n ∧ a < 2 ∧ b < 2 ∧ a ^ m + 1 = b ^ n :=
  ⟨0, 2, 1, 2, by decide⟩

/-- Intended-domain positive witness for `Nat.properPowers_abs_sub_eq_one_iff`:
`8, 9 ∈ properPowers` with `|8 - 9| = 1` and `{8, 9} = {2 ^ 3, 3 ^ 2}`. -/
theorem properPowers_eight_nine_abs_sub :
    8 ∈ properPowers ∧ 9 ∈ properPowers ∧
      Int.natAbs ((8 : ℤ) - 9) = 1 ∧ ({8, 9} : Set ℕ) = {2 ^ 3, 3 ^ 2} :=
  ⟨isProperPower_eight, isProperPower_nine, by decide, rfl⟩

/-- Intended-domain negative witness for `Nat.properPowers_abs_sub_eq_one_iff`:
`16, 27 ∈ properPowers` with `|16 - 27| ≠ 1`. -/
theorem properPowers_sixteen_twentySeven_abs_sub :
    16 ∈ properPowers ∧ 27 ∈ properPowers ∧ Int.natAbs ((16 : ℤ) - 27) ≠ 1 :=
  ⟨isProperPower_sixteen, ⟨3, 3, by decide, by decide, by decide⟩, by decide⟩

end Nat

namespace Int

/-- Sharpness of `2 ≤ b` over `ℤ`: `2 ^ 3 + 1 = (-3) ^ 2` shows that negative bases with even
exponents satisfy `a ^ m + 1 = b ^ n`, motivating the `(b = 3 ∨ b = -3)` conclusion in
`Int.catalanMihailescu_natAbs`. -/
theorem catalan_neg_base_witness : (2 : ℤ) ^ 3 + 1 = (-3) ^ 2 := by decide

end Int

end
