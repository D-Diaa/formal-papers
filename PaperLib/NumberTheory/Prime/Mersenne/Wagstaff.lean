module

public import Mathlib.NumberTheory.Harmonic.EulerMascheroni
public import Mathlib.NumberTheory.LucasLehmer

import Mathlib.Tactic.NormNum.Prime

/-!
# The Lenstra–Pomerance–Wagstaff Conjecture on Mersenne Primes

This module formalizes the Mersenne prime exponent predicate `PaperLib.Nat.IsMersennePrimeExponent`,
the counting function `PaperLib.Nat.mersennePrimeCount` of Mersenne prime exponents strictly below
a real bound `x`, and the canonical open-conjecture predicate
`PaperLib.Nat.LenstraPomeranceWagstaffConjecture` predicting that the number of Mersenne prime
exponents `p < x` is asymptotically equivalent to `(e ^ γ / log 2) * log x` as `x → +∞`, where
`γ = Real.eulerMascheroniConstant` is the Euler–Mascheroni constant.

Following Mathlib's `RiemannHypothesis` pattern, the Lenstra–Pomerance–Wagstaff conjecture is
stated purely as a `Prop` predicate (`PaperLib.Nat.LenstraPomeranceWagstaffConjecture`). Every
theorem in this file is proved unconditionally under standard Lean axioms, including equivalent
limit reformulations, conditional consequences (such as the Euler–Mascheroni limit identity and the
infinitude of Mersenne primes), uniqueness of the asymptotic constant, explicit positive and
negative exponent witnesses, exact evaluations of the counting function, and non-vacuity and
non-tautology witnesses for the asymptotic relation.

## Main definitions

- `PaperLib.Nat.IsMersennePrimeExponent`: predicate characterizing exponents `p` for which `p` and
  `2 ^ p - 1` are prime.
- `PaperLib.Nat.mersennePrimeCount`: counting function of Mersenne prime exponents `p < x`.
- `PaperLib.Nat.LenstraPomeranceWagstaffConjecture`: canonical open-conjecture predicate asserting
  `mersennePrimeCount x ~ (e ^ γ / log 2) * log x` as `x → +∞`.

## Main results

- `PaperLib.Nat.isMersennePrimeExponent_def`, `PaperLib.Nat.isMersennePrimeExponent_iff`,
  `PaperLib.Nat.IsMersennePrimeExponent.prime`,
  `PaperLib.Nat.IsMersennePrimeExponent.mersenne_prime`,
  `PaperLib.Nat.isMersennePrimeExponent_iff_pow_sub_one_prime`,
  `PaperLib.Nat.isMersennePrimeExponent_iff_mersenne_prime`:
  basic characterizations and equivalence to primality of Mathlib's `mersenne p`.
- `PaperLib.Nat.isMersennePrimeExponent_two`, `PaperLib.Nat.isMersennePrimeExponent_three`,
  `PaperLib.Nat.isMersennePrimeExponent_five`, `PaperLib.Nat.isMersennePrimeExponent_seven`,
  `PaperLib.Nat.isMersennePrimeExponent_thirteen`, `PaperLib.Nat.not_isMersennePrimeExponent_zero`,
  `PaperLib.Nat.not_isMersennePrimeExponent_one`, `PaperLib.Nat.not_isMersennePrimeExponent_four`,
  `PaperLib.Nat.not_isMersennePrimeExponent_eleven`:
  unconditional positive and negative Mersenne exponent witnesses (including the first composite
  prime-exponent Mersenne number `2 ^ 11 - 1 = 2047 = 23 * 89`).
- `PaperLib.Nat.mersennePrimeCount_def`, `PaperLib.Nat.mersennePrimeCount_eq_card_lt`,
  `PaperLib.Nat.finite_mersennePrimeExponents_lt`, `PaperLib.Nat.mersennePrimeCount_of_le_two`,
  `PaperLib.Nat.monotone_mersennePrimeCount`, `PaperLib.Nat.mersennePrimeCount_pos_of_two_lt`,
  `PaperLib.Nat.mersennePrimeCount_three`, `PaperLib.Nat.mersennePrimeCount_eight`,
  `PaperLib.Nat.mersennePrimeCount_fourteen`:
  monotonicity, boundary vanishing, positivity for `2 < x`, and exact values at `3`, `8`, and `14`.
- `PaperLib.Nat.lenstraPomeranceWagstaffConjecture_def`,
  `PaperLib.Nat.lenstraPomeranceWagstaffConjecture_iff`,
  `PaperLib.Nat.lenstraPomeranceWagstaffConjecture_iff_tendsto_div`,
  `PaperLib.Nat.lenstraPomeranceWagstaffConjecture_iff_tendsto_div_log`,
  `PaperLib.Nat.lenstraPomeranceWagstaffConjecture_iff_tendsto_log`:
  limit equivalences under standard Lean axioms.
- `PaperLib.Nat.tendsto_eulerMascheroniConstant_of_lenstraPomeranceWagstaff`,
  `PaperLib.Nat.tendsto_mersennePrimeCount_atTop_of_lenstraPomeranceWagstaff`,
  `PaperLib.Nat.infinite_mersennePrimeExponents_of_lenstraPomeranceWagstaff`,
  `PaperLib.Nat.not_lenstraPomeranceWagstaff_of_finite`,
  `PaperLib.Nat.unique_asymptotic_const_of_lenstraPomeranceWagstaff`,
  `PaperLib.Nat.not_isEquivalent_wagstaff_of_eventually_le`,
  `PaperLib.Nat.not_isEquivalent_wagstaff_of_bounded`,
  `PaperLib.Nat.isEquivalent_wagstaff_floor`: conditional consequences, constant uniqueness, and
  sharpness / non-tautology witnesses under standard Lean axioms.

## References

- S. S. Wagstaff, "Divisors of Mersenne Numbers", *Mathematics of Computation* **40** (1983),
  385–397, doi:10.1090/s0025-5718-1983-0679454-x.
- P. T. Bateman, J. L. Selfridge, and S. S. Wagstaff, "The Editor's Corner: The New Mersenne
  Conjecture", *American Mathematical Monthly* **96** (1989), 125–128,
  doi:10.1080/00029890.1989.11972155.
- P. Ribenboim, *The New Book of Prime Number Records*, Springer, 1996,
  doi:10.1007/978-1-4612-0759-7.
- R. Crandall and C. Pomerance, *Prime Numbers: A Computational Perspective*, Springer, 2012,
  doi:10.1007/0-387-28979-8.
-/

public section

open Filter Asymptotics
open scoped Topology

namespace PaperLib.Nat

/-! ### 1. Mersenne Prime Exponents -/

/-- A natural number `p` is a **Mersenne prime exponent** if both `p` and the Mersenne number
`2 ^ p - 1` are prime. -/
@[expose]
def IsMersennePrimeExponent (p : ℕ) : Prop :=
  p.Prime ∧ (2 ^ p - 1).Prime

/-- Definitional equality for `Nat.IsMersennePrimeExponent`. -/
lemma isMersennePrimeExponent_def (p : ℕ) :
    IsMersennePrimeExponent p = (p.Prime ∧ (2 ^ p - 1).Prime) :=
  rfl

/-- Unfolding characterization of `Nat.IsMersennePrimeExponent`. -/
@[simp, grind =]
theorem isMersennePrimeExponent_iff (p : ℕ) :
    IsMersennePrimeExponent p ↔ p.Prime ∧ (2 ^ p - 1).Prime :=
  Iff.rfl

/-- Every Mersenne prime exponent is itself prime. -/
theorem IsMersennePrimeExponent.prime {p : ℕ} (hp : IsMersennePrimeExponent p) : p.Prime :=
  hp.1

/-- For every Mersenne prime exponent `p`, the Mersenne number `2 ^ p - 1` is prime. -/
theorem IsMersennePrimeExponent.mersenne_prime {p : ℕ} (hp : IsMersennePrimeExponent p) :
    (2 ^ p - 1).Prime :=
  hp.2

/-- Primality of `2 ^ p - 1` automatically forces `p` to be prime, so `IsMersennePrimeExponent p`
is equivalent to `(2 ^ p - 1).Prime`. -/
theorem isMersennePrimeExponent_iff_pow_sub_one_prime {p : ℕ} :
    IsMersennePrimeExponent p ↔ (2 ^ p - 1).Prime :=
  ⟨fun hp ↦ hp.mersenne_prime, fun h ↦ ⟨Nat.Prime.of_mersenne h, h⟩⟩

/-- `IsMersennePrimeExponent p` is equivalent to primality of Mathlib's `mersenne p`. -/
theorem isMersennePrimeExponent_iff_mersenne_prime {p : ℕ} :
    IsMersennePrimeExponent p ↔ (mersenne p).Prime :=
  isMersennePrimeExponent_iff_pow_sub_one_prime

/-- Positive witness: `p = 2` is a Mersenne prime exponent (`2 ^ 2 - 1 = 3`). -/
theorem isMersennePrimeExponent_two : IsMersennePrimeExponent 2 := by
  rw [isMersennePrimeExponent_iff]
  norm_num

/-- Positive witness: `p = 3` is a Mersenne prime exponent (`2 ^ 3 - 1 = 7`). -/
theorem isMersennePrimeExponent_three : IsMersennePrimeExponent 3 := by
  rw [isMersennePrimeExponent_iff]
  norm_num

/-- Positive witness: `p = 5` is a Mersenne prime exponent (`2 ^ 5 - 1 = 31`). -/
theorem isMersennePrimeExponent_five : IsMersennePrimeExponent 5 := by
  rw [isMersennePrimeExponent_iff]
  norm_num

/-- Positive witness: `p = 7` is a Mersenne prime exponent (`2 ^ 7 - 1 = 127`). -/
theorem isMersennePrimeExponent_seven : IsMersennePrimeExponent 7 := by
  rw [isMersennePrimeExponent_iff]
  norm_num

/-- Positive witness: `p = 13` is a Mersenne prime exponent (`2 ^ 13 - 1 = 8191`). -/
theorem isMersennePrimeExponent_thirteen : IsMersennePrimeExponent 13 := by
  rw [isMersennePrimeExponent_iff]
  norm_num

/-- Negative witness: `0` is not a Mersenne prime exponent. -/
theorem not_isMersennePrimeExponent_zero : ¬ IsMersennePrimeExponent 0 := by
  intro hp
  exact Nat.not_prime_zero hp.prime

/-- Negative witness: `1` is not a Mersenne prime exponent. -/
theorem not_isMersennePrimeExponent_one : ¬ IsMersennePrimeExponent 1 := by
  intro hp
  exact Nat.not_prime_one hp.prime

/-- Negative witness: `4` is not a Mersenne prime exponent. -/
theorem not_isMersennePrimeExponent_four : ¬ IsMersennePrimeExponent 4 := by
  intro hp
  have h4 : ¬ Nat.Prime 4 := by norm_num
  exact h4 hp.prime

/-- Negative witness: `11` is prime, yet `2 ^ 11 - 1 = 2047 = 23 * 89` is composite, so `11` is
not a Mersenne prime exponent. -/
theorem not_isMersennePrimeExponent_eleven : ¬ IsMersennePrimeExponent 11 := by
  intro hp
  have hnot : ¬ Nat.Prime (2 ^ 11 - 1) := by norm_num
  exact hnot hp.mersenne_prime

/-! ### 2. The Mersenne Prime Counting Function -/

/-- The counting function of Mersenne prime exponents strictly below `x`: the number of primes
`p < x` such that `2 ^ p - 1` is also prime. -/
@[expose]
noncomputable def mersennePrimeCount (x : ℝ) : ℕ :=
  ((Finset.range ⌈x⌉₊).filter (fun p ↦ p.Prime ∧ (2 ^ p - 1).Prime)).card

/-- Definitional equality for `Nat.mersennePrimeCount`. -/
lemma mersennePrimeCount_def (x : ℝ) :
    mersennePrimeCount x =
      ((Finset.range ⌈x⌉₊).filter (fun p ↦ p.Prime ∧ (2 ^ p - 1).Prime)).card :=
  rfl

private lemma mersennePrimeSet_eq_coe (x : ℝ) :
    {p : ℕ | (p : ℝ) < x ∧ IsMersennePrimeExponent p} =
      (((Finset.range ⌈x⌉₊).filter (fun p ↦ p.Prime ∧ (2 ^ p - 1).Prime) : Finset ℕ) :
        Set ℕ) := by
  ext p
  simp [Nat.lt_ceil]

/-- For every real number `x`, the set of Mersenne prime exponents strictly below `x` is finite. -/
theorem finite_mersennePrimeExponents_lt (x : ℝ) :
    {p : ℕ | (p : ℝ) < x ∧ IsMersennePrimeExponent p}.Finite := by
  rw [mersennePrimeSet_eq_coe]
  exact Finset.finite_toSet _

/-- `mersennePrimeCount x` equals the cardinality of the set of Mersenne prime exponents `p < x`. -/
theorem mersennePrimeCount_eq_card_lt (x : ℝ) :
    mersennePrimeCount x = Set.ncard {p : ℕ | (p : ℝ) < x ∧ IsMersennePrimeExponent p} := by
  rw [mersennePrimeSet_eq_coe, Set.ncard_coe_finset, mersennePrimeCount_def]

/-- There are no Mersenne prime exponents strictly below `x` whenever `x ≤ 2`. -/
theorem mersennePrimeCount_of_le_two {x : ℝ} (hx : x ≤ 2) : mersennePrimeCount x = 0 := by
  rw [mersennePrimeCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p hp
  rw [Finset.mem_range, Nat.lt_ceil] at hp
  intro h
  have h2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast h.1.two_le
  linarith

/-- The counting function `Nat.mersennePrimeCount` is monotone on `ℝ`. -/
theorem monotone_mersennePrimeCount : Monotone mersennePrimeCount := by
  intro x y hxy
  rw [mersennePrimeCount_def, mersennePrimeCount_def]
  refine Finset.card_le_card ?_
  intro p hp
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil] at hp ⊢
  exact ⟨hp.1.trans_le hxy, hp.2⟩

/-- For every `x > 2`, there is at least one Mersenne prime exponent below `x` (namely `p = 2`). -/
theorem mersennePrimeCount_pos_of_two_lt {x : ℝ} (hx : 2 < x) : 0 < mersennePrimeCount x := by
  rw [mersennePrimeCount_def, Finset.card_pos]
  refine ⟨2, ?_⟩
  simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_ceil]
  exact ⟨by exact_mod_cast hx, isMersennePrimeExponent_two⟩

private lemma filter_mersenne_range_eq (n : ℕ) (s : Finset ℕ)
    (hs : ∀ p, (p < n ∧ IsMersennePrimeExponent p) ↔ p ∈ s) :
    mersennePrimeCount (n : ℝ) = s.card := by
  rw [mersennePrimeCount_def, Nat.ceil_natCast]
  congr 1
  ext p
  simpa only [Finset.mem_filter, Finset.mem_range, ← isMersennePrimeExponent_iff] using hs p

/-- Exact evaluation: `mersennePrimeCount 3 = 1` (counting `{2}`). -/
theorem mersennePrimeCount_three : mersennePrimeCount 3 = 1 := by
  have h := filter_mersenne_range_eq 3 {2} fun p ↦ by
    constructor
    · rintro ⟨hp3, hp⟩
      have h2 : 2 ≤ p := hp.prime.two_le
      have : p = 2 := by omega
      simp [this]
    · intro hp
      simp only [Finset.mem_singleton] at hp
      subst hp
      exact ⟨by omega, isMersennePrimeExponent_two⟩
  simpa using h

/-- Exact evaluation: `mersennePrimeCount 8 = 4` (counting `{2, 3, 5, 7}`). -/
theorem mersennePrimeCount_eight : mersennePrimeCount 8 = 4 := by
  have h := filter_mersenne_range_eq 8 {2, 3, 5, 7} fun p ↦ by
    constructor
    · rintro ⟨hp8, hp⟩
      have h2 : 2 ≤ p := hp.prime.two_le
      have h4 : p ≠ 4 := fun h4 ↦ not_isMersennePrimeExponent_four (h4 ▸ hp)
      have h6 : p ≠ 6 := fun h6 ↦ by
        have : ¬ Nat.Prime 6 := by norm_num
        exact this (h6 ▸ hp.prime)
      have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by omega
      rcases this with rfl | rfl | rfl | rfl <;> simp
    · intro hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl
      · exact ⟨by omega, isMersennePrimeExponent_two⟩
      · exact ⟨by omega, isMersennePrimeExponent_three⟩
      · exact ⟨by omega, isMersennePrimeExponent_five⟩
      · exact ⟨by omega, isMersennePrimeExponent_seven⟩
  simpa using h

/-- Exact evaluation: `mersennePrimeCount 14 = 5` (counting `{2, 3, 5, 7, 13}`, since
`2 ^ 11 - 1 = 2047 = 23 * 89` is composite). -/
theorem mersennePrimeCount_fourteen : mersennePrimeCount 14 = 5 := by
  have h := filter_mersenne_range_eq 14 {2, 3, 5, 7, 13} fun p ↦ by
    constructor
    · rintro ⟨hp14, hp⟩
      have h2 : 2 ≤ p := hp.prime.two_le
      have h11 : p ≠ 11 := fun h11 ↦ not_isMersennePrimeExponent_eleven (h11 ▸ hp)
      have hcomp : p ≠ 4 ∧ p ≠ 6 ∧ p ≠ 8 ∧ p ≠ 9 ∧ p ≠ 10 ∧ p ≠ 12 := by
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq <;>
          exact absurd hp.prime (by norm_num)
      have : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 ∨ p = 13 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> simp
    · intro hp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl | rfl | rfl
      · exact ⟨by omega, isMersennePrimeExponent_two⟩
      · exact ⟨by omega, isMersennePrimeExponent_three⟩
      · exact ⟨by omega, isMersennePrimeExponent_five⟩
      · exact ⟨by omega, isMersennePrimeExponent_seven⟩
      · exact ⟨by omega, isMersennePrimeExponent_thirteen⟩
  simpa using h

/-! ### 3. The Lenstra–Pomerance–Wagstaff Conjecture -/

/-- The **Lenstra–Pomerance–Wagstaff conjecture** on the distribution of Mersenne primes:
the number of Mersenne prime exponents `p < x` satisfies
`mersennePrimeCount x ~ (e ^ γ / log 2) * log x` as `x → +∞`, where `γ` is the
Euler–Mascheroni constant (`Real.eulerMascheroniConstant`). -/
@[expose]
def LenstraPomeranceWagstaffConjecture : Prop :=
  (fun x : ℝ ↦ (mersennePrimeCount x : ℝ)) ~[Filter.atTop]
    fun x : ℝ ↦ (Real.exp Real.eulerMascheroniConstant / Real.log 2) * Real.log x

/-- Definitional equality for `Nat.LenstraPomeranceWagstaffConjecture`. -/
lemma lenstraPomeranceWagstaffConjecture_def :
    LenstraPomeranceWagstaffConjecture =
      ((fun x : ℝ ↦ (mersennePrimeCount x : ℝ)) ~[Filter.atTop]
        fun x : ℝ ↦ (Real.exp Real.eulerMascheroniConstant / Real.log 2) * Real.log x) :=
  rfl

/-- Unfolding characterization of `Nat.LenstraPomeranceWagstaffConjecture`. -/
theorem lenstraPomeranceWagstaffConjecture_iff :
    LenstraPomeranceWagstaffConjecture ↔
      (fun x : ℝ ↦ (mersennePrimeCount x : ℝ)) ~[Filter.atTop]
        fun x : ℝ ↦ (Real.exp Real.eulerMascheroniConstant / Real.log 2) * Real.log x :=
  Iff.rfl

private lemma wagstaffConst_pos :
    0 < Real.exp Real.eulerMascheroniConstant / Real.log 2 :=
  _root_.div_pos (Real.exp_pos _) (Real.log_pos one_lt_two)

private lemma eventually_wagstaffMain_pos :
    ∀ᶠ x : ℝ in atTop,
      0 < (Real.exp Real.eulerMascheroniConstant / Real.log 2) * Real.log x := by
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact mul_pos wagstaffConst_pos (Real.log_pos hx)

private lemma eventually_wagstaffMain_ne_zero :
    ∀ᶠ x : ℝ in atTop,
      (Real.exp Real.eulerMascheroniConstant / Real.log 2) * Real.log x ≠ 0 := by
  filter_upwards [eventually_wagstaffMain_pos] with x hx
  exact hx.ne'

/-- Ratio-to-`1` reformulation of the Lenstra–Pomerance–Wagstaff conjecture. -/
theorem lenstraPomeranceWagstaffConjecture_iff_tendsto_div :
    LenstraPomeranceWagstaffConjecture ↔
      Tendsto
        (fun x : ℝ ↦
          (mersennePrimeCount x : ℝ) /
            ((Real.exp Real.eulerMascheroniConstant / Real.log 2) * Real.log x))
        atTop (𝓝 1) := by
  rw [lenstraPomeranceWagstaffConjecture_iff,
    isEquivalent_iff_tendsto_one eventually_wagstaffMain_ne_zero]
  rfl

/-- Reformulation of the Lenstra–Pomerance–Wagstaff conjecture as convergence of
`mersennePrimeCount x / log x` to `e ^ γ / log 2`. -/
theorem lenstraPomeranceWagstaffConjecture_iff_tendsto_div_log :
    LenstraPomeranceWagstaffConjecture ↔
      Tendsto (fun x : ℝ ↦ (mersennePrimeCount x : ℝ) / Real.log x)
        atTop (𝓝 (Real.exp Real.eulerMascheroniConstant / Real.log 2)) := by
  rw [lenstraPomeranceWagstaffConjecture_iff_tendsto_div]
  set c : ℝ := Real.exp Real.eulerMascheroniConstant / Real.log 2
  have hc : c ≠ 0 := wagstaffConst_pos.ne'
  constructor
  · intro h
    have hmul := h.mul_const c
    rw [one_mul] at hmul
    refine hmul.congr fun x ↦ ?_
    calc
      (mersennePrimeCount x : ℝ) / (c * Real.log x) * c
          = (mersennePrimeCount x : ℝ) / Real.log x / c * c := by
            rw [mul_comm c (Real.log x), ← div_div]
      _ = (mersennePrimeCount x : ℝ) / Real.log x := div_mul_cancel₀ _ hc
  · intro h
    have hdiv := h.div_const c
    rw [div_self hc] at hdiv
    refine hdiv.congr fun x ↦ ?_
    rw [div_div, mul_comm (Real.log x) c]

/-- Logarithmic reformulation of the Lenstra–Pomerance–Wagstaff conjecture in terms of the
Euler–Mascheroni constant `γ`. -/
theorem lenstraPomeranceWagstaffConjecture_iff_tendsto_log :
    LenstraPomeranceWagstaffConjecture ↔
      Tendsto
        (fun x : ℝ ↦
          Real.log (Real.log 2 * (mersennePrimeCount x : ℝ) / Real.log x))
        atTop (𝓝 Real.eulerMascheroniConstant) := by
  rw [lenstraPomeranceWagstaffConjecture_iff_tendsto_div_log]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  constructor
  · intro h
    have hmul :
        Tendsto (fun x : ℝ ↦ Real.log 2 * (mersennePrimeCount x : ℝ) / Real.log x)
          atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
      have h1 := h.const_mul (Real.log 2)
      rw [mul_div_cancel₀ _ hlog2] at h1
      exact h1.congr fun x ↦ (mul_div_assoc (Real.log 2) _ _).symm
    have hlog := (Real.continuousAt_log (Real.exp_ne_zero _)).tendsto.comp hmul
    simpa only [Function.comp_def, Real.log_exp] using hlog
  · intro h
    have hexp := (Real.continuous_exp.tendsto _).comp h
    have hmul :
        Tendsto (fun x : ℝ ↦ Real.log 2 * (mersennePrimeCount x : ℝ) / Real.log x)
          atTop (𝓝 (Real.exp Real.eulerMascheroniConstant)) := by
      refine hexp.congr' ?_
      filter_upwards [eventually_gt_atTop (2 : ℝ)] with x hx
      have hcount : 0 < (mersennePrimeCount x : ℝ) := by
        exact_mod_cast mersennePrimeCount_pos_of_two_lt hx
      have hpos : 0 < Real.log 2 * (mersennePrimeCount x : ℝ) / Real.log x :=
        _root_.div_pos (mul_pos (Real.log_pos one_lt_two) hcount) (Real.log_pos (by linarith))
      exact Real.exp_log hpos
    have hdiv := hmul.div_const (Real.log 2)
    refine hdiv.congr fun x ↦ ?_
    rw [mul_div_assoc, mul_div_cancel_left₀ _ hlog2]

/-! ### 4. standard Lean axioms Conditional Consequences and Sharpness Witnesses -/

/-- Under the Lenstra–Pomerance–Wagstaff conjecture, the Euler–Mascheroni constant `γ` is the
limit of `log (log 2 * mersennePrimeCount x / log x)` as `x → +∞`. -/
theorem tendsto_eulerMascheroniConstant_of_lenstraPomeranceWagstaff
    (h : LenstraPomeranceWagstaffConjecture) :
    Tendsto
      (fun x : ℝ ↦ Real.log (Real.log 2 * (mersennePrimeCount x : ℝ) / Real.log x))
      atTop (𝓝 Real.eulerMascheroniConstant) :=
  lenstraPomeranceWagstaffConjecture_iff_tendsto_log.mp h

private lemma tendsto_atTop_of_isEquivalent_wagstaff {f : ℝ → ℝ}
    (hf : f ~[Filter.atTop]
      fun x : ℝ ↦ (Real.exp Real.eulerMascheroniConstant / Real.log 2) * Real.log x) :
    Tendsto f atTop atTop := by
  set c : ℝ := Real.exp Real.eulerMascheroniConstant / Real.log 2
  have hc : 0 < c := wagstaffConst_pos
  have hdiv : Tendsto (fun x : ℝ ↦ f x / (c * Real.log x)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one eventually_wagstaffMain_ne_zero).mp hf
  have hge : ∀ᶠ x : ℝ in atTop, (1 / 2 : ℝ) ≤ f x / (c * Real.log x) := by
    have hmem : Set.Ici (1 / 2 : ℝ) ∈ 𝓝 (1 : ℝ) := Ici_mem_nhds (by norm_num)
    exact hdiv.eventually hmem
  have hlower : ∀ᶠ x : ℝ in atTop, (c / 2) * Real.log x ≤ f x := by
    filter_upwards [hge, eventually_wagstaffMain_pos] with x h1 h2
    have hmul := (le_div_iff₀ h2).mp h1
    linarith
  have htend : Tendsto (fun x : ℝ ↦ (c / 2) * Real.log x) atTop atTop :=
    Tendsto.const_mul_atTop (half_pos hc) Real.tendsto_log_atTop
  exact tendsto_atTop_mono' atTop hlower htend

/-- Under the Lenstra–Pomerance–Wagstaff conjecture, `mersennePrimeCount x → +∞`
as `x → +∞`. -/
theorem tendsto_mersennePrimeCount_atTop_of_lenstraPomeranceWagstaff
    (h : LenstraPomeranceWagstaffConjecture) :
    Tendsto (fun x : ℝ ↦ (mersennePrimeCount x : ℝ)) atTop atTop :=
  tendsto_atTop_of_isEquivalent_wagstaff h

/-- Sharpness / non-tautology witness: no function eventually bounded above can be
asymptotically equivalent to `(e ^ γ / log 2) * log x` as `x → +∞`. -/
theorem not_isEquivalent_wagstaff_of_eventually_le {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ᶠ x : ℝ in atTop, f x ≤ M) :
    ¬ f ~[Filter.atTop]
      fun x : ℝ ↦ (Real.exp Real.eulerMascheroniConstant / Real.log 2) * Real.log x := by
  intro hf
  have htend := tendsto_atTop_of_isEquivalent_wagstaff hf
  have hgt : ∀ᶠ x : ℝ in atTop, M + 1 ≤ f x := htend.eventually_ge_atTop (M + 1)
  obtain ⟨x, hx1, hx2⟩ := (hM.and hgt).exists
  linarith

/-- Non-tautology negative witness: no globally bounded function `f : ℝ → ℝ` can satisfy the
Lenstra–Pomerance–Wagstaff asymptotic `(e ^ γ / log 2) * log x`. -/
theorem not_isEquivalent_wagstaff_of_bounded {f : ℝ → ℝ} {M : ℝ}
    (hM : ∀ x : ℝ, |f x| ≤ M) :
    ¬ f ~[Filter.atTop]
      fun x : ℝ ↦ (Real.exp Real.eulerMascheroniConstant / Real.log 2) * Real.log x :=
  not_isEquivalent_wagstaff_of_eventually_le
    (Eventually.of_forall fun x ↦ (le_abs_self (f x)).trans (hM x))

/-- Contrapositive of conditional infinitude: if there were only finitely many Mersenne prime
exponents, the Lenstra–Pomerance–Wagstaff conjecture would be false. -/
theorem not_lenstraPomeranceWagstaff_of_finite
    (hfin : {p : ℕ | IsMersennePrimeExponent p}.Finite) :
    ¬ LenstraPomeranceWagstaffConjecture := by
  refine not_isEquivalent_wagstaff_of_eventually_le (M := (hfin.toFinset.card : ℝ)) ?_
  refine Eventually.of_forall fun x ↦ ?_
  have hle : mersennePrimeCount x ≤ hfin.toFinset.card := by
    rw [mersennePrimeCount_def]
    refine Finset.card_le_card ?_
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    exact hfin.mem_toFinset.mpr hp.2
  exact_mod_cast hle

/-- Under the Lenstra–Pomerance–Wagstaff conjecture, there are infinitely many Mersenne prime
exponents (and hence infinitely many Mersenne primes). -/
theorem infinite_mersennePrimeExponents_of_lenstraPomeranceWagstaff
    (h : LenstraPomeranceWagstaffConjecture) :
    {p : ℕ | IsMersennePrimeExponent p}.Infinite :=
  fun hfin ↦ not_lenstraPomeranceWagstaff_of_finite hfin h

/-- Uniqueness of the asymptotic constant: if the Lenstra–Pomerance–Wagstaff conjecture holds
and `mersennePrimeCount x ~ C * log x` as `x → +∞`, then `C = e ^ γ / log 2`. -/
theorem unique_asymptotic_const_of_lenstraPomeranceWagstaff
    (h : LenstraPomeranceWagstaffConjecture) {C : ℝ}
    (hC : (fun x : ℝ ↦ (mersennePrimeCount x : ℝ)) ~[Filter.atTop]
      fun x : ℝ ↦ C * Real.log x) :
    C = Real.exp Real.eulerMascheroniConstant / Real.log 2 := by
  set c : ℝ := Real.exp Real.eulerMascheroniConstant / Real.log 2
  have hc : c ≠ 0 := wagstaffConst_pos.ne'
  have heq : (fun x : ℝ ↦ C * Real.log x) ~[Filter.atTop] fun x : ℝ ↦ c * Real.log x :=
    hC.symm.trans h
  have hdiv : Tendsto (fun x : ℝ ↦ (C * Real.log x) / (c * Real.log x)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one eventually_wagstaffMain_ne_zero).mp heq
  have hconst : Tendsto (fun _ : ℝ ↦ C / c) atTop (𝓝 1) := by
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
    exact mul_div_mul_right C c (Real.log_pos hx).ne'
  have hratio : C / c = 1 := tendsto_nhds_unique tendsto_const_nhds hconst
  exact (div_eq_one_iff_eq hc).mp hratio

/-- Positive non-vacuity witness for the asymptotic growth law: the `ℕ`-valued step function
`x ↦ ⌊(e ^ γ / log 2) * log x⌋₊` satisfies the Lenstra–Pomerance–Wagstaff asymptotic. -/
theorem isEquivalent_wagstaff_floor :
    (fun x : ℝ ↦
      (⌊(Real.exp Real.eulerMascheroniConstant / Real.log 2) * Real.log x⌋₊ : ℝ))
      ~[Filter.atTop]
      fun x : ℝ ↦ (Real.exp Real.eulerMascheroniConstant / Real.log 2) * Real.log x := by
  set c : ℝ := Real.exp Real.eulerMascheroniConstant / Real.log 2
  rw [isEquivalent_iff_tendsto_one eventually_wagstaffMain_ne_zero]
  have hmain_atTop : Tendsto (fun x : ℝ ↦ c * Real.log x) atTop atTop :=
    Tendsto.const_mul_atTop wagstaffConst_pos Real.tendsto_log_atTop
  have hinv : Tendsto (fun x : ℝ ↦ 1 - 1 / (c * Real.log x)) atTop (𝓝 (1 - 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hmain_atTop)
  rw [sub_zero] at hinv
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hinv tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_wagstaffMain_pos] with x hx
    have hlt : c * Real.log x - 1 < (⌊c * Real.log x⌋₊ : ℝ) := Nat.sub_one_lt_floor _
    have hdiv_le : (c * Real.log x - 1) / (c * Real.log x) ≤ (⌊c * Real.log x⌋₊ : ℝ) /
        (c * Real.log x) :=
      div_le_div_of_nonneg_right hlt.le hx.le
    rwa [sub_div, div_self hx.ne'] at hdiv_le
  · filter_upwards [eventually_wagstaffMain_pos] with x hx
    exact (div_le_one hx).mpr (Nat.floor_le hx.le)

end PaperLib.Nat

end
