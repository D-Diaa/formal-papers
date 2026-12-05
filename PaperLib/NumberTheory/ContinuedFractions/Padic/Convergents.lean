module

public import PaperLib.Algebra.ContinuedFractions.Continuant
public import Mathlib.NumberTheory.Padics.PadicNumbers

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Sequence-Indexed Continued-Fraction Convergents and $p$-adic Ultrametric Convergence

This module develops the algebraic and $p$-adic ultrametric theory of sequence-indexed simple
continued-fraction convergents `A_n / B_n` for a partial-quotient sequence `b : ℕ → R`:

1. **Sequence-indexed convergents and continuant bridge**: `PaperLib.GenContFract.seqNum` (`A_n`)
   and `PaperLib.GenContFract.seqDen` (`B_n`) over any `Semiring`, linked directly to
   `GenContFract.continuant` (`seqNum_eq_continuant_reverse`, `seqDen_eq_continuant_reverse`,
   `seqNum_eq_continuant`, `seqDen_eq_continuant`), with homomorphism functoriality, prefix
   congruence, shift identities (`seqNum_eq_seqDen_pred`, `seqNum_zero_head`), negation parity,
   Euler–Wallis determinant `A_n B_{n+1} - A_{n+1} B_n = (-1) ^ (n + 1)`, and adjacent coprimality
   `IsCoprime A_n B_n`.
2. **Finite and global Möbius tail identities over fields**: product evaluation
   `α (n + 2) * B_{n+1} + B_n = ∏ i ∈ range (n + 2), α (i + 1)`, linear and fractional Möbius
   tail identities, finite termination `α 0 = A_N / B_N`, convergent remainders, and periodic
   quadratic equations for period `1` and period `m + 2`.
3. **Ultrametric ($p$-adic) norms, valuations, and convergence**: under the unified Browkin
   I / II / II* condition `∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖` in `ℚ_[p]`, exact norm
   and valuation formulas for `B_n`, for `A_n` (`1 ≤ ‖b 0‖`, `1 < ‖b 0‖ * ‖b 1‖`), and the shifted
   `b 0 = 0` formulas (`n ≥ 1`); exponential growth `(p : ℝ) ^ (n / 2) ≤ ‖B_n‖`; ultrametric Cauchy
   convergence of `A_n / B_n`; and exact limit identification `A_n / B_n → α 0`.

## Main declarations

- `PaperLib.GenContFract.seqNum`, `PaperLib.GenContFract.seqDen`,
  `PaperLib.GenContFract.seqNum_eq_continuant_reverse`,
  `PaperLib.GenContFract.seqDen_eq_continuant_reverse`,
  `PaperLib.GenContFract.seqNum_eq_continuant`, `PaperLib.GenContFract.seqDen_eq_continuant`,
  `PaperLib.GenContFract.map_seqNum`, `PaperLib.GenContFract.map_seqDen`,
  `PaperLib.GenContFract.seqNum_congr`, `PaperLib.GenContFract.seqDen_congr`,
  `PaperLib.GenContFract.seqNum_eq_seqDen_pred`, `PaperLib.GenContFract.seqNum_zero_head`,
  `PaperLib.GenContFract.seqNum_neg`, `PaperLib.GenContFract.seqDen_neg`,
  `PaperLib.GenContFract.seqNum_mul_seqDen_succ_sub`,
  `PaperLib.GenContFract.isCoprime_seqNum_seqDen`.
- `PaperLib.GenContFract.seqNum_div_seqDen_succ_sub`,
  `PaperLib.GenContFract.cf_tail_den_eq_prod_of_le`,
  `PaperLib.GenContFract.cf_tail_den_ne_zero_of_le`,
  `PaperLib.GenContFract.cf_tail_linear_zero`, `PaperLib.GenContFract.cf_tail_linear_of_le`,
  `PaperLib.GenContFract.cf_tail_div_of_le`, `PaperLib.GenContFract.cf_tail_sub_conv_of_le`,
  `PaperLib.GenContFract.cf_eq_seqNum_div_seqDen_of_eq`, `PaperLib.GenContFract.cf_tail_linear`,
  `PaperLib.GenContFract.cf_tail_div`, `PaperLib.GenContFract.cf_tail_sub_conv`,
  `PaperLib.GenContFract.cf_periodic_quadratic_one`, `PaperLib.GenContFract.cf_periodic_quadratic`.
- `PaperLib.Padic.norm_seqDen_eq_prod`, `PaperLib.Padic.one_le_norm_seqDen`,
  `PaperLib.Padic.seqDen_ne_zero`, `PaperLib.Padic.norm_seqDen_lt_mul_seqDen_succ`,
  `PaperLib.Padic.valuation_mul_seqDen_succ_lt`, `PaperLib.Padic.valuation_seqDen_eq_sum`,
  `PaperLib.Padic.norm_seqNum_eq_prod`, `PaperLib.Padic.seqNum_ne_zero`,
  `PaperLib.Padic.valuation_seqNum_eq_sum`, `PaperLib.Padic.norm_seqNum_eq_prod_of_zero`,
  `PaperLib.Padic.seqNum_ne_zero_of_zero`, `PaperLib.Padic.valuation_seqNum_eq_sum_of_zero`.
- `PaperLib.Padic.p_pow_div_two_le_norm_seqDen`, `PaperLib.Padic.tendsto_norm_seqDen_atTop`,
  `PaperLib.Padic.norm_seqNum_div_seqDen_succ_sub`, `PaperLib.Padic.cauchySeq_seqNum_div_seqDen`,
  `PaperLib.Padic.exists_tendsto_seqNum_div_seqDen`,
  `PaperLib.Padic.norm_sub_seqNum_div_seqDen_succ`, `PaperLib.Padic.tendsto_seqNum_div_seqDen`.
-/

public section

namespace PaperLib.GenContFract

open _root_.GenContFract

/-! ### Sequence-Indexed Convergent Numerators and Denominators over Semirings -/

section Semiring

variable {R : Type*} [Semiring R]

/-- The `n`-th convergent numerator `A_n` of a simple continued fraction with partial-quotient
sequence `b : ℕ → R`, defined recursively by `A_0 = b 0`, `A_1 = b 1 * b 0 + 1`, and
`A_{n+2} = b (n + 2) * A_{n+1} + A_n`. -/
def seqNum (b : ℕ → R) : ℕ → R
  | 0 => b 0
  | 1 => b 1 * b 0 + 1
  | n + 2 => b (n + 2) * seqNum b (n + 1) + seqNum b n

/-- The `n`-th convergent denominator `B_n` of a simple continued fraction with partial-quotient
sequence `b : ℕ → R`, defined recursively by `B_0 = 1`, `B_1 = b 1`, and
`B_{n+2} = b (n + 2) * B_{n+1} + B_n`. -/
def seqDen (b : ℕ → R) : ℕ → R
  | 0 => 1
  | 1 => b 1
  | n + 2 => b (n + 2) * seqDen b (n + 1) + seqDen b n

/-- Recursive defining equation for `GenContFract.seqNum`. -/
theorem seqNum_def (b : ℕ → R) (n : ℕ) :
    seqNum b n = match n with
      | 0 => b 0
      | 1 => b 1 * b 0 + 1
      | k + 2 => b (k + 2) * seqNum b (k + 1) + seqNum b k := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

/-- Recursive defining equation for `GenContFract.seqDen`. -/
theorem seqDen_def (b : ℕ → R) (n : ℕ) :
    seqDen b n = match n with
      | 0 => 1
      | 1 => b 1
      | k + 2 => b (k + 2) * seqDen b (k + 1) + seqDen b k := by
  cases n with
  | zero => rfl
  | succ k => cases k <;> rfl

@[simp, grind =] theorem seqNum_zero (b : ℕ → R) : seqNum b 0 = b 0 := by rfl

@[simp, grind =] theorem seqNum_one (b : ℕ → R) : seqNum b 1 = b 1 * b 0 + 1 := by rfl

@[simp, grind =] theorem seqNum_add_two (b : ℕ → R) (n : ℕ) :
    seqNum b (n + 2) = b (n + 2) * seqNum b (n + 1) + seqNum b n := by rfl

@[simp, grind =] theorem seqDen_zero (b : ℕ → R) : seqDen b 0 = 1 := by rfl

@[simp, grind =] theorem seqDen_one (b : ℕ → R) : seqDen b 1 = b 1 := by rfl

@[simp, grind =] theorem seqDen_add_two (b : ℕ → R) (n : ℕ) :
    seqDen b (n + 2) = b (n + 2) * seqDen b (n + 1) + seqDen b n := by rfl

private lemma reverse_ofFn_succ {α : Type*} (f : ℕ → α) (m : ℕ) :
    (List.ofFn fun i : Fin (m + 1) ↦ f i).reverse =
      f m :: (List.ofFn fun i : Fin m ↦ f i).reverse := by
  rw [List.ofFn_succ', List.concat_eq_append, List.reverse_append, List.reverse_singleton,
    List.singleton_append]
  rfl

/-- Over any semiring `R`, the `n`-th convergent numerator equals the Euler continuant of the
reversed prefix `[b n, …, b 0]`. -/
theorem seqNum_eq_continuant_reverse (b : ℕ → R) :
    ∀ n : ℕ, seqNum b n = continuant (List.ofFn fun i : Fin (n + 1) ↦ b i).reverse
  | 0 => by simp
  | 1 => by rw [reverse_ofFn_succ, reverse_ofFn_succ]; simp
  | n + 2 => by
    rw [seqNum_add_two, seqNum_eq_continuant_reverse b (n + 1), seqNum_eq_continuant_reverse b n,
      reverse_ofFn_succ b (n + 2), reverse_ofFn_succ b (n + 1), continuant_cons_cons,
      ← reverse_ofFn_succ b (n + 1)]

/-- Over any semiring `R`, the `n`-th convergent denominator equals the Euler continuant of the
reversed prefix `[b n, …, b 1]`. -/
theorem seqDen_eq_continuant_reverse (b : ℕ → R) :
    ∀ n : ℕ, seqDen b n = continuant (List.ofFn fun i : Fin n ↦ b (i + 1)).reverse
  | 0 => by simp
  | 1 => by rw [reverse_ofFn_succ (fun k ↦ b (k + 1)) 0]; simp
  | n + 2 => by
    rw [seqDen_add_two, seqDen_eq_continuant_reverse b (n + 1), seqDen_eq_continuant_reverse b n,
      reverse_ofFn_succ (fun k ↦ b (k + 1)) (n + 1), reverse_ofFn_succ (fun k ↦ b (k + 1)) n,
      continuant_cons_cons, ← reverse_ofFn_succ (fun k ↦ b (k + 1)) n]

/-- Semiring homomorphisms commute with `seqNum`. -/
theorem map_seqNum {R' F : Type*} [Semiring R'] [FunLike F R R'] [RingHomClass F R R']
    (f : F) (b : ℕ → R) (n : ℕ) :
    f (seqNum b n) = seqNum (fun i ↦ f (b i)) n := by
  rw [seqNum_eq_continuant_reverse, seqNum_eq_continuant_reverse, map_continuant,
    List.map_reverse, List.map_ofFn]
  rfl

/-- Semiring homomorphisms commute with `seqDen`. -/
theorem map_seqDen {R' F : Type*} [Semiring R'] [FunLike F R R'] [RingHomClass F R R']
    (f : F) (b : ℕ → R) (n : ℕ) :
    f (seqDen b n) = seqDen (fun i ↦ f (b i)) n := by
  rw [seqDen_eq_continuant_reverse, seqDen_eq_continuant_reverse, map_continuant,
    List.map_reverse, List.map_ofFn]
  rfl

/-- `seqNum b n` depends only on the prefix `b 0, …, b n`. -/
theorem seqNum_congr {b b' : ℕ → R} {n : ℕ} (h : ∀ i ≤ n, b i = b' i) :
    seqNum b n = seqNum b' n := by
  rw [seqNum_eq_continuant_reverse, seqNum_eq_continuant_reverse]
  congr 3
  funext i
  exact h i (Nat.le_of_lt_succ i.isLt)

/-- `seqDen b n` depends only on the prefix `b 1, …, b n`. -/
theorem seqDen_congr {b b' : ℕ → R} {n : ℕ} (h : ∀ i, 1 ≤ i → i ≤ n → b i = b' i) :
    seqDen b n = seqDen b' n := by
  rw [seqDen_eq_continuant_reverse, seqDen_eq_continuant_reverse]
  congr 3
  funext i
  exact h (i + 1) (Nat.succ_le_succ (Nat.zero_le _)) i.isLt

/-- Shifting a sequence right by one index turns `seqNum b n` into the `(n + 1)`-st denominator
`seqDen (fun i ↦ b (i - 1)) (n + 1)`. -/
theorem seqNum_eq_seqDen_pred (b : ℕ → R) :
    ∀ n : ℕ, seqNum b n = seqDen (fun i ↦ b (i - 1)) (n + 1)
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [seqNum_add_two, seqDen_add_two, seqNum_eq_seqDen_pred b (n + 1),
      seqNum_eq_seqDen_pred b n]
    rfl

/-- When the leading partial quotient vanishes (`b 0 = 0`), the shifted numerators coincide with
denominators of the tail sequence: `seqNum b (n + 1) = seqDen (fun i ↦ b (i + 1)) n`. -/
theorem seqNum_zero_head {b : ℕ → R} (hb0 : b 0 = 0) :
    ∀ n : ℕ, seqNum b (n + 1) = seqDen (fun i ↦ b (i + 1)) n
  | 0 => by simp [hb0]
  | 1 => by simp [hb0]
  | n + 2 => by
    rw [seqNum_add_two, seqDen_add_two, seqNum_zero_head hb0 (n + 1), seqNum_zero_head hb0 n]

end Semiring

/-! ### Commutative Semiring and Commutative Ring Identities -/

section CommSemiring

variable {R : Type*} [CommSemiring R]

/-- Over any commutative semiring `R`, `seqNum b n` equals `continuant [b 0, …, b n]`. -/
theorem seqNum_eq_continuant (b : ℕ → R) (n : ℕ) :
    seqNum b n = continuant (List.ofFn fun i : Fin (n + 1) ↦ b i) := by
  rw [seqNum_eq_continuant_reverse, continuant_reverse]

/-- Over any commutative semiring `R`, `seqDen b n` equals `continuant [b 1, …, b n]`. -/
theorem seqDen_eq_continuant (b : ℕ → R) (n : ℕ) :
    seqDen b n = continuant (List.ofFn fun i : Fin n ↦ b (i + 1)) := by
  rw [seqDen_eq_continuant_reverse, continuant_reverse]

end CommSemiring

section CommRing

variable {R : Type*} [CommRing R]

/-- Negation parity for convergent numerators: `seqNum (-b) n = (-1) ^ (n + 1) * seqNum b n`. -/
theorem seqNum_neg (b : ℕ → R) :
    ∀ n : ℕ, seqNum (-b) n = (-1 : R) ^ (n + 1) * seqNum b n
  | 0 => by simp
  | 1 => by simp [pow_two]
  | n + 2 => by
    rw [seqNum_add_two, seqNum_neg b (n + 1), seqNum_neg b n, seqNum_add_two]
    simp only [Pi.neg_apply, pow_succ]
    ring

/-- Negation parity for convergent denominators: `seqDen (-b) n = (-1) ^ n * seqDen b n`. -/
theorem seqDen_neg (b : ℕ → R) :
    ∀ n : ℕ, seqDen (-b) n = (-1 : R) ^ n * seqDen b n
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    rw [seqDen_add_two, seqDen_neg b (n + 1), seqDen_neg b n, seqDen_add_two]
    simp only [Pi.neg_apply, pow_succ]
    ring

/-- **Euler–Wallis determinant identity**: over any commutative ring `R`,
`A_n * B_{n+1} - A_{n+1} * B_n = (-1) ^ (n + 1)`. -/
theorem seqNum_mul_seqDen_succ_sub (b : ℕ → R) :
    ∀ n : ℕ, seqNum b n * seqDen b (n + 1) - seqNum b (n + 1) * seqDen b n = (-1 : R) ^ (n + 1)
  | 0 => by
    simp only [Nat.zero_add, seqNum_zero, seqDen_one, seqNum_one, seqDen_zero, pow_one]
    ring
  | n + 1 => by
    have ih := seqNum_mul_seqDen_succ_sub b n
    simp only [seqNum_add_two, seqDen_add_two, pow_succ]
    linear_combination -ih

/-- Over any commutative ring `R`, the `n`-th convergent numerator and denominator are
Bézout-coprime (`IsCoprime`). -/
theorem isCoprime_seqNum_seqDen (b : ℕ → R) (n : ℕ) :
    IsCoprime (seqNum b n) (seqDen b n) := by
  rw [seqNum_eq_continuant, seqDen_eq_continuant, List.ofFn_succ]
  simpa using isCoprime_continuant_cons (b 0) (List.ofFn fun i : Fin n ↦ b (i + 1))

end CommRing

/-! ### Möbius Tail Identities, Termination, and Periodic Quadratics over Fields -/

section Field

variable {K : Type*} [Field K]

/-- Consecutive convergent difference formula over a field `K`:
`A_{n+1} / B_{n+1} - A_n / B_n = (-1) ^ n / (B_n * B_{n+1})`. -/
theorem seqNum_div_seqDen_succ_sub (b : ℕ → K) {n : ℕ}
    (hn : seqDen b n ≠ 0) (hn1 : seqDen b (n + 1) ≠ 0) :
    seqNum b (n + 1) / seqDen b (n + 1) - seqNum b n / seqDen b n =
      (-1 : K) ^ n / (seqDen b n * seqDen b (n + 1)) := by
  have hdet := seqNum_mul_seqDen_succ_sub b n
  rw [pow_succ] at hdet
  field_simp [hn, hn1]
  linear_combination -hdet

/-- Step-1 linear tail identity: if `α 0 = b 0 + (α 1)⁻¹` and `α 1 ≠ 0`, then
`α 0 * α 1 = α 1 * seqNum b 0 + 1`. -/
theorem cf_tail_linear_zero {b α : ℕ → K}
    (h0 : α 0 = b 0 + (α 1)⁻¹) (hne : α 1 ≠ 0) :
    α 0 * α 1 = α 1 * seqNum b 0 + 1 := by
  rw [h0, seqNum_zero, add_mul, inv_mul_cancel₀ hne, mul_comm]

/-- Product identity for the Möbius tail denominator: if `α i = b i + (α (i + 1))⁻¹` and
`α (i + 1) ≠ 0` for all `i ≤ n + 1`, then
`α (n + 2) * B_{n+1} + B_n = ∏ i ∈ Finset.range (n + 2), α (i + 1)`. -/
theorem cf_tail_den_eq_prod_of_le {b α : ℕ → K} :
    ∀ {n : ℕ}, (∀ i ≤ n + 1, α i = b i + (α (i + 1))⁻¹) → (∀ i ≤ n + 1, α (i + 1) ≠ 0) →
      α (n + 2) * seqDen b (n + 1) + seqDen b n = ∏ i ∈ Finset.range (n + 2), α (i + 1)
  | 0, hrec, hne => by
    have h2 : α 2 ≠ 0 := hne 1 (by omega)
    rw [Finset.prod_range_succ, Finset.prod_range_one, seqDen_one, seqDen_zero, hrec 1 (by omega)]
    field_simp [h2]
  | n + 1, hrec, hne => by
    have ih := cf_tail_den_eq_prod_of_le (n := n)
      (fun i hi ↦ hrec i (by omega)) (fun i hi ↦ hne i (by omega))
    have h3 : α (n + 3) ≠ 0 := hne (n + 2) (by omega)
    rw [Finset.prod_range_succ, ← ih, hrec (n + 2) (by omega), seqDen_add_two]
    field_simp [h3]
    ring

/-- Automatic nonvanishing of the Möbius tail denominator under finite recurrence hypotheses. -/
theorem cf_tail_den_ne_zero_of_le {b α : ℕ → K} {n : ℕ}
    (hrec : ∀ i ≤ n + 1, α i = b i + (α (i + 1))⁻¹) (hne : ∀ i ≤ n + 1, α (i + 1) ≠ 0) :
    α (n + 2) * seqDen b (n + 1) + seqDen b n ≠ 0 := by
  rw [cf_tail_den_eq_prod_of_le hrec hne]
  exact Finset.prod_ne_zero_iff.mpr fun i hi ↦ hne i (Nat.le_of_lt_succ (Finset.mem_range.mp hi))

/-- Finite linear Möbius tail identity: if `α i = b i + (α (i + 1))⁻¹` and `α (i + 1) ≠ 0` for
all `i ≤ n + 1`, then `α 0 * (α (n + 2) * B_{n+1} + B_n) = α (n + 2) * A_{n+1} + A_n`. -/
theorem cf_tail_linear_of_le {b α : ℕ → K} :
    ∀ {n : ℕ}, (∀ i ≤ n + 1, α i = b i + (α (i + 1))⁻¹) → (∀ i ≤ n + 1, α (i + 1) ≠ 0) →
      α 0 * (α (n + 2) * seqDen b (n + 1) + seqDen b n) =
        α (n + 2) * seqNum b (n + 1) + seqNum b n
  | 0, hrec, hne => by
    have hne2 : α 2 ≠ 0 := hne 1 (by omega)
    have hden : α 2 * seqDen b 1 + seqDen b 0 = α 1 * α 2 := by
      simpa [Finset.prod_range_succ] using cf_tail_den_eq_prod_of_le (n := 0) hrec hne
    rw [hden, ← mul_assoc, cf_tail_linear_zero (hrec 0 (by omega)) (hne 0 (by omega)),
      seqNum_zero, seqNum_one, hrec 1 (by omega)]
    field_simp [hne2]
    ring
  | n + 1, hrec, hne => by
    have ih := cf_tail_linear_of_le (n := n)
      (fun i hi ↦ hrec i (by omega)) (fun i hi ↦ hne i (by omega))
    have hne3 : α (n + 3) ≠ 0 := hne (n + 2) (by omega)
    have hmul := congrArg (· * α (n + 3)) ih
    rw [hrec (n + 2) (by omega)] at hmul
    simp only [seqDen_add_two, seqNum_add_two]
    have hden :
        α (n + 3) * (b (n + 2) * seqDen b (n + 1) + seqDen b n) + seqDen b (n + 1) =
          ((b (n + 2) + (α (n + 3))⁻¹) * seqDen b (n + 1) + seqDen b n) * α (n + 3) := by
      field_simp [hne3]; ring
    have hnum :
        α (n + 3) * (b (n + 2) * seqNum b (n + 1) + seqNum b n) + seqNum b (n + 1) =
          ((b (n + 2) + (α (n + 3))⁻¹) * seqNum b (n + 1) + seqNum b n) * α (n + 3) := by
      field_simp [hne3]; ring
    rw [hden, hnum, ← mul_assoc, hmul]

/-- Finite fractional Möbius tail identity:
`α 0 = (α (n + 2) * A_{n+1} + A_n) / (α (n + 2) * B_{n+1} + B_n)`. -/
theorem cf_tail_div_of_le {b α : ℕ → K} {n : ℕ}
    (hrec : ∀ i ≤ n + 1, α i = b i + (α (i + 1))⁻¹) (hne : ∀ i ≤ n + 1, α (i + 1) ≠ 0) :
    α 0 = (α (n + 2) * seqNum b (n + 1) + seqNum b n) /
      (α (n + 2) * seqDen b (n + 1) + seqDen b n) :=
  (eq_div_iff (cf_tail_den_ne_zero_of_le hrec hne)).mpr (cf_tail_linear_of_le hrec hne)

/-- Finite convergent remainder formula:
`α 0 - A_{n+1} / B_{n+1} = (-1) ^ (n + 1) / (B_{n+1} * (α (n + 2) * B_{n+1} + B_n))`. -/
theorem cf_tail_sub_conv_of_le {b α : ℕ → K} {n : ℕ}
    (hrec : ∀ i ≤ n + 1, α i = b i + (α (i + 1))⁻¹) (hne : ∀ i ≤ n + 1, α (i + 1) ≠ 0)
    (hB : seqDen b (n + 1) ≠ 0) :
    α 0 - seqNum b (n + 1) / seqDen b (n + 1) =
      (-1 : K) ^ (n + 1) / (seqDen b (n + 1) * (α (n + 2) * seqDen b (n + 1) + seqDen b n)) := by
  have hden := cf_tail_den_ne_zero_of_le hrec hne
  have hdet := seqNum_mul_seqDen_succ_sub b n
  rw [cf_tail_div_of_le hrec hne]
  field_simp [hB, hden]
  linear_combination hdet

/-- Exact rational evaluation of a terminating continued fraction: if `α i = b i + (α (i + 1))⁻¹`
and `α (i + 1) ≠ 0` for all `i < N`, and `α N = b N`, then `seqDen b N ≠ 0` and
`α 0 = seqNum b N / seqDen b N`. -/
theorem cf_eq_seqNum_div_seqDen_of_eq {b α : ℕ → K} :
    ∀ {N : ℕ}, (∀ i < N, α i = b i + (α (i + 1))⁻¹) → (∀ i < N, α (i + 1) ≠ 0) →
      α N = b N → seqDen b N ≠ 0 ∧ α 0 = seqNum b N / seqDen b N
  | 0, _, _, h0 => by simp [h0]
  | 1, hrec, hne, h1 => by
    have hne1 : b 1 ≠ 0 := h1 ▸ hne 0 (by omega)
    refine ⟨by simpa using hne1, ?_⟩
    rw [hrec 0 (by omega), h1, seqNum_one, seqDen_one]
    field_simp [hne1]
  | n + 2, hrec, hne, hN => by
    have hden := cf_tail_den_ne_zero_of_le (b := b) (α := α) (n := n)
      (fun i hi ↦ hrec i (by omega)) (fun i hi ↦ hne i (by omega))
    have hdiv := cf_tail_div_of_le (b := b) (α := α) (n := n)
      (fun i hi ↦ hrec i (by omega)) (fun i hi ↦ hne i (by omega))
    rw [hN] at hden hdiv
    exact ⟨hden, hdiv⟩

/-- Global linear Möbius tail identity for a non-terminating continued fraction. -/
theorem cf_tail_linear {b α : ℕ → K}
    (hrec : ∀ i, α i = b i + (α (i + 1))⁻¹) (hne : ∀ i, α (i + 1) ≠ 0) (n : ℕ) :
    α 0 * (α (n + 2) * seqDen b (n + 1) + seqDen b n) =
      α (n + 2) * seqNum b (n + 1) + seqNum b n :=
  cf_tail_linear_of_le (fun i _ ↦ hrec i) (fun i _ ↦ hne i)

/-- Global fractional Möbius tail identity for a non-terminating continued fraction. -/
theorem cf_tail_div {b α : ℕ → K}
    (hrec : ∀ i, α i = b i + (α (i + 1))⁻¹) (hne : ∀ i, α (i + 1) ≠ 0) (n : ℕ) :
    α 0 = (α (n + 2) * seqNum b (n + 1) + seqNum b n) /
      (α (n + 2) * seqDen b (n + 1) + seqDen b n) :=
  cf_tail_div_of_le (fun i _ ↦ hrec i) (fun i _ ↦ hne i)

/-- Global convergent remainder formula for a non-terminating continued fraction. -/
theorem cf_tail_sub_conv {b α : ℕ → K}
    (hrec : ∀ i, α i = b i + (α (i + 1))⁻¹) (hne : ∀ i, α (i + 1) ≠ 0)
    {n : ℕ} (hB : seqDen b (n + 1) ≠ 0) :
    α 0 - seqNum b (n + 1) / seqDen b (n + 1) =
      (-1 : K) ^ (n + 1) / (seqDen b (n + 1) * (α (n + 2) * seqDen b (n + 1) + seqDen b n)) :=
  cf_tail_sub_conv_of_le (fun i _ ↦ hrec i) (fun i _ ↦ hne i) hB

/-- Purely periodic quadratic equation of period `1`: if `α₀ = b₀ + α₀⁻¹` with `α₀ ≠ 0`, then
`α₀ ^ 2 - b₀ * α₀ - 1 = 0`. -/
theorem cf_periodic_quadratic_one {b₀ α₀ : K} (h : α₀ = b₀ + α₀⁻¹) (hne : α₀ ≠ 0) :
    α₀ ^ 2 - b₀ * α₀ - 1 = 0 := by
  have hmul : α₀ * α₀ = b₀ * α₀ + 1 := by
    calc α₀ * α₀ = (b₀ + α₀⁻¹) * α₀ := by rw [← h]
      _ = b₀ * α₀ + 1 := by rw [add_mul, inv_mul_cancel₀ hne]
  linear_combination hmul

/-- Purely periodic quadratic equation of period `m + 2`: if `α (m + 2) = α 0` and
`α i = b i + (α (i + 1))⁻¹` with `α (i + 1) ≠ 0` for all `i ≤ m + 1`, then
`B_{m+1} * α 0 ^ 2 + (B_m - A_{m+1}) * α 0 - A_m = 0`. -/
theorem cf_periodic_quadratic {b α : ℕ → K} {m : ℕ}
    (hrec : ∀ i ≤ m + 1, α i = b i + (α (i + 1))⁻¹) (hne : ∀ i ≤ m + 1, α (i + 1) ≠ 0)
    (hper : α (m + 2) = α 0) :
    seqDen b (m + 1) * α 0 ^ 2 + (seqDen b m - seqNum b (m + 1)) * α 0 - seqNum b m = 0 := by
  have hlin := cf_tail_linear_of_le hrec hne
  rw [hper] at hlin
  linear_combination hlin

end Field

end PaperLib.GenContFract

/-! ### Ultrametric ($p$-adic) Convergent Norms, Valuations, and Convergence -/

namespace PaperLib.Padic

section UltrametricConvergents

variable {p : ℕ} [hp : Fact p.Prime]

private lemma p_le_norm_of_one_lt_norm {x : ℚ_[p]} (hx : 1 < ‖x‖) : (p : ℝ) ≤ ‖x‖ := by
  have hx0 : x ≠ 0 := norm_ne_zero_iff.mp (zero_lt_one.trans hx).ne'
  rw [Padic.norm_eq_zpow_neg_valuation hx0] at hx ⊢
  have h1p : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hpos : (0 : ℤ) < -x.valuation := (zpow_lt_zpow_iff_right₀ h1p).mp (by simpa using hx)
  simpa using (zpow_le_zpow_iff_right₀ h1p).mpr (show (1 : ℤ) ≤ -x.valuation by omega)

private lemma prod_zpow_eq_zpow_sum {a : ℝ} (ha : a ≠ 0) (s : Finset ℕ) (g : ℕ → ℤ) :
    ∏ i ∈ s, a ^ g i = a ^ (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, zpow_add₀ ha]

private lemma valuation_eq_sum_of_norm_eq_prod {s : Finset ℕ} {x : ℚ_[p]} {f : ℕ → ℚ_[p]}
    (hx : x ≠ 0) (hf : ∀ i ∈ s, f i ≠ 0) (hnorm : ‖x‖ = ∏ i ∈ s, ‖f i‖) :
    x.valuation = ∑ i ∈ s, (f i).valuation := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h1p : (1 : ℝ) < p := Nat.one_lt_cast.mpr hp.out.one_lt
  have hprod : ∏ i ∈ s, ‖f i‖ = (p : ℝ) ^ (-(∑ i ∈ s, (f i).valuation)) := by
    calc ∏ i ∈ s, ‖f i‖
        = ∏ i ∈ s, (p : ℝ) ^ (-(f i).valuation) :=
          Finset.prod_congr rfl fun i hi ↦ Padic.norm_eq_zpow_neg_valuation (hf i hi)
      _ = (p : ℝ) ^ (-(∑ i ∈ s, (f i).valuation)) := by
          rw [prod_zpow_eq_zpow_sum hp0, Finset.sum_neg_distrib]
  rw [Padic.norm_eq_zpow_neg_valuation hx, hprod] at hnorm
  have hneg := (zpow_right_strictMono₀ h1p).injective hnorm
  omega

private lemma cauchySeq_of_tendsto_dist_succ {X : Type*} [PseudoMetricSpace X]
    [IsUltrametricDist X] {u : ℕ → X}
    (hu : Filter.Tendsto (fun n ↦ dist (u n) (u (n + 1))) Filter.atTop (nhds 0)) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff]
  intro ε hε
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hu) ε hε
  have hstep : ∀ n ≥ N, dist (u n) (u (n + 1)) < ε := fun n hn ↦ by
    simpa [Real.dist_eq, abs_of_nonneg dist_nonneg] using hN n hn
  have hbase : ∀ k : ℕ, dist (u N) (u (N + k)) < ε := fun k ↦ by
    induction k with
    | zero => simpa using hε
    | succ k ih =>
      exact (dist_triangle_max (u N) (u (N + k)) (u (N + k + 1))).trans_lt
        (max_lt ih (hstep (N + k) (Nat.le_add_right N k)))
  refine ⟨N, fun m hm n hn ↦ ?_⟩
  obtain ⟨km, rfl⟩ := Nat.exists_eq_add_of_le hm
  obtain ⟨kn, rfl⟩ := Nat.exists_eq_add_of_le hn
  exact (dist_triangle_max (u (N + km)) (u N) (u (N + kn))).trans_lt
    (max_lt (dist_comm (u N) (u (N + km)) ▸ hbase km) (hbase kn))

private lemma one_le_prod_real {s : Finset ℕ} {f : ℕ → ℝ} (hf : ∀ i ∈ s, 1 ≤ f i) :
    1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha1 : 1 ≤ f a := hf a (Finset.mem_insert_self a s)
    have hs1 : 1 ≤ ∏ i ∈ s, f i := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    nlinarith

/-- **Ultrametric denominator norm formula**: under the unified Browkin condition
`∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖`, the `n`-th convergent denominator satisfies
`‖B_n‖ = ∏ i ∈ Finset.Ico 1 (n + 1), ‖b i‖`. -/
theorem norm_seqDen_eq_prod {b : ℕ → ℚ_[p]}
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) :
    ∀ n : ℕ, ‖GenContFract.seqDen b n‖ = ∏ i ∈ Finset.Ico 1 (n + 1), ‖b i‖
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have ih1 := norm_seqDen_eq_prod hb (n + 1)
    have ih0 := norm_seqDen_eq_prod hb n
    have hge1 : 1 ≤ ‖GenContFract.seqDen b n‖ := by
      rw [ih0]
      exact one_le_prod_real fun i hi ↦ (hb i (Finset.mem_Ico.mp hi).1).1
    have hlt_pair : 1 < ‖b (n + 1)‖ * ‖b (n + 2)‖ := (hb (n + 1) (by omega)).2
    have hmul_eq :
        ‖b (n + 2) * GenContFract.seqDen b (n + 1)‖ =
          ‖GenContFract.seqDen b n‖ * (‖b (n + 1)‖ * ‖b (n + 2)‖) := by
      rw [norm_mul, ih1, Finset.prod_Ico_succ_top (by omega), ← ih0]
      ring
    have hlt : ‖GenContFract.seqDen b n‖ < ‖b (n + 2) * GenContFract.seqDen b (n + 1)‖ := by
      rw [hmul_eq]; nlinarith
    rw [GenContFract.seqDen_add_two, Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le,
      norm_mul, ih1, mul_comm, ← Finset.prod_Ico_succ_top (by omega)]

/-- Under the unified Browkin condition, every convergent denominator satisfies `1 ≤ ‖B_n‖`. -/
theorem one_le_norm_seqDen {b : ℕ → ℚ_[p]}
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) (n : ℕ) :
    1 ≤ ‖GenContFract.seqDen b n‖ := by
  rw [norm_seqDen_eq_prod hb]
  exact one_le_prod_real fun i hi ↦ (hb i (Finset.mem_Ico.mp hi).1).1

/-- Under the unified Browkin condition, every convergent denominator `B_n` is nonzero. -/
theorem seqDen_ne_zero {b : ℕ → ℚ_[p]}
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) (n : ℕ) :
    GenContFract.seqDen b n ≠ 0 :=
  norm_ne_zero_iff.mp (zero_lt_one.trans_le (one_le_norm_seqDen hb n)).ne'

/-- Under the unified Browkin condition, `‖B_n‖ < ‖b (n + 2) * B_{n+1}‖` for every `n`. -/
theorem norm_seqDen_lt_mul_seqDen_succ {b : ℕ → ℚ_[p]}
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) (n : ℕ) :
    ‖GenContFract.seqDen b n‖ < ‖b (n + 2) * GenContFract.seqDen b (n + 1)‖ := by
  have hge1 : 1 ≤ ‖GenContFract.seqDen b n‖ := one_le_norm_seqDen hb n
  have hlt_pair : 1 < ‖b (n + 1)‖ * ‖b (n + 2)‖ := (hb (n + 1) (by omega)).2
  rw [norm_mul, norm_seqDen_eq_prod hb (n + 1), Finset.prod_Ico_succ_top (by omega),
    ← norm_seqDen_eq_prod hb n]
  nlinarith

/-- Under the unified Browkin condition, `v_p(b (n + 2) * B_{n+1}) < v_p(B_n)` for every `n`. -/
theorem valuation_mul_seqDen_succ_lt {b : ℕ → ℚ_[p]}
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) (n : ℕ) :
    (b (n + 2) * GenContFract.seqDen b (n + 1)).valuation <
      (GenContFract.seqDen b n).valuation := by
  have hlt := norm_seqDen_lt_mul_seqDen_succ hb n
  have hne1 : b (n + 2) * GenContFract.seqDen b (n + 1) ≠ 0 :=
    norm_ne_zero_iff.mp ((norm_nonneg _).trans_lt hlt).ne'
  rw [Padic.norm_eq_zpow_neg_valuation (seqDen_ne_zero hb n),
    Padic.norm_eq_zpow_neg_valuation hne1] at hlt
  have hneg := (zpow_lt_zpow_iff_right₀ (Nat.one_lt_cast.mpr hp.out.one_lt)).mp hlt
  omega

/-- **Ultrametric denominator valuation formula**: under the unified Browkin condition,
`v_p(B_n) = ∑ i ∈ Finset.Ico 1 (n + 1), v_p(b i)`. -/
theorem valuation_seqDen_eq_sum {b : ℕ → ℚ_[p]}
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) (n : ℕ) :
    (GenContFract.seqDen b n).valuation = ∑ i ∈ Finset.Ico 1 (n + 1), (b i).valuation :=
  valuation_eq_sum_of_norm_eq_prod (seqDen_ne_zero hb n)
    (fun i hi ↦ norm_ne_zero_iff.mp (zero_lt_one.trans_le (hb i (Finset.mem_Ico.mp hi).1).1).ne')
    (norm_seqDen_eq_prod hb n)

private lemma browkin_pred_cond {b : ℕ → ℚ_[p]}
    (hb0 : 1 ≤ ‖b 0‖) (hb01 : 1 < ‖b 0‖ * ‖b 1‖)
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) :
    ∀ i ≥ 1, 1 ≤ ‖b (i - 1)‖ ∧ 1 < ‖b (i - 1)‖ * ‖b i‖
  | 0, hi => by omega
  | 1, _ => ⟨hb0, hb01⟩
  | k + 2, _ => hb (k + 1) (by omega)

/-- **Ultrametric numerator norm formula**: under the unified Browkin condition together with
`1 ≤ ‖b 0‖` and `1 < ‖b 0‖ * ‖b 1‖`, `‖A_n‖ = ∏ i ∈ Finset.range (n + 1), ‖b i‖`. -/
theorem norm_seqNum_eq_prod {b : ℕ → ℚ_[p]}
    (hb0 : 1 ≤ ‖b 0‖) (hb01 : 1 < ‖b 0‖ * ‖b 1‖)
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) (n : ℕ) :
    ‖GenContFract.seqNum b n‖ = ∏ i ∈ Finset.range (n + 1), ‖b i‖ := by
  rw [GenContFract.seqNum_eq_seqDen_pred,
    norm_seqDen_eq_prod (browkin_pred_cond hb0 hb01 hb) (n + 1)]
  refine Finset.prod_bij (fun i _ ↦ i - 1) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ h ↦ ?_)
    (fun j hj ↦ ⟨j + 1, ?_, by omega⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Ico] at hi; exact Finset.mem_range.mpr (by omega)
  · simp only [Finset.mem_Ico] at hi₁ hi₂; omega
  · simp only [Finset.mem_range] at hj; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩

/-- Under the unified Browkin condition with `1 ≤ ‖b 0‖` and `1 < ‖b 0‖ * ‖b 1‖`, every convergent
numerator `A_n` is nonzero. -/
theorem seqNum_ne_zero {b : ℕ → ℚ_[p]}
    (hb0 : 1 ≤ ‖b 0‖) (hb01 : 1 < ‖b 0‖ * ‖b 1‖)
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) (n : ℕ) :
    GenContFract.seqNum b n ≠ 0 := by
  rw [GenContFract.seqNum_eq_seqDen_pred]
  exact seqDen_ne_zero (browkin_pred_cond hb0 hb01 hb) (n + 1)

/-- **Ultrametric numerator valuation formula**: under the unified Browkin condition together with
`1 ≤ ‖b 0‖` and `1 < ‖b 0‖ * ‖b 1‖`, `v_p(A_n) = ∑ i ∈ Finset.range (n + 1), v_p(b i)`. -/
theorem valuation_seqNum_eq_sum {b : ℕ → ℚ_[p]}
    (hb0 : 1 ≤ ‖b 0‖) (hb01 : 1 < ‖b 0‖ * ‖b 1‖)
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) (n : ℕ) :
    (GenContFract.seqNum b n).valuation = ∑ i ∈ Finset.range (n + 1), (b i).valuation := by
  refine valuation_eq_sum_of_norm_eq_prod (seqNum_ne_zero hb0 hb01 hb n) (fun i _ ↦ ?_)
    (norm_seqNum_eq_prod hb0 hb01 hb n)
  rcases eq_or_ne i 0 with rfl | hi
  · exact norm_ne_zero_iff.mp (zero_lt_one.trans_le hb0).ne'
  · exact norm_ne_zero_iff.mp (zero_lt_one.trans_le (hb i (Nat.one_le_iff_ne_zero.mpr hi)).1).ne'

/-- **Shifted numerator norm formula for `b 0 = 0`**: under the unified Browkin condition, when
`b 0 = 0` and `n ≥ 1`, `‖A_n‖ = ∏ i ∈ Finset.Ico 2 (n + 1), ‖b i‖`. -/
theorem norm_seqNum_eq_prod_of_zero {b : ℕ → ℚ_[p]}
    (hb0 : b 0 = 0) (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖)
    {n : ℕ} (hn : 1 ≤ n) :
    ‖GenContFract.seqNum b n‖ = ∏ i ∈ Finset.Ico 2 (n + 1), ‖b i‖ := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [GenContFract.seqNum_zero_head hb0,
    norm_seqDen_eq_prod (fun i hi ↦ hb (i + 1) (by omega)) m]
  refine Finset.prod_bij (fun i _ ↦ i + 1) (fun i hi ↦ ?_) (fun _ _ _ _ h ↦ by omega)
    (fun j hj ↦ ⟨j - 1, ?_, ?_⟩) (fun _ _ ↦ rfl)
  · simp only [Finset.mem_Ico] at hi ⊢; omega
  · simp only [Finset.mem_Ico] at hj ⊢; omega
  · simp only [Finset.mem_Ico] at hj; omega

/-- Under the unified Browkin condition, when `b 0 = 0` and `n ≥ 1`, `A_n ≠ 0`. -/
theorem seqNum_ne_zero_of_zero {b : ℕ → ℚ_[p]}
    (hb0 : b 0 = 0) (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖)
    {n : ℕ} (hn : 1 ≤ n) :
    GenContFract.seqNum b n ≠ 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [GenContFract.seqNum_zero_head hb0]
  exact seqDen_ne_zero (fun i hi ↦ hb (i + 1) (by omega)) m

/-- **Shifted numerator valuation formula for `b 0 = 0`**: under the unified Browkin condition, when
`b 0 = 0` and `n ≥ 1`, `v_p(A_n) = ∑ i ∈ Finset.Ico 2 (n + 1), v_p(b i)`. -/
theorem valuation_seqNum_eq_sum_of_zero {b : ℕ → ℚ_[p]}
    (hb0 : b 0 = 0) (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖)
    {n : ℕ} (hn : 1 ≤ n) :
    (GenContFract.seqNum b n).valuation = ∑ i ∈ Finset.Ico 2 (n + 1), (b i).valuation :=
  valuation_eq_sum_of_norm_eq_prod (seqNum_ne_zero_of_zero hb0 hb hn)
    (fun i hi ↦ norm_ne_zero_iff.mp
      (zero_lt_one.trans_le (hb i (by have := (Finset.mem_Ico.mp hi).1; omega)).1).ne')
    (norm_seqNum_eq_prod_of_zero hb0 hb hn)

/-- **Exponential lower bound on convergent denominators**: under the unified Browkin condition,
`(p : ℝ) ^ (n / 2) ≤ ‖B_n‖` for all `n`. -/
theorem p_pow_div_two_le_norm_seqDen {b : ℕ → ℚ_[p]}
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) :
    ∀ n : ℕ, (p : ℝ) ^ (n / 2) ≤ ‖GenContFract.seqDen b n‖
  | 0 => by simp
  | 1 => by simpa using (hb 1 le_rfl).1
  | n + 2 => by
    have hpair : (p : ℝ) ≤ ‖b (n + 1)‖ * ‖b (n + 2)‖ := by
      have hlt : 1 < ‖b (n + 1) * b (n + 2)‖ := by
        simpa [norm_mul] using (hb (n + 1) (by omega)).2
      simpa [norm_mul] using p_le_norm_of_one_lt_norm hlt
    have hnorm :
        ‖GenContFract.seqDen b (n + 2)‖ =
          ‖GenContFract.seqDen b n‖ * (‖b (n + 1)‖ * ‖b (n + 2)‖) := by
      rw [norm_seqDen_eq_prod hb (n + 2), Finset.prod_Ico_succ_top (by omega),
        Finset.prod_Ico_succ_top (by omega), ← norm_seqDen_eq_prod hb n, mul_assoc]
    rw [show (n + 2) / 2 = n / 2 + 1 by omega, pow_succ, hnorm]
    exact mul_le_mul (p_pow_div_two_le_norm_seqDen hb n) hpair (Nat.cast_nonneg p) (norm_nonneg _)

/-- Under the unified Browkin condition, `‖B_n‖ → +∞` as `n → ∞`. -/
theorem tendsto_norm_seqDen_atTop {b : ℕ → ℚ_[p]}
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) :
    Filter.Tendsto (fun n ↦ ‖GenContFract.seqDen b n‖) Filter.atTop Filter.atTop := by
  have hdiv : Filter.Tendsto (fun n : ℕ ↦ n / 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_atTop.mpr fun M ↦ ⟨2 * M, fun n hn ↦ by omega⟩
  exact Filter.tendsto_atTop_mono (p_pow_div_two_le_norm_seqDen hb)
    ((tendsto_pow_atTop_atTop_of_one_lt (Nat.one_lt_cast.mpr hp.out.one_lt)).comp hdiv)

/-- Distance between consecutive convergents in `ℚ_[p]`:
`‖A_{n+1} / B_{n+1} - A_n / B_n‖ = (‖B_n‖ * ‖B_{n+1}‖)⁻¹`. -/
theorem norm_seqNum_div_seqDen_succ_sub {b : ℕ → ℚ_[p]}
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) (n : ℕ) :
    ‖GenContFract.seqNum b (n + 1) / GenContFract.seqDen b (n + 1) -
        GenContFract.seqNum b n / GenContFract.seqDen b n‖ =
      (‖GenContFract.seqDen b n‖ * ‖GenContFract.seqDen b (n + 1)‖)⁻¹ := by
  rw [GenContFract.seqNum_div_seqDen_succ_sub b (seqDen_ne_zero hb n)
    (seqDen_ne_zero hb (n + 1)), norm_div, norm_pow, norm_neg, norm_one, one_pow,
    norm_mul, one_div]

/-- Under the unified Browkin condition, the convergent sequence `n ↦ A_n / B_n` is Cauchy in
`ℚ_[p]`. -/
theorem cauchySeq_seqNum_div_seqDen {b : ℕ → ℚ_[p]}
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) :
    CauchySeq (fun n ↦ GenContFract.seqNum b n / GenContFract.seqDen b n) := by
  refine cauchySeq_of_tendsto_dist_succ ?_
  have hinv := tendsto_inv_atTop_zero.comp (tendsto_norm_seqDen_atTop hb)
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hinv
  rw [dist_comm, dist_eq_norm, norm_seqNum_div_seqDen_succ_sub hb n]
  have h0 : 0 < ‖GenContFract.seqDen b n‖ := zero_lt_one.trans_le (one_le_norm_seqDen hb n)
  exact inv_anti₀ h0 (le_mul_of_one_le_right h0.le (one_le_norm_seqDen hb (n + 1)))

/-- **Ultrametric convergence of $p$-adic continued fractions**: under the unified Browkin
condition, the convergent sequence `n ↦ A_n / B_n` converges in `ℚ_[p]`. -/
theorem exists_tendsto_seqNum_div_seqDen {b : ℕ → ℚ_[p]}
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) :
    ∃ L : ℚ_[p], Filter.Tendsto
      (fun n ↦ GenContFract.seqNum b n / GenContFract.seqDen b n) Filter.atTop (nhds L) :=
  cauchySeq_tendsto_of_complete (cauchySeq_seqNum_div_seqDen hb)

/-- Exact $p$-adic error norm for the `(n + 1)`-st convergent of a trajectory `α`:
`‖α 0 - A_{n+1} / B_{n+1}‖ = (‖B_{n+1}‖ * ‖B_{n+2}‖)⁻¹`. -/
theorem norm_sub_seqNum_div_seqDen_succ {b α : ℕ → ℚ_[p]}
    (hrec : ∀ i, α i = b i + (α (i + 1))⁻¹) (hne : ∀ i, α (i + 1) ≠ 0)
    (hnorm : ∀ i ≥ 1, ‖α i‖ = ‖b i‖)
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) (n : ℕ) :
    ‖α 0 - GenContFract.seqNum b (n + 1) / GenContFract.seqDen b (n + 1)‖ =
      (‖GenContFract.seqDen b (n + 1)‖ * ‖GenContFract.seqDen b (n + 2)‖)⁻¹ := by
  have hlt : ‖GenContFract.seqDen b n‖ < ‖α (n + 2) * GenContFract.seqDen b (n + 1)‖ := by
    rw [norm_mul, hnorm (n + 2) (by omega), ← norm_mul]
    exact norm_seqDen_lt_mul_seqDen_succ hb n
  have htail_norm :
      ‖α (n + 2) * GenContFract.seqDen b (n + 1) + GenContFract.seqDen b n‖ =
        ‖GenContFract.seqDen b (n + 2)‖ := by
    rw [Padic.add_eq_max_of_ne hlt.ne', max_eq_left hlt.le, norm_mul, hnorm (n + 2) (by omega),
      norm_seqDen_eq_prod hb (n + 2), Finset.prod_Ico_succ_top (by omega),
      ← norm_seqDen_eq_prod hb (n + 1), mul_comm]
  rw [GenContFract.cf_tail_sub_conv hrec hne (seqDen_ne_zero hb (n + 1)), norm_div, norm_pow,
    norm_neg, norm_one, one_pow, norm_mul, htail_norm, one_div]

/-- **Exact limit identification in `ℚ_[p]`**: if `α : ℕ → ℚ_[p]` satisfies
`α i = b i + (α (i + 1))⁻¹`, `α (i + 1) ≠ 0`, `‖α i‖ = ‖b i‖` for `i ≥ 1`, and the unified
Browkin condition `hb`, then `A_n / B_n → α 0` in `ℚ_[p]`. -/
theorem tendsto_seqNum_div_seqDen {b α : ℕ → ℚ_[p]}
    (hrec : ∀ i, α i = b i + (α (i + 1))⁻¹) (hne : ∀ i, α (i + 1) ≠ 0)
    (hnorm : ∀ i ≥ 1, ‖α i‖ = ‖b i‖)
    (hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖) :
    Filter.Tendsto (fun n ↦ GenContFract.seqNum b n / GenContFract.seqDen b n)
      Filter.atTop (nhds (α 0)) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 1, tendsto_iff_norm_sub_tendsto_zero]
  have hinv := tendsto_inv_atTop_zero.comp
    ((tendsto_norm_seqDen_atTop hb).comp (Filter.tendsto_add_atTop_nat 1))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun n ↦ ?_) hinv
  rw [norm_sub_rev, norm_sub_seqNum_div_seqDen_succ hrec hne hnorm hb n]
  have h1 : 0 < ‖GenContFract.seqDen b (n + 1)‖ :=
    zero_lt_one.trans_le (one_le_norm_seqDen hb (n + 1))
  exact inv_anti₀ h1 (le_mul_of_one_le_right h1.le (one_le_norm_seqDen hb (n + 2)))

end UltrametricConvergents

/-! ### Non-Vacuity and Sharpness Witnesses on `ℚ_[3]` -/

section Witnesses

/-- Domain-authentic non-vacuity witness on `ℚ_[3]` with constant partial-quotient sequence
`b_i = 1/3`: `‖B_n‖ = 3 ^ n`, `‖A_n‖ = 3 ^ (n + 1)`, `v_3(B_n) = -n`, and `A_n / B_n` converges
in `ℚ_[3]`. -/
private theorem convergent_padic_three_witness :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let b : ℕ → ℚ_[3] := fun _ ↦ (3 : ℚ_[3])⁻¹
    (∀ n, ‖GenContFract.seqDen b n‖ = (3 : ℝ) ^ n) ∧
      (∀ n, ‖GenContFract.seqNum b n‖ = (3 : ℝ) ^ (n + 1)) ∧
      (∀ n, (GenContFract.seqDen b n).valuation = -(n : ℤ)) ∧
      ∃ L : ℚ_[3], Filter.Tendsto
        (fun n ↦ GenContFract.seqNum b n / GenContFract.seqDen b n) Filter.atTop (nhds L) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let b : ℕ → ℚ_[3] := fun _ ↦ (3 : ℚ_[3])⁻¹
  have hnorm_b : ∀ i, ‖b i‖ = (3 : ℝ) := fun _ ↦ by
    change ‖((3 : ℕ) : ℚ_[3])⁻¹‖ = (3 : ℝ)
    rw [norm_inv, Padic.norm_p, inv_inv, Nat.cast_ofNat]
  have hval_b : ∀ i, (b i).valuation = -1 := fun _ ↦ by
    change (((3 : ℕ) : ℚ_[3])⁻¹).valuation = -1
    rw [Padic.valuation_inv, Padic.valuation_p]
  have hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖ := fun _ _ ↦ by
    simp only [hnorm_b]; norm_num
  have hb0 : 1 ≤ ‖b 0‖ := by simp only [hnorm_b]; norm_num
  have hb01 : 1 < ‖b 0‖ * ‖b 1‖ := by simp only [hnorm_b]; norm_num
  refine ⟨fun n ↦ ?_, fun n ↦ ?_, fun n ↦ ?_, exists_tendsto_seqNum_div_seqDen hb⟩
  · rw [norm_seqDen_eq_prod hb]; simp [hnorm_b]
  · rw [norm_seqNum_eq_prod hb0 hb01 hb]; simp [hnorm_b]
  · rw [valuation_seqDen_eq_sum hb]; simp [hval_b]

/-- Domain-authentic `b 0 = 0` sharpness witness on `ℚ_[3]`: taking `b 0 = 0` and `b_i = 1/3` for
`i ≥ 1`, the shifted formula gives `‖A_n‖ = 3 ^ (n - 1)` for `n ≥ 1`, while at `n = 1` the
unshifted product vanishes (`‖A_1‖ = 1 ≠ 0 = ∏ i ∈ Finset.range 2, ‖b i‖`). -/
private theorem convergent_padic_three_zero_head_witness :
    have : Fact (Nat.Prime 3) := ⟨by decide⟩
    let b : ℕ → ℚ_[3] := fun i ↦ if i = 0 then 0 else (3 : ℚ_[3])⁻¹
    (∀ n ≥ 1, ‖GenContFract.seqNum b n‖ = (3 : ℝ) ^ (n - 1)) ∧
      ‖GenContFract.seqNum b 1‖ ≠ ∏ i ∈ Finset.range 2, ‖b i‖ := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  let b : ℕ → ℚ_[3] := fun i ↦ if i = 0 then 0 else (3 : ℚ_[3])⁻¹
  have hb0 : b 0 = 0 := rfl
  have hnorm_pos : ∀ i ≥ 1, ‖b i‖ = (3 : ℝ) := fun i hi ↦ by
    have hne : i ≠ 0 := by omega
    change ‖if i = 0 then (0 : ℚ_[3]) else ((3 : ℕ) : ℚ_[3])⁻¹‖ = (3 : ℝ)
    rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hne), norm_inv, Padic.norm_p, inv_inv,
      Nat.cast_ofNat]
  have hb : ∀ i ≥ 1, 1 ≤ ‖b i‖ ∧ 1 < ‖b i‖ * ‖b (i + 1)‖ := fun i hi ↦ by
    rw [hnorm_pos i hi, hnorm_pos (i + 1) (by omega)]; norm_num
  refine ⟨fun n hn ↦ ?_, ?_⟩
  · rw [norm_seqNum_eq_prod_of_zero hb0 hb hn]
    have hprod : ∏ i ∈ Finset.Ico 2 (n + 1), ‖b i‖ = ∏ _i ∈ Finset.Ico 2 (n + 1), (3 : ℝ) :=
      Finset.prod_congr rfl fun i hi ↦ hnorm_pos i (by have := (Finset.mem_Ico.mp hi).1; omega)
    rw [hprod, Finset.prod_const, Nat.card_Ico, show n + 1 - 2 = n - 1 by omega]
  · rw [norm_seqNum_eq_prod_of_zero hb0 hb le_rfl]
    simp [Finset.prod_range_succ]

end Witnesses

end PaperLib.Padic
