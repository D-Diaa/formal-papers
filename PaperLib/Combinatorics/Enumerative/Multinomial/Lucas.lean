module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.ZMod.Basic

import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Prime.Factorial

/-!
# Multinomial Lucas Theorem and Base-$p$ Digit Sums

This module develops the multinomial generalization of Lucas's theorem modulo a prime `p`, the
exact carry-free non-vanishing characterization in `ZMod p` (with a base-$3$ specialization for
three-part multinomial coefficients of weight $3^k - 1$), and fixed-length base-$b$ digit sums
`PaperLib.Nat.digitSumRange`:

1. **Radix complement and carry-free identities**: `(b ^ k - 1 - x) / b ^ j % b =
   b - 1 - x / b ^ j % b` for `1 ≤ b`, `x < b ^ k`, `j < k`
   (`PaperLib.Nat.pow_sub_one_sub_div_pow_mod`, `PaperLib.Nat.three_pow_sub_one_sub_div_pow_mod`),
   and `PaperLib.Nat.sum_div_pow_mod_eq_iff_sum_div_pow_mod_lt`.
2. **Multinomial Lucas theorem modulo prime `p`**: `PaperLib.Nat.multinomial_modEq_mul_div`,
   `PaperLib.Nat.multinomial_modEq_prod_range`, `PaperLib.Nat.cast_multinomial_zmod_eq_prod_range`,
   carry-free reductions (`PaperLib.Nat.multinomial_modEq_prod_range_of_no_carry`,
   `PaperLib.Nat.cast_multinomial_zmod_eq_prod_range_of_no_carry`), carry-free equivalences
   (`PaperLib.Nat.cast_multinomial_zmod_ne_zero_iff_range`,
   `PaperLib.Nat.cast_multinomial_zmod_ne_zero_iff`, `PaperLib.Nat.not_dvd_multinomial_iff`,
   `PaperLib.Nat.cast_multinomial_zmod_ne_zero_iff_lt`), and base-$3$ complement specialization
   (`PaperLib.Nat.zmod_three_multinomial_fin_three_ne_zero_iff`).
3. **Base-$b$ digit sums (`PaperLib.Nat.digitSumRange`)**: `PaperLib.Nat.digitSumRange`,
   boundary/recurrence lemmas, upper bounds (`PaperLib.Nat.digitSumRange_le`,
   `PaperLib.Nat.digitSumRange_le_self`), complement duality
   (`PaperLib.Nat.digitSumRange_sub_pow_sub_one`), range totals
   (`PaperLib.Nat.two_mul_sum_range_digitSumRange`, `PaperLib.Nat.sum_range_digitSumRange_three`,
   `PaperLib.Nat.sum_range_cast_digitSumRange_three_real`), and exponential generating identity
   (`PaperLib.Nat.sum_range_pow_digitSumRange`) over commutative semirings.

All results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.Nat.digitSumRange`: fixed-length base-`b` digit sum of `n` over the first `k` places.

## Main results

- `PaperLib.Nat.pow_sub_one_sub_div_pow_mod`, `PaperLib.Nat.pow_sub_one_div_pow_mod`,
  `PaperLib.Nat.three_pow_sub_one_sub_div_pow_mod`,
  `PaperLib.Nat.sum_div_pow_mod_eq_iff_sum_div_pow_mod_lt`: radix complement digit identities and
  carry-free sum criterion.
- `PaperLib.Nat.multinomial_modEq_mul_div`, `PaperLib.Nat.multinomial_modEq_prod_range`,
  `PaperLib.Nat.cast_multinomial_zmod_eq_prod_range`,
  `PaperLib.Nat.multinomial_modEq_prod_range_of_no_carry`,
  `PaperLib.Nat.cast_multinomial_zmod_eq_prod_range_of_no_carry`,
  `PaperLib.Nat.cast_multinomial_zmod_ne_zero_iff_range`,
  `PaperLib.Nat.cast_multinomial_zmod_ne_zero_iff`, `PaperLib.Nat.not_dvd_multinomial_iff`,
  `PaperLib.Nat.cast_multinomial_zmod_ne_zero_iff_lt`,
  `PaperLib.Nat.zmod_three_multinomial_fin_three_ne_zero_iff`: multinomial Lucas theorem,
  carry-free equivalences, and base-$3$ specialization.
- `PaperLib.Nat.digitSumRange_def`, `PaperLib.Nat.digitSumRange_zero_len`,
  `PaperLib.Nat.digitSumRange_succ`, `PaperLib.Nat.digitSumRange_succ_eq_mod_add_div`,
  `PaperLib.Nat.digitSumRange_zero_arg`, `PaperLib.Nat.digitSumRange_one_base`,
  `PaperLib.Nat.digitSumRange_mul_add`, `PaperLib.Nat.digitSumRange_le`,
  `PaperLib.Nat.digitSumRange_le_self`, `PaperLib.Nat.digitSumRange_sub_pow_sub_one`,
  `PaperLib.Nat.two_mul_sum_range_digitSumRange`, `PaperLib.Nat.sum_range_digitSumRange_three`,
  `PaperLib.Nat.sum_range_cast_digitSumRange_three_real`,
  `PaperLib.Nat.sum_range_pow_digitSumRange`: fixed-length base-$b$ digit sums, total sums, and
  generating identity.

## References

- N. J. Fine (1947), "Binomial Coefficients Modulo a Prime", *The American Mathematical Monthly*
  **54** (10), 589, `doi:10.2307/2304500`.
- F. Howard (1974), "The number of multinomial coefficients divisible by a fixed power of a
  prime", *Pacific Journal of Mathematics* **50** (1), 99–108, `doi:10.2140/pjm.1974.50.99`.
- L. Comtet (1974), *Advanced Combinatorics*, Springer, `doi:10.1007/978-94-010-2196-8`.
- R. P. Stanley (2011), *Enumerative Combinatorics*, Cambridge University Press,
  `doi:10.1017/cbo9781139058520`.
- B. Sagan (2020), *Combinatorics: The Art of Counting*, American Mathematical Society,
  `doi:10.1090/gsm/210`.
-/

public section

open scoped Nat
open Nat (multinomial multinomial_cons multinomial_spec multinomial_univ_three)

namespace PaperLib

namespace Nat

/-! ### Base-`b` digit extraction and complement identities -/

private lemma sum_range_div_pow_mod_mul_pow {b k x : ℕ} (hb : 1 ≤ b) (hx : x < b ^ k) :
    ∑ j ∈ Finset.range k, x / b ^ j % b * b ^ j = x := by
  induction k generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    simp [hx0]
  | succ k ih =>
    have hb_pos : 0 < b := hb
    have hdiv : x / b < b ^ k := Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hx)
    rw [Finset.sum_range_succ']
    simp only [pow_zero, Nat.div_one, mul_one]
    have hshift : ∑ j ∈ Finset.range k, x / b ^ (j + 1) % b * b ^ (j + 1) =
        b * ∑ j ∈ Finset.range k, (x / b) / b ^ j % b * b ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm b (b ^ j)]
      ring
    rw [hshift, ih hdiv, Nat.div_add_mod]

private lemma sum_range_mul_pow_lt {b k : ℕ} {d : ℕ → ℕ} (hb : 1 ≤ b)
    (hd : ∀ j ∈ Finset.range k, d j < b) :
    ∑ j ∈ Finset.range k, d j * b ^ j < b ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ']
    have hprev := ih fun j hj ↦ hd j (Finset.mem_range.mpr (by
      have := Finset.mem_range.mp hj; omega))
    have hdk : d k < b := hd k (Finset.mem_range.mpr (Nat.lt_succ_self k))
    have hdk_le : d k ≤ b - 1 := by omega
    calc
      ∑ j ∈ Finset.range k, d j * b ^ j + d k * b ^ k
          < b ^ k + d k * b ^ k := by omega
      _ = (d k + 1) * b ^ k := by ring
      _ ≤ b * b ^ k := Nat.mul_le_mul_right _ (by omega)

private lemma sum_range_mul_pow_div_pow_mod {b k : ℕ} {d : ℕ → ℕ} (hb : 1 ≤ b)
    (hd : ∀ j ∈ Finset.range k, d j < b) {j : ℕ} (hj : j ∈ Finset.range k) :
    (∑ m ∈ Finset.range k, d m * b ^ m) / b ^ j % b = d j := by
  induction k generalizing d j with
  | zero => simp at hj
  | succ k ih =>
    have hb_pos : 0 < b := hb
    have hd0 : d 0 < b := hd 0 (Finset.mem_range.mpr (Nat.succ_pos k))
    have hsplit : ∑ m ∈ Finset.range (k + 1), d m * b ^ m =
        d 0 + b * ∑ m ∈ Finset.range k, d (m + 1) * b ^ m := by
      rw [Finset.sum_range_succ', pow_zero, mul_one, add_comm, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [pow_succ']
      ring
    rw [hsplit]
    rcases j with _ | j
    · rw [pow_zero, Nat.div_one, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hd0]
    · have hj' : j ∈ Finset.range k := Finset.mem_range.mpr (by
        have := Finset.mem_range.mp hj; omega)
      have hd' : ∀ m ∈ Finset.range k, d (m + 1) < b := fun m hm ↦
        hd (m + 1) (Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
      rw [pow_succ', ← Nat.div_div_eq_div_mul, Nat.add_mul_div_left _ _ hb_pos,
        Nat.div_eq_of_lt hd0, zero_add]
      exact ih hd' hj'

/-- Equivalence between carry-free base-`b` digit sums across `s` and all positional digit sums
being strictly less than `b`, assuming `∑ i ∈ s, a i < b ^ k` and `1 ≤ b`. -/
theorem sum_div_pow_mod_eq_iff_sum_div_pow_mod_lt {ι : Type*} {b : ℕ} (hb : 1 ≤ b)
    {s : Finset ι} {a : ι → ℕ} {k : ℕ} (hk : ∑ i ∈ s, a i < b ^ k) :
    (∀ j ∈ Finset.range k, ∑ i ∈ s, a i / b ^ j % b = (∑ i ∈ s, a i) / b ^ j % b) ↔
      ∀ j ∈ Finset.range k, ∑ i ∈ s, a i / b ^ j % b < b := by
  have hb_pos : 0 < b := hb
  refine ⟨fun heq j hj ↦ ?_, fun hlt j hj ↦ ?_⟩
  · rw [heq j hj]
    exact Nat.mod_lt _ hb_pos
  · have hsum_a : ∀ i ∈ s, ∑ m ∈ Finset.range k, a i / b ^ m % b * b ^ m = a i := fun i hi ↦ by
      have hai_lt : a i < b ^ k :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans_lt hk
      exact sum_range_div_pow_mod_mul_pow hb hai_lt
    have htotal : ∑ i ∈ s, a i =
        ∑ m ∈ Finset.range k, (∑ i ∈ s, a i / b ^ m % b) * b ^ m := by
      calc
        ∑ i ∈ s, a i
            = ∑ i ∈ s, ∑ m ∈ Finset.range k, a i / b ^ m % b * b ^ m :=
              Finset.sum_congr rfl fun i hi ↦ (hsum_a i hi).symm
        _ = ∑ m ∈ Finset.range k, ∑ i ∈ s, a i / b ^ m % b * b ^ m := Finset.sum_comm
        _ = ∑ m ∈ Finset.range k, (∑ i ∈ s, a i / b ^ m % b) * b ^ m :=
              Finset.sum_congr rfl fun m _ ↦ (Finset.sum_mul _ _ _).symm
    rw [htotal]
    exact (sum_range_mul_pow_div_pow_mod hb hlt hj).symm

/-- Base-`b` complement digit identity: for `1 ≤ b`, `x < b ^ k`, and `j < k`, the `j`-th
base-`b` digit of `b ^ k - 1 - x` equals `b - 1 - x / b ^ j % b`. -/
theorem pow_sub_one_sub_div_pow_mod {b k x j : ℕ} (hb : 1 ≤ b) (hx : x < b ^ k)
    (hj : j < k) :
    (b ^ k - 1 - x) / b ^ j % b = b - 1 - x / b ^ j % b := by
  have hbj_pos : 0 < b ^ j := Nat.pow_pos hb
  have hbm_pos : 0 < b ^ (k - j - 1) := Nat.pow_pos hb
  have hsplit_pow : b ^ k = b ^ j * (b * b ^ (k - j - 1)) := by
    rw [← pow_succ', ← pow_add]
    congr 1
    omega
  have hx_decomp : x = x % b ^ j + b ^ j * (x / b ^ j % b + b * (x / b ^ (j + 1))) := by
    calc
      x = b ^ j * (x / b ^ j) + x % b ^ j := (Nat.div_add_mod x (b ^ j)).symm
      _ = x % b ^ j + b ^ j * (b * (x / b ^ j / b) + x / b ^ j % b) := by
            rw [Nat.div_add_mod (x / b ^ j) b, add_comm]
      _ = x % b ^ j + b ^ j * (x / b ^ j % b + b * (x / b ^ (j + 1))) := by
            rw [Nat.div_div_eq_div_mul, pow_succ, add_comm (b * _)]
  set u := b ^ j - 1
  set v := b - 1
  set w := b ^ (k - j - 1) - 1
  have hu : u + 1 = b ^ j := Nat.sub_add_cancel hbj_pos
  have hv : v + 1 = b := Nat.sub_add_cancel hb
  have hw : w + 1 = b ^ (k - j - 1) := Nat.sub_add_cancel hbm_pos
  have hpow_decomp : b ^ k - 1 = u + b ^ j * (v + b * w) := by
    refine Nat.sub_eq_of_eq_add ?_
    calc
      b ^ k = b ^ j * (b * b ^ (k - j - 1)) := hsplit_pow
      _ = (u + 1) * (b * (w + 1)) := by rw [← hu, ← hw]
      _ = (u + 1) * ((v + 1) * (w + 1)) := by rw [← hv]
      _ = u + (u + 1) * (v + (v + 1) * w) + 1 := by ring
      _ = u + b ^ j * (v + b * w) + 1 := by rw [hu, hv]
  have hr_lt : x % b ^ j < b ^ j := Nat.mod_lt x hbj_pos
  have hd_lt : x / b ^ j % b < b := Nat.mod_lt _ hb
  have hq_lt : x / b ^ (j + 1) < b ^ (k - j - 1) := by
    refine Nat.div_lt_of_lt_mul ?_
    rw [← pow_add, show j + 1 + (k - j - 1) = k by omega]
    exact hx
  set r := u - x % b ^ j
  set d := v - x / b ^ j % b
  set q := w - x / b ^ (j + 1)
  have hsub_eq : b ^ k - 1 - x = r + b ^ j * (d + b * q) := by
    refine Nat.sub_eq_of_eq_add ?_
    have hr_add : r + x % b ^ j = u := Nat.sub_add_cancel (by dsimp [u]; omega)
    have hd_add : d + x / b ^ j % b = v := Nat.sub_add_cancel (by dsimp [v]; omega)
    have hq_add : q + x / b ^ (j + 1) = w := Nat.sub_add_cancel (by dsimp [w]; omega)
    calc
      b ^ k - 1 = u + b ^ j * (v + b * w) := hpow_decomp
      _ = (r + x % b ^ j) + b ^ j * ((d + x / b ^ j % b) + b * (q + x / b ^ (j + 1))) := by
            rw [hr_add, hd_add, hq_add]
      _ = (r + b ^ j * (d + b * q)) +
            (x % b ^ j + b ^ j * (x / b ^ j % b + b * (x / b ^ (j + 1)))) := by ring
      _ = r + b ^ j * (d + b * q) + x := by rw [← hx_decomp]
  have hr_lt_bj : r < b ^ j := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  have hd_lt_b : d < b := Nat.lt_of_le_of_lt (Nat.sub_le _ _) (by omega)
  rw [hsub_eq, add_comm, Nat.mul_add_div hbj_pos, Nat.div_eq_of_lt hr_lt_bj, add_zero,
    add_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hd_lt_b]

/-- Every base-`b` digit of `b ^ k - 1` at index `j < k` equals `b - 1` when `1 ≤ b`. -/
theorem pow_sub_one_div_pow_mod {b k j : ℕ} (hb : 1 ≤ b) (hj : j < k) :
    (b ^ k - 1) / b ^ j % b = b - 1 := by
  simpa using pow_sub_one_sub_div_pow_mod hb (Nat.pow_pos hb) hj

/-- Base-`3` complement digit identity: for `x < 3 ^ k` and `j < k`,
`(3 ^ k - 1 - x) / 3 ^ j % 3 = 2 - x / 3 ^ j % 3`. -/
theorem three_pow_sub_one_sub_div_pow_mod {k x j : ℕ} (hx : x < 3 ^ k) (hj : j < k) :
    (3 ^ k - 1 - x) / 3 ^ j % 3 = 2 - x / 3 ^ j % 3 := by
  simpa using pow_sub_one_sub_div_pow_mod (b := 3) (by decide) hx hj

/-! ### Multinomial Lucas theorem modulo prime `p` -/

private lemma sum_eq_sum_mod_add_mul_sum_div {ι : Type*} (p : ℕ) (s : Finset ι) (a : ι → ℕ) :
    ∑ i ∈ s, a i = ∑ i ∈ s, a i % p + p * ∑ i ∈ s, a i / p := by
  calc
    ∑ i ∈ s, a i = ∑ i ∈ s, (a i % p + p * (a i / p)) :=
      Finset.sum_congr rfl fun i _ ↦ (Nat.mod_add_div (a i) p).symm
    _ = ∑ i ∈ s, a i % p + p * ∑ i ∈ s, a i / p := by rw [Finset.sum_add_distrib, Finset.mul_sum]

private lemma sum_mod_eq_sum_mod_iff {ι : Type*} {p : ℕ} (hp : 0 < p) (s : Finset ι)
    (a : ι → ℕ) :
    (∑ i ∈ s, a i % p = (∑ i ∈ s, a i) % p) ↔ ∑ i ∈ s, a i % p < p := by
  refine ⟨fun heq ↦ heq ▸ Nat.mod_lt _ hp, fun hlt ↦ ?_⟩
  rw [sum_eq_sum_mod_add_mul_sum_div p s a, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

private lemma sum_div_eq_div_sum_of_sum_mod_lt {ι : Type*} {p : ℕ} (hp : 0 < p)
    {s : Finset ι} {a : ι → ℕ} (hlt : ∑ i ∈ s, a i % p < p) :
    (∑ i ∈ s, a i) / p = ∑ i ∈ s, a i / p := by
  rw [sum_eq_sum_mod_add_mul_sum_div p s a, Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hlt,
    zero_add]

/-- **One-step multinomial Lucas congruence**: for prime `p`, `Nat.multinomial s a` modulo `p`
equals `Nat.multinomial s (fun i ↦ a i % p) * Nat.multinomial s (fun i ↦ a i / p)` when adding
the bottom digits modulo `p` produces no carry, and `0` otherwise. -/
theorem multinomial_modEq_mul_div {ι : Type*} {p : ℕ} [hp : Fact p.Prime]
    (s : Finset ι) (a : ι → ℕ) :
    multinomial s a ≡
      if ∑ i ∈ s, a i % p = (∑ i ∈ s, a i) % p then
        multinomial s (fun i ↦ a i % p) * multinomial s (fun i ↦ a i / p)
      else 0 [MOD p] := by
  have hp_pos : 0 < p := hp.out.pos
  induction s using Finset.cons_induction with
  | empty => simp; rfl
  | cons x s hx ih =>
    set b : ℕ := ∑ i ∈ s, a i
    set c : ℕ := a x + b
    have hsum_cons : ∑ i ∈ s.cons x hx, a i = c := Finset.sum_cons hx
    have hchoose : c.choose (a x) ≡ (c % p).choose (a x % p) * (c / p).choose (a x / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have hmult : multinomial (s.cons x hx) a = c.choose (a x) * multinomial s a :=
      multinomial_cons hx a
    rw [hsum_cons]
    split_ifs with hcarry
    · have hlt_cons : ∑ i ∈ s.cons x hx, a i % p < p :=
        (sum_mod_eq_sum_mod_iff hp_pos _ a).mp (by simpa [hsum_cons] using hcarry)
      have hlt_s : ∑ i ∈ s, a i % p < p := by
        rw [Finset.sum_cons] at hlt_cons
        omega
      have hs_eq : ∑ i ∈ s, a i % p = b % p := (sum_mod_eq_sum_mod_iff hp_pos s a).mpr hlt_s
      have hb_div : b / p = ∑ i ∈ s, a i / p := sum_div_eq_div_sum_of_sum_mod_lt hp_pos hlt_s
      have hc_mod : c % p = a x % p + ∑ i ∈ s, a i % p := by
        rw [← hcarry, Finset.sum_cons]
      have hc_div : c / p = a x / p + ∑ i ∈ s, a i / p := by
        have := sum_div_eq_div_sum_of_sum_mod_lt hp_pos hlt_cons
        simpa [hsum_cons, Finset.sum_cons] using this
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hs_eq h] at ih
      calc
        multinomial (s.cons x hx) a = c.choose (a x) * multinomial s a := hmult
        _ ≡ ((c % p).choose (a x % p) * (c / p).choose (a x / p)) *
              (multinomial s (fun i ↦ a i % p) * multinomial s (fun i ↦ a i / p)) [MOD p] :=
            hchoose.mul ih
        _ = ((a x % p + ∑ i ∈ s, a i % p).choose (a x % p) * multinomial s (fun i ↦ a i % p)) *
              ((a x / p + ∑ i ∈ s, a i / p).choose (a x / p) *
                multinomial s (fun i ↦ a i / p)) := by
            rw [hc_mod, hc_div]; ring
        _ = multinomial (s.cons x hx) (fun i ↦ a i % p) *
              multinomial (s.cons x hx) (fun i ↦ a i / p) := by
            rw [multinomial_cons hx (fun i ↦ a i % p), multinomial_cons hx (fun i ↦ a i / p)]
    · have hge_cons : p ≤ ∑ i ∈ s.cons x hx, a i % p := by
        by_contra! hlt
        exact hcarry ((sum_mod_eq_sum_mod_iff hp_pos _ a).mpr hlt |>.trans (by rw [hsum_cons]))
      by_cases hlt_s : ∑ i ∈ s, a i % p < p
      · have hs_eq : ∑ i ∈ s, a i % p = b % p := (sum_mod_eq_sum_mod_iff hp_pos s a).mpr hlt_s
        have hc_decomp : c = (a x % p + b % p) + p * (a x / p + b / p) := by
          calc
            c = a x + b := rfl
            _ = (a x % p + p * (a x / p)) + (b % p + p * (b / p)) := by
                  rw [Nat.mod_add_div, Nat.mod_add_div]
            _ = (a x % p + b % p) + p * (a x / p + b / p) := by ring
        have hsum_ge : p ≤ a x % p + b % p := by
          rw [Finset.sum_cons, hs_eq] at hge_cons
          exact hge_cons
        have hax_lt : a x % p < p := Nat.mod_lt _ hp_pos
        have hb_lt : b % p < p := Nat.mod_lt _ hp_pos
        have hc_mod_lt : c % p < a x % p := by
          have hsub : a x % p + b % p = p + (a x % p + b % p - p) := by omega
          rw [hc_decomp, Nat.add_mul_mod_self_left, hsub, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega)]
          omega
        have hch_zero : (c % p).choose (a x % p) = 0 := Nat.choose_eq_zero_of_lt hc_mod_lt
        rw [hch_zero, zero_mul] at hchoose
        calc
          multinomial (s.cons x hx) a = c.choose (a x) * multinomial s a := hmult
          _ ≡ 0 * multinomial s a [MOD p] := hchoose.mul Nat.ModEq.rfl
          _ = 0 := zero_mul _
      · have hs_ne : ∑ i ∈ s, a i % p ≠ b % p := fun heq ↦
          hlt_s ((sum_mod_eq_sum_mod_iff hp_pos s a).mp heq)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs_ne] at ih
        calc
          multinomial (s.cons x hx) a = c.choose (a x) * multinomial s a := hmult
          _ ≡ c.choose (a x) * 0 [MOD p] := Nat.ModEq.rfl.mul ih
          _ = 0 := mul_zero _

/-- **Multinomial Lucas theorem**: for prime `p`, `s : Finset ι`, `a : ι → ℕ`, and `k : ℕ` with
`∑ i ∈ s, a i < p ^ k`, `Nat.multinomial s a` is congruent modulo `p` to the product over
`j ∈ Finset.range k` of `Nat.multinomial s (fun i ↦ a i / p ^ j % p)` whenever no carry occurs at
position `j`, and `0` if a carry occurs. -/
theorem multinomial_modEq_prod_range {ι : Type*} {p : ℕ} [hp : Fact p.Prime]
    {s : Finset ι} {a : ι → ℕ} {k : ℕ} (hk : ∑ i ∈ s, a i < p ^ k) :
    multinomial s a ≡
      ∏ j ∈ Finset.range k,
        (if ∑ i ∈ s, a i / p ^ j % p = (∑ i ∈ s, a i) / p ^ j % p then
          multinomial s (fun i ↦ a i / p ^ j % p)
        else 0) [MOD p] := by
  have hp_pos : 0 < p := hp.out.pos
  induction k generalizing a with
  | zero =>
    have hsum0 : ∑ i ∈ s, a i = 0 := by simpa using hk
    have ha0 : ∀ i ∈ s, a i = 0 := Finset.sum_eq_zero_iff.mp hsum0
    have hmult1 : multinomial s a = 1 := by
      rw [multinomial, hsum0, Finset.prod_eq_one fun i hi ↦ by rw [ha0 i hi]; rfl]
      rfl
    simp [hmult1]
    rfl
  | succ k ih =>
    have hstep := multinomial_modEq_mul_div (p := p) s a
    rw [Finset.prod_range_succ']
    by_cases h0 : ∑ i ∈ s, a i % p = (∑ i ∈ s, a i) % p
    · have hlt0 : ∑ i ∈ s, a i % p < p := (sum_mod_eq_sum_mod_iff hp_pos s a).mp h0
      have hdiv_eq : ∑ i ∈ s, a i / p = (∑ i ∈ s, a i) / p :=
        (sum_div_eq_div_sum_of_sum_mod_lt hp_pos hlt0).symm
      have hk' : ∑ i ∈ s, a i / p < p ^ k := by
        rw [hdiv_eq]
        exact Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using hk)
      have ih' := ih hk'
      simp only [pow_zero, Nat.div_one, h0, ↓reduceIte]
      have hprod_congr :
          ∏ j ∈ Finset.range k,
            (if ∑ i ∈ s, (a i / p) / p ^ j % p = (∑ i ∈ s, a i / p) / p ^ j % p then
              multinomial s (fun i ↦ (a i / p) / p ^ j % p)
            else 0) =
          ∏ j ∈ Finset.range k,
            (if ∑ i ∈ s, a i / p ^ (j + 1) % p = (∑ i ∈ s, a i) / p ^ (j + 1) % p then
              multinomial s (fun i ↦ a i / p ^ (j + 1) % p)
            else 0) := by
        refine Finset.prod_congr rfl fun j _ ↦ ?_
        have hdig : ∀ i, (a i / p) / p ^ j = a i / p ^ (j + 1) := fun i ↦ by
          rw [Nat.div_div_eq_div_mul, pow_succ', mul_comm p (p ^ j)]
        have hsum_dig : (∑ i ∈ s, a i / p) / p ^ j = (∑ i ∈ s, a i) / p ^ (j + 1) := by
          rw [hdiv_eq, Nat.div_div_eq_div_mul, pow_succ', mul_comm p (p ^ j)]
        simp only [hdig, hsum_dig]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd h0 h] at hstep
      rw [← hprod_congr, mul_comm]
      exact hstep.trans (Nat.ModEq.rfl.mul ih')
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0] at hstep
      simpa [pow_zero, Nat.div_one, h0] using hstep

/-- **`ZMod p` equality form of the multinomial Lucas theorem**: for prime `p` and
`∑ i ∈ s, a i < p ^ k`, `(Nat.multinomial s a : ZMod p)` equals the product over
`j ∈ Finset.range k` of `(Nat.multinomial s (fun i ↦ a i / p ^ j % p) : ZMod p)` when no carry
occurs at position `j`, and `0` otherwise. -/
theorem cast_multinomial_zmod_eq_prod_range {ι : Type*} {p : ℕ} [Fact p.Prime]
    {s : Finset ι} {a : ι → ℕ} {k : ℕ} (hk : ∑ i ∈ s, a i < p ^ k) :
    (multinomial s a : ZMod p) =
      ∏ j ∈ Finset.range k,
        if ∑ i ∈ s, a i / p ^ j % p = (∑ i ∈ s, a i) / p ^ j % p then
          (multinomial s (fun i ↦ a i / p ^ j % p) : ZMod p)
        else 0 := by
  have hmod := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (multinomial_modEq_prod_range hk)
  rw [Nat.cast_prod] at hmod
  refine hmod.trans (Finset.prod_congr rfl fun j _ ↦ ?_)
  split_ifs <;> simp

/-- Carry-free multinomial Lucas congruence: if `∑ i ∈ s, a i < p ^ k` and every digit position
`j < k` adds without carry, then `Nat.multinomial s a` is congruent modulo `p` to
`∏ j ∈ Finset.range k, Nat.multinomial s (fun i ↦ a i / p ^ j % p)`. -/
theorem multinomial_modEq_prod_range_of_no_carry {ι : Type*} {p : ℕ} [Fact p.Prime]
    {s : Finset ι} {a : ι → ℕ} {k : ℕ} (hk : ∑ i ∈ s, a i < p ^ k)
    (hcarry : ∀ j ∈ Finset.range k, ∑ i ∈ s, a i / p ^ j % p = (∑ i ∈ s, a i) / p ^ j % p) :
    multinomial s a ≡ ∏ j ∈ Finset.range k, multinomial s (fun i ↦ a i / p ^ j % p) [MOD p] := by
  refine (multinomial_modEq_prod_range hk).trans ?_
  rw [Finset.prod_congr rfl fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd (hcarry j hj) h]

/-- Carry-free `ZMod p` equality form of the multinomial Lucas theorem. -/
theorem cast_multinomial_zmod_eq_prod_range_of_no_carry {ι : Type*} {p : ℕ} [Fact p.Prime]
    {s : Finset ι} {a : ι → ℕ} {k : ℕ} (hk : ∑ i ∈ s, a i < p ^ k)
    (hcarry : ∀ j ∈ Finset.range k, ∑ i ∈ s, a i / p ^ j % p = (∑ i ∈ s, a i) / p ^ j % p) :
    (multinomial s a : ZMod p) =
      ∏ j ∈ Finset.range k, (multinomial s (fun i ↦ a i / p ^ j % p) : ZMod p) :=
  (ZMod.natCast_eq_natCast_iff _ _ p).mpr (multinomial_modEq_prod_range_of_no_carry hk hcarry)
    |>.trans (Nat.cast_prod _ _)

private lemma prime_dvd_prod_range {p k : ℕ} (hp : p.Prime) {f : ℕ → ℕ}
    (h : p ∣ ∏ j ∈ Finset.range k, f j) : ∃ j ∈ Finset.range k, p ∣ f j := by
  induction k with
  | zero =>
    simp only [Finset.range_zero, Finset.prod_empty] at h
    exact absurd h hp.not_dvd_one
  | succ k ih =>
    rw [Finset.prod_range_succ, hp.dvd_mul] at h
    rcases h with h1 | h2
    · obtain ⟨j, hj, hfj⟩ := ih h1
      exact ⟨j, Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hj)), hfj⟩
    · exact ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), h2⟩

/-- **Carry-free non-vanishing equivalence (bounded range)**: for prime `p` and
`∑ i ∈ s, a i < p ^ k`, `(Nat.multinomial s a : ZMod p) ≠ 0` if and only if no carry occurs at
any base-`p` digit position `j < k`. -/
theorem cast_multinomial_zmod_ne_zero_iff_range {ι : Type*} {p : ℕ} [hp : Fact p.Prime]
    {s : Finset ι} {a : ι → ℕ} {k : ℕ} (hk : ∑ i ∈ s, a i < p ^ k) :
    (multinomial s a : ZMod p) ≠ 0 ↔
      ∀ j ∈ Finset.range k, ∑ i ∈ s, a i / p ^ j % p = (∑ i ∈ s, a i) / p ^ j % p := by
  constructor
  · intro hne j hj
    by_contra hbad
    apply hne
    rw [cast_multinomial_zmod_eq_prod_range hk]
    exact Finset.prod_eq_zero hj (ite_eq_right_iff.mpr fun h ↦ absurd h hbad)
  · intro hcarry
    have hprod_eq := multinomial_modEq_prod_range_of_no_carry hk hcarry
    rw [ne_eq, ZMod.natCast_eq_zero_iff, hprod_eq.dvd_iff dvd_rfl]
    intro hdvd_prod
    obtain ⟨j, hj, hdvd⟩ := prime_dvd_prod_range hp.out hdvd_prod
    have hspec := multinomial_spec s (fun i ↦ a i / p ^ j % p)
    have hdvd_fac : p ∣ (∑ i ∈ s, a i / p ^ j % p)! := by
      rw [← hspec]
      exact dvd_mul_of_dvd_right hdvd _
    have hlt_p : ∑ i ∈ s, a i / p ^ j % p < p := by
      rw [hcarry j hj]
      exact Nat.mod_lt _ hp.out.pos
    exact (Nat.not_le.mpr hlt_p) ((Nat.Prime.dvd_factorial hp.out).mp hdvd_fac)

/-- **Carry-free non-vanishing equivalence (unbounded)**: for prime `p`,
`(Nat.multinomial s a : ZMod p) ≠ 0` if and only if `∑ i ∈ s, a i / p ^ j % p =
(∑ i ∈ s, a i) / p ^ j % p` for every `j : ℕ`. -/
theorem cast_multinomial_zmod_ne_zero_iff {ι : Type*} {p : ℕ} [hp : Fact p.Prime]
    (s : Finset ι) (a : ι → ℕ) :
    (multinomial s a : ZMod p) ≠ 0 ↔
      ∀ j : ℕ, ∑ i ∈ s, a i / p ^ j % p = (∑ i ∈ s, a i) / p ^ j % p := by
  set N : ℕ := ∑ i ∈ s, a i
  have hk : N < p ^ (N + 1) := lt_of_lt_of_le (Nat.lt_succ_self N)
    (Nat.lt_pow_self hp.out.one_lt).le
  rw [cast_multinomial_zmod_ne_zero_iff_range hk]
  refine ⟨fun h j ↦ ?_, fun h j _ ↦ h j⟩
  by_cases hj : j < N + 1
  · exact h j (Finset.mem_range.mpr hj)
  · have hpow : N < p ^ j := hk.trans_le (Nat.pow_le_pow_right hp.out.pos (by omega))
    have hsum_zero : (∑ i ∈ s, a i) / p ^ j % p = 0 := by
      rw [Nat.div_eq_of_lt hpow, Nat.zero_mod]
    have hterm_zero : ∀ i ∈ s, a i / p ^ j % p = 0 := fun i hi ↦ by
      have hai_lt : a i < p ^ j :=
        (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi).trans_lt hpow
      rw [Nat.div_eq_of_lt hai_lt, Nat.zero_mod]
    rw [Finset.sum_eq_zero hterm_zero, hsum_zero]

/-- Divisibility form of the carry-free equivalence: `p ∤ Nat.multinomial s a` if and only if
no carry occurs at any base-`p` digit position `j : ℕ`. -/
theorem not_dvd_multinomial_iff {ι : Type*} {p : ℕ} [Fact p.Prime]
    (s : Finset ι) (a : ι → ℕ) :
    ¬ p ∣ multinomial s a ↔
      ∀ j : ℕ, ∑ i ∈ s, a i / p ^ j % p = (∑ i ∈ s, a i) / p ^ j % p := by
  simpa [ZMod.natCast_eq_zero_iff] using cast_multinomial_zmod_ne_zero_iff s a

/-- Digit-bound form of the carry-free non-vanishing equivalence: for `∑ i ∈ s, a i < p ^ k`,
`(Nat.multinomial s a : ZMod p) ≠ 0` if and only if `∑ i ∈ s, a i / p ^ j % p < p` for every
`j < k`. -/
theorem cast_multinomial_zmod_ne_zero_iff_lt {ι : Type*} {p : ℕ} [hp : Fact p.Prime]
    {s : Finset ι} {a : ι → ℕ} {k : ℕ} (hk : ∑ i ∈ s, a i < p ^ k) :
    (multinomial s a : ZMod p) ≠ 0 ↔
      ∀ j ∈ Finset.range k, ∑ i ∈ s, a i / p ^ j % p < p :=
  (cast_multinomial_zmod_ne_zero_iff_range hk).trans
    (sum_div_pow_mod_eq_iff_sum_div_pow_mod_lt hp.out.pos hk)

/-- **Ternary complement non-vanishing criterion**: whenever `a + b + c = 3 ^ k - 1`,
`(Nat.multinomial Finset.univ ![a, b, c] : ZMod 3) ≠ 0` if and only if at every ternary digit
`j < k`, the digits of `a`, `b`, and `c` sum to `2`. -/
theorem zmod_three_multinomial_fin_three_ne_zero_iff {a b c k : ℕ}
    (h : a + b + c = 3 ^ k - 1) :
    (multinomial Finset.univ ![a, b, c] : ZMod 3) ≠ 0 ↔
      ∀ j < k, a / 3 ^ j % 3 + b / 3 ^ j % 3 + c / 3 ^ j % 3 = 2 := by
  have hsum : ∑ i : Fin 3, ![a, b, c] i = 3 ^ k - 1 := by
    simpa [Fin.sum_univ_three] using h
  have hk : ∑ i : Fin 3, ![a, b, c] i < 3 ^ k := by
    rw [hsum]
    exact Nat.sub_lt (Nat.pow_pos (by decide)) Nat.one_pos
  rw [cast_multinomial_zmod_ne_zero_iff_range hk]
  refine ⟨fun hcarry j hj ↦ ?_, fun hdig j hj ↦ ?_⟩
  · have hstep := hcarry j (Finset.mem_range.mpr hj)
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] at hstep
    rw [h, pow_sub_one_div_pow_mod (by decide) hj] at hstep
    simpa using hstep
  · have hj' : j < k := Finset.mem_range.mp hj
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    rw [h, pow_sub_one_div_pow_mod (by decide) hj']
    exact hdig j hj'

/-! ### Base-`b` digit sums -/

/-- Fixed-length base-`b` digit sum of `n` over the first `k` places:
`∑ j ∈ Finset.range k, n / b ^ j % b`. -/
@[expose] def digitSumRange (b k n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range k, n / b ^ j % b

/-- Unfolding identity for `PaperLib.Nat.digitSumRange`. -/
theorem digitSumRange_def (b k n : ℕ) :
    digitSumRange b k n = ∑ j ∈ Finset.range k, n / b ^ j % b := by rfl

/-- At length `k = 0`, `PaperLib.Nat.digitSumRange b 0 n` vanishes. -/
@[simp, grind =]
theorem digitSumRange_zero_len (b n : ℕ) : digitSumRange b 0 n = 0 := by simp [digitSumRange_def]

/-- Inductive step peeling the `k`-th digit off `PaperLib.Nat.digitSumRange b (k + 1) n`. -/
@[simp, grind =]
theorem digitSumRange_succ (b k n : ℕ) :
    digitSumRange b (k + 1) n = digitSumRange b k n + n / b ^ k % b := by
  simp [digitSumRange_def, Finset.sum_range_succ]

/-- Least-significant-digit step peeling `n % b` off `PaperLib.Nat.digitSumRange b (k + 1) n`. -/
theorem digitSumRange_succ_eq_mod_add_div (b k n : ℕ) :
    digitSumRange b (k + 1) n = n % b + digitSumRange b k (n / b) := by
  rw [digitSumRange_def, Finset.sum_range_succ', digitSumRange_def]
  simp only [pow_zero, Nat.div_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pow_succ', Nat.div_div_eq_div_mul, mul_comm b (b ^ j)]

/-- The fixed-length digit sum of `0` vanishes for every base and length. -/
@[simp, grind =]
theorem digitSumRange_zero_arg (b k : ℕ) : digitSumRange b k 0 = 0 := by simp [digitSumRange_def]

/-- In unary base `1`, `PaperLib.Nat.digitSumRange 1 k n` vanishes. -/
@[simp, grind =]
theorem digitSumRange_one_base (k n : ℕ) : digitSumRange 1 k n = 0 := by
  simp [digitSumRange_def, Nat.mod_one]

/-- Base-`b` digit sum of `j + b * y` when `j < b`. -/
theorem digitSumRange_mul_add {b j : ℕ} (hj : j < b) (k y : ℕ) :
    digitSumRange b (k + 1) (j + b * y) = j + digitSumRange b k y := by
  have hb_pos : 0 < b := lt_of_le_of_lt (Nat.zero_le j) hj
  rw [digitSumRange_succ_eq_mod_add_div, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj,
    Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt hj, zero_add]

/-- Upper bound `PaperLib.Nat.digitSumRange b k n ≤ k * (b - 1)` for every positive base
`1 ≤ b`. -/
theorem digitSumRange_le {b : ℕ} (hb : 1 ≤ b) (k n : ℕ) :
    digitSumRange b k n ≤ k * (b - 1) := by
  rw [digitSumRange_def]
  calc
    ∑ j ∈ Finset.range k, n / b ^ j % b
        ≤ ∑ _j ∈ Finset.range k, (b - 1) :=
          Finset.sum_le_sum fun j _ ↦ by
            have hlt : n / b ^ j % b < b := Nat.mod_lt _ hb
            omega
    _ = k * (b - 1) := by simp

/-- Unconditional upper bound `PaperLib.Nat.digitSumRange b k n ≤ n`. -/
theorem digitSumRange_le_self (b k n : ℕ) : digitSumRange b k n ≤ n := by
  rcases eq_or_ne b 0 with rfl | hb0
  · rcases k with _ | k
    · simp
    · rw [digitSumRange_succ_eq_mod_add_div, Nat.mod_zero, Nat.div_zero,
        digitSumRange_zero_arg, add_zero]
  · have hb : 1 ≤ b := Nat.one_le_iff_ne_zero.mpr hb0
    have hpow_pos : 0 < b ^ k := Nat.pow_pos hb
    have hmod_lt : n % b ^ k < b ^ k := Nat.mod_lt n hpow_pos
    have hsum_eq : ∑ j ∈ Finset.range k, (n % b ^ k) / b ^ j % b * b ^ j = n % b ^ k :=
      sum_range_div_pow_mod_mul_pow hb hmod_lt
    have hterm_eq : ∀ j ∈ Finset.range k, (n % b ^ k) / b ^ j % b = n / b ^ j % b := by
      intro j hj
      have hj_lt : j < k := Finset.mem_range.mp hj
      have hbj_pos : 0 < b ^ j := Nat.pow_pos hb
      have hpow_eq : b ^ k = b ^ j * (b * b ^ (k - j - 1)) := by
        rw [← pow_succ', ← pow_add]
        congr 1
        omega
      have hn_eq : n = n % b ^ k + b ^ j * (b * (b ^ (k - j - 1) * (n / b ^ k))) := by
        calc
          n = n % b ^ k + b ^ k * (n / b ^ k) := (Nat.mod_add_div n (b ^ k)).symm
          _ = n % b ^ k + b ^ j * (b * (b ^ (k - j - 1) * (n / b ^ k))) := by
                rw [hpow_eq]; ring
      conv_rhs => rw [hn_eq, Nat.add_mul_div_left _ _ hbj_pos, Nat.add_mul_mod_self_left]
    calc
      digitSumRange b k n = ∑ j ∈ Finset.range k, (n % b ^ k) / b ^ j % b := by
        rw [digitSumRange_def]
        exact (Finset.sum_congr rfl hterm_eq).symm
      _ ≤ ∑ j ∈ Finset.range k, (n % b ^ k) / b ^ j % b * b ^ j :=
        Finset.sum_le_sum fun j _ ↦ Nat.le_mul_of_pos_right _ (Nat.pow_pos hb)
      _ = n % b ^ k := hsum_eq
      _ ≤ n := Nat.mod_le n _

/-- Complement identity for `PaperLib.Nat.digitSumRange`: for `1 ≤ b` and `a < b ^ k`,
`PaperLib.Nat.digitSumRange b k (b ^ k - 1 - a) = k * (b - 1) - PaperLib.Nat.digitSumRange b k a`.
-/
theorem digitSumRange_sub_pow_sub_one {b k a : ℕ} (hb : 1 ≤ b) (ha : a < b ^ k) :
    digitSumRange b k (b ^ k - 1 - a) = k * (b - 1) - digitSumRange b k a := by
  have hle : digitSumRange b k a ≤ k * (b - 1) := digitSumRange_le hb k a
  have hsum : digitSumRange b k (b ^ k - 1 - a) + digitSumRange b k a = k * (b - 1) := by
    rw [digitSumRange_def, digitSumRange_def, ← Finset.sum_add_distrib]
    calc
      ∑ j ∈ Finset.range k, ((b ^ k - 1 - a) / b ^ j % b + a / b ^ j % b)
          = ∑ _j ∈ Finset.range k, (b - 1) := Finset.sum_congr rfl fun j hj ↦ by
              have hj_lt : j < k := Finset.mem_range.mp hj
              have hdig := pow_sub_one_sub_div_pow_mod hb ha hj_lt
              have hlt : a / b ^ j % b < b := Nat.mod_lt _ hb
              omega
      _ = k * (b - 1) := by simp
  omega

/-- Total base-`b` digit sum over `{0, ..., b ^ k - 1}`: for `1 ≤ b`,
`2 * ∑ a ∈ Finset.range (b ^ k), PaperLib.Nat.digitSumRange b k a = k * b ^ k * (b - 1)`. -/
theorem two_mul_sum_range_digitSumRange {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    2 * ∑ a ∈ Finset.range (b ^ k), digitSumRange b k a = k * b ^ k * (b - 1) := by
  set S : ℕ := ∑ a ∈ Finset.range (b ^ k), digitSumRange b k a
  have hrefl : S = ∑ a ∈ Finset.range (b ^ k), digitSumRange b k (b ^ k - 1 - a) := by
    simpa [S] using (Finset.sum_range_reflect (fun a ↦ digitSumRange b k a) (b ^ k)).symm
  calc
    2 * S = S + S := by ring
    _ = ∑ a ∈ Finset.range (b ^ k), digitSumRange b k a +
          ∑ a ∈ Finset.range (b ^ k), digitSumRange b k (b ^ k - 1 - a) := by
          nth_rw 2 [hrefl]
    _ = ∑ a ∈ Finset.range (b ^ k),
          (digitSumRange b k a + digitSumRange b k (b ^ k - 1 - a)) :=
          Finset.sum_add_distrib.symm
    _ = ∑ _a ∈ Finset.range (b ^ k), k * (b - 1) := Finset.sum_congr rfl fun a ha ↦ by
          have ha_lt : a < b ^ k := Finset.mem_range.mp ha
          rw [digitSumRange_sub_pow_sub_one hb ha_lt]
          have hle : digitSumRange b k a ≤ k * (b - 1) := digitSumRange_le hb k a
          omega
    _ = k * b ^ k * (b - 1) := by
          simp [Finset.sum_const, Finset.card_range, smul_eq_mul]
          ring

/-- Total ternary digit sum over `{0, ..., 3 ^ k - 1}` in `ℕ`. -/
theorem sum_range_digitSumRange_three (k : ℕ) :
    ∑ a ∈ Finset.range (3 ^ k), digitSumRange 3 k a = 3 ^ k * k := by
  have h := two_mul_sum_range_digitSumRange (b := 3) (by decide) k
  rw [Nat.mul_comm k (3 ^ k)] at h
  omega

/-- Total ternary digit sum over `{0, ..., 3 ^ k - 1}` cast into `ℝ`. -/
theorem sum_range_cast_digitSumRange_three_real (k : ℕ) :
    ∑ a ∈ Finset.range (3 ^ k), (digitSumRange 3 k a : ℝ) = 3 ^ k * k := by
  have h := congrArg (Nat.cast : ℕ → ℝ) (sum_range_digitSumRange_three k)
  push_cast at h
  exact h

/-- **Exponential generating identity for `PaperLib.Nat.digitSumRange`**: over any commutative
semiring `R`, for `1 ≤ b` and any `k : ℕ`, `x : R`,
`∑ a ∈ Finset.range (b ^ k), x ^ PaperLib.Nat.digitSumRange b k a =
  (∑ d ∈ Finset.range b, x ^ d) ^ k`. -/
theorem sum_range_pow_digitSumRange {R : Type*} [CommSemiring R] {b : ℕ} (hb : 1 ≤ b) (k : ℕ)
    (x : R) :
    ∑ a ∈ Finset.range (b ^ k), x ^ digitSumRange b k a =
      (∑ d ∈ Finset.range b, x ^ d) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hb_pos : 0 < b := hb
    have hbij :
        ∑ a ∈ Finset.range (b ^ (k + 1)), x ^ digitSumRange b (k + 1) a =
          ∑ p ∈ Finset.range b ×ˢ Finset.range (b ^ k), x ^ p.1 * x ^ digitSumRange b k p.2 := by
      refine Finset.sum_nbij' (fun a ↦ (a % b, a / b)) (fun p ↦ p.1 + b * p.2)
        ?_ ?_ ?_ ?_ ?_
      · intro a ha
        have ha_lt : a < b ^ (k + 1) := Finset.mem_range.mp ha
        have hdiv_lt : a / b < b ^ k :=
          Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using ha_lt)
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt a hb_pos),
          Finset.mem_range.mpr hdiv_lt⟩
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        have h1 : p.1 < b := Finset.mem_range.mp hp1
        have h2 : p.2 < b ^ k := Finset.mem_range.mp hp2
        refine Finset.mem_range.mpr ?_
        calc
          p.1 + b * p.2 < b + b * p.2 := by omega
          _ = b * (p.2 + 1) := by ring
          _ ≤ b * b ^ k := Nat.mul_le_mul_left b h2
          _ = b ^ (k + 1) := (pow_succ' b k).symm
      · intro a _
        exact Nat.mod_add_div a b
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, _⟩
        have h1 : p.1 < b := Finset.mem_range.mp hp1
        ext <;> dsimp
        · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1]
        · rw [Nat.add_mul_div_left _ _ hb_pos, Nat.div_eq_of_lt h1, zero_add]
      · intro a _
        rw [digitSumRange_succ_eq_mod_add_div, pow_add]
    rw [hbij, Finset.sum_product]
    dsimp only
    rw [← Finset.sum_mul_sum, ih, pow_add, pow_one, mul_comm]

/-! ### Concrete evaluation and sharpness witnesses -/

private theorem zmod_three_multinomial_eight_witness :
    (1 + 3 + 4 = 3 ^ 2 - 1 ∧
      (∀ j < 2, 1 / 3 ^ j % 3 + 3 / 3 ^ j % 3 + 4 / 3 ^ j % 3 = 2) ∧
      (multinomial Finset.univ ![1, 3, 4] : ZMod 3) ≠ 0 ∧
      multinomial Finset.univ ![1, 3, 4] = 280) ∧
    (2 + 2 + 4 = 3 ^ 2 - 1 ∧
      ¬ (∀ j < 2, 2 / 3 ^ j % 3 + 2 / 3 ^ j % 3 + 4 / 3 ^ j % 3 = 2) ∧
      (multinomial Finset.univ ![2, 2, 4] : ZMod 3) = 0 ∧
      multinomial Finset.univ ![2, 2, 4] = 420) := by
  have h134 : multinomial Finset.univ ![1, 3, 4] = 280 := by rw [multinomial_univ_three]; decide
  have h224 : multinomial Finset.univ ![2, 2, 4] = 420 := by rw [multinomial_univ_three]; decide
  have hdig134 : ∀ j < 2, 1 / 3 ^ j % 3 + 3 / 3 ^ j % 3 + 4 / 3 ^ j % 3 = 2 := fun j hj ↦ by
    interval_cases j <;> decide
  have hdig224 : ¬ (∀ j < 2, 2 / 3 ^ j % 3 + 2 / 3 ^ j % 3 + 4 / 3 ^ j % 3 = 2) := fun h ↦ by
    have h0 := h 0 (by decide)
    norm_num at h0
  have hne : (multinomial Finset.univ ![1, 3, 4] : ZMod 3) ≠ 0 :=
    (zmod_three_multinomial_fin_three_ne_zero_iff (by decide : 1 + 3 + 4 = 3 ^ 2 - 1)).mpr hdig134
  have heq : (multinomial Finset.univ ![2, 2, 4] : ZMod 3) = 0 := by
    by_contra hne0
    exact hdig224 ((zmod_three_multinomial_fin_three_ne_zero_iff
      (by decide : 2 + 2 + 4 = 3 ^ 2 - 1)).mp hne0)
  exact ⟨⟨by decide, hdig134, hne, h134⟩, ⟨by decide, hdig224, heq, h224⟩⟩

private theorem digitSumRange_three_two_witness :
    digitSumRange 3 2 5 = 3 ∧
      digitSumRange 3 2 (3 ^ 2 - 1 - 5) = 1 ∧
      ∑ a ∈ Finset.range (3 ^ 2), digitSumRange 3 2 a = 18 ∧
      (∑ a ∈ Finset.range (3 ^ 2), (2 : ℤ) ^ digitSumRange 3 2 a) = 49 ∧
      ¬ digitSumRange 0 1 5 ≤ 1 * (0 - 1) := by
  have h5 : digitSumRange 3 2 5 = 3 := by simp [digitSumRange_def]
  have hcomp : digitSumRange 3 2 (3 ^ 2 - 1 - 5) = 1 := by
    rw [digitSumRange_sub_pow_sub_one (by decide) (by decide : 5 < 3 ^ 2), h5]
  have hsum : ∑ a ∈ Finset.range (3 ^ 2), digitSumRange 3 2 a = 18 := by
    rw [sum_range_digitSumRange_three 2]; norm_num
  have hgen : (∑ a ∈ Finset.range (3 ^ 2), (2 : ℤ) ^ digitSumRange 3 2 a) = 49 := by
    rw [sum_range_pow_digitSumRange (by decide) 2 (2 : ℤ)]
    norm_num [Finset.sum_range_succ]
  have hsharp : ¬ digitSumRange 0 1 5 ≤ 1 * (0 - 1) := by simp [digitSumRange_def]
  exact ⟨h5, hcomp, hsum, hgen, hsharp⟩

end Nat

end PaperLib
