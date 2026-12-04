module

public import Mathlib.RingTheory.Binomial

import Mathlib.Data.Nat.Choose.Central
import Mathlib.Data.Nat.Choose.Vandermonde
import TauCeti.RingTheory.Binomial

/-!
# Generalized Binomial Coefficients, Riordan's Identity, and Half-Integer Evaluations

This module develops generalized binomial identities over binomial rings (`BinomialRing`),
centered on Riordan's identity and the generalized fourth-power Strehl-type identity, proved
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Integer-bottom zero-extended binomials (`PaperLib.Ring.intBinom`)**: extends
   `Ring.choose x n` to integer lower arguments `k : ℤ` by setting
   $\binom{x}{k}_{\mathbb{Z}} = 0$ for $k < 0$, yielding an unconditional absorption identity
   without the $m \le n$ side condition required for natural subtraction.
2. **Absorption, Chu--Vandermonde, and Riordan's identity**: proves subset absorption
   `PaperLib.Ring.choose_mul_natCast_choose`, shifted absorption
   `PaperLib.Ring.choose_mul_choose_add_sub`, range-indexed Chu--Vandermonde
   `PaperLib.Ring.sum_range_choose_mul_natCast_choose_sub`, and Riordan's identity
   `PaperLib.Ring.riordan_identity` (with specialization `PaperLib.Nat.riordan_identity`).
3. **Generalized fourth-power Strehl-type identity and specializations**: proves
   `PaperLib.Ring.sum_range_choose_sq_mul_choose` for arbitrary `x`, negative-integer evaluation
   `PaperLib.Ring.choose_neg_natCast_add_one` (with the `x = -n - 1` identity
   `PaperLib.Nat.sum_range_choose_sq_mul_add_choose`), half-integer formulas over any
   characteristic-zero field (`PaperLib.Ring.choose_neg_one_div_two`,
   `PaperLib.Ring.choose_one_div_two_add`, `PaperLib.Ring.choose_one_div_two`), the alternating
   half-integer sum identity `PaperLib.Ring.sum_range_choose_one_div_two`, and the Domb alternating
   sum identity (`PaperLib.Ring.sum_range_domb_alt_field`, `PaperLib.Int.sum_range_domb_alt`).

## Main definitions

- `PaperLib.Ring.intBinom`: integer-bottom zero-extended binomial coefficient.

## Main results

- `PaperLib.Ring.intBinom_def`, `PaperLib.Ring.intBinom_ofNat`,
  `PaperLib.Ring.intBinom_negSucc`, `PaperLib.Ring.intBinom_of_neg`,
  `PaperLib.Ring.intBinom_of_nonneg`, `PaperLib.Ring.intBinom_zero_right`,
  `PaperLib.Ring.intBinom_one_right`, `PaperLib.Ring.intBinom_mul_natCast_choose`.
- `PaperLib.Ring.choose_mul_natCast_choose`,
  `PaperLib.Ring.sum_range_choose_mul_natCast_choose_sub`,
  `PaperLib.Ring.choose_mul_choose_add_sub`, `PaperLib.Ring.riordan_identity`,
  `PaperLib.Nat.riordan_identity`, `PaperLib.Ring.sum_range_choose_sq_mul_choose`.
- `PaperLib.Ring.choose_neg_natCast_add_one`,
  `PaperLib.Nat.sum_range_choose_sq_mul_add_choose`, `PaperLib.Ring.choose_neg_one_div_two`,
  `PaperLib.Ring.choose_one_div_two_add`, `PaperLib.Ring.choose_one_div_two`,
  `PaperLib.Ring.sum_range_choose_one_div_two`, `PaperLib.Ring.sum_range_domb_alt_field`,
  `PaperLib.Int.sum_range_domb_alt`.

## References

* J. Elliott, *Binomial rings, integer-valued polynomials, and λ-rings*, J. Pure Appl. Algebra
  **207** (2006), no. 1, 165–185, doi:10.1016/j.jpaa.2005.09.003.
* V. Strehl, *Binomial identities — combinatorial and algorithmic aspects*, Discrete Math.
  **136** (1994), 309–346, doi:10.1016/0012-365x(94)00118-3.
* D. Zeilberger, *The method of creative telescoping*, J. Symbolic Comput. **11** (1991),
  no. 3, 195–204, doi:10.1016/s0747-7171(08)80044-2.
* M. Aigner, *Combinatorial Theory*, Classics in Mathematics, Springer, 1997,
  doi:10.1007/978-3-642-59101-3.
* J. Quaintance and H. W. Gould, *Combinatorial Identities for Stirling Numbers*, World
  Scientific, 2015, doi:10.1142/9821.
-/

public section

open Finset

namespace PaperLib.Ring

/-! ### 1. Integer-Bottom Zero-Extended Binomial Coefficients -/

section IntBinom

variable {R : Type*} [AddCommGroupWithOne R] [Pow R ℕ] [BinomialRing R]

/-- Integer-bottom zero-extended binomial coefficient $\binom{x}{k}_{\mathbb{Z}}$: equals
`_root_.Ring.choose x k.toNat` for $k \ge 0$ and `0` for $k < 0$. -/
@[expose] def intBinom (x : R) (k : ℤ) : R :=
  if 0 ≤ k then _root_.Ring.choose x k.toNat else 0

/-- Definitional unfolding of `PaperLib.Ring.intBinom`. -/
theorem intBinom_def (x : R) (k : ℤ) :
    intBinom x k = if 0 ≤ k then _root_.Ring.choose x k.toNat else 0 := rfl

/-- Evaluation of `PaperLib.Ring.intBinom` at a nonnegative integer lower argument. -/
@[simp, grind =]
theorem intBinom_ofNat (x : R) (n : ℕ) : intBinom x (n : ℤ) = _root_.Ring.choose x n := by
  simp [intBinom]

/-- Vanishing of `PaperLib.Ring.intBinom` at a negative integer lower argument `Int.negSucc n`. -/
@[simp, grind =]
theorem intBinom_negSucc (x : R) (n : ℕ) : intBinom x (Int.negSucc n) = 0 := by
  simp [intBinom]

/-- Vanishing of `PaperLib.Ring.intBinom` for any `k < 0`. -/
theorem intBinom_of_neg {x : R} {k : ℤ} (hk : k < 0) : intBinom x k = 0 := by
  simp [intBinom, not_le.mpr hk]

/-- Evaluation of `PaperLib.Ring.intBinom` for any `0 ≤ k`. -/
theorem intBinom_of_nonneg {x : R} {k : ℤ} (hk : 0 ≤ k) :
    intBinom x k = _root_.Ring.choose x k.toNat := by
  simp [intBinom, hk]

end IntBinom

/-! ### 2. Absorption, Chu--Vandermonde, Riordan's Identity, and Generalized Strehl Sum -/

section RingBinomial

variable {R : Type*} [Ring R] [BinomialRing R]

/-- Evaluation of `PaperLib.Ring.intBinom` at lower index `0`. -/
theorem intBinom_zero_right (x : R) : intBinom x 0 = 1 := by
  rw [← Nat.cast_zero, intBinom_ofNat, _root_.Ring.choose_zero_right]

/-- Evaluation of `PaperLib.Ring.intBinom` at lower index `1`. -/
theorem intBinom_one_right (x : R) : intBinom x 1 = x := by
  rw [← Nat.cast_one, intBinom_ofNat, _root_.Ring.choose_one_right]

/-- Subset/absorption identity for `_root_.Ring.choose` in any binomial ring: for `m ≤ n`,
$\binom{x}{n} \binom{n}{m} = \binom{x}{m} \binom{x - m}{n - m}$. -/
theorem choose_mul_natCast_choose (x : R) {m n : ℕ} (hmn : m ≤ n) :
    _root_.Ring.choose x n * (n.choose m : R) =
      _root_.Ring.choose x m * _root_.Ring.choose (x - (m : R)) (n - m) := by
  rw [← (Nat.cast_commute (n.choose m) (_root_.Ring.choose x n)).eq, ← nsmul_eq_mul]
  exact _root_.Ring.choose_smul_choose x hmn

/-- Unconditional absorption identity for `PaperLib.Ring.intBinom`: for all `n, m : ℕ`,
$\binom{x}{n}_{\mathbb{Z}} \binom{n}{m}
  = \binom{x}{m}_{\mathbb{Z}} \binom{x - m}{n - m}_{\mathbb{Z}}$,
with no $m \le n$ side condition. -/
theorem intBinom_mul_natCast_choose (x : R) (n m : ℕ) :
    intBinom x (n : ℤ) * (n.choose m : R) =
      intBinom x (m : ℤ) * intBinom (x - (m : R)) ((n : ℤ) - (m : ℤ)) := by
  rcases le_or_gt m n with hmn | hnm
  · rw [intBinom_ofNat, intBinom_ofNat,
      show (n : ℤ) - (m : ℤ) = ((n - m : ℕ) : ℤ) by omega, intBinom_ofNat]
    exact choose_mul_natCast_choose x hmn
  · rw [Nat.choose_eq_zero_of_lt hnm, Nat.cast_zero, mul_zero,
      intBinom_of_neg (show (n : ℤ) - (m : ℤ) < 0 by omega), mul_zero]

/-- Range-indexed Chu--Vandermonde identity for `_root_.Ring.choose`:
$\sum_{k=0}^n \binom{x}{k} \binom{m}{n - k} = \binom{x + m}{n}$. -/
theorem sum_range_choose_mul_natCast_choose_sub (x : R) (m n : ℕ) :
    ∑ k ∈ range (n + 1), _root_.Ring.choose x k * (m.choose (n - k) : R) =
      _root_.Ring.choose (x + (m : R)) n := by
  rw [_root_.Ring.add_choose_eq n (Nat.cast_commute m x).symm,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ _root_.Ring.choose x a * _root_.Ring.choose (m : R) b)]
  exact sum_congr rfl fun k _ ↦ by rw [_root_.Ring.choose_natCast]

/-- Shifted absorption identity: for `j ≤ n`,
$\binom{x}{j} \binom{x + n - j}{n - j} = \binom{n}{j} \binom{x + n - j}{n}$. -/
theorem choose_mul_choose_add_sub (x : R) {j n : ℕ} (hjn : j ≤ n) :
    _root_.Ring.choose x j * _root_.Ring.choose (x + ((n - j : ℕ) : R)) (n - j) =
      (n.choose j : R) * _root_.Ring.choose (x + ((n - j : ℕ) : R)) n := by
  have h := _root_.Ring.choose_add_smul_choose x j (n - j)
  rw [Nat.add_sub_cancel' hjn, Nat.choose_symm hjn, nsmul_eq_mul] at h
  have hcomm : Commute (_root_.Ring.choose x j)
      (_root_.Ring.choose (x + ((n - j : ℕ) : R)) (n - j)) :=
    Commute.ringChoose ((Commute.refl x).add_right (Nat.cast_commute (n - j) x).symm) j (n - j)
  rw [hcomm.eq, ← h]

private lemma sum_range_choose_mul_choose_mul_choose_of_lt {n m s : ℕ} (h : m < s) :
    ∑ j ∈ range (n + 1), n.choose j * m.choose j * j.choose s = 0 := by
  refine sum_eq_zero fun j _ ↦ ?_
  rcases lt_or_ge j s with hjs | hsj
  · simp [Nat.choose_eq_zero_of_lt hjs]
  · simp [Nat.choose_eq_zero_of_lt (h.trans_le hsj)]

private lemma sum_range_choose_mul_choose_mul_choose_of_le {n m s : ℕ} (hsm : s ≤ m) :
    ∑ j ∈ range (n + 1), n.choose j * m.choose j * j.choose s =
      n.choose s * (n + m - s).choose n := by
  rcases lt_or_ge n s with hns | hsn
  · rw [Nat.choose_eq_zero_of_lt hns, zero_mul]
    refine sum_eq_zero fun j hj ↦ ?_
    have hj_lt : j < s := lt_of_le_of_lt (Nat.lt_succ_iff.mp (mem_range.mp hj)) hns
    simp [Nat.choose_eq_zero_of_lt hj_lt]
  · have hsub : Icc s (min n m) ⊆ range (n + 1) := fun j hj ↦
      mem_range.mpr
        (lt_of_le_of_lt ((mem_Icc.mp hj).2.trans (min_le_left n m)) (Nat.lt_succ_self n))
    have hvan : ∀ j ∈ range (n + 1), j ∉ Icc s (min n m) →
        n.choose j * m.choose j * j.choose s = 0 := by
      intro j hj hnot
      rw [mem_range] at hj
      rw [mem_Icc, not_and_or] at hnot
      rcases hnot with hlt | hgt
      · simp [Nat.choose_eq_zero_of_lt (not_le.mp hlt)]
      · have hjm : m < j := by omega
        simp [Nat.choose_eq_zero_of_lt hjm]
    rw [← sum_subset hsub hvan, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
    have hbij :
        ∑ t ∈ range (min n m + 1 - s),
            n.choose (s + t) * m.choose (s + t) * (s + t).choose s =
          n.choose s * ∑ t ∈ range (m - s + 1), (n - s).choose t * m.choose (m - s - t) := by
      rw [mul_sum]
      have hsub2 : range (min n m + 1 - s) ⊆ range (m - s + 1) := range_mono (by omega)
      have hvan2 : ∀ t ∈ range (m - s + 1), t ∉ range (min n m + 1 - s) →
          n.choose s * ((n - s).choose t * m.choose (m - s - t)) = 0 := by
        intro t ht hnot
        rw [mem_range] at ht hnot
        have hnt : n - s < t := by omega
        simp [Nat.choose_eq_zero_of_lt hnt]
      rw [← sum_subset hsub2 hvan2]
      refine sum_congr rfl fun t ht ↦ ?_
      rw [mem_range] at ht
      have hst_m : s + t ≤ m := by omega
      have h1 : n.choose (s + t) * (s + t).choose s = n.choose s * (n - s).choose t := by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (n := n) (Nat.le_add_right s t)
      have h2 : m.choose (s + t) = m.choose (m - s - t) := by
        rw [← Nat.choose_symm hst_m, Nat.sub_add_eq]
      calc
        n.choose (s + t) * m.choose (s + t) * (s + t).choose s
          = (n.choose (s + t) * (s + t).choose s) * m.choose (s + t) := by ring
        _ = n.choose s * ((n - s).choose t * m.choose (m - s - t)) := by rw [h1, h2]; ring
    rw [hbij]
    have hvand := Nat.add_choose_eq (n - s) m (m - s)
    rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ (n - s).choose a * m.choose b)] at hvand
    rw [← hvand, show n - s + m = n + m - s by omega,
      Nat.choose_symm_of_eq_add (show n + m - s = (m - s) + n by omega)]

/-- **Riordan's identity** in any binomial ring: for all $n, m \in \mathbb{N}$,
$$\sum_{k=0}^{n} \binom{n}{k}\binom{m}{n-k}\binom{x + n - k}{n + m} = \binom{x}{n}\binom{x}{m}.$$ -/
theorem riordan_identity (x : R) (n m : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) * (m.choose (n - k) : R) *
          _root_.Ring.choose (x + ((n - k : ℕ) : R)) (n + m) =
      _root_.Ring.choose x n * _root_.Ring.choose x m := by
  have hrefl1 :
      ∑ k ∈ range (n + 1),
          (n.choose k : R) * (m.choose (n - k) : R) *
            _root_.Ring.choose (x + ((n - k : ℕ) : R)) (n + m) =
        ∑ j ∈ range (n + 1),
          (n.choose j : R) * (m.choose j : R) * _root_.Ring.choose (x + (j : R)) (n + m) := by
    rw [← sum_range_reflect (fun j ↦
      (n.choose j : R) * (m.choose j : R) * _root_.Ring.choose (x + (j : R)) (n + m)) (n + 1)]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [show n + 1 - 1 - k = n - k by omega, Nat.choose_symm hkn]
  rw [hrefl1]
  have hexpand : ∀ j ∈ range (n + 1),
      (n.choose j : R) * (m.choose j : R) * _root_.Ring.choose (x + (j : R)) (n + m) =
        ∑ s ∈ range (n + m + 1),
          _root_.Ring.choose x (n + m - s) * ((n.choose j * m.choose j * j.choose s : ℕ) : R) := by
    intro j _
    have hcv := sum_range_choose_mul_natCast_choose_sub x j (n + m)
    rw [← sum_range_reflect
      (fun s ↦ _root_.Ring.choose x s * (j.choose (n + m - s) : R)) (n + m + 1)] at hcv
    have hcv' : _root_.Ring.choose (x + (j : R)) (n + m) =
        ∑ s ∈ range (n + m + 1), _root_.Ring.choose x (n + m - s) * (j.choose s : R) := by
      rw [← hcv]
      refine sum_congr rfl fun s hs ↦ ?_
      have hle : s ≤ n + m := Nat.lt_succ_iff.mp (mem_range.mp hs)
      rw [show n + m + 1 - 1 - s = n + m - s by omega, show n + m - (n + m - s) = s by omega]
    rw [hcv', mul_sum]
    refine sum_congr rfl fun s _ ↦ ?_
    have hcomm :=
      (Nat.cast_commute (n.choose j * m.choose j) (_root_.Ring.choose x (n + m - s))).eq
    calc
      (n.choose j : R) * (m.choose j : R) *
          (_root_.Ring.choose x (n + m - s) * (j.choose s : R))
        = ((n.choose j * m.choose j : ℕ) : R) *
            _root_.Ring.choose x (n + m - s) * (j.choose s : R) := by
          push_cast; simp only [mul_assoc]
      _ = _root_.Ring.choose x (n + m - s) *
            ((n.choose j * m.choose j : ℕ) : R) * (j.choose s : R) := by
          rw [hcomm]
      _ = _root_.Ring.choose x (n + m - s) *
            ((n.choose j * m.choose j * j.choose s : ℕ) : R) := by
          push_cast; simp only [mul_assoc]
  rw [sum_congr rfl hexpand, sum_comm]
  have hinner : ∀ s ∈ range (n + m + 1),
      ∑ j ∈ range (n + 1),
          _root_.Ring.choose x (n + m - s) * ((n.choose j * m.choose j * j.choose s : ℕ) : R) =
        _root_.Ring.choose x (n + m - s) *
          ((∑ j ∈ range (n + 1), n.choose j * m.choose j * j.choose s : ℕ) : R) := by
    intro s _
    rw [← mul_sum, Nat.cast_sum]
  rw [sum_congr rfl hinner]
  have htrunc :
      ∑ s ∈ range (n + m + 1),
          _root_.Ring.choose x (n + m - s) *
            ((∑ j ∈ range (n + 1), n.choose j * m.choose j * j.choose s : ℕ) : R) =
        ∑ s ∈ range (m + 1),
          _root_.Ring.choose x (n + m - s) * ((n.choose s * (n + m - s).choose n : ℕ) : R) := by
    rw [← sum_subset (range_mono (by omega : m + 1 ≤ n + m + 1))]
    · refine sum_congr rfl fun s hs ↦ ?_
      rw [sum_range_choose_mul_choose_mul_choose_of_le (Nat.lt_succ_iff.mp (mem_range.mp hs))]
    · intro s hs hnot
      rw [mem_range] at hs hnot
      rw [sum_range_choose_mul_choose_mul_choose_of_lt (by omega), Nat.cast_zero, mul_zero]
  rw [htrunc]
  have hterm : ∀ s ∈ range (m + 1),
      _root_.Ring.choose x (n + m - s) * ((n.choose s * (n + m - s).choose n : ℕ) : R) =
        _root_.Ring.choose x n * (_root_.Ring.choose (x - (n : R)) (m - s) * (n.choose s : R)) := by
    intro s hs
    have hsm : s ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hs)
    have hnm_le : n ≤ n + m - s := by omega
    have hcomm := (Nat.cast_commute (n.choose s) (((n + m - s).choose n : ℕ) : R)).eq
    push_cast
    rw [hcomm, ← mul_assoc, choose_mul_natCast_choose x hnm_le,
      show n + m - s - n = m - s by omega, mul_assoc]
  rw [sum_congr rfl hterm, ← mul_sum]
  congr 1
  calc
    ∑ s ∈ range (m + 1), _root_.Ring.choose (x - (n : R)) (m - s) * (n.choose s : R)
      = ∑ r ∈ range (m + 1), _root_.Ring.choose (x - (n : R)) r * (n.choose (m - r) : R) := by
        rw [← sum_range_reflect
          (fun r ↦ _root_.Ring.choose (x - (n : R)) r * (n.choose (m - r) : R)) (m + 1)]
        refine sum_congr rfl fun s hs ↦ ?_
        have hsm : s ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hs)
        rw [show m + 1 - 1 - s = m - s by omega, show m - (m - s) = s by omega]
    _ = _root_.Ring.choose ((x - (n : R)) + (n : R)) m :=
        sum_range_choose_mul_natCast_choose_sub (x - (n : R)) n m
    _ = _root_.Ring.choose x m := by rw [sub_add_cancel]

private lemma choose_sq_mul_two_mul_choose_eq (n m i : ℕ) (him : i ≤ m) (hmn : m ≤ n) :
    n.choose m * n.choose m * m.choose i * m.choose (n - i) =
      n.choose i * n.choose i * ((n - i).choose (m - i) * i.choose (n - m)) := by
  have h1 : n.choose m * m.choose i = n.choose i * (n - i).choose (m - i) :=
    Nat.choose_mul him
  have h2 : n.choose m * m.choose (n - i) = n.choose i * i.choose (n - m) := by
    rcases le_or_gt (n - i) m with hnim | hmni
    · have hin : i ≤ n := him.trans hmn
      have h := Nat.choose_mul (n := n) hnim
      rw [Nat.choose_symm hin, show n - (n - i) = i by omega,
        ← Nat.choose_symm (by omega : m - (n - i) ≤ i),
        show i - (m - (n - i)) = n - m by omega] at h
      exact h
    · have h1' : m.choose (n - i) = 0 := Nat.choose_eq_zero_of_lt hmni
      have h2' : i.choose (n - m) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h1', h2', mul_zero, mul_zero]
  calc
    n.choose m * n.choose m * m.choose i * m.choose (n - i)
      = (n.choose m * m.choose i) * (n.choose m * m.choose (n - i)) := by ring
    _ = (n.choose i * (n - i).choose (m - i)) * (n.choose i * i.choose (n - m)) := by rw [h1, h2]
    _ = n.choose i * n.choose i * ((n - i).choose (m - i) * i.choose (n - m)) := by ring

/-- **Generalized fourth-power Strehl-type identity** in any binomial ring: for all
$n \in \mathbb{N}$,
$$\sum_{k=0}^{n} \binom{n}{k}^2 \binom{x}{k} \binom{x}{n - k}
  = \sum_{k=0}^{n} \binom{x}{n - k} \binom{x + k}{k} \binom{2(n - k)}{n} \binom{n}{k}.$$ -/
theorem sum_range_choose_sq_mul_choose (x : R) (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : R) ^ 2 * _root_.Ring.choose x k * _root_.Ring.choose x (n - k) =
      ∑ k ∈ range (n + 1),
        _root_.Ring.choose x (n - k) * _root_.Ring.choose (x + (k : R)) k *
          ((2 * (n - k)).choose n : R) * (n.choose k : R) := by
  symm
  have hrefl :
      ∑ k ∈ range (n + 1),
          _root_.Ring.choose x (n - k) * _root_.Ring.choose (x + (k : R)) k *
            ((2 * (n - k)).choose n : R) * (n.choose k : R) =
        ∑ m ∈ range (n + 1),
          (n.choose m : R) ^ 2 * ((2 * m).choose n : R) *
            _root_.Ring.choose (x + ((n - m : ℕ) : R)) n := by
    have hrefl_pt :
        ∑ k ∈ range (n + 1),
            _root_.Ring.choose x (n - k) * _root_.Ring.choose (x + (k : R)) k *
              ((2 * (n - k)).choose n : R) * (n.choose k : R) =
          ∑ k ∈ range (n + 1),
            _root_.Ring.choose x (n + 1 - 1 - k) *
              _root_.Ring.choose (x + ((n - (n + 1 - 1 - k) : ℕ) : R))
                (n - (n + 1 - 1 - k)) * ((2 * (n + 1 - 1 - k)).choose n : R) *
              (n.choose (n + 1 - 1 - k) : R) := by
      refine sum_congr rfl fun k hk ↦ ?_
      have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
      rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega,
        Nat.choose_symm hkn]
    rw [hrefl_pt, sum_range_reflect (fun m ↦
      _root_.Ring.choose x m * _root_.Ring.choose (x + ((n - m : ℕ) : R)) (n - m) *
        ((2 * m).choose n : R) * (n.choose m : R)) (n + 1)]
    refine sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hm)
    rw [choose_mul_choose_add_sub x hmn]
    have hcomm1 :=
      (Nat.cast_commute ((2 * m).choose n) (_root_.Ring.choose (x + ((n - m : ℕ) : R)) n)).eq
    have hcomm2 :=
      (Nat.cast_commute (n.choose m) (_root_.Ring.choose (x + ((n - m : ℕ) : R)) n)).eq
    have hcomm3 := (Nat.cast_commute (n.choose m) (((2 * m).choose n : ℕ) : R)).eq
    calc
      (n.choose m : R) * _root_.Ring.choose (x + ((n - m : ℕ) : R)) n *
          ((2 * m).choose n : R) * (n.choose m : R)
        = (n.choose m : R) * (_root_.Ring.choose (x + ((n - m : ℕ) : R)) n *
            ((2 * m).choose n : R)) * (n.choose m : R) := by simp only [mul_assoc]
      _ = (n.choose m : R) * (((2 * m).choose n : R) *
            _root_.Ring.choose (x + ((n - m : ℕ) : R)) n) * (n.choose m : R) := by rw [← hcomm1]
      _ = (n.choose m : R) * ((2 * m).choose n : R) *
            (_root_.Ring.choose (x + ((n - m : ℕ) : R)) n * (n.choose m : R)) := by
          simp only [mul_assoc]
      _ = (n.choose m : R) * ((2 * m).choose n : R) *
            ((n.choose m : R) * _root_.Ring.choose (x + ((n - m : ℕ) : R)) n) := by rw [← hcomm2]
      _ = (n.choose m : R) * (((2 * m).choose n : R) * (n.choose m : R)) *
            _root_.Ring.choose (x + ((n - m : ℕ) : R)) n := by simp only [mul_assoc]
      _ = (n.choose m : R) * ((n.choose m : R) * ((2 * m).choose n : R)) *
            _root_.Ring.choose (x + ((n - m : ℕ) : R)) n := by rw [hcomm3]
      _ = (n.choose m : R) ^ 2 * ((2 * m).choose n : R) *
            _root_.Ring.choose (x + ((n - m : ℕ) : R)) n := by simp only [sq, mul_assoc]
  rw [hrefl]
  have hexpand : ∀ m ∈ range (n + 1),
      (n.choose m : R) ^ 2 * ((2 * m).choose n : R) *
          _root_.Ring.choose (x + ((n - m : ℕ) : R)) n =
        ∑ i ∈ range (n + 1),
          ((n.choose m * n.choose m * m.choose i * m.choose (n - i) : ℕ) : R) *
            _root_.Ring.choose (x + ((n - m : ℕ) : R)) n := by
    intro m _
    have h2m := Nat.add_choose_eq m m n
    rw [← two_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ m.choose a * m.choose b)] at h2m
    rw [h2m, Nat.cast_sum, mul_sum, sum_mul]
    refine sum_congr rfl fun i _ ↦ ?_
    push_cast; simp only [sq, mul_assoc]
  rw [sum_congr rfl hexpand, sum_comm]
  refine sum_congr rfl fun i hi ↦ ?_
  have hin : i ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hi)
  have hsub : Icc i n ⊆ range (n + 1) := fun m hm ↦
    mem_range.mpr (lt_of_le_of_lt (mem_Icc.mp hm).2 (Nat.lt_succ_self n))
  have hvan : ∀ m ∈ range (n + 1), m ∉ Icc i n →
      ((n.choose m * n.choose m * m.choose i * m.choose (n - i) : ℕ) : R) *
        _root_.Ring.choose (x + ((n - m : ℕ) : R)) n = 0 := by
    intro m hm hnot
    rw [mem_range] at hm
    rw [mem_Icc, not_and_or] at hnot
    rcases hnot with hlt | hgt
    · simp [Nat.choose_eq_zero_of_lt (not_le.mp hlt)]
    · omega
  rw [← sum_subset hsub hvan, ← Ico_add_one_right_eq_Icc, sum_Ico_eq_sum_range]
  have hreindex :
      ∑ j ∈ range (n + 1 - i),
          ((n.choose (i + j) * n.choose (i + j) * (i + j).choose i *
            (i + j).choose (n - i) : ℕ) : R) *
            _root_.Ring.choose (x + ((n - (i + j) : ℕ) : R)) n =
        (n.choose i : R) ^ 2 *
          ∑ j ∈ range (n - i + 1),
            ((n - i).choose j : R) * (i.choose ((n - i) - j) : R) *
              _root_.Ring.choose (x + (((n - i) - j : ℕ) : R)) ((n - i) + i) := by
    rw [show n + 1 - i = n - i + 1 by omega, mul_sum]
    refine sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ n - i := Nat.lt_succ_iff.mp (mem_range.mp hj)
    have h1 := choose_sq_mul_two_mul_choose_eq n (i + j) i (Nat.le_add_right i j) (by omega)
    rw [Nat.add_sub_cancel_left] at h1
    rw [h1, show n - (i + j) = (n - i) - j by omega, show n - i + i = n by omega]
    push_cast; simp only [sq, mul_assoc]
  rw [hreindex, riordan_identity x (n - i) i]
  have hcomm : Commute (_root_.Ring.choose x (n - i)) (_root_.Ring.choose x i) :=
    Commute.ringChoose (Commute.refl x) (n - i) i
  rw [hcomm.eq, mul_assoc]

/-! ### 3. Negative-Integer Evaluations -/

/-- Negative-integer evaluation of `_root_.Ring.choose` in any binomial ring:
$\binom{-(a + 1)}{k} = (-1)^k \binom{a + k}{k}$. -/
theorem choose_neg_natCast_add_one (a k : ℕ) :
    _root_.Ring.choose (-((a : R) + 1)) k = (-1 : R) ^ k * ((a + k).choose k : R) := by
  rw [_root_.Ring.choose_neg, Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast,
    show ((a : R) + 1) + (k : R) - 1 = ((a + k : ℕ) : R) by push_cast; abel,
    _root_.Ring.choose_natCast]

end RingBinomial

end PaperLib.Ring

namespace PaperLib.Nat

/-- **Riordan's identity** over $\mathbb{N}$: for all $n, m, a \in \mathbb{N}$,
$$\sum_{k=0}^{n} \binom{n}{k}\binom{m}{n-k}\binom{a + n - k}{n + m} = \binom{a}{n}\binom{a}{m}.$$ -/
theorem riordan_identity (n m a : ℕ) :
    ∑ k ∈ range (n + 1), n.choose k * m.choose (n - k) * (a + n - k).choose (n + m) =
      a.choose n * a.choose m := by
  apply Int.ofNat.inj
  have h := PaperLib.Ring.riordan_identity (a : ℤ) n m
  rw [_root_.Ring.choose_natCast, _root_.Ring.choose_natCast] at h
  simp only [Int.ofNat_eq_natCast, Nat.cast_sum, Nat.cast_mul] at h ⊢
  rw [← h]
  refine sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have harg : ((a + n - k : ℕ) : ℤ) = (a : ℤ) + ((n - k : ℕ) : ℤ) := by
    omega
  rw [← _root_.Ring.choose_natCast (a + n - k) (n + m), harg]

/-- Negative-integer specialization ($x = -n - 1$) of the generalized fourth-power Strehl-type
identity over $\mathbb{N}$:
$$\sum_{k=0}^{n} \binom{n}{k}^2 \binom{n + k}{k} \binom{2n - k}{n}
  = \sum_{k=0}^{n} \binom{n}{k}^2 \binom{2n - k}{n} \binom{2(n - k)}{n}.$$ -/
theorem sum_range_choose_sq_mul_add_choose (n : ℕ) :
    ∑ k ∈ range (n + 1), n.choose k ^ 2 * (n + k).choose k * (2 * n - k).choose n =
      ∑ k ∈ range (n + 1), n.choose k ^ 2 * (2 * n - k).choose n * (2 * (n - k)).choose n := by
  have h := PaperLib.Ring.sum_range_choose_sq_mul_choose (-((n : ℤ) + 1)) n
  have hlhs :
      ∑ k ∈ range (n + 1),
          (n.choose k : ℤ) ^ 2 * _root_.Ring.choose (-((n : ℤ) + 1)) k *
            _root_.Ring.choose (-((n : ℤ) + 1)) (n - k) =
        (-1 : ℤ) ^ n * ∑ k ∈ range (n + 1),
          (n.choose k : ℤ) ^ 2 * ((n + k).choose k : ℤ) * ((2 * n - k).choose n : ℤ) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [PaperLib.Ring.choose_neg_natCast_add_one, PaperLib.Ring.choose_neg_natCast_add_one]
    have hsym : (n + (n - k)).choose (n - k) = (2 * n - k).choose n := by
      rw [show n + (n - k) = 2 * n - k by omega,
        Nat.choose_symm_of_eq_add (show 2 * n - k = (n - k) + n by omega)]
    rw [hsym]
    have hsign : (-1 : ℤ) ^ k * (-1 : ℤ) ^ (n - k) = (-1 : ℤ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    calc
      (n.choose k : ℤ) ^ 2 * ((-1 : ℤ) ^ k * ((n + k).choose k : ℤ)) *
          ((-1 : ℤ) ^ (n - k) * ((2 * n - k).choose n : ℤ))
        = ((-1 : ℤ) ^ k * (-1 : ℤ) ^ (n - k)) *
            ((n.choose k : ℤ) ^ 2 * ((n + k).choose k : ℤ) * ((2 * n - k).choose n : ℤ)) := by ring
      _ = (-1 : ℤ) ^ n *
            ((n.choose k : ℤ) ^ 2 * ((n + k).choose k : ℤ) * ((2 * n - k).choose n : ℤ)) := by
          rw [hsign]
  have hrhs :
      ∑ k ∈ range (n + 1),
          _root_.Ring.choose (-((n : ℤ) + 1)) (n - k) *
            _root_.Ring.choose (-((n : ℤ) + 1) + (k : ℤ)) k * ((2 * (n - k)).choose n : ℤ) *
            (n.choose k : ℤ) =
        (-1 : ℤ) ^ n * ∑ k ∈ range (n + 1),
          (n.choose k : ℤ) ^ 2 * ((2 * n - k).choose n : ℤ) * ((2 * (n - k)).choose n : ℤ) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [PaperLib.Ring.choose_neg_natCast_add_one]
    have hsym1 : (n + (n - k)).choose (n - k) = (2 * n - k).choose n := by
      rw [show n + (n - k) = 2 * n - k by omega,
        Nat.choose_symm_of_eq_add (show 2 * n - k = (n - k) + n by omega)]
    have hneg2 :
        _root_.Ring.choose (-((n : ℤ) + 1) + (k : ℤ)) k = (-1 : ℤ) ^ k * (n.choose k : ℤ) := by
      rw [show -((n : ℤ) + 1) + (k : ℤ) = -(((n - k : ℕ) : ℤ) + 1) by omega,
        PaperLib.Ring.choose_neg_natCast_add_one, show n - k + k = n by omega]
    rw [hsym1, hneg2]
    have hsign : (-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k = (-1 : ℤ) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    calc
      (-1 : ℤ) ^ (n - k) * ((2 * n - k).choose n : ℤ) * ((-1 : ℤ) ^ k * (n.choose k : ℤ)) *
          ((2 * (n - k)).choose n : ℤ) * (n.choose k : ℤ)
        = ((-1 : ℤ) ^ (n - k) * (-1 : ℤ) ^ k) *
            ((n.choose k : ℤ) ^ 2 * ((2 * n - k).choose n : ℤ) *
              ((2 * (n - k)).choose n : ℤ)) := by ring
      _ = (-1 : ℤ) ^ n *
            ((n.choose k : ℤ) ^ 2 * ((2 * n - k).choose n : ℤ) *
              ((2 * (n - k)).choose n : ℤ)) := by rw [hsign]
  rw [hlhs, hrhs] at h
  have hmul := congrArg ((-1 : ℤ) ^ n * ·) h
  have hsq : (-1 : ℤ) ^ n * (-1 : ℤ) ^ n = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul n)]
  simp only [← mul_assoc, hsq, one_mul] at hmul
  exact Int.ofNat.inj (by simpa only [Int.ofNat_eq_natCast, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow] using hmul)

end PaperLib.Nat

/-! ### 4. Half-Integer Evaluations over Characteristic-Zero Fields -/

namespace PaperLib.Ring

section FieldSpecializations

variable {K : Type*} [Field K] [CharZero K]

private lemma choose_succ_eq_field (x : K) (k : ℕ) :
    ((k + 1 : ℕ) : K) * _root_.Ring.choose x (k + 1) = (x - (k : K)) * _root_.Ring.choose x k := by
  have h := choose_mul_natCast_choose x (Nat.le_succ k)
  rw [Nat.choose_succ_self_right, Nat.succ_eq_add_one, show k + 1 - k = 1 by omega,
    _root_.Ring.choose_one_right] at h
  rw [mul_comm ((k + 1 : ℕ) : K), mul_comm (x - (k : K)), h]

/-- Closed form for $\binom{-1/2}{k}$ in any characteristic-zero field:
$$\binom{-1/2}{k} = \frac{(-1)^k}{4^k}\binom{2k}{k}.$$ -/
theorem choose_neg_one_div_two (k : ℕ) :
    _root_.Ring.choose (-1 / 2 : K) k = (-1 : K) ^ k / (4 : K) ^ k * ((2 * k).choose k : K) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hk1 : ((k + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr k.succ_ne_zero
    have hstep := choose_succ_eq_field (-1 / 2 : K) k
    have hcb : ((k + 1 : ℕ) : K) * ((2 * (k + 1)).choose (k + 1) : K) =
        (2 * (2 * (k : K) + 1)) * ((2 * k).choose k : K) := by
      have hnat := congrArg (Nat.cast : ℕ → K) (Nat.succ_mul_centralBinom_succ k)
      simpa [Nat.centralBinom_eq_two_mul_choose] using hnat
    apply mul_left_cancel₀ hk1
    rw [hstep, ih, pow_succ, pow_succ]
    have h4 : (4 : K) ≠ 0 := by norm_num
    have h2 : (2 : K) ≠ 0 := by norm_num
    calc
      (-1 / 2 - (k : K)) * ((-1 : K) ^ k / (4 : K) ^ k * ((2 * k).choose k : K))
        = (-(2 * (k : K) + 1) / 2) * ((-1 : K) ^ k / (4 : K) ^ k * ((2 * k).choose k : K)) := by
          ring
      _ = (-1 : K) ^ k * (-1) / ((4 : K) ^ k * 4) *
            ((2 * (2 * (k : K) + 1)) * ((2 * k).choose k : K)) := by
          field_simp; ring
      _ = (-1 : K) ^ k * (-1) / ((4 : K) ^ k * 4) *
            (((k + 1 : ℕ) : K) * ((2 * (k + 1)).choose (k + 1) : K)) := by rw [hcb]
      _ = ((k + 1 : ℕ) : K) *
            ((-1 : K) ^ k * (-1) / ((4 : K) ^ k * 4) * ((2 * (k + 1)).choose (k + 1) : K)) := by
          ring

/-- Closed form for $\binom{1/2 + k}{k}$ in any characteristic-zero field:
$$\binom{k + 1/2}{k} = \frac{2k + 1}{4^k}\binom{2k}{k}.$$ -/
theorem choose_one_div_two_add (k : ℕ) :
    _root_.Ring.choose (1 / 2 + (k : K)) k =
      (2 * (k : K) + 1) / (4 : K) ^ k * ((2 * k).choose k : K) := by
  have hneg := _root_.Ring.choose_neg (1 / 2 : K) (k + 1)
  rw [← neg_div, show (1 / 2 : K) + ((k + 1 : ℕ) : K) - 1 = 1 / 2 + (k : K) by push_cast; ring,
    Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] at hneg
  have hstep := choose_succ_eq_field (1 / 2 + (k : K)) k
  rw [show (1 / 2 + (k : K)) - (k : K) = (1 / 2 : K) by ring] at hstep
  have hmul : _root_.Ring.choose (1 / 2 + (k : K)) k =
      2 * ((k + 1 : ℕ) : K) * ((-1 : K) ^ (k + 1) * _root_.Ring.choose (-1 / 2 : K) (k + 1)) := by
    have hsign : (-1 : K) ^ (k + 1) * (-1 : K) ^ (k + 1) = 1 := by
      rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
    calc
      _root_.Ring.choose (1 / 2 + (k : K)) k
        = 2 * ((1 / 2 : K) * _root_.Ring.choose (1 / 2 + (k : K)) k) := by ring
      _ = 2 * (((k + 1 : ℕ) : K) * _root_.Ring.choose (1 / 2 + (k : K)) (k + 1)) := by rw [hstep]
      _ = 2 * ((k + 1 : ℕ) : K) *
            ((-1 : K) ^ (k + 1) *
              ((-1 : K) ^ (k + 1) * _root_.Ring.choose (1 / 2 + (k : K)) (k + 1))) := by
          rw [← mul_assoc ((-1 : K) ^ (k + 1)), hsign, one_mul, mul_assoc]
      _ = 2 * ((k + 1 : ℕ) : K) *
            ((-1 : K) ^ (k + 1) * _root_.Ring.choose (-1 / 2 : K) (k + 1)) := by
          rw [← hneg]
  rw [hmul, choose_neg_one_div_two (k + 1)]
  have hsign : (-1 : K) ^ (k + 1) * (-1 : K) ^ (k + 1) = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul _)]
  have hcb : ((k + 1 : ℕ) : K) * ((2 * (k + 1)).choose (k + 1) : K) =
      (2 * (2 * (k : K) + 1)) * ((2 * k).choose k : K) := by
    have hnat := congrArg (Nat.cast : ℕ → K) (Nat.succ_mul_centralBinom_succ k)
    simpa [Nat.centralBinom_eq_two_mul_choose] using hnat
  have h4 : (4 : K) ≠ 0 := by norm_num
  calc
    2 * ((k + 1 : ℕ) : K) *
        ((-1 : K) ^ (k + 1) *
          ((-1 : K) ^ (k + 1) / (4 : K) ^ (k + 1) * ((2 * (k + 1)).choose (k + 1) : K)))
      = 2 * ((-1 : K) ^ (k + 1) * (-1 : K) ^ (k + 1)) / (4 : K) ^ (k + 1) *
          (((k + 1 : ℕ) : K) * ((2 * (k + 1)).choose (k + 1) : K)) := by ring
    _ = 2 * 1 / ((4 : K) ^ k * 4) * ((2 * (2 * (k : K) + 1)) * ((2 * k).choose k : K)) := by
          rw [hsign, hcb, pow_succ]
    _ = (2 * (k : K) + 1) / (4 : K) ^ k * ((2 * k).choose k : K) := by
          field_simp; ring

/-- Closed form for $\binom{1/2}{k}$ in any characteristic-zero field:
$$\binom{1/2}{k} = \frac{(-1)^{k + 1}}{4^k (2k - 1)}\binom{2k}{k}.$$ -/
theorem choose_one_div_two (k : ℕ) :
    _root_.Ring.choose (1 / 2 : K) k =
      (-1 : K) ^ (k + 1) / ((4 : K) ^ k * (2 * (k : ℤ) - 1 : K)) * ((2 * k).choose k : K) := by
  cases k with
  | zero => norm_num
  | succ m =>
    have hsucc : _root_.Ring.choose (1 / 2 : K) (m + 1) =
        _root_.Ring.choose (-1 / 2 : K) m + _root_.Ring.choose (-1 / 2 : K) (m + 1) := by
      have hp := _root_.Ring.choose_succ_succ (-1 / 2 : K) m
      rwa [show (-1 / 2 : K) + 1 = 1 / 2 by ring] at hp
    have hm1 : ((m + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr m.succ_ne_zero
    have hodd : (2 * ((m + 1 : ℕ) : ℤ) - 1 : K) ≠ 0 := by
      have hint : (2 * ((m + 1 : ℕ) : ℤ) - 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast hint
    have hcb : ((m + 1 : ℕ) : K) * ((2 * (m + 1)).choose (m + 1) : K) =
        (2 * (2 * (m : K) + 1)) * ((2 * m).choose m : K) := by
      have hnat := congrArg (Nat.cast : ℕ → K) (Nat.succ_mul_centralBinom_succ m)
      simpa [Nat.centralBinom_eq_two_mul_choose] using hnat
    apply mul_left_cancel₀ hm1
    rw [hsucc, choose_neg_one_div_two m, choose_neg_one_div_two (m + 1)]
    have h4 : (4 : K) ≠ 0 := by norm_num
    have hcast : (2 * ((m + 1 : ℕ) : ℤ) - 1 : K) = 2 * (m : K) + 1 := by
      push_cast; ring
    rw [hcast] at hodd ⊢
    calc
      ((m + 1 : ℕ) : K) *
          ((-1 : K) ^ m / (4 : K) ^ m * ((2 * m).choose m : K) +
            (-1 : K) ^ (m + 1) / (4 : K) ^ (m + 1) * ((2 * (m + 1)).choose (m + 1) : K))
        = (-1 : K) ^ m / (4 : K) ^ (m + 1) *
            (4 * ((m + 1 : ℕ) : K) * ((2 * m).choose m : K) -
              ((m + 1 : ℕ) : K) * ((2 * (m + 1)).choose (m + 1) : K)) := by
          rw [pow_succ, pow_succ]; field_simp; ring
      _ = (-1 : K) ^ m / (4 : K) ^ (m + 1) *
            (4 * ((m + 1 : ℕ) : K) * ((2 * m).choose m : K) -
              (2 * (2 * (m : K) + 1)) * ((2 * m).choose m : K)) := by rw [hcb]
      _ = (-1 : K) ^ m / ((4 : K) ^ (m + 1) * (2 * (m : K) + 1)) *
            ((2 * (2 * (m : K) + 1)) * ((2 * m).choose m : K)) := by
          field_simp; push_cast; ring
      _ = (-1 : K) ^ m / ((4 : K) ^ (m + 1) * (2 * (m : K) + 1)) *
            (((m + 1 : ℕ) : K) * ((2 * (m + 1)).choose (m + 1) : K)) := by rw [hcb]
      _ = ((m + 1 : ℕ) : K) *
            ((-1 : K) ^ (m + 1 + 1) / ((4 : K) ^ (m + 1) * (2 * (m : K) + 1)) *
              ((2 * (m + 1)).choose (m + 1) : K)) := by
          rw [pow_succ, pow_succ]; ring

private lemma choose_neg_one_div_two_add (k : ℕ) :
    _root_.Ring.choose (-1 / 2 + (k : K)) k = 1 / (4 : K) ^ k * ((2 * k).choose k : K) := by
  have hneg := _root_.Ring.choose_neg (1 / 2 : K) k
  rw [← neg_div, show (1 / 2 : K) + (k : K) - 1 = -1 / 2 + (k : K) by ring,
    Units.smul_def, zsmul_eq_mul, Int.cast_negOnePow_natCast] at hneg
  have hsign : (-1 : K) ^ k * (-1 : K) ^ k = 1 := by
    rw [← pow_add, ← two_mul, Even.neg_one_pow (even_two_mul k)]
  calc
    _root_.Ring.choose (-1 / 2 + (k : K)) k
      = (-1 : K) ^ k * ((-1 : K) ^ k * _root_.Ring.choose (-1 / 2 + (k : K)) k) := by
        rw [← mul_assoc, hsign, one_mul]
    _ = (-1 : K) ^ k * _root_.Ring.choose (-1 / 2 : K) k := by rw [← hneg]
    _ = (-1 : K) ^ k * ((-1 : K) ^ k / (4 : K) ^ k * ((2 * k).choose k : K)) := by
        rw [choose_neg_one_div_two]
    _ = 1 / (4 : K) ^ k * ((2 * k).choose k : K) := by
        rw [← mul_assoc, mul_div_assoc', hsign]

/-- Repaired $x = 1/2$ alternating half-integer sum identity over any characteristic-zero field:
$$(-1)^n \sum_{k=0}^n \frac{\binom{n}{k}^2 \binom{2k}{k} \binom{2(n - k)}{n - k}}
  {(2k - 1)(2(n - k) - 1)}
  = \sum_{k=0}^n \frac{\binom{2k}{k} \binom{2(n - k)}{n - k} \binom{2(n - k)}{n} \binom{n}{k}
    (2k + 1) (-1)^{n - k + 1}}{2(n - k) - 1}.$$ -/
theorem sum_range_choose_one_div_two (n : ℕ) :
    (-1 : K) ^ n *
        ∑ k ∈ range (n + 1),
          ((n.choose k : K) ^ 2 * ((2 * k).choose k : K) * ((2 * (n - k)).choose (n - k) : K)) /
            ((2 * (k : ℤ) - 1 : K) * (2 * ((n - k : ℕ) : ℤ) - 1 : K)) =
      ∑ k ∈ range (n + 1),
        ((2 * k).choose k : K) * ((2 * (n - k)).choose (n - k) : K) *
          ((2 * (n - k)).choose n : K) * (n.choose k : K) *
          ((2 * (k : K) + 1) * (-1 : K) ^ (n - k + 1)) /
          (2 * ((n - k : ℕ) : ℤ) - 1 : K) := by
  have h := congrArg ((4 : K) ^ n * ·) (sum_range_choose_sq_mul_choose (1 / 2 : K) n)
  rw [mul_sum, mul_sum] at h
  have hlhs :
      ∑ k ∈ range (n + 1),
          (4 : K) ^ n * ((n.choose k : K) ^ 2 * _root_.Ring.choose (1 / 2 : K) k *
            _root_.Ring.choose (1 / 2 : K) (n - k)) =
        (-1 : K) ^ n * ∑ k ∈ range (n + 1),
          ((n.choose k : K) ^ 2 * ((2 * k).choose k : K) * ((2 * (n - k)).choose (n - k) : K)) /
            ((2 * (k : ℤ) - 1 : K) * (2 * ((n - k : ℕ) : ℤ) - 1 : K)) := by
    rw [mul_sum]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [choose_one_div_two k, choose_one_div_two (n - k)]
    have h4pow : (4 : K) ^ k * (4 : K) ^ (n - k) = (4 : K) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    have hsign : (-1 : K) ^ (k + 1) * (-1 : K) ^ (n - k + 1) = (-1 : K) ^ n := by
      rw [← pow_add, show k + 1 + (n - k + 1) = n + 2 by omega, pow_add,
        show (-1 : K) ^ 2 = 1 by norm_num, mul_one]
    have h4k : (4 : K) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h4nk : (4 : K) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) (by norm_num)
    have hk_ne : (2 * (k : ℤ) - 1 : K) ≠ 0 := by
      have hint : (2 * (k : ℤ) - 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast hint
    have hnk_ne : (2 * ((n - k : ℕ) : ℤ) - 1 : K) ≠ 0 := by
      have hint : (2 * ((n - k : ℕ) : ℤ) - 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast hint
    rw [← h4pow]
    calc
      (4 : K) ^ k * (4 : K) ^ (n - k) *
          ((n.choose k : K) ^ 2 *
            ((-1 : K) ^ (k + 1) / ((4 : K) ^ k * (2 * (k : ℤ) - 1 : K)) * ((2 * k).choose k : K)) *
            ((-1 : K) ^ (n - k + 1) / ((4 : K) ^ (n - k) * (2 * ((n - k : ℕ) : ℤ) - 1 : K)) *
              ((2 * (n - k)).choose (n - k) : K)))
        = ((-1 : K) ^ (k + 1) * (-1 : K) ^ (n - k + 1)) *
            (((n.choose k : K) ^ 2 * ((2 * k).choose k : K) * ((2 * (n - k)).choose (n - k) : K)) /
              ((2 * (k : ℤ) - 1 : K) * (2 * ((n - k : ℕ) : ℤ) - 1 : K))) := by
          field_simp
      _ = (-1 : K) ^ n *
            (((n.choose k : K) ^ 2 * ((2 * k).choose k : K) * ((2 * (n - k)).choose (n - k) : K)) /
              ((2 * (k : ℤ) - 1 : K) * (2 * ((n - k : ℕ) : ℤ) - 1 : K))) := by rw [hsign]
  have hrhs :
      ∑ k ∈ range (n + 1),
          (4 : K) ^ n *
            (_root_.Ring.choose (1 / 2 : K) (n - k) * _root_.Ring.choose (1 / 2 + (k : K)) k *
              ((2 * (n - k)).choose n : K) * (n.choose k : K)) =
        ∑ k ∈ range (n + 1),
          ((2 * k).choose k : K) * ((2 * (n - k)).choose (n - k) : K) *
            ((2 * (n - k)).choose n : K) * (n.choose k : K) *
            ((2 * (k : K) + 1) * (-1 : K) ^ (n - k + 1)) /
            (2 * ((n - k : ℕ) : ℤ) - 1 : K) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [choose_one_div_two (n - k), choose_one_div_two_add k]
    have h4pow : (4 : K) ^ (n - k) * (4 : K) ^ k = (4 : K) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have h4k : (4 : K) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h4nk : (4 : K) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) (by norm_num)
    have hnk_ne : (2 * ((n - k : ℕ) : ℤ) - 1 : K) ≠ 0 := by
      have hint : (2 * ((n - k : ℕ) : ℤ) - 1 : ℤ) ≠ 0 := by omega
      exact_mod_cast hint
    rw [← h4pow]
    field_simp
  rw [← hlhs, ← hrhs, h]

/-- Domb alternating sum identity (at $x = -1/2$) over any characteristic-zero field:
$$\sum_{k=0}^{n} \binom{n}{k}^2 \binom{2k}{k} \binom{2(n - k)}{n - k}
  = \sum_{k=0}^{n} (-1)^k \binom{2k}{k} \binom{2(n - k)}{n - k}
    \binom{2(n - k)}{n} \binom{n}{k}.$$ -/
theorem sum_range_domb_alt_field (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : K) ^ 2 * ((2 * k).choose k : K) * ((2 * (n - k)).choose (n - k) : K) =
      ∑ k ∈ range (n + 1),
        ((2 * k).choose k : K) * ((2 * (n - k)).choose (n - k) : K) *
          ((2 * (n - k)).choose n : K) * (n.choose k : K) * (-1 : K) ^ k := by
  have h := congrArg (((-1 : K) ^ n * (4 : K) ^ n) * ·)
    (sum_range_choose_sq_mul_choose (-1 / 2 : K) n)
  rw [mul_sum, mul_sum] at h
  have hlhs :
      ∑ k ∈ range (n + 1),
          (-1 : K) ^ n * (4 : K) ^ n *
            ((n.choose k : K) ^ 2 * _root_.Ring.choose (-1 / 2 : K) k *
              _root_.Ring.choose (-1 / 2 : K) (n - k)) =
        ∑ k ∈ range (n + 1),
          (n.choose k : K) ^ 2 * ((2 * k).choose k : K) * ((2 * (n - k)).choose (n - k) : K) := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [choose_neg_one_div_two k, choose_neg_one_div_two (n - k)]
    have h4pow : (4 : K) ^ k * (4 : K) ^ (n - k) = (4 : K) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hkn]
    have hsign : (-1 : K) ^ n * ((-1 : K) ^ k * (-1 : K) ^ (n - k)) = 1 := by
      rw [← pow_add, Nat.add_sub_cancel' hkn, ← pow_add, ← two_mul,
        Even.neg_one_pow (even_two_mul n)]
    have h4k : (4 : K) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h4nk : (4 : K) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) (by norm_num)
    rw [← h4pow]
    calc
      (-1 : K) ^ n * ((4 : K) ^ k * (4 : K) ^ (n - k)) *
          ((n.choose k : K) ^ 2 * ((-1 : K) ^ k / (4 : K) ^ k * ((2 * k).choose k : K)) *
            ((-1 : K) ^ (n - k) / (4 : K) ^ (n - k) * ((2 * (n - k)).choose (n - k) : K)))
        = ((-1 : K) ^ n * ((-1 : K) ^ k * (-1 : K) ^ (n - k))) *
            ((n.choose k : K) ^ 2 * ((2 * k).choose k : K) *
              ((2 * (n - k)).choose (n - k) : K)) := by field_simp
      _ = (n.choose k : K) ^ 2 * ((2 * k).choose k : K) *
            ((2 * (n - k)).choose (n - k) : K) := by rw [hsign, one_mul]
  have hrhs :
      ∑ k ∈ range (n + 1),
          (-1 : K) ^ n * (4 : K) ^ n *
            (_root_.Ring.choose (-1 / 2 : K) (n - k) *
              _root_.Ring.choose (-1 / 2 + (k : K)) k *
              ((2 * (n - k)).choose n : K) * (n.choose k : K)) =
        ∑ k ∈ range (n + 1),
          ((2 * k).choose k : K) * ((2 * (n - k)).choose (n - k) : K) *
            ((2 * (n - k)).choose n : K) * (n.choose k : K) * (-1 : K) ^ k := by
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [choose_neg_one_div_two (n - k), choose_neg_one_div_two_add k]
    have h4pow : (4 : K) ^ (n - k) * (4 : K) ^ k = (4 : K) ^ n := by
      rw [← pow_add, Nat.sub_add_cancel hkn]
    have hsign : (-1 : K) ^ n * (-1 : K) ^ (n - k) = (-1 : K) ^ k := by
      rw [← pow_add, show n + (n - k) = 2 * (n - k) + k by omega, pow_add,
        Even.neg_one_pow (even_two_mul (n - k)), one_mul]
    have h4k : (4 : K) ^ k ≠ 0 := pow_ne_zero k (by norm_num)
    have h4nk : (4 : K) ^ (n - k) ≠ 0 := pow_ne_zero (n - k) (by norm_num)
    rw [← h4pow]
    calc
      (-1 : K) ^ n * ((4 : K) ^ (n - k) * (4 : K) ^ k) *
          ((-1 : K) ^ (n - k) / (4 : K) ^ (n - k) * ((2 * (n - k)).choose (n - k) : K) *
            (1 / (4 : K) ^ k * ((2 * k).choose k : K)) *
            ((2 * (n - k)).choose n : K) * (n.choose k : K))
        = ((2 * k).choose k : K) * ((2 * (n - k)).choose (n - k) : K) *
            ((2 * (n - k)).choose n : K) * (n.choose k : K) *
            ((-1 : K) ^ n * (-1 : K) ^ (n - k)) := by field_simp
      _ = ((2 * k).choose k : K) * ((2 * (n - k)).choose (n - k) : K) *
            ((2 * (n - k)).choose n : K) * (n.choose k : K) * (-1 : K) ^ k := by rw [hsign]
  rw [← hlhs, ← hrhs, h]

end FieldSpecializations

end PaperLib.Ring

namespace PaperLib.Int

/-- Domb alternating sum identity over $\mathbb{Z}$:
$$\sum_{k=0}^{n} \binom{n}{k}^2 \binom{2k}{k} \binom{2(n - k)}{n - k}
  = \sum_{k=0}^{n} (-1)^k \binom{2k}{k} \binom{2(n - k)}{n - k}
    \binom{2(n - k)}{n} \binom{n}{k}.$$ -/
theorem sum_range_domb_alt (n : ℕ) :
    ∑ k ∈ range (n + 1),
        (n.choose k : ℤ) ^ 2 * ((2 * k).choose k : ℤ) * ((2 * (n - k)).choose (n - k) : ℤ) =
      ∑ k ∈ range (n + 1),
        ((2 * k).choose k : ℤ) * ((2 * (n - k)).choose (n - k) : ℤ) *
          ((2 * (n - k)).choose n : ℤ) * (n.choose k : ℤ) * (-1 : ℤ) ^ k := by
  apply Int.cast_injective (α := ℚ)
  simpa only [Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_natCast, Int.cast_neg,
    Int.cast_one] using PaperLib.Ring.sum_range_domb_alt_field (K := ℚ) n

end PaperLib.Int

/-! ### 5. Non-Vacuity and Sharpness Witnesses -/

namespace PaperLib.Ring

/-- Non-vacuity witness for Riordan's identity across negative integers (`x = -3`, `n = 2`,
`m = 3`) and natural numbers with `n > m` (`a = 5`, `n = 2`, `m = 1`). -/
private theorem riordan_identity_witness :
    (∑ k ∈ range 3,
        ((2 : ℕ).choose k : ℤ) * ((3 : ℕ).choose (2 - k) : ℤ) *
          _root_.Ring.choose ((-3 : ℤ) + ((2 - k : ℕ) : ℤ)) 5 =
      _root_.Ring.choose (-3 : ℤ) 2 * _root_.Ring.choose (-3 : ℤ) 3 ∧
      _root_.Ring.choose (-3 : ℤ) 2 * _root_.Ring.choose (-3 : ℤ) 3 = -60) ∧
      (∑ k ∈ range 3, (2 : ℕ).choose k * (1 : ℕ).choose (2 - k) * (5 + 2 - k).choose 3 =
        (5 : ℕ).choose 2 * (5 : ℕ).choose 1 ∧ (5 : ℕ).choose 2 * (5 : ℕ).choose 1 = 50) := by
  refine ⟨⟨riordan_identity (-3 : ℤ) 2 3, ?_⟩,
    ⟨PaperLib.Nat.riordan_identity 2 1 5, by decide⟩⟩
  have h2 : _root_.Ring.choose (-3 : ℤ) 2 = 6 := by
    have h := choose_neg_natCast_add_one (R := ℤ) 2 2
    norm_num at h
    exact h
  have h3 : _root_.Ring.choose (-3 : ℤ) 3 = -10 := by
    have h := choose_neg_natCast_add_one (R := ℤ) 2 3
    norm_num at h
    exact h
  rw [h2, h3]; decide

/-- Concrete witnesses for half-integer binomial evaluations, the repaired $x = 1/2$ alternating
identity (including failure without the $(-1)^n$ sign at $n = 1$), and the Domb sum at $n = 2$. -/
private theorem half_choose_witnesses :
    _root_.Ring.choose (-1 / 2 : ℚ) 2 = 3 / 8 ∧
      _root_.Ring.choose (-1 / 2 : ℚ) 3 = -5 / 16 ∧
      _root_.Ring.choose (1 / 2 + (2 : ℚ)) 2 = 15 / 8 ∧
      _root_.Ring.choose (1 / 2 : ℚ) 2 = -1 / 8 ∧
      _root_.Ring.choose (1 / 2 : ℚ) 3 = 1 / 16 ∧
      (∑ k ∈ range 2,
          (((1 : ℕ).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) *
            ((2 * (1 - k)).choose (1 - k) : ℚ)) /
            ((2 * (k : ℤ) - 1 : ℚ) * (2 * ((1 - k : ℕ) : ℤ) - 1 : ℚ)) ≠
        ∑ k ∈ range 2,
          ((2 * k).choose k : ℚ) * ((2 * (1 - k)).choose (1 - k) : ℚ) *
            ((2 * (1 - k)).choose 1 : ℚ) * ((1 : ℕ).choose k : ℚ) *
            ((2 * (k : ℚ) + 1) * (-1 : ℚ) ^ (1 - k + 1)) /
            (2 * ((1 - k : ℕ) : ℤ) - 1 : ℚ)) ∧
      ((-1 : ℚ) ^ 2 *
          ∑ k ∈ range 3,
            (((2 : ℕ).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) *
              ((2 * (2 - k)).choose (2 - k) : ℚ)) /
              ((2 * (k : ℤ) - 1 : ℚ) * (2 * ((2 - k : ℕ) : ℤ) - 1 : ℚ)) = 12 ∧
        ∑ k ∈ range 3,
          ((2 : ℕ).choose k : ℤ) ^ 2 * ((2 * k).choose k : ℤ) *
            ((2 * (2 - k)).choose (2 - k) : ℤ) = 28) := by
  have h1 : _root_.Ring.choose (-1 / 2 : ℚ) 2 = 3 / 8 := by
    rw [choose_neg_one_div_two]; norm_num [show (4 : ℕ).choose 2 = 6 by decide]
  have h2 : _root_.Ring.choose (-1 / 2 : ℚ) 3 = -5 / 16 := by
    rw [choose_neg_one_div_two]; norm_num [show (6 : ℕ).choose 3 = 20 by decide]
  have h3 : _root_.Ring.choose (1 / 2 + (2 : ℚ)) 2 = 15 / 8 := by
    rw [show (1 / 2 + (2 : ℚ)) = 1 / 2 + ((2 : ℕ) : ℚ) by norm_num, choose_one_div_two_add]
    norm_num [show (4 : ℕ).choose 2 = 6 by decide]
  have h4 : _root_.Ring.choose (1 / 2 : ℚ) 2 = -1 / 8 := by
    rw [choose_one_div_two]; norm_num [show (4 : ℕ).choose 2 = 6 by decide]
  have h5 : _root_.Ring.choose (1 / 2 : ℚ) 3 = 1 / 16 := by
    rw [choose_one_div_two]; norm_num [show (6 : ℕ).choose 3 = 20 by decide]
  have hne :
      ∑ k ∈ range 2,
          (((1 : ℕ).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) *
            ((2 * (1 - k)).choose (1 - k) : ℚ)) /
            ((2 * (k : ℤ) - 1 : ℚ) * (2 * ((1 - k : ℕ) : ℤ) - 1 : ℚ)) ≠
        ∑ k ∈ range 2,
          ((2 * k).choose k : ℚ) * ((2 * (1 - k)).choose (1 - k) : ℚ) *
            ((2 * (1 - k)).choose 1 : ℚ) * ((1 : ℕ).choose k : ℚ) *
            ((2 * (k : ℚ) + 1) * (-1 : ℚ) ^ (1 - k + 1)) /
            (2 * ((1 - k : ℕ) : ℤ) - 1 : ℚ) := by
    norm_num [Finset.sum_range_succ, Nat.choose]
  have h12 :
      (-1 : ℚ) ^ 2 *
          ∑ k ∈ range 3,
            (((2 : ℕ).choose k : ℚ) ^ 2 * ((2 * k).choose k : ℚ) *
              ((2 * (2 - k)).choose (2 - k) : ℚ)) /
              ((2 * (k : ℤ) - 1 : ℚ) * (2 * ((2 - k : ℕ) : ℤ) - 1 : ℚ)) = 12 := by
    norm_num [Finset.sum_range_succ, Nat.choose]
  have h28 :
      ∑ k ∈ range 3,
          ((2 : ℕ).choose k : ℤ) ^ 2 * ((2 * k).choose k : ℤ) *
            ((2 * (2 - k)).choose (2 - k) : ℤ) = 28 := by
    decide
  exact ⟨h1, h2, h3, h4, h5, hne, h12, h28⟩

/-- Witness for `PaperLib.Ring.intBinom`: vanishing at negative lower indices, nonvanishing at
negative upper indices, unconditional absorption at `(n, m) = (1, 2)`, and sharpness of `m ≤ n` in
`PaperLib.Ring.choose_mul_natCast_choose` (where truncated subtraction yields `3 ≠ 0`). -/
private theorem intBinom_neg_witness :
    intBinom (5 : ℤ) (-2 : ℤ) = 0 ∧
      intBinom (-3 : ℤ) (2 : ℤ) = 6 ∧
      intBinom (3 : ℤ) 1 * ((1 : ℕ).choose 2 : ℤ) = 0 ∧
      intBinom (3 : ℤ) 2 * intBinom (3 - (2 : ℤ)) ((1 : ℤ) - (2 : ℤ)) = 0 ∧
      _root_.Ring.choose (3 : ℤ) 2 * _root_.Ring.choose (3 - (2 : ℤ)) (1 - 2) = 3 := by
  have h1 : intBinom (5 : ℤ) (-2 : ℤ) = 0 := intBinom_of_neg (by decide)
  have h2 : intBinom (-3 : ℤ) (2 : ℤ) = 6 := by
    rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, intBinom_ofNat]
    have h := choose_neg_natCast_add_one (R := ℤ) 2 2
    norm_num at h
    exact h
  have h3 : intBinom (3 : ℤ) 1 * ((1 : ℕ).choose 2 : ℤ) = 0 := by decide
  have h4 : intBinom (3 : ℤ) 2 * intBinom (3 - (2 : ℤ)) ((1 : ℤ) - (2 : ℤ)) = 0 := by
    rw [show (1 : ℤ) - (2 : ℤ) = (-1 : ℤ) by norm_num,
      intBinom_of_neg (k := (-1 : ℤ)) (by decide), mul_zero]
  have h5 : _root_.Ring.choose (3 : ℤ) 2 * _root_.Ring.choose (3 - (2 : ℤ)) (1 - 2) = 3 := by
    rw [show (1 - 2 : ℕ) = 0 by decide, _root_.Ring.choose_zero_right, mul_one,
      show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, _root_.Ring.choose_natCast]
    decide
  exact ⟨h1, h2, h3, h4, h5⟩

end PaperLib.Ring
