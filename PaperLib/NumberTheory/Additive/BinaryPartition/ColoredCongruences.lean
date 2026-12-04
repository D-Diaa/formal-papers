module

public import PaperLib.NumberTheory.Additive.BinaryPartition.Colored
public import PaperLib.NumberTheory.Additive.BinaryPartition.RodsethGupta
public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.ZMod.Defs

import PaperLib.Computability.RegularSequence.Basic
import PaperLib.Computability.RegularSequence.Closure
import PaperLib.Computability.RegularSequence.Convolution
import PaperLib.Computability.RegularSequence.ModularReduction
import PaperLib.Data.Nat.Popcount
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown

/-!
# Congruences, $2$-Adic Valuations, and Automaticity of Colored Binary Partitions

This module develops the $2$-adic arithmetic and automaticity theory of the $m$-colored binary
partition function $b_m(n) = \mathrm{coloredBinaryPartition}(m, n)$
(`PaperLib.Nat.coloredBinaryPartition`):

1. **Binomial $2$-adic valuations and doubling congruences**: for $1 \le n \le 2^k$,
   $v_2\bigl(\binom{2^k}{n}\bigr) = k - v_2(n)$; for all $m, n \in \mathbb{N}$,
   $\binom{2m}{2n} \equiv \binom{m}{n} \pmod{2^{v_2(m) + 1}}$; and over $\mathbb{Z}/2\mathbb{Z}$,
   $B_{2^k - 1}(X) = \sum_{j = 0}^{2^k - 1} X^j$.
2. **Even-color binomial congruence**: for every positive even integer $m > 0$,
   \[
     b_m(n) \equiv \binom{m}{n} + 2^{v_2(m) + 1} \mathbf{1}_{n \ge 2}\binom{m - 2}{n - 2}
     \pmod{2^{v_2(m) + 2}}.
   \]
3. **Exact $2$-adic valuation of $b_{2^k - 1}(n)$**: for every $k \ge 1$, $n \in \mathbb{N}$, and
   $0 \le i < 2^{k+2}$,
   \[
     v_2\bigl(b_{2^k - 1}(2^{k+2} n + i)\bigr) =
     \begin{cases}
       v_2\bigl(b(8n)\bigr) & \text{if } i < 2^k, \\
       1 & \text{if } 2^k \le i < 2^{k+1}, \\
       2 & \text{if } 2^{k+1} \le i < 3 \cdot 2^k, \\
       1 & \text{if } 3 \cdot 2^k \le i < 2^{k+2},
     \end{cases}
   \]
   so $v_2(b_{2^k - 1}(n)) \in \{0, 1, 2\}$ for all $n$ and $v_2(b_{2^k - 1}(n)) = 0 \iff n < 2^k$.
4. **Modulo-$2^p$ $2$-automaticity**: for every $m, p \in \mathbb{N}$, the residue sequence
   $n \mapsto b_m(n) \bmod 2^p$ is $2$-automatic (`TauCeti.IsAutomatic 2`).

## Main declarations

- `PaperLib.NumberTheory.factorization_two_two_pow_choose`,
  `PaperLib.NumberTheory.two_mul_choose_two_mul_modEq`,
  `PaperLib.NumberTheory.coloredBinaryPartitionSeries_two_pow_sub_one_zmod2`: binomial $2$-adic
  valuation, doubling congruence, and modulo-$2$ polynomial reduction of $B_{2^k - 1}(X)$.
- `PaperLib.NumberTheory.two_pow_dvd_coloredBinaryPartition_sub_choose`,
  `PaperLib.NumberTheory.coloredBinaryPartition_even_zmod`,
  `PaperLib.NumberTheory.coloredBinaryPartition_even_modEq`: even-color binomial congruence modulo
  $2^{v_2(m) + 2}$ in divisibility, `ZMod`, and `Nat.ModEq` forms.
- `PaperLib.NumberTheory.factorization_two_coloredBinaryPartition_two_pow_sub_one`,
  `PaperLib.NumberTheory.factorization_two_coloredBinaryPartition_two_pow_sub_one_mem`,
  `PaperLib.NumberTheory.factorization_two_coloredBinaryPartition_two_pow_sub_one_eq_zero_iff`,
  `PaperLib.NumberTheory.factorization_two_coloredBinaryPartition_two_pow_sub_one_pos`: exact
  $2$-adic valuation of $b_{2^k - 1}(n)$ for all $k \ge 1$, range $\{0, 1, 2\}$, and vanishing
  threshold $n < 2^k$.
- `PaperLib.NumberTheory.isAutomatic_coloredBinaryPartition_zmod_two_pow`: $2$-automaticity of
  $b_m(n)$ modulo arbitrary powers of two $2^p$.

## References

- B. Reznick, *Some Binary Partition Functions*, in *Analytic Number Theory* (Progress in
  Mathematics **85**), Birkhäuser Boston, 1990, 451–477, `doi:10.1007/978-1-4612-3464-7_29`.
- J.-P. Allouche and J. Shallit, *Automatic Sequences: Theory, Applications, Generalizations*,
  Cambridge University Press, 2003, `doi:10.1017/cbo9780511546563`.
-/

public section

open PowerSeries (X)

namespace PaperLib.NumberTheory

open _root_.Nat TauCeti PaperLib.Computability PaperLib.Nat

/-! ### Binomial 2-adic valuation, doubling congruence, and `B_{2^k - 1}` modulo 2 -/

private lemma factorization_two_two_pow (k : ℕ) : (2 ^ k).factorization 2 = k := by
  rw [Nat.factorization_pow, Finsupp.smul_apply, Nat.prime_two.factorization_self,
    smul_eq_mul, mul_one]

private lemma popcount_two_pow_mul_sub_one {a u : ℕ} (hu : Odd u) :
    (2 ^ a * u - 1).popcount + 1 = u.popcount + a := by
  induction a with
  | zero =>
    obtain ⟨v, rfl⟩ := hu
    rw [pow_zero, one_mul, show 2 * v + 1 - 1 = 2 * v by omega,
      popcount_two_mul, popcount_two_mul_add_one, add_zero]
  | succ a ih =>
    have hpos : 1 ≤ 2 ^ a * u := Nat.mul_pos (pow_pos two_pos a) (Odd.pos hu)
    rw [pow_succ', mul_assoc, show 2 * (2 ^ a * u) - 1 = 2 * (2 ^ a * u - 1) + 1 by omega,
      popcount_two_mul_add_one, ih]
    omega

/-- For `1 ≤ n ≤ 2 ^ k`, the $2$-adic valuation of `(2 ^ k).choose n` is `k - n.factorization 2`.
-/
theorem factorization_two_two_pow_choose {k n : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2 ^ k) :
    ((2 ^ k).choose n).factorization 2 = k - n.factorization 2 := by
  rcases eq_or_lt_of_le hn2 with rfl | hlt
  · rw [Nat.choose_self, Nat.factorization_one, Finsupp.zero_apply, factorization_two_two_pow,
      Nat.sub_self]
  · set a := n.factorization 2
    set u := n / 2 ^ a
    have hn0 : n ≠ 0 := by omega
    have hdvd : 2 ^ a ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr le_rfl
    have hmul : 2 ^ a * u = n := Nat.mul_div_cancel' hdvd
    have hndvd : ¬ 2 ∣ u := fun ⟨v, hv⟩ ↦ by
      have hdvd' : 2 ^ (a + 1) ∣ n := ⟨v, by rw [← hmul, hv, pow_succ']; ring⟩
      have hle := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp hdvd'
      omega
    have hu : Odd u := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hndvd)
    have hpop_sub := popcount_two_pow_mul_sub_one (a := a) hu
    rw [hmul, ← popcount_two_pow_mul a u, hmul] at hpop_sub
    have hcomp := popcount_two_pow_sub_one_sub (n := n - 1) (k := k) (by omega)
    have hkummer := popcount_add_add_factorization_choose_two n (2 ^ k - n)
    rw [Nat.add_sub_of_le hlt.le, popcount_two_pow] at hkummer
    rw [show 2 ^ k - 1 - (n - 1) = 2 ^ k - n by omega] at hcomp
    omega

private lemma two_pow_factorization_add_dvd_choose_mul_two_pow {r j e t : ℕ} (hr : 1 ≤ r)
    (hj : 1 ≤ j) (hje : j.factorization 2 + t ≤ e) :
    2 ^ (r.factorization 2 + t) ∣ r.choose j * 2 ^ e := by
  by_cases hcz : r.choose j = 0
  · simp [hcz]
  · have hpos : 0 < r.choose j * 2 ^ e := Nat.mul_pos (Nat.pos_of_ne_zero hcz) (pow_pos two_pos e)
    have habs : r * (r - 1).choose (j - 1) = r.choose j * j := by
      simpa [Nat.sub_add_cancel hr, Nat.sub_add_cancel hj] using
        Nat.add_one_mul_choose_eq (r - 1) (j - 1)
    have hne1 : (r - 1).choose (j - 1) ≠ 0 := fun h0 ↦ by
      rw [h0, mul_zero] at habs
      exact Nat.mul_ne_zero hcz (by omega) habs.symm
    have hfac := congrArg (fun x ↦ x.factorization 2) habs
    rw [Nat.factorization_mul (by omega) hne1, Nat.factorization_mul hcz (by omega),
      Finsupp.add_apply, Finsupp.add_apply] at hfac
    have hle : r.factorization 2 + t ≤ (r.choose j * 2 ^ e).factorization 2 := by
      rw [Nat.factorization_mul hcz (pow_ne_zero e two_ne_zero), Finsupp.add_apply,
        factorization_two_two_pow]
      omega
    exact (Nat.prime_two.pow_dvd_iff_le_factorization hpos.ne').mpr hle

private lemma factorization_two_lt_self {j : ℕ} (hj : 1 ≤ j) : j.factorization 2 < j :=
  Nat.lt_two_pow_self.trans_le
    (Nat.le_of_dvd hj ((Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl))

private lemma coeff_one_add_X_sq_pow_mul_X_pow (r t k : ℕ) :
    ((1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ r * Polynomial.X ^ t).coeff k =
      if t ≤ k ∧ (k - t) % 2 = 0 then (r.choose ((k - t) / 2) : ℤ) else 0 := by
  have hexp : (1 + Polynomial.X ^ 2 : Polynomial ℤ) ^ r =
      ∑ i ∈ Finset.range (r + 1), Polynomial.C (r.choose i : ℤ) * Polynomial.X ^ (2 * i) := by
    rw [add_comm 1 (Polynomial.X ^ 2), add_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [one_pow, mul_one, ← pow_mul]
    simp [mul_comm]
  rw [hexp, Finset.sum_mul, Polynomial.finsetSum_coeff]
  simp_rw [mul_assoc, ← pow_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
  split_ifs with h
  · rcases h with ⟨htk, hmod⟩
    set q := (k - t) / 2
    have hqt : 2 * q + t = k := by omega
    by_cases hqr : q < r + 1
    · rw [Finset.sum_eq_single q]
      · simp [hqt]
      · intro i _ hi
        rw [ite_eq_right (by omega), mul_zero]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hqr))
    · simp only [Nat.choose_eq_zero_of_lt (by omega : r < q)]
      exact Finset.sum_eq_zero fun i hi ↦ by
        have := Finset.mem_range.mp hi
        rw [ite_eq_right (by omega), mul_zero]
  · exact Finset.sum_eq_zero fun i _ ↦ by rw [ite_eq_right (by omega), mul_zero]

/-- Doubling congruence for binomial coefficients:
`(2 * m).choose (2 * n) ≡ m.choose n [MOD 2 ^ (m.factorization 2 + 1)]`. -/
theorem two_mul_choose_two_mul_modEq (m n : ℕ) :
    (2 * m).choose (2 * n) ≡ m.choose n [MOD 2 ^ (m.factorization 2 + 1)] := by
  cases m with
  | zero =>
    cases n with
    | zero => simp [Nat.ModEq]
    | succ k => simp [Nat.ModEq, Nat.choose_eq_zero_of_lt (by omega : 0 < 2 * (k + 1))]
  | succ m' =>
    set m := m' + 1
    have hpoly : (Polynomial.X + 1 : Polynomial ℤ) ^ (2 * m) =
        (2 * Polynomial.X + (1 + Polynomial.X ^ 2) : Polynomial ℤ) ^ m := by
      rw [pow_mul]; congr 1; ring
    have hcoeff := congrArg (fun P : Polynomial ℤ ↦ P.coeff (2 * n)) hpoly
    rw [Polynomial.coeff_X_add_one_pow, add_pow, Polynomial.finsetSum_coeff,
      Finset.sum_range_succ'] at hcoeff
    have h0 : ((2 * Polynomial.X : Polynomial ℤ) ^ 0 * (1 + Polynomial.X ^ 2) ^ m *
        ((m.choose 0 : ℕ) : Polynomial ℤ)).coeff (2 * n) = (m.choose n : ℤ) := by
      simpa using coeff_one_add_X_sq_pow_mul_X_pow m 0 (2 * n)
    have hdvd : (2 ^ (m.factorization 2 + 1) : ℤ) ∣
        ∑ k ∈ Finset.range m, ((2 * Polynomial.X : Polynomial ℤ) ^ (k + 1) *
          (1 + Polynomial.X ^ 2) ^ (m - (k + 1)) *
          ((m.choose (k + 1) : ℕ) : Polynomial ℤ)).coeff (2 * n) := by
      refine Finset.dvd_sum fun k _ ↦ ?_
      rcases Nat.even_or_odd' (k + 1) with ⟨t, ht | ht⟩
      · have hint : (2 ^ (m.factorization 2 + 1) : ℤ) ∣ (m.choose (2 * t) * 2 ^ (2 * t) : ℕ) :=
          Int.natCast_dvd_natCast.mpr (two_pow_factorization_add_dvd_choose_mul_two_pow (r := m)
            (j := 2 * t) (e := 2 * t) (t := 1) (Nat.succ_pos m') (by omega)
            (factorization_two_lt_self (by omega)))
        have hC : ∀ a : ℕ, Polynomial.C (a : ℤ) = (a : Polynomial ℤ) := fun a ↦ by simp
        have hterm : ((2 * Polynomial.X : Polynomial ℤ) ^ (k + 1) *
            (1 + Polynomial.X ^ 2) ^ (m - (k + 1)) *
            ((m.choose (k + 1) : ℕ) : Polynomial ℤ)) =
            Polynomial.C ((m.choose (2 * t) * 2 ^ (2 * t) : ℕ) : ℤ) *
              ((1 + Polynomial.X ^ 2) ^ (m - (k + 1)) * Polynomial.X ^ (2 * t)) := by
          rw [ht, mul_pow, Nat.cast_mul, Nat.cast_pow, Polynomial.C.map_mul, Polynomial.C.map_pow,
            hC, hC]
          push_cast
          ring
        rw [hterm, Polynomial.coeff_C_mul]
        exact dvd_mul_of_dvd_left hint _
      · have hC : ∀ a : ℕ, Polynomial.C (a : ℤ) = (a : Polynomial ℤ) := fun a ↦ by simp
        have hterm : ((2 * Polynomial.X : Polynomial ℤ) ^ (k + 1) *
            (1 + Polynomial.X ^ 2) ^ (m - (k + 1)) *
            ((m.choose (k + 1) : ℕ) : Polynomial ℤ)) =
            Polynomial.C ((2 ^ (2 * t + 1) * m.choose (2 * t + 1) : ℕ) : ℤ) *
              ((1 + Polynomial.X ^ 2) ^ (m - (k + 1)) * Polynomial.X ^ (2 * t + 1)) := by
          rw [ht, mul_pow, Nat.cast_mul, Nat.cast_pow, Polynomial.C.map_mul, Polynomial.C.map_pow,
            hC, hC]
          push_cast
          ring
        rw [hterm, Polynomial.coeff_C_mul, coeff_one_add_X_sq_pow_mul_X_pow,
          ite_eq_right (by omega), mul_zero]
        exact dvd_zero _
    rw [Nat.sub_zero, h0, add_comm] at hcoeff
    have hsub : ((2 * m).choose (2 * n) : ℤ) - (m.choose n : ℤ) =
        ∑ k ∈ Finset.range m, ((2 * Polynomial.X : Polynomial ℤ) ^ (k + 1) *
          (1 + Polynomial.X ^ 2) ^ (m - (k + 1)) *
          ((m.choose (k + 1) : ℕ) : Polynomial ℤ)).coeff (2 * n) := by
      omega
    rw [← hsub] at hdvd
    exact Int.natCast_modEq_iff.mp (Int.modEq_iff_dvd.mpr hdvd).symm

private lemma zmod_powerSeries_ofNat_eq_zero (m : ℕ) [m.AtLeastTwo] :
    (ofNat(m) : PowerSeries (ZMod m)) = 0 := by
  rw [← map_ofNat (PowerSeries.C : ZMod m →+* PowerSeries (ZMod m)), ← Nat.cast_ofNat,
    ZMod.natCast_self, map_zero]

private lemma one_add_X_pow_two_pow_zmod2 (k : ℕ) :
    (1 + X : PowerSeries (ZMod 2)) ^ (2 ^ k) = 1 + X ^ (2 ^ k) := by
  have hz2 : (2 : PowerSeries (ZMod 2)) = 0 := zmod_powerSeries_ofNat_eq_zero 2
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, ih, add_sq, one_pow, mul_one, ← pow_mul, ← pow_succ,
      show 2 * (X : PowerSeries (ZMod 2)) ^ (2 ^ k) =
        (2 : PowerSeries (ZMod 2)) * X ^ (2 ^ k) by ring,
      hz2, zero_mul, add_zero]

/-- Modulo-$2$ polynomial reduction of the generating series of `(2 ^ k - 1)`-colored binary
partitions: over `ZMod 2`, `coloredBinaryPartitionSeries (ZMod 2) (2 ^ k - 1)` equals the
truncated geometric polynomial `∑ j ∈ Finset.range (2 ^ k), X ^ j`. -/
theorem coloredBinaryPartitionSeries_two_pow_sub_one_zmod2 (k : ℕ) :
    coloredBinaryPartitionSeries (ZMod 2) (2 ^ k - 1) =
      ∑ j ∈ Finset.range (2 ^ k), (X : PowerSeries (ZMod 2)) ^ j := by
  have hm1 : (-1 : PowerSeries (ZMod 2)) = 1 := by
    rw [← map_one (PowerSeries.C : ZMod 2 →+* PowerSeries (ZMod 2)), ← map_neg]
    congr 1
  have h1X : (1 - X : PowerSeries (ZMod 2)) = 1 + X := by
    rw [sub_eq_add_neg, neg_eq_neg_one_mul, hm1, one_mul]
  have hgeom : (1 - X : PowerSeries (ZMod 2)) * ∑ j ∈ Finset.range (2 ^ k), X ^ j =
      1 - X ^ (2 ^ k) := by
    calc (1 - X : PowerSeries (ZMod 2)) * ∑ j ∈ Finset.range (2 ^ k), X ^ j
        = -((∑ j ∈ Finset.range (2 ^ k), X ^ j) * (X - 1)) := by ring
      _ = -(X ^ (2 ^ k) - 1) := by rw [geom_sum_mul]
      _ = 1 - X ^ (2 ^ k) := by ring
  have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hprod : (1 - X : PowerSeries (ZMod 2)) *
      coloredBinaryPartitionSeries (ZMod 2) (2 ^ k - 1) =
      (1 - X : PowerSeries (ZMod 2)) * ∑ j ∈ Finset.range (2 ^ k), X ^ j := by
    rw [coloredBinaryPartitionSeries_eq_pow, binaryPartitionSeries_eq_one_add_X_of_charP]
    calc (1 - X : PowerSeries (ZMod 2)) * (1 + X) ^ (2 ^ k - 1)
        = (1 + X) ^ 1 * (1 + X) ^ (2 ^ k - 1) := by rw [h1X, pow_one]
      _ = (1 + X) ^ (2 ^ k) := by rw [← pow_add, Nat.add_sub_of_le hpos]
      _ = 1 + X ^ (2 ^ k) := one_add_X_pow_two_pow_zmod2 k
      _ = 1 - X ^ (2 ^ k) := by rw [sub_eq_add_neg, neg_eq_neg_one_mul, hm1, one_mul]
      _ = (1 - X) * ∑ j ∈ Finset.range (2 ^ k), X ^ j := hgeom.symm
  exact (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp)).mul_right_inj.mp hprod

/-! ### Even-color binomial congruence modulo `2 ^ (m.factorization 2 + 2)` -/

private lemma binaryPartitionSeries_sq_int_decomp :
    ∃ R : PowerSeries ℤ,
      binaryPartitionSeries ℤ ^ 2 = (1 + X) ^ 2 + 4 * X ^ 2 + 8 * R := by
  have h8 : PowerSeries.map (Int.castRingHom (ZMod 8)) (binaryPartitionSeries ℤ ^ 2) =
      PowerSeries.map (Int.castRingHom (ZMod 8)) ((1 + X) ^ 2 + 4 * X ^ 2) := by
    simp only [map_pow, map_add, map_mul, map_one, map_ofNat, PowerSeries.map_X,
      map_binaryPartitionSeries, binaryPartitionSeries_sq_zmod8]
    ring
  have hdvd : ∀ k : ℕ,
      (8 : ℤ) ∣ (binaryPartitionSeries ℤ ^ 2 - ((1 + X) ^ 2 + 4 * X ^ 2)).coeff k :=
    fun k ↦ by
      have hk := congrArg (PowerSeries.coeff k) h8
      rw [PowerSeries.coeff_map, PowerSeries.coeff_map] at hk
      change ((binaryPartitionSeries ℤ ^ 2).coeff k : ZMod 8) =
        (((1 + X : PowerSeries ℤ) ^ 2 + 4 * X ^ 2).coeff k : ZMod 8) at hk
      rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
        map_sub, Int.cast_sub, hk, sub_self]
  refine ⟨PowerSeries.mk fun k ↦
      (binaryPartitionSeries ℤ ^ 2 - ((1 + X) ^ 2 + 4 * X ^ 2)).coeff k / 8, ?_⟩
  ext k
  have hmul := Int.mul_ediv_cancel' (hdvd k)
  have h8k : ((8 : PowerSeries ℤ) * PowerSeries.mk fun j ↦
      (binaryPartitionSeries ℤ ^ 2 - ((1 + X) ^ 2 + 4 * X ^ 2)).coeff j / 8).coeff k =
      8 * ((binaryPartitionSeries ℤ ^ 2 - ((1 + X) ^ 2 + 4 * X ^ 2)).coeff k / 8) := by
    rw [show (8 : PowerSeries ℤ) * _ = (8 : ℕ) • _ by rw [nsmul_eq_mul]; rfl, map_nsmul,
      PowerSeries.coeff_mk, nsmul_eq_mul]
    rfl
  rw [map_sub] at hmul h8k
  rw [map_add, h8k, hmul]
  ring

private lemma coeff_one_add_X_pow_int (t n : ℕ) :
    ((1 + X : PowerSeries ℤ) ^ t).coeff n = (t.choose n : ℤ) := by
  rw [← Polynomial.coe_one, ← Polynomial.coe_X, ← Polynomial.coe_add, ← Polynomial.coe_pow,
    Polynomial.coeff_coe, add_comm 1 Polynomial.X, Polynomial.coeff_X_add_one_pow]

/-- Even-color binomial divisibility congruence: for every positive even integer `m` and every
`n : ℕ`, `2 ^ (m.factorization 2 + 2)` divides
`coloredBinaryPartition m n - (m.choose n + 2 ^ (m.factorization 2 + 1) *`
`(if 2 ≤ n then (m - 2).choose (n - 2) else 0))` in `ℤ`. -/
theorem two_pow_dvd_coloredBinaryPartition_sub_choose {m : ℕ} (hm_pos : 0 < m)
    (hm_even : Even m) (n : ℕ) :
    (2 ^ (m.factorization 2 + 2) : ℤ) ∣
      (coloredBinaryPartition m n : ℤ) -
        ((Nat.choose m n : ℤ) +
          (2 ^ (m.factorization 2 + 1) : ℤ) *
            if 2 ≤ n then (Nat.choose (m - 2) (n - 2) : ℤ) else 0) := by
  obtain ⟨r, rfl⟩ := hm_even
  have hr : 1 ≤ r := by omega
  have hr2 : r + r = 2 * r := by ring
  rw [hr2]
  have hfacm : (2 * r).factorization 2 = r.factorization 2 + 1 := by
    rw [Nat.factorization_mul two_ne_zero (by omega), Finsupp.add_apply,
      Nat.prime_two.factorization_self, add_comm]
  set s := r.factorization 2
  rw [show (2 * r).factorization 2 + 2 = s + 3 by omega,
    show (2 * r).factorization 2 + 1 = s + 2 by omega]
  obtain ⟨R, hsq⟩ := binaryPartitionSeries_sq_int_decomp
  set A : PowerSeries ℤ := (1 + X) ^ 2 + 4 * X ^ 2
  have hB : coloredBinaryPartitionSeries ℤ (2 * r) = (A + 8 * R) ^ r := by
    rw [coloredBinaryPartitionSeries_eq_pow, pow_mul, hsq]
  have hstep1 : (2 ^ (s + 3) : ℤ) ∣ ((A + 8 * R) ^ r - A ^ r).coeff n := by
    rw [add_comm A (8 * R), add_pow, Finset.sum_range_succ', Nat.sub_zero, pow_zero, one_mul,
      Nat.choose_zero_right, Nat.cast_one, mul_one, add_sub_cancel_right, map_sum]
    refine Finset.dvd_sum fun j _ ↦ ?_
    have hint : (2 ^ (s + 3) : ℤ) ∣ (r.choose (j + 1) * 2 ^ (3 * (j + 1)) : ℕ) :=
      Int.natCast_dvd_natCast.mpr (two_pow_factorization_add_dvd_choose_mul_two_pow hr (by omega)
        (by have := factorization_two_lt_self (j := j + 1) (by omega); omega))
    have hrew : (8 * R) ^ (j + 1) * A ^ (r - (j + 1)) * ↑(r.choose (j + 1)) =
        ((r.choose (j + 1) * 2 ^ (3 * (j + 1)) : ℕ) : ℤ) • (R ^ (j + 1) * A ^ (r - (j + 1))) := by
      have h8 : (8 : PowerSeries ℤ) = 2 ^ 3 := by norm_num
      rw [h8, mul_pow, ← pow_mul, zsmul_eq_mul]
      push_cast
      ring
    rw [hrew, map_zsmul, zsmul_eq_mul]
    exact dvd_mul_of_dvd_left hint _
  have hAr_exp : A ^ r = (1 + X : PowerSeries ℤ) ^ (2 * r) +
      4 * (r : PowerSeries ℤ) * (1 + X) ^ (2 * r - 2) * X ^ 2 +
      ∑ j ∈ Finset.range (r - 1),
        (4 * (X : PowerSeries ℤ) ^ 2) ^ (j + 2) * ((1 + X : PowerSeries ℤ) ^ 2) ^ (r - (j + 2)) *
          (r.choose (j + 2) : PowerSeries ℤ) := by
    have hsplit : ∀ f : ℕ → PowerSeries ℤ,
        ∑ j ∈ Finset.range (r + 1), f j = f 0 + f 1 + ∑ j ∈ Finset.range (r - 1), f (j + 2) :=
      fun f ↦ by
        conv_lhs => rw [Finset.sum_range_succ', ← Nat.sub_add_cancel hr, Finset.sum_range_succ']
        simp_rw [show ∀ x : ℕ, x + 1 + 1 = x + 2 from fun x ↦ by omega]
        ring
    dsimp [A]
    rw [add_comm ((1 + X) ^ 2) (4 * X ^ 2), add_pow, hsplit]
    simp only [Nat.sub_zero, pow_zero, one_mul, Nat.choose_zero_right, Nat.cast_one, mul_one,
      pow_one, Nat.choose_one_right]
    have h2r : ((1 + X : PowerSeries ℤ) ^ 2) ^ r = (1 + X) ^ (2 * r) := by rw [← pow_mul]
    have h2r2 : ((1 + X : PowerSeries ℤ) ^ 2) ^ (r - 1) = (1 + X) ^ (2 * r - 2) := by
      rw [← pow_mul, show 2 * (r - 1) = 2 * r - 2 by omega]
    rw [h2r, h2r2]; ring
  have hstep2 : (2 ^ (s + 3) : ℤ) ∣ (A ^ r).coeff n -
      ((Nat.choose (2 * r) n : ℤ) +
        (2 ^ (s + 2) : ℤ) * if 2 ≤ n then (Nat.choose (2 * r - 2) (n - 2) : ℤ) else 0) := by
    have htail : (2 ^ (s + 3) : ℤ) ∣
        ∑ j ∈ Finset.range (r - 1),
          ((4 * (X : PowerSeries ℤ) ^ 2) ^ (j + 2) *
            ((1 + X : PowerSeries ℤ) ^ 2) ^ (r - (j + 2)) *
            (r.choose (j + 2) : PowerSeries ℤ)).coeff n := by
      refine Finset.dvd_sum fun j _ ↦ ?_
      have hint : (2 ^ (s + 3) : ℤ) ∣ (r.choose (j + 2) * 2 ^ (2 * (j + 2)) : ℕ) :=
        Int.natCast_dvd_natCast.mpr (two_pow_factorization_add_dvd_choose_mul_two_pow hr (by omega)
          (by have := factorization_two_lt_self (j := j + 2) (by omega); omega))
      have hrew : (4 * (X : PowerSeries ℤ) ^ 2) ^ (j + 2) *
          ((1 + X : PowerSeries ℤ) ^ 2) ^ (r - (j + 2)) * (r.choose (j + 2) : PowerSeries ℤ) =
          ((r.choose (j + 2) * 2 ^ (2 * (j + 2)) : ℕ) : ℤ) •
            ((X ^ 2) ^ (j + 2) * ((1 + X) ^ 2) ^ (r - (j + 2))) := by
        have h4 : (4 : PowerSeries ℤ) = 2 ^ 2 := by norm_num
        rw [h4, mul_pow, ← pow_mul, zsmul_eq_mul]
        push_cast
        ring
      rw [hrew, map_zsmul, zsmul_eq_mul]
      exact dvd_mul_of_dvd_left hint _
    have hterm0 : ((1 + X : PowerSeries ℤ) ^ (2 * r)).coeff n = (Nat.choose (2 * r) n : ℤ) :=
      coeff_one_add_X_pow_int (2 * r) n
    have hterm1 : (4 * (r : PowerSeries ℤ) * (1 + X) ^ (2 * r - 2) * X ^ 2).coeff n =
        (4 * r : ℤ) * if 2 ≤ n then (Nat.choose (2 * r - 2) (n - 2) : ℤ) else 0 := by
      rw [show 4 * (r : PowerSeries ℤ) * (1 + X) ^ (2 * r - 2) * X ^ 2 =
          (4 * r : ℤ) • (X ^ 2 * (1 + X) ^ (2 * r - 2)) by
          rw [zsmul_eq_mul, Int.cast_mul, Int.cast_ofNat, Int.cast_natCast]; ring,
        map_zsmul, zsmul_eq_mul, PowerSeries.coeff_X_pow_mul']
      simp [coeff_one_add_X_pow_int]
    have hdvd_r : (2 ^ (s + 3) : ℤ) ∣ (4 * r : ℤ) - (2 ^ (s + 2) : ℤ) := by
      have hdvd_s : 2 ^ s ∣ r := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mpr le_rfl
      set u := r / 2 ^ s
      have hmul : 2 ^ s * u = r := Nat.mul_div_cancel' hdvd_s
      have hndvd : ¬ 2 ∣ u := fun ⟨v, hv⟩ ↦ by
        have hdvd' : 2 ^ (s + 1) ∣ r := ⟨v, by rw [← hmul, hv, pow_succ']; ring⟩
        have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (by omega)).mp hdvd'
        omega
      obtain ⟨v, hv⟩ := Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp hndvd)
      have heq : (4 * r : ℤ) - (2 ^ (s + 2) : ℤ) = (2 ^ (s + 3) : ℤ) * (v : ℤ) := by
        have hnat : 4 * r = 2 ^ (s + 2) + 2 ^ (s + 3) * v := by
          rw [← hmul, hv, pow_succ, pow_succ']; ring
        have hnatZ := congrArg (Nat.cast : ℕ → ℤ) hnat
        push_cast at hnatZ
        omega
      rw [heq]; exact dvd_mul_right _ _
    have hdiff : (A ^ r).coeff n - ((Nat.choose (2 * r) n : ℤ) +
        (2 ^ (s + 2) : ℤ) * if 2 ≤ n then (Nat.choose (2 * r - 2) (n - 2) : ℤ) else 0) =
        ((4 * r : ℤ) - (2 ^ (s + 2) : ℤ)) *
          (if 2 ≤ n then (Nat.choose (2 * r - 2) (n - 2) : ℤ) else 0) +
          ∑ j ∈ Finset.range (r - 1),
            ((4 * (X : PowerSeries ℤ) ^ 2) ^ (j + 2) *
              ((1 + X : PowerSeries ℤ) ^ 2) ^ (r - (j + 2)) *
              (r.choose (j + 2) : PowerSeries ℤ)).coeff n := by
      rw [hAr_exp, map_add, map_add, map_sum, hterm0, hterm1]; ring
    rw [hdiff]
    exact dvd_add (dvd_mul_of_dvd_left hdvd_r _) htail
  have hmain : (coloredBinaryPartition (2 * r) n : ℤ) -
      ((Nat.choose (2 * r) n : ℤ) +
        (2 ^ (s + 2) : ℤ) * if 2 ≤ n then (Nat.choose (2 * r - 2) (n - 2) : ℤ) else 0) =
      ((A + 8 * R) ^ r - A ^ r).coeff n +
        ((A ^ r).coeff n - ((Nat.choose (2 * r) n : ℤ) +
          (2 ^ (s + 2) : ℤ) * if 2 ≤ n then (Nat.choose (2 * r - 2) (n - 2) : ℤ) else 0)) := by
    rw [← coeff_coloredBinaryPartitionSeries ℤ (2 * r) n, hB, map_sub]; ring
  rw [hmain]
  exact dvd_add hstep1 hstep2

/-- Even-color binomial congruence in `ZMod (2 ^ (m.factorization 2 + 2))`. -/
theorem coloredBinaryPartition_even_zmod {m : ℕ} (hm_pos : 0 < m) (hm_even : Even m) (n : ℕ) :
    (coloredBinaryPartition m n : ZMod (2 ^ (m.factorization 2 + 2))) =
      (Nat.choose m n : ZMod (2 ^ (m.factorization 2 + 2))) +
        (2 ^ (m.factorization 2 + 1) : ℕ) *
          if 2 ≤ n then (Nat.choose (m - 2) (n - 2) : ZMod (2 ^ (m.factorization 2 + 2)))
          else 0 := by
  have hdvd := two_pow_dvd_coloredBinaryPartition_sub_choose hm_pos hm_even n
  change ((2 ^ (m.factorization 2 + 2) : ℕ) : ℤ) ∣ _ at hdvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdvd
  push_cast at hdvd
  rw [sub_eq_zero] at hdvd
  simpa using hdvd

/-- Even-color binomial congruence in `Nat.ModEq` form modulo `2 ^ (m.factorization 2 + 2)`. -/
theorem coloredBinaryPartition_even_modEq {m : ℕ} (hm_pos : 0 < m) (hm_even : Even m) (n : ℕ) :
    coloredBinaryPartition m n ≡
      Nat.choose m n +
        2 ^ (m.factorization 2 + 1) * (if 2 ≤ n then Nat.choose (m - 2) (n - 2) else 0)
      [MOD 2 ^ (m.factorization 2 + 2)] := by
  rw [← Int.natCast_modEq_iff]
  simpa [apply_ite (Nat.cast : ℕ → ℤ)] using
    (Int.modEq_iff_dvd.mpr (two_pow_dvd_coloredBinaryPartition_sub_choose hm_pos hm_even n)).symm

/-! ### Exact 2-adic valuation of `coloredBinaryPartition (2 ^ k - 1) n` -/

private lemma factorization_two_eq_of_two_pow_dvd {a k : ℕ} (ha : a ≠ 0) (hdvd : 2 ^ k ∣ a)
    (hndvd : ¬ 2 ^ (k + 1) ∣ a) : a.factorization 2 = k := by
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization ha).mp hdvd
  have hlt := mt (Nat.prime_two.pow_dvd_iff_le_factorization ha).mpr hndvd
  omega

private lemma factorization_two_eq_one_of_zmod4 {a : ℕ} (ha : a ≠ 0) (h : (a : ZMod 4) = 2) :
    a.factorization 2 = 1 := by
  have hm := congrArg ZMod.val h
  have hv : (2 : ZMod 4).val = 2 := by decide
  rw [ZMod.val_natCast, hv] at hm
  exact factorization_two_eq_of_two_pow_dvd ha (by omega) (by omega)

private lemma factorization_two_eq_one_of_zmod8 {a : ℕ} (ha : a ≠ 0)
    (h : (a : ZMod 8) = 2 ∨ (a : ZMod 8) = 6) : a.factorization 2 = 1 := by
  have h4 : a % 4 = 2 := by
    rw [← Nat.mod_mod_of_dvd a (by decide : 4 ∣ 8)]
    rcases h with h | h <;> have hm := congrArg ZMod.val h <;> rw [ZMod.val_natCast] at hm
    · have hv : (2 : ZMod 8).val = 2 := by decide
      rw [hv] at hm; omega
    · have hv : (6 : ZMod 8).val = 6 := by decide
      rw [hv] at hm; omega
  exact factorization_two_eq_of_two_pow_dvd ha (by omega) (by omega)

private lemma factorization_two_eq_two_of_zmod8 {a : ℕ} (ha : a ≠ 0) (h : (a : ZMod 8) = 4) :
    a.factorization 2 = 2 := by
  have hm := congrArg ZMod.val h
  have hv : (4 : ZMod 8).val = 4 := by decide
  rw [ZMod.val_natCast, hv] at hm
  exact factorization_two_eq_of_two_pow_dvd ha (by omega) (by omega)

private lemma factorization_two_eq_of_zmod8_odd_mul {a b c : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hble : b.factorization 2 ≤ 2) (hc : c = 1 ∨ c = 3) (h : (a : ZMod 8) = c * (b : ZMod 8)) :
    a.factorization 2 = b.factorization 2 := by
  have hc0 : c ≠ 0 := by omega
  have hcb_fac : (c * b).factorization 2 = b.factorization 2 := by
    rw [Nat.factorization_mul hc0 hb, Finsupp.add_apply,
      Nat.factorization_eq_zero_of_not_dvd (by omega), zero_add]
  have hmod : a % 8 = (c * b) % 8 := by
    simpa [ZMod.val_natCast, ← Nat.cast_mul] using congrArg ZMod.val h
  have hdvd_iff : ∀ t ≤ 3, (2 ^ t ∣ a ↔ 2 ^ t ∣ c * b) := fun t ht ↦ by
    have hpow : 2 ^ t ∣ 8 := by rw [show (8 : ℕ) = 2 ^ 3 by rfl]; exact pow_dvd_pow 2 ht
    rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
      ← Nat.mod_mod_of_dvd a hpow, hmod, Nat.mod_mod_of_dvd (c * b) hpow]
  set k := b.factorization 2
  have hdvd_b : 2 ^ k ∣ c * b :=
    (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hc0 hb)).mpr (by rw [hcb_fac])
  have hndvd_b : ¬ 2 ^ (k + 1) ∣ c * b := by
    rw [Nat.prime_two.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hc0 hb), hcb_fac]; omega
  exact factorization_two_eq_of_two_pow_dvd ha ((hdvd_iff k (by omega)).mpr hdvd_b)
    (mt (hdvd_iff (k + 1) (by omega)).mp hndvd_b)

private lemma natCast_mul_map_eq_of_map_eq (d k : ℕ) {P Q : PowerSeries ℤ}
    (h : PowerSeries.map (Int.castRingHom (ZMod d)) P =
      PowerSeries.map (Int.castRingHom (ZMod d)) Q) :
    (k : PowerSeries (ZMod (k * d))) * PowerSeries.map (Int.castRingHom (ZMod (k * d))) P =
      (k : PowerSeries (ZMod (k * d))) * PowerSeries.map (Int.castRingHom (ZMod (k * d))) Q := by
  ext n
  have hn := congrArg (PowerSeries.coeff n) h
  simp only [PowerSeries.coeff_map, Int.coe_castRingHom] at hn
  have hdvd : (d : ℤ) ∣ P.coeff n - Q.coeff n := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, hn, sub_self]
  have hdvd' : ((k * d : ℕ) : ℤ) ∣ (k : ℤ) * P.coeff n - (k : ℤ) * Q.coeff n := by
    rw [Nat.cast_mul, ← mul_sub]; exact mul_dvd_mul_left (k : ℤ) hdvd
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, Int.cast_mul, Int.cast_mul,
    Int.cast_natCast, sub_eq_zero] at hdvd'
  have hcast : ∀ R : PowerSeries ℤ,
      ((k : PowerSeries (ZMod (k * d))) *
        PowerSeries.map (Int.castRingHom (ZMod (k * d))) R).coeff n =
        (k : ZMod (k * d)) * (R.coeff n : ZMod (k * d)) := fun R ↦ by
    rw [← nsmul_eq_mul, map_nsmul, PowerSeries.coeff_map, Int.coe_castRingHom, nsmul_eq_mul]
  rw [hcast P, hcast Q]; exact hdvd'

private noncomputable def listToPoly {R : Type*} [Semiring R] : List R → Polynomial R
  | [] => 0
  | a :: l => Polynomial.C a + Polynomial.X * listToPoly l

private lemma coeff_listToPoly {R : Type*} [Semiring R] (l : List R) (n : ℕ) :
    (listToPoly l).coeff n = l.getD n 0 := by
  induction l generalizing n with
  | nil => simp [listToPoly]
  | cons a l ih => cases n with | zero => simp [listToPoly] | succ n => simp [listToPoly, ih]

private def polyListAdd {R : Type*} [Add R] : List R → List R → List R
  | [], l => l
  | l, [] => l
  | a :: l₁, b :: l₂ => (a + b) :: polyListAdd l₁ l₂

private lemma listToPoly_polyListAdd {R : Type*} [CommSemiring R] (l₁ l₂ : List R) :
    listToPoly (polyListAdd l₁ l₂) = listToPoly l₁ + listToPoly l₂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [polyListAdd, listToPoly]
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp [polyListAdd, listToPoly]
    | cons b l₂ =>
      rw [polyListAdd, listToPoly, listToPoly, listToPoly, Polynomial.C.map_add, ih]
      ring

private lemma listToPoly_map {R : Type*} [CommSemiring R] (a : R) (l : List R) :
    listToPoly (l.map (a * ·)) = Polynomial.C a * listToPoly l := by
  induction l with
  | nil => simp [listToPoly]
  | cons b l ih => rw [List.map_cons, listToPoly, listToPoly, Polynomial.C.map_mul, ih]; ring

private def polyListMul {R : Type*} [Semiring R] : List R → List R → List R
  | [], _ => []
  | a :: l₁, l₂ => polyListAdd (l₂.map (a * ·)) (0 :: polyListMul l₁ l₂)

private lemma listToPoly_polyListMul {R : Type*} [CommSemiring R] (l₁ l₂ : List R) :
    listToPoly (polyListMul l₁ l₂) = listToPoly l₁ * listToPoly l₂ := by
  induction l₁ with
  | nil => simp [polyListMul, listToPoly]
  | cons a l₁ ih =>
    rw [polyListMul, listToPoly_polyListAdd, listToPoly_map, listToPoly, listToPoly,
      Polynomial.C.map_zero, zero_add, ih]
    ring

private def polyListPow {R : Type*} [Semiring R] (p : List R) : ℕ → List R
  | 0 => [1]
  | k + 1 => polyListMul (polyListPow p k) p

private lemma listToPoly_polyListPow {R : Type*} [CommSemiring R] (p : List R) (k : ℕ) :
    listToPoly (polyListPow p k) = listToPoly p ^ k := by
  induction k with
  | zero => simp [polyListPow, listToPoly]
  | succ k ih => simp only [polyListPow, listToPoly_polyListMul, ih, pow_succ]

private def cartierTwoListAux {R : Type*} : List R → List R
  | [] => []
  | [a] => [a]
  | a :: _ :: l => a :: cartierTwoListAux l

private def cartierTwoList {R : Type*} (c : ℕ) (l : List R) : List R :=
  cartierTwoListAux (l.drop c)

private lemma getD_cartierTwoListAux {R : Type*} [Zero R] (l : List R) (n : ℕ) :
    (cartierTwoListAux l).getD n 0 = l.getD (2 * n) 0 := by
  induction n generalizing l with
  | zero => rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩ <;> simp [cartierTwoListAux]
  | succ n ih =>
    rcases l with _ | ⟨a, _ | ⟨b, l⟩⟩
    · simp [cartierTwoListAux]
    · simp [cartierTwoListAux]
    · simpa [cartierTwoListAux, Nat.mul_add] using ih l

private lemma getD_drop_zero {R : Type*} [Zero R] (c : ℕ) (l : List R) (n : ℕ) :
    (l.drop c).getD n 0 = l.getD (c + n) 0 := by
  induction c generalizing l with
  | zero => simp
  | succ c ih =>
    cases l with
    | nil => simp
    | cons a l => rw [List.drop_succ_cons, ih, show c + 1 + n = (c + n) + 1 by omega]; rfl

private lemma listToPoly_cartierTwoList {R : Type*} [Semiring R] (c : ℕ) (l : List R) :
    listToPoly (cartierTwoList c l) = PaperLib.Polynomial.cartierTwo c (listToPoly l) := by
  ext n
  rw [PaperLib.Polynomial.coeff_cartierTwo, coeff_listToPoly, coeff_listToPoly, cartierTwoList,
    getD_cartierTwoListAux, getD_drop_zero, Nat.add_comm c (2 * n)]

private def cartierList (R : Type*) [Semiring R] (m : ℕ) : ℕ → ℕ → List R
  | 0, _ => [1]
  | a + 1, b =>
    cartierTwoList (b / 2 ^ a)
      (polyListMul (polyListPow [1, 1] (m * (a + 1))) (cartierList R m a (b % 2 ^ a)))

private lemma map_coloredBinPartCartierPoly_eq (R : Type*) [CommRing R] (m a b : ℕ) :
    (coloredBinPartCartierPoly m a b).map (Int.castRingHom R) =
      listToPoly (cartierList R m a b) := by
  induction a generalizing b with
  | zero => simp [coloredBinPartCartierPoly_zero, cartierList, listToPoly]
  | succ a ih =>
    rw [coloredBinPartCartierPoly_succ, PaperLib.Polynomial.map_cartierTwo, Polynomial.map_mul,
      Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X, ih,
      cartierList, listToPoly_cartierTwoList, listToPoly_polyListMul, listToPoly_polyListPow]
    congr 3; simp [listToPoly]

private lemma listToPoly_eq_of_forall {R : Type*} [Semiring R] {l₁ l₂ : List R} {N : ℕ}
    (h₁ : l₁.length ≤ N) (h₂ : l₂.length ≤ N)
    (hc : ∀ k : Fin N, l₁.getD k.1 0 = l₂.getD k.1 0) :
    listToPoly l₁ = listToPoly l₂ := by
  ext n
  rw [coeff_listToPoly, coeff_listToPoly]
  by_cases hn : n < N
  · exact hc ⟨n, hn⟩
  · rw [List.getD_eq_default l₁ 0 (h₁.trans (Nat.not_lt.mp hn)),
      List.getD_eq_default l₂ 0 (h₂.trans (Nat.not_lt.mp hn))]

private lemma coloredBinPartCartierPoly_three_four_03 (i : ℕ) (hi : i < 4) :
    (coloredBinPartCartierPoly 3 4 i).map (Int.castRingHom (ZMod 8)) =
      (if i % 2 = 0 then 1 else 3) * (1 - Polynomial.X) ^ 5 *
        (1 + 2 * Polynomial.X + 5 * Polynomial.X ^ 2) *
        (coloredBinPartCartierPoly 1 3 0).map (Int.castRingHom (ZMod 8)) := by
  rw [map_coloredBinPartCartierPoly_eq, map_coloredBinPartCartierPoly_eq]
  let rhs03 : Fin 4 → List (ZMod 8) := fun j ↦
    if j.1 % 2 = 0 then [1, 3, 4, 4, 6, 2, 4, 4, 1, 3] else [3, 1, 4, 4, 2, 6, 4, 4, 3, 1]
  have hL : ∀ j : Fin 4, (cartierList (ZMod 8) 3 4 j.1).length ≤ 10 ∧ (rhs03 j).length ≤ 10 ∧
      ∀ k : Fin 10, (cartierList (ZMod 8) 3 4 j.1).getD k.1 0 = (rhs03 j).getD k.1 0 := by
    decide
  let rhsPolyList : Fin 4 → List (ZMod 8) := fun j ↦
    polyListMul (polyListMul (polyListMul [if j.1 % 2 = 0 then 1 else 3]
      (polyListPow [1, -1] 5)) [1, 2, 5]) (cartierList (ZMod 8) 1 3 0)
  have hR : ∀ j : Fin 4, (rhsPolyList j).length ≤ 10 ∧
      ∀ k : Fin 10, (rhsPolyList j).getD k.1 0 = (rhs03 j).getD k.1 0 := by
    decide
  obtain ⟨hl1, hl2, hlc⟩ := hL ⟨i, hi⟩
  obtain ⟨hr1, hrc⟩ := hR ⟨i, hi⟩
  have hEq1 := listToPoly_eq_of_forall hl1 hl2 hlc
  have hEq2 := listToPoly_eq_of_forall hr1 hl2 hrc
  have hpoly : listToPoly (rhsPolyList ⟨i, hi⟩) =
      (if i % 2 = 0 then 1 else 3) * (1 - Polynomial.X) ^ 5 *
        (1 + 2 * Polynomial.X + 5 * Polynomial.X ^ 2) *
        listToPoly (cartierList (ZMod 8) 1 3 0) := by
    dsimp [rhsPolyList]
    rw [listToPoly_polyListMul, listToPoly_polyListMul, listToPoly_polyListMul,
      listToPoly_polyListPow]
    have hc_eq : listToPoly [if i % 2 = 0 then (1 : ZMod 8) else 3] =
        if i % 2 = 0 then 1 else 3 := by
      have h3 : (3 : Polynomial (ZMod 8)) = 1 + 1 + 1 := by norm_num
      split_ifs
      · simp [listToPoly]
      · simp only [listToPoly, mul_zero, add_zero, h3]
        have : (3 : ZMod 8) = 1 + 1 + 1 := by decide
        rw [this, map_add, map_add, map_one]
    have h1mX : listToPoly [(1 : ZMod 8), -1] = 1 - Polynomial.X := by
      simp only [listToPoly, map_one, map_neg, mul_zero, add_zero]; ring
    have h125 : listToPoly [(1 : ZMod 8), 2, 5] = 1 + 2 * Polynomial.X + 5 * Polynomial.X ^ 2 := by
      have h2 : (2 : ZMod 8) = 1 + 1 := by decide
      have h5 : (5 : ZMod 8) = 1 + 1 + 1 + 1 + 1 := by decide
      simp only [listToPoly, map_one, h2, h5, map_add, mul_zero, add_zero]
      ring
    rw [hc_eq, h1mX, h125]
  rw [hEq1, ← hEq2, hpoly]

private lemma one_add_X_pow_eight_mul_B3_zmod2 :
    PowerSeries.map (Int.castRingHom (ZMod 2))
        ((1 + X ^ 8) * coloredBinaryPartitionSeries ℤ 3) =
      PowerSeries.map (Int.castRingHom (ZMod 2)) ((1 - X) ^ 12 * PowerSeries.mk 1) := by
  rw [map_mul, map_add, map_one, map_pow, PowerSeries.map_X, map_coloredBinaryPartitionSeries,
    coloredBinaryPartitionSeries_eq_pow, binaryPartitionSeries_eq_one_add_X_of_charP,
    map_mul, map_pow, map_sub, map_one, PowerSeries.map_X]
  have hmk : PowerSeries.map (Int.castRingHom (ZMod 2)) (PowerSeries.mk 1) =
      (PowerSeries.mk 1 : PowerSeries (ZMod 2)) := by ext n; simp
  have hm1 : (-1 : PowerSeries (ZMod 2)) = 1 := by
    ext n; cases n <;> simp [show (-1 : ZMod 2) = 1 by decide]
  have h1X : (1 - X : PowerSeries (ZMod 2)) = 1 + X := by
    rw [sub_eq_add_neg, neg_eq_neg_one_mul, hm1, one_mul]
  have h8 : (1 + X ^ 8 : PowerSeries (ZMod 2)) = (1 + X) ^ 8 := by
    simpa using (one_add_X_pow_two_pow_zmod2 3).symm
  have h12 : (1 - X : PowerSeries (ZMod 2)) ^ 12 * PowerSeries.mk 1 = (1 + X) ^ 11 := by
    have hmul : (1 - X : PowerSeries (ZMod 2)) * PowerSeries.mk 1 = 1 := by
      rw [mul_comm]; exact PowerSeries.mk_one_mul_one_sub_eq_one (ZMod 2)
    calc (1 - X : PowerSeries (ZMod 2)) ^ 12 * PowerSeries.mk 1
        = (1 - X) ^ 11 * ((1 - X) * PowerSeries.mk 1) := by ring
      _ = (1 + X) ^ 11 := by rw [hmul, mul_one, h1X]
  rw [hmk, h8, h12]; ring

private lemma isUnit_one_sub_X_pow (R : Type*) [CommRing R] (k : ℕ) :
    IsUnit ((1 - X : PowerSeries R) ^ k) :=
  IsUnit.pow k (PowerSeries.isUnit_iff_constantCoeff.mpr (by simp))

private lemma coloredBinaryPartition_three_val_03 {n i : ℕ} (hi : i < 4) :
    (coloredBinaryPartition 3 (16 * n + i)).factorization 2 =
      (binaryPartition (8 * n)).factorization 2 := by
  have h16 := one_sub_X_pow_mul_cartier_coloredBinaryPartitionSeries (ZMod 8) 3 4 i (by omega)
  have h8 := one_sub_X_pow_mul_cartier_coloredBinaryPartitionSeries (ZMod 8) 1 3 0 (by decide)
  rw [show (2 ^ 4 : ℕ) = 16 from rfl, show 3 * 4 = 12 from rfl,
    coloredBinPartCartierPoly_three_four_03 i hi] at h16
  rw [show (2 ^ 3 : ℕ) = 8 from rfl, show 1 * 3 = 3 from rfl,
    coloredBinaryPartitionSeries_one] at h8
  have hQ2 : (1 + 2 * X + 5 * X ^ 2 : PowerSeries (ZMod 8)) ^ 2 = (1 - X) ^ 4 := by
    have hz8 : (8 : PowerSeries (ZMod 8)) = 0 := zmod_powerSeries_ofNat_eq_zero 8
    rw [← sub_eq_zero]
    calc (1 + 2 * X + 5 * X ^ 2 : PowerSeries (ZMod 8)) ^ 2 - (1 - X) ^ 4
        = 8 * (X + X ^ 2 + 3 * X ^ 3 + 3 * X ^ 4) := by ring
      _ = 0 := by rw [hz8, zero_mul]
  let c : PowerSeries (ZMod 8) := if i % 2 = 0 then 1 else 3
  have hc_rhs :
      (1 - X : PowerSeries (ZMod 8)) ^ 12 *
        PowerSeries.cartier (ZMod 8) 16 i (coloredBinaryPartitionSeries (ZMod 8) 3) =
      (1 - X : PowerSeries (ZMod 8)) ^ 12 *
        (c * PowerSeries.cartier (ZMod 8) 8 0 (binaryPartitionSeries (ZMod 8))) := by
    have hci : ((if i % 2 = 0 then (1 : Polynomial (ZMod 8)) else 3 : Polynomial (ZMod 8)) :
        PowerSeries (ZMod 8)) = c := by
      have h3p : (3 : Polynomial (ZMod 8)) = 1 + 1 + 1 := by norm_num
      have h3s : (3 : PowerSeries (ZMod 8)) = 1 + 1 + 1 := by norm_num
      dsimp [c]; split_ifs <;> simp [h3p, h3s]
    have h2X5 : ((1 + 2 * Polynomial.X + 5 * Polynomial.X ^ 2 : Polynomial (ZMod 8)) :
        PowerSeries (ZMod 8)) = 1 + 2 * X + 5 * X ^ 2 := by
      have h2p : (2 : Polynomial (ZMod 8)) = 1 + 1 := by norm_num
      have h5p : (5 : Polynomial (ZMod 8)) = 1 + 1 + 1 + 1 + 1 := by norm_num
      have h2s : (2 : PowerSeries (ZMod 8)) = 1 + 1 := by norm_num
      have h5s : (5 : PowerSeries (ZMod 8)) = 1 + 1 + 1 + 1 + 1 := by norm_num
      rw [h2p, h5p, h2s, h5s]
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_one, Polynomial.coe_pow,
        Polynomial.coe_X]
    have hpow : coloredBinaryPartitionSeries (ZMod 8) 3 =
        binaryPartitionSeries (ZMod 8) ^ 2 * binaryPartitionSeries (ZMod 8) := by
      rw [coloredBinaryPartitionSeries_eq_pow]; ring
    rw [h16, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X, hci, h2X5, hpow]
    calc (c * (1 - X) ^ 5 * (1 + 2 * X + 5 * X ^ 2) *
            ((coloredBinPartCartierPoly 1 3 0).map (Int.castRingHom (ZMod 8)) :
              PowerSeries (ZMod 8))) *
          (binaryPartitionSeries (ZMod 8) ^ 2 * binaryPartitionSeries (ZMod 8))
        = c * (1 - X) ^ 5 * (1 + 2 * X + 5 * X ^ 2) ^ 2 *
            (((coloredBinPartCartierPoly 1 3 0).map (Int.castRingHom (ZMod 8)) :
              PowerSeries (ZMod 8)) * binaryPartitionSeries (ZMod 8)) := by
          rw [binaryPartitionSeries_sq_zmod8]; ring
      _ = c * (1 - X) ^ 5 * (1 - X) ^ 4 *
            ((1 - X) ^ 3 * PowerSeries.cartier (ZMod 8) 8 0 (binaryPartitionSeries (ZMod 8))) := by
          rw [hQ2, h8]
      _ = (1 - X : PowerSeries (ZMod 8)) ^ 12 *
            (c * PowerSeries.cartier (ZMod 8) 8 0 (binaryPartitionSeries (ZMod 8))) := by ring
  have hser := (isUnit_one_sub_X_pow (ZMod 8) 12).mul_right_inj.mp hc_rhs
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  rw [PowerSeries.coeff_cartier, coeff_coloredBinaryPartitionSeries] at hcoeff
  have hrhs_c : (c * PowerSeries.cartier (ZMod 8) 8 0 (binaryPartitionSeries (ZMod 8))).coeff n =
      ((if i % 2 = 0 then 1 else 3 : ℕ) : ZMod 8) * (binaryPartition (8 * n) : ZMod 8) := by
    dsimp [c]
    by_cases hi0 : i % 2 = 0
    · rw [ite_eq_left hi0, ite_eq_left hi0, one_mul, PowerSeries.coeff_cartier,
        coeff_binaryPartitionSeries, Nat.cast_one, one_mul, add_zero]
    · rw [ite_eq_right hi0, ite_eq_right hi0,
        show (3 : PowerSeries (ZMod 8)) *
            PowerSeries.cartier (ZMod 8) 8 0 (binaryPartitionSeries (ZMod 8)) =
          (3 : ℕ) • PowerSeries.cartier (ZMod 8) 8 0 (binaryPartitionSeries (ZMod 8)) by
          simp [nsmul_eq_mul],
        map_nsmul, PowerSeries.coeff_cartier, coeff_binaryPartitionSeries, nsmul_eq_mul,
        Nat.cast_ofNat, add_zero]
  rw [hrhs_c] at hcoeff
  have hble : (binaryPartition (8 * n)).factorization 2 ≤ 2 := by
    rcases n with _ | n'
    · simp
    · rw [factorization_two_binaryPartition (n := 8 * (n' + 1)) (by omega)]
      split_ifs <;> decide
  exact factorization_two_eq_of_zmod8_odd_mul
    (coloredBinaryPartition_ne_zero (by decide) _) (binaryPartition_ne_zero _) hble
    (by split_ifs <;> simp) hcoeff

private lemma coloredBinaryPartition_three_zmod_const (k n i : ℕ) (hk : k = 2 ∨ k = 4)
    (hi : i < 16)
    (hpoly : (coloredBinPartCartierPoly 3 4 i).map (Int.castRingHom (ZMod (k * 2))) =
      (k : Polynomial (ZMod (k * 2))) * (1 + Polynomial.X ^ 8)) :
    (coloredBinaryPartition 3 (16 * n + i) : ZMod (k * 2)) = (k : ZMod (k * 2)) := by
  have h16 := one_sub_X_pow_mul_cartier_coloredBinaryPartitionSeries (ZMod (k * 2)) 3 4 i hi
  rw [show (2 ^ 4 : ℕ) = 16 from rfl, show 3 * 4 = 12 from rfl, hpoly] at h16
  have hlift := natCast_mul_map_eq_of_map_eq 2 k one_add_X_pow_eight_mul_B3_zmod2
  simp only [map_mul, map_pow, map_add, map_sub, map_one, PowerSeries.map_X,
    map_coloredBinaryPartitionSeries] at hlift
  have hmk : PowerSeries.map (Int.castRingHom (ZMod (k * 2))) (PowerSeries.mk 1) =
      (PowerSeries.mk 1 : PowerSeries (ZMod (k * 2))) := by ext j; simp
  rw [hmk] at hlift
  have hc_rhs :
      (1 - X : PowerSeries (ZMod (k * 2))) ^ 12 *
        PowerSeries.cartier (ZMod (k * 2)) 16 i (coloredBinaryPartitionSeries (ZMod (k * 2)) 3) =
      (1 - X : PowerSeries (ZMod (k * 2))) ^ 12 *
        ((k : PowerSeries (ZMod (k * 2))) * PowerSeries.mk 1) := by
    rw [h16]
    simp only [Polynomial.coe_mul, Polynomial.coe_add, Polynomial.coe_one, Polynomial.coe_pow,
      Polynomial.coe_X]
    have hck : ((k : Polynomial (ZMod (k * 2))) : PowerSeries (ZMod (k * 2))) =
        (k : PowerSeries (ZMod (k * 2))) := by
      rcases hk with rfl | rfl
      · rw [show ((2 : ℕ) : Polynomial (ZMod (2 * 2))) = 1 + 1 by norm_num,
          show ((2 : ℕ) : PowerSeries (ZMod (2 * 2))) = 1 + 1 by norm_num,
          Polynomial.coe_add, Polynomial.coe_one]
      · rw [show ((4 : ℕ) : Polynomial (ZMod (4 * 2))) = 1 + 1 + 1 + 1 by norm_num,
          show ((4 : ℕ) : PowerSeries (ZMod (4 * 2))) = 1 + 1 + 1 + 1 by norm_num,
          Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_add, Polynomial.coe_one]
    rw [hck, mul_assoc, hlift]; ring
  have hser := (isUnit_one_sub_X_pow (ZMod (k * 2)) 12).mul_right_inj.mp hc_rhs
  have hcoeff := congrArg (PowerSeries.coeff n) hser
  rw [PowerSeries.coeff_cartier, coeff_coloredBinaryPartitionSeries,
    show (k : PowerSeries (ZMod (k * 2))) * PowerSeries.mk 1 = k • PowerSeries.mk 1 by
      simp [nsmul_eq_mul], map_nsmul, PowerSeries.coeff_mk, Pi.one_apply, nsmul_eq_mul,
    mul_one] at hcoeff
  exact hcoeff

private lemma listToPoly_nine_const {R : Type*} [CommRing R] (c : R) :
    listToPoly [c, 0, 0, 0, 0, 0, 0, 0, c] = Polynomial.C c * (1 + Polynomial.X ^ 8) := by
  simp only [listToPoly, map_zero, mul_zero, add_zero]; ring

private lemma coloredBinaryPartition_three_val_const {n i : ℕ} (hi : i < 16) :
    (i / 4 = 1 ∨ i / 4 = 3 → (coloredBinaryPartition 3 (16 * n + i)).factorization 2 = 1) ∧
      (i / 4 = 2 → (coloredBinaryPartition 3 (16 * n + i)).factorization 2 = 2) := by
  have hchk4 : ∀ j : Fin 16, j.1 / 4 = 1 ∨ j.1 / 4 = 3 →
      (cartierList (ZMod 4) 3 4 j.1).length ≤ 10 ∧
      ∀ k : Fin 10, (cartierList (ZMod 4) 3 4 j.1).getD k.1 0 =
        ([2, 0, 0, 0, 0, 0, 0, 0, 2] : List (ZMod 4)).getD k.1 0 := by decide
  have hchk8 : ∀ j : Fin 16, j.1 / 4 = 2 →
      (cartierList (ZMod 8) 3 4 j.1).length ≤ 10 ∧
      ∀ k : Fin 10, (cartierList (ZMod 8) 3 4 j.1).getD k.1 0 =
        ([4, 0, 0, 0, 0, 0, 0, 0, 4] : List (ZMod 8)).getD k.1 0 := by decide
  refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
  · obtain ⟨hl1, hlc⟩ := hchk4 ⟨i, hi⟩ hb
    have hpoly : (coloredBinPartCartierPoly 3 4 i).map (Int.castRingHom (ZMod (2 * 2))) =
        (2 : Polynomial (ZMod (2 * 2))) * (1 + Polynomial.X ^ 8) := by
      rw [show (2 * 2 : ℕ) = 4 from rfl, map_coloredBinPartCartierPoly_eq,
        listToPoly_eq_of_forall hl1 (by decide) hlc, listToPoly_nine_const,
        show (2 : Polynomial (ZMod 4)) = Polynomial.C 2 from (map_ofNat Polynomial.C 2).symm]
    exact factorization_two_eq_one_of_zmod4 (coloredBinaryPartition_ne_zero (by decide) _)
      (coloredBinaryPartition_three_zmod_const 2 n i (Or.inl rfl) hi hpoly)
  · obtain ⟨hl1, hlc⟩ := hchk8 ⟨i, hi⟩ hb
    have hpoly : (coloredBinPartCartierPoly 3 4 i).map (Int.castRingHom (ZMod (4 * 2))) =
        (4 : Polynomial (ZMod (4 * 2))) * (1 + Polynomial.X ^ 8) := by
      rw [show (4 * 2 : ℕ) = 8 from rfl, map_coloredBinPartCartierPoly_eq,
        listToPoly_eq_of_forall hl1 (by decide) hlc, listToPoly_nine_const,
        show (4 : Polynomial (ZMod 8)) = Polynomial.C 4 from (map_ofNat Polynomial.C 4).symm]
    exact factorization_two_eq_two_of_zmod8 (coloredBinaryPartition_ne_zero (by decide) _)
      (coloredBinaryPartition_three_zmod_const 4 n i (Or.inr rfl) hi hpoly)

private lemma thueMorseSign_mul_two_pow_add {t A r₀ : ℕ} (hr₀ : r₀ < 2 ^ t) :
    TauCeti.thueMorseSign (A * 2 ^ t + r₀) =
      TauCeti.thueMorseSign A * TauCeti.thueMorseSign r₀ := by
  induction t generalizing r₀ with
  | zero => obtain rfl : r₀ = 0 := Nat.lt_one_iff.mp hr₀; simp
  | succ t ih =>
    set u := r₀ / 2
    have hq : u < 2 ^ t := by rw [pow_succ'] at hr₀; omega
    rcases Nat.mod_two_eq_zero_or_one r₀ with hm | hm
    · have hr0 : r₀ = 2 * u := by omega
      have heq : A * 2 ^ (t + 1) + r₀ = 2 * (A * 2 ^ t + u) := by rw [pow_succ', hr0]; ring
      rw [heq, TauCeti.thueMorseSign_two_mul, ih hq, hr0, TauCeti.thueMorseSign_two_mul]
    · have hr1 : r₀ = 2 * u + 1 := by omega
      have heq : A * 2 ^ (t + 1) + r₀ = 2 * (A * 2 ^ t + u) + 1 := by rw [pow_succ', hr1]; ring
      rw [heq, TauCeti.thueMorseSign_two_mul_add_one, ih hq, hr1,
        TauCeti.thueMorseSign_two_mul_add_one, mul_neg]

private lemma two_pow_choose_two_pow_sub_two_mul_zmod8 {k r : ℕ} (hk : 2 ≤ k) :
    ((2 ^ k).choose (r * 2 ^ (k - 2)) : ZMod 8) = (Nat.choose 4 r : ZMod 8) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hk
  clear hk
  rw [show j + 2 - 2 = j from rfl]
  have hmod : (2 ^ (j + 2)).choose (r * 2 ^ j) ≡ Nat.choose 4 r [MOD 8] := by
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      have hstep := two_mul_choose_two_mul_modEq (2 ^ (j + 2)) (r * 2 ^ j)
      have hfac : (2 ^ (j + 2)).factorization 2 + 1 = j + 3 := by rw [factorization_two_two_pow]
      have hdvd : 8 ∣ 2 ^ ((2 ^ (j + 2)).factorization 2 + 1) := by
        rw [hfac, show (8 : ℕ) = 2 ^ 3 from rfl]; exact pow_dvd_pow 2 (by omega)
      have hstep' := hstep.of_dvd hdvd
      rw [show 2 * 2 ^ (j + 2) = 2 ^ (j + 1 + 2) by rw [pow_succ']; ring,
        show 2 * (r * 2 ^ j) = r * 2 ^ (j + 1) by rw [pow_succ']; ring] at hstep'
      exact hstep'.trans ih
  exact (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod

private lemma coloredBinaryPartition_two_pow_sub_one_zmod8 {k M r₀ : ℕ} (hk : 3 ≤ k)
    (hr₀ : r₀ < 2 ^ (k - 2)) :
    (coloredBinaryPartition (2 ^ k - 1) (M * 2 ^ (k - 2) + r₀) : ZMod 8) =
      (TauCeti.thueMorseSign r₀ : ZMod 8) *
        ∑ r ∈ Finset.range 5,
          if r ≤ M then (Nat.choose 4 r : ZMod 8) * (TauCeti.thueMorseSign (M - r) : ZMod 8)
          else 0 := by
  set d := 2 ^ (k - 2)
  set N := M * d + r₀
  have hd_pos : 0 < d := pow_pos two_pos _
  have h1k : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have hk4 : 2 ^ k = 4 * d := by
    rw [show k = (k - 2) + 2 by omega, pow_add, show 2 ^ 2 = 4 by rfl, mul_comm]
  have hconv := coloredBinaryPartition_eq_sum_succ_mul_thueMorseSign (2 ^ k - 1) N
  rw [Nat.sub_add_cancel h1k] at hconv
  have hz8 := congrArg (Int.cast : ℤ → ZMod 8) hconv
  push_cast at hz8
  have hcoeff : ∀ l : ℕ,
      (coloredBinaryPartition (2 ^ k) l : ZMod 8) = ((2 ^ k).choose l : ZMod 8) := fun l ↦ by
    have hdiv :=
      two_pow_dvd_coloredBinaryPartition_sub_choose h1k (even_two.pow_of_ne_zero (by omega)) l
    rw [factorization_two_two_pow k] at hdiv
    have h8a : (8 : ℤ) ∣ (2 ^ (k + 2) : ℕ) :=
      Int.natCast_dvd_natCast.mpr (by change 2 ^ 3 ∣ 2 ^ (k + 2); exact pow_dvd_pow 2 (by omega))
    have h8b : (8 : ℤ) ∣ (2 ^ (k + 1) : ℕ) :=
      Int.natCast_dvd_natCast.mpr (by change 2 ^ 3 ∣ 2 ^ (k + 1); exact pow_dvd_pow 2 (by omega))
    have hdiv2 : (8 : ℤ) ∣ (2 ^ (k + 1) : ℤ) *
        if 2 ≤ l then ((2 ^ k - 2).choose (l - 2) : ℤ) else 0 :=
      dvd_mul_of_dvd_left (by simpa using h8b) _
    have hsub : (8 : ℤ) ∣ (coloredBinaryPartition (2 ^ k) l : ℤ) - ((2 ^ k).choose l : ℤ) := by
      have heq : (coloredBinaryPartition (2 ^ k) l : ℤ) - ((2 ^ k).choose l : ℤ) =
          ((coloredBinaryPartition (2 ^ k) l : ℤ) -
            (((2 ^ k).choose l : ℤ) + (2 ^ (k + 1) : ℤ) *
              if 2 ≤ l then ((2 ^ k - 2).choose (l - 2) : ℤ) else 0)) +
          (2 ^ (k + 1) : ℤ) * if 2 ≤ l then ((2 ^ k - 2).choose (l - 2) : ℤ) else 0 := by ring
      rw [heq]; exact dvd_add (h8a.trans hdiv) hdiv2
    rw [show (8 : ℤ) = ((8 : ℕ) : ℤ) from rfl, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      Int.cast_sub, Int.cast_natCast, Int.cast_natCast, sub_eq_zero] at hsub
    exact hsub
  have hzero : ∀ l : ℕ, l ∉ (Finset.range 5).image (· * d) →
      ((2 ^ k).choose l : ZMod 8) = 0 := fun l hl ↦ by
    rcases lt_or_ge (2 ^ k) l with hgt | hle
    · rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
    · rcases Nat.eq_zero_or_pos l with rfl | hlpos
      · exact False.elim
          (hl (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr (by omega), zero_mul d⟩))
      · have hndvd : ¬ d ∣ l := fun ⟨r, hr⟩ ↦ by
          apply hl
          refine Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr ?_, mul_comm r d ▸ hr.symm⟩
          rw [hr, hk4] at hle; nlinarith
        have hlfac : l.factorization 2 < k - 2 := by
          by_contra hge
          exact hndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hlpos.ne').mpr (by omega))
        have hchfac := factorization_two_two_pow_choose hlpos hle
        have hne : (2 ^ k).choose l ≠ 0 := (Nat.choose_pos hle).ne'
        have hdvd8 : 8 ∣ (2 ^ k).choose l := by
          rw [show (8 : ℕ) = 2 ^ 3 from rfl]
          exact (Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr (by omega)
        exact (ZMod.natCast_eq_zero_iff _ 8).mpr hdvd8
  rw [hz8]
  have hsum1 :
      ∑ l ∈ Finset.range (N + 1),
        (coloredBinaryPartition (2 ^ k) l : ZMod 8) * (TauCeti.thueMorseSign (N - l) : ZMod 8) =
      ∑ l ∈ (Finset.range (N + 1)).filter (· ∈ (Finset.range 5).image (· * d)),
        ((2 ^ k).choose l : ZMod 8) * (TauCeti.thueMorseSign (N - l) : ZMod 8) := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [hcoeff l]; split_ifs with hl <;> simp [hl, hzero]
  have hsum2 :
      ∑ l ∈ (Finset.range (N + 1)).filter (· ∈ (Finset.range 5).image (· * d)),
        ((2 ^ k).choose l : ZMod 8) * (TauCeti.thueMorseSign (N - l) : ZMod 8) =
      ∑ l ∈ ((Finset.range 5).image (· * d)).filter (· ≤ N),
        ((2 ^ k).choose l : ZMod 8) * (TauCeti.thueMorseSign (N - l) : ZMod 8) := by
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext l; simp [Finset.mem_range, Nat.lt_succ_iff, and_comm]
  rw [hsum1, hsum2, Finset.sum_filter, Finset.sum_image, Finset.mul_sum]
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hrle : r * d ≤ N ↔ r ≤ M :=
      ⟨fun hle ↦ by
        by_contra hlt
        have h1 : (M + 1) * d ≤ r * d := Nat.mul_le_mul_right d (by omega)
        have h2 : M * d + r₀ < (M + 1) * d := by rw [add_mul, one_mul]; omega
        omega,
       fun hle ↦ (Nat.mul_le_mul_right d hle).trans (Nat.le_add_right _ _)⟩
    simp only [hrle]
    split_ifs with h1
    · have hsub : N - r * d = (M - r) * d + r₀ := by
        dsimp [N]; rw [Nat.sub_mul]
        have hle : r * d ≤ M * d := Nat.mul_le_mul_right d h1
        omega
      rw [two_pow_choose_two_pow_sub_two_mul_zmod8 (by omega), hsub,
        thueMorseSign_mul_two_pow_add hr₀, Int.cast_mul]
      ring
    · rw [mul_zero]
  · exact fun a _ b _ hab ↦ Nat.eq_of_mul_eq_mul_right hd_pos hab

private def tmSign4 : ℕ → ℤ
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | _ => 1

private lemma tmSign4_eq {m : ℕ} (hm : m < 4) : tmSign4 m = TauCeti.thueMorseSign m := by
  rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3) with rfl | rfl | rfl | rfl
  · simp [tmSign4]
  · simp [tmSign4]
  · rw [tmSign4, show (2 : ℕ) = 2 * 1 from rfl, TauCeti.thueMorseSign_two_mul,
      TauCeti.thueMorseSign_one]
  · have h3 : tmSign4 3 = 1 := rfl
    rw [h3, show (3 : ℕ) = 2 * 1 + 1 from rfl, TauCeti.thueMorseSign_two_mul_add_one,
      TauCeti.thueMorseSign_one, neg_neg]

private def tmSign16 (n : ℕ) : ℤ := tmSign4 (n / 4) * tmSign4 (n % 4)

private lemma tmSign16_eq {n : ℕ} (hn : n < 16) : tmSign16 n = TauCeti.thueMorseSign n := by
  have hdiv : n / 4 * 2 ^ 2 + n % 4 = n := by omega
  conv_rhs => rw [← hdiv]
  rw [thueMorseSign_mul_two_pow_add (t := 2) (by omega), tmSign16, tmSign4_eq (by omega),
    tmSign4_eq (by omega)]

private def gmuSumMod8 (q : ℕ) : ZMod 8 :=
  (tmSign16 q : ZMod 8) + 4 * (tmSign16 (q - 1) : ZMod 8) + 6 * (tmSign16 (q - 2) : ZMod 8) +
    4 * (tmSign16 (q - 3) : ZMod 8) + (tmSign16 (q - 4) : ZMod 8)

private lemma thueMorseSign_cases (m : ℕ) :
    TauCeti.thueMorseSign m = 1 ∨ TauCeti.thueMorseSign m = -1 := by
  rw [TauCeti.thueMorseSign_def]; cases TauCeti.thueMorse m <;> simp

private lemma mul_thueMorseSign_eq_two_or_six {a : ZMod 8} (ha : a = 2 ∨ a = 6)
    (s : ℤ) (hs : s = 1 ∨ s = -1) : a * (s : ZMod 8) = 2 ∨ a * (s : ZMod 8) = 6 := by
  rcases ha with rfl | rfl <;> rcases hs with rfl | rfl <;> decide

private lemma mul_thueMorseSign_eq_four {s : ℤ} (hs : s = 1 ∨ s = -1) :
    (4 : ZMod 8) * (s : ZMod 8) = 4 := by
  rcases hs with rfl | rfl <;> decide

private lemma zmod8_mul_signs_val {a : ℕ} (ha : a ≠ 0) {x : ZMod 8} {s₁ s₂ : ℤ}
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1)
    (h : (a : ZMod 8) = (s₁ : ZMod 8) * ((s₂ : ZMod 8) * x)) :
    (x = 2 ∨ x = 6 → a.factorization 2 = 1) ∧ (x = 4 → a.factorization 2 = 2) := by
  rw [show (s₁ : ZMod 8) * ((s₂ : ZMod 8) * x) = x * (s₂ : ZMod 8) * (s₁ : ZMod 8) by ring] at h
  refine ⟨fun h26 ↦ factorization_two_eq_one_of_zmod8 ha
    (h ▸ mul_thueMorseSign_eq_two_or_six (mul_thueMorseSign_eq_two_or_six h26 _ hs₂) _ hs₁),
    fun h4 ↦ ?_⟩
  rw [h4, mul_thueMorseSign_eq_four hs₂, mul_thueMorseSign_eq_four hs₁] at h
  exact factorization_two_eq_two_of_zmod8 ha h

private lemma sub_eq_four_mul_pred_add {n q r : ℕ} (hn : 1 ≤ n) (hr : r ≤ 4) (hq : q < r) :
    16 * n + q - r = (4 * n - 1) * 2 ^ 2 + (4 + q - r) := by
  have h4n : 4 * n = (4 * n - 1) + 1 := by omega
  omega

private lemma coloredBinaryPartition_two_pow_sub_one_ge3_lt {k n q r₀ : ℕ} (hk : 3 ≤ k)
    (hq4 : q < 4) (hr₀ : r₀ < 2 ^ (k - 2)) :
    (coloredBinaryPartition (2 ^ k - 1) ((16 * n + q) * 2 ^ (k - 2) + r₀)).factorization 2 =
      (binaryPartition (8 * n)).factorization 2 := by
  set d := 2 ^ (k - 2)
  have hne : coloredBinaryPartition (2 ^ k - 1) ((16 * n + q) * d + r₀) ≠ 0 := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    exact coloredBinaryPartition_ne_zero (by omega) _
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h4d : 2 ^ k = 4 * d := by
      rw [show k = (k - 2) + 2 by omega, pow_add, show 2 ^ 2 = 4 by rfl, mul_comm]
    have hik : q * d + r₀ < 2 ^ k := by
      rw [h4d]
      have : q * d + d ≤ 4 * d := by nlinarith
      omega
    have hser := congrArg (PowerSeries.coeff (q * d + r₀))
      (coloredBinaryPartitionSeries_two_pow_sub_one_zmod2 k)
    rw [coeff_coloredBinaryPartitionSeries, map_sum] at hser
    have hsum : (∑ j ∈ Finset.range (2 ^ k),
        ((X : PowerSeries (ZMod 2)) ^ j).coeff (q * d + r₀)) = 1 := by
      rw [Finset.sum_eq_single (q * d + r₀)]
      · simp
      · intro j _ hji; simp [PowerSeries.coeff_X_pow, hji.symm]
      · exact fun hi_not ↦ False.elim (hi_not (Finset.mem_range.mpr hik))
    rw [hsum] at hser
    have hndvd2 : ¬ 2 ∣ coloredBinaryPartition (2 ^ k - 1) (q * d + r₀) := fun hd ↦ by
      have h0 := (ZMod.natCast_eq_zero_iff _ 2).mpr hd
      rw [hser] at h0; exact one_ne_zero h0
    simpa using Nat.factorization_eq_zero_of_not_dvd hndvd2
  · have hform := coloredBinaryPartition_two_pow_sub_one_zmod8 hk (M := 16 * n + q) hr₀
    have hM : ∀ r : ℕ, r < 5 → r ≤ 16 * n + q := fun r hr ↦
      (by omega : r ≤ 16).trans ((Nat.le_mul_of_pos_right 16 hn).trans (Nat.le_add_right _ _))
    have hsum5 :
        (∑ r ∈ Finset.range 5,
          if r ≤ 16 * n + q then
            (Nat.choose 4 r : ZMod 8) * (TauCeti.thueMorseSign (16 * n + q - r) : ZMod 8)
          else 0) =
        (if q % 2 = 0 then 1 else 3) *
          ((TauCeti.thueMorseSign (4 * n) : ZMod 8) +
            3 * (TauCeti.thueMorseSign (4 * n - 1) : ZMod 8)) := by
      have hsplit : ∀ r ∈ Finset.range 5,
          (if r ≤ 16 * n + q then
            (Nat.choose 4 r : ZMod 8) * (TauCeti.thueMorseSign (16 * n + q - r) : ZMod 8)
          else 0) =
          if r ≤ q then
            (Nat.choose 4 r : ZMod 8) * (TauCeti.thueMorseSign (4 * n) : ZMod 8) *
              (TauCeti.thueMorseSign (q - r) : ZMod 8)
          else
            (Nat.choose 4 r : ZMod 8) * (TauCeti.thueMorseSign (4 * n - 1) : ZMod 8) *
              (TauCeti.thueMorseSign (4 + q - r) : ZMod 8) := fun r hr ↦ by
        have hr5 : r < 5 := Finset.mem_range.mp hr
        rw [ite_eq_left (hM r hr5)]
        split_ifs with hrq
        · have hsub : 16 * n + q - r = (4 * n) * 2 ^ 2 + (q - r) := by
            have hle : r ≤ 16 * n + q := hM r hr5
            omega
          rw [hsub, thueMorseSign_mul_two_pow_add (by omega), Int.cast_mul]; ring
        · rw [sub_eq_four_mul_pred_add hn (by omega) (by omega),
            thueMorseSign_mul_two_pow_add (by omega), Int.cast_mul]; ring
      rw [Finset.sum_congr rfl hsplit]
      have ht0 : TauCeti.thueMorseSign 0 = 1 := (tmSign4_eq (by decide)).symm
      have ht1 : TauCeti.thueMorseSign 1 = -1 := (tmSign4_eq (by decide)).symm
      have ht2 : TauCeti.thueMorseSign 2 = -1 := (tmSign4_eq (by decide)).symm
      have ht3 : TauCeti.thueMorseSign 3 = 1 := (tmSign4_eq (by decide)).symm
      have h8 : (8 : ZMod 8) = 0 := by decide
      interval_cases q <;>
        simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
          Nat.zero_mod, Nat.one_mod, Nat.reduceMod, Nat.reduceSub, Nat.reduceAdd,
          Nat.reduceLeDiff, ↓reduceIte, ht0, ht1, ht2, ht3] <;>
        norm_num [Nat.choose]
      · rw [← sub_eq_zero]
        calc _ = -((TauCeti.thueMorseSign (4 * n - 1) : ZMod 8) * 8) := by ring
          _ = 0 := by rw [h8]; ring
      · rw [← sub_eq_zero]
        calc _ = -((TauCeti.thueMorseSign (4 * n - 1) : ZMod 8) * 8) := by ring
          _ = 0 := by rw [h8]; ring
      · ring
      · rw [← sub_eq_zero]
        calc _ = -((TauCeti.thueMorseSign (4 * n) : ZMod 8) * 8 +
              (TauCeti.thueMorseSign (4 * n - 1) : ZMod 8) * 8) := by ring
          _ = 0 := by rw [h8]; ring
    rw [hsum5] at hform
    have hfac8n := factorization_two_binaryPartition (n := 8 * n) (by omega)
    have hdiv2 : (8 * n) / 2 = 4 * n := by omega
    have hfac4n : (4 * n).factorization 2 = n.factorization 2 + 2 := by
      rw [show 4 * n = 2 ^ 2 * n by rfl, Nat.factorization_mul (by decide) hn.ne',
        Finsupp.add_apply, factorization_two_two_pow, add_comm]
    have hprod := PaperLib.Nat.thueMorseSign_mul_pred (m := 4 * n) (by omega)
    simp only [hdiv2, hfac4n, Nat.odd_add, even_two, iff_true] at hfac8n
    rw [hfac8n]
    have hsq : TauCeti.thueMorseSign (4 * n) * TauCeti.thueMorseSign (4 * n) = 1 := by
      rw [← pow_two, TauCeti.thueMorseSign_sq]
    by_cases hodd : Odd (n.factorization 2)
    · rw [ite_eq_left hodd]
      have heq_sign : TauCeti.thueMorseSign (4 * n - 1) = TauCeti.thueMorseSign (4 * n) := by
        have hp : TauCeti.thueMorseSign (4 * n) * TauCeti.thueMorseSign (4 * n - 1) = 1 := by
          rw [hprod, hfac4n]
          exact (hodd.add_odd (by decide : Odd (2 + 1))).neg_one_pow
        calc TauCeti.thueMorseSign (4 * n - 1)
            = (TauCeti.thueMorseSign (4 * n) * TauCeti.thueMorseSign (4 * n)) *
                TauCeti.thueMorseSign (4 * n - 1) := by rw [hsq, one_mul]
          _ = TauCeti.thueMorseSign (4 * n) := by rw [mul_assoc, hp, mul_one]
      rw [heq_sign] at hform
      have hz : (coloredBinaryPartition (2 ^ k - 1) ((16 * n + q) * d + r₀) : ZMod 8) = 4 := by
        rw [hform]
        rcases thueMorseSign_cases r₀ with hr0 | hr0 <;>
          rcases thueMorseSign_cases (4 * n) with h4 | h4 <;>
          rw [hr0, h4] <;> split_ifs <;> decide
      exact factorization_two_eq_two_of_zmod8 hne hz
    · rw [ite_eq_right hodd]
      have heq_sign : TauCeti.thueMorseSign (4 * n - 1) = -TauCeti.thueMorseSign (4 * n) := by
        have hp : TauCeti.thueMorseSign (4 * n) * TauCeti.thueMorseSign (4 * n - 1) = -1 := by
          rw [hprod, hfac4n]
          exact ((Nat.not_odd_iff_even.mp hodd).add_odd (by decide : Odd (2 + 1))).neg_one_pow
        calc TauCeti.thueMorseSign (4 * n - 1)
            = (TauCeti.thueMorseSign (4 * n) * TauCeti.thueMorseSign (4 * n)) *
                TauCeti.thueMorseSign (4 * n - 1) := by rw [hsq, one_mul]
          _ = -TauCeti.thueMorseSign (4 * n) := by rw [mul_assoc, hp, mul_neg, mul_one]
      rw [heq_sign] at hform
      have hz : (coloredBinaryPartition (2 ^ k - 1) ((16 * n + q) * d + r₀) : ZMod 8) = 2 ∨
          (coloredBinaryPartition (2 ^ k - 1) ((16 * n + q) * d + r₀) : ZMod 8) = 6 := by
        rw [hform]
        rcases thueMorseSign_cases r₀ with hr0 | hr0 <;>
          rcases thueMorseSign_cases (4 * n) with h4 | h4 <;>
          rw [hr0, h4] <;> split_ifs <;> decide
      exact factorization_two_eq_one_of_zmod8 hne hz

private lemma coloredBinaryPartition_two_pow_sub_one_ge3_ge {k n q r₀ : ℕ} (hk : 3 ≤ k)
    (hq4 : 4 ≤ q) (hq16 : q < 16) (hr₀ : r₀ < 2 ^ (k - 2)) :
    (coloredBinaryPartition (2 ^ k - 1) ((16 * n + q) * 2 ^ (k - 2) + r₀)).factorization 2 =
      if q < 8 then 1 else if q < 12 then 2 else 1 := by
  have hne : coloredBinaryPartition (2 ^ k - 1) ((16 * n + q) * 2 ^ (k - 2) + r₀) ≠ 0 := by
    have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
    exact coloredBinaryPartition_ne_zero (by omega) _
  have hform := coloredBinaryPartition_two_pow_sub_one_zmod8 hk (M := 16 * n + q) hr₀
  have hsum_q :
      (∑ r ∈ Finset.range 5,
        if r ≤ 16 * n + q then
          (Nat.choose 4 r : ZMod 8) * (TauCeti.thueMorseSign (16 * n + q - r) : ZMod 8)
        else 0) = (TauCeti.thueMorseSign n : ZMod 8) * gmuSumMod8 q := by
    have hsplit : ∀ r ∈ Finset.range 5,
        (if r ≤ 16 * n + q then
          (Nat.choose 4 r : ZMod 8) * (TauCeti.thueMorseSign (16 * n + q - r) : ZMod 8)
        else 0) =
        (Nat.choose 4 r : ZMod 8) * (TauCeti.thueMorseSign n : ZMod 8) *
          (tmSign16 (q - r) : ZMod 8) := fun r hr ↦ by
      have hr5 : r < 5 := Finset.mem_range.mp hr
      have hle : r ≤ 16 * n + q := by omega
      rw [ite_eq_left hle]
      have hsub : 16 * n + q - r = n * 2 ^ 4 + (q - r) := by omega
      rw [hsub, thueMorseSign_mul_two_pow_add (by omega), Int.cast_mul, tmSign16_eq (by omega)]
      ring
    rw [Finset.sum_congr rfl hsplit, gmuSumMod8]
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add]
    norm_num [Nat.choose]; ring
  rw [hsum_q] at hform
  have hq_mid : ∀ j : Fin 16, 4 ≤ j.1 → j.1 < 8 ∨ 12 ≤ j.1 →
      gmuSumMod8 j.1 = 2 ∨ gmuSumMod8 j.1 = 6 := by decide
  have hq_high : ∀ j : Fin 16, 8 ≤ j.1 → j.1 < 12 → gmuSumMod8 j.1 = 4 := by decide
  have hstep := zmod8_mul_signs_val hne (thueMorseSign_cases r₀) (thueMorseSign_cases n) hform
  by_cases hq8 : q < 8
  · rw [ite_eq_left hq8]
    exact hstep.1 (hq_mid ⟨q, hq16⟩ hq4 (Or.inl hq8))
  · rw [ite_eq_right hq8]
    by_cases hq12 : q < 12
    · rw [ite_eq_left hq12]
      exact hstep.2 (hq_high ⟨q, hq16⟩ (Nat.not_lt.mp hq8) hq12)
    · rw [ite_eq_right hq12]
      exact hstep.1 (hq_mid ⟨q, hq16⟩ hq4 (Or.inr (Nat.not_lt.mp hq12)))

private lemma coloredBinaryPartition_two_pow_sub_one_ge3 {k n i : ℕ} (hk : 3 ≤ k)
    (hi : i < 2 ^ (k + 2)) :
    (coloredBinaryPartition (2 ^ k - 1) (2 ^ (k + 2) * n + i)).factorization 2 =
      if i < 2 ^ k then (binaryPartition (8 * n)).factorization 2
      else if i < 2 ^ (k + 1) then 1
      else if i < 3 * 2 ^ k then 2
      else 1 := by
  set d := 2 ^ (k - 2)
  set q := i / d
  set r₀ := i % d
  have hd_pos : 0 < d := pow_pos two_pos _
  have h16d : 2 ^ (k + 2) = 16 * d := by
    rw [show k + 2 = (k - 2) + 4 by omega, pow_add, show 2 ^ 4 = 16 by rfl, mul_comm]
  have h4d : 2 ^ k = 4 * d := by
    rw [show k = (k - 2) + 2 by omega, pow_add, show 2 ^ 2 = 4 by rfl, mul_comm]
  have h8d : 2 ^ (k + 1) = 8 * d := by
    rw [show k + 1 = (k - 2) + 3 by omega, pow_add, show 2 ^ 3 = 8 by rfl, mul_comm]
  have h12d : 3 * 2 ^ k = 12 * d := by rw [h4d]; ring
  have hq_lt : q < 16 := (Nat.div_lt_iff_lt_mul hd_pos).mpr (by rw [← h16d]; exact hi)
  have hr₀_lt : r₀ < d := Nat.mod_lt i hd_pos
  have hidx : 2 ^ (k + 2) * n + i = (16 * n + q) * d + r₀ := by
    rw [h16d, show i = q * d + r₀ from by rw [mul_comm]; exact (Nat.div_add_mod i d).symm]; ring
  have hlt4 : i < 2 ^ k ↔ q < 4 := by rw [h4d]; exact (Nat.div_lt_iff_lt_mul hd_pos).symm
  have hlt8 : i < 2 ^ (k + 1) ↔ q < 8 := by rw [h8d]; exact (Nat.div_lt_iff_lt_mul hd_pos).symm
  have hlt12 : i < 3 * 2 ^ k ↔ q < 12 := by rw [h12d]; exact (Nat.div_lt_iff_lt_mul hd_pos).symm
  rw [hidx]
  by_cases hq4 : q < 4
  · rw [ite_eq_left (hlt4.mpr hq4)]
    exact coloredBinaryPartition_two_pow_sub_one_ge3_lt hk hq4 hr₀_lt
  · rw [ite_eq_right (mt hlt4.mp hq4),
      coloredBinaryPartition_two_pow_sub_one_ge3_ge hk (Nat.not_lt.mp hq4) hq_lt hr₀_lt]
    simp only [hlt8, hlt12]

/-- Exact $2$-adic valuation of `coloredBinaryPartition (2 ^ k - 1) (2 ^ (k + 2) * n + i)` for all
`k ≥ 1`, `n : ℕ`, and `i < 2 ^ (k + 2)`. -/
theorem factorization_two_coloredBinaryPartition_two_pow_sub_one {k n i : ℕ} (hk : 1 ≤ k)
    (hi : i < 2 ^ (k + 2)) :
    (coloredBinaryPartition (2 ^ k - 1) (2 ^ (k + 2) * n + i)).factorization 2 =
      if i < 2 ^ k then (binaryPartition (8 * n)).factorization 2
      else if i < 2 ^ (k + 1) then 1
      else if i < 3 * 2 ^ k then 2
      else 1 := by
  rcases Nat.lt_trichotomy k 2 with hk1 | rfl | hk3
  · obtain rfl : k = 1 := by omega
    rw [show 2 ^ (1 + 2) = 8 by rfl] at hi ⊢
    rw [show 2 ^ 1 - 1 = 1 by rfl, show 2 ^ (1 + 1) = 4 by rfl, show 3 * 2 ^ 1 = 6 by rfl,
      pow_one]
    simp only [coloredBinaryPartition_one]
    by_cases h2 : i < 2
    · rw [ite_eq_left h2]
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
      · simp
      · simp [show 8 * n + 1 = 2 * (4 * n) + 1 by omega, binaryPartition_two_mul_add_one,
          show 2 * (4 * n) = 8 * n by omega]
    · rw [ite_eq_right h2, factorization_two_binaryPartition (by omega : 2 ≤ 8 * n + i)]
      interval_cases i <;>
        simp [show (8 * n + 2) / 2 = 2 * (2 * n) + 1 by omega,
          show (8 * n + 3) / 2 = 2 * (2 * n) + 1 by omega,
          show (8 * n + 4) / 2 = 2 * (2 * n + 1) by omega,
          show (8 * n + 5) / 2 = 2 * (2 * n + 1) by omega,
          show (8 * n + 6) / 2 = 2 * (2 * n + 1) + 1 by omega,
          show (8 * n + 7) / 2 = 2 * (2 * n + 1) + 1 by omega,
          Nat.factorization_mul two_ne_zero (by omega : 2 * n + 1 ≠ 0),
          Nat.prime_two.factorization_self,
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * (2 * n) + 1),
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * n + 1),
          Nat.factorization_eq_zero_of_not_dvd (by omega : ¬ 2 ∣ 2 * (2 * n + 1) + 1)]
  · rw [show 2 ^ (2 + 2) = 16 by rfl] at hi ⊢
    rw [show 2 ^ 2 - 1 = 3 by rfl, show 2 ^ 2 = 4 by rfl, show 2 ^ (2 + 1) = 8 by rfl,
      show 3 * 4 = 12 by rfl]
    by_cases h4 : i < 4
    · rw [ite_eq_left h4]; exact coloredBinaryPartition_three_val_03 h4
    · rw [ite_eq_right h4]
      by_cases h8 : i < 8
      · rw [ite_eq_left h8]; exact (coloredBinaryPartition_three_val_const hi).1 (Or.inl (by omega))
      · rw [ite_eq_right h8]
        by_cases h12 : i < 12
        · rw [ite_eq_left h12]; exact (coloredBinaryPartition_three_val_const hi).2 (by omega)
        · rw [ite_eq_right h12]
          exact (coloredBinaryPartition_three_val_const hi).1 (Or.inr (by omega))
  · exact coloredBinaryPartition_two_pow_sub_one_ge3 hk3 hi

/-- For every `k ≥ 1` and `n : ℕ`, `(coloredBinaryPartition (2 ^ k - 1) n).factorization 2`
belongs to `{0, 1, 2}`. -/
theorem factorization_two_coloredBinaryPartition_two_pow_sub_one_mem {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (coloredBinaryPartition (2 ^ k - 1) n).factorization 2 ∈ ({0, 1, 2} : Set ℕ) := by
  set M := 2 ^ (k + 2)
  have hM : 0 < M := pow_pos two_pos _
  rw [← Nat.div_add_mod n M,
    factorization_two_coloredBinaryPartition_two_pow_sub_one hk (Nat.mod_lt n hM)]
  split_ifs
  · rcases eq_or_ne (n / M) 0 with h0 | hne
    · simp [h0]
    · rw [factorization_two_binaryPartition (n := 8 * (n / M)) (by omega)]
      split_ifs <;> simp
  all_goals simp

/-- For every `k ≥ 1` and `n : ℕ`, `(coloredBinaryPartition (2 ^ k - 1) n).factorization 2 = 0` if
and only if `n < 2 ^ k`. -/
theorem factorization_two_coloredBinaryPartition_two_pow_sub_one_eq_zero_iff {k : ℕ} (hk : 1 ≤ k)
    (n : ℕ) :
    (coloredBinaryPartition (2 ^ k - 1) n).factorization 2 = 0 ↔ n < 2 ^ k := by
  have hpos : 0 < 2 ^ k - 1 := by
    have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk; omega
  have hne : coloredBinaryPartition (2 ^ k - 1) n ≠ 0 := coloredBinaryPartition_ne_zero hpos n
  have hser := congrArg (PowerSeries.coeff n) (coloredBinaryPartitionSeries_two_pow_sub_one_zmod2 k)
  rw [coeff_coloredBinaryPartitionSeries, map_sum] at hser
  have hrhs : (∑ j ∈ Finset.range (2 ^ k), ((X : PowerSeries (ZMod 2)) ^ j).coeff n) =
      if n < 2 ^ k then 1 else 0 := by
    by_cases hn : n < 2 ^ k
    · rw [ite_eq_left hn, Finset.sum_eq_single n]
      · simp
      · intro j _ hjn; simp [PowerSeries.coeff_X_pow, hjn.symm]
      · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr hn))
    · rw [ite_eq_right hn]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' := Finset.mem_range.mp hj
      simp [PowerSeries.coeff_X_pow, show n ≠ j by omega]
  rw [hrhs] at hser
  have hdvd : 2 ∣ coloredBinaryPartition (2 ^ k - 1) n ↔ ¬ n < 2 ^ k := by
    rw [← ZMod.natCast_eq_zero_iff _ 2, hser]
    split_ifs with h <;> simp [h]
  have hfac0 : (coloredBinaryPartition (2 ^ k - 1) n).factorization 2 = 0 ↔
      ¬ 2 ∣ coloredBinaryPartition (2 ^ k - 1) n := by
    rw [Nat.prime_two.dvd_iff_one_le_factorization hne]; omega
  rw [hfac0, hdvd, not_not]

/-- For every `k ≥ 1` and `n ≥ 2 ^ k`, `coloredBinaryPartition (2 ^ k - 1) n` is even, i.e.
`0 < (coloredBinaryPartition (2 ^ k - 1) n).factorization 2`. -/
theorem factorization_two_coloredBinaryPartition_two_pow_sub_one_pos {k n : ℕ} (hk : 1 ≤ k)
    (hn : 2 ^ k ≤ n) :
    0 < (coloredBinaryPartition (2 ^ k - 1) n).factorization 2 := by
  rw [Nat.pos_iff_ne_zero, ne_eq,
    factorization_two_coloredBinaryPartition_two_pow_sub_one_eq_zero_iff hk]
  omega

/-! ### `2`-automaticity modulo `2 ^ p` -/

/-- For all `m, p : ℕ`, the sequence `n ↦ (coloredBinaryPartition m n : ZMod (2 ^ p))` is
`2`-automatic. -/
theorem isAutomatic_coloredBinaryPartition_zmod_two_pow (m p : ℕ) :
    TauCeti.IsAutomatic 2 fun n : ℕ ↦ (coloredBinaryPartition m n : ZMod (2 ^ p)) := by
  set k := max p (Nat.log 2 m + 1)
  have hk1 : 1 ≤ k := le_trans (by omega) (le_max_right p (Nat.log 2 m + 1))
  have hpk : p ≤ k := le_max_left p _
  have hm_lt : m < 2 ^ k :=
    (Nat.lt_pow_succ_log_self one_lt_two m).trans_le
      (Nat.pow_le_pow_right (by omega) (le_max_right p _))
  set d := 2 ^ k - m
  have hmd : m + d = 2 ^ k := Nat.add_sub_of_le hm_lt.le
  have hpos2k : 0 < 2 ^ k := pow_pos two_pos k
  have hev2k : Even (2 ^ k) := even_two.pow_of_ne_zero (by omega)
  have h2k : 2 ≤ 2 ^ k := (show 2 = 2 ^ 1 from rfl) ▸ Nat.pow_le_pow_right (by omega) hk1
  have hreg_b2k : IsKRegular ℤ 2
      fun n : ℕ ↦ (coloredBinaryPartition (2 ^ k) n : ZMod (2 ^ p)) := by
    refine isKRegular_of_finite_support 2 ((Set.finite_le_nat (2 ^ k)).subset ?_)
    intro n hn
    change n ≤ 2 ^ k
    by_contra hgt
    have hgt' : 2 ^ k < n := Nat.lt_of_not_ge hgt
    have hdvd := two_pow_dvd_coloredBinaryPartition_sub_choose hpos2k hev2k n
    have hch1 : Nat.choose (2 ^ k) n = 0 := Nat.choose_eq_zero_of_lt hgt'
    have hch2 : (if 2 ≤ n then (Nat.choose (2 ^ k - 2) (n - 2) : ℤ) else 0) = 0 := by
      split_ifs with h2
      · simp [Nat.choose_eq_zero_of_lt (by omega : 2 ^ k - 2 < n - 2)]
      · rfl
    simp only [hch1, hch2, mul_zero, add_zero, factorization_two_two_pow] at hdvd
    simp only [Nat.cast_zero, sub_zero] at hdvd
    have hp_dvd : (2 ^ p : ℤ) ∣ (2 ^ (k + 2) : ℕ) :=
      Int.natCast_dvd_natCast.mpr (pow_dvd_pow 2 (by omega))
    have hz : (coloredBinaryPartition (2 ^ k) n : ZMod (2 ^ p)) = 0 := by
      rw [← Int.cast_natCast (R := ZMod (2 ^ p)), ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact hp_dvd.trans (by simpa using hdvd)
    exact hn hz
  have hreg_tm : IsKRegular ℤ 2
      fun n : ℕ ↦ (TauCeti.thueMorseSign n : ZMod (2 ^ p)) :=
    (isKRegular_of_isAutomatic TauCeti.isAutomatic_thueMorseSign).comp_hom
      (Int.castAddHom (ZMod (2 ^ p)))
  have hreg_tmpow : IsKRegular ℤ 2
      fun n : ℕ ↦ PowerSeries.coeff n
        ((PowerSeries.mk fun j : ℕ ↦ (TauCeti.thueMorseSign j : ZMod (2 ^ p))) ^ d) :=
    hreg_tm.cauchyPow d
  have heq : (fun n : ℕ ↦ (coloredBinaryPartition m n : ZMod (2 ^ p))) =
      TauCeti.cauchyConv
        (fun n : ℕ ↦ (coloredBinaryPartition (2 ^ k) n : ZMod (2 ^ p)))
        (fun n : ℕ ↦ PowerSeries.coeff n
          ((PowerSeries.mk fun j : ℕ ↦ (TauCeti.thueMorseSign j : ZMod (2 ^ p))) ^ d)) := by
    have hser := coloredBinaryPartitionSeries_eq_mul_thueMorseSeries_pow (ZMod (2 ^ p)) m d
    rw [hmd] at hser
    funext n
    have hn := congrArg (PowerSeries.coeff n) hser
    rw [coeff_coloredBinaryPartitionSeries, PowerSeries.coeff_mul_eq_cauchyConv] at hn
    have h1 : (fun j ↦ (coloredBinaryPartitionSeries (ZMod (2 ^ p)) (2 ^ k)).coeff j) =
        fun j ↦ (coloredBinaryPartition (2 ^ k) j : ZMod (2 ^ p)) :=
      funext fun j ↦ by simp
    have h2 : (fun j ↦ (thueMorseSeries (ZMod (2 ^ p)) ^ d).coeff j) =
        fun j ↦ PowerSeries.coeff j
          ((PowerSeries.mk fun j : ℕ ↦ (TauCeti.thueMorseSign j : ZMod (2 ^ p))) ^ d) := by
      rw [thueMorseSeries_def]
    rw [hn, h1, h2]
  have hreg : IsKRegular ℤ 2
      fun n : ℕ ↦ (coloredBinaryPartition m n : ZMod (2 ^ p)) := by
    rw [heq]; exact hreg_b2k.cauchyConv hreg_tmpow
  have : NeZero (2 ^ p) := ⟨pow_ne_zero p two_ne_zero⟩
  exact hreg.isAutomatic_of_finite_target (by decide : 2 ≤ 2)

end PaperLib.NumberTheory
