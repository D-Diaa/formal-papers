module

public import PaperLib.Combinatorics.Enumerative.AssociatedStirling
public import PaperLib.Combinatorics.Enumerative.RBell
public import PaperLib.Combinatorics.Enumerative.RStirlingFirst
public import Mathlib.Data.Int.ModEq

import TauCeti.Order.Partition.Finpartition

/-!
# Integer-Indexed $r$-Bell Numbers, Generating Series, and Singleton-Free Partitions

This module extends Mező's and Carlitz's $r$-Bell numbers `Nat.rBell` from `ℕ` to arbitrary
integer indices `r : ℤ` via `Int.rBell`, establishes their binomial shift convolution, unit-index
and binomial successor recurrences, Carlitz transition formulas via `Nat.rStirlingSecond` and
`PaperLib.Nat.rStirlingFirst`, modulo-$p$ index periodicity, and formal exponential generating
series `PowerSeries.intRBellSeries` over arbitrary commutative `ℚ`-algebras, and proves the
combinatorial identification $V_n = B_{n, -1}$ equating singleton-free finite set partitions
(`Finpartition.IsSingletonFree`, `Nat.singletonFreePartitionCount`) with $(-1)$-Bell numbers.

## Main declarations

- `Int.rBell`, `Int.rBell_def`, `Int.rBell_zero_left`, `Int.rBell_ofNat`, `Int.rBell_zero_right`,
  `Int.rBell_one_right`: integer-indexed $r$-Bell numbers and boundary specializations.
- `Int.sum_choose_mul_rBell`, `Int.rBell_add_one_right`, `Int.rBell_succ_left`: binomial shift
  convolution and unit-index / binomial successor recurrences.
- `Int.rBell_add_left_eq_sum`, `Int.rBell_add_right_eq_sum`, `Int.rBell_add_modEq`,
  `Int.rBell_modEq_of_modEq`: Carlitz transition identities and modulo-$p$ index congruence.
- `PowerSeries.intRBellSeries`, `PowerSeries.intRBellSeries_def`,
  `PowerSeries.intRBellSeries_zero`, `PowerSeries.coeff_intRBellSeries`,
  `PowerSeries.intRBellSeries_ofNat`: formal exponential generating series for `Int.rBell`.
- `Finpartition.IsSingletonFree`, `Finpartition.isSingletonFree_def`,
  `Finpartition.instDecidablePredIsSingletonFree`, `Nat.singletonFreePartitionCount`,
  `Nat.singletonFreePartitionCount_def`, `Nat.singletonFreePartitionCount_zero`,
  `Nat.singletonFreePartitionCount_one`, `Nat.bell_eq_sum_choose_singletonFreePartitionCount`,
  `Nat.singletonFreePartitionCount_eq_rBell_neg_one`, `Finpartition.card_filter_isSingletonFree`:
  singleton-free finite set partitions and the identity $V_n = B_{n, -1}$.
- `Int.exists_rBell_witness`: concrete non-vacuity and separation witness.
-/

public section

open Finset

/-! ### 1. Integer-indexed $r$-Bell numbers and recurrences -/

namespace Int

/-- The integer-indexed $r$-Bell number
$B_{n, r} = \sum_{k=0}^{n} \binom{n}{k} B_k r^{n - k} \in \mathbb{Z}$, extending `Nat.rBell` to
all $r \in \mathbb{Z}$. -/
def rBell (n : ℕ) (r : ℤ) : ℤ :=
  ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (k.bell : ℤ) * r ^ (n - k)

/-- Definitional unfolding of `Int.rBell`. -/
theorem rBell_def (n : ℕ) (r : ℤ) :
    rBell n r = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * (k.bell : ℤ) * r ^ (n - k) := by
  rfl

/-- Base value $B_{0, r} = 1$ for every $r \in \mathbb{Z}$. -/
@[simp, grind =]
theorem rBell_zero_left (r : ℤ) : rBell 0 r = 1 := by
  simp [rBell_def]

/-- For $r \in \mathbb{N}$, `Int.rBell n (r : ℤ)` agrees with `(Nat.rBell r n : ℤ)`. -/
@[simp]
theorem rBell_ofNat (n r : ℕ) : rBell n (r : ℤ) = (Nat.rBell r n : ℤ) := by
  rw [rBell_def, Nat.rBell_eq_sum_choose_mul_bell, Nat.cast_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  push_cast
  ring

/-- At $r = 0$, $B_{n, 0} = B_n$. -/
@[simp]
theorem rBell_zero_right (n : ℕ) : rBell n 0 = (n.bell : ℤ) := by
  simpa using rBell_ofNat n 0

/-- At $r = 1$, $B_{n, 1} = B_{n + 1}$. -/
@[simp]
theorem rBell_one_right (n : ℕ) : rBell n 1 = ((n + 1).bell : ℤ) := by
  simpa using rBell_ofNat n 1

/-- Binomial shift identity
$\sum_{k=0}^{n} \binom{n}{k} B_{k, r} s^{n - k} = B_{n, r + s}$ for all $n \in \mathbb{N}$ and
$r, s \in \mathbb{Z}$. -/
theorem sum_choose_mul_rBell (n : ℕ) (r s : ℤ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * rBell k r * s ^ (n - k) =
      rBell n (r + s) := by
  simp_rw [rBell_def]
  have h1 :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) *
            (∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) * (j.bell : ℤ) * r ^ (k - j)) *
            s ^ (n - k) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (n + 1),
            (n.choose k : ℤ) * (k.choose j : ℤ) * (j.bell : ℤ) * r ^ (k - j) * s ^ (n - k) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.mul_sum, Finset.sum_mul]
    have hsub :
        ∑ j ∈ Finset.range (k + 1),
            (n.choose k : ℤ) * ((k.choose j : ℤ) * (j.bell : ℤ) * r ^ (k - j)) * s ^ (n - k) =
          ∑ j ∈ Finset.range (n + 1),
            (n.choose k : ℤ) * ((k.choose j : ℤ) * (j.bell : ℤ) * r ^ (k - j)) * s ^ (n - k) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjk ↦ ?_
      have hkj : k < j := by simp only [Finset.mem_range, not_lt] at hjk; omega
      simp [Nat.choose_eq_zero_of_lt hkj]
    rw [hsub]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hlow :
      ∑ k ∈ Finset.range j,
          (n.choose k : ℤ) * (k.choose j : ℤ) * (j.bell : ℤ) * r ^ (k - j) * s ^ (n - k) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, mul_zero, zero_mul,
        zero_mul, zero_mul]
  rw [(by omega : n + 1 = j + (n - j + 1)), Finset.sum_range_add, hlow, zero_add]
  have hbin :
      ∑ i ∈ Finset.range (n - j + 1),
          (n.choose (j + i) : ℤ) * ((j + i).choose j : ℤ) * (j.bell : ℤ) *
            r ^ (j + i - j) * s ^ (n - (j + i)) =
        (n.choose j : ℤ) * (j.bell : ℤ) *
          ∑ i ∈ Finset.range (n - j + 1),
            r ^ i * s ^ (n - j - i) * ((n - j).choose i : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hcm : n.choose (j + i) * (j + i).choose j = n.choose j * (n - j).choose i := by
      simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right j i) (n := n)
    have hcmz : (n.choose (j + i) : ℤ) * ((j + i).choose j : ℤ) =
        (n.choose j : ℤ) * ((n - j).choose i : ℤ) := by exact_mod_cast hcm
    rw [Nat.add_sub_cancel_left, (by omega : n - (j + i) = n - j - i), hcmz]
    ring
  rw [hbin, ← add_pow r s (n - j)]

/-- Unit-index shift recurrence $B_{n, r + 1} = B_{n + 1, r} - r B_{n, r}$ for all
$n \in \mathbb{N}$ and $r \in \mathbb{Z}$. -/
theorem rBell_add_one_right (n : ℕ) (r : ℤ) :
    rBell n (r + 1) = rBell (n + 1) r - r * rBell n r := by
  have hsplit :
      rBell (n + 1) r =
        ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * ((k + 1).bell : ℤ) * r ^ (n - k) +
          r * rBell n r := by
    rw [rBell_def, Finset.sum_range_succ' _ (n + 1), Nat.choose_zero_right, Nat.bell_zero,
      Nat.sub_zero, Nat.cast_one, mul_one, one_mul]
    have hstep :
        ∑ k ∈ Finset.range (n + 1),
            ((n + 1).choose (k + 1) : ℤ) * ((k + 1).bell : ℤ) * r ^ (n + 1 - (k + 1)) =
          ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * ((k + 1).bell : ℤ) * r ^ (n - k) +
            ∑ k ∈ Finset.range (n + 1),
              (n.choose (k + 1) : ℤ) * ((k + 1).bell : ℤ) * r ^ (n - k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.choose_succ_succ, Nat.succ_sub_succ_eq_sub, Nat.cast_add]
      ring
    have htail :
        r ^ (n + 1) +
            ∑ k ∈ Finset.range (n + 1),
              (n.choose (k + 1) : ℤ) * ((k + 1).bell : ℤ) * r ^ (n - k) =
          r * rBell n r := by
      rw [rBell_def, Finset.mul_sum]
      conv_rhs => rw [Finset.sum_range_succ']
      rw [Nat.choose_zero_right, Nat.bell_zero, Nat.sub_zero, Nat.cast_one, mul_one, one_mul,
        ← pow_succ', Finset.sum_range_succ _ n, Nat.choose_eq_zero_of_lt n.lt_succ_self,
        Nat.cast_zero, zero_mul, zero_mul, add_zero, add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [(by omega : n - k = (n - (k + 1)) + 1), pow_succ']
      ring
    rw [hstep, add_assoc, add_comm (∑ k ∈ Finset.range (n + 1),
      (n.choose (k + 1) : ℤ) * ((k + 1).bell : ℤ) * r ^ (n - k)), htail]
  have h1 :
      ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * ((k + 1).bell : ℤ) * r ^ (n - k) =
        rBell n (r + 1) := by
    have hshift := sum_choose_mul_rBell n 1 r
    rw [add_comm (1 : ℤ) r] at hshift
    simpa [rBell_one_right] using hshift
  linarith

/-- Binomial successor recurrence
$B_{n + 1, r} = \sum_{k=0}^{n} \binom{n}{k} B_{k, r} + r B_{n, r}$ for all $n \in \mathbb{N}$
and $r \in \mathbb{Z}$. -/
theorem rBell_succ_left (n : ℕ) (r : ℤ) :
    rBell (n + 1) r =
      (∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * rBell k r) + r * rBell n r := by
  have h1 : ∑ k ∈ Finset.range (n + 1), (n.choose k : ℤ) * rBell k r = rBell n (r + 1) := by
    simpa using sum_choose_mul_rBell n r 1
  linarith [rBell_add_one_right n r]

/-- First Carlitz transition identity:
$B_{n + m, r} = \sum_{k=0}^{m} \genfrac{\{}{\}}{0pt}{}{m + r}{k + r}_r B_{n, k + r}$ for all
$n, m, r \in \mathbb{N}$. -/
theorem rBell_add_left_eq_sum (n m r : ℕ) :
    rBell (n + m) (r : ℤ) =
      ∑ k ∈ Finset.range (m + 1),
        (Nat.rStirlingSecond r (m + r) (k + r) : ℤ) * rBell n ((k + r : ℕ) : ℤ) := by
  simp_rw [Nat.rStirlingSecond_add_add]
  induction m generalizing n with
  | zero => simp
  | succ m ih =>
    have hstep :
        rBell (n + (m + 1)) (r : ℤ) =
          ∑ k ∈ Finset.range (m + 1),
            (Nat.rStirlingSecondAux r m k : ℤ) *
              (rBell n ((k + 1 + r : ℕ) : ℤ) + ((k + r : ℕ) : ℤ) * rBell n ((k + r : ℕ) : ℤ)) := by
      rw [show n + (m + 1) = (n + 1) + m by omega, ih (n + 1)]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsucc : rBell (n + 1) ((k + r : ℕ) : ℤ) =
          rBell n ((k + 1 + r : ℕ) : ℤ) + ((k + r : ℕ) : ℤ) * rBell n ((k + r : ℕ) : ℤ) := by
        have h := rBell_add_one_right n ((k + r : ℕ) : ℤ)
        rw [show ((k + r : ℕ) : ℤ) + 1 = ((k + 1 + r : ℕ) : ℤ) by push_cast; ring] at h
        linarith
      rw [hsucc]
    rw [hstep]
    simp_rw [mul_add, Finset.sum_add_distrib]
    have hsplit1 :
        ∑ k ∈ Finset.range (m + 1),
            (Nat.rStirlingSecondAux r m k : ℤ) * rBell n ((k + 1 + r : ℕ) : ℤ) =
          (∑ k ∈ Finset.range m,
            (Nat.rStirlingSecondAux r m k : ℤ) * rBell n ((k + 1 + r : ℕ) : ℤ)) +
            (Nat.rStirlingSecondAux r m m : ℤ) * rBell n ((m + 1 + r : ℕ) : ℤ) :=
      Finset.sum_range_succ _ m
    have hsplit2 :
        ∑ k ∈ Finset.range (m + 1),
            (Nat.rStirlingSecondAux r m k : ℤ) *
              (((k + r : ℕ) : ℤ) * rBell n ((k + r : ℕ) : ℤ)) =
          ((r : ℤ) * (Nat.rStirlingSecondAux r m 0 : ℤ)) * rBell n (r : ℤ) +
            ∑ k ∈ Finset.range m,
              (((k + 1 + r : ℕ) : ℤ) * (Nat.rStirlingSecondAux r m (k + 1) : ℤ)) *
                rBell n ((k + 1 + r : ℕ) : ℤ) := by
      rw [Finset.sum_range_succ', zero_add, add_comm]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun k _ ↦ ?_
        ring
    rw [hsplit1, hsplit2, Finset.sum_range_succ _ (m + 1), Finset.sum_range_succ' _ m,
      Nat.rStirlingSecondAux_self, Nat.rStirlingSecondAux_self,
      Nat.rStirlingSecondAux_succ_zero, Nat.cast_mul, zero_add]
    have hmid :
        ∑ k ∈ Finset.range m,
            (Nat.rStirlingSecondAux r (m + 1) (k + 1) : ℤ) * rBell n ((k + 1 + r : ℕ) : ℤ) =
          (∑ k ∈ Finset.range m,
              (((k + 1 + r : ℕ) : ℤ) * (Nat.rStirlingSecondAux r m (k + 1) : ℤ)) *
                rBell n ((k + 1 + r : ℕ) : ℤ)) +
            ∑ k ∈ Finset.range m,
              (Nat.rStirlingSecondAux r m k : ℤ) * rBell n ((k + 1 + r : ℕ) : ℤ) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Nat.rStirlingSecondAux_succ_succ, Nat.cast_add, Nat.cast_mul, add_mul]
    rw [hmid]
    ring

/-- Second Carlitz transition identity:
$B_{n, r + m} = \sum_{k=0}^{m} (-1)^{m - k} \genfrac{[}{]}{0pt}{}{m + r}{k + r}_r B_{n + k, r}$
for all $n, m, r \in \mathbb{N}$. -/
theorem rBell_add_right_eq_sum (n m r : ℕ) :
    rBell n ((r + m : ℕ) : ℤ) =
      ∑ k ∈ Finset.range (m + 1),
        (-1 : ℤ) ^ (m - k) * (PaperLib.Nat.rStirlingFirst r (m + r) (k + r) : ℤ) *
          rBell (n + k) (r : ℤ) := by
  have hfwd : ∀ p ∈ Finset.Icc r (m + r),
      rBell (n + (p - r)) (r : ℤ) =
        ∑ j ∈ Finset.Icc r p, Nat.rStirlingSecond r p j • rBell n (j : ℤ) := by
    intro p hp
    have hrp : r ≤ p := (Finset.mem_Icc.1 hp).1
    rw [rBell_add_left_eq_sum n (p - r) r, show p - r + r = p by omega]
    refine Finset.sum_nbij' (· + r) (· - r) ?_ ?_ ?_ ?_ ?_
    · intro k hk
      have hkp : k ≤ p - r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      exact Finset.mem_Icc.2 ⟨Nat.le_add_left r k, by omega⟩
    · intro j hj
      obtain ⟨_, hjp⟩ := Finset.mem_Icc.1 hj
      exact Finset.mem_range.2 (by omega)
    · intro k _; exact Nat.add_sub_cancel k r
    · intro j hj; exact Nat.sub_add_cancel (Finset.mem_Icc.1 hj).1
    · intro k _; simp
  have hinv := (PaperLib.Nat.rStirling_inversion_iff (M := ℤ) r (m + r)
    (fun j ↦ rBell n (j : ℤ)) (fun j ↦ rBell (n + (j - r)) (r : ℤ))).1 hfwd
    (m + r) (Finset.mem_Icc.2 ⟨Nat.le_add_left r m, le_rfl⟩)
  rw [Nat.add_comm r m, hinv]
  refine Finset.sum_nbij' (· - r) (· + r) ?_ ?_ ?_ ?_ ?_
  · intro j hj
    obtain ⟨_, hjmr⟩ := Finset.mem_Icc.1 hj
    exact Finset.mem_range.2 (by omega)
  · intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact Finset.mem_Icc.2 ⟨Nat.le_add_left r k, by omega⟩
  · intro j hj; exact Nat.sub_add_cancel (Finset.mem_Icc.1 hj).1
  · intro k _; exact Nat.add_sub_cancel k r
  · intro j hj
    have hrj : r ≤ j := (Finset.mem_Icc.1 hj).1
    rw [PaperLib.Nat.signedRStirlingFirst_def, zsmul_eq_mul, Int.cast_id,
      show j - r + r = j by omega, show m + r - j = m - (j - r) by omega]

/-- Modulo-$p$ index periodicity of integer-indexed $r$-Bell numbers:
$B_{n, r + p} \equiv B_{n, r} \pmod{p}$ for every $p, n \in \mathbb{N}$ and $r \in \mathbb{Z}$. -/
theorem rBell_add_modEq (p n : ℕ) (r : ℤ) :
    rBell n (r + (p : ℤ)) ≡ rBell n r [ZMOD (p : ℤ)] := by
  rw [← sum_choose_mul_rBell n r (p : ℤ), Finset.sum_range_succ, Nat.choose_self, Nat.sub_self,
    pow_zero, Nat.cast_one, one_mul, mul_one, Int.modEq_iff_dvd, sub_add_cancel_right, dvd_neg]
  refine Finset.dvd_sum fun k hk ↦ ?_
  have hkn : k < n := Finset.mem_range.mp hk
  have hp : (p : ℤ) ∣ (p : ℤ) ^ (n - k) := dvd_pow_self (p : ℤ) (by omega)
  exact dvd_mul_of_dvd_right hp

/-- Congruence invariance in the integer index: if $r_1 \equiv r_2 \pmod{p}$, then
$B_{n, r_1} \equiv B_{n, r_2} \pmod{p}$. -/
theorem rBell_modEq_of_modEq {p : ℕ} (n : ℕ) {r₁ r₂ : ℤ} (h : r₁ ≡ r₂ [ZMOD (p : ℤ)]) :
    rBell n r₁ ≡ rBell n r₂ [ZMOD (p : ℤ)] := by
  rw [rBell_def, rBell_def]
  induction Finset.range (n + 1) using Finset.induction_on with
  | empty => simp
  | insert k s hk ih =>
    rw [Finset.sum_insert hk, Finset.sum_insert hk]
    exact ((h.pow (n - k)).mul_left _).add ih

end Int

/-! ### 2. Formal exponential generating series for integer-indexed $r$-Bell numbers -/

namespace PowerSeries

section IntRBellSeries

variable (R : Type*) [CommRing R] [Algebra ℚ R]

/-- The formal exponential generating series
$\mathcal{B}_r(X) = \exp(\exp(X) - 1)\,e^{r X} \in R\llbracket X \rrbracket$ of the integer-indexed
$r$-Bell numbers for arbitrary $r \in \mathbb{Z}$ over a commutative $\mathbb{Q}$-algebra $R$. -/
noncomputable def intRBellSeries (r : ℤ) : R⟦X⟧ :=
  (PowerSeries.exp R).subst (PowerSeries.exp R - 1) *
    PowerSeries.rescale (r : R) (PowerSeries.exp R)

variable {R}

/-- Definitional unfolding of `PowerSeries.intRBellSeries`. -/
theorem intRBellSeries_def (r : ℤ) :
    intRBellSeries R r =
      (PowerSeries.exp R).subst (PowerSeries.exp R - 1) *
        PowerSeries.rescale (r : R) (PowerSeries.exp R) := by
  rfl

/-- At $r = 0$, `intRBellSeries R 0` equals `(PowerSeries.exp R).subst (PowerSeries.exp R - 1)`. -/
@[simp]
theorem intRBellSeries_zero :
    intRBellSeries R 0 = (PowerSeries.exp R).subst (PowerSeries.exp R - 1) := by
  have h0 : PowerSeries.rescale (0 : R) (PowerSeries.exp R) = 1 := by
    ext n
    cases n <;> simp
  rw [intRBellSeries_def, Int.cast_zero, h0, mul_one]

private lemma coeff_subst_exp_exp_sub_one (n : ℕ) :
    coeff n ((PowerSeries.exp R).subst (PowerSeries.exp R - 1)) =
      algebraMap ℚ R ((n.bell : ℚ) / (n.factorial : ℚ)) := by
  have h := subst_exp_C_mul_exp_sub_one_eq_rBellSeries_zero (R := R) 1
  rw [map_one, one_mul] at h
  have hcoeff := congrArg (coeff n) h
  rw [coeff_rBellSeries, Combinatorics.rBellPoly_zero_left,
    Combinatorics.touchardBellPoly_one] at hcoeff
  rw [hcoeff, div_eq_inv_mul, map_mul, map_natCast, mul_comm]

/-- Coefficient extraction for `PowerSeries.intRBellSeries`:
$[X^n]\,\mathcal{B}_r(X) = B_{n, r} / n!$ for every $r \in \mathbb{Z}$ and $n \in \mathbb{N}$. -/
@[simp, grind =]
theorem coeff_intRBellSeries (r : ℤ) (n : ℕ) :
    coeff n (intRBellSeries R r) =
      algebraMap ℚ R ((Int.rBell n r : ℚ) / (n.factorial : ℚ)) := by
  rw [intRBellSeries_def, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    Int.rBell_def]
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Finset.sum_div, map_sum,
    coeff_subst_exp_exp_sub_one, coeff_rescale, coeff_exp]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hch := Nat.choose_mul_factorial_mul_factorial hkn
  have hr : (r : R) ^ (n - k) = algebraMap ℚ R ((r : ℚ) ^ (n - k)) := by simp
  rw [hr, ← map_mul, ← map_mul]
  congr 1
  have hkf : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hnkf : ((n - k).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hnf : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  have hchq : (n.choose k : ℚ) * (k.factorial : ℚ) * ((n - k).factorial : ℚ) =
      (n.factorial : ℚ) := by exact_mod_cast hch
  field_simp
  rw [← hchq]
  ring

/-- For $r \in \mathbb{N}$, `PowerSeries.intRBellSeries R (r : ℤ)` equals
`PowerSeries.rBellSeries r (1 : R)`. -/
theorem intRBellSeries_ofNat (r : ℕ) :
    intRBellSeries R (r : ℤ) = PowerSeries.rBellSeries r (1 : R) := by
  rw [intRBellSeries_def, Int.cast_natCast, mul_comm,
    ← rescale_exp_mul_subst_exp_eq_rBellSeries r (1 : R)]
  simp

end IntRBellSeries

end PowerSeries

/-! ### 3. Singleton-free set partitions ($V_n = B_{n, -1}$) -/

namespace Finpartition

section SingletonFree

variable {α : Type*} [DecidableEq α]

/-- A finite set partition is singleton-free if every block has cardinality at least $2$. -/
def IsSingletonFree {s : Finset α} (P : Finpartition s) : Prop :=
  ∀ B ∈ P.parts, 2 ≤ #B

/-- Definitional unfolding of `Finpartition.IsSingletonFree`. -/
theorem isSingletonFree_def {s : Finset α} (P : Finpartition s) :
    P.IsSingletonFree ↔ ∀ B ∈ P.parts, 2 ≤ #B :=
  Iff.rfl

instance instDecidablePredIsSingletonFree {s : Finset α} :
    DecidablePred (IsSingletonFree : Finpartition s → Prop) :=
  fun P ↦ decidable_of_iff (∀ B ∈ P.parts, 2 ≤ #B) (isSingletonFree_def P).symm

end SingletonFree

end Finpartition

namespace Nat

/-- The count $V_n = \sum_{k=0}^{n} S_2(n, k)$ of singleton-free set partitions of an $n$-element
set (also known as the $n$-th $2$-associated Bell number). -/
def singletonFreePartitionCount (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), stirlingSecondAssoc2 n k

/-- Definitional unfolding of `Nat.singletonFreePartitionCount`. -/
theorem singletonFreePartitionCount_def (n : ℕ) :
    singletonFreePartitionCount n = ∑ k ∈ Finset.range (n + 1), stirlingSecondAssoc2 n k := by
  rfl

/-- Base value $V_0 = 1$. -/
@[simp, grind =]
theorem singletonFreePartitionCount_zero : singletonFreePartitionCount 0 = 1 := by
  simp [singletonFreePartitionCount_def]

/-- Base value $V_1 = 0$. -/
@[simp, grind =]
theorem singletonFreePartitionCount_one : singletonFreePartitionCount 1 = 0 := by
  simp [singletonFreePartitionCount_def, Finset.sum_range_succ]

/-- Binomial convolution relating ordinary Bell numbers to singleton-free partition counts:
$B_n = \sum_{k=0}^{n} \binom{n}{k} V_k$. -/
theorem bell_eq_sum_choose_singletonFreePartitionCount (n : ℕ) :
    n.bell = ∑ k ∈ Finset.range (n + 1), n.choose k * singletonFreePartitionCount k := by
  rw [Nat.bell_eq_sum_stirlingSecond]
  have h1 :
      ∑ k ∈ Finset.range (n + 1), stirlingSecond n k =
        ∑ k ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (n + 1),
            if j ≤ k then n.choose j * stirlingSecondAssoc2 (n - j) (k - j) else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [stirlingSecond_eq_sum_choose_mul_stirlingSecondAssoc2]
    calc
      ∑ j ∈ Finset.range (k + 1), n.choose j * stirlingSecondAssoc2 (n - j) (k - j)
          = ∑ j ∈ Finset.range (k + 1),
              if j ≤ k then n.choose j * stirlingSecondAssoc2 (n - j) (k - j) else 0 :=
        Finset.sum_congr rfl fun j hj ↦
          (ite_eq_left_iff.mpr fun h ↦ absurd (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) h).symm
      _ = ∑ j ∈ Finset.range (n + 1),
            if j ≤ k then n.choose j * stirlingSecondAssoc2 (n - j) (k - j) else 0 := by
        refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjk ↦ ?_
        have hkj : ¬ j ≤ k := by simp only [Finset.mem_range, not_lt] at hjk; omega
        exact ite_eq_right_iff.mpr fun h ↦ absurd h hkj
  rw [h1, Finset.sum_comm]
  have h2 :
      ∑ j ∈ Finset.range (n + 1),
          ∑ k ∈ Finset.range (n + 1),
            (if j ≤ k then n.choose j * stirlingSecondAssoc2 (n - j) (k - j) else 0) =
        ∑ j ∈ Finset.range (n + 1), n.choose j * singletonFreePartitionCount (n - j) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [singletonFreePartitionCount_def, Finset.mul_sum,
      (by omega : n + 1 = j + (n - j + 1)), Finset.sum_range_add]
    have hlow :
        ∑ k ∈ Finset.range j,
            (if j ≤ k then n.choose j * stirlingSecondAssoc2 (n - j) (k - j) else 0) = 0 :=
      Finset.sum_eq_zero fun k hk ↦
        ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr (Finset.mem_range.mp hk))
    rw [hlow, zero_add]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (Nat.le_add_right j i) h, Nat.add_sub_cancel_left]
  rw [h2, ← Finset.sum_range_reflect (fun k ↦ n.choose k * singletonFreePartitionCount k) (n + 1)]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  simp [Nat.choose_symm hjn]

/-- Identification $V_n = B_{n, -1}$: the singleton-free partition count equals the $(-1)$-Bell
number for every $n \in \mathbb{N}$. -/
theorem singletonFreePartitionCount_eq_rBell_neg_one (n : ℕ) :
    (singletonFreePartitionCount n : ℤ) = Int.rBell n (-1) := by
  have hbin : ∀ m : ℕ, (m.bell : ℤ) =
      ∑ k ∈ Finset.range (m + 1), (m.choose k : ℤ) * (singletonFreePartitionCount k : ℤ) := by
    intro m
    exact_mod_cast bell_eq_sum_choose_singletonFreePartitionCount m
  rw [Int.rBell_def]
  simp_rw [hbin]
  have hexp :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) *
            (∑ j ∈ Finset.range (k + 1),
              (k.choose j : ℤ) * (singletonFreePartitionCount j : ℤ)) *
            (-1 : ℤ) ^ (n - k) =
        ∑ k ∈ Finset.range (n + 1),
          ∑ j ∈ Finset.range (n + 1),
            (n.choose k : ℤ) * (k.choose j : ℤ) * (-1 : ℤ) ^ (n - k) *
              (singletonFreePartitionCount j : ℤ) := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [Finset.mul_sum, Finset.sum_mul]
    have hsub :
        ∑ j ∈ Finset.range (k + 1),
            (n.choose k : ℤ) * ((k.choose j : ℤ) * (singletonFreePartitionCount j : ℤ)) *
              (-1 : ℤ) ^ (n - k) =
          ∑ j ∈ Finset.range (n + 1),
            (n.choose k : ℤ) * ((k.choose j : ℤ) * (singletonFreePartitionCount j : ℤ)) *
              (-1 : ℤ) ^ (n - k) := by
      refine Finset.sum_subset (Finset.range_mono (by omega)) fun j _ hjk ↦ ?_
      have hkj : k < j := by simp only [Finset.mem_range, not_lt] at hjk; omega
      simp [Nat.choose_eq_zero_of_lt hkj]
    rw [hsub]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hexp, Finset.sum_comm]
  have hcollapse : ∀ j ∈ Finset.range (n + 1),
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℤ) * (k.choose j : ℤ) * (-1 : ℤ) ^ (n - k) *
            (singletonFreePartitionCount j : ℤ) =
        (if j = n then 1 else 0) * (singletonFreePartitionCount j : ℤ) := by
    intro j hj
    have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rw [← Finset.sum_mul]
    congr 1
    rw [(by omega : n + 1 = j + (n - j + 1)), Finset.sum_range_add]
    have hlow :
        ∑ k ∈ Finset.range j,
          (n.choose k : ℤ) * (k.choose j : ℤ) * (-1 : ℤ) ^ (n - k) = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk), Nat.cast_zero, mul_zero, zero_mul]
    rw [hlow, zero_add]
    have hrew :
        ∑ i ∈ Finset.range (n - j + 1),
            (n.choose (j + i) : ℤ) * ((j + i).choose j : ℤ) * (-1 : ℤ) ^ (n - (j + i)) =
          (n.choose j : ℤ) *
            ∑ i ∈ Finset.range (n - j + 1),
              (1 : ℤ) ^ i * (-1 : ℤ) ^ (n - j - i) * ((n - j).choose i : ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hcm : n.choose (j + i) * (j + i).choose j = n.choose j * (n - j).choose i := by
        simpa [Nat.add_sub_cancel_left] using Nat.choose_mul (Nat.le_add_right j i) (n := n)
      have hcmz : (n.choose (j + i) : ℤ) * ((j + i).choose j : ℤ) =
          (n.choose j : ℤ) * ((n - j).choose i : ℤ) := by exact_mod_cast hcm
      rw [(by omega : n - (j + i) = n - j - i), hcmz, one_pow, one_mul]
      ring
    rw [hrew, ← add_pow (1 : ℤ) (-1 : ℤ) (n - j)]
    rcases eq_or_ne j n with rfl | hne
    · simp
    · simp [hne, zero_pow (by omega : n - j ≠ 0)]
  rw [Finset.sum_congr rfl hcollapse]
  simp [Finset.sum_ite_eq']

end Nat

/-- Combinatorial enumeration of singleton-free finite set partitions: for any `s : Finset α`, the
number of partitions of `s` having no singleton blocks equals
`Nat.singletonFreePartitionCount (#s)`. -/
theorem Finpartition.card_filter_isSingletonFree {α : Type*} [DecidableEq α] (s : Finset α) :
    #{P : Finpartition s | P.IsSingletonFree} = Nat.singletonFreePartitionCount (#s) := by
  have hrec : ∀ (n : ℕ) (s : Finset α), #s = n →
      #{P : Finpartition s | P.IsSingletonFree} = Nat.singletonFreePartitionCount n := by
    intro n
    refine Nat.strong_induction_on n fun n ih s hs ↦ ?_
    let singSet (P : Finpartition s) : Finset α := s.filter (fun x ↦ P.part x = {x})
    have hmaps : ∀ P ∈ (Finset.univ : Finset (Finpartition s)), singSet P ∈ s.powerset :=
      fun P _ ↦ Finset.mem_powerset.2 (Finset.filter_subset _ s)
    have hbell : Fintype.card (Finpartition s) =
        ∑ t ∈ s.powerset, #{P : Finpartition s | singSet P = t} := by
      rw [← Finset.card_univ, Finset.card_eq_sum_card_fiberwise hmaps]
    have hfiber : ∀ t ∈ s.powerset,
        #{P : Finpartition s | singSet P = t} =
          #{Q : Finpartition (s \ t) | Q.IsSingletonFree} := by
      intro t ht
      have hts : t ⊆ s := Finset.mem_powerset.1 ht
      have hsup : (s \ t) ⊔ t = s := Finset.sdiff_union_of_subset hts
      let mkP (Q : Finpartition (s \ t)) : Finpartition s :=
        { parts := Q.parts ∪ t.image ({·})
          supIndep := by
            rw [Finset.supIndep_iff_pairwiseDisjoint]
            intro A hA B hB hAB
            rw [Finset.mem_coe, Finset.mem_union] at hA hB
            rcases hA with hAQ | hAt <;> rcases hB with hBQ | hBt
            · exact Q.disjoint hAQ hBQ hAB
            · obtain ⟨b, hbt, rfl⟩ := Finset.mem_image.1 hBt
              exact Finset.disjoint_singleton_right.2 fun hbA ↦
                (Finset.mem_sdiff.1 (Q.le hAQ hbA)).2 hbt
            · obtain ⟨a, hat, rfl⟩ := Finset.mem_image.1 hAt
              exact Finset.disjoint_singleton_left.2 fun haB ↦
                (Finset.mem_sdiff.1 (Q.le hBQ haB)).2 hat
            · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hAt
              obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hBt
              exact Finset.disjoint_singleton.2 (fun h ↦ hAB (congrArg ({·}) h))
          sup_parts := by
            rw [Finset.sup_union, Q.sup_parts, Finset.sup_image, Function.id_comp]
            have hsing_sup : t.sup (fun x ↦ ({x} : Finset α)) = t := by
              ext x
              simp
            rw [hsing_sup, hsup]
          bot_notMem := by
            rw [Finset.bot_eq_empty, Finset.mem_union]
            rintro (h | h)
            · exact Q.bot_notMem h
            · obtain ⟨x, -, hx⟩ := Finset.mem_image.1 h
              exact Finset.singleton_ne_empty x hx }
      symm
      refine Finset.card_bij (fun Q _ ↦ mkP Q) ?_ ?_ ?_
      · intro Q hQ
        have hQsf : Q.IsSingletonFree := (Finset.mem_filter.1 hQ).2
        refine Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.ext fun x ↦ ?_⟩
        simp only [singSet, Finset.mem_filter]
        constructor
        · rintro ⟨hxs, hpx⟩
          by_contra hxt
          have hxst : x ∈ s \ t := Finset.mem_sdiff.2 ⟨hxs, hxt⟩
          have hmem : Q.part x ∈ (mkP Q).parts :=
            Finset.mem_union_left _ (Q.part_mem.2 hxst)
          have hpart : (mkP Q).part x = Q.part x := (mkP Q).part_eq_of_mem hmem (Q.mem_part hxst)
          have hge := (Finpartition.isSingletonFree_def Q).1 hQsf (Q.part x) (Q.part_mem.2 hxst)
          rw [← hpart, hpx, Finset.card_singleton] at hge
          omega
        · intro hxt
          refine ⟨hts hxt, (mkP Q).part_eq_of_mem ?_ (Finset.mem_singleton_self x)⟩
          exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ hxt)
      · intro Q₁ _ Q₂ _ hEq
        have hparts : Q₁.parts ∪ t.image ({·}) = Q₂.parts ∪ t.image ({·}) :=
          congrArg Finpartition.parts hEq
        have hdisjQ : ∀ (Q : Finpartition (s \ t)), Disjoint Q.parts (t.image ({·})) := by
          intro Q
          refine Finset.disjoint_left.2 fun B hBQ hBt ↦ ?_
          obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.1 hBt
          exact (Finset.mem_sdiff.1 (Q.le hBQ (Finset.mem_singleton_self x))).2 hxt
        refine Finpartition.ext (Finset.ext fun B ↦ ⟨fun hB ↦ ?_, fun hB ↦ ?_⟩)
        · have hmem : B ∈ Q₂.parts ∪ t.image ({·}) := hparts ▸ Finset.mem_union_left _ hB
          exact (Finset.mem_union.1 hmem).resolve_right (Finset.disjoint_left.1 (hdisjQ Q₁) hB)
        · have hmem : B ∈ Q₁.parts ∪ t.image ({·}) := hparts.symm ▸ Finset.mem_union_left _ hB
          exact (Finset.mem_union.1 hmem).resolve_right (Finset.disjoint_left.1 (hdisjQ Q₂) hB)
      · intro P hP
        have hPsing : singSet P = t := (Finset.mem_filter.1 hP).2
        have hmem_t : ∀ x ∈ t, {x} ∈ P.parts := by
          intro x hxt
          have hx := Finset.mem_filter.1 (hPsing.symm ▸ hxt)
          exact hx.2 ▸ P.part_mem.2 hx.1
        have hsub_st : ∀ B ∈ P.parts, B ∉ t.image ({·}) → B ⊆ s \ t := by
          intro B hB hBnt x hxB
          refine Finset.mem_sdiff.2 ⟨P.le hB hxB, fun hxt ↦ hBnt ?_⟩
          have hBeq : B = {x} := P.eq_of_mem_parts hB (hmem_t x hxt) hxB
            (Finset.mem_singleton_self x)
          exact hBeq ▸ Finset.mem_image_of_mem _ hxt
        let Q : Finpartition (s \ t) :=
          { parts := P.parts \ t.image ({·})
            supIndep := P.supIndep.subset Finset.sdiff_subset
            sup_parts := by
              ext x
              simp only [Finset.mem_sup, id_eq, Finset.mem_sdiff]
              constructor
              · rintro ⟨B, ⟨hB, hBnt⟩, hxB⟩
                exact Finset.mem_sdiff.1 (hsub_st B hB hBnt hxB)
              · rintro ⟨hxs, hxt⟩
                refine ⟨P.part x, ⟨P.part_mem.2 hxs, fun hmem ↦ ?_⟩, P.mem_part hxs⟩
                obtain ⟨y, hyt, hy⟩ := Finset.mem_image.1 hmem
                have hxy : x = y := Finset.mem_singleton.1 (hy ▸ P.mem_part hxs)
                exact hxt (hxy ▸ hyt)
            bot_notMem := fun h ↦ P.bot_notMem (Finset.sdiff_subset h) }
        have hQsf : Q.IsSingletonFree := by
          rw [Finpartition.isSingletonFree_def]
          intro B hB
          obtain ⟨hBP, hBnt⟩ := Finset.mem_sdiff.1 hB
          have hpos : 0 < #B := Finset.card_pos.2 (P.nonempty_of_mem_parts hBP)
          by_contra hlt
          have hcard1 : #B = 1 := by omega
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 hcard1
          have hxs : x ∈ s := P.le hBP (Finset.mem_singleton_self x)
          have hpx : P.part x = {x} := P.part_eq_of_mem hBP (Finset.mem_singleton_self x)
          have hxt : x ∈ t := hPsing ▸ Finset.mem_filter.2 ⟨hxs, hpx⟩
          exact hBnt (Finset.mem_image_of_mem _ hxt)
        refine ⟨Q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hQsf⟩, Finpartition.ext ?_⟩
        ext B
        simp only [mkP, Q, Finset.mem_union, Finset.mem_sdiff]
        constructor
        · rintro (⟨hB, _⟩ | hBt)
          · exact hB
          · obtain ⟨x, hxt, rfl⟩ := Finset.mem_image.1 hBt
            exact hmem_t x hxt
        · intro hB
          by_cases hBt : B ∈ t.image ({·})
          · exact Or.inr hBt
          · exact Or.inl ⟨hB, hBt⟩
    have hsplit_bell :
        n.bell =
          #{P : Finpartition s | P.IsSingletonFree} +
            ∑ j ∈ Finset.Ico 1 (n + 1), n.choose j * Nat.singletonFreePartitionCount (n - j) := by
      have hbell' : n.bell = ∑ t ∈ s.powerset, #{Q : Finpartition (s \ t) | Q.IsSingletonFree} := by
        rw [← hs, ← Finpartition.card_finpartition s, hbell]
        exact Finset.sum_congr rfl hfiber
      have hconst : ∀ t ∈ s.powerset, t ≠ ∅ →
          #{Q : Finpartition (s \ t) | Q.IsSingletonFree} =
            Nat.singletonFreePartitionCount (n - #t) := by
        intro t ht hne
        have hts : t ⊆ s := Finset.mem_powerset.1 ht
        have htle : #t ≤ n := hs ▸ Finset.card_le_card hts
        have htpos : 0 < #t := Finset.card_pos.2 (Finset.nonempty_iff_ne_empty.2 hne)
        have hcard_st : #(s \ t) = n - #t := by rw [Finset.card_sdiff_of_subset hts, hs]
        exact ih (n - #t) (by omega) (s \ t) hcard_st
      rw [hbell', ← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s), Finset.sdiff_empty]
      congr 1
      have hsum_er :
          ∑ t ∈ s.powerset.erase ∅, #{Q : Finpartition (s \ t) | Q.IsSingletonFree} =
            ∑ t ∈ s.powerset.erase ∅, Nat.singletonFreePartitionCount (n - #t) :=
        Finset.sum_congr rfl fun t ht ↦
          hconst t (Finset.mem_of_mem_erase ht) (Finset.ne_of_mem_erase ht)
      rw [hsum_er]
      have hfull := Finset.sum_powerset_apply_card (x := s)
        (f := fun j ↦ Nat.singletonFreePartitionCount (n - j))
      rw [← Finset.add_sum_erase _ _ (Finset.empty_mem_powerset s), Finset.card_empty,
        hs, Nat.sub_zero, Finset.sum_range_succ'] at hfull
      simp only [Nat.choose_zero_right, Nat.sub_zero, one_mul, smul_eq_mul] at hfull
      have hico :
          ∑ k ∈ Finset.range n, n.choose (k + 1) * Nat.singletonFreePartitionCount (n - (k + 1)) =
            ∑ j ∈ Finset.Ico 1 (n + 1), n.choose j * Nat.singletonFreePartitionCount (n - j) := by
        rw [Finset.sum_Ico_eq_sum_range]
        simp only [Nat.add_sub_cancel]
        refine Finset.sum_congr rfl fun k _ ↦ by rw [Nat.add_comm 1 k]
      omega
    have hnat_bell :
        n.bell =
          Nat.singletonFreePartitionCount n +
            ∑ j ∈ Finset.Ico 1 (n + 1), n.choose j * Nat.singletonFreePartitionCount (n - j) := by
      rw [Nat.bell_eq_sum_choose_singletonFreePartitionCount,
        ← Finset.sum_range_reflect (fun k ↦ n.choose k * Nat.singletonFreePartitionCount k) (n + 1),
        Finset.sum_range_succ']
      simp only [Nat.add_sub_cancel, Nat.sub_zero, Nat.choose_self, one_mul]
      rw [add_comm]
      congr 1
      rw [Finset.sum_Ico_eq_sum_range]
      simp only [Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      have hkn : k < n := Finset.mem_range.mp hk
      rw [Nat.add_comm 1 k, Nat.choose_symm (by omega : k + 1 ≤ n)]
    omega
  exact hrec (#s) s rfl

/-! ### 4. Non-vacuity and sharpness witness -/

/-- Non-vacuity and sharpness witness for `Int.rBell` and `Finpartition.IsSingletonFree`: verifies
$B_{3, 1} = B_4 = 15$, $B_{4, -1} = V_4 = 4$, and exhibits both a singleton-free partition (`⊤`)
and a partition containing a singleton (`⊥`) of `Fin 3`. -/
theorem Int.exists_rBell_witness :
    Int.rBell 3 1 = 15 ∧
      Int.rBell 4 (-1) = 4 ∧
      #{P : Finpartition (Finset.univ : Finset (Fin 4)) | P.IsSingletonFree} = 4 ∧
      (⊤ : Finpartition (Finset.univ : Finset (Fin 3))).IsSingletonFree ∧
      ¬ (⊥ : Finpartition (Finset.univ : Finset (Fin 3))).IsSingletonFree := by
  have hB31 : Int.rBell 3 1 = 15 := by
    rw [Int.rBell_one_right]
    have h4 : Nat.bell 4 = 15 := by
      rw [Nat.bell_eq_sum_stirlingSecond]
      decide
    exact_mod_cast h4
  have hV4 : Nat.singletonFreePartitionCount 4 = 4 := by
    simp only [Nat.singletonFreePartitionCount_def, Finset.sum_range_succ, Finset.sum_range_zero,
      zero_add, Nat.stirlingSecondAssoc2_succ_zero, Nat.stirlingSecondAssoc2_add_two_succ,
      Nat.stirlingSecondAssoc2_one_succ, Nat.stirlingSecondAssoc2_zero_zero,
      Nat.stirlingSecondAssoc2_zero_succ]
  refine ⟨hB31, ?_, ?_, ?_, ?_⟩
  · rw [← Nat.singletonFreePartitionCount_eq_rBell_neg_one, hV4]
    rfl
  · rw [Finpartition.card_filter_isSingletonFree, Finset.card_univ, Fintype.card_fin, hV4]
  · rw [Finpartition.isSingletonFree_def]
    intro B hB
    rw [Finpartition.parts_top (Finset.univ_nonempty.ne_empty), Finset.mem_singleton] at hB
    subst hB
    decide
  · rw [Finpartition.isSingletonFree_def]
    intro h
    have h0 : ({(0 : Fin 3)} : Finset (Fin 3)) ∈
        (⊥ : Finpartition (Finset.univ : Finset (Fin 3))).parts :=
      Finpartition.mem_bot_iff.2 ⟨0, Finset.mem_univ 0, rfl⟩
    have hle := h {(0 : Fin 3)} h0
    simp at hle
