module

public import PaperLib.Combinatorics.Enumerative.BellPolynomial
public import PaperLib.Combinatorics.Enumerative.ExponentialBell
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Power-Type Generating Series, Hsu Bell Coefficients, and Uniform Asymptotics

This module develops Hsu's power-type Bell coefficients $B_{n, j}(\varphi)$ associated with a
formal power series $\varphi(X) = \sum_{m \ge 0} \varphi_m X^m$ over an arbitrary commutative
$\mathbb{Q}$-algebra $R$, defined for $0 \le j \le n$ by
$$B_{n, j}(\varphi) = \frac{1}{(n - j)!} \widehat{B}_{n, n - j}(\varphi_1, \varphi_2, \dots),$$
together with their partition-multiplicity expansion, the exact finite descending-factorial
representation of $[X^n] \varphi(X)^k$ when $\varphi(0) = 1$, fixed-order asymptotic expansions
as $k \to \infty$, and the uniform Hsu--Chu coefficient bound and asymptotic expansion in the
regime $n(k) = o(\sqrt{k})$.

## Main declarations

- `PowerSeries.hsuBellCoeff`, `PowerSeries.hsuBellCoeff_def`, `PowerSeries.hsuBellCoeff_of_le`,
  `PowerSeries.hsuBellCoeff_eq_zero_of_lt`, `PowerSeries.hsuBellCoeff_zero_zero`,
  `PowerSeries.hsuBellCoeff_self_succ`, `PowerSeries.hsuBellCoeff_congr`,
  `PowerSeries.map_hsuBellCoeff`: core definition, support congruence, vanishing, and base change.
- `PowerSeries.hsuBellCoeff_zero`, `PowerSeries.hsuBellCoeff_one`,
  `PowerSeries.hsuBellCoeff_two`, `PowerSeries.hsuBellCoeff_three`: explicit low-order formulas.
- `PowerSeries.hsuBellCoeff_eq_sum_piAntidiag`: partition-multiplicity expansion via
  `Combinatorics.incompleteBellPoly_eq_sum_piAntidiag`.
- `PowerSeries.coeff_pow_eq_sum_descFactorial_mul_hsuBellCoeff`,
  `PowerSeries.coeff_pow_div_descFactorial_eq_sum`: exact finite power-type expansions of
  $[X^n] \varphi(X)^k$.
- `PowerSeries.isLittleO_coeff_pow_div_descFactorial_sub_sum`: fixed-$n$ asymptotic expansion.
- `PowerSeries.abs_hsuBellCoeff_le_of_const`, `PowerSeries.abs_hsuBellCoeff_le`,
  `PowerSeries.isLittleO_coeff_pow_div_descFactorial_of_sqrt`,
  `PowerSeries.isLittleO_coeff_pow_div_descFactorial_zero_of_sqrt`,
  `PowerSeries.isEquivalent_coeff_pow_div_descFactorial_of_sqrt`: Hsu--Chu uniform coefficient
  bound and uniform asymptotic expansion for $n(k) = o(\sqrt{k})$.
- `PowerSeries.hsuBellCoeff_exp`, `PowerSeries.exists_hsuBellCoeff_witness`: Stirling
  evaluation on $\exp(X)$ and non-vacuity witnesses on $\mathbb{Q}$ and $\mathbb{R}$.
-/

public section

open Finset
open scoped Asymptotics Topology

namespace PowerSeries

/-! ### Hsu Bell coefficients and basic API -/

section Basic

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Hsu's power-type Bell coefficient $B_{n, j}(\varphi)$ of a formal power series $\varphi$ over
a commutative $\mathbb{Q}$-algebra $R$, defined for $j \le n$ by
$\frac{1}{(n - j)!} \widehat{B}_{n, n - j}([X^1]\varphi, [X^2]\varphi, \dots)$ and $0$ for
$n < j$. -/
noncomputable def hsuBellCoeff (φ : R⟦X⟧) (n j : ℕ) : R :=
  if j ≤ n then
    algebraMap ℚ R (1 / ((n - j).factorial : ℚ)) *
      ordBellPoly n (n - j) (fun m ↦ coeff m φ)
  else 0

/-- Definitional unfolding of `PowerSeries.hsuBellCoeff`. -/
theorem hsuBellCoeff_def (φ : R⟦X⟧) (n j : ℕ) :
    hsuBellCoeff φ n j =
      if j ≤ n then
        algebraMap ℚ R (1 / ((n - j).factorial : ℚ)) *
          ordBellPoly n (n - j) (fun m ↦ coeff m φ)
      else 0 := by rfl

/-- Evaluation of `PowerSeries.hsuBellCoeff` in the nontrivial range $j \le n$. -/
theorem hsuBellCoeff_of_le (φ : R⟦X⟧) {n j : ℕ} (h : j ≤ n) :
    hsuBellCoeff φ n j =
      algebraMap ℚ R (1 / ((n - j).factorial : ℚ)) *
        ordBellPoly n (n - j) (fun m ↦ coeff m φ) := by
  rw [hsuBellCoeff_def]; exact ite_eq_left_iff.mpr fun hn ↦ absurd h hn

/-- Vanishing above the diagonal: $B_{n, j}(\varphi) = 0$ whenever $n < j$. -/
@[simp] theorem hsuBellCoeff_eq_zero_of_lt (φ : R⟦X⟧) {n j : ℕ} (h : n < j) :
    hsuBellCoeff φ n j = 0 := by
  rw [hsuBellCoeff_def]; exact ite_eq_right_iff.mpr fun hn ↦ absurd h (Nat.not_lt_of_ge hn)

/-- Base value $B_{0, 0}(\varphi) = 1$. -/
@[simp] theorem hsuBellCoeff_zero_zero (φ : R⟦X⟧) : hsuBellCoeff φ 0 0 = 1 := by
  simp [hsuBellCoeff_def]

/-- Diagonal vanishing for positive indices: $B_{n + 1, n + 1}(\varphi) = 0$. -/
@[simp] theorem hsuBellCoeff_self_succ (φ : R⟦X⟧) (n : ℕ) :
    hsuBellCoeff φ (n + 1) (n + 1) = 0 := by
  simp [hsuBellCoeff_def]

/-- Support congruence: $B_{n, j}(\varphi)$ depends only on $[X^m]\varphi$ for $1 \le m \le n$. -/
theorem hsuBellCoeff_congr {φ ψ : R⟦X⟧} {n : ℕ} (j : ℕ)
    (h : ∀ m, 1 ≤ m → m ≤ n → coeff m φ = coeff m ψ) :
    hsuBellCoeff φ n j = hsuBellCoeff ψ n j := by
  rw [hsuBellCoeff_def, hsuBellCoeff_def]
  split_ifs
  · rw [ordBellPoly_congr h]
  · rfl

/-- Compatibility of `PowerSeries.hsuBellCoeff` with commutative $\mathbb{Q}$-algebra
homomorphisms. -/
@[simp] theorem map_hsuBellCoeff {S : Type*} [CommRing S] [Algebra ℚ S]
    (f : R →+* S) (φ : R⟦X⟧) (n j : ℕ) :
    f (hsuBellCoeff φ n j) = hsuBellCoeff (PowerSeries.map f φ) n j := by
  rw [hsuBellCoeff_def, hsuBellCoeff_def]
  split_ifs
  · rw [map_mul, RingHom.map_rat_algebraMap, map_ordBellPoly]; simp only [coeff_map]
  · exact map_zero f

omit [Algebra ℚ R] in
private lemma ordBellPoly_coeff_eq_sum_shift (φ : R⟦X⟧) {n j : ℕ} (hj : j ≤ n) :
    ordBellPoly n (n - j) (fun m ↦ coeff m φ) =
      ∑ s ∈ Finset.range (j + 1),
        ((n - j).choose s : R) * coeff 1 φ ^ (n - j - s) *
          ordBellPoly j s (fun m ↦ coeff (m + 1) φ) := by
  let ψ : R⟦X⟧ := PowerSeries.mk fun m ↦ if m = 0 then 0 else coeff m φ
  let ξ : R⟦X⟧ := PowerSeries.mk fun m ↦ coeff (m + 1) φ
  let hshift : R⟦X⟧ := PowerSeries.mk fun m ↦ if m = 0 then 0 else coeff (m + 1) φ
  have hψ0 : constantCoeff ψ = 0 := by simp [ψ]
  have hh0 : constantCoeff hshift = 0 := by simp [hshift]
  have hψ_eq : ψ = X * ξ := by
    ext m; cases m with | zero => simp [ψ] | succ m => simp [ψ, ξ, coeff_succ_X_mul]
  have hξ_eq : ξ = hshift + C (coeff 1 φ) := by ext m; cases m <;> simp [ξ, hshift]
  have hord : ordBellPoly n (n - j) (fun m ↦ coeff m φ) = coeff n (ψ ^ (n - j)) := by
    rw [coeff_pow_of_constantCoeff_eq_zero hψ0]
    exact ordBellPoly_congr fun m hm1 _ ↦ by simp [ψ, Nat.ne_of_gt hm1]
  have hshift_coeff : coeff n (X ^ (n - j) * ξ ^ (n - j)) = coeff j (ξ ^ (n - j)) := by
    have hc := coeff_X_pow_mul (ξ ^ (n - j)) (n - j) j
    rwa [show j + (n - j) = n by omega] at hc
  rw [hord, hψ_eq, mul_pow, hshift_coeff, hξ_eq, add_pow, map_sum]
  have hterm : ∀ s ∈ Finset.range (n - j + 1),
      coeff j (hshift ^ s * C (coeff 1 φ) ^ (n - j - s) * ((n - j).choose s : R⟦X⟧)) =
        ((n - j).choose s : R) * coeff 1 φ ^ (n - j - s) *
          ordBellPoly j s (fun m ↦ coeff (m + 1) φ) := fun s _ ↦ by
    have hc : C (coeff 1 φ) ^ (n - j - s) * ((n - j).choose s : R⟦X⟧) =
        C (((n - j).choose s : R) * coeff 1 φ ^ (n - j - s)) := by
      rw [← map_pow, ← map_natCast C, ← map_mul, mul_comm]
    rw [mul_assoc, hc, mul_comm (hshift ^ s), coeff_C_mul,
      coeff_pow_of_constantCoeff_eq_zero hh0]
    congr 1; exact ordBellPoly_congr fun m hm1 _ ↦ by simp [hshift, Nat.ne_of_gt hm1]
  rw [Finset.sum_congr rfl hterm]
  let F : ℕ → R := fun s ↦ ((n - j).choose s : R) * coeff 1 φ ^ (n - j - s) *
    ordBellPoly j s (fun m ↦ coeff (m + 1) φ)
  change ∑ s ∈ Finset.range (n - j + 1), F s = ∑ s ∈ Finset.range (j + 1), F s
  have hsub1 : ∑ s ∈ Finset.range (n - j + 1), F s =
      ∑ s ∈ Finset.range (min (n - j) j + 1), F s := by
    symm; refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))) ?_
    intro s hs hsnot; rw [Finset.mem_range] at hs hsnot
    simp [F, ordBellPoly_eq_zero_of_lt (by omega : j < s)]
  have hsub2 : ∑ s ∈ Finset.range (j + 1), F s =
      ∑ s ∈ Finset.range (min (n - j) j + 1), F s := by
    symm; refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))) ?_
    intro s hs hsnot; rw [Finset.mem_range] at hs hsnot
    simp [F, Nat.choose_eq_zero_of_lt (by omega : n - j < s)]
  exact hsub1.trans hsub2.symm

private lemma div_factorial_mul_choose_eq {k s : ℕ} (hs : s ≤ k) :
    (1 / (k.factorial : ℚ)) * (k.choose s : ℚ) =
      1 / ((s.factorial : ℚ) * ((k - s).factorial : ℚ)) := by
  have hch : (k.choose s : ℚ) * (s.factorial : ℚ) * ((k - s).factorial : ℚ) =
      (k.factorial : ℚ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hs
  have hk0 : (k.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hs0 : (s.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hks0 : ((k - s).factorial : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (k - s))
  field_simp; linarith

/-- Explicit evaluation at $j = 0$: $B_{n, 0}(\varphi) = \frac{1}{n!} \varphi_1^n$. -/
theorem hsuBellCoeff_zero (φ : R⟦X⟧) (n : ℕ) :
    hsuBellCoeff φ n 0 = algebraMap ℚ R (1 / (n.factorial : ℚ)) * coeff 1 φ ^ n := by
  rw [hsuBellCoeff_of_le φ (Nat.zero_le n), Nat.sub_zero, ordBellPoly_self]

/-- Explicit evaluation at $j = 1$ for $n \ge 2$:
$B_{n, 1}(\varphi) = \frac{1}{(n - 2)!} \varphi_1^{n - 2} \varphi_2$. -/
theorem hsuBellCoeff_one (φ : R⟦X⟧) {n : ℕ} (hn : 2 ≤ n) :
    hsuBellCoeff φ n 1 =
      algebraMap ℚ R (1 / ((n - 2).factorial : ℚ)) * coeff 1 φ ^ (n - 2) * coeff 2 φ := by
  rw [hsuBellCoeff_of_le φ (by omega), ordBellPoly_coeff_eq_sum_shift φ (by omega),
    Finset.sum_range_succ, Finset.sum_range_one, ordBellPoly_succ_zero, mul_zero, zero_add,
    ordBellPoly_one le_rfl, show n - 1 - 1 = n - 2 by omega, show (1 + 1 : ℕ) = 2 from rfl]
  have hq : algebraMap ℚ R (1 / ((n - 1).factorial : ℚ)) * ((n - 1).choose 1 : R) =
      algebraMap ℚ R (1 / ((n - 2).factorial : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, div_factorial_mul_choose_eq (by omega)]
    congr 1; simp [show n - 1 - 1 = n - 2 by omega]
  linear_combination (coeff 1 φ ^ (n - 2) * coeff 2 φ) * hq

/-- Explicit evaluation at $j = 2$ for $n \ge 4$:
$B_{n, 2}(\varphi) = \frac{1}{(n - 3)!} \varphi_1^{n - 3} \varphi_3 +
\frac{1}{2 (n - 4)!} \varphi_1^{n - 4} \varphi_2^2$. -/
theorem hsuBellCoeff_two (φ : R⟦X⟧) {n : ℕ} (hn : 4 ≤ n) :
    hsuBellCoeff φ n 2 =
      algebraMap ℚ R (1 / ((n - 3).factorial : ℚ)) * coeff 1 φ ^ (n - 3) * coeff 3 φ +
      algebraMap ℚ R (1 / (2 * ((n - 4).factorial : ℚ))) *
        coeff 1 φ ^ (n - 4) * coeff 2 φ ^ 2 := by
  rw [hsuBellCoeff_of_le φ (by omega), ordBellPoly_coeff_eq_sum_shift φ (by omega),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    ordBellPoly_succ_zero, mul_zero, zero_add, ordBellPoly_two_one, ordBellPoly_two_two,
    show n - 2 - 1 = n - 3 by omega, show n - 2 - 2 = n - 4 by omega,
    show (2 + 1 : ℕ) = 3 from rfl, show (1 + 1 : ℕ) = 2 from rfl]
  have hq1 : algebraMap ℚ R (1 / ((n - 2).factorial : ℚ)) * ((n - 2).choose 1 : R) =
      algebraMap ℚ R (1 / ((n - 3).factorial : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, div_factorial_mul_choose_eq (by omega)]
    congr 1; simp [show n - 2 - 1 = n - 3 by omega]
  have hq2 : algebraMap ℚ R (1 / ((n - 2).factorial : ℚ)) * ((n - 2).choose 2 : R) =
      algebraMap ℚ R (1 / (2 * ((n - 4).factorial : ℚ))) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, div_factorial_mul_choose_eq (by omega)]
    norm_num [Nat.factorial]; rw [show n - 2 - 2 = n - 4 by omega]
  linear_combination
    (coeff 1 φ ^ (n - 3) * coeff 3 φ) * hq1 + (coeff 1 φ ^ (n - 4) * coeff 2 φ ^ 2) * hq2

/-- Explicit evaluation at $j = 3$ for $n \ge 6$:
$B_{n, 3}(\varphi) = \frac{1}{(n - 4)!} \varphi_1^{n - 4} \varphi_4 +
\frac{1}{(n - 5)!} \varphi_1^{n - 5} \varphi_2 \varphi_3 +
\frac{1}{6 (n - 6)!} \varphi_1^{n - 6} \varphi_2^3$. -/
theorem hsuBellCoeff_three (φ : R⟦X⟧) {n : ℕ} (hn : 6 ≤ n) :
    hsuBellCoeff φ n 3 =
      algebraMap ℚ R (1 / ((n - 4).factorial : ℚ)) * coeff 1 φ ^ (n - 4) * coeff 4 φ +
      algebraMap ℚ R (1 / ((n - 5).factorial : ℚ)) * coeff 1 φ ^ (n - 5) *
        coeff 2 φ * coeff 3 φ +
      algebraMap ℚ R (1 / (6 * ((n - 6).factorial : ℚ))) *
        coeff 1 φ ^ (n - 6) * coeff 2 φ ^ 3 := by
  rw [hsuBellCoeff_of_le φ (by omega), ordBellPoly_coeff_eq_sum_shift φ (by omega),
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    ordBellPoly_succ_zero, mul_zero, zero_add, ordBellPoly_three_one, ordBellPoly_three_two,
    ordBellPoly_three_three, show n - 3 - 1 = n - 4 by omega,
    show n - 3 - 2 = n - 5 by omega, show n - 3 - 3 = n - 6 by omega]
  have hq1 : algebraMap ℚ R (1 / ((n - 3).factorial : ℚ)) * ((n - 3).choose 1 : R) =
      algebraMap ℚ R (1 / ((n - 4).factorial : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, div_factorial_mul_choose_eq (by omega)]
    congr 1; simp [show n - 3 - 1 = n - 4 by omega]
  have hq2 : algebraMap ℚ R (1 / ((n - 3).factorial : ℚ)) * ((n - 3).choose 2 : R) * 2 =
      algebraMap ℚ R (1 / ((n - 5).factorial : ℚ)) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, div_factorial_mul_choose_eq (by omega),
      ← map_ofNat (algebraMap ℚ R) 2, ← map_mul]
    congr 1; norm_num [Nat.factorial]; rw [show n - 3 - 2 = n - 5 by omega]; ring
  have hq3 : algebraMap ℚ R (1 / ((n - 3).factorial : ℚ)) * ((n - 3).choose 3 : R) =
      algebraMap ℚ R (1 / (6 * ((n - 6).factorial : ℚ))) := by
    rw [← map_natCast (algebraMap ℚ R), ← map_mul, div_factorial_mul_choose_eq (by omega)]
    norm_num [Nat.factorial]; rw [show n - 3 - 3 = n - 6 by omega]
  linear_combination
    (coeff 1 φ ^ (n - 4) * coeff 4 φ) * hq1 +
    (coeff 1 φ ^ (n - 5) * coeff 2 φ * coeff 3 φ) * hq2 +
    (coeff 1 φ ^ (n - 6) * coeff 2 φ ^ 3) * hq3

end Basic

/-! ### Partition-multiplicity characterization -/

section PartitionMultiplicity

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- Partition-multiplicity characterization of `PowerSeries.hsuBellCoeff`: for $j \le n$,
$$B_{n, j}(\varphi) = \sum_{\substack{l : \{1, \dots, n\} \to \mathbb{N} \\
  \sum l_i = n - j,\; \sum i l_i = n}} \prod_{i=1}^{n} \frac{\varphi_i^{l_i}}{l_i!}.$$ -/
theorem hsuBellCoeff_eq_sum_piAntidiag (φ : R⟦X⟧) {n j : ℕ} (hj : j ≤ n) :
    hsuBellCoeff φ n j =
      ∑ l ∈ (Finset.piAntidiag (Finset.Icc 1 n) (n - j)).filter
          (fun l ↦ ∑ i ∈ Finset.Icc 1 n, i * l i = n),
        ∏ i ∈ Finset.Icc 1 n,
          coeff i φ ^ l i * algebraMap ℚ R (1 / ((l i).factorial : ℚ)) := by
  rcases eq_or_lt_of_le hj with rfl | hlt
  · cases j with
    | zero =>
      simp only [hsuBellCoeff_zero_zero, Nat.sub_self,
        Finset.Icc_eq_empty_of_lt (by decide : 1 > 0), Finset.piAntidiag_empty_zero,
        Finset.filter_singleton, Finset.sum_empty, ↓reduceIte, Finset.sum_singleton,
        Finset.prod_empty]
    | succ m =>
      rw [hsuBellCoeff_self_succ, Finset.sum_eq_zero]
      intro l hl; simp only [Nat.sub_self, Finset.mem_filter, Finset.mem_piAntidiag] at hl
      exfalso
      have hl0 : ∀ i ∈ Finset.Icc 1 (m + 1), l i = 0 := fun i hi ↦
        Nat.eq_zero_of_le_zero (hl.1.1 ▸ Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi)
      have hzero : ∑ i ∈ Finset.Icc 1 (m + 1), i * l i = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by simp [hl0 i hi]
      omega
  · let x : ℕ → R := fun m ↦ algebraMap ℚ R (m.factorial : ℚ) * coeff m φ
    have hbell := Combinatorics.incompleteBellPoly_eq_sum_piAntidiag
      (n := n) (k := n - j) (M := n) (Nat.sub_le n j) (by omega) x
    have hLHS : algebraMap ℚ R ((n.factorial : ℚ)⁻¹) *
        Combinatorics.incompleteBellPoly n (n - j) x = hsuBellCoeff φ n j := by
      rw [Combinatorics.incompleteBellPoly_def, ← mul_assoc, ← map_mul, hsuBellCoeff_of_le φ hj]
      have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
      rw [show (n.factorial : ℚ)⁻¹ * ((n.factorial : ℚ) / ((n - j).factorial : ℚ)) =
          1 / ((n - j).factorial : ℚ) by field_simp]
      congr 1; refine ordBellPoly_congr fun m _ _ ↦ ?_
      have hm0 : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
      dsimp only [x]; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hm0, map_one, one_mul]
    rw [← hLHS, hbell, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hq_fac : (n.factorial : ℚ)⁻¹ *
        ((n.factorial : ℚ) / ∏ i ∈ Finset.Icc 1 n, ((l i).factorial : ℚ)) =
        ∏ i ∈ Finset.Icc 1 n, (1 / ((l i).factorial : ℚ)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
      have hp0 : ∏ i ∈ Finset.Icc 1 n, ((l i).factorial : ℚ) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (l i))
      field_simp
    have hprod_x :
        ∏ i ∈ Finset.Icc 1 n, (algebraMap ℚ R ((i.factorial : ℚ)⁻¹) * x i) ^ l i =
          ∏ i ∈ Finset.Icc 1 n, coeff i φ ^ l i :=
      Finset.prod_congr rfl fun i _ ↦ by
        have hi0 : (i.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero i)
        dsimp only [x]; rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hi0, map_one, one_mul]
    rw [← mul_assoc, ← map_mul, hq_fac, map_prod, hprod_x, mul_comm, ← Finset.prod_mul_distrib]

end PartitionMultiplicity

/-! ### Exact finite power-type expansions -/

section FiniteExpansion

/-- Exact finite expansion of $[X^n]\varphi(X)^k$ for a series $\varphi$ with constant term
$1$ over any commutative $\mathbb{Q}$-algebra $R$:
$$[X^n] \varphi(X)^k = \sum_{j = 0}^{n} k^{\underline{n - j}}\, B_{n, j}(\varphi).$$ -/
theorem coeff_pow_eq_sum_descFactorial_mul_hsuBellCoeff {R : Type*} [CommRing R] [Algebra ℚ R]
    {φ : R⟦X⟧} (hφ : constantCoeff φ = 1) (n k : ℕ) :
    coeff n (φ ^ k) =
      ∑ j ∈ Finset.range (n + 1), (Nat.descFactorial k (n - j) : R) * hsuBellCoeff φ n j := by
  let ψ : R⟦X⟧ := φ - 1
  have hψ0 : constantCoeff ψ = 0 := by simp [ψ, hφ]
  have hpow_coeff : coeff n (φ ^ k) =
      ∑ r ∈ Finset.range (k + 1), (k.choose r : R) * ordBellPoly n r (fun m ↦ coeff m φ) := by
    rw [show φ = ψ + 1 by simp [ψ], add_pow, map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [one_pow, mul_one, mul_comm, ← map_natCast C, coeff_C_mul,
      coeff_pow_of_constantCoeff_eq_zero hψ0]
    congr 1; exact ordBellPoly_congr fun m hm1 _ ↦ by simp [ψ, coeff_one, Nat.ne_of_gt hm1]
  rw [hpow_coeff]
  let G : ℕ → R := fun r ↦ (k.choose r : R) * ordBellPoly n r (fun m ↦ coeff m φ)
  change ∑ r ∈ Finset.range (k + 1), G r = _
  have hcut1 : ∑ r ∈ Finset.range (k + 1), G r = ∑ r ∈ Finset.range (min k n + 1), G r := by
    symm; refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_left _ _))) ?_
    intro r hr hrnot; rw [Finset.mem_range] at hr hrnot
    simp [G, ordBellPoly_eq_zero_of_lt (by omega : n < r)]
  have hcut2 : ∑ r ∈ Finset.range (n + 1), G r = ∑ r ∈ Finset.range (min k n + 1), G r := by
    symm; refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (min_le_right _ _))) ?_
    intro r hr hrnot; rw [Finset.mem_range] at hr hrnot
    simp [G, Nat.choose_eq_zero_of_lt (by omega : k < r)]
  rw [hcut1, ← hcut2, ← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [show n + 1 - 1 - j = n - j by omega, hsuBellCoeff_of_le φ hjn]
  dsimp only [G]
  have hdesc : (Nat.descFactorial k (n - j) : R) *
      algebraMap ℚ R (1 / ((n - j).factorial : ℚ)) = (k.choose (n - j) : R) := by
    rw [Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul, mul_comm ((n - j).factorial : R),
      mul_assoc]
    have hfac0 : ((n - j).factorial : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - j))
    have h1 : ((n - j).factorial : R) * algebraMap ℚ R (1 / ((n - j).factorial : ℚ)) = 1 := by
      rw [← map_natCast (algebraMap ℚ R), ← map_mul, mul_one_div_cancel hfac0, map_one]
    rw [h1, mul_one]
  rw [← mul_assoc, hdesc]

/-- Descending-factorial normalized expansion over a field of characteristic zero: for $n \le k$
and $\varphi(0) = 1$,
$$\frac{[X^n] \varphi(X)^k}{k^{\underline{n}}}
  = \sum_{j = 0}^{n} \frac{B_{n, j}(\varphi)}{(k - n + j)^{\underline{j}}}.$$ -/
theorem coeff_pow_div_descFactorial_eq_sum {R : Type*} [Field R] [CharZero R]
    {φ : R⟦X⟧} (hφ : constantCoeff φ = 1) {n k : ℕ} (hnk : n ≤ k) :
    coeff n (φ ^ k) / (Nat.descFactorial k n : R) =
      ∑ j ∈ Finset.range (n + 1),
        hsuBellCoeff φ n j / (Nat.descFactorial (k - n + j) j : R) := by
  rw [coeff_pow_eq_sum_descFactorial_mul_hsuBellCoeff hφ n k, div_eq_mul_inv, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hdesc_nat :
      Nat.descFactorial (k - n + j) j * Nat.descFactorial k (n - j) = Nat.descFactorial k n := by
    have hmul := Nat.descFactorial_mul_descFactorial (n := k) (Nat.sub_le n j)
    rwa [show k - (n - j) = k - n + j by omega, show n - (n - j) = j by omega] at hmul
  have hkn_ne : (Nat.descFactorial k n : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hnk).ne'
  have hknj_ne : (Nat.descFactorial (k - n + j) j : R) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  have hmulR : (Nat.descFactorial (k - n + j) j : R) * (Nat.descFactorial k (n - j) : R) =
      (Nat.descFactorial k n : R) := by exact_mod_cast hdesc_nat
  rw [← div_eq_mul_inv, div_eq_div_iff hkn_ne hknj_ne]
  linear_combination (hsuBellCoeff φ n j) * hmulR

end FiniteExpansion

/-! ### Fixed-order asymptotic expansion -/

section FixedAsymptotic

private lemma tendsto_descFactorial_sub_atTop (n j m : ℕ) (hmj : m < j) :
    Filter.Tendsto (fun k : ℕ ↦ ((Nat.descFactorial (k - n + j) (j - m) : ℕ) : ℝ))
      Filter.atTop Filter.atTop := by
  refine Filter.tendsto_atTop_atTop.mpr fun B ↦ ?_
  obtain ⟨K, hK⟩ := exists_nat_ge B
  refine ⟨n + K, fun k hk ↦ ?_⟩
  have hdesc_ge : k - n + m + 1 ≤ Nat.descFactorial (k - n + j) (j - m) := by
    have hsplit : Nat.descFactorial (k - n + j) (j - m) =
        (k - n + m + 1) * Nat.descFactorial (k - n + j) (j - m - 1) := by
      have hsucc := Nat.descFactorial_succ (k - n + j) (j - m - 1)
      rwa [show j - m - 1 + 1 = j - m by omega,
        show k - n + j - (j - m - 1) = k - n + m + 1 by omega] at hsucc
    have hpos2 : 1 ≤ Nat.descFactorial (k - n + j) (j - m - 1) :=
      Nat.descFactorial_pos.mpr (by omega)
    nlinarith
  exact hK.trans (by exact_mod_cast (show K ≤ Nat.descFactorial (k - n + j) (j - m) by omega))

/-- Fixed-$n$ asymptotic expansion of $[X^n] \varphi(X)^k / k^{\underline{n}}$ as $k \to \infty$:
for any $m \le n$ with $B_{n, m}(\varphi) \ne 0$,
$$\frac{[X^n]\varphi(X)^k}{k^{\underline{n}}} -
  \sum_{j = 0}^{m} \frac{B_{n, j}(\varphi)}{(k - n + j)^{\underline{j}}}
  = o\!\left(\frac{B_{n, m}(\varphi)}{(k - n + m)^{\underline{m}}}\right).$$ -/
theorem isLittleO_coeff_pow_div_descFactorial_sub_sum {φ : ℝ⟦X⟧} (hφ : constantCoeff φ = 1)
    (n m : ℕ) (hmn : m ≤ n) (hm : hsuBellCoeff φ n m ≠ 0) :
    (fun k : ℕ ↦ coeff n (φ ^ k) / (Nat.descFactorial k n : ℝ) -
      ∑ j ∈ Finset.range (m + 1),
        hsuBellCoeff φ n j / (Nat.descFactorial (k - n + j) j : ℝ)) =o[Filter.atTop]
      (fun k : ℕ ↦ hsuBellCoeff φ n m / (Nat.descFactorial (k - n + m) m : ℝ)) := by
  have hsub_eq :
      (∑ j ∈ Finset.Icc (m + 1) n, fun k : ℕ ↦
        hsuBellCoeff φ n j / (Nat.descFactorial (k - n + j) j : ℝ)) =ᶠ[Filter.atTop]
      (fun k : ℕ ↦ coeff n (φ ^ k) / (Nat.descFactorial k n : ℝ) -
        ∑ j ∈ Finset.range (m + 1),
          hsuBellCoeff φ n j / (Nat.descFactorial (k - n + j) j : ℝ)) := by
    filter_upwards [Filter.eventually_ge_atTop n] with k hnk
    rw [Finset.sum_apply, coeff_pow_div_descFactorial_eq_sum hφ hnk]
    have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) n) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2; omega
    have hunion : Finset.range (m + 1) ∪ Finset.Icc (m + 1) n = Finset.range (n + 1) := by
      ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
    rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  refine Asymptotics.IsLittleO.congr' (Asymptotics.IsLittleO.sum fun j hj ↦ ?_) hsub_eq
    Filter.EventuallyEq.rfl
  rw [Finset.mem_Icc] at hj
  have htend : Filter.Tendsto
      (fun k : ℕ ↦ (hsuBellCoeff φ n j / (Nat.descFactorial (k - n + j) j : ℝ)) /
        (hsuBellCoeff φ n m / (Nat.descFactorial (k - n + m) m : ℝ)))
      Filter.atTop (𝓝 0) := by
    have hcongr :
        (fun k : ℕ ↦ (hsuBellCoeff φ n j / (Nat.descFactorial (k - n + j) j : ℝ)) /
          (hsuBellCoeff φ n m / (Nat.descFactorial (k - n + m) m : ℝ))) =ᶠ[Filter.atTop]
        (fun k : ℕ ↦ (hsuBellCoeff φ n j / hsuBellCoeff φ n m) *
          ((Nat.descFactorial (k - n + j) (j - m) : ℕ) : ℝ)⁻¹) := by
      filter_upwards [Filter.eventually_ge_atTop n] with k hnk
      have hdesc_nat : Nat.descFactorial (k - n + m) m * Nat.descFactorial (k - n + j) (j - m) =
          Nat.descFactorial (k - n + j) j := by
        have hmul := Nat.descFactorial_mul_descFactorial (n := k - n + j)
          (show j - m ≤ j by omega)
        rwa [show k - n + j - (j - m) = k - n + m by omega,
          show j - (j - m) = m by omega] at hmul
      have hmulR : (Nat.descFactorial (k - n + m) m : ℝ) *
          (Nat.descFactorial (k - n + j) (j - m) : ℝ) =
          (Nat.descFactorial (k - n + j) j : ℝ) := by exact_mod_cast hdesc_nat
      have hm_ne : (Nat.descFactorial (k - n + m) m : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
      have hjm_ne : (Nat.descFactorial (k - n + j) (j - m) : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
      rw [← hmulR]; field_simp [hm, hm_ne, hjm_ne]
    refine Filter.Tendsto.congr' hcongr.symm ?_
    have hinv := tendsto_inv_atTop_zero.comp (tendsto_descFactorial_sub_atTop n j m (by omega))
    simpa using hinv.const_mul (hsuBellCoeff φ n j / hsuBellCoeff φ n m)
  refine Asymptotics.isLittleO_of_tendsto' ?_ htend
  filter_upwards [Filter.eventually_ge_atTop n] with k hnk hzero
  have hm_ne : (Nat.descFactorial (k - n + m) m : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (by omega)).ne'
  exact absurd (div_ne_zero hm hm_ne) (not_not.mpr hzero)

end FixedAsymptotic

/-! ### Uniform Hsu--Chu coefficient bound and `n(k) = o(√k)` asymptotics -/

section UniformAsymptotic

private lemma ordBellPoly_abs_shift_le {φ : ℝ⟦X⟧} {C : ℝ} (hC : 1 ≤ C)
    (hφ : ∀ i, 1 ≤ i → |coeff i φ| ≤ C ^ i) {j s : ℕ} (hj : 1 ≤ j) (hs : 1 ≤ s) :
    |ordBellPoly j s (fun m ↦ coeff (m + 1) φ)| ≤
      C ^ (2 * j) * ((j - 1).choose (s - 1) : ℝ) := by
  by_cases hsj : s ≤ j
  · have hC0 : 0 ≤ C := by linarith
    have hx_bd : ∀ m, 1 ≤ m → m ≤ j →
        0 ≤ |coeff (m + 1) φ| ∧ |coeff (m + 1) φ| ≤ C * (C ^ m * 1) := fun m _ _ ↦
      ⟨abs_nonneg _, by simpa [pow_succ', mul_one] using hφ (m + 1) (by omega)⟩
    calc |ordBellPoly j s (fun m ↦ coeff (m + 1) φ)|
          ≤ ordBellPoly j s (fun m ↦ |coeff (m + 1) φ|) := abs_ordBellPoly_le j s _
      _ ≤ ordBellPoly j s (fun m ↦ C * (C ^ m * (1 : ℝ))) := ordBellPoly_le_of_le hx_bd
      _ = C ^ (j + s) * ((j - 1).choose (s - 1) : ℝ) := by
            rw [ordBellPoly_smul, ordBellPoly_pow_mul, ordBellPoly_const_one hj hs,
              ← mul_assoc, ← pow_add, add_comm s j]
      _ ≤ C ^ (2 * j) * ((j - 1).choose (s - 1) : ℝ) := by gcongr; omega
  · rw [ordBellPoly_eq_zero_of_lt (Nat.lt_of_not_ge hsj), abs_zero]; positivity

private lemma factorial_inv_choose_le {n j s : ℕ} (hjn : j ≤ n) (hjs : s ≤ j)
    (hsnj : s ≤ n - j) :
    (((n - j).choose s : ℝ) / ((n - j).factorial : ℝ)) ≤
      ((n : ℝ) ^ (2 * j)) / ((n.factorial : ℝ) * (j.factorial : ℝ)) := by
  have h1 : (n - j - s).factorial * Nat.descFactorial n (j + s) = n.factorial := by
    rw [show n - j - s = n - (j + s) by omega]; exact Nat.factorial_mul_descFactorial (by omega)
  have h2 : s.factorial * Nat.descFactorial j (j - s) = j.factorial := by
    have h := Nat.factorial_mul_descFactorial (n := j) (k := j - s) (by omega)
    rwa [show j - (j - s) = s by omega] at h
  have hch := Nat.choose_mul_factorial_mul_factorial hsnj
  have hdesc_prod : Nat.descFactorial n (j + s) * Nat.descFactorial j (j - s) ≤ n ^ (2 * j) :=
    (Nat.mul_le_mul (Nat.descFactorial_le_pow n _)
      ((Nat.descFactorial_le_pow j _).trans (Nat.pow_le_pow_left hjn _))).trans_eq
      (by rw [← pow_add, show j + s + (j - s) = 2 * j by omega])
  have hnat_eq : (n - j).choose s * n.factorial * j.factorial =
      (n - j).factorial * (Nat.descFactorial n (j + s) * Nat.descFactorial j (j - s)) := by
    calc (n - j).choose s * n.factorial * j.factorial
          = ((n - j).choose s * s.factorial * (n - j - s).factorial) *
              (Nat.descFactorial n (j + s) * Nat.descFactorial j (j - s)) := by
            rw [← h1, ← h2]; ring
      _ = _ := by rw [hch]
  have hle_real : ((n - j).choose s : ℝ) * ((n.factorial : ℝ) * (j.factorial : ℝ)) ≤
      ((n : ℝ) ^ (2 * j)) * ((n - j).factorial : ℝ) := by
    have hcast : ((n - j).choose s * n.factorial * j.factorial : ℝ) ≤
        ((n - j).factorial * n ^ (2 * j) : ℝ) := by
      exact_mod_cast hnat_eq ▸ Nat.mul_le_mul_left _ hdesc_prod
    linarith
  exact (div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos (n - j)))
    (mul_pos (Nat.cast_pos.mpr (Nat.factorial_pos n))
      (Nat.cast_pos.mpr (Nat.factorial_pos j)))).mpr hle_real

/-- Explicit Hsu--Chu uniform upper bound for `PowerSeries.hsuBellCoeff`: if `1 ≤ C`,
`coeff 1 φ ≠ 0`, and `|coeff i φ| ≤ C ^ i` for all `i ≥ 1`, then with
$K = (4 C / \min(1, |\varphi_1|))^2 + 1$, every $j \le n$ satisfies
$$|B_{n, j}(\varphi)| \le \frac{|\varphi_1|^n}{n!} \frac{(K n^2)^j}{j!}.$$ -/
theorem abs_hsuBellCoeff_le_of_const {φ : ℝ⟦X⟧} {C : ℝ} (hC : 1 ≤ C)
    (h1 : coeff 1 φ ≠ 0) (hφ : ∀ i, 1 ≤ i → |coeff i φ| ≤ C ^ i) (n j : ℕ) (hjn : j ≤ n) :
    |hsuBellCoeff φ n j| ≤
      (|coeff 1 φ| ^ n / (n.factorial : ℝ)) *
        ((((4 * C / min 1 |coeff 1 φ|) ^ 2 + 1) * (n : ℝ) ^ 2) ^ j) / (j.factorial : ℝ) := by
  set a₁ : ℝ := |coeff 1 φ|; set m₁ : ℝ := min 1 a₁; set K : ℝ := (4 * C / m₁) ^ 2 + 1
  have ha₁_pos : 0 < a₁ := abs_pos.mpr h1
  have hm₁_pos : 0 < m₁ := lt_min zero_lt_one ha₁_pos
  cases j with
  | zero =>
    rw [hsuBellCoeff_zero, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
      abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 1 / (n.factorial : ℝ) by positivity)]
    simp only [Nat.factorial_zero, Nat.cast_one, div_one, pow_zero, mul_one, one_div_mul_eq_div]
    exact le_rfl
  | succ j' =>
    set j : ℕ := j' + 1
    by_cases heq : j = n
    · subst heq
      rw [show hsuBellCoeff φ (j' + 1) (j' + 1) = 0 from hsuBellCoeff_self_succ φ j', abs_zero]
      positivity
    rw [hsuBellCoeff_of_le φ hjn, ordBellPoly_coeff_eq_sum_shift φ hjn,
      eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, Finset.mul_sum]
    have htri :
        |∑ s ∈ Finset.range (j + 1), (1 / ((n - j).factorial : ℝ)) *
          (((n - j).choose s : ℝ) * coeff 1 φ ^ (n - j - s) *
            ordBellPoly j s (fun m ↦ coeff (m + 1) φ))| ≤
        ∑ s ∈ Finset.Icc 1 (min (n - j) j), ((n - j).choose s : ℝ) / ((n - j).factorial : ℝ) *
          a₁ ^ (n - j - s) * |ordBellPoly j s (fun m ↦ coeff (m + 1) φ)| := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos j),
        show Finset.Ico 1 (j + 1) = Finset.Icc 1 j by ext; simp [Finset.mem_Ico, Finset.mem_Icc],
        show j = j' + 1 from rfl, ordBellPoly_succ_zero, mul_zero, mul_zero, abs_zero, zero_add,
        ← Finset.sum_subset (Finset.Icc_subset_Icc_right (min_le_right _ _))]
      · refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [abs_mul, abs_mul, abs_mul, abs_pow,
          abs_of_nonneg (show (0 : ℝ) ≤ 1 / ((n - j).factorial : ℝ) by positivity),
          abs_of_nonneg (Nat.cast_nonneg _)]
        exact le_of_eq (by ring)
      · intro s hs hsnot; rw [Finset.mem_Icc] at hs hsnot
        rw [Nat.choose_eq_zero_of_lt (by dsimp only [j] at *; omega)]; simp
    have hterm_bd : ∀ s ∈ Finset.Icc 1 (min (n - j) j),
        ((n - j).choose s : ℝ) / ((n - j).factorial : ℝ) * a₁ ^ (n - j - s) *
          |ordBellPoly j s (fun m ↦ coeff (m + 1) φ)| ≤
        ((a₁ ^ n / (n.factorial : ℝ)) * ((n : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
          (C / m₁) ^ (2 * j)) * ((j - 1).choose (s - 1) : ℝ) := fun s hs ↦ by
      rw [Finset.mem_Icc] at hs
      have hfac_bd := factorial_inv_choose_le hjn (le_trans hs.2 (min_le_right _ _))
        (le_trans hs.2 (min_le_left _ _))
      have hbell_bd := ordBellPoly_abs_shift_le hC hφ (Nat.succ_pos j') hs.1
      have ha_bd : a₁ ^ (n - j - s) ≤ a₁ ^ n / m₁ ^ (2 * j) := by
        have ha_eq : a₁ ^ (n - j - s) = a₁ ^ n / a₁ ^ (j + s) := by
          rw [eq_div_iff (pow_ne_zero _ ha₁_pos.ne'), ← pow_add,
            show n - j - s + (j + s) = n by have := le_trans hs.2 (min_le_left _ _); omega]
        have hm_pow : m₁ ^ (2 * j) ≤ a₁ ^ (j + s) :=
          (pow_le_pow_of_le_one hm₁_pos.le (min_le_left 1 a₁)
            (by have := le_trans hs.2 (min_le_right _ _); omega)).trans
            (pow_le_pow_left₀ hm₁_pos.le (min_le_right 1 a₁) _)
        exact ha_eq ▸ div_le_div_of_nonneg_left (pow_nonneg ha₁_pos.le n)
          (pow_pos hm₁_pos _) hm_pow
      have hmul1 :
          ((n - j).choose s : ℝ) / ((n - j).factorial : ℝ) * a₁ ^ (n - j - s) *
            |ordBellPoly j s (fun m ↦ coeff (m + 1) φ)| ≤
          ((n : ℝ) ^ (2 * j) / ((n.factorial : ℝ) * (j.factorial : ℝ))) *
            (a₁ ^ n / m₁ ^ (2 * j)) * (C ^ (2 * j) * ((j - 1).choose (s - 1) : ℝ)) := by gcongr
      exact hmul1.trans (le_of_eq (by rw [div_pow]; ring))
    have hchoose_sum :
        ∑ s ∈ Finset.Icc 1 (min (n - j) j), ((j - 1).choose (s - 1) : ℝ) ≤ (2 : ℝ) ^ j := by
      have hsub :
          ∑ s ∈ Finset.Icc 1 (min (n - j) j), ((j - 1).choose (s - 1) : ℝ) ≤
            ∑ s ∈ Finset.Icc 1 j, ((j - 1).choose (s - 1) : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (min_le_right _ _))
          fun _ _ _ ↦ Nat.cast_nonneg _
      have hshift : ∑ s ∈ Finset.Icc 1 j, ((j - 1).choose (s - 1) : ℝ) =
          ∑ r ∈ Finset.range j, ((j - 1).choose r : ℝ) := by
        refine Finset.sum_bij (fun s _ ↦ s - 1)
          (fun s hs ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hs; omega))
          (fun s₁ hs₁ s₂ hs₂ heq ↦ by rw [Finset.mem_Icc] at hs₁ hs₂; omega)
          (fun r hr ↦ ⟨r + 1, Finset.mem_Icc.mpr
            ⟨Nat.succ_pos _, by rw [Finset.mem_range] at hr; omega⟩, by omega⟩)
          fun _ _ ↦ rfl
      have hpow2 : ∑ r ∈ Finset.range j, ((j - 1).choose r : ℝ) = (2 : ℝ) ^ (j - 1) := by
        rw [show j - 1 = j' from rfl, show j = j' + 1 from rfl]
        exact_mod_cast Nat.sum_range_choose j'
      exact hsub.trans (by rw [hshift, hpow2]; gcongr <;> [norm_num; omega])
    have hK_bd : (C / m₁) ^ (2 * j) * (2 : ℝ) ^ j ≤ K ^ j := by
      have hbase : (C / m₁) ^ 2 * 2 ≤ K := by
        have h1 : (C / m₁) ^ 2 * 2 ≤ (4 * C / m₁) ^ 2 := by
          rw [show 4 * C / m₁ = 4 * (C / m₁) by ring, mul_pow]; nlinarith [sq_nonneg (C / m₁)]
        linarith
      calc (C / m₁) ^ (2 * j) * (2 : ℝ) ^ j = ((C / m₁) ^ 2 * 2) ^ j := by
            rw [mul_pow, ← pow_mul, mul_comm 2 j]
        _ ≤ K ^ j := pow_le_pow_left₀ (by positivity) hbase j
    calc |∑ s ∈ Finset.range (j + 1), (1 / ((n - j).factorial : ℝ)) *
            (((n - j).choose s : ℝ) * coeff 1 φ ^ (n - j - s) *
              ordBellPoly j s (fun m ↦ coeff (m + 1) φ))|
          ≤ ∑ s ∈ Finset.Icc 1 (min (n - j) j), ((a₁ ^ n / (n.factorial : ℝ)) *
              ((n : ℝ) ^ (2 * j) / (j.factorial : ℝ)) * (C / m₁) ^ (2 * j)) *
              ((j - 1).choose (s - 1) : ℝ) := htri.trans (Finset.sum_le_sum hterm_bd)
      _ = (a₁ ^ n / (n.factorial : ℝ)) * ((n : ℝ) ^ (2 * j) / (j.factorial : ℝ)) *
            ((C / m₁) ^ (2 * j) * ∑ s ∈ Finset.Icc 1 (min (n - j) j),
              ((j - 1).choose (s - 1) : ℝ)) := by rw [← Finset.mul_sum]; ring
      _ ≤ (a₁ ^ n / (n.factorial : ℝ)) * ((n : ℝ) ^ (2 * j) / (j.factorial : ℝ)) * K ^ j := by
            have h1 := mul_le_mul_of_nonneg_left hchoose_sum (by positivity :
              0 ≤ (C / m₁) ^ (2 * j))
            exact mul_le_mul_of_nonneg_left (h1.trans hK_bd) (by positivity)
      _ = (a₁ ^ n / (n.factorial : ℝ)) * (K * (n : ℝ) ^ 2) ^ j / (j.factorial : ℝ) := by
            rw [mul_pow, ← pow_mul, mul_comm 2 j]; ring

/-- Existential Hsu--Chu uniform upper bound for `PowerSeries.hsuBellCoeff`: if `1 ≤ C`,
`coeff 1 φ ≠ 0`, and `|coeff i φ| ≤ C ^ i` for all `i ≥ 1`, then there exists `K > 0` such that
for all `j ≤ n`,
$$|B_{n, j}(\varphi)| \le \frac{|\varphi_1|^n}{n!} \frac{(K n^2)^j}{j!}.$$ -/
theorem abs_hsuBellCoeff_le {φ : ℝ⟦X⟧} {C : ℝ} (hC : 1 ≤ C)
    (h1 : coeff 1 φ ≠ 0) (hφ : ∀ i, 1 ≤ i → |coeff i φ| ≤ C ^ i) :
    ∃ K : ℝ, 0 < K ∧ ∀ n j : ℕ, j ≤ n →
      |hsuBellCoeff φ n j| ≤
        (|coeff 1 φ| ^ n / (n.factorial : ℝ)) * (K * (n : ℝ) ^ 2) ^ j / (j.factorial : ℝ) :=
  ⟨(4 * C / min 1 |coeff 1 φ|) ^ 2 + 1, by positivity,
    fun n j hjn ↦ abs_hsuBellCoeff_le_of_const hC h1 hφ n j hjn⟩

private lemma tendsto_sq_div_of_isLittleO_sqrt {n : ℕ → ℕ}
    (hn : (fun k : ℕ ↦ (n k : ℝ)) =o[Filter.atTop] (fun k : ℕ ↦ Real.sqrt (k : ℝ))) :
    Filter.Tendsto (fun k : ℕ ↦ (n k : ℝ) ^ 2 / (k : ℝ)) Filter.atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    ((Asymptotics.isLittleO_iff.mp hn) (Real.sqrt_pos.mpr (by linarith : 0 < ε / 2)))
  refine ⟨max N 1, fun k hk ↦ ?_⟩
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_right N 1) hk)
  have hbd := hN k (le_trans (le_max_left N 1) hk)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)] at hbd
  have hsq : (n k : ℝ) ^ 2 ≤ (Real.sqrt (ε / 2) * Real.sqrt (k : ℝ)) ^ 2 :=
    pow_le_pow_left₀ (Nat.cast_nonneg _) hbd 2
  rw [mul_pow, Real.sq_sqrt (by linarith), Real.sq_sqrt hk_pos.le] at hsq
  have hdiv : (n k : ℝ) ^ 2 / (k : ℝ) ≤ ε / 2 := (div_le_iff₀ hk_pos).mpr hsq
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (div_nonneg (sq_nonneg _) hk_pos.le)]; linarith

private lemma eventually_two_mul_le_of_isLittleO_sqrt {n : ℕ → ℕ}
    (hn : (fun k : ℕ ↦ (n k : ℝ)) =o[Filter.atTop] (fun k : ℕ ↦ Real.sqrt (k : ℝ))) :
    ∀ᶠ k in Filter.atTop, 2 * n k ≤ k := by
  filter_upwards [(Asymptotics.isLittleO_iff.mp hn) (by norm_num : (0 : ℝ) < 1 / 2),
    Filter.eventually_ge_atTop 1] with k hbd hk1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_nonneg (Real.sqrt_nonneg _)] at hbd
  have hk_le : (k : ℝ) ≤ (k : ℝ) ^ 2 := by
    have hk_one : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    nlinarith
  have hsqrt : Real.sqrt (k : ℝ) ≤ (k : ℝ) := (Real.sqrt_le_left (Nat.cast_nonneg k)).mpr hk_le
  exact_mod_cast (show ((2 * n k : ℕ) : ℝ) ≤ (k : ℝ) by
    rw [Nat.cast_mul, Nat.cast_ofNat]; linarith)

private lemma geom_Icc_sum_le {q : ℝ} (hq0 : 0 ≤ q) (hq : q ≤ 1 / 2) (a b : ℕ) :
    ∑ j ∈ Finset.Icc a b, q ^ j ≤ 2 * q ^ a := by
  by_cases hab : a ≤ b
  · have hshift : ∑ j ∈ Finset.Icc a b, q ^ j =
        q ^ a * ∑ r ∈ Finset.range (b + 1 - a), q ^ r := by
      rw [Finset.mul_sum]; refine Finset.sum_bij (fun j _ ↦ j - a)
        (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
        (fun j₁ hj₁ j₂ hj₂ heq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
        (fun r hr ↦ ⟨r + a, Finset.mem_Icc.mpr
          ⟨by omega, by rw [Finset.mem_range] at hr; omega⟩, by omega⟩)
        (fun j hj ↦ by rw [Finset.mem_Icc] at hj; rw [← pow_add, Nat.add_sub_of_le hj.1])
    have hgeom : ∑ r ∈ Finset.range (b + 1 - a), q ^ r ≤ 2 := by
      have hmul : (1 - q) * ∑ r ∈ Finset.range (b + 1 - a), q ^ r = 1 - q ^ (b + 1 - a) := by
        have := mul_geom_sum q (b + 1 - a); linarith
      have h0 : 0 ≤ ∑ r ∈ Finset.range (b + 1 - a), q ^ r :=
        Finset.sum_nonneg fun _ _ ↦ pow_nonneg hq0 _
      have hp : 0 ≤ q ^ (b + 1 - a) := pow_nonneg hq0 _
      nlinarith
    rw [hshift]; nlinarith [pow_nonneg hq0 a]
  · rw [Finset.Icc_eq_empty_of_lt (Nat.lt_of_not_ge hab), Finset.sum_empty]
    exact mul_nonneg (by norm_num) (pow_nonneg hq0 a)

/-- Uniform Hsu--Chu asymptotic expansion for $n(k) = o(\sqrt{k})$: if $\varphi(0) = 1$,
$\varphi_1 \ne 0$, $|\varphi_i| \le C^i$ for all $i \ge 1$, $n(k) = o(\sqrt{k})$, $m \le n(k)$
eventually, and $|B_{n(k), m}(\varphi)| \ge c \frac{|\varphi_1|^{n(k)}}{n(k)!} n(k)^{2m}$
eventually for some $c > 0$, then
$$\frac{[X^{n(k)}] \varphi(X)^k}{k^{\underline{n(k)}}} -
  \sum_{j = 0}^{m} \frac{B_{n(k), j}(\varphi)}{(k - n(k) + j)^{\underline{j}}}
  = o\!\left(\frac{B_{n(k), m}(\varphi)}{(k - n(k) + m)^{\underline{m}}}\right).$$ -/
theorem isLittleO_coeff_pow_div_descFactorial_of_sqrt {φ : ℝ⟦X⟧} (hφ0 : constantCoeff φ = 1)
    (hφ1 : coeff 1 φ ≠ 0) {C : ℝ} (hφ : ∀ i, 1 ≤ i → |coeff i φ| ≤ C ^ i)
    {n : ℕ → ℕ} (hn : (fun k : ℕ ↦ (n k : ℝ)) =o[Filter.atTop] (fun k : ℕ ↦ Real.sqrt (k : ℝ)))
    (m : ℕ) (hm_le : ∀ᶠ k in Filter.atTop, m ≤ n k)
    (hm_lb : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in Filter.atTop,
      c * (|coeff 1 φ| ^ n k / ((n k).factorial : ℝ)) * (n k : ℝ) ^ (2 * m) ≤
        |hsuBellCoeff φ (n k) m|) :
    (fun k : ℕ ↦ coeff (n k) (φ ^ k) / (Nat.descFactorial k (n k) : ℝ) -
      ∑ j ∈ Finset.range (m + 1),
        hsuBellCoeff φ (n k) j / (Nat.descFactorial (k - n k + j) j : ℝ)) =o[Filter.atTop]
      (fun k : ℕ ↦ hsuBellCoeff φ (n k) m / (Nat.descFactorial (k - n k + m) m : ℝ)) := by
  have hC1 : ∀ i, 1 ≤ i → |coeff i φ| ≤ (max 1 C) ^ i := fun i hi ↦
    (hφ i hi).trans (pow_le_pow_left₀
      (by simpa using le_trans (abs_nonneg (coeff 1 φ)) (hφ 1 le_rfl)) (le_max_right 1 C) i)
  obtain ⟨K, hKpos, hKbd⟩ := abs_hsuBellCoeff_le (le_max_left 1 C) hφ1 hC1
  obtain ⟨c, hcpos, hcev⟩ := hm_lb
  have htend_sq := tendsto_sq_div_of_isLittleO_sqrt hn
  have hev_two := eventually_two_mul_le_of_isLittleO_sqrt hn
  rw [Asymptotics.isLittleO_iff]; intro δ hδ
  have hlim1 : Filter.Tendsto (fun k : ℕ ↦ 2 * K * ((n k : ℝ) ^ 2 / (k : ℝ)))
      Filter.atTop (𝓝 0) := by simpa using htend_sq.const_mul (2 * K)
  have hlim2 : Filter.Tendsto (fun k : ℕ ↦ 2 * (2 * K) ^ (m + 1) * ((n k : ℝ) ^ 2 / (k : ℝ)))
      Filter.atTop (𝓝 0) := by simpa using htend_sq.const_mul (2 * (2 * K) ^ (m + 1))
  have hq_ev : ∀ᶠ k in Filter.atTop, 2 * K * ((n k : ℝ) ^ 2 / (k : ℝ)) ≤ 1 / 2 :=
    (hlim1.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).mono fun _ h ↦ h.le
  have hδ_ev : ∀ᶠ k in Filter.atTop,
      2 * (2 * K) ^ (m + 1) * ((n k : ℝ) ^ 2 / (k : ℝ)) ≤ δ * c :=
    (hlim2.eventually (Iio_mem_nhds (mul_pos hδ hcpos))).mono fun _ h ↦ h.le
  filter_upwards [hm_le, hcev, hev_two, Filter.eventually_ge_atTop 1, hq_ev, hδ_ev]
    with k hmk hclb h2nk hk1 hq_le hδ_le
  have hnk : n k ≤ k := by omega
  have hkn_ge : (k : ℝ) / 2 ≤ ((k - n k : ℕ) : ℝ) := by
    rw [Nat.cast_sub hnk]; have h2 : (2 : ℝ) * (n k : ℝ) ≤ (k : ℝ) := by exact_mod_cast h2nk
    linarith
  rw [coeff_pow_div_descFactorial_eq_sum hφ0 hnk]
  have hdisj : Disjoint (Finset.range (m + 1)) (Finset.Icc (m + 1) (n k)) := by
    rw [Finset.disjoint_left]; intro j hj1 hj2
    rw [Finset.mem_range] at hj1; rw [Finset.mem_Icc] at hj2; omega
  have hunion : Finset.range (m + 1) ∪ Finset.Icc (m + 1) (n k) = Finset.range (n k + 1) := by
    ext j; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Icc]; omega
  rw [← hunion, Finset.sum_union hdisj, add_sub_cancel_left]
  set q : ℝ := 2 * K * ((n k : ℝ) ^ 2 / (k : ℝ))
  set pref : ℝ := |coeff 1 φ| ^ n k / ((n k).factorial : ℝ)
  have hterm_bd : ∀ j ∈ Finset.Icc (m + 1) (n k),
      |hsuBellCoeff φ (n k) j / (Nat.descFactorial (k - n k + j) j : ℝ)| ≤ pref * q ^ j := by
    intro j hj; rw [Finset.mem_Icc] at hj
    have hcoeff_bd : |hsuBellCoeff φ (n k) j| ≤ pref * (K * (n k : ℝ) ^ 2) ^ j :=
      le_trans (hKbd (n k) j hj.2)
        (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos j))
    have hdesc_ge : ((k : ℝ) / 2) ^ j ≤ (Nat.descFactorial (k - n k + j) j : ℝ) := by
      have hnat : (k - n k) ^ j ≤ Nat.descFactorial (k - n k + j) j := by
        rw [Nat.descFactorial_eq_prod_range]
        calc (k - n k) ^ j = ∏ _r ∈ Finset.range j, (k - n k) := by simp
          _ ≤ ∏ r ∈ Finset.range j, (k - n k + j - r) :=
              Finset.prod_le_prod fun r hr ↦ by rw [Finset.mem_range] at hr; omega
      exact le_trans (pow_le_pow_left₀ (by positivity) hkn_ge j) (by exact_mod_cast hnat)
    have hdesc_pos : (0 : ℝ) < (Nat.descFactorial (k - n k + j) j : ℝ) :=
      lt_of_lt_of_le (pow_pos (by positivity) j) hdesc_ge
    rw [abs_div, abs_of_pos hdesc_pos]
    calc |hsuBellCoeff φ (n k) j| / (Nat.descFactorial (k - n k + j) j : ℝ)
          ≤ (pref * (K * (n k : ℝ) ^ 2) ^ j) / ((k : ℝ) / 2) ^ j :=
            div_le_div₀ (by positivity) hcoeff_bd (pow_pos (by positivity) j) hdesc_ge
      _ = pref * q ^ j := by rw [mul_div_assoc, ← div_pow]; congr 2; dsimp only [q]; ring
  have hLHS_bd :
      ‖∑ j ∈ Finset.Icc (m + 1) (n k),
          hsuBellCoeff φ (n k) j / (Nat.descFactorial (k - n k + j) j : ℝ)‖ ≤
        pref * (2 * q ^ (m + 1)) := by
    rw [Real.norm_eq_abs]
    calc |∑ j ∈ Finset.Icc (m + 1) (n k),
            hsuBellCoeff φ (n k) j / (Nat.descFactorial (k - n k + j) j : ℝ)|
          ≤ ∑ j ∈ Finset.Icc (m + 1) (n k),
              |hsuBellCoeff φ (n k) j / (Nat.descFactorial (k - n k + j) j : ℝ)| :=
            Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.Icc (m + 1) (n k), pref * q ^ j := Finset.sum_le_sum hterm_bd
      _ = pref * ∑ j ∈ Finset.Icc (m + 1) (n k), q ^ j := (Finset.mul_sum _ _ _).symm
      _ ≤ pref * (2 * q ^ (m + 1)) :=
            mul_le_mul_of_nonneg_left (geom_Icc_sum_le (by positivity) hq_le (m + 1) (n k))
              (by positivity)
  have hRHS_lb : c * pref * ((n k : ℝ) ^ 2 / (k : ℝ)) ^ m ≤
      ‖hsuBellCoeff φ (n k) m / (Nat.descFactorial (k - n k + m) m : ℝ)‖ := by
    have hdesc_le : (Nat.descFactorial (k - n k + m) m : ℝ) ≤ (k : ℝ) ^ m := by
      exact_mod_cast (Nat.descFactorial_le_pow _ _).trans (Nat.pow_le_pow_left (by omega) m)
    have hdesc_pos : (0 : ℝ) < (Nat.descFactorial (k - n k + m) m : ℝ) :=
      Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr (by omega))
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hdesc_pos]
    calc c * pref * ((n k : ℝ) ^ 2 / (k : ℝ)) ^ m
          = (c * pref * (n k : ℝ) ^ (2 * m)) / (k : ℝ) ^ m := by
            rw [div_pow, ← pow_mul, mul_comm 2 m]; ring
      _ ≤ |hsuBellCoeff φ (n k) m| / (Nat.descFactorial (k - n k + m) m : ℝ) :=
            div_le_div₀ (by positivity) hclb hdesc_pos hdesc_le
  have hq_split : pref * (2 * q ^ (m + 1)) ≤ δ * (c * pref * ((n k : ℝ) ^ 2 / (k : ℝ)) ^ m) := by
    have h1 : pref * (2 * q ^ (m + 1)) = pref * ((n k : ℝ) ^ 2 / (k : ℝ)) ^ m *
        (2 * (2 * K) ^ (m + 1) * ((n k : ℝ) ^ 2 / (k : ℝ))) := by
      dsimp only [q]; rw [mul_pow, pow_succ]; ring
    rw [h1, show δ * (c * pref * ((n k : ℝ) ^ 2 / (k : ℝ)) ^ m) =
        pref * ((n k : ℝ) ^ 2 / (k : ℝ)) ^ m * (δ * c) by ring]
    exact mul_le_mul_of_nonneg_left hδ_le (by positivity)
  exact hLHS_bd.trans (hq_split.trans (mul_le_mul_of_nonneg_left hRHS_lb hδ.le))

/-- Leading-term ($m = 0$) uniform Hsu--Chu asymptotic expansion for $n(k) = o(\sqrt{k})$,
holding unconditionally whenever $\varphi(0) = 1$, $\varphi_1 \ne 0$, and $|\varphi_i| \le C^i$:
$$\frac{[X^{n(k)}] \varphi(X)^k}{k^{\underline{n(k)}}} - B_{n(k), 0}(\varphi)
  = o\!\left(B_{n(k), 0}(\varphi)\right).$$ -/
theorem isLittleO_coeff_pow_div_descFactorial_zero_of_sqrt {φ : ℝ⟦X⟧} (hφ0 : constantCoeff φ = 1)
    (hφ1 : coeff 1 φ ≠ 0) {C : ℝ} (hφ : ∀ i, 1 ≤ i → |coeff i φ| ≤ C ^ i)
    {n : ℕ → ℕ} (hn : (fun k : ℕ ↦ (n k : ℝ)) =o[Filter.atTop] (fun k : ℕ ↦ Real.sqrt (k : ℝ))) :
    (fun k : ℕ ↦ coeff (n k) (φ ^ k) / (Nat.descFactorial k (n k) : ℝ) -
      hsuBellCoeff φ (n k) 0) =o[Filter.atTop] (fun k : ℕ ↦ hsuBellCoeff φ (n k) 0) := by
  have hm_lb : ∃ c : ℝ, 0 < c ∧ ∀ᶠ k in Filter.atTop,
      c * (|coeff 1 φ| ^ n k / ((n k).factorial : ℝ)) * (n k : ℝ) ^ (2 * 0) ≤
        |hsuBellCoeff φ (n k) 0| := by
    refine ⟨1, zero_lt_one, Filter.Eventually.of_forall fun k ↦ ?_⟩
    rw [hsuBellCoeff_zero, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
      abs_mul, abs_pow, abs_of_nonneg (show (0 : ℝ) ≤ 1 / ((n k).factorial : ℝ) by positivity)]
    simp only [mul_zero, pow_zero, mul_one, one_mul]; rw [one_div, mul_comm]; rfl
  simpa using isLittleO_coeff_pow_div_descFactorial_of_sqrt hφ0 hφ1 hφ hn 0
    (Filter.Eventually.of_forall fun _ ↦ Nat.zero_le _) hm_lb

/-- Leading-term asymptotic equivalence for $n(k) = o(\sqrt{k})$:
$$\frac{[X^{n(k)}] \varphi(X)^k}{k^{\underline{n(k)}}}
  \sim \frac{\varphi_1^{n(k)}}{n(k)!}.$$ -/
theorem isEquivalent_coeff_pow_div_descFactorial_of_sqrt {φ : ℝ⟦X⟧} (hφ0 : constantCoeff φ = 1)
    (hφ1 : coeff 1 φ ≠ 0) {C : ℝ} (hφ : ∀ i, 1 ≤ i → |coeff i φ| ≤ C ^ i)
    {n : ℕ → ℕ} (hn : (fun k : ℕ ↦ (n k : ℝ)) =o[Filter.atTop] (fun k : ℕ ↦ Real.sqrt (k : ℝ))) :
    (fun k : ℕ ↦ coeff (n k) (φ ^ k) / (Nat.descFactorial k (n k) : ℝ)) ~[Filter.atTop]
      (fun k : ℕ ↦ coeff 1 φ ^ n k / ((n k).factorial : ℝ)) := by
  have heq : (fun k : ℕ ↦ hsuBellCoeff φ (n k) 0) =
      (fun k : ℕ ↦ coeff 1 φ ^ n k / ((n k).factorial : ℝ)) := by
    ext k; rw [hsuBellCoeff_zero, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
      one_div_mul_eq_div]
  change (fun k : ℕ ↦ coeff (n k) (φ ^ k) / (Nat.descFactorial k (n k) : ℝ) -
      coeff 1 φ ^ n k / ((n k).factorial : ℝ)) =o[Filter.atTop]
    (fun k : ℕ ↦ coeff 1 φ ^ n k / ((n k).factorial : ℝ))
  exact (isLittleO_coeff_pow_div_descFactorial_zero_of_sqrt hφ0 hφ1 hφ hn).congr'
    (Filter.Eventually.of_forall fun k ↦ by dsimp only; rw [congrFun heq k])
    (Filter.Eventually.of_forall fun k ↦ by dsimp only; rw [congrFun heq k])

end UniformAsymptotic

/-! ### Exponential specialization and non-vacuity witnesses -/

section Witnesses

/-- Evaluation of `PowerSeries.hsuBellCoeff` on the exponential series $\exp(X)$ via Stirling
numbers of the second kind:
$B_{n, j}(\exp(X)) = \frac{1}{n!} \genfrac{\{}{\}}{0pt}{}{n}{n - j}$ for $j \le n$. -/
theorem hsuBellCoeff_exp {R : Type*} [CommRing R] [Algebra ℚ R] (n j : ℕ) :
    hsuBellCoeff (exp R) n j =
      if j ≤ n then (Nat.stirlingSecond n (n - j) : R) * algebraMap ℚ R (1 / (n.factorial : ℚ))
      else 0 := by
  rw [hsuBellCoeff_def]; split_ifs with hj
  · have hst := Combinatorics.incompleteBellPoly_const_one (R := R) n (n - j)
    rw [Combinatorics.incompleteBellPoly_def] at hst
    have hord : ordBellPoly n (n - j) (fun m ↦ coeff m (exp R)) =
        ordBellPoly n (n - j) (fun m ↦ algebraMap ℚ R ((m.factorial : ℚ)⁻¹) * (1 : R)) :=
      ordBellPoly_congr fun m _ _ ↦ by rw [coeff_exp, one_div, mul_one]
    rw [hord]
    have hmul := congrArg (fun x : R ↦ algebraMap ℚ R (1 / (n.factorial : ℚ)) * x) hst
    have hn0 : (n.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    rw [← mul_assoc, ← map_mul, show (1 / (n.factorial : ℚ)) *
        ((n.factorial : ℚ) / ((n - j).factorial : ℚ)) = 1 / ((n - j).factorial : ℚ) by
      field_simp] at hmul
    rw [hmul, mul_comm]
  · rfl

/-- Non-vacuity witnesses on $\mathbb{Q}$ and $\mathbb{R}$ via $\varphi(X) = \exp(X)$, verifying
concrete low-order Hsu Bell coefficients, exact power-series coefficient expansion, the uniform
Hsu--Chu coefficient bound, and the $n(k) = o(\sqrt{k})$ asymptotic expansion at $m = 0$ and
$m = 1$. -/
theorem exists_hsuBellCoeff_witness :
    Nontrivial ℚ ∧
    hsuBellCoeff (exp ℚ) 0 0 = 1 ∧
    hsuBellCoeff (exp ℚ) 2 1 = 1 / 2 ∧
    hsuBellCoeff (exp ℚ) 4 2 = 7 / 24 ∧
    hsuBellCoeff (exp ℚ) 6 3 = 1 / 8 ∧
    coeff 4 ((exp ℚ) ^ 5) = 625 / 24 ∧
    (∃ K : ℝ, 0 < K ∧ ∀ n j : ℕ, j ≤ n →
      |hsuBellCoeff (exp ℝ) n j| ≤
        (|coeff 1 (exp ℝ)| ^ n / (n.factorial : ℝ)) * (K * (n : ℝ) ^ 2) ^ j / (j.factorial : ℝ)) ∧
    ((fun k : ℕ ↦ coeff 2 ((exp ℝ) ^ k) / (Nat.descFactorial k 2 : ℝ)) ~[Filter.atTop]
      (fun _k : ℕ ↦ (1 : ℝ) / 2)) ∧
    ((fun k : ℕ ↦ coeff 3 ((exp ℝ) ^ k) / (Nat.descFactorial k 3 : ℝ) -
      ∑ j ∈ Finset.range 2,
        hsuBellCoeff (exp ℝ) 3 j / (Nat.descFactorial (k - 3 + j) j : ℝ)) =o[Filter.atTop]
      (fun k : ℕ ↦ hsuBellCoeff (exp ℝ) 3 1 / (Nat.descFactorial (k - 3 + 1) 1 : ℝ))) := by
  have h1_ne : coeff 1 (exp ℝ) ≠ 0 := by simp
  have hφ_bd : ∀ i, 1 ≤ i → |coeff i (exp ℝ)| ≤ (1 : ℝ) ^ i := fun i _ ↦ by
    rw [coeff_exp, eq_ratCast, Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_pow,
      abs_of_nonneg (by positivity)]
    exact div_le_one_of_le₀ (by exact_mod_cast Nat.factorial_pos i) (by positivity)
  have hconst_o : ∀ d : ℕ,
      (fun _k : ℕ ↦ ((d : ℕ) : ℝ)) =o[Filter.atTop] (fun k : ℕ ↦ Real.sqrt (k : ℝ)) := fun d ↦ by
    rw [Asymptotics.isLittleO_const_left]; right
    exact Filter.tendsto_abs_atTop_atTop.comp
      (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
  refine ⟨inferInstance, hsuBellCoeff_zero_zero _, ?_, ?_, ?_, ?_,
    abs_hsuBellCoeff_le le_rfl h1_ne hφ_bd, ?_, ?_⟩
  · rw [hsuBellCoeff_one (exp ℚ) le_rfl]; norm_num
  · rw [hsuBellCoeff_two (exp ℚ) le_rfl]; norm_num [Nat.factorial]
  · rw [hsuBellCoeff_three (exp ℚ) le_rfl]; norm_num [Nat.factorial]
  · rw [coeff_pow_eq_sum_descFactorial_mul_hsuBellCoeff (constantCoeff_exp (A := ℚ)) 4 5,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp only [hsuBellCoeff_exp, le_refl, ↓reduceIte]
    norm_num [Nat.descFactorial, Nat.stirlingSecond, Nat.factorial]
  · simpa [Nat.factorial] using isEquivalent_coeff_pow_div_descFactorial_of_sqrt
      (constantCoeff_exp (A := ℝ)) h1_ne hφ_bd (hconst_o 2)
  · refine isLittleO_coeff_pow_div_descFactorial_of_sqrt (constantCoeff_exp (A := ℝ)) h1_ne hφ_bd
      (hconst_o 3) 1 (Filter.Eventually.of_forall fun _ ↦ by omega) ⟨1 / 3, by norm_num, ?_⟩
    refine Filter.Eventually.of_forall fun _ ↦ ?_
    rw [hsuBellCoeff_one (exp ℝ) (by omega)]; norm_num [Nat.factorial]

end Witnesses

end PowerSeries
