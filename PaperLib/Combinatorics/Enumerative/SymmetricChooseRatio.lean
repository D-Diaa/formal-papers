module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Symmetric Binomial Ratios, HPT Telescoping Identities, and Tannery Limits

This module develops the Apéry–Leshchiner symmetric binomial ratio
$\binom{n}{k} / \binom{n + k}{k}$ over arbitrary semifields and characteristic-zero fields,
establishes its row and column recurrences together with the three Hessami Pilehrood–Hessami
Pilehrood–Tauraso (HPT) telescoping identities, and proves the logarithmic power-series
summability criterion and Linebarger–Zhao Tannery limit theorems for binomial-ratio-weighted
partial sums.

## Main declarations

- `Nat.symmetricChooseRatio`, `Nat.symmetricChooseRatio_def`,
  `Nat.choose_div_add_choose_eq_symmetricChooseRatio`, `Nat.symmetricChooseRatio_zero_right`,
  `Nat.symmetricChooseRatio_zero_left`, `Nat.symmetricChooseRatio_eq_zero_of_lt`,
  `Nat.symmetricChooseRatio_self`, `Nat.map_symmetricChooseRatio`,
  `Nat.ofReal_symmetricChooseRatio`, `Nat.symmetricChooseRatio_nonneg`,
  `Nat.symmetricChooseRatio_le_one`, `Nat.symmetricChooseRatio_pos`,
  `Nat.symmetricChooseRatio_two_one`: definition, basic algebraic/order API, ring-homomorphism
  functoriality, and concrete rational witness for $\binom{n}{k} / \binom{n + k}{k}$.
- `Nat.add_add_one_mul_symmetricChooseRatio_succ`, `Nat.symmetricChooseRatio_sub_one_mul_sq`,
  `Nat.symmetricChooseRatio_sub_div_mul_pred`, `Nat.tendsto_symmetricChooseRatio_one`: column and
  row recurrences, the $(n^2 - z^2)$ rational step identity, and the fixed-column limit
  $\binom{n}{k} / \binom{n + k}{k} \to 1$ as $n \to \infty$.
- `Nat.two_mul_mul_sum_Icc_neg_one_pow_symmetricChooseRatio`,
  `Nat.two_mul_sum_Icc_neg_one_pow_symmetricChooseRatio`,
  `Nat.two_mul_sum_Icc_neg_one_pow_choose_div`,
  `Nat.add_two_mul_sum_Icc_neg_one_pow_symmetricChooseRatio`,
  `Nat.two_mul_sum_Icc_mul_symmetricChooseRatio`, `Nat.two_mul_sum_Icc_mul_choose_div`,
  `Nat.add_two_mul_sum_Icc_mul_symmetricChooseRatio`,
  `Nat.two_mul_sub_one_mul_sum_Icc_neg_one_pow_sq_symmetricChooseRatio`,
  `Nat.sum_Icc_neg_one_pow_sq_symmetricChooseRatio_eq_zero`,
  `Nat.sum_Icc_neg_one_pow_sq_choose_div_eq_zero`,
  `Nat.sum_Icc_neg_one_pow_sq_symmetricChooseRatio_one`,
  `Nat.sum_Icc_neg_one_pow_sq_symmetricChooseRatio_one_ne_zero`: HPT telescoping summation
  identities and the $n = 1$ sharpness counterexample.
- `Real.summable_log_nat_add_one_rpow_div_rpow`,
  `Real.not_summable_log_nat_add_one_rpow_div_rpow_one_zero`: summability of
  $(\log(n + 1) + 1)^c / (n + 1)^a$ for $a > 1$ and $c \in \mathbb{R}$, with sharpness at $a = 1$.
- `Nat.tendsto_sum_Icc_symmetricChooseRatio_smul_of_summable_norm`,
  `Nat.tendsto_sum_Icc_abs_mul_one_sub_symmetricChooseRatio_of_summable`,
  `Nat.tendsto_sum_Icc_abs_mul_one_sub_choose_div_of_le_log_rpow`,
  `Nat.tendsto_sum_Icc_abs_mul_one_sub_choose_div_of_lt_log_rpow`: Banach-space Tannery limit
  theorem for symmetric-binomial-weighted series and Linebarger–Zhao remainder vanishing under
  logarithmic power-law decay.
-/

@[expose] public section

open Filter
open scoped Topology

namespace Nat

/-! ### Apéry–Leshchiner symmetric binomial ratio -/

section Semifield

variable (K : Type*) [Semifield K]

/-- The Apéry–Leshchiner symmetric binomial ratio $\binom{n}{k} / \binom{n + k}{k}$ in a
semifield `K`. -/
def symmetricChooseRatio (n k : ℕ) : K :=
  (n.choose k : K) / ((n + k).choose k : K)

theorem symmetricChooseRatio_def (n k : ℕ) :
    n.symmetricChooseRatio K k = (n.choose k : K) / ((n + k).choose k : K) :=
  rfl

theorem choose_div_add_choose_eq_symmetricChooseRatio (n k : ℕ) :
    (n.choose k : K) / ((n + k).choose k : K) = n.symmetricChooseRatio K k :=
  rfl

@[simp, grind =]
theorem symmetricChooseRatio_zero_right (n : ℕ) : n.symmetricChooseRatio K 0 = 1 := by
  simp [symmetricChooseRatio_def]

@[simp, grind =]
theorem symmetricChooseRatio_zero_left (k : ℕ) :
    (0 : ℕ).symmetricChooseRatio K k = if k = 0 then 1 else 0 := by
  cases k with
  | zero => simp
  | succ k => simp [symmetricChooseRatio_def]

/-- The symmetric binomial ratio vanishes whenever $k > n$. -/
theorem symmetricChooseRatio_eq_zero_of_lt {n k : ℕ} (h : n < k) :
    n.symmetricChooseRatio K k = 0 := by
  simp [symmetricChooseRatio_def, Nat.choose_eq_zero_of_lt h]

/-- On the diagonal $k = n$, the symmetric binomial ratio equals the inverse central binomial
coefficient $\binom{2n}{n}^{-1}$. -/
theorem symmetricChooseRatio_self (n : ℕ) :
    n.symmetricChooseRatio K n = ((2 * n).choose n : K)⁻¹ := by
  simp [symmetricChooseRatio_def, two_mul]

/-- Any ring homomorphism between semifields commutes with `Nat.symmetricChooseRatio`. -/
theorem map_symmetricChooseRatio {L : Type*} [Semifield L] (f : K →+* L) (n k : ℕ) :
    f (n.symmetricChooseRatio K k) = n.symmetricChooseRatio L k := by
  simp [symmetricChooseRatio_def, map_div₀]

end Semifield

/-- Coercion from `ℝ` to `ℂ` commutes with `Nat.symmetricChooseRatio`. -/
@[simp]
theorem ofReal_symmetricChooseRatio (n k : ℕ) :
    ((n.symmetricChooseRatio ℝ k : ℝ) : ℂ) = n.symmetricChooseRatio ℂ k :=
  map_symmetricChooseRatio ℝ Complex.ofRealHom n k

/-- Concrete non-vacuity evaluation of `Nat.symmetricChooseRatio` over `ℚ`:
$\binom{2}{1} / \binom{3}{1} = 2 / 3$. -/
theorem symmetricChooseRatio_two_one : (2 : ℕ).symmetricChooseRatio ℚ 1 = 2 / 3 := by
  norm_num [symmetricChooseRatio_def]

section OrderedSemifield

variable (K : Type*) [Semifield K] [LinearOrder K] [IsStrictOrderedRing K]

/-- In any linearly ordered semifield `K`, the symmetric binomial ratio
$\binom{n}{k} / \binom{n + k}{k}$ is nonnegative for all $n, k \in \mathbb{N}$. -/
theorem symmetricChooseRatio_nonneg (n k : ℕ) : 0 ≤ n.symmetricChooseRatio K k := by
  rw [symmetricChooseRatio_def]
  exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

/-- In any linearly ordered semifield `K`, the symmetric binomial ratio
$\binom{n}{k} / \binom{n + k}{k}$ is at most $1$ for all $n, k \in \mathbb{N}$. -/
theorem symmetricChooseRatio_le_one (n k : ℕ) : n.symmetricChooseRatio K k ≤ 1 := by
  rw [symmetricChooseRatio_def, div_le_one]
  · exact Nat.cast_le.2 (Nat.choose_le_choose k (Nat.le_add_right n k))
  · exact Nat.cast_pos.2 (Nat.choose_pos (Nat.le_add_left k n))

/-- In any linearly ordered semifield `K`, the symmetric binomial ratio
$\binom{n}{k} / \binom{n + k}{k}$ is strictly positive whenever $k \le n$. -/
theorem symmetricChooseRatio_pos {n k : ℕ} (h : k ≤ n) : 0 < n.symmetricChooseRatio K k := by
  rw [symmetricChooseRatio_def]
  exact _root_.div_pos (Nat.cast_pos.2 (Nat.choose_pos h))
    (Nat.cast_pos.2 (Nat.choose_pos (Nat.le_add_left k n)))

end OrderedSemifield

/-! ### Row and column recurrences and fixed-column limit -/

section Recurrences

variable {K : Type*} [Field K] [CharZero K]

private lemma choose_add_ne_zero (n k : ℕ) : (((n + k).choose k : ℕ) : K) ≠ 0 :=
  Nat.cast_ne_zero.2 (Nat.choose_pos (Nat.le_add_left k n)).ne'

/-- Column recurrence for the symmetric binomial ratio over any field `K` of characteristic zero:
$(n + k + 1) \frac{\binom{n}{k + 1}}{\binom{n + k + 1}{k + 1}}
= (n - k) \frac{\binom{n}{k}}{\binom{n + k}{k}}$ for all $n, k \in \mathbb{N}$. -/
theorem add_add_one_mul_symmetricChooseRatio_succ (n k : ℕ) :
    ((n : K) + (k : K) + 1) * n.symmetricChooseRatio K (k + 1) =
      ((n : K) - (k : K)) * n.symmetricChooseRatio K k := by
  by_cases hkn : k ≤ n
  · rw [symmetricChooseRatio_def, symmetricChooseRatio_def]
    have hd1 : (((n + k).choose k : ℕ) : K) ≠ 0 := choose_add_ne_zero n k
    have hd2 : (((n + (k + 1)).choose (k + 1) : ℕ) : K) ≠ 0 := choose_add_ne_zero n (k + 1)
    have hk1 : ((k : K) + 1) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
    have h1 : (n.choose (k + 1) : K) * ((k : K) + 1) =
        (n.choose k : K) * ((n : K) - (k : K)) := by
      have hnat : (n.choose (k + 1) * (k + 1) : ℕ) = n.choose k * (n - k) :=
        Nat.choose_succ_right_eq n k
      have hcast := congrArg (Nat.cast (R := K)) hnat
      push_cast [Nat.cast_sub hkn] at hcast
      exact hcast
    have h2 : (((n + (k + 1)).choose (k + 1) : ℕ) : K) * ((k : K) + 1) =
        ((n : K) + (k : K) + 1) * ((n + k).choose k : K) := by
      have hnat : (n + k + 1) * (n + k).choose k = (n + k + 1).choose (k + 1) * (k + 1) :=
        Nat.add_one_mul_choose_eq (n + k) k
      have hcast := congrArg (Nat.cast (R := K)) hnat
      rw [show n + (k + 1) = n + k + 1 by omega]
      push_cast at hcast
      exact hcast.symm
    field_simp [hd1, hd2]
    apply mul_right_cancel₀ hk1
    calc
      ((n : K) + (k : K) + 1) * (n.choose (k + 1) : K) * ((n + k).choose k : K) * ((k : K) + 1)
        = ((n : K) + (k : K) + 1) * ((n.choose (k + 1) : K) * ((k : K) + 1)) *
            ((n + k).choose k : K) := by ring
      _ = ((n : K) + (k : K) + 1) * ((n.choose k : K) * ((n : K) - (k : K))) *
            ((n + k).choose k : K) := by rw [h1]
      _ = ((n : K) - (k : K)) * (n.choose k : K) *
            (((n : K) + (k : K) + 1) * ((n + k).choose k : K)) := by ring
      _ = ((n : K) - (k : K)) * (n.choose k : K) *
            (((n + (k + 1)).choose (k + 1) : K) * ((k : K) + 1)) := by rw [← h2]
      _ = ((n + (k + 1)).choose (k + 1) : K) * ((n : K) - (k : K)) * (n.choose k : K) *
            ((k : K) + 1) := by ring
  · have hlt : n < k := Nat.lt_of_not_ge hkn
    rw [symmetricChooseRatio_eq_zero_of_lt K (by omega : n < k + 1),
      symmetricChooseRatio_eq_zero_of_lt K hlt, mul_zero, mul_zero]

/-- Row recurrence for the symmetric binomial ratio over any field `K` of characteristic zero:
$\frac{\binom{n - 1}{k}}{\binom{n - 1 + k}{k}} \cdot n^2
= (n^2 - k^2) \frac{\binom{n}{k}}{\binom{n + k}{k}}$ for all $n, k \in \mathbb{N}$. -/
theorem symmetricChooseRatio_sub_one_mul_sq (n k : ℕ) :
    (n - 1).symmetricChooseRatio K k * (n : K) ^ 2 =
      ((n : K) ^ 2 - (k : K) ^ 2) * n.symmetricChooseRatio K k := by
  cases n with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp
  | succ m =>
    simp only [Nat.add_sub_cancel]
    by_cases hkm : k ≤ m
    · rw [symmetricChooseRatio_def, symmetricChooseRatio_def]
      have hd1 : (((m + k).choose k : ℕ) : K) ≠ 0 := choose_add_ne_zero m k
      have hd2 : (((m + 1 + k).choose k : ℕ) : K) ≠ 0 := choose_add_ne_zero (m + 1) k
      have h1 : ((m + 1).choose k : K) * ((m : K) + 1 - (k : K)) =
          ((m : K) + 1) * (m.choose k : K) := by
        have hnat : (m + 1) * m.choose k = (m + 1).choose k * (m + 1 - k) := by
          have h := Nat.add_one_mul_choose_eq m (m - k)
          rw [← Nat.choose_symm hkm, ← Nat.choose_symm (by omega : k ≤ m + 1)]
          have hsym : (m + 1).choose (m + 1 - k) = (m + 1).choose (m - k + 1) := by
            congr 1; omega
          rw [hsym]
          simpa [Nat.sub_add_comm hkm] using h
        have hcast := congrArg (Nat.cast (R := K)) hnat
        push_cast [Nat.cast_sub (by omega : k ≤ m + 1)] at hcast
        exact hcast.symm
      have h2 : (((m + 1 + k).choose k : ℕ) : K) * ((m : K) + 1) =
          ((m : K) + 1 + (k : K)) * ((m + k).choose k : K) := by
        have hnat : (m + k + 1) * (m + k).choose m = (m + k + 1).choose (m + 1) * (m + 1) :=
          Nat.add_one_mul_choose_eq (m + k) m
        rw [Nat.choose_symm_add, show m + k + 1 = m + 1 + k by omega,
          show (m + 1 + k).choose (m + 1) = (m + 1 + k).choose k from
            Nat.choose_symm_add (a := m + 1) (b := k)] at hnat
        have hcast := congrArg (Nat.cast (R := K)) hnat
        push_cast at hcast
        exact hcast.symm
      field_simp [hd1, hd2]
      push_cast
      calc
        (m.choose k : K) * ((m : K) + 1) ^ 2 * ((m + 1 + k).choose k : K)
          = (((m : K) + 1) * (m.choose k : K)) *
              (((m + 1 + k).choose k : K) * ((m : K) + 1)) := by ring
        _ = (((m + 1).choose k : K) * ((m : K) + 1 - (k : K))) *
              (((m : K) + 1 + (k : K)) * ((m + k).choose k : K)) := by rw [← h1, h2]
        _ = ((m + k).choose k : K) * (((m : K) + 1) ^ 2 - (k : K) ^ 2) *
              ((m + 1).choose k : K) := by ring
    · have hlt : m < k := Nat.lt_of_not_ge hkm
      rw [symmetricChooseRatio_eq_zero_of_lt K hlt, zero_mul]
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hlt) with rfl | hlt'
      · simp
      · rw [symmetricChooseRatio_eq_zero_of_lt K hlt', mul_zero]

/-- Rational step identity relating row $n$ and row $n - 1$ of `Nat.symmetricChooseRatio`:
whenever $(n : K)^2 - z^2 \ne 0$,
$\frac{\binom{n}{k}}{\binom{n + k}{k}}
- \frac{n^2}{n^2 - z^2} \frac{\binom{n - 1}{k}}{\binom{n - 1 + k}{k}}
= \frac{\binom{n}{k}}{\binom{n + k}{k}} \cdot \frac{k^2 - z^2}{n^2 - z^2}$. -/
theorem symmetricChooseRatio_sub_div_mul_pred {n : ℕ} (k : ℕ) {z : K}
    (hz : (n : K) ^ 2 - z ^ 2 ≠ 0) :
    n.symmetricChooseRatio K k -
        ((n : K) ^ 2 / ((n : K) ^ 2 - z ^ 2)) * (n - 1).symmetricChooseRatio K k =
      n.symmetricChooseRatio K k * (((k : K) ^ 2 - z ^ 2) / ((n : K) ^ 2 - z ^ 2)) := by
  have hrow := symmetricChooseRatio_sub_one_mul_sq (K := K) n k
  field_simp [hz]
  linear_combination -hrow

end Recurrences

/-- For every fixed column $k \in \mathbb{N}$, the symmetric binomial ratio
$\binom{n}{k} / \binom{n + k}{k}$ converges to $1$ in `ℝ` as $n \to \infty$. -/
theorem tendsto_symmetricChooseRatio_one (k : ℕ) :
    Tendsto (fun n : ℕ ↦ n.symmetricChooseRatio ℝ k) atTop (𝓝 1) := by
  induction k with
  | zero =>
    simpa only [symmetricChooseRatio_zero_right] using tendsto_const_nhds
  | succ k ih =>
    have hstep : (fun n : ℕ ↦ n.symmetricChooseRatio ℝ (k + 1)) =
        fun n : ℕ ↦ (1 - (2 * (k : ℝ) + 1) / ((n : ℝ) + (k : ℝ) + 1)) *
          n.symmetricChooseRatio ℝ k := by
      funext n
      have hpos : (0 : ℝ) < (n : ℝ) + (k : ℝ) + 1 := by positivity
      have hrec := add_add_one_mul_symmetricChooseRatio_succ (K := ℝ) n k
      have hdiv : n.symmetricChooseRatio ℝ (k + 1) =
          (((n : ℝ) - (k : ℝ)) / ((n : ℝ) + (k : ℝ) + 1)) *
            n.symmetricChooseRatio ℝ k := by
        rw [div_mul_eq_mul_div, eq_div_iff hpos.ne', mul_comm, hrec]
      rw [hdiv]
      congr 1
      field_simp [hpos.ne']
      ring
    rw [hstep]
    have hden : Tendsto (fun n : ℕ ↦ (n : ℝ) + (k : ℝ) + 1) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).atTop_add tendsto_const_nhds
    have hfrac : Tendsto (fun n : ℕ ↦ (2 * (k : ℝ) + 1) / ((n : ℝ) + (k : ℝ) + 1))
        atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    have hfac : Tendsto (fun n : ℕ ↦ 1 - (2 * (k : ℝ) + 1) / ((n : ℝ) + (k : ℝ) + 1))
        atTop (𝓝 1) := by
      simpa only [sub_zero] using tendsto_const_nhds.sub hfrac
    simpa only [one_mul] using hfac.mul ih

/-! ### Hessami Pilehrood–Hessami Pilehrood–Tauraso (HPT) telescoping identities -/

private lemma sum_Icc_succ_sub_eq {G : Type*} [AddCommGroup G] (F : ℕ → G) {n l : ℕ}
    (hln : l ≤ n) :
    ∑ k ∈ Finset.Icc (l + 1) n, (F (k - 1) - F k) = F l - F n := by
  induction n, hln using Nat.le_induction with
  | base =>
    simp
  | succ m hlm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : l + 1 ≤ m + 1), ih, Nat.add_sub_cancel]
    abel

private lemma sum_Icc_succ_eq_of_telescope {G : Type*} [AddCommGroup G] (g F : ℕ → G)
    {n l : ℕ} (hln : l ≤ n) (hterm : ∀ j : ℕ, g (j + 1) = F j - F (j + 1)) :
    ∑ k ∈ Finset.Icc (l + 1) n, g k = F l - F n := by
  have hcongr : ∀ k ∈ Finset.Icc (l + 1) n, g k = F (k - 1) - F k := by
    intro k hk
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le'
      (Nat.le_trans (Nat.succ_le_succ (Nat.zero_le l)) (Finset.mem_Icc.1 hk).1)
    simpa only [Nat.add_sub_cancel] using hterm j
  rw [Finset.sum_congr rfl hcongr, sum_Icc_succ_sub_eq F hln]

section HPTTelescoping

variable {K : Type*} [Field K] [CharZero K]

/-- Multiplied-out form of the first HPT telescoping identity, valid for all $n, l \in \mathbb{N}$
over any field `K` of characteristic zero:
$2 n \sum_{k = l + 1}^{n} (-1)^k \frac{\binom{n}{k}}{\binom{n + k}{k}}
= (-1)^{l + 1} (n - l) \frac{\binom{n}{l}}{\binom{n + l}{l}}$. -/
theorem two_mul_mul_sum_Icc_neg_one_pow_symmetricChooseRatio (n l : ℕ) :
    2 * (n : K) * ∑ k ∈ Finset.Icc (l + 1) n, (-1 : K) ^ k * n.symmetricChooseRatio K k =
      (-1 : K) ^ (l + 1) * (((n : K) - (l : K)) * n.symmetricChooseRatio K l) := by
  by_cases hln : l ≤ n
  · let F : ℕ → K := fun j ↦
      (-1 : K) ^ (j + 1) * (((n : K) - (j : K)) * n.symmetricChooseRatio K j)
    rw [Finset.mul_sum, sum_Icc_succ_eq_of_telescope _ F hln]
    · simp [F]
    · intro j
      dsimp only [F]
      rw [← add_add_one_mul_symmetricChooseRatio_succ (K := K) n j]
      push_cast
      rw [pow_succ]
      ring
  · have hlt : n < l := Nat.lt_of_not_ge hln
    rw [Finset.Icc_eq_empty (by omega : ¬ l + 1 ≤ n), Finset.sum_empty, mul_zero,
      symmetricChooseRatio_eq_zero_of_lt K hlt, mul_zero, mul_zero]

/-- First HPT telescoping identity over any field `K` of characteristic zero: for every $n \ge 1$
and $l \in \mathbb{N}$,
$2 \sum_{k = l + 1}^{n} (-1)^k \frac{\binom{n}{k}}{\binom{n + k}{k}}
= \frac{(-1)^{l + 1}}{n} \cdot (n - l) \frac{\binom{n}{l}}{\binom{n + l}{l}}$. -/
theorem two_mul_sum_Icc_neg_one_pow_symmetricChooseRatio {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    2 * ∑ k ∈ Finset.Icc (l + 1) n, (-1 : K) ^ k * n.symmetricChooseRatio K k =
      ((-1 : K) ^ (l + 1) / (n : K)) * (((n : K) - (l : K)) * n.symmetricChooseRatio K l) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h := two_mul_mul_sum_Icc_neg_one_pow_symmetricChooseRatio (K := K) n l
  rw [div_mul_eq_mul_div, eq_div_iff hn0]
  linear_combination h

/-- First HPT telescoping identity written directly in terms of binomial ratios
$\binom{n}{k} / \binom{n + k}{k}$, for every $n \ge 1$ and $l \in \mathbb{N}$ over any field `K`
of characteristic zero. -/
theorem two_mul_sum_Icc_neg_one_pow_choose_div {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    2 * ∑ k ∈ Finset.Icc (l + 1) n,
        (-1 : K) ^ k * ((n.choose k : K) / ((n + k).choose k : K)) =
      ((-1 : K) ^ (l + 1) / (n : K)) *
        ((((n : K) - (l : K)) * (n.choose l : K)) / ((n + l).choose l : K)) := by
  simpa only [symmetricChooseRatio_def, mul_div_assoc] using
    two_mul_sum_Icc_neg_one_pow_symmetricChooseRatio (K := K) hn l

/-- Boundary-inclusive form of the first HPT telescoping identity over any field `K` of
characteristic zero: for every $n \ge 1$ and $l \in \mathbb{N}$,
$(-1)^l \frac{\binom{n}{l}}{\binom{n + l}{l}}
+ 2 \sum_{k = l + 1}^{n} (-1)^k \frac{\binom{n}{k}}{\binom{n + k}{k}}
= \frac{(-1)^l}{n} \cdot l \frac{\binom{n}{l}}{\binom{n + l}{l}}$. -/
theorem add_two_mul_sum_Icc_neg_one_pow_symmetricChooseRatio {n : ℕ} (hn : 1 ≤ n) (l : ℕ) :
    (-1 : K) ^ l * n.symmetricChooseRatio K l +
        2 * ∑ k ∈ Finset.Icc (l + 1) n, (-1 : K) ^ k * n.symmetricChooseRatio K k =
      ((-1 : K) ^ l / (n : K)) * ((l : K) * n.symmetricChooseRatio K l) := by
  have hn0 : (n : K) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [two_mul_sum_Icc_neg_one_pow_symmetricChooseRatio (K := K) hn l, pow_succ]
  field_simp [hn0]
  ring

/-- Second HPT telescoping identity over any field `K` of characteristic zero: for all
$n, l \in \mathbb{N}$,
$2 \sum_{k = l + 1}^{n} k \frac{\binom{n}{k}}{\binom{n + k}{k}}
= (n - l) \frac{\binom{n}{l}}{\binom{n + l}{l}}$. -/
theorem two_mul_sum_Icc_mul_symmetricChooseRatio (n l : ℕ) :
    2 * ∑ k ∈ Finset.Icc (l + 1) n, (k : K) * n.symmetricChooseRatio K k =
      ((n : K) - (l : K)) * n.symmetricChooseRatio K l := by
  by_cases hln : l ≤ n
  · let F : ℕ → K := fun j ↦ ((n : K) - (j : K)) * n.symmetricChooseRatio K j
    rw [Finset.mul_sum, sum_Icc_succ_eq_of_telescope _ F hln]
    · simp [F]
    · intro j
      dsimp only [F]
      rw [← add_add_one_mul_symmetricChooseRatio_succ (K := K) n j]
      push_cast
      ring
  · have hlt : n < l := Nat.lt_of_not_ge hln
    rw [Finset.Icc_eq_empty (by omega : ¬ l + 1 ≤ n), Finset.sum_empty, mul_zero,
      symmetricChooseRatio_eq_zero_of_lt K hlt, mul_zero]

/-- Second HPT telescoping identity written directly in terms of binomial ratios
$\binom{n}{k} / \binom{n + k}{k}$, for all $n, l \in \mathbb{N}$ over any field `K` of
characteristic zero. -/
theorem two_mul_sum_Icc_mul_choose_div (n l : ℕ) :
    2 * ∑ k ∈ Finset.Icc (l + 1) n, (k : K) * (n.choose k : K) / ((n + k).choose k : K) =
      ((n : K) - (l : K)) * (n.choose l : K) / ((n + l).choose l : K) := by
  simpa only [symmetricChooseRatio_def, mul_div_assoc] using
    two_mul_sum_Icc_mul_symmetricChooseRatio (K := K) n l

/-- Boundary-inclusive form of the second HPT telescoping identity over any field `K` of
characteristic zero: for all $n, l \in \mathbb{N}$,
$l \frac{\binom{n}{l}}{\binom{n + l}{l}}
+ 2 \sum_{k = l + 1}^{n} k \frac{\binom{n}{k}}{\binom{n + k}{k}}
= n \frac{\binom{n}{l}}{\binom{n + l}{l}}$. -/
theorem add_two_mul_sum_Icc_mul_symmetricChooseRatio (n l : ℕ) :
    (l : K) * n.symmetricChooseRatio K l +
        2 * ∑ k ∈ Finset.Icc (l + 1) n, (k : K) * n.symmetricChooseRatio K k =
      (n : K) * n.symmetricChooseRatio K l := by
  rw [two_mul_sum_Icc_mul_symmetricChooseRatio (K := K) n l]
  ring

/-- General tail form of the third HPT telescoping identity over any field `K` of characteristic
zero: for all $n, l \in \mathbb{N}$,
$2 (n - 1) \sum_{k = l + 1}^{n} (-1)^k k^2 \frac{\binom{n}{k}}{\binom{n + k}{k}}
= (-1)^{l + 1} l (l + 1) (n - l) \frac{\binom{n}{l}}{\binom{n + l}{l}}$. -/
theorem two_mul_sub_one_mul_sum_Icc_neg_one_pow_sq_symmetricChooseRatio (n l : ℕ) :
    2 * ((n : K) - 1) *
        ∑ k ∈ Finset.Icc (l + 1) n, (-1 : K) ^ k * (k : K) ^ 2 * n.symmetricChooseRatio K k =
      (-1 : K) ^ (l + 1) * (l : K) * ((l : K) + 1) *
        (((n : K) - (l : K)) * n.symmetricChooseRatio K l) := by
  by_cases hln : l ≤ n
  · let F : ℕ → K := fun j ↦
      (-1 : K) ^ (j + 1) * (j : K) * ((j : K) + 1) *
        (((n : K) - (j : K)) * n.symmetricChooseRatio K j)
    rw [Finset.mul_sum, sum_Icc_succ_eq_of_telescope _ F hln]
    · simp [F]
    · intro j
      dsimp only [F]
      rw [← add_add_one_mul_symmetricChooseRatio_succ (K := K) n j]
      push_cast
      rw [pow_succ]
      ring
  · have hlt : n < l := Nat.lt_of_not_ge hln
    rw [Finset.Icc_eq_empty (by omega : ¬ l + 1 ≤ n), Finset.sum_empty, mul_zero,
      symmetricChooseRatio_eq_zero_of_lt K hlt, mul_zero, mul_zero]

/-- Third HPT telescoping identity over any field `K` of characteristic zero: for every $n \ge 2$,
$\sum_{k = 1}^{n} (-1)^k k^2 \frac{\binom{n}{k}}{\binom{n + k}{k}} = 0$. -/
theorem sum_Icc_neg_one_pow_sq_symmetricChooseRatio_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (-1 : K) ^ k * (k : K) ^ 2 * n.symmetricChooseRatio K k = 0 := by
  have h := two_mul_sub_one_mul_sum_Icc_neg_one_pow_sq_symmetricChooseRatio (K := K) n 0
  simp only [Nat.zero_add, Nat.cast_zero, mul_zero, zero_mul] at h
  have hfac : (2 : K) * ((n : K) - 1) ≠ 0 := by
    refine mul_ne_zero two_ne_zero ?_
    intro hsub
    have hn1 : n = 1 := by exact_mod_cast sub_eq_zero.1 hsub
    omega
  exact (_root_.mul_eq_zero.1 h).resolve_left hfac

/-- Third HPT telescoping identity written directly in terms of binomial ratios
$\binom{n}{k} / \binom{n + k}{k}$, for every $n \ge 2$ over any field `K` of characteristic zero.
-/
theorem sum_Icc_neg_one_pow_sq_choose_div_eq_zero {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n,
        (-1 : K) ^ k * (k : K) ^ 2 * (n.choose k : K) / ((n + k).choose k : K) = 0 := by
  simpa only [symmetricChooseRatio_def, mul_div_assoc] using
    sum_Icc_neg_one_pow_sq_symmetricChooseRatio_eq_zero (K := K) hn

end HPTTelescoping

/-- Exact evaluation at $n = 1$ of the third HPT alternating sum over any field `K`:
$\sum_{k = 1}^{1} (-1)^k k^2 \frac{\binom{1}{k}}{\binom{1 + k}{k}} = -1/2$. -/
theorem sum_Icc_neg_one_pow_sq_symmetricChooseRatio_one {K : Type*} [Field K] :
    ∑ k ∈ Finset.Icc (1 : ℕ) 1,
        (-1 : K) ^ k * (k : K) ^ 2 * (1 : ℕ).symmetricChooseRatio K k =
      -(1 / 2 : K) := by
  simp [symmetricChooseRatio_def]

/-- Sharpness counterexample showing that the hypothesis $2 \le n$ in
`Nat.sum_Icc_neg_one_pow_sq_symmetricChooseRatio_eq_zero` cannot be weakened to $1 \le n$: at
$n = 1$ the sum equals $-1 / 2 \ne 0$ in any field `K` of characteristic zero. -/
theorem sum_Icc_neg_one_pow_sq_symmetricChooseRatio_one_ne_zero {K : Type*} [Field K]
    [CharZero K] :
    ∑ k ∈ Finset.Icc (1 : ℕ) 1,
        (-1 : K) ^ k * (k : K) ^ 2 * (1 : ℕ).symmetricChooseRatio K k ≠
      0 := by
  rw [sum_Icc_neg_one_pow_sq_symmetricChooseRatio_one]
  exact neg_ne_zero.2 (one_div_ne_zero two_ne_zero)

end Nat

/-! ### Logarithmic power-series summability -/

namespace Real

/-- For every real exponent $a > 1$ and every $c \in \mathbb{R}$, the logarithmic power series
$\sum_{n = 0}^{\infty} (\log(n + 1) + 1)^c / (n + 1)^a$ is summable. -/
theorem summable_log_nat_add_one_rpow_div_rpow {a : ℝ} (ha : 1 < a) (c : ℝ) :
    Summable (fun n : ℕ ↦ (Real.log ((n : ℝ) + 1) + 1) ^ c / ((n : ℝ) + 1) ^ a) := by
  set δ : ℝ := (a - 1) / 2 with hδ_def
  set p : ℝ := (a + 1) / 2 with hp_def
  have hδ : 0 < δ := by rw [hδ_def]; linarith
  have hp : 1 < p := by rw [hp_def]; linarith
  have hpa : p + δ = a := by rw [hp_def, hδ_def]; ring
  have hp_sum : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ p) := by
    have h0 := (Real.summable_one_div_nat_rpow.2 hp).comp_injective Nat.succ_injective
    simpa only [Function.comp_def, Nat.cast_succ] using h0
  refine hp_sum.of_norm_bounded_eventually_nat ?_
  have hnum : ∀ᶠ n : ℕ in atTop,
      (Real.log ((n : ℝ) + 1) + 1) ^ c ≤ ((n : ℝ) + 1) ^ δ := by
    by_cases hc : c ≤ 0
    · filter_upwards with n
      have hx1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
      have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg hx1
      have h1 : (Real.log ((n : ℝ) + 1) + 1) ^ c ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos (by linarith) hc
      have h2 : (1 : ℝ) ≤ ((n : ℝ) + 1) ^ δ := Real.one_le_rpow hx1 hδ.le
      exact h1.trans h2
    · have hcpos : 0 < c := lt_of_not_ge hc
      have h2c : (0 : ℝ) < (2 : ℝ) ^ c := Real.rpow_pos_of_pos two_pos c
      have hlo := (isLittleO_log_rpow_rpow_atTop c hδ).bound (inv_pos.2 h2c)
      have hcast : Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have hlog_ge : ∀ᶠ n : ℕ in atTop, (1 : ℝ) ≤ Real.log ((n : ℝ) + 1) :=
        (Real.tendsto_log_atTop.comp hcast).eventually_ge_atTop 1
      filter_upwards [hcast.eventually hlo, hlog_ge] with n hbn hln
      have hxpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      have hlog_pos : 0 < Real.log ((n : ℝ) + 1) := by linarith
      have hle2 : Real.log ((n : ℝ) + 1) + 1 ≤ 2 * Real.log ((n : ℝ) + 1) := by linarith
      have hpow : (Real.log ((n : ℝ) + 1) + 1) ^ c ≤
          (2 : ℝ) ^ c * (Real.log ((n : ℝ) + 1)) ^ c := by
        calc
          (Real.log ((n : ℝ) + 1) + 1) ^ c
            ≤ (2 * Real.log ((n : ℝ) + 1)) ^ c :=
              Real.rpow_le_rpow (by linarith) hle2 hcpos.le
          _ = (2 : ℝ) ^ c * (Real.log ((n : ℝ) + 1)) ^ c :=
              Real.mul_rpow two_pos.le hlog_pos.le
      have hbn' : (Real.log ((n : ℝ) + 1)) ^ c ≤
          ((2 : ℝ) ^ c)⁻¹ * ((n : ℝ) + 1) ^ δ := by
        simpa only [Real.norm_of_nonneg (Real.rpow_nonneg hlog_pos.le c),
          Real.norm_of_nonneg (Real.rpow_nonneg hxpos.le δ)] using hbn
      calc
        (Real.log ((n : ℝ) + 1) + 1) ^ c
          ≤ (2 : ℝ) ^ c * (Real.log ((n : ℝ) + 1)) ^ c := hpow
        _ ≤ (2 : ℝ) ^ c * (((2 : ℝ) ^ c)⁻¹ * ((n : ℝ) + 1) ^ δ) :=
            mul_le_mul_of_nonneg_left hbn' h2c.le
        _ = ((n : ℝ) + 1) ^ δ := by field_simp [h2c.ne']
  filter_upwards [hnum] with n hn
  have hx1 : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hxpos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hlog : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg hx1
  have hnonneg : 0 ≤ (Real.log ((n : ℝ) + 1) + 1) ^ c / ((n : ℝ) + 1) ^ a :=
    div_nonneg (Real.rpow_nonneg (by linarith) c) (Real.rpow_nonneg hxpos.le a)
  rw [Real.norm_of_nonneg hnonneg]
  have hsplit : ((n : ℝ) + 1) ^ δ / ((n : ℝ) + 1) ^ a = 1 / ((n : ℝ) + 1) ^ p := by
    rw [← hpa, Real.rpow_add hxpos]
    have hδne : ((n : ℝ) + 1) ^ δ ≠ 0 := (Real.rpow_pos_of_pos hxpos δ).ne'
    have hpne : ((n : ℝ) + 1) ^ p ≠ 0 := (Real.rpow_pos_of_pos hxpos p).ne'
    field_simp [hδne, hpne]
  calc
    (Real.log ((n : ℝ) + 1) + 1) ^ c / ((n : ℝ) + 1) ^ a
      ≤ ((n : ℝ) + 1) ^ δ / ((n : ℝ) + 1) ^ a :=
        div_le_div_of_nonneg_right hn (Real.rpow_nonneg hxpos.le a)
    _ = 1 / ((n : ℝ) + 1) ^ p := hsplit

/-- Sharpness counterexample showing that the hypothesis $1 < a$ in
`Real.summable_log_nat_add_one_rpow_div_rpow` cannot be weakened to $1 \le a$: at $a = 1$ and
$c = 0$, the series reduces to the divergent harmonic series $\sum_{n \ge 0} 1 / (n + 1)$. -/
theorem not_summable_log_nat_add_one_rpow_div_rpow_one_zero :
    ¬ Summable (fun n : ℕ ↦
        (Real.log ((n : ℝ) + 1) + 1) ^ (0 : ℝ) / ((n : ℝ) + 1) ^ (1 : ℝ)) := by
  simp only [Real.rpow_zero, Real.rpow_one, one_div]
  intro h
  have h0 : Summable (fun n : ℕ ↦ ((n : ℝ))⁻¹) := (summable_nat_add_iff 1).1 <| by
    simpa only [Nat.cast_add, Nat.cast_one] using h
  exact Real.not_summable_natCast_inv h0

end Real

/-! ### Linebarger–Zhao Tannery limits -/

namespace Nat

private lemma sum_Icc_one_eq_sum_range_succ {M : Type*} [AddCommMonoid M] (g : ℕ → M)
    (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 n, g k = ∑ m ∈ Finset.range n, g (m + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le n)), Finset.sum_range_succ, ih]

/-- Tannery limit theorem for symmetric-binomial-ratio weighted partial sums in any real Banach
space `E`: if $\sum_{m = 0}^{\infty} \|v_{m + 1}\| < \infty$, then
$\sum_{k = 1}^{n} \frac{\binom{n}{k}}{\binom{n + k}{k}} v_k \to \sum_{m = 0}^{\infty} v_{m + 1}$
as $n \to \infty$. -/
theorem tendsto_sum_Icc_symmetricChooseRatio_smul_of_summable_norm
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {v : ℕ → E} (hv : Summable (fun m : ℕ ↦ ‖v (m + 1)‖)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, n.symmetricChooseRatio ℝ k • v k)
      atTop (𝓝 (∑' m : ℕ, v (m + 1))) := by
  let f : ℕ → ℕ → E := fun n m ↦ n.symmetricChooseRatio ℝ (m + 1) • v (m + 1)
  have hsum_eq : (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, n.symmetricChooseRatio ℝ k • v k) =
      fun n : ℕ ↦ ∑' m : ℕ, f n m := by
    funext n
    rw [sum_Icc_one_eq_sum_range_succ]
    symm
    refine tsum_eq_sum fun m hm ↦ ?_
    have hlt : n < m + 1 := by
      have hge : n ≤ m := Nat.not_lt.1 (Finset.mem_range.not.1 hm)
      omega
    simp [f, symmetricChooseRatio_eq_zero_of_lt ℝ hlt]
  rw [hsum_eq]
  refine tendsto_tsum_of_dominated_convergence hv ?_ ?_
  · intro m
    simpa only [one_smul] using
      (tendsto_symmetricChooseRatio_one (m + 1)).smul_const (v (m + 1))
  · refine Eventually.of_forall fun n m ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (symmetricChooseRatio_nonneg ℝ n (m + 1))]
    simpa only [one_mul] using
      mul_le_mul_of_nonneg_right (symmetricChooseRatio_le_one ℝ n (m + 1)) (norm_nonneg _)

/-- For any real sequence $R$ with $\sum_{m = 0}^{\infty} |R_{m + 1}| < \infty$, the
symmetric-binomial-ratio remainder sum
$\sum_{k = 1}^{n} |R_k| \left(1 - \frac{\binom{n}{k}}{\binom{n + k}{k}}\right)$ converges to $0$
as $n \to \infty$. -/
theorem tendsto_sum_Icc_abs_mul_one_sub_symmetricChooseRatio_of_summable
    {R : ℕ → ℝ} (hR : Summable (fun m : ℕ ↦ |R (m + 1)|)) :
    Tendsto (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, |R k| * (1 - n.symmetricChooseRatio ℝ k))
      atTop (𝓝 0) := by
  have hrew :
      (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, |R k| * (1 - n.symmetricChooseRatio ℝ k)) =
      fun n : ℕ ↦ (∑ m ∈ Finset.range n, |R (m + 1)|) -
        ∑ k ∈ Finset.Icc 1 n, n.symmetricChooseRatio ℝ k • |R k| := by
    funext n
    rw [← sum_Icc_one_eq_sum_range_succ (fun k ↦ |R k|) n, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [smul_eq_mul]
    ring
  rw [hrew, ← sub_self (∑' m : ℕ, |R (m + 1)|)]
  have h1 : Tendsto (fun n : ℕ ↦ ∑ m ∈ Finset.range n, |R (m + 1)|)
      atTop (𝓝 (∑' m : ℕ, |R (m + 1)|)) := hR.hasSum.tendsto_sum_nat
  have hv : Summable (fun m : ℕ ↦ ‖|R (m + 1)|‖) := by
    simpa only [Real.norm_eq_abs, abs_abs] using hR
  exact h1.sub (tendsto_sum_Icc_symmetricChooseRatio_smul_of_summable_norm hv)

/-- Linebarger–Zhao remainder limit under non-strict logarithmic power-law decay: if $a > 1$ and
$|R_k| \le M (\log k + 1)^c / k^a$ for all $k \ge 1$, then
$\sum_{k = 1}^{n} |R_k| \left(1 - \frac{\binom{n}{k}}{\binom{n + k}{k}}\right) \to 0$ as
$n \to \infty$. -/
theorem tendsto_sum_Icc_abs_mul_one_sub_choose_div_of_le_log_rpow
    {R : ℕ → ℝ} {M c a : ℝ} (ha : 1 < a)
    (hR : ∀ k : ℕ, 1 ≤ k → |R k| ≤ M * (Real.log (k : ℝ) + 1) ^ c / (k : ℝ) ^ a) :
    Tendsto (fun n : ℕ ↦
        ∑ k ∈ Finset.Icc 1 n, |R k| * (1 - (n.choose k : ℝ) / ((n + k).choose k : ℝ)))
      atTop (𝓝 0) := by
  have hsum : Summable (fun m : ℕ ↦ |R (m + 1)|) := by
    refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
      ((Real.summable_log_nat_add_one_rpow_div_rpow ha c).mul_left M)
    have hm := hR (m + 1) (Nat.succ_le_succ (Nat.zero_le m))
    simpa only [Nat.cast_add, Nat.cast_one, mul_div_assoc] using hm
  simpa only [choose_div_add_choose_eq_symmetricChooseRatio] using
    tendsto_sum_Icc_abs_mul_one_sub_symmetricChooseRatio_of_summable hsum

/-- Linebarger–Zhao remainder limit under strict logarithmic power-law decay: if $a > 1$ and
$|R_k| < M (\log k + 1)^c / k^a$ for all $k \ge 1$ (which automatically implies $0 < M$ from
$k = 1$), then
$\sum_{k = 1}^{n} |R_k| \left(1 - \frac{\binom{n}{k}}{\binom{n + k}{k}}\right) \to 0$ as
$n \to \infty$. -/
theorem tendsto_sum_Icc_abs_mul_one_sub_choose_div_of_lt_log_rpow
    {R : ℕ → ℝ} {M c a : ℝ} (ha : 1 < a)
    (hR : ∀ k : ℕ, 1 ≤ k → |R k| < M * (Real.log (k : ℝ) + 1) ^ c / (k : ℝ) ^ a) :
    Tendsto (fun n : ℕ ↦
        ∑ k ∈ Finset.Icc 1 n, |R k| * (1 - (n.choose k : ℝ) / ((n + k).choose k : ℝ)))
      atTop (𝓝 0) :=
  tendsto_sum_Icc_abs_mul_one_sub_choose_div_of_le_log_rpow ha fun k hk ↦ (hR k hk).le

end Nat
