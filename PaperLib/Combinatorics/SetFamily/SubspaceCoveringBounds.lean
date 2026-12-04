/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.LinearAlgebra.FiniteDimensional.GaussianBinomial
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import PaperLib.Combinatorics.SetFamily.GrassmannSpace
import PaperLib.LinearAlgebra.FiniteDimensional.SubspaceCount
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.FieldTheory.Finiteness
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Gaussian $q$-Binomial, Quotient-Projection, and Covering Bounds for Subspace Families

This module develops the pure natural-number Gaussian $q$-binomial inequalities and finite
vector-space counting, quotient-projection, cross-intersecting degree, and covering-number
induction bounds used to prove the Blokhuis–Brouwer–Chowdhury–Frankl–Mussche–Patkós–Szőnyi
vector-space Hilton–Milner theorem unconditionally under standard Lean axioms.

## Main results

- **Gaussian $q$-binomial estimates**: `hm_qBinom_mono_left`, `hm_pow_mul_qBinom_sub_sub_le`,
  `hm_pow_le_qBinom`, `hm_hiltonMilner_mono_v`, `hm_seventeen_mul_qBinom_le_eighteen_hm`,
  `hm_tau2_step_eq`, `hm_qBinom_two_diff_add_q`, `hm_tau2_case1c_arith`,
  `hm_covering_bound_le_of_large`.
- **Subspace counting and quotient projection**: `hm_natCard_subtype_le_of_imp`,
  `hm_exists_le_and_le_and_finrank_eq`, `hm_natCard_contains_eq`, `hm_natCard_disjoint_eq`,
  `hm_natCard_not_disjoint_eq`, `hm_natCard_le_and_inf_eq`, `hm_finrank_map_mkQ_eq`,
  `hm_quotient_fiber_card_le`, `hm_quotient_cross_projection`.
- **Cross-intersecting degree and covering bounds**: `hm_natCard_rank_one_le_of_cross_two`,
  `hm_natCard_avoid_subspace_le`, `hm_natCard_le_of_cross_two`, `hm_natCard_le_of_cross_three`,
  `hm_covering_degree_bound`, `hm_natCard_meet_subspace_le`.

## References

- A. Blokhuis, A. E. Brouwer, A. Chowdhury, P. Frankl, T. Mussche, B. Patkós, and T. Szőnyi,
  *A Hilton–Milner Theorem for Vector Spaces*, Electron. J. Combin. 17 (2010), no. 1, Research
  Paper 71, Theorem 1.2, doi:10.37236/343.
-/

public section

namespace PaperLib.Combinatorics.SetFamily

/-! ### 1. Gaussian $q$-Binomial Identities and Inequalities -/

/-- Explicit evaluation $\binom{2}{1}_q = q + 1$. -/
theorem hm_qBinom_two_one (q : ℕ) : qBinom q 2 1 = q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Explicit evaluation $\binom{3}{1}_q = q^2 + q + 1$. -/
theorem hm_qBinom_three_one (q : ℕ) : qBinom q 3 1 = q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Explicit evaluation $\binom{3}{2}_q = q^2 + q + 1$. -/
theorem hm_qBinom_three_two (q : ℕ) : qBinom q 3 2 = q ^ 2 + q + 1 := by
  have h := qBinom_symm q (n := 3) (k := 1) (by omega)
  simpa [hm_qBinom_three_one] using h

/-- Explicit evaluation $\binom{4}{1}_q = q^3 + q^2 + q + 1$. -/
theorem hm_qBinom_four_one (q : ℕ) : qBinom q 4 1 = q ^ 3 + q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_one]
  ring

private theorem qBinom_five_one (q : ℕ) :
    qBinom q 5 1 = q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_one]
  ring

private theorem qBinom_six_one (q : ℕ) :
    qBinom q 6 1 = q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 := by
  rw [qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- Explicit evaluation $\binom{5}{3}_q = q^6 + q^5 + 2q^4 + 2q^3 + 2q^2 + q + 1$. -/
theorem hm_qBinom_five_three (q : ℕ) :
    qBinom q 5 3 = q ^ 6 + q ^ 5 + 2 * q ^ 4 + 2 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
  have h52 : qBinom q 5 2 =
      q ^ 6 + q ^ 5 + 2 * q ^ 4 + 2 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
    rw [qBinom_succ_succ, hm_qBinom_four_one, qBinom_succ_succ, hm_qBinom_three_one,
      qBinom_succ_succ, hm_qBinom_two_one, qBinom_self]
    ring
  have hs := qBinom_symm q (n := 5) (k := 2) (by omega)
  simpa [h52] using hs

/-- Elementary geometric bound $\binom{n}{1}_q (q - 1) \le q^n$. -/
theorem hm_qBinom_one_right_mul_sub_one_le (q n : ℕ) :
    qBinom q n 1 * (q - 1) ≤ q ^ n := by
  rw [qBinom_one_right_mul_sub_one]
  exact Nat.sub_le _ _

/-- Leading-term lower bound $q^{n - 1} \le \binom{n}{1}_q$ for $n \ge 1$. -/
theorem hm_pow_pred_le_qBinom_one_right (q : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    q ^ (n - 1) ≤ qBinom q n 1 := by
  rw [qBinom_one_right]
  have hmem : n - 1 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
  exact Finset.single_le_sum (f := fun i ↦ q ^ i) (fun _ _ ↦ Nat.zero_le _) hmem

/-- Left monotonicity $\binom{n_1}{r}_q \le \binom{n_2}{r}_q$ for $n_1 \le n_2$. -/
theorem hm_qBinom_mono_left (q : ℕ) {n₁ n₂ r : ℕ} (h : n₁ ≤ n₂) :
    qBinom q n₁ r ≤ qBinom q n₂ r := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  clear h
  induction d with
  | zero => exact le_rfl
  | succ d ih =>
    refine ih.trans ?_
    cases r with
    | zero => simp
    | succ r =>
      rw [show n₁ + (d + 1) = (n₁ + d) + 1 by omega, qBinom_succ_succ_dual]
      exact Nat.le_add_left _ _

private theorem qBinom_succ_left_mul_pow_sub_one {q n s : ℕ} (hs : s ≤ n) :
    qBinom q (n + 1) s * (q ^ (n + 1 - s) - 1) = qBinom q n s * (q ^ (n + 1) - 1) := by
  rw [← qBinom_symm q (Nat.le_succ_of_le hs), ← qBinom_symm q hs,
    show n + 1 - s = (n - s) + 1 by omega]
  exact qBinom_succ_succ_mul_pow_sub_one q n (n - s)

private theorem pow_mul_qBinom_pred_pred_le {q m r : ℕ} (hq : 2 ≤ q) (hr : 1 ≤ r) (hrm : r ≤ m) :
    q ^ (m - r) * qBinom q (m - 1) (r - 1) ≤ qBinom q m r := by
  have hpos : 0 < q ^ r - 1 := by
    have hq1 : 1 < q ^ r := lt_of_lt_of_le (by omega : 1 < q) (Nat.le_self_pow (by omega) q)
    omega
  apply Nat.le_of_mul_le_mul_right _ hpos
  have heq := qBinom_succ_succ_mul_pow_sub_one q (m - 1) (r - 1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ m), Nat.sub_add_cancel hr] at heq
  rw [heq]
  have hmul : q ^ (m - r) * (q ^ r - 1) ≤ q ^ m - 1 := by
    have h1 : 1 ≤ q ^ (m - r) := Nat.one_le_pow _ _ (by omega)
    have h2 : 1 ≤ q ^ r := Nat.one_le_pow _ _ (by omega)
    have hpow : q ^ (m - r) * q ^ r = q ^ m := by rw [← pow_add, Nat.sub_add_cancel hrm]
    zify [h1, h2, Nat.one_le_pow m q (by omega)]
    have hpowZ : (q : ℤ) ^ (m - r) * (q : ℤ) ^ r = (q : ℤ) ^ m := by exact_mod_cast hpow
    have h1Z : (1 : ℤ) ≤ (q : ℤ) ^ (m - r) := by exact_mod_cast h1
    nlinarith
  calc
    q ^ (m - r) * qBinom q (m - 1) (r - 1) * (q ^ r - 1)
      = qBinom q (m - 1) (r - 1) * (q ^ (m - r) * (q ^ r - 1)) := by ring
    _ ≤ qBinom q (m - 1) (r - 1) * (q ^ m - 1) := Nat.mul_le_mul_left _ hmul

/-- Iterated diagonal step-down inequality $q^{s(m - r)} \binom{m - s}{r - s}_q \le \binom{m}{r}_q$
for $q \ge 2$ and $s \le r \le m$. -/
theorem hm_pow_mul_qBinom_sub_sub_le {q m r s : ℕ} (hq : 2 ≤ q) (hs : s ≤ r) (hrm : r ≤ m) :
    q ^ (s * (m - r)) * qBinom q (m - s) (r - s) ≤ qBinom q m r := by
  induction s generalizing m r with
  | zero => simp
  | succ s ih =>
    have h1 := pow_mul_qBinom_pred_pred_le hq (by omega : 1 ≤ r) hrm
    have h2 := ih (m := m - 1) (r := r - 1) (by omega) (by omega)
    rw [show m - 1 - (r - 1) = m - r by omega, show m - 1 - s = m - (s + 1) by omega,
      show r - 1 - s = r - (s + 1) by omega] at h2
    calc
      q ^ ((s + 1) * (m - r)) * qBinom q (m - (s + 1)) (r - (s + 1))
        = q ^ (m - r) * (q ^ (s * (m - r)) * qBinom q (m - (s + 1)) (r - (s + 1))) := by
          rw [add_mul, one_mul, add_comm, pow_add, mul_assoc]
      _ ≤ q ^ (m - r) * qBinom q (m - 1) (r - 1) := Nat.mul_le_mul_left _ h2
      _ ≤ qBinom q m r := h1

/-- Leading-power lower bound $q^{r(m - r)} \le \binom{m}{r}_q$ for $q \ge 2$ and $r \le m$. -/
theorem hm_pow_le_qBinom {q m r : ℕ} (hq : 2 ≤ q) (hrm : r ≤ m) :
    q ^ (r * (m - r)) ≤ qBinom q m r := by
  simpa using hm_pow_mul_qBinom_sub_sub_le hq le_rfl hrm

private theorem qBinom_telescope (q : ℕ) {m r t : ℕ} (ht : t ≤ m) :
    q ^ (t * (r + 1)) * qBinom q (m - t) (r + 1) +
        ∑ j ∈ Finset.range t, q ^ (j * (r + 1)) * qBinom q (m - 1 - j) r =
      qBinom q m (r + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Finset.sum_range_succ]
    have hpas : qBinom q (m - t) (r + 1) =
        q ^ (r + 1) * qBinom q (m - (t + 1)) (r + 1) + qBinom q (m - 1 - t) r := by
      have hm : m - t = (m - (t + 1)) + 1 := by omega
      have hm1 : m - 1 - t = m - (t + 1) := by omega
      rw [hm, hm1, qBinom_succ_succ]
    have hexp : t * (r + 1) + (r + 1) = (t + 1) * (r + 1) := by ring
    calc
      q ^ ((t + 1) * (r + 1)) * qBinom q (m - (t + 1)) (r + 1) +
          (∑ j ∈ Finset.range t, q ^ (j * (r + 1)) * qBinom q (m - 1 - j) r +
            q ^ (t * (r + 1)) * qBinom q (m - 1 - t) r)
        = q ^ (t * (r + 1)) *
            (q ^ (r + 1) * qBinom q (m - (t + 1)) (r + 1) + qBinom q (m - 1 - t) r) +
            ∑ j ∈ Finset.range t, q ^ (j * (r + 1)) * qBinom q (m - 1 - j) r := by
          rw [← hexp, pow_add]; ring
      _ = q ^ (t * (r + 1)) * qBinom q (m - t) (r + 1) +
            ∑ j ∈ Finset.range t, q ^ (j * (r + 1)) * qBinom q (m - 1 - j) r := by rw [hpas]
      _ = qBinom q m (r + 1) := ih (by omega)

private theorem hiltonMilner_diff_eq_sum (q : ℕ) {v k : ℕ} (hk : 2 ≤ k) (hkv : k + 1 ≤ v) :
    qBinom q (v - 1) (k - 1) - q ^ (k * (k - 1)) * qBinom q (v - k - 1) (k - 1) =
      ∑ j ∈ Finset.range k, q ^ (j * (k - 1)) * qBinom q (v - 2 - j) (k - 2) := by
  have htel := qBinom_telescope q (m := v - 1) (r := k - 2) (t := k) (by omega)
  rw [show k - 2 + 1 = k - 1 by omega, show v - 1 - k = v - k - 1 by omega,
    show v - 1 - 1 = v - 2 by omega] at htel
  omega

/-- Monotonicity of the Hilton–Milner bound in the ambient dimension $v$. -/
theorem hm_hiltonMilner_mono_v (q : ℕ) {v₁ v₂ k : ℕ} (hk : 2 ≤ k) (hv₁ : k + 1 ≤ v₁)
    (hv : v₁ ≤ v₂) :
    qBinom q (v₁ - 1) (k - 1) - q ^ (k * (k - 1)) * qBinom q (v₁ - k - 1) (k - 1) + q ^ k ≤
      qBinom q (v₂ - 1) (k - 1) - q ^ (k * (k - 1)) * qBinom q (v₂ - k - 1) (k - 1) + q ^ k := by
  rw [hiltonMilner_diff_eq_sum q hk hv₁, hiltonMilner_diff_eq_sum q hk (by omega)]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun j _ ↦ ?_) _
  exact Nat.mul_le_mul_left _ (hm_qBinom_mono_left q (by omega))

private theorem qBinom_termwise_exact {q m r j : ℕ} (hq : 2 ≤ q) (h : r + j ≤ m) :
    ((q - 1) * q ^ (m - j - r) - 1) * (q ^ j * qBinom q m r) ≤
      (q - 1) * q ^ (m - j - r) * (q ^ (j * (r + 1)) * qBinom q (m - j) r) := by
  induction j with
  | zero =>
    simp only [Nat.sub_zero, pow_zero, one_mul, zero_mul]
    exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  | succ j ih =>
    have ih' := ih (by omega)
    set M' : ℕ := q ^ (m - (j + 1) - r)
    have hM' : 1 ≤ M' := Nat.one_le_pow _ _ (by omega)
    have hqM : q ^ (m - j - r) = q * M' := by
      rw [show m - j - r = (m - (j + 1) - r) + 1 by omega, pow_succ']
    rw [hqM] at ih'
    have hstep_eq :=
      qBinom_succ_left_mul_pow_sub_one (q := q) (n := m - (j + 1)) (s := r) (by omega)
    rw [show m - (j + 1) + 1 = m - j by omega,
      show m - j - r = (m - (j + 1) - r) + 1 by omega, pow_succ'] at hstep_eq
    have hstep : qBinom q (m - j) r * (q * M' - 1) ≤
        qBinom q (m - (j + 1)) r * (q ^ r * (q * M')) := by
      rw [hstep_eq]
      refine Nat.mul_le_mul_left _ ?_
      have hpow : q ^ (m - j) = q ^ r * (q * M') := by
        rw [← pow_succ', ← pow_add, show r + (m - (j + 1) - r + 1) = m - j by omega]
      rw [hpow]
      exact Nat.sub_le _ _
    have halg : q ^ 2 * M' * ((q - 1) * M' - 1) ≤ ((q - 1) * (q * M') - 1) * (q * M' - 1) := by
      have h1 : 1 ≤ (q - 1) * M' := Nat.mul_pos (by omega) hM'
      have h2 : 1 ≤ (q - 1) * (q * M') := Nat.mul_pos (by omega) (Nat.mul_pos (by omega) hM')
      have h3 : 1 ≤ q * M' := Nat.mul_pos (by omega) hM'
      zify [h1, h2, h3, (by omega : 1 ≤ q)]
      nlinarith
    have hpos : 0 < q ^ 2 * M' := Nat.mul_pos (by positivity) hM'
    apply Nat.le_of_mul_le_mul_left _ hpos
    have hmul1 : q ^ 2 * M' * (((q - 1) * M' - 1) * (q ^ (j + 1) * qBinom q m r)) ≤
        ((q - 1) * (q * M') - 1) * (q ^ j * qBinom q m r) * (q * (q * M' - 1)) := by
      calc
        q ^ 2 * M' * (((q - 1) * M' - 1) * (q ^ (j + 1) * qBinom q m r))
          = q ^ 2 * M' * ((q - 1) * M' - 1) * (q * (q ^ j * qBinom q m r)) := by
            rw [pow_succ]; ring
        _ ≤ ((q - 1) * (q * M') - 1) * (q * M' - 1) * (q * (q ^ j * qBinom q m r)) :=
            Nat.mul_le_mul_right _ halg
        _ = ((q - 1) * (q * M') - 1) * (q ^ j * qBinom q m r) * (q * (q * M' - 1)) := by ring
    have hmul2 : ((q - 1) * (q * M') - 1) * (q ^ j * qBinom q m r) * (q * (q * M' - 1)) ≤
        (q - 1) * (q * M') * (q ^ (j * (r + 1)) * qBinom q (m - j) r) * (q * (q * M' - 1)) :=
      Nat.mul_le_mul_right _ ih'
    have hmul3 : (q - 1) * (q * M') * (q ^ (j * (r + 1)) * qBinom q (m - j) r) *
          (q * (q * M' - 1)) ≤
        q ^ 2 * M' * ((q - 1) * M' * (q ^ ((j + 1) * (r + 1)) * qBinom q (m - (j + 1)) r)) := by
      have hexp : (j + 1) * (r + 1) = j * (r + 1) + r + 1 := by ring
      calc
        (q - 1) * (q * M') * (q ^ (j * (r + 1)) * qBinom q (m - j) r) * (q * (q * M' - 1))
          = (q - 1) * (q * M') * q * q ^ (j * (r + 1)) * (qBinom q (m - j) r * (q * M' - 1)) := by
            ring
        _ ≤ (q - 1) * (q * M') * q * q ^ (j * (r + 1)) *
              (qBinom q (m - (j + 1)) r * (q ^ r * (q * M'))) := Nat.mul_le_mul_left _ hstep
        _ = q ^ 2 * M' * ((q - 1) * M' *
              (q ^ ((j + 1) * (r + 1)) * qBinom q (m - (j + 1)) r)) := by
            rw [hexp, pow_add, pow_add, pow_one]; ring
    exact hmul1.trans (hmul2.trans hmul3)

private theorem seventeen_mul_le_eighteen_mul_qBinom {q m r j : ℕ} (hq : 3 ≤ q)
    (h : r + j + 2 ≤ m) :
    17 * (q ^ j * qBinom q m r) ≤ 18 * (q ^ (j * (r + 1)) * qBinom q (m - j) r) := by
  have hex := qBinom_termwise_exact (q := q) (m := m) (r := r) (j := j) (by omega) (by omega)
  set A : ℕ := (q - 1) * q ^ (m - j - r)
  have hA : 18 ≤ A := by
    have hq2 : 9 ≤ q ^ (m - j - r) :=
      calc 9 = 3 ^ 2 := by norm_num
        _ ≤ q ^ 2 := Nat.pow_le_pow_left hq 2
        _ ≤ q ^ (m - j - r) := Nat.pow_le_pow_right (by omega) (by omega)
    have : 2 * 9 ≤ (q - 1) * q ^ (m - j - r) := Nat.mul_le_mul (by omega) hq2
    omega
  have hcross : 17 * A ≤ 18 * (A - 1) := by omega
  apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < A)
  calc
    A * (17 * (q ^ j * qBinom q m r))
      = 17 * A * (q ^ j * qBinom q m r) := by ring
    _ ≤ 18 * (A - 1) * (q ^ j * qBinom q m r) := Nat.mul_le_mul_right _ hcross
    _ = 18 * ((A - 1) * (q ^ j * qBinom q m r)) := by ring
    _ ≤ 18 * (A * (q ^ (j * (r + 1)) * qBinom q (m - j) r)) := Nat.mul_le_mul_left _ hex
    _ = A * (18 * (q ^ (j * (r + 1)) * qBinom q (m - j) r)) := by ring

/-- Key lower bound comparing the Hilton–Milner bound against
$\binom{k}{1}_q \binom{v - 2}{k - 2}_q$ for $q \ge 3$, $k \ge 2$, and $v \ge 2k + 1$:
$17 \binom{k}{1}_q \binom{v - 2}{k - 2}_q \le 18 \cdot \mathrm{HM}(q, v, k)$. -/
theorem hm_seventeen_mul_qBinom_le_eighteen_hm {q v k : ℕ} (hq : 3 ≤ q) (hk : 2 ≤ k)
    (hkv : 2 * k + 1 ≤ v) :
    17 * (qBinom q k 1 * qBinom q (v - 2) (k - 2)) ≤
      18 * (qBinom q (v - 1) (k - 1) - q ^ (k * (k - 1)) * qBinom q (v - k - 1) (k - 1) +
        q ^ k) := by
  have hsum :
      17 * (qBinom q k 1 * qBinom q (v - 2) (k - 2)) ≤
        18 * (∑ j ∈ Finset.range k, q ^ (j * (k - 1)) * qBinom q (v - 2 - j) (k - 2)) := by
    rw [qBinom_one_right, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    have hjlt : j < k := Finset.mem_range.mp hj
    have h17 := seventeen_mul_le_eighteen_mul_qBinom (q := q) (m := v - 2) (r := k - 2) (j := j)
      hq (by omega)
    simpa [show k - 2 + 1 = k - 1 by omega] using h17
  rw [← hiltonMilner_diff_eq_sum q hk (by omega)] at hsum
  exact hsum.trans (Nat.mul_le_mul_left 18 (Nat.le_add_right _ _))

/-- Exact Pascal recombination identity for the $\tau = 2$ quotient reduction. -/
theorem hm_tau2_step_eq (q : ℕ) {v k : ℕ} (hk : 2 ≤ k) (hkv : 2 * k + 1 ≤ v) :
    qBinom q (v - 2) (k - 2) +
        q ^ (k - 1) *
          (qBinom q (v - 2) (k - 1) -
            q ^ ((k - 1) * (k - 1)) * qBinom q (v - k - 1) (k - 1) + q) =
      qBinom q (v - 1) (k - 1) -
        q ^ (k * (k - 1)) * qBinom q (v - k - 1) (k - 1) + q ^ k := by
  have hle : q ^ ((k - 1) * (k - 1)) * qBinom q (v - k - 1) (k - 1) ≤
      qBinom q (v - 2) (k - 1) := by
    have htel := qBinom_telescope q (m := v - 2) (r := k - 2) (t := k - 1) (by omega)
    rw [show k - 2 + 1 = k - 1 by omega, show v - 2 - (k - 1) = v - k - 1 by omega] at htel
    omega
  have hpas : qBinom q (v - 1) (k - 1) =
      q ^ (k - 1) * qBinom q (v - 2) (k - 1) + qBinom q (v - 2) (k - 2) := by
    have h := qBinom_succ_succ q (v - 2) (k - 2)
    rwa [show v - 2 + 1 = v - 1 by omega, show k - 2 + 1 = k - 1 by omega] at h
  have hpow1 : q ^ (k - 1) * q ^ ((k - 1) * (k - 1)) = q ^ (k * (k - 1)) := by
    rw [← pow_add]
    congr 1
    zify [(by omega : 1 ≤ k)]
    ring
  have hpow2 : q ^ (k - 1) * q = q ^ k := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hle2 : q ^ (k * (k - 1)) * qBinom q (v - k - 1) (k - 1) ≤
      q ^ (k - 1) * qBinom q (v - 2) (k - 1) := by
    rw [← hpow1, mul_assoc]
    exact Nat.mul_le_mul_left _ hle
  rw [Nat.mul_add, Nat.mul_sub, ← mul_assoc, hpow1, hpow2, hpas]
  omega

/-- Exact identity $\binom{w}{2}_q - q^4 \binom{w - 2}{2}_q + q = (q + 1) \binom{w - 1}{1}_q$. -/
theorem hm_qBinom_two_diff_add_q (q : ℕ) {w : ℕ} (hw : 2 ≤ w) :
    qBinom q w 2 - q ^ 4 * qBinom q (w - 2) 2 + q = (q + 1) * qBinom q (w - 1) 1 := by
  have h1 : qBinom q w 2 = q ^ 2 * qBinom q (w - 1) 2 + qBinom q (w - 1) 1 := by
    have h := qBinom_succ_succ q (w - 1) 1
    rwa [show w - 1 + 1 = w by omega] at h
  have h2 : qBinom q (w - 1) 2 = q ^ 2 * qBinom q (w - 2) 2 + qBinom q (w - 2) 1 := by
    have h := qBinom_succ_succ q (w - 2) 1
    rwa [show w - 2 + 1 = w - 1 by omega] at h
  have h3 : qBinom q (w - 1) 1 = q * qBinom q (w - 2) 1 + 1 := by
    have h := qBinom_succ_succ q (w - 2) 0
    rw [show w - 2 + 1 = w - 1 by omega, pow_one, qBinom_zero_right] at h
    exact h
  rw [h1, h2]
  have h4 : q ^ 2 * (q ^ 2 * qBinom q (w - 2) 2 + qBinom q (w - 2) 1) + qBinom q (w - 1) 1 =
      q ^ 4 * qBinom q (w - 2) 2 + q ^ 2 * qBinom q (w - 2) 1 + qBinom q (w - 1) 1 := by ring
  rw [h4, Nat.add_assoc, Nat.add_sub_cancel_left, h3]
  ring

/-- Numerical inequality closing the $\tau = 2$, $r \ge 3$ subcase for $q \ge 3$ and
$w \ge 2r + 1$. -/
theorem hm_tau2_case1c_arith {q w r : ℕ} (hq : 3 ≤ q) (hr : 3 ≤ r) (hw : 2 * r + 1 ≤ w) :
    q ^ (r - 1) * qBinom q r 1 * qBinom q (w - 2) (r - 2) + q * qBinom q (w - 1) (r - 1) ≤
      q ^ (r * (r - 1)) * qBinom q (w - r) (r - 1) := by
  have h17 := seventeen_mul_le_eighteen_mul_qBinom (q := q) (m := w - 1) (r := r - 1) (j := r - 1)
    hq (by omega)
  rw [show r - 1 + 1 = r by omega, show (r - 1) * r = r * (r - 1) by ring,
    show w - 1 - (r - 1) = w - r by omega] at h17
  have hterm2 : 3 * (q * qBinom q (w - 1) (r - 1)) ≤ q ^ (r - 1) * qBinom q (w - 1) (r - 1) := by
    have hq3 : 3 * q ≤ q ^ (r - 1) :=
      calc 3 * q ≤ q * q := Nat.mul_le_mul_right q hq
        _ = q ^ 2 := by ring
        _ ≤ q ^ (r - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      3 * (q * qBinom q (w - 1) (r - 1)) = 3 * q * qBinom q (w - 1) (r - 1) := by ring
      _ ≤ q ^ (r - 1) * qBinom q (w - 1) (r - 1) := Nat.mul_le_mul_right _ hq3
  have hterm1 :
      6 * (qBinom q r 1 * qBinom q (w - 2) (r - 2)) ≤ qBinom q (w - 1) (r - 1) := by
    have hstep := pow_mul_qBinom_pred_pred_le (q := q) (m := w - 1) (r := r - 1) (by omega)
      (by omega) (by omega)
    rw [show w - 1 - (r - 1) = w - r by omega, show w - 1 - 1 = w - 2 by omega,
      show r - 1 - 1 = r - 2 by omega] at hstep
    have h6 : 6 * qBinom q r 1 ≤ q ^ (w - r) := by
      have hb : qBinom q r 1 * 2 ≤ q ^ r :=
        (Nat.mul_le_mul_left _ (by omega : 2 ≤ q - 1)).trans
          (hm_qBinom_one_right_mul_sub_one_le q r)
      calc
        6 * qBinom q r 1 = 3 * (qBinom q r 1 * 2) := by ring
        _ ≤ q * q ^ r := Nat.mul_le_mul hq hb
        _ = q ^ (r + 1) := by rw [pow_succ']
        _ ≤ q ^ (w - r) := Nat.pow_le_pow_right (by omega) (by omega)
    calc
      6 * (qBinom q r 1 * qBinom q (w - 2) (r - 2))
        = (6 * qBinom q r 1) * qBinom q (w - 2) (r - 2) := by ring
      _ ≤ q ^ (w - r) * qBinom q (w - 2) (r - 2) := Nat.mul_le_mul_right _ h6
      _ ≤ qBinom q (w - 1) (r - 1) := hstep
  have h1 : 17 * (q ^ (r - 1) * qBinom q r 1 * qBinom q (w - 2) (r - 2)) ≤
      3 * (q ^ (r * (r - 1)) * qBinom q (w - r) (r - 1)) := by
    have : 6 * (17 * (q ^ (r - 1) * qBinom q r 1 * qBinom q (w - 2) (r - 2))) ≤
        6 * (3 * (q ^ (r * (r - 1)) * qBinom q (w - r) (r - 1))) := by
      calc
        6 * (17 * (q ^ (r - 1) * qBinom q r 1 * qBinom q (w - 2) (r - 2)))
          = 17 * (q ^ (r - 1) * (6 * (qBinom q r 1 * qBinom q (w - 2) (r - 2)))) := by ring
        _ ≤ 17 * (q ^ (r - 1) * qBinom q (w - 1) (r - 1)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hterm1)
        _ ≤ 18 * (q ^ (r * (r - 1)) * qBinom q (w - r) (r - 1)) := h17
        _ = 6 * (3 * (q ^ (r * (r - 1)) * qBinom q (w - r) (r - 1))) := by ring
    omega
  have h2 : 17 * (q * qBinom q (w - 1) (r - 1)) ≤
      6 * (q ^ (r * (r - 1)) * qBinom q (w - r) (r - 1)) := by
    have : 3 * (17 * (q * qBinom q (w - 1) (r - 1))) ≤
        3 * (6 * (q ^ (r * (r - 1)) * qBinom q (w - r) (r - 1))) := by
      calc
        3 * (17 * (q * qBinom q (w - 1) (r - 1)))
          = 17 * (3 * (q * qBinom q (w - 1) (r - 1))) := by ring
        _ ≤ 17 * (q ^ (r - 1) * qBinom q (w - 1) (r - 1)) := Nat.mul_le_mul_left _ hterm2
        _ ≤ 18 * (q ^ (r * (r - 1)) * qBinom q (w - r) (r - 1)) := h17
        _ = 3 * (6 * (q ^ (r * (r - 1)) * qBinom q (w - r) (r - 1))) := by ring
    omega
  omega

/-- Closed-form Hilton–Milner bound for $k = 3, v = 7$. -/
theorem hm_k3_v7_eq (q : ℕ) :
    qBinom q 6 2 - q ^ 6 * qBinom q 3 2 + q ^ 3 =
      q ^ 6 + 2 * q ^ 5 + 3 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
  have h := hiltonMilner_diff_eq_sum q (v := 7) (k := 3) (by omega) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.reduceSub, Nat.reduceMul, pow_zero, one_mul, qBinom_five_one, hm_qBinom_four_one,
    hm_qBinom_three_one] at h
  rw [show qBinom q 6 2 - q ^ 6 * qBinom q 3 2 =
      q ^ 4 + q ^ 3 + q ^ 2 + q + 1 + q ^ 2 * (q ^ 3 + q ^ 2 + q + 1) +
        q ^ 4 * (q ^ 2 + q + 1) from h]
  ring

/-- Closed-form Hilton–Milner bound for $k = 3, v = 8$. -/
theorem hm_k3_v8_eq (q : ℕ) :
    qBinom q 7 2 - q ^ 6 * qBinom q 4 2 + q ^ 3 =
      q ^ 7 + 2 * q ^ 6 + 3 * q ^ 5 + 3 * q ^ 4 + 3 * q ^ 3 + 2 * q ^ 2 + q + 1 := by
  have h := hiltonMilner_diff_eq_sum q (v := 8) (k := 3) (by omega) (by omega)
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
  simp only [Nat.reduceSub, Nat.reduceMul, pow_zero, one_mul, qBinom_six_one, qBinom_five_one,
    hm_qBinom_four_one] at h
  rw [show qBinom q 7 2 - q ^ 6 * qBinom q 4 2 =
      q ^ 5 + q ^ 4 + q ^ 3 + q ^ 2 + q + 1 + q ^ 2 * (q ^ 4 + q ^ 3 + q ^ 2 + q + 1) +
        q ^ 4 * (q ^ 3 + q ^ 2 + q + 1) from h]
  ring

/-- Covering-number bound vs. Hilton–Milner bound when $v \ge 2k + 2$ or $t \ge 5$ ($k \ge 4$,
$q \ge 3$, $3 \le t \le k$). -/
theorem hm_covering_bound_le_of_large {q v k t : ℕ} (hq : 3 ≤ q) (hk : 4 ≤ k)
    (ht3 : 3 ≤ t) (htk : t ≤ k) (hkv : 2 * k + 1 ≤ v) (hcase : 2 * k + 2 ≤ v ∨ 5 ≤ t) :
    qBinom q t 1 * qBinom q k 1 ^ (t - 1) * qBinom q (v - t) (k - t) ≤
      qBinom q (v - 1) (k - 1) - q ^ (k * (k - 1)) * qBinom q (v - k - 1) (k - 1) + q ^ k := by
  set X := qBinom q (v - 2) (k - 2)
  set B := qBinom q t 1 * qBinom q k 1 ^ (t - 1) * qBinom q (v - t) (k - t)
  have hstep : q ^ ((t - 2) * (v - k)) * qBinom q (v - t) (k - t) ≤ X := by
    have hs := hm_pow_mul_qBinom_sub_sub_le (q := q) (m := v - 2) (r := k - 2) (s := t - 2)
      (by omega) (by omega) (by omega)
    simpa [show v - 2 - (k - 2) = v - k by omega, show v - 2 - (t - 2) = v - t by omega,
      show k - 2 - (t - 2) = k - t by omega] using hs
  have hB1 : (q - 1) ^ (t - 1) * q ^ ((t - 2) * (v - k)) * B ≤
      q ^ (t + (t - 2) * k) * (qBinom q k 1 * X) := by
    have ht1 : qBinom q t 1 * (q - 1) ≤ q ^ t := hm_qBinom_one_right_mul_sub_one_le q t
    have hk1 : (qBinom q k 1 * (q - 1)) ^ (t - 2) ≤ q ^ ((t - 2) * k) := by
      calc
        (qBinom q k 1 * (q - 1)) ^ (t - 2) ≤ (q ^ k) ^ (t - 2) :=
          Nat.pow_le_pow_left (hm_qBinom_one_right_mul_sub_one_le q k) (t - 2)
        _ = q ^ ((t - 2) * k) := by rw [← pow_mul, mul_comm]
    have hrew : (q - 1) ^ (t - 1) * q ^ ((t - 2) * (v - k)) * B =
        (qBinom q t 1 * (q - 1)) * (qBinom q k 1 * (q - 1)) ^ (t - 2) *
          (qBinom q k 1 * (q ^ ((t - 2) * (v - k)) * qBinom q (v - t) (k - t))) := by
      have ht' : t - 1 = (t - 2) + 1 := by omega
      simp only [B, ht', pow_succ, mul_pow]
      ring
    rw [hrew]
    calc
      (qBinom q t 1 * (q - 1)) * (qBinom q k 1 * (q - 1)) ^ (t - 2) *
          (qBinom q k 1 * (q ^ ((t - 2) * (v - k)) * qBinom q (v - t) (k - t)))
        ≤ q ^ t * q ^ ((t - 2) * k) * (qBinom q k 1 * X) :=
          Nat.mul_le_mul (Nat.mul_le_mul ht1 hk1) (Nat.mul_le_mul_left _ hstep)
      _ = q ^ (t + (t - 2) * k) * (qBinom q k 1 * X) := by rw [pow_add]
  have hfactor : 4 * q ^ (t + (t - 2) * k) ≤ 3 * ((q - 1) ^ (t - 1) * q ^ ((t - 2) * (v - k))) := by
    rcases hcase with hv2 | ht5
    · have hexp : t + (t - 2) * k ≤ (t - 2) * (v - k) + 1 := by
        zify [(by omega : 2 ≤ t), (by omega : k ≤ v)]; nlinarith
      have hq4 : 4 * q ≤ 3 * (q - 1) ^ (t - 1) := by
        have hsq : (q - 1) ^ 2 ≤ (q - 1) ^ (t - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : 4 * q ≤ 3 * (q - 1) ^ 2 := by zify [(by omega : 1 ≤ q)]; nlinarith
        exact h3.trans (Nat.mul_le_mul_left 3 hsq)
      calc
        4 * q ^ (t + (t - 2) * k) ≤ 4 * q ^ ((t - 2) * (v - k) + 1) :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) hexp)
        _ = (4 * q) * q ^ ((t - 2) * (v - k)) := by rw [pow_succ]; ring
        _ ≤ (3 * (q - 1) ^ (t - 1)) * q ^ ((t - 2) * (v - k)) := Nat.mul_le_mul_right _ hq4
        _ = 3 * ((q - 1) ^ (t - 1) * q ^ ((t - 2) * (v - k))) := by ring
    · have hexp : t + (t - 2) * k ≤ (t - 2) * (v - k) + 2 := by
        zify [(by omega : 2 ≤ t), (by omega : k ≤ v)]; nlinarith
      have hq4 : 4 * q ^ 2 ≤ 3 * (q - 1) ^ (t - 1) := by
        have h4 : (q - 1) ^ 4 ≤ (q - 1) ^ (t - 1) :=
          Nat.pow_le_pow_right (by omega) (by omega)
        have h3 : 4 * q ^ 2 ≤ 3 * (q - 1) ^ 4 := by
          have h2 : 4 * q ≤ 3 * (q - 1) ^ 2 := by zify [(by omega : 1 ≤ q)]; nlinarith
          have h1 : q ≤ (q - 1) ^ 2 := by zify [(by omega : 1 ≤ q)]; nlinarith
          calc
            4 * q ^ 2 = (4 * q) * q := by ring
            _ ≤ (3 * (q - 1) ^ 2) * (q - 1) ^ 2 := Nat.mul_le_mul h2 h1
            _ = 3 * (q - 1) ^ 4 := by ring
        exact h3.trans (Nat.mul_le_mul_left 3 h4)
      calc
        4 * q ^ (t + (t - 2) * k) ≤ 4 * q ^ ((t - 2) * (v - k) + 2) :=
          Nat.mul_le_mul_left 4 (Nat.pow_le_pow_right (by omega) hexp)
        _ = (4 * q ^ 2) * q ^ ((t - 2) * (v - k)) := by rw [pow_add]; ring
        _ ≤ (3 * (q - 1) ^ (t - 1)) * q ^ ((t - 2) * (v - k)) := Nat.mul_le_mul_right _ hq4
        _ = 3 * ((q - 1) ^ (t - 1) * q ^ ((t - 2) * (v - k))) := by ring
  have hB4 : 4 * B ≤ 3 * (qBinom q k 1 * X) := by
    have hpos : 0 < (q - 1) ^ (t - 1) * q ^ ((t - 2) * (v - k)) :=
      Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
    apply Nat.le_of_mul_le_mul_left _ hpos
    calc
      (q - 1) ^ (t - 1) * q ^ ((t - 2) * (v - k)) * (4 * B)
        = 4 * ((q - 1) ^ (t - 1) * q ^ ((t - 2) * (v - k)) * B) := by ring
      _ ≤ 4 * (q ^ (t + (t - 2) * k) * (qBinom q k 1 * X)) := Nat.mul_le_mul_left 4 hB1
      _ = (4 * q ^ (t + (t - 2) * k)) * (qBinom q k 1 * X) := by ring
      _ ≤ (3 * ((q - 1) ^ (t - 1) * q ^ ((t - 2) * (v - k)))) * (qBinom q k 1 * X) :=
          Nat.mul_le_mul_right _ hfactor
      _ = (q - 1) ^ (t - 1) * q ^ ((t - 2) * (v - k)) * (3 * (qBinom q k 1 * X)) := by ring
  have h17 := hm_seventeen_mul_qBinom_le_eighteen_hm hq (by omega) hkv
  dsimp only [B, X] at hB4
  omega

/-! ### 2. Subspace Counting, Quotient Projection, and Covering Helpers -/

section SubspaceHelpers

variable {F V : Type*} [DivisionRing F] [Finite F] [AddCommGroup V] [Module F V]
  [FiniteDimensional F V]

/-- Finiteness of `Submodule F V` over a finite division ring. -/
theorem hm_finite_submodule : Finite (Submodule F V) := by
  have : Finite V := Module.finite_of_finite F
  exact Finite.of_injective (fun U : Submodule F V ↦ (U : Set V)) SetLike.coe_injective

/-- Fiber sum identity for `Nat.card`. -/
theorem hm_natCard_eq_sum_fibers {α β : Type*} [Finite α] [Fintype β] (f : α → β) :
    Nat.card α = ∑ b : β, Nat.card {a : α // f a = b} := by
  classical
  let _ : Fintype α := Fintype.ofFinite α
  rw [Nat.card_eq_fintype_card, ← Fintype.card_congr (Equiv.sigmaFiberEquiv f), Fintype.card_sigma]
  exact Finset.sum_congr rfl fun _ _ ↦ (Nat.card_eq_fintype_card).symm

/-- Uniform fiber upper bound for `Nat.card`. -/
theorem hm_natCard_le_mul_of_fibers {α β : Type*} [Finite α] [Finite β] (f : α → β)
    (C : ℕ) (hC : ∀ b : β, Nat.card {a : α // f a = b} ≤ C) :
    Nat.card α ≤ Nat.card β * C := by
  let _ : Fintype β := Fintype.ofFinite β
  rw [hm_natCard_eq_sum_fibers f, Nat.card_eq_fintype_card]
  calc
    ∑ b : β, Nat.card {a : α // f a = b} ≤ ∑ _b : β, C := Finset.sum_le_sum fun b _ ↦ hC b
    _ = Fintype.card β * C := by simp

/-- Dichotomy cardinality split for a predicate `q` on `{a // p a}`. -/
theorem hm_natCard_subtype_split {α : Type*} [Finite α] (p q : α → Prop) :
    Nat.card {a : α // p a} =
      Nat.card {a : α // p a ∧ q a} + Nat.card {a : α // p a ∧ ¬ q a} := by
  classical
  let e : {a : α // p a} ≃ {a : α // p a ∧ q a} ⊕ {a : α // p a ∧ ¬ q a} :=
    { toFun := fun x ↦ if h : q x.1 then Sum.inl ⟨x.1, x.2, h⟩ else Sum.inr ⟨x.1, x.2, h⟩
      invFun := Sum.elim (fun x ↦ ⟨x.1, x.2.1⟩) (fun x ↦ ⟨x.1, x.2.1⟩)
      left_inv := fun x ↦ by by_cases h : q x.1 <;> simp [h]
      right_inv := fun s ↦ by
        rcases s with ⟨a, hp, hq⟩ | ⟨a, hp, hnq⟩
        · simp [hq]
        · simp [hnq] }
  rw [Nat.card_congr e, Nat.card_sum]

/-- Monotonicity of `Nat.card` under predicate implication. -/
theorem hm_natCard_subtype_le_of_imp {α : Type*} [Finite α] {p q : α → Prop}
    (h : ∀ a, p a → q a) : Nat.card {a : α // p a} ≤ Nat.card {a : α // q a} :=
  Nat.card_le_card_of_injective (fun x ↦ ⟨x.1, h x.1 x.2⟩) fun _ _ hxy ↦
    Subtype.ext (Subtype.mk.inj hxy)

/-- Union bound via an existential witness relation `s a b`. -/
theorem hm_natCard_subtype_le_mul_of_exists {α β : Type*} [Finite α] [Finite β]
    {p : α → Prop} {r : β → Prop} {s : α → β → Prop} {C : ℕ}
    (hex : ∀ a, p a → ∃ b, r b ∧ s a b)
    (hC : ∀ b, r b → Nat.card {a : α // p a ∧ s a b} ≤ C) :
    Nat.card {a : α // p a} ≤ Nat.card {b : β // r b} * C := by
  classical
  let f : {a : α // p a} → {b : β // r b} := fun x ↦
    ⟨Classical.choose (hex x.1 x.2), (Classical.choose_spec (hex x.1 x.2)).1⟩
  refine hm_natCard_le_mul_of_fibers f C fun b ↦ ?_
  refine (Nat.card_le_card_of_injective
    (fun x : {a : {a : α // p a} // f a = b} ↦
      (⟨x.1.1, x.1.2, by
        have hspec := (Classical.choose_spec (hex x.1.1 x.1.2)).2
        have hfb : Classical.choose (hex x.1.1 x.1.2) = b.1 := congr_arg Subtype.val x.2
        rwa [hfb] at hspec⟩ : {a : α // p a ∧ s a b.1}))
    (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))).trans (hC b.1 b.2)

omit [Finite F] in
/-- Non-disjoint subspaces have strictly positive intersection finrank. -/
theorem hm_finrank_pos_of_not_disjoint {A B : Submodule F V} (h : ¬ Disjoint A B) :
    0 < Module.finrank F ↥(A ⊓ B) := by
  by_contra h0
  exact h (disjoint_iff.mpr (Submodule.finrank_eq_zero.mp (by omega)))

omit [Finite F] in
/-- Every pair of non-disjoint subspaces contains a common $1$-dimensional subspace. -/
theorem hm_exists_point_le_of_not_disjoint {A B : Submodule F V} (h : ¬ Disjoint A B) :
    ∃ P : Submodule F V, Module.finrank F P = 1 ∧ P ≤ A ∧ P ≤ B := by
  obtain ⟨P, hPinf, hPdim⟩ :=
    Submodule.exists_le_and_finrank_eq (A ⊓ B) (h := 1) (hm_finrank_pos_of_not_disjoint h)
  exact ⟨P, hPdim, hPinf.trans inf_le_left, hPinf.trans inf_le_right⟩

omit [Finite F] in
/-- Existence of an intermediate subspace $u \le b \le a$ of prescribed dimension $d$. -/
theorem hm_exists_le_and_le_and_finrank_eq {u a : Submodule F V} (hua : u ≤ a) (d : ℕ)
    (h1 : Module.finrank F u ≤ d) (h2 : d ≤ Module.finrank F a) :
    ∃ b : Submodule F V, u ≤ b ∧ b ≤ a ∧ Module.finrank F b = d := by
  let u' : Submodule F a := u.comap a.subtype
  have hu' : Module.finrank F u' = Module.finrank F u :=
    (Submodule.comapSubtypeEquivOfLe hua).finrank_eq
  have hquot : Module.finrank F (a ⧸ u') = Module.finrank F a - Module.finrank F u := by
    have hadd := Submodule.finrank_quotient_add_finrank u'
    omega
  obtain ⟨qsub, hqsub⟩ := Submodule.exists_le_and_finrank_eq (⊤ : Submodule F (a ⧸ u'))
    (h := d - Module.finrank F u) (by rw [finrank_top, hquot]; omega)
  let b' : Submodule F a := qsub.comap u'.mkQ
  have hub' : u' ≤ b' := by
    intro x hx
    change u'.mkQ x ∈ qsub
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero u').mpr hx]
    exact qsub.zero_mem
  have hb'dim : Module.finrank F b' = d := by
    have hmap : b'.map u'.mkQ = qsub := Submodule.map_comap_eq_self (by
      rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective u')]; exact le_top)
    have hker : LinearMap.ker (u'.mkQ.domRestrict b') = u'.comap b'.subtype := by
      ext ⟨x, _⟩
      simp [Submodule.mem_comap, Submodule.Quotient.mk_eq_zero]
    have hrn := LinearMap.finrank_range_add_finrank_ker (u'.mkQ.domRestrict b')
    have hrg : LinearMap.range (u'.mkQ.domRestrict b') = qsub := by
      rw [LinearMap.range_domRestrict, hmap]
    rw [hrg, hker, hqsub.2, (Submodule.comapSubtypeEquivOfLe hub').finrank_eq, hu'] at hrn
    omega
  refine ⟨b'.map a.subtype, ?_, Submodule.map_subtype_le a b', ?_⟩
  · intro x hx
    exact ⟨⟨x, hua hx⟩, hub' hx, rfl⟩
  · exact (Submodule.equivMapOfInjective a.subtype a.injective_subtype b').symm.finrank_eq.trans
      hb'dim

/-- Count of $k$-subspaces of $V$ containing a fixed $d$-subspace $U$. -/
theorem hm_natCard_contains_eq {U : Submodule F V} {d k : ℕ}
    (hU : Module.finrank F U = d) (hdk : d ≤ k) :
    Nat.card {A : Submodule F V // U ≤ A ∧ Module.finrank F A = k} =
      qBinom (Nat.card F) (Module.finrank F V - d) (k - d) := by
  have h := Submodule.natCard_le_and_le_and_finrank_eq (u := U) (a := (⊤ : Submodule F V))
    le_top (k - d)
  rw [finrank_top, hU, Nat.add_sub_cancel' hdk] at h
  rw [← h]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.1, x.2.1, le_top, x.2.2⟩
      invFun := fun y ↦ ⟨y.1, y.2.1, y.2.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Count of $k$-subspaces of $V$ disjoint from a fixed $d$-subspace $U$. -/
theorem hm_natCard_disjoint_eq {U : Submodule F V} {d k : ℕ}
    (hU : Module.finrank F U = d) :
    Nat.card {A : Submodule F V // Module.finrank F A = k ∧ Disjoint A U} =
      Nat.card F ^ (d * k) * qBinom (Nat.card F) (Module.finrank F V - d) k := by
  have h := Submodule.natCard_finrank_eq_add_and_inf_eq U (⊥ : Submodule F V) bot_le k
  rw [finrank_bot, zero_add, hU, Nat.sub_zero, mul_comm] at h
  rw [← h]
  exact Nat.card_congr
    { toFun := fun x ↦ ⟨x.1, x.2.1, disjoint_iff.mp x.2.2⟩
      invFun := fun y ↦ ⟨y.1, y.2.1, disjoint_iff.mpr y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Count of $k$-subspaces of $V$ meeting a fixed $d$-subspace $U$ nontrivially. -/
theorem hm_natCard_not_disjoint_eq {U : Submodule F V} {d k : ℕ}
    (hU : Module.finrank F U = d) :
    Nat.card {A : Submodule F V // Module.finrank F A = k ∧ ¬ Disjoint A U} =
      qBinom (Nat.card F) (Module.finrank F V) k -
        Nat.card F ^ (d * k) * qBinom (Nat.card F) (Module.finrank F V - d) k := by
  have _ : Finite (Submodule F V) := hm_finite_submodule
  have hsp := hm_natCard_subtype_split (α := Submodule F V)
    (fun A ↦ Module.finrank F A = k) (fun A ↦ Disjoint A U)
  rw [Submodule.natCard_finrank_eq k, hm_natCard_disjoint_eq hU] at hsp
  omega

/-- Count of subspaces $A \le H$ of dimension $\dim P + d$ satisfying $A \sqcap L = P$ for
$P \le L \le H$. -/
theorem hm_natCard_le_and_inf_eq {P L H : Submodule F V} (hPL : P ≤ L) (hLH : L ≤ H) (d : ℕ) :
    Nat.card {A : Submodule F V // A ≤ H ∧ Module.finrank F A = Module.finrank F P + d ∧
      A ⊓ L = P} =
      qBinom (Nat.card F) (Module.finrank F H - Module.finrank F L) d *
        Nat.card F ^ ((Module.finrank F L - Module.finrank F P) * d) := by
  let L' : Submodule F H := L.comap H.subtype
  let P' : Submodule F H := P.comap H.subtype
  have hP'L' : P' ≤ L' := Submodule.comap_mono hPL
  have hL'dim : Module.finrank F L' = Module.finrank F L :=
    (Submodule.comapSubtypeEquivOfLe hLH).finrank_eq
  have hP'dim : Module.finrank F P' = Module.finrank F P :=
    (Submodule.comapSubtypeEquivOfLe (hPL.trans hLH)).finrank_eq
  have hcnt := Submodule.natCard_finrank_eq_add_and_inf_eq L' P' hP'L' d
  rw [hL'dim, hP'dim] at hcnt
  rw [← hcnt]
  refine Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.comap H.subtype, ?_, ?_⟩
      invFun := fun y ↦ ⟨y.1.map H.subtype, Submodule.map_subtype_le H y.1, ?_, ?_⟩
      left_inv := fun x ↦ Subtype.ext (by
        ext v
        simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.coe_subtype]
        exact ⟨fun ⟨_, hw, heq⟩ ↦ heq ▸ hw, fun hv ↦ ⟨⟨v, x.2.1 hv⟩, hv, rfl⟩⟩)
      right_inv := fun y ↦
        Subtype.ext (Submodule.comap_map_eq_of_injective H.injective_subtype y.1) }
  · exact (Submodule.comapSubtypeEquivOfLe x.2.1).finrank_eq.trans x.2.2.1
  · ext ⟨v, hv⟩
    simp only [Submodule.mem_inf, Submodule.mem_comap, Submodule.coe_subtype, L', P']
    constructor
    · intro ⟨h1, h2⟩; exact x.2.2.2 ▸ ⟨h1, h2⟩
    · intro hp; have := x.2.2.2.symm ▸ hp; exact ⟨this.1, this.2⟩
  · exact (Submodule.equivMapOfInjective H.subtype H.injective_subtype y.1).symm.finrank_eq.trans
      y.2.1
  · ext v
    constructor
    · rintro ⟨⟨⟨w, hw⟩, hwy, rfl⟩, hvL⟩
      have hinf : (⟨w, hw⟩ : H) ∈ y.1 ⊓ L' := ⟨hwy, hvL⟩
      rw [y.2.2] at hinf
      exact hinf
    · intro hvP
      have hvH : v ∈ H := (hPL.trans hLH) hvP
      have hmem : (⟨v, hvH⟩ : H) ∈ y.1 ⊓ L' := y.2.2.symm ▸ hvP
      exact ⟨⟨⟨v, hvH⟩, hmem.1, rfl⟩, hPL hvP⟩

omit [Finite F] in
/-- Rank-nullity formula for the quotient projection of a subspace `A` modulo `U`. -/
theorem hm_finrank_map_mkQ_eq (U A : Submodule F V) :
    Module.finrank F ↥(A.map U.mkQ) + Module.finrank F ↥(A ⊓ U) = Module.finrank F A := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (U.mkQ.domRestrict A)
  have hrg : LinearMap.range (U.mkQ.domRestrict A) = A.map U.mkQ := LinearMap.range_domRestrict _ _
  have hker : LinearMap.ker (U.mkQ.domRestrict A) = (A ⊓ U).comap A.subtype := by
    ext ⟨x, _⟩
    simp [Submodule.mem_comap, Submodule.Quotient.mk_eq_zero]
  rw [hrg, hker, (Submodule.comapSubtypeEquivOfLe inf_le_left).finrank_eq] at hrn
  exact hrn

omit [Finite F] in
private theorem finrank_comap_mkQ_eq (U : Submodule F V) (X : Submodule F (V ⧸ U)) :
    Module.finrank F ↥(X.comap U.mkQ) = Module.finrank F U + Module.finrank F X := by
  have hle : U ≤ X.comap U.mkQ := by
    intro x hx
    change U.mkQ x ∈ X
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hx]
    exact X.zero_mem
  have hmap : (X.comap U.mkQ).map U.mkQ = X := Submodule.map_comap_eq_self (by
    rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective U)]; exact le_top)
  have h := hm_finrank_map_mkQ_eq U (X.comap U.mkQ)
  rw [hmap, inf_eq_right.mpr hle] at h
  omega

omit [Finite F] [FiniteDimensional F V] in
private theorem comap_map_mkQ_eq_self {U A : Submodule F V} (hUA : U ≤ A) :
    (A.map U.mkQ).comap U.mkQ = A := by
  ext v
  simp only [Submodule.mem_comap, Submodule.mem_map]
  constructor
  · rintro ⟨w, hwA, hwv⟩
    have hsub : w - v ∈ U := by
      rw [← Submodule.Quotient.mk_eq_zero U, ← Submodule.mkQ_apply U, map_sub, hwv, sub_self]
    have hv : w - (w - v) ∈ A := A.sub_mem hwA (hUA hsub)
    simpa using hv
  · intro hv; exact ⟨v, hv, rfl⟩

/-- Uniform fiber bound $q^{(d - p) r}$ for subspaces of $V$ with prescribed intersection $P \le U$
and quotient image $X \le V / U$. -/
theorem hm_quotient_fiber_card_le {U P : Submodule F V} (hPU : P ≤ U)
    {d p r : ℕ} (hU : Module.finrank F U = d) (hP : Module.finrank F P = p)
    (X : Submodule F (V ⧸ U)) (hX : Module.finrank F X = r) :
    Nat.card {A : Submodule F V //
        Module.finrank F A = p + r ∧ A ⊓ U = P ∧ A.map U.mkQ = X} ≤
      Nat.card F ^ ((d - p) * r) := by
  have _ : Finite (Submodule F V) := hm_finite_submodule
  let H : Submodule F V := X.comap U.mkQ
  have hUH : U ≤ H := by
    intro x hx
    change U.mkQ x ∈ X
    rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hx]
    exact X.zero_mem
  have hHdim : Module.finrank F H = d + r := by
    rw [finrank_comap_mkQ_eq, hU, hX]
  have hle : Nat.card {A : Submodule F V //
      Module.finrank F A = p + r ∧ A ⊓ U = P ∧ A.map U.mkQ = X} ≤
      Nat.card {A : Submodule F V //
        A ≤ H ∧ Module.finrank F A = Module.finrank F P + r ∧ A ⊓ U = P} := by
    refine hm_natCard_subtype_le_of_imp fun A ⟨hAd, hAU, hAX⟩ ↦ ⟨?_, by rwa [hP], hAU⟩
    intro x hx
    change U.mkQ x ∈ X
    rw [← hAX]
    exact ⟨x, hx, rfl⟩
  refine hle.trans ?_
  rw [hm_natCard_le_and_inf_eq hPU hUH r, hHdim, hU, hP, Nat.add_sub_cancel_left, qBinom_self,
    one_mul]

omit [Finite F] in
private theorem finrank_inf_le_pred_of_ne {b : ℕ} {Y₀ Y₁ : Submodule F V}
    (hY₀ : Module.finrank F Y₀ = b) (hY₁ : Module.finrank F Y₁ = b) (hne : Y₀ ≠ Y₁) :
    Module.finrank F ↥(Y₀ ⊓ Y₁) ≤ b - 1 := by
  by_contra hge
  have hle1 : Y₀ ⊓ Y₁ = Y₀ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by
    have := Submodule.finrank_mono (inf_le_left : Y₀ ⊓ Y₁ ≤ Y₀); omega)
  have hle2 : Y₀ ⊓ Y₁ = Y₁ := Submodule.eq_of_le_of_finrank_eq inf_le_right (by
    have := Submodule.finrank_mono (inf_le_right : Y₀ ⊓ Y₁ ≤ Y₁); omega)
  exact hne (hle1.symm.trans hle2)

/-- Two-subspace cross-intersecting degree bound (rank $1$ case). -/
theorem hm_natCard_rank_one_le_of_cross_two {b : ℕ} (hb : 2 ≤ b)
    {𝒜 : Set (Submodule F V)} (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = 1)
    {Y₀ Y₁ : Submodule F V} (hY₀ : Module.finrank F Y₀ = b) (hY₁ : Module.finrank F Y₁ = b)
    (hne : Y₀ ≠ Y₁) (h0 : ∀ A ∈ 𝒜, ¬ Disjoint A Y₀) (h1 : ∀ A ∈ 𝒜, ¬ Disjoint A Y₁) :
    Nat.card 𝒜 ≤ qBinom (Nat.card F) (b - 1) 1 := by
  have _ : Finite (Submodule F V) := hm_finite_submodule
  have hinf_lt : Module.finrank F ↥(Y₀ ⊓ Y₁) ≤ b - 1 :=
    finrank_inf_le_pred_of_ne hY₀ hY₁ hne
  obtain ⟨I', hinfI', _, hI'dim⟩ :=
    hm_exists_le_and_le_and_finrank_eq (inf_le_left : Y₀ ⊓ Y₁ ≤ Y₀) (b - 1) hinf_lt (by omega)
  have hle : Nat.card 𝒜 ≤ Nat.card {A : Submodule F V // A ≤ I' ∧ Module.finrank F A = 1} :=
    hm_natCard_subtype_le_of_imp fun A hA ↦ by
      have hA1 := h𝒜 A hA
      have hAY₀ : A ≤ Y₀ := by
        have hpos := hm_finrank_pos_of_not_disjoint (h0 A hA)
        have hle' := Submodule.finrank_mono (inf_le_left : A ⊓ Y₀ ≤ A)
        have heq := Submodule.eq_of_le_of_finrank_eq (inf_le_left : A ⊓ Y₀ ≤ A) (by omega)
        exact heq ▸ inf_le_right
      have hAY₁ : A ≤ Y₁ := by
        have hpos := hm_finrank_pos_of_not_disjoint (h1 A hA)
        have hle' := Submodule.finrank_mono (inf_le_left : A ⊓ Y₁ ≤ A)
        have heq := Submodule.eq_of_le_of_finrank_eq (inf_le_left : A ⊓ Y₁ ≤ A) (by omega)
        exact heq ▸ inf_le_right
      exact ⟨(le_inf hAY₀ hAY₁).trans hinfI', hA1⟩
  refine hle.trans ?_
  rw [Submodule.natCard_le_and_finrank_eq I' 1, hI'dim]

/-- Cardinality bound for members of $\mathcal{A}$ meeting a $(c + 1)$-subspace $Z$ outside a
$c$-subspace $U \le Z$ while also meeting $W$ (with $Z \sqcap W \le U$). -/
theorem hm_natCard_avoid_subspace_le {a b c : ℕ} (ha : 2 ≤ a)
    {𝒜 : Set (Submodule F V)} (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = a)
    {U Z W : Submodule F V} (hUZ : U ≤ Z) (hUdim : Module.finrank F U = c)
    (hZdim : Module.finrank F Z = c + 1) (hWdim : Module.finrank F W = b)
    (hZWU : Z ⊓ W ≤ U) (hAW : ∀ A ∈ 𝒜, ¬ Disjoint A W) :
    Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ ¬ Disjoint A Z ∧ Disjoint A U} ≤
      Nat.card F ^ c * qBinom (Nat.card F) b 1 *
        qBinom (Nat.card F) (Module.finrank F V - 2) (a - 2) := by
  have _ : Finite (Submodule F V) := hm_finite_submodule
  have hbound := hm_natCard_subtype_le_mul_of_exists
    (p := fun A : Submodule F V ↦ A ∈ 𝒜 ∧ ¬ Disjoint A Z ∧ Disjoint A U)
    (r := fun P : Submodule F V × Submodule F V ↦
      (P.1 ≤ Z ∧ Module.finrank F P.1 = 1 ∧ Disjoint P.1 U) ∧
      (P.2 ≤ W ∧ Module.finrank F P.2 = 1))
    (s := fun A P ↦ P.1 ≤ A ∧ P.2 ≤ A)
    (C := qBinom (Nat.card F) (Module.finrank F V - 2) (a - 2))
    (fun A ⟨hA, hAZ, hAU⟩ ↦ by
      obtain ⟨P₁, hP₁1, hP₁A, hP₁Z⟩ := hm_exists_point_le_of_not_disjoint hAZ
      obtain ⟨P₂, hP₂1, hP₂A, hP₂W⟩ := hm_exists_point_le_of_not_disjoint (hAW A hA)
      exact ⟨(P₁, P₂), ⟨⟨hP₁Z, hP₁1, hAU.mono_left hP₁A⟩, ⟨hP₂W, hP₂1⟩⟩, ⟨hP₁A, hP₂A⟩⟩)
    (fun ⟨P₁, P₂⟩ ⟨⟨hP₁Z, hP₁1, hP₁U⟩, ⟨hP₂W, hP₂1⟩⟩ ↦ by
      have hP₁P₂ : Disjoint P₁ P₂ := by
        by_contra hnd
        have hinf : P₁ ⊓ P₂ = P₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left (by
          have h1 := hm_finrank_pos_of_not_disjoint hnd
          have h2 := Submodule.finrank_mono (inf_le_left : P₁ ⊓ P₂ ≤ P₁)
          rw [hP₁1] at h2 ⊢; omega)
        have hP₁W : P₁ ≤ W := (hinf ▸ inf_le_right).trans hP₂W
        have hP₁leU : P₁ ≤ U := (le_inf hP₁Z hP₁W).trans hZWU
        have hbot := hP₁U.eq_bot
        rw [inf_eq_left.mpr hP₁leU] at hbot
        rw [hbot, finrank_bot] at hP₁1
        omega
      have hsup_dim : Module.finrank F ↥(P₁ ⊔ P₂) = 2 := by
        have hg := Submodule.finrank_sup_add_finrank_inf_eq P₁ P₂
        rw [hP₁P₂.eq_bot, finrank_bot, hP₁1, hP₂1] at hg
        omega
      have hle : Nat.card {A : Submodule F V //
          (A ∈ 𝒜 ∧ ¬ Disjoint A Z ∧ Disjoint A U) ∧ P₁ ≤ A ∧ P₂ ≤ A} ≤
          Nat.card {A : Submodule F V // P₁ ⊔ P₂ ≤ A ∧ Module.finrank F A = a} :=
        hm_natCard_subtype_le_of_imp fun A ⟨⟨hA, _, _⟩, h1A, h2A⟩ ↦ ⟨sup_le h1A h2A, h𝒜 A hA⟩
      exact hle.trans (by rw [hm_natCard_contains_eq hsup_dim ha]))
  have hprod : Nat.card {P : Submodule F V × Submodule F V //
      (P.1 ≤ Z ∧ Module.finrank F P.1 = 1 ∧ Disjoint P.1 U) ∧
      (P.2 ≤ W ∧ Module.finrank F P.2 = 1)} =
      Nat.card F ^ c * qBinom (Nat.card F) b 1 := by
    let e : {P : Submodule F V × Submodule F V //
        (P.1 ≤ Z ∧ Module.finrank F P.1 = 1 ∧ Disjoint P.1 U) ∧
        (P.2 ≤ W ∧ Module.finrank F P.2 = 1)} ≃
        {P₁ : Submodule F V // P₁ ≤ Z ∧ Module.finrank F P₁ = 1 ∧ Disjoint P₁ U} ×
        {P₂ : Submodule F V // P₂ ≤ W ∧ Module.finrank F P₂ = 1} :=
      { toFun := fun x ↦ (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
        invFun := fun y ↦ ⟨(y.1.1, y.2.1), y.1.2, y.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr e, Nat.card_prod, Submodule.natCard_le_and_finrank_eq W 1, hWdim]
    have hcnt := hm_natCard_le_and_inf_eq (P := (⊥ : Submodule F V)) (L := U) (H := Z) bot_le hUZ 1
    rw [finrank_bot, zero_add, hZdim, hUdim, Nat.sub_zero, mul_one,
      show c + 1 - c = 1 by omega, qBinom_self, one_mul] at hcnt
    rw [← hcnt]
    congr 1
    exact Nat.card_congr
      { toFun := fun x ↦ ⟨x.1, x.2.1, x.2.2.1, disjoint_iff.mp x.2.2.2⟩
        invFun := fun y ↦ ⟨y.1, y.2.1, y.2.2.1, disjoint_iff.mpr y.2.2.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rwa [hprod] at hbound

/-- Two-subspace cross-intersecting degree bound (rank $a \ge 2$). -/
theorem hm_natCard_le_of_cross_two {a b : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b)
    {𝒜 : Set (Submodule F V)} (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = a)
    {Y₀ Y₁ : Submodule F V} (hY₀ : Module.finrank F Y₀ = b) (hY₁ : Module.finrank F Y₁ = b)
    (hne : Y₀ ≠ Y₁) (h0 : ∀ A ∈ 𝒜, ¬ Disjoint A Y₀) (h1 : ∀ A ∈ 𝒜, ¬ Disjoint A Y₁) :
    Nat.card 𝒜 ≤
      qBinom (Nat.card F) (b - 1) 1 * qBinom (Nat.card F) (Module.finrank F V - 1) (a - 1) +
        Nat.card F ^ (b - 1) * qBinom (Nat.card F) b 1 *
          qBinom (Nat.card F) (Module.finrank F V - 2) (a - 2) := by
  have _ : Finite (Submodule F V) := hm_finite_submodule
  have hinf_lt : Module.finrank F ↥(Y₀ ⊓ Y₁) ≤ b - 1 :=
    finrank_inf_le_pred_of_ne hY₀ hY₁ hne
  obtain ⟨I', hinfI', hI'Y₀, hI'dim⟩ :=
    hm_exists_le_and_le_and_finrank_eq (inf_le_left : Y₀ ⊓ Y₁ ≤ Y₀) (b - 1) hinf_lt (by omega)
  rw [hm_natCard_subtype_split (fun A ↦ A ∈ 𝒜) (fun A ↦ ¬ Disjoint A I')]
  refine Nat.add_le_add ?_ ?_
  · have hbound := hm_natCard_subtype_le_mul_of_exists
      (p := fun A : Submodule F V ↦ A ∈ 𝒜 ∧ ¬ Disjoint A I')
      (r := fun P : Submodule F V ↦ P ≤ I' ∧ Module.finrank F P = 1)
      (s := fun A P ↦ P ≤ A)
      (C := qBinom (Nat.card F) (Module.finrank F V - 1) (a - 1))
      (fun A ⟨_, hAI'⟩ ↦ by
        obtain ⟨P, hP1, hPA, hPI'⟩ := hm_exists_point_le_of_not_disjoint hAI'
        exact ⟨P, ⟨hPI', hP1⟩, hPA⟩)
      (fun P ⟨_, hP1⟩ ↦ by
        have hle : Nat.card {A : Submodule F V // (A ∈ 𝒜 ∧ ¬ Disjoint A I') ∧ P ≤ A} ≤
            Nat.card {A : Submodule F V // P ≤ A ∧ Module.finrank F A = a} :=
          hm_natCard_subtype_le_of_imp fun A ⟨⟨hA, _⟩, hPA⟩ ↦ ⟨hPA, h𝒜 A hA⟩
        exact hle.trans (by rw [hm_natCard_contains_eq hP1 (by omega)]))
    rwa [Submodule.natCard_le_and_finrank_eq I' 1, hI'dim] at hbound
  · have hle : Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ ¬ ¬ Disjoint A I'} ≤
        Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ ¬ Disjoint A Y₀ ∧ Disjoint A I'} :=
      hm_natCard_subtype_le_of_imp fun A ⟨hA, hnn⟩ ↦ ⟨hA, h0 A hA, not_not.mp hnn⟩
    exact hle.trans (hm_natCard_avoid_subspace_le ha h𝒜 hI'Y₀ hI'dim (by omega) hY₁ hinfI' h1)

/-- Three-subspace cross-intersecting degree bound (rank $a \ge 2$, $b \ge 3$). -/
theorem hm_natCard_le_of_cross_three {a b : ℕ} (ha : 2 ≤ a) (hb : 3 ≤ b)
    (hbV : b ≤ Module.finrank F V)
    {𝒜 ℬ : Set (Submodule F V)} (h𝒜 : ∀ A ∈ 𝒜, Module.finrank F A = a)
    (hℬ : ∀ B ∈ ℬ, Module.finrank F B = b)
    (hCross : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ¬ Disjoint A B)
    (hℬgt : qBinom (Nat.card F) (Module.finrank F V - (b - 1)) 1 < Nat.card ℬ) :
    Nat.card 𝒜 ≤
      qBinom (Nat.card F) (b - 2) 1 * qBinom (Nat.card F) (Module.finrank F V - 1) (a - 1) +
        (Nat.card F ^ (b - 1) + Nat.card F ^ (b - 2)) * qBinom (Nat.card F) b 1 *
          qBinom (Nat.card F) (Module.finrank F V - 2) (a - 2) := by
  have _ : Finite (Submodule F V) := hm_finite_submodule
  have h1le : 1 ≤ qBinom (Nat.card F) (Module.finrank F V - (b - 1)) 1 :=
    Nat.qBinom_pos _ (by omega)
  have hneℬ : Nonempty ℬ := (Nat.card_pos_iff.mp (by omega)).1
  obtain ⟨⟨Y₀, hY₀mem⟩⟩ := hneℬ
  have hexY₁ : ∃ Y₁ ∈ ℬ, Y₁ ≠ Y₀ := by
    by_contra hall
    push Not at hall
    have hle1 : Nat.card ℬ ≤ 1 := by
      let _ : Unique ℬ :=
        { default := ⟨Y₀, hY₀mem⟩
          uniq := fun y ↦ Subtype.ext (hall y.1 y.2) }
      rw [Nat.card_unique]
    omega
  obtain ⟨Y₁, hY₁mem, hY₁ne⟩ := hexY₁
  have hY₀ : Module.finrank F Y₀ = b := hℬ Y₀ hY₀mem
  have hY₁ : Module.finrank F Y₁ = b := hℬ Y₁ hY₁mem
  have hinf_lt : Module.finrank F ↥(Y₀ ⊓ Y₁) ≤ b - 1 :=
    finrank_inf_le_pred_of_ne hY₀ hY₁ hY₁ne.symm
  obtain ⟨I', hinfI', hI'Y₀, hI'dim⟩ :=
    hm_exists_le_and_le_and_finrank_eq (inf_le_left : Y₀ ⊓ Y₁ ≤ Y₀) (b - 1) hinf_lt (by omega)
  have hexY₂ : ∃ Y₂ ∈ ℬ, ¬ I' ≤ Y₂ := by
    by_contra hall
    push Not at hall
    have hle : Nat.card ℬ ≤
        Nat.card {B : Submodule F V // I' ≤ B ∧ Module.finrank F B = b} :=
      hm_natCard_subtype_le_of_imp fun B hB ↦ ⟨hall B hB, hℬ B hB⟩
    rw [hm_natCard_contains_eq hI'dim (by omega), show b - (b - 1) = 1 by omega] at hle
    omega
  obtain ⟨Y₂, hY₂mem, hnotI'Y₂⟩ := hexY₂
  have hY₂ : Module.finrank F Y₂ = b := hℬ Y₂ hY₂mem
  have hinf2_lt : Module.finrank F ↥(I' ⊓ Y₂) ≤ b - 2 := by
    by_contra hge
    have heq : I' ⊓ Y₂ = I' := Submodule.eq_of_le_of_finrank_eq inf_le_left (by
      have := Submodule.finrank_mono (inf_le_left : I' ⊓ Y₂ ≤ I'); omega)
    exact hnotI'Y₂ (heq ▸ inf_le_right)
  obtain ⟨J', hinfJ', hJ'I', hJ'dim⟩ :=
    hm_exists_le_and_le_and_finrank_eq (inf_le_left : I' ⊓ Y₂ ≤ I') (b - 2) hinf2_lt (by omega)
  rw [hm_natCard_subtype_split (fun A ↦ A ∈ 𝒜) (fun A ↦ ¬ Disjoint A I')]
  rw [hm_natCard_subtype_split (fun A ↦ A ∈ 𝒜 ∧ ¬ Disjoint A I') (fun A ↦ ¬ Disjoint A J')]
  have hpart1 : Nat.card {A : Submodule F V // (A ∈ 𝒜 ∧ ¬ Disjoint A I') ∧ ¬ Disjoint A J'} ≤
      qBinom (Nat.card F) (b - 2) 1 * qBinom (Nat.card F) (Module.finrank F V - 1) (a - 1) := by
    have hbound := hm_natCard_subtype_le_mul_of_exists
      (p := fun A : Submodule F V ↦ (A ∈ 𝒜 ∧ ¬ Disjoint A I') ∧ ¬ Disjoint A J')
      (r := fun P : Submodule F V ↦ P ≤ J' ∧ Module.finrank F P = 1)
      (s := fun A P ↦ P ≤ A)
      (C := qBinom (Nat.card F) (Module.finrank F V - 1) (a - 1))
      (fun A ⟨_, hAJ'⟩ ↦ by
        obtain ⟨P, hP1, hPA, hPJ'⟩ := hm_exists_point_le_of_not_disjoint hAJ'
        exact ⟨P, ⟨hPJ', hP1⟩, hPA⟩)
      (fun P ⟨_, hP1⟩ ↦ by
        have hle : Nat.card {A : Submodule F V //
            ((A ∈ 𝒜 ∧ ¬ Disjoint A I') ∧ ¬ Disjoint A J') ∧ P ≤ A} ≤
            Nat.card {A : Submodule F V // P ≤ A ∧ Module.finrank F A = a} :=
          hm_natCard_subtype_le_of_imp fun A ⟨⟨⟨hA, _⟩, _⟩, hPA⟩ ↦ ⟨hPA, h𝒜 A hA⟩
        exact hle.trans (by rw [hm_natCard_contains_eq hP1 (by omega)]))
    rwa [Submodule.natCard_le_and_finrank_eq J' 1, hJ'dim] at hbound
  have hpart2 : Nat.card {A : Submodule F V // (A ∈ 𝒜 ∧ ¬ Disjoint A I') ∧ ¬ ¬ Disjoint A J'} ≤
      Nat.card F ^ (b - 2) * qBinom (Nat.card F) b 1 *
        qBinom (Nat.card F) (Module.finrank F V - 2) (a - 2) := by
    have hle : Nat.card {A : Submodule F V // (A ∈ 𝒜 ∧ ¬ Disjoint A I') ∧ ¬ ¬ Disjoint A J'} ≤
        Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ ¬ Disjoint A I' ∧ Disjoint A J'} :=
      hm_natCard_subtype_le_of_imp fun A ⟨⟨hA, hAI'⟩, hnn⟩ ↦ ⟨hA, hAI', not_not.mp hnn⟩
    exact hle.trans (hm_natCard_avoid_subspace_le ha h𝒜 hJ'I' hJ'dim (by omega) hY₂ hinfJ'
      (fun A hA ↦ hCross A hA Y₂ hY₂mem))
  have hpart3 : Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ ¬ ¬ Disjoint A I'} ≤
      Nat.card F ^ (b - 1) * qBinom (Nat.card F) b 1 *
        qBinom (Nat.card F) (Module.finrank F V - 2) (a - 2) := by
    have hle : Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ ¬ ¬ Disjoint A I'} ≤
        Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ ¬ Disjoint A Y₀ ∧ Disjoint A I'} :=
      hm_natCard_subtype_le_of_imp fun A ⟨hA, hnn⟩ ↦
        ⟨hA, hCross A hA Y₀ hY₀mem, not_not.mp hnn⟩
    exact hle.trans (hm_natCard_avoid_subspace_le ha h𝒜 hI'Y₀ hI'dim (by omega) hY₁ hinfI'
      (fun A hA ↦ hCross A hA Y₁ hY₁mem))
  calc
    Nat.card {A : Submodule F V // (A ∈ 𝒜 ∧ ¬ Disjoint A I') ∧ ¬ Disjoint A J'} +
        Nat.card {A : Submodule F V // (A ∈ 𝒜 ∧ ¬ Disjoint A I') ∧ ¬ ¬ Disjoint A J'} +
        Nat.card {A : Submodule F V // A ∈ 𝒜 ∧ ¬ ¬ Disjoint A I'}
      ≤ qBinom (Nat.card F) (b - 2) 1 * qBinom (Nat.card F) (Module.finrank F V - 1) (a - 1) +
          Nat.card F ^ (b - 2) * qBinom (Nat.card F) b 1 *
            qBinom (Nat.card F) (Module.finrank F V - 2) (a - 2) +
          Nat.card F ^ (b - 1) * qBinom (Nat.card F) b 1 *
            qBinom (Nat.card F) (Module.finrank F V - 2) (a - 2) :=
        Nat.add_le_add (Nat.add_le_add hpart1 hpart2) hpart3
    _ = qBinom (Nat.card F) (b - 2) 1 * qBinom (Nat.card F) (Module.finrank F V - 1) (a - 1) +
          (Nat.card F ^ (b - 1) + Nat.card F ^ (b - 2)) * qBinom (Nat.card F) b 1 *
            qBinom (Nat.card F) (Module.finrank F V - 2) (a - 2) := by ring

/-- Quotient-projection cross-intersecting reduction for a $d$-subspace $U \le V$. -/
theorem hm_quotient_cross_projection {k d : ℕ} (hdk : d ≤ k)
    {𝒞 : Set (Submodule F V)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = k)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    {U : Submodule F V} (hU : Module.finrank F U = d) :
    ∃ 𝒜 ℬ : Set (Submodule F (V ⧸ U)),
      (∀ X ∈ 𝒜, Module.finrank F X = k - d) ∧
      (∀ Y ∈ ℬ, Module.finrank F Y = k) ∧
      (∀ X ∈ 𝒜, ∀ Y ∈ ℬ, ¬ Disjoint X Y) ∧
      Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ U ≤ A} = Nat.card 𝒜 ∧
      Nat.card {B : Submodule F V // B ∈ 𝒞 ∧ Disjoint B U} ≤
        Nat.card F ^ (d * k) * Nat.card ℬ := by
  have _ : Finite (Submodule F V) := hm_finite_submodule
  have _ : Finite (Submodule F (V ⧸ U)) := hm_finite_submodule
  let 𝒜 : Set (Submodule F (V ⧸ U)) := {X | ∃ A ∈ 𝒞, U ≤ A ∧ A.map U.mkQ = X}
  let ℬ : Set (Submodule F (V ⧸ U)) := {Y | ∃ B ∈ 𝒞, Disjoint B U ∧ B.map U.mkQ = Y}
  refine ⟨𝒜, ℬ, ?_, ?_, ?_, ?_, ?_⟩
  · rintro X ⟨A, hA, hUA, rfl⟩
    have h := hm_finrank_map_mkQ_eq U A
    rw [inf_eq_right.mpr hUA, hU, hdim A hA] at h
    omega
  · rintro Y ⟨B, hB, hBU, rfl⟩
    have h := hm_finrank_map_mkQ_eq U B
    rw [hBU.eq_bot, finrank_bot, add_zero, hdim B hB] at h
    exact h
  · rintro X ⟨A, hA, hUA, rfl⟩ Y ⟨B, hB, hBU, rfl⟩ hdisj
    apply hinter A hA B hB
    rw [disjoint_iff]
    ext x
    simp only [Submodule.mem_inf, Submodule.mem_bot]
    refine ⟨fun ⟨hxA, hxB⟩ ↦ ?_, fun h0 ↦ h0 ▸ ⟨A.zero_mem, B.zero_mem⟩⟩
    have hq0 : U.mkQ x = 0 := by
      have hmem : U.mkQ x ∈ A.map U.mkQ ⊓ B.map U.mkQ := ⟨⟨x, hxA, rfl⟩, ⟨x, hxB, rfl⟩⟩
      rwa [hdisj.eq_bot, Submodule.mem_bot] at hmem
    have hxU : x ∈ U := (Submodule.Quotient.mk_eq_zero U).mp hq0
    have hxinf : x ∈ B ⊓ U := ⟨hxB, hxU⟩
    rwa [hBU.eq_bot, Submodule.mem_bot] at hxinf
  · refine Nat.card_congr
      { toFun := fun x ↦ ⟨x.1.map U.mkQ, x.1, x.2.1, x.2.2, rfl⟩
        invFun := fun y ↦ ⟨y.1.comap U.mkQ, ?_, ?_⟩
        left_inv := fun x ↦ Subtype.ext (comap_map_mkQ_eq_self x.2.2)
        right_inv := fun y ↦ Subtype.ext (Submodule.map_comap_eq_self (by
          rw [LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective U)]; exact le_top)) }
    · obtain ⟨A, hA, hUA, hAX⟩ := y.2
      rwa [← hAX, comap_map_mkQ_eq_self hUA]
    · intro x hx
      change U.mkQ x ∈ y.1
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).mpr hx]
      exact y.1.zero_mem
  · let f : {B : Submodule F V // B ∈ 𝒞 ∧ Disjoint B U} → ℬ :=
      fun x ↦ ⟨x.1.map U.mkQ, x.1, x.2.1, x.2.2, rfl⟩
    rw [mul_comm]
    refine hm_natCard_le_mul_of_fibers f (Nat.card F ^ (d * k)) fun Y ↦ ?_
    obtain ⟨B₀, hB₀, hB₀U, hB₀Y⟩ := Y.2
    have hYdim : Module.finrank F Y.1 = k := by
      have h := hm_finrank_map_mkQ_eq U B₀
      rw [hB₀Y, hB₀U.eq_bot, finrank_bot, add_zero, hdim B₀ hB₀] at h
      exact h
    have hfib := hm_quotient_fiber_card_le (U := U) (P := (⊥ : Submodule F V)) bot_le hU
      (finrank_bot F V) Y.1 hYdim
    simp only [zero_add, Nat.sub_zero] at hfib
    refine (Nat.card_le_card_of_injective
      (fun x : {B : {B : Submodule F V // B ∈ 𝒞 ∧ Disjoint B U} // f B = Y} ↦
        (⟨x.1.1, hdim x.1.1 x.1.2.1, disjoint_iff.mp x.1.2.2,
          congr_arg Subtype.val x.2⟩ :
          {A : Submodule F V // Module.finrank F A = k ∧ A ⊓ U = ⊥ ∧ A.map U.mkQ = Y.1}))
      (fun _ _ h ↦ Subtype.ext (Subtype.ext (Subtype.mk.inj h)))).trans hfib

/-- Downward covering-number degree induction for intersecting subspace families. -/
theorem hm_covering_degree_bound {k t M : ℕ}
    {𝒞 : Set (Submodule F V)} (hdim : ∀ A ∈ 𝒞, Module.finrank F A = k)
    (hinter : ∀ A₁ ∈ 𝒞, ∀ A₂ ∈ 𝒞, ¬ Disjoint A₁ A₂)
    (hno : ∀ W : Submodule F V, Module.finrank F W < t → ∃ B ∈ 𝒞, Disjoint B W)
    (hM : ∀ W : Submodule F V, Module.finrank F W = t →
      Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ W ≤ A} ≤ M) :
    ∀ d ≤ t, ∀ U : Submodule F V, Module.finrank F U = t - d →
      Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ U ≤ A} ≤ qBinom (Nat.card F) k 1 ^ d * M := by
  have _ : Finite (Submodule F V) := hm_finite_submodule
  intro d
  induction d with
  | zero =>
    intro _ U hU
    simp only [Nat.sub_zero, pow_zero, one_mul] at hU ⊢
    exact hM U hU
  | succ d ih =>
    intro hd U hU
    have hUlt : Module.finrank F U < t := by omega
    obtain ⟨B, hB, hBU⟩ := hno U hUlt
    have hbound := hm_natCard_subtype_le_mul_of_exists
      (p := fun A : Submodule F V ↦ A ∈ 𝒞 ∧ U ≤ A)
      (r := fun P : Submodule F V ↦ P ≤ B ∧ Module.finrank F P = 1)
      (s := fun A P ↦ P ≤ A)
      (C := qBinom (Nat.card F) k 1 ^ d * M)
      (fun A ⟨hA, _⟩ ↦ by
        obtain ⟨P, hP1, hPA, hPB⟩ := hm_exists_point_le_of_not_disjoint (hinter A hA B hB)
        exact ⟨P, ⟨hPB, hP1⟩, hPA⟩)
      (fun P ⟨hPB, hP1⟩ ↦ by
        have hUP_disj : Disjoint U P := hBU.symm.mono_right hPB
        have hUP_dim : Module.finrank F ↥(U ⊔ P) = t - d := by
          have hg := Submodule.finrank_sup_add_finrank_inf_eq U P
          rw [hUP_disj.eq_bot, finrank_bot, hU, hP1] at hg
          omega
        have hle : Nat.card {A : Submodule F V // (A ∈ 𝒞 ∧ U ≤ A) ∧ P ≤ A} ≤
            Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ U ⊔ P ≤ A} :=
          hm_natCard_subtype_le_of_imp fun A ⟨⟨hA, hUA⟩, hPA⟩ ↦ ⟨hA, sup_le hUA hPA⟩
        exact hle.trans (ih (by omega) (U ⊔ P) hUP_dim))
    rw [Submodule.natCard_le_and_finrank_eq B 1, hdim B hB] at hbound
    simpa [pow_succ', mul_assoc] using hbound

/-- Union bound on members of $\mathcal{C}$ meeting a subspace $S$ via uniform point degrees. -/
theorem hm_natCard_meet_subspace_le {S : Submodule F V} {s D : ℕ}
    (hS : Module.finrank F S = s) {𝒞 : Set (Submodule F V)}
    (hpt : ∀ P : Submodule F V, Module.finrank F P = 1 →
      Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ P ≤ A} ≤ D) :
    Nat.card {A : Submodule F V // A ∈ 𝒞 ∧ ¬ Disjoint A S} ≤ qBinom (Nat.card F) s 1 * D := by
  have _ : Finite (Submodule F V) := hm_finite_submodule
  have hbound := hm_natCard_subtype_le_mul_of_exists
    (p := fun A : Submodule F V ↦ A ∈ 𝒞 ∧ ¬ Disjoint A S)
    (r := fun P : Submodule F V ↦ P ≤ S ∧ Module.finrank F P = 1)
    (s := fun A P ↦ P ≤ A)
    (C := D)
    (fun A ⟨_, hAS⟩ ↦ by
      obtain ⟨P, hP1, hPA, hPS⟩ := hm_exists_point_le_of_not_disjoint hAS
      exact ⟨P, ⟨hPS, hP1⟩, hPA⟩)
    (fun P ⟨_, hP1⟩ ↦
      (hm_natCard_subtype_le_of_imp (q := fun A ↦ A ∈ 𝒞 ∧ P ≤ A)
        fun A ⟨⟨hA, _⟩, hPA⟩ ↦ ⟨hA, hPA⟩).trans (hpt P hP1))
  rwa [Submodule.natCard_le_and_finrank_eq S 1, hS] at hbound

end SubspaceHelpers

end PaperLib.Combinatorics.SetFamily

end
