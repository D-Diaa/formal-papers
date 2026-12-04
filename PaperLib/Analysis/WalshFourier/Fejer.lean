module

public import PaperLib.Analysis.WalshFourier.Basis
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Walsh–Fejér Kernel Formulas and Gát's Decomposition

This module establishes the closed-form formula for the dyadic Fejér kernels $K_{2^n}$ (`lemma2`)
together with Gát's recursive binary decomposition of $n K_n$.

## Main declarations

* `MeasureTheory.WalshFourier.mul_fejerKernel_two_pow`,
  `MeasureTheory.WalshFourier.fejerKernel_two_pow`: closed form of $K_{2^n}$ (`lemma2`).
* `MeasureTheory.WalshFourier.fejerKernel_two_pow_nonneg`: nonnegativity of $K_{2^n}$.
* `MeasureTheory.WalshFourier.mul_fejerKernel_add_two_pow`: recursive splitting of $(2^m + j)
  K_{2^m + j}$ at the leading power of two.
* `MeasureTheory.WalshFourier.gatSignAbove`,
  `MeasureTheory.WalshFourier.mul_fejerKernel_eq_gat`: Gát's decomposition formula for $n K_n$.
-/

@[expose] public section

open MeasureTheory Set
open scoped BigOperators ENNReal MeasureTheory.WalshFourier

namespace MeasureTheory.WalshFourier

/-! ### 1. Exact Closed Form of $K_{2^n}$ (`lemma2`) -/

/-- Key algebraic recurrence for $2^n K_{2^n}(x)$:
$\sum_{k=1}^{2^{m+1}} D_k(x) = (1 + r_m(x)) \sum_{k=1}^{2^m} D_k(x) + 2^m D_{2^m}(x)$. -/
private theorem sum_dirichletKernel_Icc_two_pow_succ (m : ℕ) (x : DyadicGroup) :
    ∑ k ∈ Finset.Icc 1 (2 ^ (m + 1)), dirichletKernel k x =
      (1 + rademacher m x) * ∑ j ∈ Finset.Icc 1 (2 ^ m), dirichletKernel j x +
        (2 : ℝ) ^ m * dirichletKernel (2 ^ m) x := by
  have h2m : 1 ≤ 2 ^ m := Nat.one_le_two_pow
  have hsplit : Finset.Icc 1 (2 ^ (m + 1)) =
      Finset.Icc 1 (2 ^ m) ∪ Finset.image (fun j ↦ j + 2 ^ m) (Finset.Icc 1 (2 ^ m)) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨hk1, hk2⟩
      by_cases hk : k ≤ 2 ^ m
      · exact Or.inl ⟨hk1, hk⟩
      · right
        refine ⟨k - 2 ^ m, ⟨by omega, by rw [Nat.pow_succ] at hk2; omega⟩, by omega⟩
    · rintro (⟨hk1, hk2⟩ | ⟨j, ⟨hj1, hj2⟩, rfl⟩)
      · exact ⟨hk1, hk2.trans (Nat.pow_le_pow_right two_pos (Nat.le_succ m))⟩
      · rw [Nat.pow_succ]
        exact ⟨by omega, by omega⟩
  have hdisj : Disjoint (Finset.Icc 1 (2 ^ m))
      (Finset.image (fun j ↦ j + 2 ^ m) (Finset.Icc 1 (2 ^ m))) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_image] at hk1 hk2
    rcases hk2 with ⟨j, ⟨hj1, _⟩, rfl⟩
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  have hshift : ∑ j ∈ Finset.Icc 1 (2 ^ m), dirichletKernel (j + 2 ^ m) x =
      ∑ j ∈ Finset.Icc 1 (2 ^ m),
        (dirichletKernel (2 ^ m) x + rademacher m x * dirichletKernel j x) := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hj_le : j ≤ 2 ^ m := (Finset.mem_Icc.1 hj).2
    rw [dirichletKernel_add_two_pow hj_le x, walsh_two_pow]
  rw [hshift, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc,
    show 2 ^ m + 1 - 1 = 2 ^ m by omega, nsmul_eq_mul, ← Finset.mul_sum]
  push_cast
  ring

/-- Closed form for `2^n * K_{2^n}(x)` (`lemma2`):
* `2^n * (2^n + 1) / 2` if `x ∈ I_n`;
* `2^(n - 1)` if `x ∈ I_0 \ I_1` (`t = 0 < n`);
* `2^(n + t - 1)` if `0 < t < n` and `x ∈ I_n(e_t)`;
* `0` otherwise. -/
theorem mul_fejerKernel_two_pow (n : ℕ) (x : DyadicGroup) :
    (2 : ℝ) ^ n * fejerKernel (2 ^ n) x =
      if ∀ k < n, x k = 0 then (2 : ℝ) ^ n * ((2 : ℝ) ^ n + 1) / 2
      else
        ∑ t ∈ Finset.range n,
          if (∀ k < n, x k = if k = t then 1 else 0) then
            if t = 0 then (2 : ℝ) ^ (n - 1) else (2 : ℝ) ^ (n + t - 1)
          else 0 := by
  have hpos : (2 ^ n : ℕ) ≠ 0 := by positivity
  rw [show (2 : ℝ) ^ n * fejerKernel (2 ^ n) x = ((2 ^ n : ℕ) : ℝ) * fejerKernel (2 ^ n) x by
    push_cast; rfl, mul_fejerKernel_eq hpos x]
  induction n with
  | zero =>
    simp
  | succ m ih =>
    have hm_ne : (2 ^ m : ℕ) ≠ 0 := by positivity
    have ih' := ih hm_ne
    rw [sum_dirichletKernel_Icc_two_pow_succ m x, ih']
    by_cases hm0 : ∀ k < m, x k = 0
    · have hD : dirichletKernel (2 ^ m) x = (2 : ℝ) ^ m :=
        dirichletKernel_two_pow_of_mem (fun k hk ↦ hm0 k hk)
      rcases zmod2_eq_zero_or_one (x m) with hxm0 | hxm1
      · have hm1 : ∀ k < m + 1, x k = 0 := fun k hk ↦ by
          rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
          · exact hm0 k hlt
          · exact hxm0
        rw [ite_eq_left hm0, ite_eq_left hm1, rademacher_apply_zero hxm0, hD, pow_succ]
        ring
      · have hm1 : ¬ ∀ k < m + 1, x k = 0 := fun h ↦
          one_ne_zero (hxm1.symm.trans (h m (Nat.lt_succ_self m)))
        rw [ite_eq_left hm0, ite_eq_right hm1, rademacher_apply_one hxm1, hD]
        have hsum_single :
            (∑ t ∈ Finset.range (m + 1),
              if (∀ k < m + 1, x k = if k = t then 1 else 0) then
                if t = 0 then (2 : ℝ) ^ (m + 1 - 1) else (2 : ℝ) ^ (m + 1 + t - 1)
              else 0) =
              if m = 0 then (2 : ℝ) ^ (m + 1 - 1) else (2 : ℝ) ^ (m + 1 + m - 1) := by
          have hmem : m ∈ Finset.range (m + 1) := Finset.mem_range.2 (Nat.lt_succ_self m)
          rw [← Finset.add_sum_erase _ _ hmem]
          have hcond_m : ∀ k < m + 1, x k = if k = m then 1 else 0 := fun k hk ↦ by
            rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
            · simp [hlt.ne, hm0 k hlt]
            · simp [hxm1]
          have hzero : ∑ t ∈ (Finset.range (m + 1)).erase m,
              (if (∀ k < m + 1, x k = if k = t then 1 else 0) then
                if t = 0 then (2 : ℝ) ^ (m + 1 - 1) else (2 : ℝ) ^ (m + 1 + t - 1)
              else 0) = 0 := by
            refine Finset.sum_eq_zero fun t ht ↦ ?_
            have htm : t ≠ m := (Finset.mem_erase.1 ht).1
            have ht_lt : t < m := by
              have := Finset.mem_range.1 (Finset.mem_erase.1 ht).2
              omega
            have hnot : ¬ ∀ k < m + 1, x k = if k = t then 1 else 0 := fun h ↦ by
              have := h t (Nat.lt_succ_of_lt ht_lt)
              rw [ite_eq_left rfl, hm0 t ht_lt] at this
              exact zero_ne_one this
            rw [ite_eq_right hnot]
          rw [hzero, add_zero, ite_eq_left hcond_m]
        rw [hsum_single]
        rcases Nat.eq_zero_or_pos m with rfl | hm_pos
        · norm_num
        · rw [ite_eq_right hm_pos.ne', show m + 1 + m - 1 = m + m by omega, pow_add]
          ring
    · have hm1 : ¬ ∀ k < m + 1, x k = 0 := fun h ↦ hm0 fun k hk ↦ h k (Nat.lt_succ_of_lt hk)
      have hD : dirichletKernel (2 ^ m) x = 0 :=
        dirichletKernel_two_pow_of_notMem hm0
      rw [ite_eq_right hm0, ite_eq_right hm1, hD, mul_zero, add_zero]
      rcases zmod2_eq_zero_or_one (x m) with hxm0 | hxm1
      · rw [rademacher_apply_zero hxm0, show (1 : ℝ) + 1 = 2 by norm_num, Finset.mul_sum]
        rw [Finset.sum_range_succ]
        have hnot_m : ¬ ∀ k < m + 1, x k = if k = m then 1 else 0 := fun h ↦ by
          have := h m (Nat.lt_succ_self m)
          rw [ite_eq_left rfl, hxm0] at this
          exact zero_ne_one this
        rw [ite_eq_right hnot_m, add_zero]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htm : t < m := Finset.mem_range.1 ht
        have hiff : (∀ k < m + 1, x k = if k = t then 1 else 0) ↔
            (∀ k < m, x k = if k = t then 1 else 0) := by
          constructor
          · intro h k hk; exact h k (Nat.lt_succ_of_lt hk)
          · intro h k hk
            rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hlt | rfl
            · exact h k hlt
            · simp [htm.ne', hxm0]
        by_cases hcond : ∀ k < m, x k = if k = t then 1 else 0
        · rw [ite_eq_left hcond, ite_eq_left (hiff.2 hcond)]
          by_cases ht0 : t = 0
          · subst ht0
            have hm_pos : 1 ≤ m := by omega
            rw [ite_eq_left rfl, ite_eq_left rfl, show m + 1 - 1 = (m - 1) + 1 by omega, pow_succ']
          · rw [ite_eq_right ht0, ite_eq_right ht0,
              show m + 1 + t - 1 = (m + t - 1) + 1 by omega, pow_succ']
        · rw [ite_eq_right hcond, ite_eq_right (fun hc ↦ hcond (hiff.1 hc)), mul_zero]
      · rw [rademacher_apply_one hxm1, show (1 : ℝ) + -1 = 0 by norm_num, zero_mul]
        symm
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        have hnot : ¬ ∀ k < m + 1, x k = if k = t then 1 else 0 := fun h ↦ by
          by_cases htm : t = m
          · subst htm
            apply hm0
            intro k hk
            have hk1 := h k (Nat.lt_succ_of_lt hk)
            simpa [hk.ne] using hk1
          · have hm_val := h m (Nat.lt_succ_self m)
            rw [ite_eq_right (Ne.symm htm), hxm1] at hm_val
            exact one_ne_zero hm_val
        rw [ite_eq_right hnot]

/-- Exact statement of `lemma2` for `K_{2^n}(x)` in `main.tex`:
* `K_{2^n}(x) = (2^n + 1) / 2` if `x ∈ I_n`;
* `K_{2^n}(x) = 2^(t - 1)` (as `(2 : ℝ) ^ ((t : ℤ) - 1)`, equal to `1/2` for `t = 0`)
  if `t < n` and `x ∈ I_n(e_t)`;
* `K_{2^n}(x) = 0` otherwise. -/
theorem fejerKernel_two_pow (n : ℕ) (x : DyadicGroup) [Decidable (x ∈ originCylinder n)]
    [∀ t, Decidable (x ∈ cylinder n (basisVec t))] :
    fejerKernel (2 ^ n) x =
      if x ∈ originCylinder n then ((2 : ℝ) ^ n + 1) / 2
      else
        ∑ t ∈ Finset.range n,
          if x ∈ cylinder n (basisVec t) then (2 : ℝ) ^ ((t : ℤ) - 1) else 0 := by
  have hmul := mul_fejerKernel_two_pow n x
  have hpow_ne : (2 : ℝ) ^ n ≠ 0 := by positivity
  apply mul_left_cancel₀ hpow_ne
  rw [hmul, mul_ite, Finset.mul_sum]
  have hcond0 : (∀ k < n, x k = 0) ↔ x ∈ originCylinder n := Iff.rfl
  by_cases hx : x ∈ originCylinder n
  · rw [ite_eq_left (hcond0.2 hx), ite_eq_left hx]
    ring
  · rw [ite_eq_right (fun h ↦ hx (hcond0.1 h)), ite_eq_right hx]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have ht_iff : (∀ k < n, x k = if k = t then 1 else 0) ↔ x ∈ cylinder n (basisVec t) := by
      simp only [mem_cylinder, basisVec_apply]
    by_cases hxt : x ∈ cylinder n (basisVec t)
    · rw [ite_eq_left (ht_iff.2 hxt), ite_eq_left hxt]
      by_cases ht0 : t = 0
      · subst ht0
        have hn_pos : n ≠ 0 := by
          intro hn0
          subst hn0
          exact hx (by simp)
        rw [ite_eq_left rfl, Nat.cast_zero, zero_sub, zpow_neg_one,
          ← pow_sub_one_mul hn_pos (2 : ℝ)]
        ring
      · rw [ite_eq_right ht0]
        rw [show ((t : ℤ) - 1) = ((t - 1 : ℕ) : ℤ) by omega, zpow_natCast, ← pow_add,
          show n + (t - 1) = n + t - 1 by omega]
    · rw [ite_eq_right (fun h ↦ hxt (ht_iff.1 h)), ite_eq_right hxt, mul_zero]

theorem fejerKernel_two_pow_nonneg (n : ℕ) (x : DyadicGroup) : 0 ≤ fejerKernel (2 ^ n) x := by
  classical
  rw [fejerKernel_two_pow]
  split_ifs
  · positivity
  · exact Finset.sum_nonneg fun t _ ↦ by split_ifs <;> positivity

theorem fejerKernel_two_pow_of_mem_originCylinder {n : ℕ} {x : DyadicGroup}
    (hx : x ∈ originCylinder n) : fejerKernel (2 ^ n) x = ((2 : ℝ) ^ n + 1) / 2 := by
  classical
  rw [fejerKernel_two_pow, ite_eq_left hx]

theorem fejerKernel_two_pow_of_mem_cylinder_basisVec {t n : ℕ} (ht : t < n) {x : DyadicGroup}
    (hx : x ∈ cylinder n (basisVec t)) :
    fejerKernel (2 ^ n) x = (2 : ℝ) ^ ((t : ℤ) - 1) := by
  classical
  have hnot : x ∉ originCylinder n := fun h0 ↦ by
    have h1 : x t = 1 := by simpa [basisVec_self] using hx t ht
    have h0t : x t = 0 := h0 t ht
    exact one_ne_zero (h1.symm.trans h0t)
  rw [fejerKernel_two_pow, ite_eq_right hnot]
  have hmem : t ∈ Finset.range n := Finset.mem_range.2 ht
  rw [← Finset.add_sum_erase _ _ hmem, ite_eq_left hx]
  have hzero : ∑ u ∈ (Finset.range n).erase t,
      (if x ∈ cylinder n (basisVec u) then (2 : ℝ) ^ ((u : ℤ) - 1) else 0) = 0 := by
    refine Finset.sum_eq_zero fun u hu ↦ ?_
    have hut : u ≠ t := (Finset.mem_erase.1 hu).1
    have hnotu : x ∉ cylinder n (basisVec u) := fun hxu ↦ by
      have h1 : x t = 1 := by simpa [basisVec_self] using hx t ht
      have h0 : x t = 0 := by simpa [hut.symm] using hxu t ht
      exact zero_ne_one (h0.symm.trans h1)
    rw [ite_eq_right hnotu]
  rw [hzero, add_zero]

theorem fejerKernel_two_pow_of_notMem {n : ℕ} {x : DyadicGroup}
    (hx0 : x ∉ originCylinder n) (hxt : ∀ t < n, x ∉ cylinder n (basisVec t)) :
    fejerKernel (2 ^ n) x = 0 := by
  classical
  rw [fejerKernel_two_pow, ite_eq_right hx0]
  refine Finset.sum_eq_zero fun t ht ↦ ?_
  rw [ite_eq_right (hxt t (Finset.mem_range.1 ht))]

/-! ### 2. Gát's Formula for $n K_n$ -/

/-- Exact recursive splitting of `n K_n = ∑_{k=1}^n D_k` at the highest power of two
$n = 2^m + j$ ($0 \le j \le 2^m$):
$$(2^m + j) K_{2^m + j} = (2^m K_{2^m} + j D_{2^m}) + w_{2^m} (j K_j).$$ -/
theorem mul_fejerKernel_add_two_pow {j m : ℕ} (hj : j ≤ 2 ^ m) (x : DyadicGroup) :
    ((2 ^ m + j : ℕ) : ℝ) * fejerKernel (2 ^ m + j) x =
      ((2 : ℝ) ^ m * fejerKernel (2 ^ m) x + (j : ℝ) * dirichletKernel (2 ^ m) x) +
        walsh (2 ^ m) x * ((j : ℝ) * fejerKernel j x) := by
  have hne : 2 ^ m + j ≠ 0 := by positivity
  rw [mul_fejerKernel_eq hne x]
  have hsplit : Finset.Icc 1 (2 ^ m + j) =
      Finset.Icc 1 (2 ^ m) ∪ Finset.image (fun k ↦ k + 2 ^ m) (Finset.Icc 1 j) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_image]
    constructor
    · intro ⟨hk1, hk2⟩
      by_cases hk : k ≤ 2 ^ m
      · exact Or.inl ⟨hk1, hk⟩
      · right
        exact ⟨k - 2 ^ m, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨hk1, hk2⟩ | ⟨a, ⟨ha1, ha2⟩, rfl⟩)
      · exact ⟨hk1, by omega⟩
      · exact ⟨by omega, by omega⟩
  have hdisj : Disjoint (Finset.Icc 1 (2 ^ m))
      (Finset.image (fun k ↦ k + 2 ^ m) (Finset.Icc 1 j)) := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [Finset.mem_Icc, Finset.mem_image] at hk1 hk2
    rcases hk2 with ⟨a, ⟨ha1, _⟩, rfl⟩
    omega
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image (fun a _ b _ hab ↦ by omega)]
  have hfirst : ∑ k ∈ Finset.Icc 1 (2 ^ m), dirichletKernel k x =
      (2 : ℝ) ^ m * fejerKernel (2 ^ m) x := by
    have h2m_ne : (2 ^ m : ℕ) ≠ 0 := by positivity
    simpa using (mul_fejerKernel_eq h2m_ne x).symm
  have hsecond : ∑ a ∈ Finset.Icc 1 j, dirichletKernel (a + 2 ^ m) x =
      (j : ℝ) * dirichletKernel (2 ^ m) x + walsh (2 ^ m) x * ((j : ℝ) * fejerKernel j x) := by
    have hcongr : ∑ a ∈ Finset.Icc 1 j, dirichletKernel (a + 2 ^ m) x =
        ∑ a ∈ Finset.Icc 1 j,
          (dirichletKernel (2 ^ m) x + walsh (2 ^ m) x * dirichletKernel a x) := by
      refine Finset.sum_congr rfl fun a ha ↦ ?_
      exact dirichletKernel_add_two_pow ((Finset.mem_Icc.1 ha).2.trans hj) x
    rw [hcongr, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Icc, nsmul_eq_mul,
      ← Finset.mul_sum]
    by_cases hj0 : j = 0
    · subst hj0
      simp
    · rw [show j + 1 - 1 = j by omega, ← mul_fejerKernel_eq hj0 x]
  rw [hfirst, hsecond]
  ring

/-- Binary Gát decomposition factor above bit `k`:
$P_{>k}(n, x) := \prod_{j > k,\, n_j = 1} w_{2^j}(x)$. -/
def gatSignAbove (n k : ℕ) (x : DyadicGroup) : ℝ :=
  ∏ j ∈ Finset.Icc (k + 1) (leadingBit n), if n.testBit j then walsh (2 ^ j) x else 1

theorem gatSignAbove_def (n k : ℕ) (x : DyadicGroup) :
    gatSignAbove n k x =
      ∏ j ∈ Finset.Icc (k + 1) (leadingBit n), if n.testBit j then walsh (2 ^ j) x else 1 := rfl

@[simp]
theorem abs_gatSignAbove (n k : ℕ) (x : DyadicGroup) : |gatSignAbove n k x| = 1 := by
  rw [gatSignAbove, Finset.abs_prod]
  refine Finset.prod_eq_one fun j _ ↦ ?_
  split_ifs <;> simp

theorem gatSignAbove_of_leadingBit_le {n k : ℕ} (hk : leadingBit n ≤ k) (x : DyadicGroup) :
    gatSignAbove n k x = 1 := by
  rw [gatSignAbove, Finset.Icc_eq_empty (by omega), Finset.prod_empty]

theorem gatSignAbove_add_two_pow {j m k : ℕ} (hj : j < 2 ^ m) (hk : k < m) (x : DyadicGroup) :
    gatSignAbove (j + 2 ^ m) k x = walsh (2 ^ m) x * gatSignAbove j k x := by
  have hm_top : leadingBit (j + 2 ^ m) = m := by
    refine (leadingBit_eq_iff (by positivity)).2 ⟨Nat.le_add_left _ _, ?_⟩
    rw [Nat.pow_succ]
    omega
  rw [gatSignAbove, gatSignAbove, hm_top]
  have hmem : m ∈ Finset.Icc (k + 1) m := Finset.mem_Icc.2 ⟨by omega, le_rfl⟩
  rw [← Finset.mul_prod_erase _ _ hmem]
  have hm_bit : (j + 2 ^ m).testBit m = true := by
    rw [Nat.add_comm, Nat.testBit_two_pow_add_eq, Nat.testBit_eq_false_of_lt hj]
    rfl
  rw [ite_eq_left hm_bit]
  congr 1
  have herase : (Finset.Icc (k + 1) m).erase m = Finset.Icc (k + 1) (m - 1) := by
    ext i; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [herase]
  by_cases hj0 : j = 0
  · subst hj0
    simp only [Nat.zero_add, leadingBit_zero, Finset.Icc_eq_empty_of_lt (by omega : 0 < k + 1),
      Finset.prod_empty]
    refine Finset.prod_eq_one fun i hi ↦ ?_
    have him : i < m := by have := (Finset.mem_Icc.1 hi).2; omega
    rw [ite_eq_right (by rw [Nat.testBit_two_pow_of_ne him.ne']; simp)]
  · have hj_top : leadingBit j ≤ m - 1 := by
      have hlt : 2 ^ leadingBit j < 2 ^ m :=
        (two_pow_leadingBit_le (Nat.pos_of_ne_zero hj0)).trans_lt hj
      have hlt' : leadingBit j < m := (Nat.pow_lt_pow_iff_right one_lt_two).1 hlt
      omega
    have hcongr : ∀ i ∈ Finset.Icc (k + 1) (m - 1),
        (if (j + 2 ^ m).testBit i then walsh (2 ^ i) x else 1) =
        (if j.testBit i then walsh (2 ^ i) x else 1) := fun i hi ↦ by
      have him : i < m := by
        have := (Finset.mem_Icc.1 hi).2
        omega
      rw [Nat.add_comm j (2 ^ m), Nat.testBit_two_pow_add_gt him]
    rw [Finset.prod_congr rfl hcongr]
    by_cases hkl : k + 1 ≤ leadingBit j
    · have hsplit : Finset.Icc (k + 1) (m - 1) =
          Finset.Icc (k + 1) (leadingBit j) ∪ Finset.Ioc (leadingBit j) (m - 1) := by
        ext i; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
      have hdisj : Disjoint (Finset.Icc (k + 1) (leadingBit j))
          (Finset.Ioc (leadingBit j) (m - 1)) := by
        rw [Finset.disjoint_left]
        intro i hi1 hi2
        simp only [Finset.mem_Icc, Finset.mem_Ioc] at hi1 hi2
        omega
      rw [hsplit, Finset.prod_union hdisj]
      have htail : ∏ i ∈ Finset.Ioc (leadingBit j) (m - 1),
          (if j.testBit i then walsh (2 ^ i) x else 1) = 1 := by
        refine Finset.prod_eq_one fun i hi ↦ ?_
        have hi_gt : leadingBit j < i := (Finset.mem_Ioc.1 hi).1
        rw [ite_eq_right (by rw [testBit_eq_false_of_leadingBit_lt hi_gt]; simp)]
      rw [htail, mul_one]
    · have hemp : Finset.Icc (k + 1) (leadingBit j) = ∅ := Finset.Icc_eq_empty (by omega)
      rw [hemp, Finset.prod_empty]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      have hi_gt : leadingBit j < i := by
        have := (Finset.mem_Icc.1 hi).1
        omega
      rw [ite_eq_right (by rw [testBit_eq_false_of_leadingBit_lt hi_gt]; simp)]

/-- Gát's identity for all `n : ℕ`:
$$n K_n(x) = \sum_{k=0}^{|n|} \mathbf{1}_{n_k = 1}\, P_{>k}(n, x)
  \bigl(2^k K_{2^k}(x) + (n \bmod 2^k) D_{2^k}(x)\bigr).$$ -/
theorem mul_fejerKernel_eq_gat (n : ℕ) (x : DyadicGroup) :
    (n : ℝ) * fejerKernel n x =
      ∑ k ∈ Finset.range (leadingBit n + 1),
        if n.testBit k then
          gatSignAbove n k x *
            ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
              ((n % 2 ^ k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)
        else 0 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hn : n = 0
    · subst hn
      simp
    · set m := leadingBit n
      set j := n - 2 ^ m
      have hm_le : 2 ^ m ≤ n := two_pow_leadingBit_le (Nat.pos_of_ne_zero hn)
      have hn_lt : n < 2 ^ (m + 1) := lt_two_pow_leadingBit_succ n
      have hj_lt : j < 2 ^ m := by
        rw [Nat.pow_succ] at hn_lt
        omega
      have hn_eq : 2 ^ m + j = n := by omega
      have hstep := mul_fejerKernel_add_two_pow hj_lt.le x
      rw [hn_eq] at hstep
      have hm_mod : n % 2 ^ m = j := by
        rw [← hn_eq, Nat.add_comm, show j + 2 ^ m = j + 1 * 2 ^ m by ring,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj_lt]
      rw [hstep, ih j (by omega)]
      conv_rhs => rw [Finset.sum_range_succ, hm_mod]
      have hm_bit : n.testBit m = true := testBit_leadingBit (Nat.pos_of_ne_zero hn)
      rw [ite_eq_left hm_bit, gatSignAbove_of_leadingBit_le le_rfl, one_mul]
      rw [add_comm ((2 : ℝ) ^ m * fejerKernel (2 ^ m) x + (j : ℝ) * dirichletKernel (2 ^ m) x)]
      congr 1
      rw [Finset.mul_sum]
      by_cases hj0 : j = 0
      · rw [hj0]
        simp only [mul_zero, leadingBit_zero, zero_add,
          Finset.range_one, Finset.sum_singleton, Nat.zero_testBit, Bool.false_eq_true, ↓reduceIte]
        refine (Finset.sum_eq_zero fun k hk ↦ ?_).symm
        have hkm : k < m := Finset.mem_range.1 hk
        have hbit : n.testBit k = false := by
          rw [← hn_eq, hj0, Nat.add_zero]
          exact Nat.testBit_two_pow_of_ne hkm.ne'
        rw [ite_eq_right (by rw [hbit]; simp)]
      · have hj_top : leadingBit j < m := by
          have h1 : 2 ^ leadingBit j < 2 ^ m :=
            (two_pow_leadingBit_le (Nat.pos_of_ne_zero hj0)).trans_lt hj_lt
          exact (Nat.pow_lt_pow_iff_right one_lt_two).1 h1
        have hsplit : Finset.range m =
            Finset.range (leadingBit j + 1) ∪ Finset.Ico (leadingBit j + 1) m := by
          ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
        have hdisj : Disjoint (Finset.range (leadingBit j + 1))
            (Finset.Ico (leadingBit j + 1) m) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
        rw [hsplit, Finset.sum_union hdisj]
        have htail : ∑ k ∈ Finset.Ico (leadingBit j + 1) m,
            (if n.testBit k then
              gatSignAbove n k x *
                ((2 : ℝ) ^ k * fejerKernel (2 ^ k) x +
                  ((n % 2 ^ k : ℕ) : ℝ) * dirichletKernel (2 ^ k) x)
            else 0) = 0 := by
          refine Finset.sum_eq_zero fun k hk ↦ ?_
          have hkj : leadingBit j < k := (Finset.mem_Ico.1 hk).1
          have hkm : k < m := (Finset.mem_Ico.1 hk).2
          have hbit : n.testBit k = false := by
            rw [← hn_eq, Nat.testBit_two_pow_add_gt hkm]
            exact testBit_eq_false_of_leadingBit_lt hkj
          rw [ite_eq_right (by rw [hbit]; simp)]
        rw [htail, add_zero]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hkm : k < m := (Finset.mem_range.1 hk).trans_le hj_top
        have hbit_eq : n.testBit k = j.testBit k := by
          rw [← hn_eq, Nat.testBit_two_pow_add_gt hkm]
        have hmod_eq : n % 2 ^ k = j % 2 ^ k := by
          have hdvd : 2 ^ k ∣ 2 ^ m := Nat.pow_dvd_pow 2 hkm.le
          rw [← hn_eq, Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, zero_add, Nat.mod_mod]
        have hgat_eq : gatSignAbove n k x = walsh (2 ^ m) x * gatSignAbove j k x := by
          rw [← hn_eq, Nat.add_comm]
          exact gatSignAbove_add_two_pow hj_lt hkm x
        rw [hbit_eq, hmod_eq, hgat_eq]
        split_ifs <;> ring

end MeasureTheory.WalshFourier
