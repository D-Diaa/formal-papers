/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.EuclideanDomain.GaussianBaseSet
public import PaperLib.RingTheory.EuclideanDomain.MinimalEuclideanFunction
public import PaperLib.RingTheory.EuclideanDomain.MotzkinSet

import PaperLib.NumberTheory.Zsqrtd.GaussDivision
import PaperLib.RingTheory.EuclideanDomain.Filtration
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Motzkin's Minimal Euclidean Function and Filtration on the Gaussian Integers

This module proves Lenstra's characterization of Motzkin's derived filtration
$(R_n(\mathbb{Z}[i]))_{n \in \mathbb{N}}$ (`EuclideanDomain.motzkinSet GaussianInt`) in terms of
the base-$(1 + i)$ digit-ball sets $B_n$ (`GaussianInt.baseOnePlusISet`) using Graves' octagonal
snowflakes and doilies (`GaussianInt.snowflakeSet`, `GaussianInt.doilySet`), yielding Motzkin's
minimal Euclidean function $\phi_{\mathbb{Z}[i]}$ (`EuclideanDomain.minimalEuclideanFunction`) on
the Gaussian integers:

- **Remainder containment (`GaussianInt.baseOnePlusISet_subset_motzkinSet_succ`)**: every element
  $b \in B_n$ belongs to `motzkinSet GaussianInt (n + 1)`, proved via Graves' doily decomposition
  $B_n \setminus \{0\} = \bigsqcup_{j=0}^n (1+i)^j D_{n-j}$ and Gauss nearest-integer division
  (`GaussianInt.gaussRem`), shifting remainders outside $B_{n-1}$ by units into $D_{n-1}$.
- **Sharp octagonal norm bounds and divisor lemma (`GaussianInt.mem_baseOnePlusISet_pred_of_mul`)**:
  every $d \in \mathrm{octagonalBound}\, m$ ($m \ge 1$) satisfies
  $\mathrm{Nm}(d) < 5 (w_{m-1} - 1)^2$ and $2\,\mathrm{Nm}(d) < 5 (w_m - 2)^2$, so dividing an
  octagonal bound by a non-unit factor $q$ preserves strict membership inside the preceding
  base-$(1+i)$ stage $B_{n-1}$.
- **Exact identification (`GaussianInt.motzkinSet_gaussianInt_eq_baseOnePlusISet`)**:
  `motzkinSet GaussianInt (n + 1) = baseOnePlusISet n` for every $n \in \mathbb{N}$, together with
  the evaluation formulas `GaussianInt.minimalEuclideanFunction_gaussianInt_le_iff` and
  `GaussianInt.minimalEuclideanFunction_gaussianInt_eq_sInf`.

## Main results

- `GaussianInt.baseOnePlusISet_subset_motzkinSet_succ`: $B_n \subseteq R_{n+1}(\mathbb{Z}[i])$.
- `GaussianInt.mem_baseOnePlusISet_pred_of_mul`: divisor descent inside $B_n$ for non-unit
  multipliers.
- `GaussianInt.motzkinSet_succ_subset_baseOnePlusISet`: $R_{n+1}(\mathbb{Z}[i]) \subseteq B_n$.
- `GaussianInt.motzkinSet_gaussianInt_eq_baseOnePlusISet`: exact identity
  $R_{n+1}(\mathbb{Z}[i]) = B_n$ for all $n \in \mathbb{N}$.
- `GaussianInt.minimalEuclideanFunction_gaussianInt_le_iff`,
  `GaussianInt.minimalEuclideanFunction_gaussianInt_eq_sInf`: sublevel equivalence
  $\phi_{\mathbb{Z}[i]}(z) \le n \iff z \in B_n$ and explicit minimal-length formula.

## Examples

- `GaussianInt.minimalEuclideanFunction_five`,
  `GaussianInt.minimalEuclideanFunction_ninety_add_44i`:
  concrete evaluations $\phi_{\mathbb{Z}[i]}(5) = 3$ and
  $\phi_{\mathbb{Z}[i]}(90 + 44i) = 11$.

## References

- T. S. Motzkin, *The Euclidean algorithm*, Bull. Amer. Math. Soc. **55** (1949), 1142–1146,
  `doi:10.1090/s0002-9904-1949-09344-8`.
- P. Samuel, *About Euclidean rings*, J. Algebra **19** (1971), 282–301,
  `doi:10.1016/0021-8693(71)90110-4`.
- H. W. Lenstra Jr., *Euclidean number fields of large degree*, Invent. Math. **38** (1976),
  237–254, `doi:10.1007/bf01403131` (and 1974 lecture notes characterizing $\phi_{\mathbb{Z}[i]}$).
- J. Neukirch, *Algebraic Number Theory*, Springer, Berlin, 1999, ISBN 3-540-65399-6,
  `doi:10.1007/978-3-662-03983-0`.
- H. Graves, *The minimal Euclidean function on the Gaussian integers*, Indag. Math. (N.S.)
  **33** (2022), no. 6, 1149–1161, `doi:10.1016/j.indag.2022.09.005`.

## Tags

Gaussian integers, Euclidean domain, Motzkin filtration, minimal Euclidean function, Lenstra, Graves
-/

public section

namespace GaussianInt

open EuclideanDomain Zsqrtd

private lemma onePlusIVal_one_add_i_pow (k : ℕ) :
    onePlusIVal ((⟨1, 1⟩ : GaussianInt) ^ k) = k := by
  induction k with
  | zero => simp
  | succ t ih => rw [pow_succ', onePlusIVal_one_add_i_mul (pow_ne_zero t (by decide)), ih]

/-! ### Upper inclusion: `baseOnePlusISet n ⊆ motzkinSet GaussianInt (n + 1)` -/

private lemma aligned_octagonalBound_not_mem_bounds {m : ℕ} (hm : 1 ≤ m)
    {r : GaussianInt} (hoct : r ∈ octagonalBound m) (hnmem : r ∉ baseOnePlusISet m)
    (hord : 0 ≤ r.im ∧ r.im ≤ r.re) :
    ((wSeq (m + 1) : ℤ) - wSeq m ≤ r.re ∧
      (wSeq (m + 2) : ℤ) - wSeq (m + 1) ≤ r.re + r.im) ∧
    ((wSeq (m + 2) : ℤ) - wSeq (m + 1) ≤ r.re - r.im ∨
      (wSeq (m + 1) : ℤ) - wSeq m ≤ r.im) := by
  have hr0 : r ≠ 0 := fun h ↦ hnmem (h ▸ zero_mem_baseOnePlusISet m)
  have hre_abs : |r.re| = r.re := abs_of_nonneg (le_trans hord.1 hord.2)
  have him_abs : |r.im| = r.im := abs_of_nonneg hord.1
  have hlinf_eq : linfNorm r = r.re := by
    rw [linfNorm_def, hre_abs, him_abs, max_eq_left hord.2]
  have hl1_eq : l1Norm r = r.re + r.im := by rw [l1Norm_def, hre_abs, him_abs]
  have ho := (mem_octagonalBound_iff m r).mp hoct
  rw [hlinf_eq, hl1_eq] at ho
  have hd1 := wSeq_succ_sub hm
  have hle1 := wSeq_le_wSeq (Nat.le_succ m)
  have hd2 := wSeq_succ_sub (by omega : 1 ≤ m + 1)
  have hle2 := wSeq_le_wSeq (Nat.le_succ (m + 1))
  have hdiff1 : (wSeq (m + 1) : ℤ) - wSeq m = (2 : ℤ) ^ ((m + 1) / 2) := by
    zify [hle1] at hd1; exact hd1
  have hdiff2 : (wSeq (m + 2) : ℤ) - wSeq (m + 1) = (2 : ℤ) ^ ((m + 2) / 2) := by
    zify [hle2] at hd2; exact hd2
  -- Step: split on whether `twoVal r ≥ (m + 1) / 2` or `<` (snowflake descent).
  by_cases h2le : (m + 1) / 2 ≤ twoVal r
  · have hpow_le : (2 : ℤ) ^ ((m + 1) / 2) ≤ (2 : ℤ) ^ twoVal r :=
      pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) h2le
    have hre_ge : (2 : ℤ) ^ ((m + 1) / 2) ≤ r.re := by
      rw [← hlinf_eq]; exact hpow_le.trans (two_pow_twoVal_le_linfNorm hr0)
    have hre_dvd : (2 : ℤ) ^ ((m + 1) / 2) ∣ r.re :=
      (pow_dvd_pow (2 : ℤ) h2le).trans (two_pow_twoVal_dvd_re r)
    have him_dvd : (2 : ℤ) ^ ((m + 1) / 2) ∣ r.im :=
      (pow_dvd_pow (2 : ℤ) h2le).trans (two_pow_twoVal_dvd_im r)
    rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
    · have hk1 : 1 ≤ k := by omega
      have hdiv1 : (2 * k + 1) / 2 = k := by omega
      have hdiv2 : (2 * k + 2) / 2 = k + 1 := by omega
      rw [hdiv1] at hdiff1 hre_ge hre_dvd him_dvd
      rw [hdiv2] at hdiff2
      have hk_pos : (0 : ℤ) < (2 : ℤ) ^ k := pow_pos (by decide : (0 : ℤ) < 2) k
      have hw2k : (wSeq (2 * k) : ℤ) = 3 * (2 : ℤ) ^ k := by rw [wSeq_two_mul]; push_cast; ring
      rcases hre_dvd with ⟨a, ha⟩
      rcases him_dvd with ⟨b, hb⟩
      have h2k1 : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by ring
      have ha_le : a ≤ 2 := by
        by_contra hgt
        have h3 : 3 ≤ a := by omega
        have hmul : 3 * (2 : ℤ) ^ k ≤ a * (2 : ℤ) ^ k :=
          mul_le_mul_of_nonneg_right h3 hk_pos.le
        rw [mul_comm a ((2 : ℤ) ^ k), ← ha] at hmul
        linarith [ho.1, hw2k]
      have ha_ge : 1 ≤ a := by
        by_contra hlt
        have h0 : a ≤ 0 := by omega
        have hmul : (2 : ℤ) ^ k * a ≤ (2 : ℤ) ^ k * 0 := mul_le_mul_of_nonneg_left h0 hk_pos.le
        rw [← ha, mul_zero] at hmul
        linarith [hk_pos, hre_ge]
      have hb_ge : 0 ≤ b := by
        by_contra hlt
        have hneg : b ≤ -1 := by omega
        have hmul : (2 : ℤ) ^ k * b ≤ (2 : ℤ) ^ k * (-1) :=
          mul_le_mul_of_nonneg_left hneg hk_pos.le
        rw [← hb] at hmul
        linarith [hord.1, hk_pos]
      have hb_le : b ≤ a := by
        rw [ha, hb] at hord
        exact (mul_le_mul_iff_right₀ hk_pos).mp (by linarith [hord.2])
      have ha1_not : ¬ (a = 1 ∧ b = 0) := by
        rintro ⟨rfl, rfl⟩
        apply hnmem
        have hcast : (2 : GaussianInt) ^ k = (((2 : ℤ) ^ k : ℤ) : GaussianInt) := by
          push_cast; rfl
        have hr_re : r.re = ((2 : GaussianInt) ^ k * 1).re := by
          rw [mul_one, ha, mul_one, hcast, Zsqrtd.re_intCast]
        have hr_im : r.im = ((2 : GaussianInt) ^ k * 1).im := by
          rw [mul_one, hb, mul_zero, hcast, Zsqrtd.im_intCast]
        have hr_eq : r = (2 : GaussianInt) ^ k * 1 := Zsqrtd.ext hr_re hr_im
        exact ((baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet (2 * k)).symm.subset
          (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_range.mpr (by omega), 1,
            by rw [Nat.sub_self, snowflakeSet_zero_eq]; simp, hr_eq.symm⟩)).1
      have hsum_ge : 2 ≤ a + b := by omega
      have hdisj : 2 ≤ a - b ∨ 1 ≤ b := by omega
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hdiff1]; exact hre_ge
      · rw [hdiff2, h2k1, ha, hb]
        have : (2 : ℤ) * (2 : ℤ) ^ k ≤ (a + b) * (2 : ℤ) ^ k :=
          mul_le_mul_of_nonneg_right hsum_ge hk_pos.le
        linarith
      · rcases hdisj with h1 | h2
        · left; rw [hdiff2, h2k1, ha, hb]
          have : (2 : ℤ) * (2 : ℤ) ^ k ≤ (a - b) * (2 : ℤ) ^ k :=
            mul_le_mul_of_nonneg_right h1 hk_pos.le
          linarith
        · right; rw [hdiff1, hb]
          have : (1 : ℤ) * (2 : ℤ) ^ k ≤ b * (2 : ℤ) ^ k :=
            mul_le_mul_of_nonneg_right h2 hk_pos.le
          linarith
    · have hdiv1 : (2 * k + 1 + 1) / 2 = k + 1 := by omega
      have hdiv2 : (2 * k + 1 + 2) / 2 = k + 1 := by omega
      rw [hdiv1] at hdiff1 hre_ge hre_dvd him_dvd
      rw [hdiv2] at hdiff2
      have hkp_pos : (0 : ℤ) < (2 : ℤ) ^ (k + 1) := pow_pos (by decide : (0 : ℤ) < 2) (k + 1)
      have hw2k1 : (wSeq (2 * k + 1) : ℤ) = 2 * (2 : ℤ) ^ (k + 1) := by
        rw [wSeq_two_mul_add_one]; push_cast; ring
      rcases hre_dvd with ⟨a, ha⟩
      rcases him_dvd with ⟨b, hb⟩
      have ha_lt : a ≤ 1 := by
        by_contra hgt
        have h2 : 2 ≤ a := by omega
        have hmul : 2 * (2 : ℤ) ^ (k + 1) ≤ a * (2 : ℤ) ^ (k + 1) :=
          mul_le_mul_of_nonneg_right h2 hkp_pos.le
        rw [mul_comm a ((2 : ℤ) ^ (k + 1)), ← ha] at hmul
        linarith [ho.1, hw2k1]
      have ha_ge : 1 ≤ a := by
        by_contra hlt
        have h0 : a ≤ 0 := by omega
        have hmul : (2 : ℤ) ^ (k + 1) * a ≤ (2 : ℤ) ^ (k + 1) * 0 :=
          mul_le_mul_of_nonneg_left h0 hkp_pos.le
        rw [← ha, mul_zero] at hmul
        linarith [hkp_pos, hre_ge]
      have ha1 : a = 1 := by omega
      have hb_ge : 0 ≤ b := by
        by_contra hlt
        have hneg : b ≤ -1 := by omega
        have hmul : (2 : ℤ) ^ (k + 1) * b ≤ (2 : ℤ) ^ (k + 1) * (-1) :=
          mul_le_mul_of_nonneg_left hneg hkp_pos.le
        rw [← hb] at hmul
        linarith [hord.1, hkp_pos]
      have hb_le : b ≤ 1 := by
        rw [ha, hb, ha1] at hord
        exact (mul_le_mul_iff_right₀ hkp_pos).mp (by linarith [hord.2])
      have hb_cases : b = 0 ∨ b = 1 := by omega
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · rw [hdiff1]; exact hre_ge
      · rw [hdiff2]; linarith [hre_ge, hord.1]
      · rcases hb_cases with rfl | rfl
        · left; rw [hdiff2, ha, hb, ha1]; simp
        · right; rw [hdiff1, hb, mul_one]
  · have hj_lt : twoVal r < (m + 1) / 2 := Nat.lt_of_not_ge h2le
    set j : ℕ := twoVal r
    have h2j_lt : 2 * j < m := by omega
    obtain ⟨s, hs_eq⟩ := two_pow_twoVal_dvd r
    change r = (2 : GaussianInt) ^ j * s at hs_eq
    have hs0 : s ≠ 0 := fun h ↦ hr0 (by simp [hs_eq, h])
    have hs_tv : twoVal s = 0 := by
      rw [twoVal_eq_iff hs0 0, pow_zero, pow_one]
      refine ⟨one_dvd _, fun h ↦ not_two_pow_twoVal_add_one_dvd hr0 ?_⟩
      change (2 : GaussianInt) ^ (j + 1) ∣ r
      rw [hs_eq, pow_succ]
      exact mul_dvd_mul_left ((2 : GaussianInt) ^ j) h
    have hs_nmem : s ∉ snowflakeSet (m - 2 * j) := fun hs_mem ↦
      hnmem ((baseOnePlusISet_sdiff_zero_eq_biUnion_snowflakeSet m).symm.subset
        (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), s, hs_mem, hs_eq.symm⟩)).1
    have hp_pos : (0 : ℤ) < (2 : ℤ) ^ j := pow_pos (by decide : (0 : ℤ) < 2) j
    have hp_nn : (0 : ℤ) ≤ (2 : ℤ) ^ j := hp_pos.le
    have hlinf_r : linfNorm r = (2 : ℤ) ^ j * linfNorm s := by
      rw [hs_eq]
      simpa [abs_of_nonneg hp_nn] using linfNorm_intCast_mul ((2 : ℤ) ^ j) s
    have hl1_r : l1Norm r = (2 : ℤ) ^ j * l1Norm s := by
      rw [hs_eq]
      simpa [abs_of_nonneg hp_nn] using l1Norm_intCast_mul ((2 : ℤ) ^ j) s
    have hsc1 : (wSeq m : ℤ) = (2 : ℤ) ^ j * wSeq (m - 2 * j) := by
      have h := wSeq_add_two_mul (m - 2 * j) j
      rw [Nat.sub_add_cancel h2j_lt.le] at h
      exact_mod_cast h
    have hsc2 : (wSeq (m + 1) : ℤ) = (2 : ℤ) ^ j * wSeq (m - 2 * j + 1) := by
      have h := wSeq_add_two_mul (m - 2 * j + 1) j
      rw [show m - 2 * j + 1 + 2 * j = m + 1 by omega] at h
      exact_mod_cast h
    have hfail : ¬ (linfNorm s ≤ (wSeq (m - 2 * j) : ℤ) - 2) ∨
        ¬ (l1Norm s ≤ (wSeq (m - 2 * j + 1) : ℤ) - 3) := by
      by_contra hboth
      push Not at hboth
      exact hs_nmem ((mem_snowflakeSet_iff (m - 2 * j) s).mpr
        ⟨hs0, hs_tv, (mem_octagonalBound_iff (m - 2 * j) s).mpr hboth⟩)
    set d1 : ℤ := (wSeq (m + 1) : ℤ) - wSeq m
    set d2 : ℤ := (wSeq (m + 2) : ℤ) - wSeq (m + 1)
    have hd1_eq : d1 = (2 : ℤ) ^ ((m + 1) / 2) := hdiff1
    have hd2_eq : d2 = (2 : ℤ) ^ ((m + 2) / 2) := hdiff2
    have hd1_le_d2 : d1 ≤ d2 := by
      rw [hd1_eq, hd2_eq]
      exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) (by omega)
    have hj1_le : j + 1 ≤ (m + 1) / 2 := hj_lt
    have hpow_le_d1 : (2 : ℤ) ^ (j + 1) ≤ d1 := by
      rw [hd1_eq]
      exact pow_le_pow_right₀ (by decide : (1 : ℤ) ≤ 2) hj1_le
    have hwm_sum : (wSeq m : ℤ) = d1 + d2 := by
      rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
      · rw [hd1_eq, hd2_eq, show (2 * k + 1) / 2 = k by omega,
          show (2 * k + 2) / 2 = k + 1 by omega, wSeq_two_mul]
        push_cast; ring
      · rw [hd1_eq, hd2_eq, show (2 * k + 1 + 1) / 2 = k + 1 by omega,
          show (2 * k + 1 + 2) / 2 = k + 1 by omega, wSeq_two_mul_add_one]
        push_cast; ring
    have hwm1_sum : (wSeq (m + 1) : ℤ) = 2 * d1 + d2 := by dsimp [d1]; omega
    have hre_dvd : (2 : ℤ) ^ j ∣ r.re := two_pow_twoVal_dvd_re r
    have him_dvd : (2 : ℤ) ^ j ∣ r.im := two_pow_twoVal_dvd_im r
    have hd1_dvd : (2 : ℤ) ^ j ∣ d1 := by
      rw [hd1_eq]; exact pow_dvd_pow (2 : ℤ) (by omega : j ≤ (m + 1) / 2)
    have hd2_dvd : (2 : ℤ) ^ j ∣ d2 := by
      rw [hd2_eq]; exact pow_dvd_pow (2 : ℤ) (by omega : j ≤ (m + 2) / 2)
    rcases hfail with hlinf_gt | hl1_gt
    · have hs_ge : (wSeq (m - 2 * j) : ℤ) - 1 ≤ linfNorm s := by omega
      have hr_ge : d1 + d2 - (2 : ℤ) ^ j ≤ r.re := by
        have hm := mul_le_mul_of_nonneg_left hs_ge hp_nn
        rw [← hlinf_r, hlinf_eq, mul_sub, mul_one, ← hsc1, hwm_sum] at hm
        exact hm
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      by_cases hsub : d2 ≤ r.re - r.im
      · exact Or.inl hsub
      · right
        have hdvd_diff : (2 : ℤ) ^ j ∣ d2 - (r.re - r.im) :=
          dvd_sub hd2_dvd (dvd_sub hre_dvd him_dvd)
        have hpos_diff : 0 < d2 - (r.re - r.im) := by omega
        have hle_diff : (2 : ℤ) ^ j ≤ d2 - (r.re - r.im) := Int.le_of_dvd hpos_diff hdvd_diff
        omega
    · have hs_ge : (wSeq (m - 2 * j + 1) : ℤ) - 2 ≤ l1Norm s := by omega
      have hsum_ge : 2 * d1 + d2 - 2 * (2 : ℤ) ^ j ≤ r.re + r.im := by
        have hm := mul_le_mul_of_nonneg_left hs_ge hp_nn
        rw [← hl1_r, hl1_eq, mul_sub, ← hsc2, hwm1_sum] at hm
        linarith
      refine ⟨⟨by omega, by omega⟩, ?_⟩
      by_cases him_ge : d1 ≤ r.im
      · exact Or.inr him_ge
      · left
        have hdvd_im : (2 : ℤ) ^ j ∣ d1 - r.im := dvd_sub hd1_dvd him_dvd
        have hpos_im : 0 < d1 - r.im := by omega
        have hle_im : (2 : ℤ) ^ j ≤ d1 - r.im := Int.le_of_dvd hpos_im hdvd_im
        omega

private lemma align_shift_mem_doilySet_of_bounds {m : ℕ} (hm : 1 ≤ m)
    {r b : GaussianInt} (hr_oct : r ∈ octagonalBound m) (hr_nmem : r ∉ baseOnePlusISet m)
    (hr_div2 : (2 : GaussianInt) ∣ r) (hr_ord : 0 ≤ r.im ∧ r.im ≤ r.re)
    (hb_doily : b ∈ doilySet (m + 1)) (hb_ord : |b.im| ≤ b.re) :
    r - b ∈ doilySet m ∨ r - ⟨0, 1⟩ * b ∈ doilySet m := by
  obtain ⟨⟨hre_ge, hl1_ge⟩, hdisj⟩ :=
    aligned_octagonalBound_not_mem_bounds hm hr_oct hr_nmem hr_ord
  have hr_oct' := (mem_octagonalBound_iff m r).mp hr_oct
  have hre_abs : |r.re| = r.re := abs_of_nonneg (by omega)
  have him_abs : |r.im| = r.im := abs_of_nonneg hr_ord.1
  have hr_re_le : r.re ≤ (wSeq m : ℤ) - 2 := by
    have := hr_oct'.1; rw [linfNorm_def, hre_abs, him_abs] at this; omega
  have hr_sum_le : r.re + r.im ≤ (wSeq (m + 1) : ℤ) - 3 := by
    have := hr_oct'.2; rw [l1Norm_def, hre_abs, him_abs] at this; exact this
  have hbm := (mem_doilySet_iff (m + 1) b).mp hb_doily
  have hbo := (mem_octagonalBound_iff (m + 1) b).mp hbm.2
  have hbx_nn : 0 ≤ b.re := le_trans (abs_nonneg b.im) hb_ord
  have hbx_abs : |b.re| = b.re := abs_of_nonneg hbx_nn
  have hbx_le : b.re ≤ (wSeq (m + 1) : ℤ) - 2 := by
    have := hbo.1; rw [linfNorm_def, hbx_abs] at this; omega
  have hbx_sum_le : b.re + |b.im| ≤ (wSeq (m + 2) : ℤ) - 3 := by
    have := hbo.2; rw [l1Norm_def, hbx_abs] at this; exact this
  have hb_ne0 : b ≠ 0 := ne_zero_of_mem_doilySet hb_doily
  have hbx_pos : 1 ≤ b.re := by
    by_contra hle
    have h0 : b.re = 0 := by omega
    have hi0 : b.im = 0 := by rw [h0] at hb_ord; exact abs_nonpos_iff.mp hb_ord
    exact hb_ne0 (by ext <;> simp [h0, hi0])
  have hw_double : (wSeq (m + 2) : ℤ) = 2 * (wSeq m : ℤ) := by
    exact_mod_cast wSeq_add_two m
  have hby_abs_le : |b.im| ≤ (wSeq m : ℤ) - 2 := by omega
  have hr_even_sum : Even (r.re + r.im) := by
    rw [← one_add_i_dvd_iff_even_add]
    exact dvd_trans ⟨⟨1, -1⟩, by decide⟩ hr_div2
  have hb_odd_sum : ¬ (2 : ℤ) ∣ (b.re + b.im) := ((mem_doilySet_def (m + 1) b).mp hb_doily).1
  have h_ndvd_1 : ¬ (⟨1, 1⟩ : GaussianInt) ∣ (r - b) := by
    rw [one_add_i_dvd_iff_even_add]
    intro hev
    apply hb_odd_sum
    have : b.re + b.im = (r.re + r.im) - ((r - b).re + (r - b).im) := by simp; ring
    rw [this, ← even_iff_two_dvd]
    exact hr_even_sum.sub hev
  have h_ndvd_i : ¬ (⟨1, 1⟩ : GaussianInt) ∣ (r - ⟨0, 1⟩ * b) := by
    rw [one_add_i_dvd_iff_even_add]
    intro hev
    apply hb_odd_sum
    have hre_ib : (⟨0, 1⟩ * b : GaussianInt).re = -b.im := by simp
    have him_ib : (⟨0, 1⟩ * b : GaussianInt).im = b.re := by simp
    have : b.re + b.im = (r.re + r.im) - ((r - ⟨0, 1⟩ * b).re + (r - ⟨0, 1⟩ * b).im) +
        2 * b.im := by
      simp [hre_ib, him_ib]; ring
    rw [this, ← even_iff_two_dvd]
    exact (hr_even_sum.sub hev).add ⟨b.im, by ring⟩
  have hwm1_even : Even (wSeq (m + 1) : ℤ) := by
    exact_mod_cast even_wSeq (by omega : 1 ≤ m + 1)
  -- Step: split on sign of `b.im`; if `b.im < 0`, either `r - b` or `r - i * b` lands in `D_m`.
  by_cases hby_nn : 0 ≤ b.im
  · left
    have hby_abs : |b.im| = b.im := abs_of_nonneg hby_nn
    rw [hby_abs] at hb_ord hbx_sum_le hby_abs_le
    rw [mem_doilySet_iff, mem_octagonalBound_iff, linfNorm_def, l1Norm_def, max_le_iff]
    refine ⟨h_ndvd_1, ⟨?_, ?_⟩, ?_⟩ <;> simp only [re_sub, im_sub]
    · rw [abs_le]; constructor <;> omega
    · rw [abs_le]; constructor <;> omega
    · by_cases hrx : b.re ≤ r.re <;> by_cases hry : b.im ≤ r.im
      · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
      · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)]; omega
      · rw [abs_of_neg (by omega), abs_of_nonneg (by omega)]
        by_cases hbm0 : b.im = 0
        · have hb_re_le : b.re ≤ (wSeq (m + 1) : ℤ) - 3 := by
            rcases hwm1_even with ⟨t, ht⟩
            have hne : b.re ≠ (wSeq (m + 1) : ℤ) - 2 := by
              intro heq
              apply hb_odd_sum
              rw [hbm0, add_zero, heq, ht]
              exact ⟨t - 1, by ring⟩
            omega
          omega
        · omega
      · rw [abs_of_neg (by omega), abs_of_neg (by omega)]; omega
  · have hby_neg : b.im < 0 := lt_of_not_ge hby_nn
    set y : ℤ := -b.im
    have hy_pos : 1 ≤ y := by omega
    have hy_eq : |b.im| = y := abs_of_neg hby_neg
    rw [hy_eq] at hb_ord hbx_sum_le hby_abs_le
    by_cases hc1 : r.im + y ≤ (wSeq m : ℤ) - 2 ∧
        |r.re - b.re| + (r.im + y) ≤ (wSeq (m + 1) : ℤ) - 3
    · left
      rw [mem_doilySet_iff, mem_octagonalBound_iff, linfNorm_def, l1Norm_def, max_le_iff]
      have hre_sub : |r.re - b.re| ≤ (wSeq m : ℤ) - 2 := by
        rw [abs_le]; constructor <;> omega
      have him_sub : |r.im - b.im| = r.im + y := by
        rw [show r.im - b.im = r.im + y by ring, abs_of_nonneg (by omega)]
      refine ⟨h_ndvd_1, ⟨hre_sub, ?_⟩, ?_⟩ <;> simp only [re_sub, im_sub, him_sub]
      · exact hc1.1
      · exact hc1.2
    · right
      have hfail : ¬ (r.im + y ≤ (wSeq m : ℤ) - 2) ∨
          (wSeq (m + 1) : ℤ) - 3 < |r.re - b.re| + (r.im + y) := by
        by_contra hboth
        exact hc1 ⟨by omega, by omega⟩
      have hfail_case : (wSeq m : ℤ) - 1 ≤ r.im + y ∨
          (r.re < b.re ∧ (wSeq (m + 1) : ℤ) - 2 ≤ (b.re - r.re) + (r.im + y)) := by
        rcases hfail with h1 | h2
        · exact Or.inl (by omega)
        · right
          by_cases hge : b.re ≤ r.re
          · rw [abs_of_nonneg (by omega)] at h2
            exfalso; omega
          · rw [abs_of_neg (by omega)] at h2
            exact ⟨by omega, by omega⟩
      have hr_even_diff : Even (r.re - r.im) := by
        have : r.re - r.im = r.re + r.im - 2 * r.im := by ring
        rw [this]; exact hr_even_sum.sub ⟨r.im, by ring⟩
      have hb_odd_diff : Odd (b.re + y) := by
        rw [← Int.not_even_iff_odd, even_iff_two_dvd]
        intro hd
        apply hb_odd_sum
        have : b.re + b.im = b.re + y - 2 * y := by omega
        rw [this]
        exact dvd_sub hd ⟨y, by ring⟩
      have hwm1_even : Even (wSeq (m + 1) : ℤ) := by
        exact_mod_cast even_wSeq (by omega : 1 ≤ m + 1)
      have hre_ib : (⟨0, 1⟩ * b : GaussianInt).re = y := by simp [y]
      have him_ib : (⟨0, 1⟩ * b : GaussianInt).im = b.re := by simp
      rw [mem_doilySet_iff, mem_octagonalBound_iff, linfNorm_def, l1Norm_def, max_le_iff]
      refine ⟨h_ndvd_i, ⟨?_, ?_⟩, ?_⟩ <;> simp only [re_sub, im_sub, hre_ib, him_ib]
      · rw [abs_le]; constructor <;> omega
      · rcases hfail_case with hF1 | ⟨hlt, hF2⟩
        · rw [abs_le]; constructor <;> omega
        · have him_ge : (wSeq (m + 1) : ℤ) - wSeq m ≤ r.im := by
            rcases hdisj with h1 | h2
            · exfalso; omega
            · exact h2
          rw [abs_le]; constructor <;> omega
      · rcases hfail_case with hF1 | ⟨hlt, hF2⟩
        · by_cases h1 : y ≤ r.re <;> by_cases h2 : b.re ≤ r.im
          · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
          · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)]; omega
          · rw [abs_of_neg (by omega), abs_of_nonneg (by omega)]; omega
          · rw [abs_of_neg (by omega), abs_of_neg (by omega)]; omega
        · have hodd_val : Odd ((b.re - r.re) + (r.im + y)) := by
            have : (b.re - r.re) + (r.im + y) = (b.re + y) - (r.re - r.im) := by ring
            rw [this]
            exact hb_odd_diff.sub_even hr_even_diff
          have hF2_strict : (wSeq (m + 1) : ℤ) - 1 ≤ (b.re - r.re) + (r.im + y) := by
            rcases hwm1_even with ⟨t, ht⟩
            have hne : (b.re - r.re) + (r.im + y) ≠ (wSeq (m + 1) : ℤ) - 2 := by
              intro heq
              have hev : Even ((b.re - r.re) + (r.im + y)) := by
                rw [heq]; refine ⟨t - 1, by omega⟩
              exact (Int.not_even_iff_odd.mpr hodd_val) hev
            omega
          by_cases h1 : y ≤ r.re <;> by_cases h2 : b.re ≤ r.im
          · rw [abs_of_nonneg (by omega), abs_of_nonneg (by omega)]; omega
          · rw [abs_of_nonneg (by omega), abs_of_neg (by omega)]; omega
          · rw [abs_of_neg (by omega), abs_of_nonneg (by omega)]; omega
          · rw [abs_of_neg (by omega), abs_of_neg (by omega)]; omega

private lemma doilySet_rem_step {n : ℕ} (hn : 1 ≤ n) {b : GaussianInt} (hb : b ∈ doilySet n)
    (a : GaussianInt) :
    ∃ q : GaussianInt, ∃ r ∈ baseOnePlusISet (n - 1), a = q * b + r := by
  have hbm := (mem_doilySet_iff n b).mp hb
  have hb0 : b ≠ 0 := ne_zero_of_mem_doilySet hb
  have hr_oct : gaussRem a b ∈ octagonalBound (n - 1) := by
    have hlt1 := two_mul_linfNorm_gaussRem_lt_l1Norm_of_not_one_add_i_dvd a hb0 hbm.1
    have hlt2 := l1Norm_gaussRem_lt_linfNorm_of_not_one_add_i_dvd a hb0 hbm.1
    have hb_oct := (mem_octagonalBound_iff n b).mp hbm.2
    have hwn1 : wSeq (n + 1) = 2 * wSeq (n - 1) := by
      rw [show n + 1 = n - 1 + 2 by omega, wSeq_add_two]
    rw [mem_octagonalBound_iff, Nat.sub_add_cancel hn]
    omega
  by_cases hr_mem : gaussRem a b ∈ baseOnePlusISet (n - 1)
  · exact ⟨gaussQuot a b, gaussRem a b, hr_mem, (gaussQuot_mul_add_gaussRem a b).symm⟩
  · have hm2 : 2 ≤ n := by
      by_contra hlt
      have hn1 : n = 1 := by omega
      subst hn1
      simp only [Nat.sub_self] at hr_oct hr_mem
      have hr0 : gaussRem a b ≠ 0 := fun h ↦ hr_mem (h ▸ zero_mem_baseOnePlusISet 0)
      by_cases h11 : (⟨1, 1⟩ : GaussianInt) ∣ gaussRem a b
      · have hlinf := (mem_octagonalBound_iff 0 _).mp hr_oct |>.1
        rw [wSeq_zero] at hlinf
        have hre_abs : |(gaussRem a b).re| ≤ 1 := (abs_re_le_linfNorm _).trans (by omega)
        have him_abs : |(gaussRem a b).im| ≤ 1 := (abs_im_le_linfNorm _).trans (by omega)
        have hl1 := (mem_octagonalBound_iff 0 _).mp hr_oct |>.2
        rw [zero_add, wSeq_one] at hl1
        have hsum_abs : |(gaussRem a b).re| + |(gaussRem a b).im| ≤ 1 := by
          simpa [l1Norm_def] using hl1
        have h11_even := (one_add_i_dvd_iff_even_add (gaussRem a b)).mp h11
        have hre0 : (gaussRem a b).re = 0 := by
          have h1 : (gaussRem a b).re = 0 ∨ (gaussRem a b).re = 1 ∨ (gaussRem a b).re = -1 := by
            rw [abs_le] at hre_abs; omega
          have h2 : (gaussRem a b).im = 0 ∨ (gaussRem a b).im = 1 ∨ (gaussRem a b).im = -1 := by
            rw [abs_le] at him_abs; omega
          rcases h1 with hr | hr | hr <;> rcases h2 with hi | hi | hi
          · exact hr
          · rw [hr, hi] at h11_even; exfalso; revert h11_even; decide
          · rw [hr, hi] at h11_even; exfalso; revert h11_even; decide
          · rw [hr, hi] at h11_even; exfalso; revert h11_even; decide
          · rw [hr, hi] at hsum_abs; norm_num at hsum_abs
          · rw [hr, hi] at hsum_abs; norm_num at hsum_abs
          · rw [hr, hi] at h11_even; exfalso; revert h11_even; decide
          · rw [hr, hi] at hsum_abs; norm_num at hsum_abs
          · rw [hr, hi] at hsum_abs; norm_num at hsum_abs
        have him0 : (gaussRem a b).im = 0 := by
          rw [hre0, zero_add] at h11_even
          rw [hre0, abs_zero, zero_add, abs_le] at hsum_abs
          have : (gaussRem a b).im = 0 ∨ (gaussRem a b).im = 1 ∨ (gaussRem a b).im = -1 := by
            omega
          rcases this with hi | hi | hi
          · exact hi
          · rw [hi] at h11_even; exfalso; revert h11_even; decide
          · rw [hi] at h11_even; exfalso; revert h11_even; decide
        exact hr0 (by ext <;> simp [hre0, him0])
      · have hd0 : gaussRem a b ∈ doilySet 0 := (mem_doilySet_iff 0 _).mpr ⟨h11, hr_oct⟩
        have hb0_mem : gaussRem a b ∈ baseOnePlusISet 0 := by
          rw [doilySet_zero_eq] at hd0
          rw [mem_baseOnePlusISet_zero_iff, mem_baseDigits_iff]
          rcases hd0 with h | h | h | h <;> rw [h]
          · exact Or.inr isUnit_one
          · exact Or.inr isUnit_one.neg
          · exact Or.inr (isUnit_iff_eq.mpr (by decide))
          · exact Or.inr (isUnit_iff_eq.mpr (by decide))
        exact hr_mem hb0_mem
    -- Step: establish `2 ∣ r0` (else `r0 ∈ B_{n-1}`), align `r0` and `b`, and shift into `D_{n-1}`.
    have hdiv2 : (2 : GaussianInt) ∣ gaussRem a b := by
      by_contra hn2
      rcases mem_doilySet_or_one_add_i_mul_of_mem_octagonalBound (by omega : 1 ≤ n - 1) hr_oct hn2
          with hD | ⟨d, hd, h_eq⟩
      · apply hr_mem
        exact ((baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet (n - 1)).symm.subset
          (Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), _, hD, by simp⟩)).1
      · apply hr_mem
        exact ((baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet (n - 1)).symm.subset
          (Set.mem_iUnion₂.mpr ⟨1, Finset.mem_range.mpr (by omega), d,
            by rwa [show n - 1 - 1 = n - 2 by omega], by simpa using h_eq.symm⟩)).1
    set r0 := gaussRem a b
    let u := r0.alignUnit
    have hu : IsUnit u := r0.isUnit_alignUnit
    let r1 : GaussianInt := if 0 ≤ (u * r0).im then u * r0 else star (u * r0)
    let b1 : GaussianInt := if 0 ≤ (u * r0).im then u * b else star (u * b)
    have hr1_oct : r1 ∈ octagonalBound (n - 1) := by
      dsimp only [r1]; split_ifs
      · exact (unit_mul_mem_octagonalBound_iff hu _ _).mpr hr_oct
      · exact (star_mem_octagonalBound_iff _ _).mpr
          ((unit_mul_mem_octagonalBound_iff hu _ _).mpr hr_oct)
    have hr1_nmem : r1 ∉ baseOnePlusISet (n - 1) := by
      intro hm'
      apply hr_mem
      dsimp only [r1] at hm'; split_ifs at hm'
      · exact (unit_mul_mem_baseOnePlusISet_iff hu _ _).mp hm'
      · rw [star_mem_baseOnePlusISet_iff] at hm'
        exact (unit_mul_mem_baseOnePlusISet_iff hu _ _).mp hm'
    have hr1_div2 : (2 : GaussianInt) ∣ r1 := by
      dsimp only [r1]; split_ifs
      · exact dvd_mul_of_dvd_right hdiv2 u
      · have h2d := dvd_mul_of_dvd_right hdiv2 u
        rcases h2d with ⟨w, hw⟩
        refine ⟨star w, ?_⟩
        rw [hw, star_mul, show star (2 : GaussianInt) = 2 by decide, mul_comm (2 : GaussianInt)]
    have hr1_ord : 0 ≤ r1.im ∧ r1.im ≤ r1.re := by
      have hre1 : (u * r0).re = r0.linfNorm := re_alignUnit_mul r0
      have him1 : |(u * r0).im| = r0.minAbsCoord := abs_im_alignUnit_mul r0
      have hle := minAbsCoord_le_linfNorm r0
      dsimp only [r1]; split_ifs with hpos
      · refine ⟨hpos, ?_⟩
        rw [hre1, ← abs_of_nonneg hpos, him1]
        exact hle
      · rw [Zsqrtd.re_star, Zsqrtd.im_star, hre1]
        have hneg : 0 ≤ -(u * r0).im := by omega
        refine ⟨hneg, ?_⟩
        rw [← abs_of_nonneg hneg, abs_neg, him1]
        exact hle
    have hb1_doily : b1 ∈ doilySet n := by
      dsimp only [b1]; split_ifs
      · exact (unit_mul_mem_doilySet_iff hu _ _).mpr hb
      · exact (star_mem_doilySet_iff _ _).mpr ((unit_mul_mem_doilySet_iff hu _ _).mpr hb)
    let v := b1.alignUnit
    have hv : IsUnit v := b1.isUnit_alignUnit
    have hb2_doily : v * b1 ∈ doilySet n := (unit_mul_mem_doilySet_iff hv _ _).mpr hb1_doily
    have hb2_ord : |(v * b1).im| ≤ (v * b1).re := by
      rw [re_alignUnit_mul, abs_im_alignUnit_mul]
      exact minAbsCoord_le_linfNorm b1
    have hshift := align_shift_mem_doilySet_of_bounds (by omega : 1 ≤ n - 1)
      hr1_oct hr1_nmem hr1_div2 hr1_ord
      (by simpa [Nat.sub_add_cancel hn] using hb2_doily) hb2_ord
    have hdoily_sub : ∀ w : GaussianInt, r1 - w * b1 ∈ doilySet (n - 1) →
        ∃ q : GaussianInt, ∃ r ∈ baseOnePlusISet (n - 1), a = q * b + r := by
      intro w hdw
      have hm_sub : r1 - w * b1 ∈ baseOnePlusISet (n - 1) :=
        ((baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet (n - 1)).symm.subset
          (Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), _, hdw, by simp⟩)).1
      rcases hu with ⟨u0, hu0⟩
      have hconj_back : ∃ q' : GaussianInt, r0 - q' * b ∈ baseOnePlusISet (n - 1) := by
        dsimp only [r1, b1] at hm_sub
        split_ifs at hm_sub
        · refine ⟨(↑u0⁻¹ : GaussianInt) * w * (u0 : GaussianInt), ?_⟩
          have heq : (↑u0⁻¹ : GaussianInt) * (u * r0 - w * (u * b)) =
              r0 - ((↑u0⁻¹ : GaussianInt) * w * (u0 : GaussianInt)) * b := by
            rw [← hu0]; simp only [mul_sub, ← mul_assoc, Units.inv_mul, one_mul]
          rw [← heq]
          exact (unit_mul_mem_baseOnePlusISet_iff (Units.isUnit u0⁻¹) _ _).mpr hm_sub
        · have hsm := (star_mem_baseOnePlusISet_iff (n - 1) _).mpr hm_sub
          have heq_st : star (star (u * r0) - w * star (u * b)) =
              u * r0 - star w * (u * b) := by
            simp only [star_sub, star_mul, star_star]; ring
          rw [heq_st] at hsm
          refine ⟨(↑u0⁻¹ : GaussianInt) * star w * (u0 : GaussianInt), ?_⟩
          have heq : (↑u0⁻¹ : GaussianInt) * (u * r0 - star w * (u * b)) =
              r0 - ((↑u0⁻¹ : GaussianInt) * star w * (u0 : GaussianInt)) * b := by
            rw [← hu0]; simp only [mul_sub, ← mul_assoc, Units.inv_mul, one_mul]
          rw [← heq]
          exact (unit_mul_mem_baseOnePlusISet_iff (Units.isUnit u0⁻¹) _ _).mpr hsm
      rcases hconj_back with ⟨q', hq'⟩
      refine ⟨gaussQuot a b + q', r0 - q' * b, hq', ?_⟩
      have hrem : r0 = a - gaussQuot a b * b := rfl
      rw [hrem]
      ring
    rcases hshift with h1 | h2
    · exact hdoily_sub v h1
    · rw [← mul_assoc] at h2
      exact hdoily_sub ((⟨0, 1⟩ : GaussianInt) * v) h2

private lemma baseOnePlusISet_rem_step (n : ℕ) {b : GaussianInt}
    (hb : b ∈ baseOnePlusISet n) (hb0 : b ≠ 0) (a : GaussianInt) :
    ∃ q : GaussianInt, ∃ r ∈ baseOnePlusISet (n - 1), a = q * b + r := by
  induction n generalizing a b with
  | zero =>
    rw [mem_baseOnePlusISet_zero_iff, mem_baseDigits_iff] at hb
    rcases hb with rfl | ⟨u, rfl⟩
    · exact absurd rfl hb0
    · exact ⟨a * (↑u⁻¹ : GaussianInt), 0, zero_mem_baseOnePlusISet 0, by simp [mul_assoc]⟩
  | succ m ih =>
    have hb_u := (baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet (m + 1)).subset ⟨hb, hb0⟩
    rw [Set.mem_iUnion₂] at hb_u
    rcases hb_u with ⟨j, hj, d, hd, rfl⟩
    rcases j with _ | j
    · simp only [pow_zero, one_mul, Nat.sub_zero] at hd ⊢
      exact doilySet_rem_step (by omega) hd a
    · simp only [Finset.mem_range] at hj
      have hj_le : j ≤ m := by omega
      have hsplit : ∃ v₀ ∈ baseDigits, ∃ a' : GaussianInt, a = v₀ + ⟨1, 1⟩ * a' := by
        by_cases hev : Even (a.re + a.im)
        · obtain ⟨a', ha'⟩ := (one_add_i_dvd_iff_even_add a).mpr hev
          exact ⟨0, by simp, a', by rw [ha', zero_add]⟩
        · have hev1 : Even ((a - 1).re + (a - 1).im) := by
            simp only [re_sub, im_sub, re_one, im_one]
            rw [Int.not_even_iff_odd] at hev
            rcases hev with ⟨t, ht⟩
            exact ⟨t, by omega⟩
          obtain ⟨a', ha'⟩ := (one_add_i_dvd_iff_even_add (a - 1)).mpr hev1
          exact ⟨1, by simp, a', by rw [← ha']; ring⟩
      rcases hsplit with ⟨v₀, hv₀, a', ha_eq⟩
      rcases m with _ | k
      · have hj0 : j = 0 := by omega
        subst hj0
        simp only [Nat.zero_add, Nat.sub_self, doilySet_zero_eq, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hd
        have hd_unit : IsUnit d := by
          rcases hd with rfl | rfl | rfl | rfl
          · exact isUnit_one
          · exact isUnit_one.neg
          · exact isUnit_iff_exists_inv.mpr ⟨⟨0, -1⟩, by ext <;> simp⟩
          · exact isUnit_iff_exists_inv.mpr ⟨⟨0, 1⟩, by ext <;> simp⟩
        rcases hd_unit with ⟨u, hu⟩
        refine ⟨a' * (↑u⁻¹ : GaussianInt), v₀, ?_, ?_⟩
        · simpa [mem_baseOnePlusISet_zero_iff] using hv₀
        · calc a = v₀ + ⟨1, 1⟩ * a' := ha_eq
            _ = a' * ((↑u⁻¹ : GaussianInt) * (u : GaussianInt)) * ⟨1, 1⟩ + v₀ := by
                rw [Units.inv_mul, mul_one]; ring
            _ = a' * (↑u⁻¹ : GaussianInt) * ((⟨1, 1⟩ : GaussianInt) ^ 1 * d) + v₀ := by
                rw [← hu, pow_one]; ring
      · have h_inner_mem : (⟨1, 1⟩ : GaussianInt) ^ j * d ∈ baseOnePlusISet (k + 1) := by
          exact ((baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet (k + 1)).symm.subset
            (Set.mem_iUnion₂.mpr ⟨j, Finset.mem_range.mpr (by omega), d,
              by rwa [show k + 1 - j = k + 1 + 1 - (j + 1) by omega], rfl⟩)).1
        have h_inner_ne : (⟨1, 1⟩ : GaussianInt) ^ j * d ≠ 0 :=
          mul_ne_zero (pow_ne_zero j (by decide)) (ne_zero_of_mem_doilySet hd)
        obtain ⟨q, r', hr', ha'_eq⟩ := ih h_inner_mem h_inner_ne a'
        refine ⟨q, v₀ + ⟨1, 1⟩ * r', ?_, ?_⟩
        · exact mem_baseOnePlusISet_succ_of_add_mul_one_add_i hv₀ hr'
        · calc a = v₀ + ⟨1, 1⟩ * a' := ha_eq
            _ = v₀ + ⟨1, 1⟩ * (q * ((⟨1, 1⟩ : GaussianInt) ^ j * d) + r') := by rw [ha'_eq]
            _ = q * ((⟨1, 1⟩ : GaussianInt) ^ (j + 1) * d) + (v₀ + ⟨1, 1⟩ * r') := by
                rw [pow_succ']; ring

/-- Every element of `GaussianInt.baseOnePlusISet n` belongs to
`EuclideanDomain.motzkinSet GaussianInt (n + 1)`. -/
theorem baseOnePlusISet_subset_motzkinSet_succ (n : ℕ) :
    baseOnePlusISet n ⊆ motzkinSet GaussianInt (n + 1) := by
  induction n with
  | zero =>
    intro b hb
    rw [mem_motzkinSet_one_iff]
    simpa [mem_baseOnePlusISet_zero_iff, mem_baseDigits_iff] using hb
  | succ m ih =>
    intro b hb
    rw [mem_motzkinSet_succ_iff]
    rcases eq_or_ne b 0 with rfl | hb0
    · exact Or.inl rfl
    · refine Or.inr fun a ↦ ?_
      obtain ⟨q, r, hr, hqr⟩ := baseOnePlusISet_rem_step (m + 1) hb hb0 a
      exact ⟨q, r, ih hr, hqr⟩

/-! ### Lower inclusion: `motzkinSet GaussianInt (n + 1) ⊆ baseOnePlusISet n` -/

private lemma two_mul_wSeq_le_three_mul_pred {m : ℕ} (hm : 1 ≤ m) :
    2 * wSeq m ≤ 3 * wSeq (m - 1) := by
  rcases Nat.even_or_odd' m with ⟨k, rfl | rfl⟩
  · rcases Nat.exists_eq_add_of_le' (by omega : 1 ≤ k) with ⟨r, rfl⟩
    rw [show 2 * (r + 1) - 1 = 2 * r + 1 by omega, wSeq_two_mul, wSeq_two_mul_add_one]
    ring_nf; omega
  · rw [show 2 * k + 1 - 1 = 2 * k by omega, wSeq_two_mul_add_one, wSeq_two_mul]
    have h1 : 2 ^ (k + 2) = 4 * 2 ^ k := by ring
    omega

private lemma norm_lt_five_mul_pred_sq_of_mem_octagonalBound {m : ℕ} (hm : 1 ≤ m)
    {d : GaussianInt} (hd : d ∈ octagonalBound m) :
    d.norm < 5 * ((wSeq (m - 1) : ℤ) - 1) ^ 2 := by
  have h1 := norm_le_of_mem_octagonalBound hd
  have h2 : (2 * (wSeq m : ℤ)) ≤ 3 * (wSeq (m - 1) : ℤ) := by
    exact_mod_cast two_mul_wSeq_le_three_mul_pred hm
  have hw_ge : (3 : ℤ) ≤ wSeq (m - 1) := by exact_mod_cast three_le_wSeq (m - 1)
  have hsq : (2 * ((wSeq m : ℤ) - 2)) ^ 2 ≤ (3 * (wSeq (m - 1) : ℤ) - 4) ^ 2 := by
    nlinarith
  nlinarith

private lemma two_mul_norm_lt_five_mul_sq_of_mem_octagonalBound {m : ℕ} (hm : 1 ≤ m)
    {d : GaussianInt} (hd : d ∈ octagonalBound m) :
    2 * d.norm < 5 * ((wSeq m : ℤ) - 2) ^ 2 := by
  have h1 := norm_le_of_mem_octagonalBound hd
  have hw_m_ge : (4 : ℤ) ≤ wSeq m := by exact_mod_cast four_le_wSeq hm
  nlinarith

private lemma five_le_norm_of_not_one_add_i_dvd_of_not_isUnit {q : GaussianInt}
    (hq : ¬ IsUnit q) (hndvd : ¬ (⟨1, 1⟩ : GaussianInt) ∣ q) : 5 ≤ q.norm := by
  have hodd := (not_one_add_i_dvd_iff_odd_norm q).mp hndvd
  have hnonneg : 0 ≤ q.norm := norm_nonneg q
  have hne1 : q.norm ≠ 1 := fun h ↦ hq ((Zsqrtd.norm_eq_one_iff' (by decide) q).mp h)
  have hne3 : q.norm ≠ 3 := by
    intro h3
    rw [norm_eq_sq_add_sq] at h3
    have hqre : |q.re| ≤ 1 := by
      by_contra h
      have : 2 ≤ |q.re| := by omega
      have hsq : 4 ≤ q.re ^ 2 := by nlinarith [sq_abs q.re]
      nlinarith [sq_nonneg q.im]
    have hqim : |q.im| ≤ 1 := by
      by_contra h
      have : 2 ≤ |q.im| := by omega
      have hsq : 4 ≤ q.im ^ 2 := by nlinarith [sq_abs q.im]
      nlinarith [sq_nonneg q.re]
    rw [abs_le] at hqre hqim
    have hxc : q.re = -1 ∨ q.re = 0 ∨ q.re = 1 := by omega
    have hyc : q.im = -1 ∨ q.im = 0 ∨ q.im = 1 := by omega
    rcases hxc with h | h | h <;> rcases hyc with h' | h' | h' <;> simp [h, h'] at h3
  rcases hodd with ⟨k, hk⟩
  omega

/-- **Divisor Descent Lemma**: for $n \ge 1$, if $q b \in B_n \setminus \{0\}$ and $q$ is not a
unit in $\mathbb{Z}[i]$, then $b \in B_{n-1}$. -/
theorem mem_baseOnePlusISet_pred_of_mul :
    ∀ {n : ℕ}, 1 ≤ n → ∀ {q b : GaussianInt},
      q * b ∈ baseOnePlusISet n → q * b ≠ 0 → ¬ IsUnit q → b ∈ baseOnePlusISet (n - 1)
  | n, hn, q, b, hmem, hne, hnu => by
    -- Step: descend by `(1 + i)` if `(1 + i) ∣ q`, else bound norms via `D_{n-j}`.
    by_cases hpi : (⟨1, 1⟩ : GaussianInt) ∣ q
    · rcases hpi with ⟨q', rfl⟩
      have hmem' : (⟨1, 1⟩ : GaussianInt) * (q' * b) ∈ baseOnePlusISet (n - 1 + 1) := by
        rw [Nat.sub_add_cancel hn]; convert hmem using 1; ring
      have hsub := div_one_add_i_mem_baseOnePlusISet hmem'
      by_cases hqu : IsUnit q'
      · exact (unit_mul_mem_baseOnePlusISet_iff hqu _ _).mp hsub
      · have hn2 : 2 ≤ n := by
          by_contra hlt
          have hn1 : n = 1 := by omega
          subst hn1
          simp only [Nat.sub_self, mem_baseOnePlusISet_zero_iff, mem_baseDigits_iff] at hsub
          have hqb0 : q' * b ≠ 0 := fun h ↦ hne (by rw [mul_assoc, h, mul_zero])
          rcases hsub with h0 | hu
          · exact hqb0 h0
          · exact hqu (isUnit_of_mul_isUnit_left hu)
        have hqb_ne : q' * b ≠ 0 := fun h ↦ hne (by rw [mul_assoc, h, mul_zero])
        have hpred := mem_baseOnePlusISet_pred_of_mul (by omega : 1 ≤ n - 1) hsub hqb_ne hqu
        exact baseOnePlusISet_mono (by omega) hpred
    · have hq5 : 5 ≤ q.norm := five_le_norm_of_not_one_add_i_dvd_of_not_isUnit hnu hpi
      have hU := (baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet n).subset ⟨hmem, hne⟩
      rw [Set.mem_iUnion₂] at hU
      rcases hU with ⟨j, hj, d, hd, heq⟩
      dsimp only at heq
      have hj_le : j ≤ n := by simp only [Finset.mem_range] at hj; omega
      have hq0 : q ≠ 0 := fun h ↦ hne (by simp [h])
      have hb0 : b ≠ 0 := fun h ↦ hne (by simp [h])
      have hd0 : d ≠ 0 := ne_zero_of_mem_doilySet hd
      have hq_val : q.onePlusIVal = 0 := (onePlusIVal_eq_zero_iff_not_one_add_i_dvd hq0).mpr hpi
      have hd_val : d.onePlusIVal = 0 :=
        (onePlusIVal_eq_zero_iff_not_one_add_i_dvd hd0).mpr ((mem_doilySet_iff _ _).mp hd).1
      have hval_b : b.onePlusIVal = j := by
        have h1 : (q * b).onePlusIVal = b.onePlusIVal := by
          rw [onePlusIVal_mul hq0 hb0, hq_val, zero_add]
        have hpow_ne : (⟨1, 1⟩ : GaussianInt) ^ j ≠ 0 := pow_ne_zero j (by decide)
        have h2 : onePlusIVal ((⟨1, 1⟩ : GaussianInt) ^ j * d) = j := by
          rw [onePlusIVal_mul hpow_ne hd0, onePlusIVal_one_add_i_pow j, hd_val, add_zero]
        rw [← heq] at h1
        exact h1.symm.trans h2
      obtain ⟨b0, hb0_eq⟩ := one_add_i_pow_onePlusIVal_dvd b
      rw [hval_b] at hb0_eq
      have hmul_eq : q * b0 = d := by
        apply mul_left_cancel₀ (pow_ne_zero j (by decide : (⟨1, 1⟩ : GaussianInt) ≠ 0))
        calc (⟨1, 1⟩ : GaussianInt) ^ j * (q * b0)
            = q * ((⟨1, 1⟩ : GaussianInt) ^ j * b0) := by ring
          _ = q * b := by rw [← hb0_eq]
          _ = (⟨1, 1⟩ : GaussianInt) ^ j * d := heq.symm
      have hj_lt : j < n := by
        by_contra hge
        have hjn : j = n := by omega
        subst hjn
        rw [Nat.sub_self, doilySet_zero_eq] at hd
        have hd_unit : IsUnit d := by
          rcases hd with rfl | rfl | rfl | rfl <;> simp [isUnit_iff_eq]
        rw [← hmul_eq] at hd_unit
        exact hnu (isUnit_of_mul_isUnit_left hd_unit)
      set m : ℕ := n - j
      have hm1 : 1 ≤ m := by omega
      have hd_oct : d ∈ octagonalBound m := ((mem_doilySet_iff m d).mp hd).2
      have hnorm_prod : d.norm = q.norm * b0.norm := by rw [← hmul_eq, Zsqrtd.norm_mul]
      have hb0_norm_pos : 0 ≤ b0.norm := norm_nonneg b0
      have h5b0 : 5 * b0.norm ≤ d.norm := by nlinarith
      have hb0_linf : linfNorm b0 ≤ (wSeq (m - 1) : ℤ) - 2 := by
        have hsq : (linfNorm b0) ^ 2 ≤ b0.norm := linfNorm_sq_le_norm b0
        have hbound := norm_lt_five_mul_pred_sq_of_mem_octagonalBound hm1 hd_oct
        have hsq_lt : (linfNorm b0) ^ 2 < ((wSeq (m - 1) : ℤ) - 1) ^ 2 := by nlinarith
        have hw1 : (0 : ℤ) ≤ (wSeq (m - 1) : ℤ) - 1 := by
          have := three_le_wSeq (m - 1); omega
        have hnonneg : 0 ≤ linfNorm b0 := linfNorm_nonneg b0
        have hlt : linfNorm b0 < (wSeq (m - 1) : ℤ) - 1 := by
          by_contra hge
          have : ((wSeq (m - 1) : ℤ) - 1) ^ 2 ≤ (linfNorm b0) ^ 2 := by nlinarith
          omega
        omega
      have hb0_l1 : l1Norm b0 ≤ (wSeq m : ℤ) - 3 := by
        have hsq : (l1Norm b0) ^ 2 ≤ 2 * b0.norm := l1Norm_sq_le_two_mul_norm b0
        have hbound := two_mul_norm_lt_five_mul_sq_of_mem_octagonalBound hm1 hd_oct
        have hsq_lt : (l1Norm b0) ^ 2 < ((wSeq m : ℤ) - 2) ^ 2 := by nlinarith
        have hnonneg : 0 ≤ l1Norm b0 := l1Norm_nonneg b0
        have hlt : l1Norm b0 < (wSeq m : ℤ) - 2 := by
          by_contra hge
          have hw2 : (0 : ℤ) ≤ (wSeq m : ℤ) - 2 := by
            have := four_le_wSeq hm1; omega
          have : ((wSeq m : ℤ) - 2) ^ 2 ≤ (l1Norm b0) ^ 2 := by nlinarith
          omega
        omega
      have hb0_ndvd : ¬ (⟨1, 1⟩ : GaussianInt) ∣ b0 := fun ⟨w, hw⟩ ↦
        ((mem_doilySet_iff m d).mp hd).1 ⟨q * w, by rw [← hmul_eq, hw]; ring⟩
      have hb0_doily : b0 ∈ doilySet (m - 1) := by
        rw [mem_doilySet_iff, mem_octagonalBound_iff, Nat.sub_add_cancel hm1]
        exact ⟨hb0_ndvd, hb0_linf, hb0_l1⟩
      have hb0_base : b0 ∈ baseOnePlusISet (m - 1) :=
        ((baseOnePlusISet_sdiff_zero_eq_biUnion_doilySet (m - 1)).symm.subset
          (Set.mem_iUnion₂.mpr ⟨0, Finset.mem_range.mpr (by omega), b0, hb0_doily, by simp⟩)).1
      have hres := one_add_i_pow_mul_mem_baseOnePlusISet (k := j) hb0_base
      rw [← hb0_eq, show m - 1 + j = n - 1 by omega] at hres
      exact hres
termination_by n => n

/-- Every element of `EuclideanDomain.motzkinSet GaussianInt (n + 1)` belongs to
`GaussianInt.baseOnePlusISet n`. -/
theorem motzkinSet_succ_subset_baseOnePlusISet (n : ℕ) :
    motzkinSet GaussianInt (n + 1) ⊆ baseOnePlusISet n := by
  induction n with
  | zero =>
    intro b hb
    rw [mem_motzkinSet_one_iff] at hb
    simpa [mem_baseOnePlusISet_zero_iff, mem_baseDigits_iff] using hb
  | succ k ih =>
    intro b hb
    rcases eq_or_ne b 0 with rfl | hb0
    · exact zero_mem_baseOnePlusISet (k + 1)
    · rw [mem_motzkinSet_succ_iff] at hb
      obtain ⟨q, r, hr_motz, hqr⟩ := hb.resolve_left hb0 ((⟨1, 1⟩ : GaussianInt) ^ (k + 1))
      have hr_base : r ∈ baseOnePlusISet k := ih hr_motz
      have hqb_mem : q * b ∈ baseOnePlusISet (k + 1) := by
        have hsub : q * b = (⟨1, 1⟩ : GaussianInt) ^ (k + 1) - r := by rw [hqr]; ring
        rw [hsub]
        exact one_add_i_pow_sub_mem_baseOnePlusISet (by omega) hr_base
      have hqb_ne : q * b ≠ 0 := by
        intro h0
        have heq : (⟨1, 1⟩ : GaussianInt) ^ (k + 1) = r := by
          rw [hqr, h0, zero_add]
        have hval_lt := onePlusIVal_le_of_mem_baseOnePlusISet hr_base
        have hval_pow : onePlusIVal ((⟨1, 1⟩ : GaussianInt) ^ (k + 1)) = k + 1 :=
          onePlusIVal_one_add_i_pow (k + 1)
        rw [← heq, hval_pow] at hval_lt
        omega
      by_cases hqu : IsUnit q
      · exact baseOnePlusISet_mono (by omega)
          ((unit_mul_mem_baseOnePlusISet_iff hqu _ _).mp hqb_mem)
      · have hb_in := mem_baseOnePlusISet_pred_of_mul (by omega : 1 ≤ k + 1) hqb_mem hqb_ne hqu
        exact baseOnePlusISet_mono (by omega) hb_in

/-! ### Exact identification of Motzkin's filtration and minimal Euclidean function -/

/-- **Lenstra's Filtration Theorem**: for every $n \in \mathbb{N}$,
`motzkinSet GaussianInt (n + 1) = baseOnePlusISet n`. -/
theorem motzkinSet_gaussianInt_eq_baseOnePlusISet (n : ℕ) :
    motzkinSet GaussianInt (n + 1) = baseOnePlusISet n :=
  Set.Subset.antisymm (motzkinSet_succ_subset_baseOnePlusISet n)
    (baseOnePlusISet_subset_motzkinSet_succ n)

/-- Exact sublevel characterization on $\mathbb{Z}[i]$:
$\phi_{\mathbb{Z}[i]}(z) \le n \iff z \in B_n$ for all $z \in \mathbb{Z}[i]$ and $n \in \mathbb{N}$.
-/
theorem minimalEuclideanFunction_gaussianInt_le_iff (z : GaussianInt) (n : ℕ) :
    minimalEuclideanFunction GaussianInt z ≤ n ↔ z ∈ baseOnePlusISet n := by
  rw [minimalEuclideanFunction_le_iff_mem_motzkinSet exists_isEuclideanFunction z n,
    motzkinSet_gaussianInt_eq_baseOnePlusISet n]

/-- **Lenstra's Minimal Euclidean Function Formula**: for every $z \in \mathbb{Z}[i]$,
$\phi_{\mathbb{Z}[i]}(z) = \inf \{n \in \mathbb{N} \mid z \in B_n\}$. -/
theorem minimalEuclideanFunction_gaussianInt_eq_sInf (z : GaussianInt) :
    minimalEuclideanFunction GaussianInt z = sInf {n : ℕ | z ∈ baseOnePlusISet n} := by
  simp_rw [minimalEuclideanFunction_eq_sInf_motzkinSet exists_isEuclideanFunction z,
    motzkinSet_gaussianInt_eq_baseOnePlusISet]

/-! ### Concrete examples -/

/-- Example: $\phi_{\mathbb{Z}[i]}(5) = 3$. -/
theorem minimalEuclideanFunction_five :
    minimalEuclideanFunction GaussianInt (5 : GaussianInt) = 3 := by
  have hle : minimalEuclideanFunction GaussianInt (5 : GaussianInt) ≤ 3 := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    let v : Fin 4 → GaussianInt := ![⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩, ⟨0, -1⟩]
    refine ⟨v, ?_, ?_⟩
    · intro j
      rw [mem_baseDigits_iff]
      fin_cases j <;> simp [v, isUnit_iff_eq]
    · decide +kernel
  have hnot : ¬ (minimalEuclideanFunction GaussianInt (5 : GaussianInt) ≤ 2) := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    intro hmem
    have ho := (mem_octagonalBound_iff 2 5).mp (mem_octagonalBound_of_mem_baseOnePlusISet hmem)
    revert ho; decide
  omega

/-- Example: $\phi_{\mathbb{Z}[i]}(90 + 44i) = 11$. -/
theorem minimalEuclideanFunction_ninety_add_44i :
    minimalEuclideanFunction GaussianInt (⟨90, 44⟩ : GaussianInt) = 11 := by
  have hle : minimalEuclideanFunction GaussianInt (⟨90, 44⟩ : GaussianInt) ≤ 11 := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    let v : Fin 12 → GaussianInt :=
      ![0, 0, ⟨0, -1⟩, 0, -1, -1, ⟨0, 1⟩, 1, 1, 1, 0, ⟨0, -1⟩]
    refine ⟨v, ?_, ?_⟩
    · intro j
      rw [mem_baseDigits_iff]
      fin_cases j <;> simp [v, isUnit_iff_eq]
    · decide +kernel
  have hnot : ¬ (minimalEuclideanFunction GaussianInt (⟨90, 44⟩ : GaussianInt) ≤ 10) := by
    rw [minimalEuclideanFunction_gaussianInt_le_iff]
    intro hmem
    have hmem' : (2 : GaussianInt) ^ 1 * ⟨45, 22⟩ ∈ baseOnePlusISet 10 := by
      have heq : (2 : GaussianInt) ^ 1 * ⟨45, 22⟩ = ⟨90, 44⟩ := by decide
      rw [heq]
      exact hmem
    have hdiv := div_two_pow_mem_baseOnePlusISet hmem' (by omega)
    have ho :=
      (mem_octagonalBound_iff 8 ⟨45, 22⟩).mp (mem_octagonalBound_of_mem_baseOnePlusISet hdiv)
    revert ho; decide
  omega

end GaussianInt
