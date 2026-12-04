/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Nat.Squarefree
public import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol

import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanOrder
import PaperLib.NumberTheory.ClassFieldHecke.SoundararajanDouble
import Mathlib.NumberTheory.ArithmeticFunction.Moebius

/-!
# Symmetric Pólya–Vinogradov Bounds for Double Jacobi-Symbol Sums

This module establishes the Pólya–Vinogradov inequality for Jacobi symbols along arithmetic
progressions (`abs_sum_Icc_jacobiSym_mod_le`) and a symmetric two-term Pólya–Vinogradov upper
bound (`abs_double_sum_jacobi_le`) for squarefree double character sums
`∑ n ∈ N_sub, ∑ t ∈ T_sub, ∑ d ∈ t.divisors.erase 1, jacobiSym n d` restricted by congruence
conditions modulo `Q₀` and `Q_t` and positive divisibility filters `p_n ∣ n` and `p_t ∣ t`.

## Main declarations

- `PaperLib.NumberTheory.ClassFieldHecke.abs_sum_Icc_jacobiSym_mod_le`: Pólya–Vinogradov bound
  for `jacobiSym` summed over an integer interval intersected with an arithmetic progression.
- `PaperLib.NumberTheory.ClassFieldHecke.abs_double_sum_jacobi_le`: symmetric two-term
  Pólya–Vinogradov upper bound for squarefree double Jacobi-symbol sums.

## References

- H. Davenport, *Multiplicative Number Theory*, 2nd ed., Graduate Texts in Mathematics 74,
  Springer-Verlag, New York, 1980, `doi:10.1007/978-1-4757-5927-3`.
- H. Iwaniec and E. Kowalski, *Analytic Number Theory*, American Mathematical Society Colloquium
  Publications 53, Providence, RI, 2004, `doi:10.1090/coll/053`.
- H. L. Montgomery and R. C. Vaughan, *Multiplicative Number Theory I: Classical Theory*, Cambridge
  Studies in Advanced Mathematics 97, Cambridge University Press, 2006,
  `doi:10.1017/cbo9780511618314`.
- K. Soundararajan, *Divisibility of class numbers of imaginary quadratic fields*, J. London Math.
  Soc. (2) 61 (2000), 681–690, `doi:10.1112/s0024610700008887`.
-/

public section

open Finset
open scoped BigOperators ArithmeticFunction.Moebius

namespace PaperLib.NumberTheory.ClassFieldHecke

open TauCeti.SoundararajanOrder

/-- **Pólya–Vinogradov inequality for `jacobiSym` along an arithmetic progression**: for an odd
squarefree modulus `d ≥ 3`, modulus `M ≥ 1` coprime to `d`, and `r, L, R : ℕ`,
`|∑ n ∈ [L, R], n ≡ r (mod M), (n | d)| ≤ √d * (1 + log d)`. -/
theorem abs_sum_Icc_jacobiSym_mod_le {d M : ℕ} (hd_odd : Odd d) (hd_sf : Squarefree d)
    (hd3 : 3 ≤ d) (hM : 1 ≤ M) (hcop_Md : Nat.Coprime M d) (r L R : ℕ) :
    |∑ n ∈ (Finset.Icc L R).filter (fun n ↦ n % M = r % M), (jacobiSym (n : ℤ) d : ℝ)| ≤
      Real.sqrt (d : ℝ) * (1 + Real.log (d : ℝ)) := by
  set S := (Finset.Icc L R).filter (fun n ↦ n % M = r % M)
  have hrhs_nn : 0 ≤ Real.sqrt (d : ℝ) * (1 + Real.log (d : ℝ)) := by
    have : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
    positivity
  rcases S.eq_empty_or_nonempty with hEmpty | ⟨n₀, hn₀⟩
  · rw [hEmpty, Finset.sum_empty, abs_zero]; exact hrhs_nn
  have hn₀_mem := Finset.mem_filter.mp hn₀
  let A : ℤ := ((L : ℤ) - (n₀ : ℤ) - 1) / (M : ℤ)
  let B : ℤ := ((R : ℤ) - (n₀ : ℤ)) / (M : ℤ)
  have hM_posZ : (0 : ℤ) < (M : ℤ) := by exact_mod_cast hM
  have hsum_eq : ∑ n ∈ S, (jacobiSym (n : ℤ) d : ℝ) =
      ∑ k ∈ Finset.Ioc A B, (jacobiSym ((n₀ : ℤ) + (M : ℤ) * k) d : ℝ) := by
    symm
    refine Finset.sum_bij (fun k _ ↦ Int.toNat ((n₀ : ℤ) + (M : ℤ) * k)) ?_ ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      have hlo : (L : ℤ) ≤ (n₀ : ℤ) + (M : ℤ) * k := by
        by_contra hlt; push Not at hlt
        have hle : (M : ℤ) * k ≤ (L : ℤ) - (n₀ : ℤ) - 1 := by omega
        have hkA : k ≤ A := (Int.le_ediv_iff_mul_le hM_posZ).mpr (by linarith)
        omega
      have hhi : (n₀ : ℤ) + (M : ℤ) * k ≤ (R : ℤ) := by
        have hle : k * (M : ℤ) ≤ (R : ℤ) - (n₀ : ℤ) := (Int.le_ediv_iff_mul_le hM_posZ).mp hk.2
        linarith
      have hnn : 0 ≤ (n₀ : ℤ) + (M : ℤ) * k := by omega
      have hcast : ((Int.toNat ((n₀ : ℤ) + (M : ℤ) * k) : ℕ) : ℤ) = (n₀ : ℤ) + (M : ℤ) * k :=
        Int.toNat_of_nonneg hnn
      refine Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      change Int.toNat ((n₀ : ℤ) + (M : ℤ) * k) ≡ r [MOD M]
      rw [← Int.natCast_modEq_iff, hcast]
      have h1 : (n₀ : ℤ) + (M : ℤ) * k ≡ (n₀ : ℤ) [ZMOD (M : ℤ)] := by
        rw [Int.modEq_iff_dvd]; exact ⟨-k, by ring⟩
      have h2 : (n₀ : ℤ) ≡ (r : ℤ) [ZMOD (M : ℤ)] := by exact_mod_cast hn₀_mem.2
      exact h1.trans h2
    · intro k₁ hk₁ k₂ hk₂ heq
      rw [Finset.mem_Ioc] at hk₁ hk₂
      have hlo₁ : (L : ℤ) ≤ (n₀ : ℤ) + (M : ℤ) * k₁ := by
        by_contra hlt; push Not at hlt
        have : k₁ ≤ A := (Int.le_ediv_iff_mul_le hM_posZ).mpr (by linarith); omega
      have hlo₂ : (L : ℤ) ≤ (n₀ : ℤ) + (M : ℤ) * k₂ := by
        by_contra hlt; push Not at hlt
        have : k₂ ≤ A := (Int.le_ediv_iff_mul_le hM_posZ).mpr (by linarith); omega
      have hcast : (n₀ : ℤ) + (M : ℤ) * k₁ = (n₀ : ℤ) + (M : ℤ) * k₂ := by
        have h1 := Int.toNat_of_nonneg (by omega : 0 ≤ (n₀ : ℤ) + (M : ℤ) * k₁)
        have h2 := Int.toNat_of_nonneg (by omega : 0 ≤ (n₀ : ℤ) + (M : ℤ) * k₂)
        rw [← h1, ← h2, heq]
      have : (M : ℤ) * (k₁ - k₂) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_left hM_posZ.ne'
      omega
    · intro n hn
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
      have hmod : (n : ℤ) ≡ (n₀ : ℤ) [ZMOD (M : ℤ)] := by
        exact_mod_cast (hn.2.trans hn₀_mem.2.symm)
      rw [Int.modEq_iff_dvd] at hmod
      obtain ⟨j, hj⟩ := hmod
      refine ⟨-j, Finset.mem_Ioc.mpr ⟨?_, ?_⟩, ?_⟩
      · by_contra hle; push Not at hle
        have := (Int.le_ediv_iff_mul_le hM_posZ).mp hle
        linarith
      · exact (Int.le_ediv_iff_mul_le hM_posZ).mpr (by linarith)
      · have heqZ : (n₀ : ℤ) + (M : ℤ) * (-j) = (n : ℤ) := by linarith
        rw [heqZ, Int.toNat_natCast]
    · intro k hk
      rw [Finset.mem_Ioc] at hk
      have hlo : (L : ℤ) ≤ (n₀ : ℤ) + (M : ℤ) * k := by
        by_contra hlt; push Not at hlt
        have : k ≤ A := (Int.le_ediv_iff_mul_le hM_posZ).mpr (by linarith); omega
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ (n₀ : ℤ) + (M : ℤ) * k)]
  rw [hsum_eq]
  exact abs_sum_Ioc_jacobiSym_modEq_le hd_odd hd_sf hd3 hcop_Md (n₀ : ℤ) A B

private lemma nat_modEq_lcm_iff {a b m n : ℕ} :
    a ≡ b [MOD Nat.lcm m n] ↔ a ≡ b [MOD m] ∧ a ≡ b [MOD n] := by
  constructor
  · intro h
    exact ⟨Nat.ModEq.of_dvd (Nat.dvd_lcm_left m n) h,
      Nat.ModEq.of_dvd (Nat.dvd_lcm_right m n) h⟩
  · rintro ⟨hm, hn⟩
    rw [← Int.natCast_modEq_iff, Int.modEq_iff_dvd] at hm hn ⊢
    exact Int.natCast_dvd.mpr
      (Nat.lcm_dvd (Int.natCast_dvd.mp hm) (Int.natCast_dvd.mp hn))

private lemma dvd_mul_iff_div_gcd_dvd {a d k : ℕ} (ha : 1 ≤ a) :
    a ∣ d * k ↔ a / Nat.gcd a k ∣ d := by
  let g := Nat.gcd a k
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left k ha
  have hag : g * (a / g) = a := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have hkg : g * (k / g) = k := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
  have hcop : Nat.Coprime (a / g) (k / g) :=
    Nat.coprime_div_gcd_div_gcd hg_pos (m := a) (n := k)
  constructor
  · intro hdiv
    have h1 : g * (a / g) ∣ g * (d * (k / g)) := by
      rw [hag, ← mul_assoc, mul_comm g d, mul_assoc, hkg]; exact hdiv
    exact hcop.dvd_of_dvd_mul_right ((Nat.mul_dvd_mul_iff_left hg_pos).mp h1)
  · intro hdiv
    rw [← hag, ← hkg, ← mul_assoc, mul_comm d g, mul_assoc]
    exact mul_dvd_mul_left g (dvd_mul_of_dvd_left hdiv _)

/-- **Symmetric Pólya–Vinogradov bound for squarefree double Jacobi sums**:
for `3 ≤ N₁ ≤ N₂`, `1 ≤ T₁ ≤ T₂`, moduli `Q₀` (divisible by `4`) and `Q_t` (even) with
`r_n % 4 = 1`, `r_t % 2 = 1`, positive divisibility filters `p_n, p_t ≥ 1`, cutoff `A₀ ≥ 1`,
and uniform divisor bound `d(t) ≤ Dmax` on `[1, T₂]`, assuming `Nat.Coprime Q₀ t` on `T_sub`
and `Nat.Coprime Q_t n` on `N_sub`,
`|∑ n ∈ N_sub, ∑ t ∈ T_sub, ∑ d ∈ t.divisors.erase 1, (n | d)| ≤
  3 * A₀ * T₂ * √N₂ * (1 + log N₂) + 2 * N₂ * T₂ * Dmax / A₀`. -/
theorem abs_double_sum_jacobi_le
    {N₁ N₂ T₁ T₂ Q₀ Q_t r_n r_t p_n p_t A₀ : ℕ} {Dmax : ℝ}
    (hN₁ : 3 ≤ N₁) (hN : N₁ ≤ N₂) (hT₁ : 1 ≤ T₁) (hT : T₁ ≤ T₂)
    (hQ₀ : 1 ≤ Q₀) (h4Q₀ : 4 ∣ Q₀) (hrn4 : r_n % 4 = 1)
    (hQt : 1 ≤ Q_t) (h2Qt : 2 ∣ Q_t) (hrt2 : r_t % 2 = 1)
    (hpn : 1 ≤ p_n) (hpt : 1 ≤ p_t)
    (hA₀ : 1 ≤ A₀)
    (hDdiv : ∀ t ∈ Finset.Icc 1 T₂, (t.divisors.card : ℝ) ≤ Dmax)
    (hcop_Q₀_T : ∀ t ∈ (Finset.Icc T₁ T₂).filter
      (fun t ↦ Squarefree t ∧ t % Q_t = r_t % Q_t ∧ p_t ∣ t), Nat.Coprime Q₀ t)
    (hcop_Qt_N : ∀ n ∈ (Finset.Icc N₁ N₂).filter
      (fun n ↦ Squarefree n ∧ n % Q₀ = r_n % Q₀ ∧ p_n ∣ n), Nat.Coprime Q_t n) :
    let N_sub := (Finset.Icc N₁ N₂).filter (fun n ↦ Squarefree n ∧ n % Q₀ = r_n % Q₀ ∧ p_n ∣ n)
    let T_sub := (Finset.Icc T₁ T₂).filter (fun t ↦ Squarefree t ∧ t % Q_t = r_t % Q_t ∧ p_t ∣ t)
    |∑ n ∈ N_sub, ∑ t ∈ T_sub, ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ)| ≤
      3 * (A₀ : ℝ) * (T₂ : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) +
      2 * (N₂ : ℝ) * (T₂ : ℝ) * Dmax / (A₀ : ℝ) := by
  intro N_sub T_sub
  have hDmax_nn : 0 ≤ Dmax :=
    le_trans (Nat.cast_nonneg _) (hDdiv 1 (Finset.mem_Icc.mpr ⟨le_rfl, hT₁.trans hT⟩))
  have hlogN₂_nn : 0 ≤ Real.log (N₂ : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N₂))
  -- Split `d ∈ t.divisors.erase 1` into `d ≤ N₂` (Case A) and `N₂ < d` (Case B).
  have hsplit : ∑ n ∈ N_sub, ∑ t ∈ T_sub, ∑ d ∈ t.divisors.erase 1, (jacobiSym (n : ℤ) d : ℝ) =
      (∑ n ∈ N_sub, ∑ t ∈ T_sub,
        ∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ d ≤ N₂), (jacobiSym (n : ℤ) d : ℝ)) +
      (∑ n ∈ N_sub, ∑ t ∈ T_sub,
        ∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ N₂ < d), (jacobiSym (n : ℤ) d : ℝ)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    have hpart := (Finset.sum_filter_add_sum_filter_not (t.divisors.erase 1) (fun d ↦ d ≤ N₂)
      (fun d ↦ (jacobiSym (n : ℤ) d : ℝ))).symm
    refine hpart.trans ?_
    congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext d; simp only [Finset.mem_filter, not_le]
  -- Helper: `t ∈ T_sub` implies `Odd t`
  have ht_odd_of_mem : ∀ t ∈ T_sub, Odd t := by
    intro t ht
    have ht_mod : t % Q_t = r_t % Q_t := (Finset.mem_filter.mp ht).2.2.1
    have h2 : t ≡ r_t [MOD 2] := Nat.ModEq.of_dvd h2Qt ht_mod
    exact Nat.odd_iff.mpr (Eq.trans h2 hrt2)
  -- Helper: `n ∈ N_sub` implies `n % 4 = 1`, `Odd n`, `Squarefree n`, `3 ≤ n`
  have hn_prop : ∀ n ∈ N_sub, n % 4 = 1 ∧ Odd n ∧ Squarefree n ∧ 3 ≤ n ∧ n ≤ N₂ := by
    intro n hn
    have h' := Finset.mem_filter.mp hn
    have hIcc := Finset.mem_Icc.mp h'.1
    have h4 : n % 4 = 1 := Eq.trans (Nat.ModEq.of_dvd h4Q₀ h'.2.2.1) hrn4
    exact ⟨h4, Nat.odd_iff.mpr (by omega), h'.2.1, by omega, hIcc.2⟩
  -- **Case A (`2 ≤ d ≤ N₂`)**: expand `Squarefree n` via Möbius and split `a` at `A₀`.
  set SumA := ∑ n ∈ N_sub, ∑ t ∈ T_sub,
    ∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ d ≤ N₂), (jacobiSym (n : ℤ) d : ℝ)
  have hCaseA : |SumA| ≤
      2 * (A₀ : ℝ) * (T₂ : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) +
      (N₂ : ℝ) * (T₂ : ℝ) * Dmax / (A₀ : ℝ) := by
    let N_all := (Finset.Icc N₁ N₂).filter (fun n ↦ n % Q₀ = r_n % Q₀ ∧ p_n ∣ n)
    let fA : ℕ → ℝ := fun n ↦ ∑ t ∈ T_sub,
      ∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ d ≤ N₂), (jacobiSym (n : ℤ) d : ℝ)
    have hSumA_eq : SumA = ∑ n ∈ N_all, (if Squarefree n then (1 : ℝ) else 0) * fA n := by
      have hsub : N_sub = N_all.filter (fun n ↦ Squarefree n) := by
        ext n; simp only [N_sub, N_all, Finset.mem_filter]; tauto
      rw [show SumA = ∑ n ∈ N_sub, fA n from rfl, hsub, Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ by split_ifs <;> ring
    have hSumA_moeb : SumA =
        (∑ a ∈ Finset.Icc 1 (min A₀ N₂), (μ a : ℝ) *
          ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n) +
        (∑ a ∈ Finset.Ioc A₀ N₂, (μ a : ℝ) *
          ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n) := by
      have hIcc_split : ∑ a ∈ Finset.Icc 1 N₂, (μ a : ℝ) *
            ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n =
          (∑ a ∈ Finset.Icc 1 (min A₀ N₂), (μ a : ℝ) *
            ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n) +
          (∑ a ∈ Finset.Ioc A₀ N₂, (μ a : ℝ) *
            ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n) := by
        have hunion : Finset.Icc 1 N₂ = Finset.Icc 1 (min A₀ N₂) ∪ Finset.Ioc A₀ N₂ := by
          ext a; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (min A₀ N₂)) (Finset.Ioc A₀ N₂) := by
          rw [Finset.disjoint_left]; intro a h1 h2
          rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
        rw [hunion, Finset.sum_union hdisj]
      rw [← hIcc_split, hSumA_eq]
      calc ∑ n ∈ N_all, (if Squarefree n then (1 : ℝ) else 0) * fA n
          = ∑ n ∈ N_all, (∑ a ∈ Finset.Icc 1 N₂,
              if a ^ 2 ∣ n then (μ a : ℝ) else 0) * fA n := by
            refine Finset.sum_congr rfl fun n hn ↦ ?_
            have hIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp hn).1
            rw [sum_moebius_sq_dvd_eq_ite (by omega) hIcc.2]
        _ = ∑ n ∈ N_all, ∑ a ∈ Finset.Icc 1 N₂,
              (if a ^ 2 ∣ n then (μ a : ℝ) * fA n else 0) := by
            refine Finset.sum_congr rfl fun n _ ↦ ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ ↦ by split_ifs <;> ring
        _ = ∑ a ∈ Finset.Icc 1 N₂, ∑ n ∈ N_all,
              (if a ^ 2 ∣ n then (μ a : ℝ) * fA n else 0) := Finset.sum_comm
        _ = ∑ a ∈ Finset.Icc 1 N₂, (μ a : ℝ) *
              ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            exact (Finset.sum_filter (s := N_all) (p := fun n ↦ a ^ 2 ∣ n)
              (f := fun n ↦ (μ a : ℝ) * fA n)).symm
    -- Bound small `a ≤ A₀` piece via Pólya–Vinogradov on `n`
    have hA_small : |∑ a ∈ Finset.Icc 1 (min A₀ N₂), (μ a : ℝ) *
          ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n| ≤
        2 * (A₀ : ℝ) * (T₂ : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) := by
      have hterm_a : ∀ a ∈ Finset.Icc 1 (min A₀ N₂),
          |(μ a : ℝ) * ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n| ≤
            2 * (T₂ : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) := by
        intro a ha
        have ha1 : 1 ≤ a := (Finset.mem_Icc.mp ha).1
        have hμ_le : |(μ a : ℝ)| ≤ 1 := by
          have : |μ a| ≤ 1 := by
            by_cases hsf : Squarefree a
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
          exact_mod_cast this
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right hμ_le (abs_nonneg _)).trans ?_
        rw [one_mul]
        -- Swap sums: `∑ n, ∑ t, ∑ d = ∑ d ∈ [2, N₂], ∑ t ∈ T_sub with d ∣ t, ∑ n, jacobiSym n d`
        let N_a := N_all.filter (fun n ↦ a ^ 2 ∣ n)
        have hswap : ∑ n ∈ N_a, fA n =
            ∑ d ∈ Finset.Icc 2 N₂,
              ∑ t ∈ T_sub.filter (fun t ↦ d ∣ t),
                ∑ n ∈ N_a, (jacobiSym (n : ℤ) d : ℝ) := by
          have h1 : ∀ n ∈ N_a, fA n = ∑ d ∈ Finset.Icc 2 N₂,
              ∑ t ∈ T_sub.filter (fun t ↦ d ∣ t), (jacobiSym (n : ℤ) d : ℝ) := by
            intro n _
            dsimp only [fA]
            have hinner : ∀ t ∈ T_sub,
                ∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ d ≤ N₂), (jacobiSym (n : ℤ) d : ℝ) =
                ∑ d ∈ Finset.Icc 2 N₂, if d ∣ t then (jacobiSym (n : ℤ) d : ℝ) else 0 := by
              intro t ht
              have ht0 : t ≠ 0 := (Finset.mem_filter.mp ht).2.1.ne_zero
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext d
              simp only [Finset.mem_filter, Finset.mem_erase, Nat.mem_divisors, Finset.mem_Icc]
              constructor
              · rintro ⟨⟨hd1, hdt, -⟩, hdN⟩
                have hd0 : d ≠ 0 := fun h0 ↦ ht0 (zero_dvd_iff.mp (h0 ▸ hdt))
                exact ⟨⟨by omega, hdN⟩, hdt⟩
              · rintro ⟨⟨hd2, hdN⟩, hdt⟩
                exact ⟨⟨by omega, hdt, ht0⟩, hdN⟩
            calc ∑ t ∈ T_sub,
                  ∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ d ≤ N₂), (jacobiSym (n : ℤ) d : ℝ)
                = ∑ t ∈ T_sub, ∑ d ∈ Finset.Icc 2 N₂,
                    if d ∣ t then (jacobiSym (n : ℤ) d : ℝ) else 0 :=
                  Finset.sum_congr rfl hinner
              _ = ∑ d ∈ Finset.Icc 2 N₂, ∑ t ∈ T_sub,
                    if d ∣ t then (jacobiSym (n : ℤ) d : ℝ) else 0 := Finset.sum_comm
              _ = ∑ d ∈ Finset.Icc 2 N₂, ∑ t ∈ T_sub.filter (fun t ↦ d ∣ t),
                    (jacobiSym (n : ℤ) d : ℝ) := by
                  refine Finset.sum_congr rfl fun d _ ↦ (Finset.sum_filter _ _).symm
          rw [Finset.sum_congr rfl h1, Finset.sum_comm]
          refine Finset.sum_congr rfl fun d _ ↦ Finset.sum_comm
        rw [hswap]
        have hterm_d : ∀ d ∈ Finset.Icc 2 N₂,
            |∑ t ∈ T_sub.filter (fun t ↦ d ∣ t), ∑ n ∈ N_a, (jacobiSym (n : ℤ) d : ℝ)| ≤
              ((T₂ : ℝ) / Real.sqrt (d : ℝ)) * (1 + Real.log (N₂ : ℝ)) := by
          intro d hd
          have hdIcc := Finset.mem_Icc.mp hd
          rcases (T_sub.filter (fun t ↦ d ∣ t)).eq_empty_or_nonempty with hEmp | ⟨t₀, ht₀⟩
          · rw [hEmp, Finset.sum_empty, abs_zero]; positivity
          have ht₀_T : t₀ ∈ T_sub := (Finset.mem_filter.mp ht₀).1
          have hdt₀ : d ∣ t₀ := (Finset.mem_filter.mp ht₀).2
          have ht₀_odd : Odd t₀ := ht_odd_of_mem t₀ ht₀_T
          have hd_odd : Odd d := by
            rcases Nat.even_or_odd d with hev | hodd
            · exfalso
              obtain ⟨k, hk⟩ := hdt₀
              exact (Nat.not_even_iff_odd.mpr ht₀_odd) (hk ▸ hev.mul_right k)
            · exact hodd
          have hd3 : 3 ≤ d := by rcases hd_odd with ⟨k, rfl⟩; omega
          have hd_sf : Squarefree d := (Finset.mem_filter.mp ht₀_T).2.1.squarefree_of_dvd hdt₀
          have hcop_Q₀d : Nat.Coprime Q₀ d :=
            (hcop_Q₀_T t₀ ht₀_T).coprime_dvd_right hdt₀
          have hinner_le : |∑ n ∈ N_a, (jacobiSym (n : ℤ) d : ℝ)| ≤
              Real.sqrt (d : ℝ) * (1 + Real.log (N₂ : ℝ)) := by
            by_cases hcop_ad : Nat.Coprime (a ^ 2) d
            · by_cases hcop_pnd : Nat.Coprime p_n d
              · rcases N_a.eq_empty_or_nonempty with hEmpN | ⟨n₀, hn₀⟩
                · rw [hEmpN, Finset.sum_empty, abs_zero]; positivity
                let M := Nat.lcm (Nat.lcm (a ^ 2) Q₀) p_n
                have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
                  (Nat.lcm_ne_zero (pow_ne_zero 2 (by omega)) (by omega)) (by omega))
                have hcop_Md : Nat.Coprime M d := by
                  have h1 : Nat.Coprime (Nat.lcm (a ^ 2) Q₀) d :=
                    (hcop_ad.mul_left hcop_Q₀d).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
                  exact (h1.mul_left hcop_pnd).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
                have hNa_eq : N_a = (Finset.Icc N₁ N₂).filter (fun n ↦ n % M = n₀ % M) := by
                  have hn₀' :
                      n₀ ∈ Finset.Icc N₁ N₂ ∧ (n₀ % Q₀ = r_n % Q₀ ∧ p_n ∣ n₀) ∧ a ^ 2 ∣ n₀ := by
                    simp only [N_a, N_all, Finset.mem_filter] at hn₀
                    exact ⟨hn₀.1.1, hn₀.1.2, hn₀.2⟩
                  ext n
                  simp only [N_a, N_all, Finset.mem_filter]
                  constructor
                  · rintro ⟨⟨hIcc, hQ, hpn⟩, ha2⟩
                    refine ⟨hIcc, ?_⟩
                    change n ≡ n₀ [MOD M]
                    rw [nat_modEq_lcm_iff]
                    have m1 : n ≡ n₀ [MOD a ^ 2] := by
                      change n % a ^ 2 = n₀ % a ^ 2
                      rw [Nat.mod_eq_zero_of_dvd ha2, Nat.mod_eq_zero_of_dvd hn₀'.2.2]
                    have m2 : n ≡ n₀ [MOD Q₀] := hQ.trans hn₀'.2.1.1.symm
                    have m3 : n ≡ n₀ [MOD p_n] := by
                      change n % p_n = n₀ % p_n
                      rw [Nat.mod_eq_zero_of_dvd hpn, Nat.mod_eq_zero_of_dvd hn₀'.2.1.2]
                    exact ⟨nat_modEq_lcm_iff.mpr ⟨m1, m2⟩, m3⟩
                  · rintro ⟨hIcc, hMmod⟩
                    have m12 : n ≡ n₀ [MOD Nat.lcm (a ^ 2) Q₀] :=
                      Nat.ModEq.of_dvd (Nat.dvd_lcm_left _ _) hMmod
                    have m3 : n ≡ n₀ [MOD p_n] :=
                      Nat.ModEq.of_dvd (Nat.dvd_lcm_right _ _) hMmod
                    have m1 : n ≡ n₀ [MOD a ^ 2] :=
                      Nat.ModEq.of_dvd (Nat.dvd_lcm_left _ _) m12
                    have m2 : n ≡ n₀ [MOD Q₀] :=
                      Nat.ModEq.of_dvd (Nat.dvd_lcm_right _ _) m12
                    exact ⟨⟨hIcc, m2.trans hn₀'.2.1.1,
                      (Nat.ModEq.dvd_iff m3 dvd_rfl).mpr hn₀'.2.1.2⟩,
                      (Nat.ModEq.dvd_iff m1 dvd_rfl).mpr hn₀'.2.2⟩
                rw [hNa_eq]
                refine (abs_sum_Icc_jacobiSym_mod_le hd_odd hd_sf hd3 hM1 hcop_Md n₀ N₁ N₂).trans ?_
                gcongr; exact_mod_cast hdIcc.2
              · have hzero : ∀ n ∈ N_a, (jacobiSym (n : ℤ) d : ℝ) = 0 := by
                  intro n hn
                  have hpn_dvd : p_n ∣ n := (Finset.mem_filter.mp (Finset.mem_filter.mp hn).1).2.2
                  have hgcd_ne1 : Int.gcd (n : ℤ) d ≠ 1 := by
                    intro h1
                    have hcop_nd : Nat.Coprime n d := by simpa [Int.gcd, Nat.Coprime] using h1
                    exact hcop_pnd (hcop_nd.coprime_dvd_left hpn_dvd)
                  have h0 : jacobiSym (n : ℤ) d = 0 :=
                    jacobiSym.eq_zero_iff.mpr ⟨by omega, hgcd_ne1⟩
                  simp [h0]
                rw [Finset.sum_eq_zero hzero, abs_zero]; positivity
            · have hzero : ∀ n ∈ N_a, (jacobiSym (n : ℤ) d : ℝ) = 0 := by
                intro n hn
                have ha2_dvd : a ^ 2 ∣ n := (Finset.mem_filter.mp hn).2
                have hgcd_ne1 : Int.gcd (n : ℤ) d ≠ 1 := by
                  intro h1
                  have hcop_nd : Nat.Coprime n d := by simpa [Int.gcd, Nat.Coprime] using h1
                  exact hcop_ad (hcop_nd.coprime_dvd_left ha2_dvd)
                have h0 : jacobiSym (n : ℤ) d = 0 := jacobiSym.eq_zero_iff.mpr ⟨by omega, hgcd_ne1⟩
                simp [h0]
              rw [Finset.sum_eq_zero hzero, abs_zero]; positivity
          have hcard_t : ((T_sub.filter (fun t ↦ d ∣ t)).card : ℝ) ≤ (T₂ : ℝ) / (d : ℝ) := by
            have hsub :
                T_sub.filter (fun t ↦ d ∣ t) ⊆ (Finset.Icc 1 (T₂ / d)).image (fun k ↦ d * k) := by
              intro t ht
              simp only [T_sub, Finset.mem_filter, Finset.mem_Icc] at ht
              obtain ⟨k, rfl⟩ := ht.2
              exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
                ⟨by nlinarith, (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith)⟩, rfl⟩
            have hle : (T_sub.filter (fun t ↦ d ∣ t)).card ≤ T₂ / d :=
              (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
            have hcast : ((T_sub.filter (fun t ↦ d ∣ t)).card : ℝ) ≤ ((T₂ / d : ℕ) : ℝ) := by
              exact_mod_cast hle
            refine hcast.trans ?_
            rw [le_div_iff₀ (by exact_mod_cast (by omega : 0 < d))]
            exact_mod_cast Nat.div_mul_le_self T₂ d
          rw [Finset.sum_const, nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          calc ((T_sub.filter (fun t ↦ d ∣ t)).card : ℝ) *
                |∑ n ∈ N_a, (jacobiSym (n : ℤ) d : ℝ)|
              ≤ ((T₂ : ℝ) / (d : ℝ)) * (Real.sqrt (d : ℝ) * (1 + Real.log (N₂ : ℝ))) :=
                mul_le_mul hcard_t hinner_le (abs_nonneg _) (by positivity)
            _ = ((T₂ : ℝ) / Real.sqrt (d : ℝ)) * (1 + Real.log (N₂ : ℝ)) := by
                have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
                have hsq : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
                  Real.mul_self_sqrt hd_pos.le
                have hsq_ne : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd_pos).ne'
                have hfrac : (T₂ : ℝ) / (d : ℝ) * Real.sqrt (d : ℝ) =
                    (T₂ : ℝ) / Real.sqrt (d : ℝ) := by
                  calc (T₂ : ℝ) / (d : ℝ) * Real.sqrt (d : ℝ)
                      = (T₂ : ℝ) / (Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ)) * Real.sqrt (d : ℝ) := by
                        rw [hsq]
                    _ = (T₂ : ℝ) / Real.sqrt (d : ℝ) := by field_simp [hsq_ne]
                rw [← mul_assoc, hfrac]
        calc |∑ d ∈ Finset.Icc 2 N₂, ∑ t ∈ T_sub.filter (fun t ↦ d ∣ t),
              ∑ n ∈ N_a, (jacobiSym (n : ℤ) d : ℝ)|
            ≤ ∑ d ∈ Finset.Icc 2 N₂,
              |∑ t ∈ T_sub.filter (fun t ↦ d ∣ t), ∑ n ∈ N_a, (jacobiSym (n : ℤ) d : ℝ)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ d ∈ Finset.Icc 2 N₂, ((T₂ : ℝ) / Real.sqrt (d : ℝ)) * (1 + Real.log (N₂ : ℝ)) :=
              Finset.sum_le_sum hterm_d
          _ = (T₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) *
                ∑ d ∈ Finset.Icc 2 N₂, (1 : ℝ) / Real.sqrt (d : ℝ) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ ↦ by ring
          _ ≤ (T₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) *
                ∑ d ∈ Finset.Icc 1 N₂, (1 : ℝ) / Real.sqrt (d : ℝ) := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd ↦ ?_)
                (fun _ _ _ ↦ by positivity)
              simp only [Finset.mem_Icc] at hd ⊢; omega
          _ ≤ (T₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) * (2 * Real.sqrt (N₂ : ℝ)) := by
              gcongr; exact sum_inv_sqrt_le N₂
          _ = 2 * (T₂ : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) := by ring
      calc |∑ a ∈ Finset.Icc 1 (min A₀ N₂), (μ a : ℝ) *
            ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n|
          ≤ ∑ a ∈ Finset.Icc 1 (min A₀ N₂),
            |(μ a : ℝ) * ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _a ∈ Finset.Icc 1 (min A₀ N₂),
            (2 * (T₂ : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ))) :=
            Finset.sum_le_sum hterm_a
        _ = ((Finset.Icc 1 (min A₀ N₂)).card : ℝ) *
            (2 * (T₂ : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (A₀ : ℝ) * (2 * (T₂ : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ))) := by
            gcongr
            have : (Finset.Icc 1 (min A₀ N₂)).card ≤ A₀ := by rw [Nat.card_Icc]; omega
            exact_mod_cast this
        _ = 2 * (A₀ : ℝ) * (T₂ : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) := by ring
    -- Bound large `a > A₀` tail trivially
    have hA_large : |∑ a ∈ Finset.Ioc A₀ N₂, (μ a : ℝ) *
          ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n| ≤
        (N₂ : ℝ) * (T₂ : ℝ) * Dmax / (A₀ : ℝ) := by
      have hfA_le : ∀ n : ℕ, |fA n| ≤ (T₂ : ℝ) * Dmax := by
        intro n
        calc |fA n| ≤ ∑ t ∈ T_sub, |∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ d ≤ N₂),
              (jacobiSym (n : ℤ) d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ t ∈ T_sub, Dmax := by
              refine Finset.sum_le_sum fun t ht ↦ ?_
              have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
              calc |∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ d ≤ N₂),
                    (jacobiSym (n : ℤ) d : ℝ)|
                  ≤ ∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ d ≤ N₂),
                    |(jacobiSym (n : ℤ) d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ _d ∈ (t.divisors.erase 1).filter (fun d ↦ d ≤ N₂), (1 : ℝ) := by
                    refine Finset.sum_le_sum fun d _ ↦ ?_
                    rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
                _ = (((t.divisors.erase 1).filter (fun d ↦ d ≤ N₂)).card : ℝ) := by simp
                _ ≤ (t.divisors.card : ℝ) := by
                    exact_mod_cast (Finset.card_filter_le _ _).trans (Finset.card_erase_le)
                _ ≤ Dmax := hDdiv t (Finset.mem_Icc.mpr ⟨by omega, htIcc.2⟩)
          _ = (T_sub.card : ℝ) * Dmax := by rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (T₂ : ℝ) * Dmax := by
              gcongr
              have : T_sub.card ≤ T₂ :=
                (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
              exact_mod_cast this
      have hterm_a : ∀ a ∈ Finset.Ioc A₀ N₂,
          |(μ a : ℝ) * ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n| ≤
            ((N₂ : ℝ) / ((a : ℝ) ^ 2)) * ((T₂ : ℝ) * Dmax) := by
        intro a ha
        have ha1 : 1 ≤ a := by have := (Finset.mem_Ioc.mp ha).1; omega
        have hμ_le : |(μ a : ℝ)| ≤ 1 := by
          have : |μ a| ≤ 1 := by
            by_cases hsf : Squarefree a
            · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
            · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
          exact_mod_cast this
        rw [abs_mul]
        refine (mul_le_mul_of_nonneg_right hμ_le (abs_nonneg _)).trans ?_
        rw [one_mul]
        have hcard_n : ((N_all.filter (fun n ↦ a ^ 2 ∣ n)).card : ℝ) ≤
            (N₂ : ℝ) / ((a : ℝ) ^ 2) := by
          have hsub : N_all.filter (fun n ↦ a ^ 2 ∣ n) ⊆
              (Finset.Icc 1 (N₂ / a ^ 2)).image (fun k ↦ a ^ 2 * k) := by
            intro n hn
            simp only [N_all, Finset.mem_filter, Finset.mem_Icc] at hn
            obtain ⟨k, rfl⟩ := hn.2
            exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
              ⟨by nlinarith, (Nat.le_div_iff_mul_le (pow_pos ha1 2)).mpr (by linarith)⟩, rfl⟩
          have hle : (N_all.filter (fun n ↦ a ^ 2 ∣ n)).card ≤ N₂ / a ^ 2 :=
            (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
          have hcast : ((N_all.filter (fun n ↦ a ^ 2 ∣ n)).card : ℝ) ≤ ((N₂ / a ^ 2 : ℕ) : ℝ) := by
            exact_mod_cast hle
          refine hcast.trans ?_
          rw [le_div_iff₀ (by positivity)]
          exact_mod_cast Nat.div_mul_le_self N₂ (a ^ 2)
        calc |∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n|
            ≤ ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), |fA n| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), ((T₂ : ℝ) * Dmax) :=
              Finset.sum_le_sum fun n _ ↦ hfA_le n
          _ = ((N_all.filter (fun n ↦ a ^ 2 ∣ n)).card : ℝ) * ((T₂ : ℝ) * Dmax) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ ((N₂ : ℝ) / ((a : ℝ) ^ 2)) * ((T₂ : ℝ) * Dmax) := by gcongr
      calc |∑ a ∈ Finset.Ioc A₀ N₂, (μ a : ℝ) *
            ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n|
          ≤ ∑ a ∈ Finset.Ioc A₀ N₂,
            |(μ a : ℝ) * ∑ n ∈ N_all.filter (fun n ↦ a ^ 2 ∣ n), fA n| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ a ∈ Finset.Ioc A₀ N₂, ((N₂ : ℝ) / ((a : ℝ) ^ 2)) * ((T₂ : ℝ) * Dmax) :=
            Finset.sum_le_sum hterm_a
        _ = (N₂ : ℝ) * (T₂ : ℝ) * Dmax * ∑ a ∈ Finset.Ioc A₀ N₂, (1 : ℝ) / ((a : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun a _ ↦ by ring
        _ ≤ (N₂ : ℝ) * (T₂ : ℝ) * Dmax * (1 / (A₀ : ℝ)) := by
            gcongr; exact sum_inv_sq_tail_le hA₀ N₂
        _ = (N₂ : ℝ) * (T₂ : ℝ) * Dmax / (A₀ : ℝ) := by ring
    rw [hSumA_moeb]
    exact (abs_add_le _ _).trans (add_le_add hA_small hA_large)
  -- **Case B (`d > N₂`, so `k = t / d ≤ T₂ / N₂`)**: quadratic reciprocity + Möbius on `t = d * k`.
  set SumB := ∑ n ∈ N_sub, ∑ t ∈ T_sub,
    ∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ N₂ < d), (jacobiSym (n : ℤ) d : ℝ)
  have hCaseB : |SumB| ≤
      (A₀ : ℝ) * (T₂ : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) +
      (N₂ : ℝ) * (T₂ : ℝ) * Dmax / (A₀ : ℝ) := by
    let T_all := (Finset.Icc T₁ T₂).filter (fun t ↦ t % Q_t = r_t % Q_t ∧ p_t ∣ t)
    have hTsub_eq : T_sub = T_all.filter (fun t ↦ Squarefree t) := by
      ext t; simp only [T_sub, T_all, Finset.mem_filter]; tauto
    -- For each `n ∈ N_sub`, expand `Squarefree t` via Möbius and split `b` at `A₀`.
    have hinner_n : ∀ n ∈ N_sub,
        |∑ t ∈ T_sub, ∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ N₂ < d),
          (jacobiSym (n : ℤ) d : ℝ)| ≤
          (A₀ : ℝ) * ((T₂ / N₂ : ℕ) : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) +
          (T₂ : ℝ) * Dmax / (A₀ : ℝ) := by
      intro n hn
      obtain ⟨hn4, hn_odd, hn_sf, hn3, hn_le⟩ := hn_prop n hn
      have hcop_Qtn : Nat.Coprime Q_t n := hcop_Qt_N n hn
      let gB : ℕ → ℝ := fun t ↦
        ∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ N₂ < d), (jacobiSym (n : ℤ) d : ℝ)
      have hmoeb : ∑ t ∈ T_sub, gB t =
          (∑ b ∈ Finset.Icc 1 (min A₀ T₂), (μ b : ℝ) *
            ∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), gB t) +
          (∑ b ∈ Finset.Ioc A₀ T₂, (μ b : ℝ) *
            ∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), gB t) := by
        have hunion : Finset.Icc 1 T₂ = Finset.Icc 1 (min A₀ T₂) ∪ Finset.Ioc A₀ T₂ := by
          ext b; simp only [Finset.mem_Icc, Finset.mem_Ioc, Finset.mem_union]; omega
        have hdisj : Disjoint (Finset.Icc 1 (min A₀ T₂)) (Finset.Ioc A₀ T₂) := by
          rw [Finset.disjoint_left]; intro b h1 h2
          rw [Finset.mem_Icc] at h1; rw [Finset.mem_Ioc] at h2; omega
        rw [← Finset.sum_union hdisj, ← hunion]
        calc ∑ t ∈ T_sub, gB t
            = ∑ t ∈ T_all, if Squarefree t then gB t else 0 := by
              rw [hTsub_eq, Finset.sum_filter]
          _ = ∑ t ∈ T_all, (if Squarefree t then (1 : ℝ) else 0) * gB t := by
              refine Finset.sum_congr rfl fun t _ ↦ by split_ifs <;> ring
          _ = ∑ t ∈ T_all, (∑ b ∈ Finset.Icc 1 T₂,
                if b ^ 2 ∣ t then (μ b : ℝ) else 0) * gB t := by
              refine Finset.sum_congr rfl fun t ht ↦ ?_
              have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp ht).1
              rw [sum_moebius_sq_dvd_eq_ite (by omega) htIcc.2]
          _ = ∑ t ∈ T_all, ∑ b ∈ Finset.Icc 1 T₂,
                (if b ^ 2 ∣ t then (μ b : ℝ) * gB t else 0) := by
              refine Finset.sum_congr rfl fun t _ ↦ ?_
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ ↦ by split_ifs <;> ring
          _ = ∑ b ∈ Finset.Icc 1 T₂, ∑ t ∈ T_all,
                (if b ^ 2 ∣ t then (μ b : ℝ) * gB t else 0) := Finset.sum_comm
          _ = ∑ b ∈ Finset.Icc 1 T₂, (μ b : ℝ) *
                ∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), gB t := by
              refine Finset.sum_congr rfl fun b _ ↦ ?_
              rw [Finset.mul_sum]
              exact (Finset.sum_filter (s := T_all) (p := fun t ↦ b ^ 2 ∣ t)
                (f := fun t ↦ (μ b : ℝ) * gB t)).symm
      -- Small `b ≤ A₀`: reindex `(t, d)` as `(k, d)` with `t = d * k`, apply QR + PV on `d`
      have hB_small : |∑ b ∈ Finset.Icc 1 (min A₀ T₂), (μ b : ℝ) *
            ∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), gB t| ≤
          (A₀ : ℝ) * ((T₂ / N₂ : ℕ) : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) := by
        have hterm_b : ∀ b ∈ Finset.Icc 1 (min A₀ T₂),
            |(μ b : ℝ) * ∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), gB t| ≤
              ((T₂ / N₂ : ℕ) : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) := by
          intro b hb
          have hb1 : 1 ≤ b := (Finset.mem_Icc.mp hb).1
          have hμ_le : |(μ b : ℝ)| ≤ 1 := by
            have : |μ b| ≤ 1 := by
              by_cases hsf : Squarefree b
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
            exact_mod_cast this
          rw [abs_mul]
          refine (mul_le_mul_of_nonneg_right hμ_le (abs_nonneg _)).trans ?_
          rw [one_mul]
          let T_b := T_all.filter (fun t ↦ b ^ 2 ∣ t)
          let Kset := Finset.Icc 1 (T₂ / N₂)
          let Dset (k : ℕ) := (Finset.Icc (max (N₂ + 1) ((T₁ + k - 1) / k)) (T₂ / k)).filter
            (fun d ↦ b ^ 2 ∣ d * k ∧ (d * k) % Q_t = r_t % Q_t ∧ p_t ∣ d * k)
          have hreindex : ∑ t ∈ T_b, gB t =
              ∑ k ∈ Kset, ∑ d ∈ Dset k, (jacobiSym (n : ℤ) d : ℝ) := by
            dsimp only [gB]
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun x _ ↦ ⟨x.1 / x.2, x.2⟩) ?_ ?_ ?_ ?_
            · rintro ⟨t, d⟩ hx
              simp only [Finset.mem_sigma, T_b, T_all, Finset.mem_filter, Finset.mem_Icc,
                Finset.mem_erase, Nat.mem_divisors] at hx
              rcases hx with ⟨⟨⟨⟨ht1, ht2⟩, htmod, hpt⟩, hb2⟩, ⟨hd1, hdt, ht0⟩, hdN⟩
              have hdk : d * (t / d) = t := Nat.mul_div_cancel' hdt
              have hk1 : 1 ≤ t / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdt) (by omega)
              have hk_le : t / d ≤ T₂ / N₂ := by
                refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
                have h1 : (t / d) * N₂ ≤ (t / d) * d := Nat.mul_le_mul_left _ (by omega)
                have h2 : (t / d) * d = t := by rw [mul_comm]; exact hdk
                omega
              have hd_hi : d ≤ T₂ / (t / d) :=
                (Nat.le_div_iff_mul_le hk1).mpr (by rw [hdk]; exact ht2)
              have hd_lo : (T₁ + (t / d) - 1) / (t / d) ≤ d := by
                rw [Nat.div_le_iff_le_mul_add_pred hk1, mul_comm (t / d) d, hdk]; omega
              simp only [Finset.mem_sigma, Kset, Dset, Finset.mem_filter, Finset.mem_Icc]
              exact ⟨⟨hk1, hk_le⟩, ⟨max_le (by omega) hd_lo, hd_hi⟩,
                hdk.symm ▸ hb2, hdk.symm ▸ htmod, hdk.symm ▸ hpt⟩
            · rintro ⟨t₁, d₁⟩ hx₁ ⟨t₂, d₂⟩ hx₂ heq
              have hd_eq : d₁ = d₂ := by
                have := congrArg Sigma.snd heq; simpa using this
              have hk_eq : t₁ / d₁ = t₂ / d₂ := congrArg Sigma.fst heq
              simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_erase,
                Nat.mem_divisors] at hx₁ hx₂
              have h1 := Nat.mul_div_cancel' hx₁.2.1.2.1
              have h2 := Nat.mul_div_cancel' hx₂.2.1.2.1
              have ht_eq : t₁ = t₂ := by rw [← h1, ← h2, hk_eq, hd_eq]
              exact Sigma.ext ht_eq (by subst ht_eq; exact heq_of_eq hd_eq)
            · rintro ⟨k, d⟩ hy
              simp only [Finset.mem_sigma, Kset, Dset, Finset.mem_filter, Finset.mem_Icc] at hy
              rcases hy with ⟨⟨hk1, hk_le⟩, ⟨hd_lo, hd_hi⟩, hb2, hmod, hpt⟩
              have hdN : N₂ < d := by have := le_of_max_le_left hd_lo; omega
              have ht1 : T₁ ≤ d * k := by
                have h1 : (T₁ + k - 1) / k ≤ d := le_of_max_le_right hd_lo
                rw [Nat.div_le_iff_le_mul_add_pred hk1, mul_comm k d] at h1; omega
              have ht2 : d * k ≤ T₂ := (Nat.le_div_iff_mul_le hk1).mp hd_hi
              refine ⟨⟨d * k, d⟩, ?_, ?_⟩
              · simp only [Finset.mem_sigma, T_b, T_all, Finset.mem_filter, Finset.mem_Icc,
                  Finset.mem_erase, Nat.mem_divisors]
                exact ⟨⟨⟨⟨ht1, ht2⟩, hmod, hpt⟩, hb2⟩,
                  ⟨by omega, dvd_mul_right d k, by nlinarith⟩, hdN⟩
              · have hk_eq : d * k / d = k := Nat.mul_div_cancel_left k (by omega)
                exact Sigma.ext hk_eq (by rw [hk_eq])
            · rintro ⟨t, d⟩ _; rfl
          rw [hreindex]
          have hterm_k : ∀ k ∈ Kset,
              |∑ d ∈ Dset k, (jacobiSym (n : ℤ) d : ℝ)| ≤
                Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) := by
            intro k hk
            have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
            -- Every `d ∈ Dset k` is odd (since `(d * k) % Q_t = r_t % Q_t` and `r_t` is odd)
            have hd_odd_k : ∀ d ∈ Dset k, Odd d := by
              intro d hd
              have hmod := (Finset.mem_filter.mp hd).2.2.1
              have h2 : (d * k) % 2 = 1 := Eq.trans (Nat.ModEq.of_dvd h2Qt hmod) hrt2
              exact Nat.odd_iff.mpr (by
                by_contra h; have : d % 2 = 0 := by omega
                have : (d * k) % 2 = 0 := by rw [Nat.mul_mod, this]; simp
                omega)
            -- Rewrite `jacobiSym n d = jacobiSym d n` using QR (`n % 4 = 1`, `d` odd)
            have hqr : ∑ d ∈ Dset k, (jacobiSym (n : ℤ) d : ℝ) =
                ∑ d ∈ Dset k, (jacobiSym (d : ℤ) n : ℝ) := by
              refine Finset.sum_congr rfl fun d hd ↦ ?_
              have := jacobiSym.quadratic_reciprocity_one_mod_four hn4 (hd_odd_k d hd)
              exact_mod_cast this
            rw [hqr]
            let B_step := b ^ 2 / Nat.gcd (b ^ 2) k
            have hB_pos : 1 ≤ B_step :=
              Nat.div_pos (Nat.le_of_dvd (pow_pos hb1 2) (Nat.gcd_dvd_left _ _))
                (Nat.gcd_pos_of_pos_left k (pow_pos hb1 2))
            have hB_iff : ∀ d : ℕ, b ^ 2 ∣ d * k ↔ B_step ∣ d :=
              fun _ ↦ dvd_mul_iff_div_gcd_dvd (Nat.one_le_pow 2 b hb1)
            let q := p_t / Nat.gcd p_t k
            have hq_pos : 1 ≤ q :=
              Nat.div_pos (Nat.le_of_dvd hpt (Nat.gcd_dvd_left _ _))
                (Nat.gcd_pos_of_pos_left k hpt)
            have hq_iff : ∀ d : ℕ, p_t ∣ d * k ↔ q ∣ d :=
              fun _ ↦ dvd_mul_iff_div_gcd_dvd hpt
            by_cases hcop_Bn : Nat.Coprime B_step n
            · by_cases hcop_qn : Nat.Coprime q n
              · rcases (Dset k).eq_empty_or_nonempty with hEmpD | ⟨d₀, hd₀⟩
                · rw [hEmpD, Finset.sum_empty, abs_zero]; positivity
                let Q_t' := Q_t / Nat.gcd k Q_t
                have hQt'_dvd : Q_t' ∣ Q_t := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right k Q_t)
                have hQt'_pos : 1 ≤ Q_t' :=
                  Nat.div_pos (Nat.le_of_dvd hQt (Nat.gcd_dvd_right k Q_t))
                    (Nat.gcd_pos_of_pos_right k hQt)
                have hcop_Qt'n : Nat.Coprime Q_t' n := hcop_Qtn.coprime_dvd_left hQt'_dvd
                let M := Nat.lcm (Nat.lcm B_step q) Q_t'
                have hM1 : 1 ≤ M := Nat.pos_of_ne_zero (Nat.lcm_ne_zero
                  (Nat.lcm_ne_zero (by omega) (by omega)) (by omega))
                have hcop_Mn : Nat.Coprime M n := by
                  have h1 : Nat.Coprime (Nat.lcm B_step q) n :=
                    (hcop_Bn.mul_left hcop_qn).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
                  exact (h1.mul_left hcop_Qt'n).coprime_dvd_left (Nat.lcm_dvd_mul _ _)
                have hD_eq : Dset k =
                    (Finset.Icc (max (N₂ + 1) ((T₁ + k - 1) / k)) (T₂ / k)).filter
                      (fun d ↦ d % M = d₀ % M) := by
                  have hd₀' := Finset.mem_filter.mp hd₀
                  have hd₀B : B_step ∣ d₀ := (hB_iff d₀).mp hd₀'.2.1
                  have hd₀q : q ∣ d₀ := (hq_iff d₀).mp hd₀'.2.2.2
                  ext d
                  simp only [Dset, Finset.mem_filter]
                  have hmod_iff : (d * k) % Q_t = r_t % Q_t ↔ d ≡ d₀ [MOD Q_t'] := by
                    have h1 : (d * k) % Q_t = r_t % Q_t ↔ d * k ≡ d₀ * k [MOD Q_t] :=
                      ⟨fun h ↦ h.trans hd₀'.2.2.1.symm, fun h ↦ h.trans hd₀'.2.2.1⟩
                    rw [h1]
                    let g := Nat.gcd k Q_t
                    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right k hQt
                    have hkg : (k / g) * g = k := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
                    have hQg : Q_t' * g = Q_t := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
                    have hcop_kQ : Nat.Coprime (k / g) Q_t' :=
                      Nat.coprime_div_gcd_div_gcd hg_pos
                    constructor
                    · intro hmul
                      have h2 : (d * (k / g)) * g ≡ (d₀ * (k / g)) * g [MOD Q_t' * g] := by
                        rwa [mul_assoc, hkg, mul_assoc, hkg, hQg]
                      have h3 : d * (k / g) ≡ d₀ * (k / g) [MOD Q_t'] :=
                        Nat.ModEq.mul_right_cancel' hg_pos.ne' h2
                      exact Nat.ModEq.cancel_right_of_coprime hcop_kQ.symm h3
                    · intro hdmod
                      have hmul' : d * (k / g) ≡ d₀ * (k / g) [MOD Q_t'] :=
                        hdmod.mul_right (k / g)
                      have h2 : (d * (k / g)) * g ≡ (d₀ * (k / g)) * g [MOD Q_t' * g] := by
                        change (d * (k / g) * g) % (Q_t' * g) = (d₀ * (k / g) * g) % (Q_t' * g)
                        rw [Nat.mul_mod_mul_right, Nat.mul_mod_mul_right, hmul']
                      rwa [mul_assoc, hkg, mul_assoc, hkg, hQg] at h2
                  constructor
                  · rintro ⟨hIcc, hb2, hmod, hptd⟩
                    refine ⟨hIcc, ?_⟩
                    change d ≡ d₀ [MOD M]
                    rw [nat_modEq_lcm_iff]
                    have m1 : d ≡ d₀ [MOD B_step] := by
                      change d % B_step = d₀ % B_step
                      rw [Nat.mod_eq_zero_of_dvd ((hB_iff d).mp hb2),
                        Nat.mod_eq_zero_of_dvd hd₀B]
                    have m2 : d ≡ d₀ [MOD q] := by
                      change d % q = d₀ % q
                      rw [Nat.mod_eq_zero_of_dvd ((hq_iff d).mp hptd),
                        Nat.mod_eq_zero_of_dvd hd₀q]
                    exact ⟨nat_modEq_lcm_iff.mpr ⟨m1, m2⟩, hmod_iff.mp hmod⟩
                  · rintro ⟨hIcc, hMmod⟩
                    have m12 : d ≡ d₀ [MOD Nat.lcm B_step q] :=
                      Nat.ModEq.of_dvd (Nat.dvd_lcm_left _ _) hMmod
                    have m3 : d ≡ d₀ [MOD Q_t'] :=
                      Nat.ModEq.of_dvd (Nat.dvd_lcm_right _ _) hMmod
                    have m1 : d ≡ d₀ [MOD B_step] :=
                      Nat.ModEq.of_dvd (Nat.dvd_lcm_left _ _) m12
                    have m2 : d ≡ d₀ [MOD q] :=
                      Nat.ModEq.of_dvd (Nat.dvd_lcm_right _ _) m12
                    exact ⟨hIcc, (hB_iff d).mpr ((Nat.ModEq.dvd_iff m1 dvd_rfl).mpr hd₀B),
                      hmod_iff.mpr m3, (hq_iff d).mpr ((Nat.ModEq.dvd_iff m2 dvd_rfl).mpr hd₀q)⟩
                rw [hD_eq]
                refine (abs_sum_Icc_jacobiSym_mod_le hn_odd hn_sf hn3 hM1 hcop_Mn d₀ _ _).trans ?_
                have hsq_le : Real.sqrt (n : ℝ) ≤ Real.sqrt (N₂ : ℝ) :=
                  Real.sqrt_le_sqrt (by exact_mod_cast hn_le)
                have hlog_le : Real.log (n : ℝ) ≤ Real.log (N₂ : ℝ) :=
                  Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hn_le)
                have hlog_n_nn : 0 ≤ Real.log (n : ℝ) :=
                  Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ n))
                nlinarith [Real.sqrt_nonneg (n : ℝ)]
              · have hzero : ∀ d ∈ Dset k, (jacobiSym (d : ℤ) n : ℝ) = 0 := by
                  intro d hd
                  have hqd : q ∣ d := (hq_iff d).mp (Finset.mem_filter.mp hd).2.2.2
                  have hgcd_ne1 : Int.gcd (d : ℤ) n ≠ 1 := by
                    intro h1
                    have hcop_dn : Nat.Coprime d n := by simpa [Int.gcd, Nat.Coprime] using h1
                    exact hcop_qn (hcop_dn.coprime_dvd_left hqd)
                  have h0 : jacobiSym (d : ℤ) n = 0 :=
                    jacobiSym.eq_zero_iff.mpr ⟨by omega, hgcd_ne1⟩
                  simp [h0]
                rw [Finset.sum_eq_zero hzero, abs_zero]; positivity
            · have hzero : ∀ d ∈ Dset k, (jacobiSym (d : ℤ) n : ℝ) = 0 := by
                intro d hd
                have hBd : B_step ∣ d := (hB_iff d).mp (Finset.mem_filter.mp hd).2.1
                have hgcd_ne1 : Int.gcd (d : ℤ) n ≠ 1 := by
                  intro h1
                  have hcop_dn : Nat.Coprime d n := by simpa [Int.gcd, Nat.Coprime] using h1
                  exact hcop_Bn (hcop_dn.coprime_dvd_left hBd)
                have h0 : jacobiSym (d : ℤ) n = 0 :=
                  jacobiSym.eq_zero_iff.mpr ⟨by omega, hgcd_ne1⟩
                simp [h0]
              rw [Finset.sum_eq_zero hzero, abs_zero]; positivity
          calc |∑ k ∈ Kset, ∑ d ∈ Dset k, (jacobiSym (n : ℤ) d : ℝ)|
              ≤ ∑ k ∈ Kset, |∑ d ∈ Dset k, (jacobiSym (n : ℤ) d : ℝ)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _k ∈ Kset, (Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ))) :=
                Finset.sum_le_sum hterm_k
            _ = (Kset.card : ℝ) * (Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ))) := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ = ((T₂ / N₂ : ℕ) : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) := by
                have : Kset.card = T₂ / N₂ := by simp [Kset]
                rw [this]; ring
        calc |∑ b ∈ Finset.Icc 1 (min A₀ T₂), (μ b : ℝ) *
              ∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), gB t|
            ≤ ∑ b ∈ Finset.Icc 1 (min A₀ T₂),
              |(μ b : ℝ) * ∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), gB t| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _b ∈ Finset.Icc 1 (min A₀ T₂),
              (((T₂ / N₂ : ℕ) : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ))) :=
              Finset.sum_le_sum hterm_b
          _ = ((Finset.Icc 1 (min A₀ T₂)).card : ℝ) *
              (((T₂ / N₂ : ℕ) : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ))) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (A₀ : ℝ) * (((T₂ / N₂ : ℕ) : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ))) := by
              gcongr
              have : (Finset.Icc 1 (min A₀ T₂)).card ≤ A₀ := by rw [Nat.card_Icc]; omega
              exact_mod_cast this
          _ = (A₀ : ℝ) * ((T₂ / N₂ : ℕ) : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) := by
              ring
      -- Large `b > A₀` tail bounded trivially via `T₂ / b ^ 2 * Dmax`
      have hB_large : |∑ b ∈ Finset.Ioc A₀ T₂, (μ b : ℝ) *
            ∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), gB t| ≤
          (T₂ : ℝ) * Dmax / (A₀ : ℝ) := by
        have hterm_b : ∀ b ∈ Finset.Ioc A₀ T₂,
            |(μ b : ℝ) * ∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), gB t| ≤
              ((T₂ : ℝ) / ((b : ℝ) ^ 2)) * Dmax := by
          intro b hb
          have hb1 : 1 ≤ b := by have := (Finset.mem_Ioc.mp hb).1; omega
          have hμ_le : |(μ b : ℝ)| ≤ 1 := by
            have : |μ b| ≤ 1 := by
              by_cases hsf : Squarefree b
              · rw [ArithmeticFunction.moebius_apply_of_squarefree hsf]; simp
              · rw [ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsf]; simp
            exact_mod_cast this
          rw [abs_mul]
          refine (mul_le_mul_of_nonneg_right hμ_le (abs_nonneg _)).trans ?_
          rw [one_mul]
          have hcard_t : ((T_all.filter (fun t ↦ b ^ 2 ∣ t)).card : ℝ) ≤
              (T₂ : ℝ) / ((b : ℝ) ^ 2) := by
            have hsub : T_all.filter (fun t ↦ b ^ 2 ∣ t) ⊆
                (Finset.Icc 1 (T₂ / b ^ 2)).image (fun k ↦ b ^ 2 * k) := by
              intro t ht
              simp only [T_all, Finset.mem_filter, Finset.mem_Icc] at ht
              obtain ⟨k, rfl⟩ := ht.2
              exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
                ⟨by nlinarith, (Nat.le_div_iff_mul_le (pow_pos hb1 2)).mpr (by linarith)⟩, rfl⟩
            have hle : (T_all.filter (fun t ↦ b ^ 2 ∣ t)).card ≤ T₂ / b ^ 2 :=
              (Finset.card_le_card hsub).trans (Finset.card_image_le.trans (by simp))
            have hcast : ((T_all.filter (fun t ↦ b ^ 2 ∣ t)).card : ℝ) ≤
                ((T₂ / b ^ 2 : ℕ) : ℝ) := by
              exact_mod_cast hle
            refine hcast.trans ?_
            rw [le_div_iff₀ (by positivity)]
            exact_mod_cast Nat.div_mul_le_self T₂ (b ^ 2)
          calc |∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), gB t|
              ≤ ∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), |gB t| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ _t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), Dmax := by
                refine Finset.sum_le_sum fun t ht ↦ ?_
                have htIcc := Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).1
                calc |gB t| ≤ ∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ N₂ < d),
                      |(jacobiSym (n : ℤ) d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
                  _ ≤ ∑ _d ∈ (t.divisors.erase 1).filter (fun d ↦ N₂ < d), (1 : ℝ) := by
                      refine Finset.sum_le_sum fun d _ ↦ ?_
                      rcases jacobiSym.trichotomy (n : ℤ) d with h | h | h <;> simp [h]
                  _ = (((t.divisors.erase 1).filter (fun d ↦ N₂ < d)).card : ℝ) := by simp
                  _ ≤ (t.divisors.card : ℝ) := by
                      exact_mod_cast (Finset.card_filter_le _ _).trans Finset.card_erase_le
                  _ ≤ Dmax := hDdiv t (Finset.mem_Icc.mpr ⟨by omega, htIcc.2⟩)
            _ = ((T_all.filter (fun t ↦ b ^ 2 ∣ t)).card : ℝ) * Dmax := by
                rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ ((T₂ : ℝ) / ((b : ℝ) ^ 2)) * Dmax := by gcongr
        calc |∑ b ∈ Finset.Ioc A₀ T₂, (μ b : ℝ) *
              ∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), gB t|
            ≤ ∑ b ∈ Finset.Ioc A₀ T₂,
              |(μ b : ℝ) * ∑ t ∈ T_all.filter (fun t ↦ b ^ 2 ∣ t), gB t| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ b ∈ Finset.Ioc A₀ T₂, ((T₂ : ℝ) / ((b : ℝ) ^ 2)) * Dmax :=
              Finset.sum_le_sum hterm_b
          _ = (T₂ : ℝ) * Dmax * ∑ b ∈ Finset.Ioc A₀ T₂, (1 : ℝ) / ((b : ℝ) ^ 2) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ ↦ by ring
          _ ≤ (T₂ : ℝ) * Dmax * (1 / (A₀ : ℝ)) := by gcongr; exact sum_inv_sq_tail_le hA₀ T₂
          _ = (T₂ : ℝ) * Dmax / (A₀ : ℝ) := by ring
      change |∑ t ∈ T_sub, gB t| ≤ _
      rw [hmoeb]
      exact (abs_add_le _ _).trans (add_le_add hB_small hB_large)
    have hN_card : (N_sub.card : ℝ) ≤ (N₂ : ℝ) := by
      have : N_sub.card ≤ N₂ := (Finset.card_filter_le _ _).trans (by rw [Nat.card_Icc]; omega)
      exact_mod_cast this
    have hmul_div : (N₂ : ℝ) * ((T₂ / N₂ : ℕ) : ℝ) ≤ (T₂ : ℝ) := by
      exact_mod_cast Nat.mul_div_le T₂ N₂
    calc |SumB|
        ≤ ∑ n ∈ N_sub, |∑ t ∈ T_sub, ∑ d ∈ (t.divisors.erase 1).filter (fun d ↦ N₂ < d),
            (jacobiSym (n : ℤ) d : ℝ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _n ∈ N_sub,
            ((A₀ : ℝ) * ((T₂ / N₂ : ℕ) : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) +
            (T₂ : ℝ) * Dmax / (A₀ : ℝ)) := Finset.sum_le_sum hinner_n
      _ = (N_sub.card : ℝ) *
            ((A₀ : ℝ) * ((T₂ / N₂ : ℕ) : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) +
            (T₂ : ℝ) * Dmax / (A₀ : ℝ)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (N₂ : ℝ) *
            ((A₀ : ℝ) * ((T₂ / N₂ : ℕ) : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) +
            (T₂ : ℝ) * Dmax / (A₀ : ℝ)) := by gcongr
      _ = (A₀ : ℝ) * ((N₂ : ℝ) * ((T₂ / N₂ : ℕ) : ℝ)) * Real.sqrt (N₂ : ℝ) *
            (1 + Real.log (N₂ : ℝ)) + (N₂ : ℝ) * (T₂ : ℝ) * Dmax / (A₀ : ℝ) := by ring
      _ ≤ (A₀ : ℝ) * (T₂ : ℝ) * Real.sqrt (N₂ : ℝ) * (1 + Real.log (N₂ : ℝ)) +
            (N₂ : ℝ) * (T₂ : ℝ) * Dmax / (A₀ : ℝ) := by gcongr
  rw [hsplit]
  exact ((abs_add_le SumA SumB).trans (add_le_add hCaseA hCaseB)).trans_eq (by ring)

end PaperLib.NumberTheory.ClassFieldHecke
