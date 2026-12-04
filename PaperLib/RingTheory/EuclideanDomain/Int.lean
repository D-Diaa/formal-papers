/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.EuclideanDomain.MinimalEuclideanFunction
public import PaperLib.RingTheory.EuclideanDomain.MotzkinSet

import Mathlib.Data.Int.Interval
import Mathlib.Data.ZMod.Basic

/-!
# Motzkin's Minimal Euclidean Function and Filtration on the Integers

This module evaluates Motzkin's minimal Euclidean function $\phi_{\mathbb{Z}}$ and Motzkin's
derived filtration $(R_n(\mathbb{Z}))_{n \in \mathbb{N}}$ on the ring of integers $\mathbb{Z}$
under the standard convention $\lfloor \log_2 0 \rfloor = 0$ (`Nat.log2 0 = 0`):

- **Centered Euclidean division and upper bound**: least-absolute-remainder division on
  $\mathbb{Z}$ producing remainders with $2 \lvert r \rvert \le \lvert b \rvert$
  (`PaperLib.EuclideanDomain.exists_centered_div_mod_int`), verification that
  $x \mapsto \lfloor \log_2 \lvert x \rvert \rfloor$ is a Euclidean function on $\mathbb{Z}$
  (`PaperLib.EuclideanDomain.isEuclideanFunction_int_log2_natAbs`), and the upper bound
  $\phi_{\mathbb{Z}}(x) \le \lfloor \log_2 \lvert x \rvert \rfloor$
  (`PaperLib.EuclideanDomain.minimalEuclideanFunction_int_le_log2`).
- **Residue-counting lower bound**: pigeonhole bound showing that if every integer admits a
  remainder $r$ modulo $b \ne 0$ with $\lvert r \rvert < 2^n$, then surjectivity onto
  $\mathbb{Z}/\lvert b \rvert\mathbb{Z}$ forces $\lvert b \rvert < 2^{n+1}$
  (`PaperLib.EuclideanDomain.natAbs_lt_two_pow_succ_of_forall_div_mod`), inductive propagation from
  $\phi_{\mathbb{Z}}(b) \le n$ to $\lvert b \rvert < 2^{n+1}$
  (`PaperLib.EuclideanDomain.natAbs_lt_two_pow_succ_of_minimalEuclideanFunction_int_le`), and the
  matching lower bound $\lfloor \log_2 \lvert x \rvert \rfloor \le \phi_{\mathbb{Z}}(x)$
  (`PaperLib.EuclideanDomain.log2_le_minimalEuclideanFunction_int`).
- **Exact evaluations on $\mathbb{Z}$**: Motzkin's binary logarithm formula
  $\phi_{\mathbb{Z}}(x) = \lfloor \log_2 \lvert x \rvert \rfloor$
  (`PaperLib.EuclideanDomain.minimalEuclideanFunction_int_eq_log2`) and exact identification of
  every stage of Motzkin's filtration $R_n(\mathbb{Z}) = \{x \in \mathbb{Z} \mid \lvert x \rvert <
  2^n\}$ (`PaperLib.EuclideanDomain.mem_motzkinSet_int_iff`).

All results are proved unconditionally under standard Lean axioms.

## Main results

- `PaperLib.EuclideanDomain.exists_centered_div_mod_int`: centered division $a = q b + r$ with
  $2 \lvert r \rvert \le \lvert b \rvert$ for $b \ne 0$ in $\mathbb{Z}$.
- `PaperLib.EuclideanDomain.isEuclideanFunction_int_log2_natAbs`: the binary logarithm
  $x \mapsto \lfloor \log_2 \lvert x \rvert \rfloor$ is a Euclidean function on $\mathbb{Z}$.
- `PaperLib.EuclideanDomain.minimalEuclideanFunction_int_le_log2`: upper bound
  $\phi_{\mathbb{Z}}(x) \le \lfloor \log_2 \lvert x \rvert \rfloor$ on $\mathbb{Z}$.
- `PaperLib.EuclideanDomain.natAbs_lt_two_pow_succ_of_forall_div_mod`: residue-counting bound
  $\lvert b \rvert < 2^{n+1}$ when remainders of magnitude $< 2^n$ cover $\mathbb{Z}$ modulo
  $b \ne 0$.
- `PaperLib.EuclideanDomain.natAbs_lt_two_pow_succ_of_minimalEuclideanFunction_int_le`,
  `PaperLib.EuclideanDomain.log2_le_minimalEuclideanFunction_int`: lower bound
  $\lfloor \log_2 \lvert x \rvert \rfloor \le \phi_{\mathbb{Z}}(x)$ on $\mathbb{Z}$.
- `PaperLib.EuclideanDomain.minimalEuclideanFunction_int_eq_log2`: Motzkin's formula
  $\phi_{\mathbb{Z}}(x) = \lfloor \log_2 \lvert x \rvert \rfloor$ for all $x \in \mathbb{Z}$.
- `PaperLib.EuclideanDomain.mem_motzkinSet_int_iff`: characterization
  $x \in R_n(\mathbb{Z}) \iff \lvert x \rvert < 2^n$ for all $n \in \mathbb{N}$ and
  $x \in \mathbb{Z}$.

## References

* [T. Motzkin, *The Euclidean algorithm*][MR32592] (1949), Bulletin of the American Mathematical
  Society 55, 1142--1146, doi:10.1090/S0002-9904-1949-09344-8, MR32592.

## Tags

Euclidean domain, minimal Euclidean function, Motzkin filtration, integers, binary logarithm
-/

public section

open EuclideanDomain (IsEuclideanFunction isEuclideanFunction_iff_forall
  exists_isEuclideanFunction_int minimalEuclideanFunction minimalEuclideanFunction_le
  minimalEuclideanFunction_le_iff motzkinSet mem_motzkinSet_zero_iff mem_motzkinSet_succ_iff)

namespace PaperLib.EuclideanDomain

/-- Centered Euclidean division on $\mathbb{Z}$: for every dividend $a \in \mathbb{Z}$ and every
nonzero divisor $b \in \mathbb{Z} \setminus \{0\}$, there exist $q, r \in \mathbb{Z}$ such that
$a = q b + r$ and $2 \lvert r \rvert \le \lvert b \rvert$. -/
theorem exists_centered_div_mod_int (a : ℤ) {b : ℤ} (hb : b ≠ 0) :
    ∃ q r : ℤ, a = q * b + r ∧ 2 * r.natAbs ≤ b.natAbs := by
  have := Int.emod_nonneg a hb
  have := Int.emod_lt a hb
  have := Int.ediv_mul_add_emod a b
  by_cases hle : 2 * (a % b) ≤ b.natAbs
  · exact ⟨a / b, a % b, by omega⟩
  · by_cases hbpos : 0 < b
    · refine ⟨a / b + 1, a % b - b, ?_, by omega⟩
      rw [add_one_mul]
      omega
    · refine ⟨a / b - 1, a % b + b, ?_, by omega⟩
      rw [sub_one_mul]
      omega

/-- The truncated binary logarithm $x \mapsto \lfloor \log_2 \lvert x \rvert \rfloor$ (`Nat.log2`
composed with `Int.natAbs`, with $\lfloor \log_2 0 \rfloor = 0$) is a Euclidean function on
$\mathbb{Z}$. -/
theorem isEuclideanFunction_int_log2_natAbs :
    IsEuclideanFunction (fun x : ℤ ↦ Nat.log2 x.natAbs) := by
  rw [isEuclideanFunction_iff_forall]
  intro a b hb
  obtain ⟨q, r, hqr, hr⟩ := exists_centered_div_mod_int a hb
  refine ⟨q, r, hqr, ?_⟩
  rcases eq_or_ne r 0 with rfl | hr0
  · exact Or.inl rfl
  · right
    rw [Nat.log2_lt (Int.natAbs_ne_zero.mpr hr0)]
    have hlt : b.natAbs < 2 ^ (Nat.log2 b.natAbs + 1) :=
      (Nat.log2_lt (Int.natAbs_ne_zero.mpr hb)).mp (Nat.lt_succ_self _)
    rw [Nat.pow_succ] at hlt
    omega

/-- Upper bound in Motzkin's formula on $\mathbb{Z}$: for every integer $x \in \mathbb{Z}$,
$\phi_{\mathbb{Z}}(x) \le \lfloor \log_2 \lvert x \rvert \rfloor$ (with the convention
$\lfloor \log_2 0 \rfloor = 0$). -/
theorem minimalEuclideanFunction_int_le_log2 (x : ℤ) :
    minimalEuclideanFunction ℤ x ≤ Nat.log2 x.natAbs :=
  minimalEuclideanFunction_le isEuclideanFunction_int_log2_natAbs x

/-- If every integer $a \in \mathbb{Z}$ admits a division $a = q b + r$ modulo a nonzero integer
$b \in \mathbb{Z} \setminus \{0\}$ with remainder satisfying $\lvert r \rvert < 2^n$, then
counting residue classes in $\mathbb{Z}/\lvert b \rvert\mathbb{Z}$ yields
$\lvert b \rvert < 2^{n+1}$. -/
theorem natAbs_lt_two_pow_succ_of_forall_div_mod {b : ℤ} (hb : b ≠ 0) (n : ℕ)
    (hsurj : ∀ a : ℤ, ∃ q r : ℤ, a = q * b + r ∧ r.natAbs < 2 ^ n) :
    b.natAbs < 2 ^ (n + 1) := by
  have : NeZero b.natAbs := ⟨Int.natAbs_ne_zero.mpr hb⟩
  let m : ℕ := 2 ^ n
  let S : Finset ℤ := Finset.Icc (-(m : ℤ) + 1) ((m : ℤ) - 1)
  have himg : S.image (Int.castRingHom (ZMod b.natAbs)) = Finset.univ := by
    refine Finset.eq_univ_iff_forall.mpr fun x ↦ ?_
    obtain ⟨q, r, hqr, hr⟩ := hsurj x.val
    rw [Finset.mem_image]
    refine ⟨r, ?_, ?_⟩
    · rw [Finset.mem_Icc]
      dsimp only [m]
      omega
    · have hqb : (b : ZMod b.natAbs) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd b b.natAbs).mpr
          (Int.natCast_dvd.mpr (dvd_refl b.natAbs))
      calc (Int.castRingHom (ZMod b.natAbs)) r
          = (r : ZMod b.natAbs) := rfl
        _ = (q : ZMod b.natAbs) * (b : ZMod b.natAbs) + (r : ZMod b.natAbs) := by
            rw [hqb, mul_zero, zero_add]
        _ = ((q * b + r : ℤ) : ZMod b.natAbs) := by rw [Int.cast_add, Int.cast_mul]
        _ = ((x.val : ℤ) : ZMod b.natAbs) := by rw [← hqr]
        _ = (x.val : ZMod b.natAbs) := Int.cast_natCast x.val
        _ = x := ZMod.natCast_zmod_val x
  have : b.natAbs ≤ S.card := by
    calc b.natAbs = Fintype.card (ZMod b.natAbs) := (ZMod.card b.natAbs).symm
      _ = (Finset.univ : Finset (ZMod b.natAbs)).card := rfl
      _ = (S.image (Int.castRingHom (ZMod b.natAbs))).card := by rw [himg]
      _ ≤ S.card := Finset.card_image_le
  have : 1 ≤ m := Nat.one_le_two_pow
  have : S.card = 2 * m - 1 := by
    rw [Int.card_Icc]
    omega
  have : 2 ^ (n + 1) = m * 2 := Nat.pow_succ 2 n
  omega

/-- For any $n \in \mathbb{N}$ and any nonzero integer $b \in \mathbb{Z} \setminus \{0\}$, if
$\phi_{\mathbb{Z}}(b) \le n$, then $\lvert b \rvert < 2^{n+1}$. -/
theorem natAbs_lt_two_pow_succ_of_minimalEuclideanFunction_int_le (n : ℕ) {b : ℤ} (hb : b ≠ 0)
    (hle : minimalEuclideanFunction ℤ b ≤ n) : b.natAbs < 2 ^ (n + 1) := by
  induction n using Nat.strong_induction_on generalizing b with
  | ind n ih =>
    rw [minimalEuclideanFunction_le_iff exists_isEuclideanFunction_int hb n] at hle
    refine natAbs_lt_two_pow_succ_of_forall_div_mod hb n fun a ↦ ?_
    obtain ⟨q, r, hqr, hr⟩ := hle a
    refine ⟨q, r, hqr, ?_⟩
    rcases eq_or_ne r 0 with rfl | hr0
    · exact Nat.two_pow_pos n
    · have hrlt : minimalEuclideanFunction ℤ r < n := hr.resolve_left hr0
      have hlt := ih (minimalEuclideanFunction ℤ r) hrlt hr0 le_rfl
      have hmono : 2 ^ (minimalEuclideanFunction ℤ r + 1) ≤ 2 ^ n :=
        Nat.pow_le_pow_right (by decide) hrlt
      exact lt_of_lt_of_le hlt hmono

/-- Lower bound in Motzkin's formula on $\mathbb{Z}$: for every integer $x \in \mathbb{Z}$,
$\lfloor \log_2 \lvert x \rvert \rfloor \le \phi_{\mathbb{Z}}(x)$ (with the convention
$\lfloor \log_2 0 \rfloor = 0$). -/
theorem log2_le_minimalEuclideanFunction_int (x : ℤ) :
    Nat.log2 x.natAbs ≤ minimalEuclideanFunction ℤ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [Int.natAbs_zero, Nat.log2_zero]
    exact Nat.zero_le _
  · have hlt := natAbs_lt_two_pow_succ_of_minimalEuclideanFunction_int_le
      (minimalEuclideanFunction ℤ x) hx le_rfl
    have hlog : Nat.log2 x.natAbs < minimalEuclideanFunction ℤ x + 1 :=
      (Nat.log2_lt (Int.natAbs_ne_zero.mpr hx)).mpr hlt
    exact Nat.lt_succ_iff.mp hlog

/-- **Motzkin's Binary Logarithm Formula on $\mathbb{Z}$**: for every integer $x \in \mathbb{Z}$,
Motzkin's minimal Euclidean function evaluates to
$\phi_{\mathbb{Z}}(x) = \lfloor \log_2 \lvert x \rvert \rfloor$ (with
$\lfloor \log_2 0 \rfloor = 0$). -/
@[simp]
theorem minimalEuclideanFunction_int_eq_log2 (x : ℤ) :
    minimalEuclideanFunction ℤ x = Nat.log2 x.natAbs :=
  le_antisymm (minimalEuclideanFunction_int_le_log2 x) (log2_le_minimalEuclideanFunction_int x)

/-- Exact evaluation of Motzkin's filtration on $\mathbb{Z}$: for every $n \in \mathbb{N}$ and
every $x \in \mathbb{Z}$, `x ∈ motzkinSet ℤ n` if and only if $\lvert x \rvert < 2^n$. -/
theorem mem_motzkinSet_int_iff (n : ℕ) (x : ℤ) : x ∈ motzkinSet ℤ n ↔ x.natAbs < 2 ^ n := by
  induction n generalizing x with
  | zero =>
    rw [mem_motzkinSet_zero_iff]
    omega
  | succ m ih =>
    rw [mem_motzkinSet_succ_iff]
    rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨fun _ ↦ Nat.two_pow_pos (m + 1), fun _ ↦ Or.inl rfl⟩
    · refine ⟨fun hdiv ↦ ?_, fun hlt ↦ Or.inr fun a ↦ ?_⟩
      · refine natAbs_lt_two_pow_succ_of_forall_div_mod hx m fun a ↦ ?_
        obtain ⟨q, r, hr, hqr⟩ := hdiv.resolve_left hx a
        exact ⟨q, r, hqr, (ih r).mp hr⟩
      · obtain ⟨q, r, hqr, hr⟩ := exists_centered_div_mod_int a hx
        have := Nat.pow_succ 2 m
        have hr_lt : r.natAbs < 2 ^ m := by omega
        exact ⟨q, r, (ih r).mpr hr_lt, hqr⟩

section IntWitnesses

-- Concrete sanity witnesses on `ℤ`: $\phi_{\mathbb{Z}}(3) = 1$, $3 \in R_2(\mathbb{Z})$,
-- and $4 \notin R_2(\mathbb{Z})$.
example : minimalEuclideanFunction ℤ 3 = 1 := by
  rw [minimalEuclideanFunction_int_eq_log2]
  decide

example : (3 : ℤ) ∈ motzkinSet ℤ 2 :=
  (mem_motzkinSet_int_iff 2 3).mpr (by decide)

example : (4 : ℤ) ∉ motzkinSet ℤ 2 := by
  rw [mem_motzkinSet_int_iff]
  decide

end IntWitnesses

end PaperLib.EuclideanDomain
