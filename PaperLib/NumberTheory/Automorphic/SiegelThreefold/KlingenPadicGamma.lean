/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms

import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Padics.MahlerBasis
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Morita's $p$-Adic Gamma Function, Boyarsky's Identity, and $\Gamma_p'(0)$

Textbook construction of Morita's $p$-adic Gamma function $\Gamma_p : \mathbb{Z}_p \to
\mathbb{Z}_p^\times$, the Dwork exponential valuation bound via Artin–Hasse integrality,
and Boyarsky's universal series identity for $\Gamma_p$, proved unconditionally under standard
Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`):

1. **Morita's $p$-Adic Gamma Function**: discrete $\Gamma_p^{\mathrm{nat}}$ (`gkGammaNat`),
   canonical residue $R(x) \in \{1, \dots, p\}$ (`gkResidueModP`), continuous extension
   $\Gamma_p : \mathbb{Z}_p \to \mathbb{Z}_p^\times$ (`gkPadicGamma`, `gkPadicGammaUnit`),
   continuity and $1$-Lipschitz estimate, functional equation
   $\Gamma_p(x + 1) = -x \Gamma_p(x)$ ($p \nmid x$) and $-\Gamma_p(x)$ ($p \mid x$), and
   reflection identity $\Gamma_p(x) \Gamma_p(1 - x) = (-1)^{R(x)}$ (`gkPadicGamma_props`).
2. **Dwork Exponential & Boyarsky Universal Identity**: Dwork coefficients $a_n$
   (`gkDworkCoeff`, `gkDworkCoeff_succ`), Artin–Hasse integrality and exact valuation bound
   $\|a_n\|_p \le p^{\frac{2 p - 1}{p^2 (p - 1)} n}$ (`gkDworkCoeff_norm_le`), and Boyarsky's
   identity (`gkBoyarsky_identity`):
   $\sum_{p m \ge r} a_{p m - r} p^m (y)_m = p y \Gamma_p(r + p y)$ ($1 \le r < p$) and
   $\Gamma_p(p y)$ ($r = 0$).

## References

* Y. Morita, *A $p$-adic analogue of the $\Gamma$-function*, J. Fac. Sci. Univ. Tokyo **22**
  (1975), 255–266.
* M. Boyarsky, *$p$-adic gamma functions and Dwork cohomology*, Trans. Amer. Math. Soc. **257**
  (1980), 359–369.
* N. Koblitz, *$p$-adic Numbers, $p$-adic Analysis, and Zeta-Functions*, 2nd ed., GTM **58**,
  Springer, 1984, Chapter II.
* L. C. Washington, *Introduction to Cyclotomic Fields*, 2nd ed., GTM **83**, Springer, 1997,
  Chapter 14.
-/

public section

noncomputable section

open Filter Finset Topology
open scoped BigOperators Polynomial PowerSeries

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 0. Local Ultrametric, Approximation, and Power-Series ODE Helpers -/

section Helpers

private lemma ultra_sub_le {E : Type*} [SeminormedAddCommGroup E] [IsUltrametricDist E]
    (x y : E) : ‖x - y‖ ≤ max ‖x‖ ‖y‖ := by
  rw [sub_eq_add_neg]; simpa [norm_neg] using IsUltrametricDist.norm_add_le_max x (-y)

private lemma norm_sub_appr_le {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (k : ℕ) :
    ‖x - (x.appr k : ℤ_[p])‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  rw [PadicInt.norm_le_pow_iff_mem_span_pow]; exact PadicInt.appr_spec k x

private lemma tendsto_appr {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) :
    Tendsto (fun k ↦ (x.appr k : ℤ_[p])) atTop (𝓝 x) := by
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt (p := p) hε
  refine ⟨N, fun k hk ↦ ?_⟩
  rw [dist_eq_norm, norm_sub_rev]
  exact ((norm_sub_appr_le x k).trans
    (zpow_le_zpow_right₀ (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega))).trans_lt hN

private def psXDeriv {R : Type*} [CommSemiring R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ (n : R) * PowerSeries.coeff n F

private lemma psXDeriv_mul {R : Type*} [CommRing R] (F G : PowerSeries R) :
    psXDeriv (F * G) = psXDeriv F * G + F * psXDeriv G := by
  ext n
  simp only [psXDeriv, PowerSeries.coeff_mk, map_add, PowerSeries.coeff_mul]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  rw [mem_antidiagonal] at hx; rw [← hx]; push_cast; ring

private lemma psXDeriv_pow {R : Type*} [CommRing R] (F : PowerSeries R) (m : ℕ) :
    psXDeriv (F ^ m) = PowerSeries.C (m : R) * (F ^ (m - 1) * psXDeriv F) := by
  induction m with
  | zero => ext n; rcases n with _ | k <;> simp [psXDeriv]
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    · rw [pow_succ, psXDeriv_mul, ih, Nat.add_sub_cancel,
        show PowerSeries.C (k : R) * (F ^ (k - 1) * psXDeriv F) * F =
          PowerSeries.C (k : R) * (F ^ k * psXDeriv F) by
          rw [mul_assoc, mul_right_comm (F ^ (k - 1)), ← pow_succ, Nat.sub_add_cancel hk],
        Nat.cast_succ, map_add, map_one]; ring

private lemma psXDeriv_ode_unique {R : Type*} [Field R] [CharZero R] (U A B : PowerSeries R)
    (h0 : PowerSeries.coeff 0 A = PowerSeries.coeff 0 B)
    (hU0 : PowerSeries.coeff 0 U = 0)
    (hA : psXDeriv A = U * A) (hB : psXDeriv B = U * B) : A = B := by
  ext n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hpos
    · exact h0
    · have hcA := congrArg (PowerSeries.coeff n) hA
      have hcB := congrArg (PowerSeries.coeff n) hB
      simp only [psXDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hcA hcB
      have hsum : ∑ x ∈ antidiagonal n, PowerSeries.coeff x.1 U * PowerSeries.coeff x.2 A =
          ∑ x ∈ antidiagonal n, PowerSeries.coeff x.1 U * PowerSeries.coeff x.2 B :=
        Finset.sum_congr rfl fun x hx ↦ by
          rw [mem_antidiagonal] at hx
          rcases Nat.eq_zero_or_pos x.1 with h1 | h1
          · rw [h1, hU0, zero_mul, zero_mul]
          · rw [ih x.2 (by omega)]
      exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr hpos.ne') (hcA.trans (hsum.trans hcB.symm))

private def psExpand (p : ℕ) {R : Type*} [CommRing R] (F : PowerSeries R) : PowerSeries R :=
  PowerSeries.mk fun n ↦ if p ∣ n then PowerSeries.coeff (n / p) F else 0

private lemma psExpand_mul (p : ℕ) (hp : 0 < p) {R : Type*} [CommRing R]
    (F G : PowerSeries R) : psExpand p (F * G) = psExpand p F * psExpand p G := by
  ext n; simp only [psExpand, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [ite_eq_left (dvd_mul_right p m), Nat.mul_div_right m hp,
      ← Finset.sum_filter_add_sum_filter_not (antidiagonal (p * m))
        (fun x ↦ p ∣ x.1 ∧ p ∣ x.2)]
    have hz : ∑ x ∈ (antidiagonal (p * m)).filter (fun x ↦ ¬(p ∣ x.1 ∧ p ∣ x.2)),
        (if p ∣ x.1 then PowerSeries.coeff (x.1 / p) F else 0) *
        (if p ∣ x.2 then PowerSeries.coeff (x.2 / p) G else 0) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        by_cases h1 : p ∣ x.1
        · rw [ite_eq_right (fun h ↦ (mem_filter.mp hx).2 ⟨h1, h⟩), mul_zero]
        · rw [ite_eq_right h1, zero_mul]
    rw [hz, add_zero]
    refine Finset.sum_bij (fun x _ ↦ (p * x.1, p * x.2))
      (fun x hx ↦ mem_filter.mpr ⟨mem_antidiagonal.mpr (by
        rw [mem_antidiagonal] at hx; rw [← mul_add, hx]), dvd_mul_right p _, dvd_mul_right p _⟩)
      (fun _ _ _ _ h ↦ Prod.ext (Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.fst h))
        (Nat.eq_of_mul_eq_mul_left hp (congrArg Prod.snd h)))
      (fun y hy ↦ by
        simp only [mem_filter, mem_antidiagonal] at hy
        obtain ⟨a, ha⟩ := hy.2.1; obtain ⟨b, hb⟩ := hy.2.2
        exact ⟨(a, b), mem_antidiagonal.mpr (Nat.eq_of_mul_eq_mul_left hp (by
          rw [mul_add, ← ha, ← hb, hy.1])), Prod.ext ha.symm hb.symm⟩)
      (fun _ _ ↦ by simp [Nat.mul_div_right _ hp])
  · rw [ite_eq_right hd]; symm
    refine Finset.sum_eq_zero fun x hx ↦ ?_
    rw [mem_antidiagonal] at hx
    by_cases h1 : p ∣ x.1
    · rw [ite_eq_right (fun h2 ↦ hd (hx ▸ dvd_add h1 h2)), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

private lemma psXDeriv_expand (p : ℕ) (hp : 0 < p) {R : Type*} [CommRing R] (F : PowerSeries R) :
    psXDeriv (psExpand p F) = PowerSeries.C (p : R) * psExpand p (psXDeriv F) := by
  ext n; simp only [psXDeriv, psExpand, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
  by_cases hd : p ∣ n
  · obtain ⟨m, rfl⟩ := hd
    rw [ite_eq_left (dvd_mul_right p m), ite_eq_left (dvd_mul_right p m),
      Nat.mul_div_right m hp]; push_cast; ring
  · rw [ite_eq_right hd, ite_eq_right hd, mul_zero, mul_zero]

private lemma poly_sum_pow_char {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    {ι : Type*} (s : Finset ι) (f : ι → R) :
    (∑ i ∈ s, f i) ^ p = ∑ i ∈ s, (f i) ^ p := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [(Fact.out : p.Prime).ne_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, add_pow_char, ih, Finset.sum_insert ha]

/-- Rising factorial $(y)_m = y(y + 1)\cdots(y + m - 1)$ in $\mathbb{Q}_p$. -/
def gkRisingFac {p : ℕ} [Fact p.Prime] (y : ℚ_[p]) : ℕ → ℚ_[p]
  | 0 => 1
  | m + 1 => gkRisingFac y m * (y + (m : ℚ_[p]))

/-- Recurrence $(y)_{m + 1} = (y)_m (y + m)$ for `gkRisingFac`. -/
@[simp] theorem gkRisingFac_succ {p : ℕ} [Fact p.Prime] (y : ℚ_[p]) (m : ℕ) :
    gkRisingFac y (m + 1) = gkRisingFac y m * (y + (m : ℚ_[p])) := by
  conv_lhs => unfold gkRisingFac

/-- Shift identity $(y)_{m + 1} = y (y + 1)_m$ for `gkRisingFac`. -/
theorem gkRisingFac_shift {p : ℕ} [Fact p.Prime] (y : ℚ_[p]) (m : ℕ) :
    gkRisingFac y (m + 1) = y * gkRisingFac (y + 1) m := by
  induction m with
  | zero => simp [gkRisingFac]
  | succ k ih => rw [gkRisingFac_succ, ih, gkRisingFac_succ, Nat.cast_succ]; ring

/-- Base value $(y)_0 = 1$ for `gkRisingFac`. -/
@[simp] theorem gkRisingFac_zero {p : ℕ} [Fact p.Prime] (y : ℚ_[p]) : gkRisingFac y 0 = 1 := by
  unfold gkRisingFac; rfl

private lemma gkRisingFac_norm_le_one {p : ℕ} [Fact p.Prime] {y : ℚ_[p]}
    (hy : ‖y‖ ≤ 1) (m : ℕ) : ‖gkRisingFac y m‖ ≤ 1 := by
  induction m with
  | zero => simp [gkRisingFac]
  | succ k ih =>
    rw [gkRisingFac_succ, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) ih).trans
      ((IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le hy (PadicInt.norm_le_one (k : ℤ_[p]))))

private lemma gkRisingFac_continuous (p : ℕ) [Fact p.Prime] (m : ℕ) :
    Continuous fun y : ℤ_[p] ↦ gkRisingFac (y : ℚ_[p]) m := by
  induction m with
  | zero => simpa [gkRisingFac] using continuous_const
  | succ k ih =>
    simp_rw [gkRisingFac_succ]
    exact ih.mul (PadicInt.isOpenEmbedding_coe.continuous.add continuous_const)

end Helpers

/-! ### 1. Morita's $p$-Adic Gamma Function $\Gamma_p : \mathbb{Z}_p \to \mathbb{Z}_p^\times$ -/

section MoritaGamma

/-- Discrete Morita $p$-adic Gamma value on $\mathbb{N}$:
$\Gamma_p^{\mathrm{nat}}(n) = (-1)^n \prod_{1 \le j < n,\, p \nmid j} j \in \mathbb{Z}_p$. -/
def gkGammaNat (p n : ℕ) [Fact p.Prime] : ℤ_[p] :=
  (-1 : ℤ_[p]) ^ n * ∏ j ∈ (Ico 1 n).filter (fun j ↦ ¬p ∣ j), (j : ℤ_[p])

/-- Unfolding formula for `gkGammaNat`. -/
theorem gkGammaNat_eq (p n : ℕ) [Fact p.Prime] :
    gkGammaNat p n =
      (-1 : ℤ_[p]) ^ n * ∏ j ∈ (Ico 1 n).filter (fun j ↦ ¬p ∣ j), (j : ℤ_[p]) := by
  unfold gkGammaNat; rfl

/-- Canonical residue $R(x) \in \{1, \dots, p\}$ of $x \in \mathbb{Z}_p$ modulo $p$, appearing in
Morita's reflection formula $\Gamma_p(x)\Gamma_p(1 - x) = (-1)^{R(x)}$. -/
def gkResidueModP (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℕ :=
  let r := (PadicInt.toZMod x).val
  if r = 0 then p else r

/-- Unfolding formula for `gkResidueModP`. -/
theorem gkResidueModP_eq (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    gkResidueModP p x =
      if (PadicInt.toZMod x).val = 0 then p else (PadicInt.toZMod x).val := by
  unfold gkResidueModP; rfl

/-- **Morita's $p$-Adic Gamma Function** $\Gamma_p : \mathbb{Z}_p \to \mathbb{Z}_p$, obtained by
continuous extension of `gkGammaNat` along $x.\mathrm{appr}(k) \to x$. -/
def gkPadicGamma (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℤ_[p] :=
  limUnder atTop (fun k ↦ gkGammaNat p (x.appr k))

private lemma zmod_pow_sq_eq_one_iff {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (u : (ZMod (p ^ k))ˣ) : u ^ 2 = 1 ↔ u = 1 ∨ u = -1 := by
  have hp : p.Prime := Fact.out
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  refine ⟨fun h ↦ ?_, fun h ↦ by rcases h with rfl | rfl <;> simp⟩
  have h0 : ((u : ZMod (p ^ k)) - 1) * ((u : ZMod (p ^ k)) + 1) = 0 := by
    have : (u : ZMod (p ^ k)) ^ 2 = 1 := by simpa using congrArg Units.val h
    linear_combination this
  set a : ℤ := ((u : ZMod (p ^ k)).val : ℤ)
  have ha : (a : ZMod (p ^ k)) = (u : ZMod (p ^ k)) := by simp [a]
  have hdvd : ((p ^ k : ℕ) : ℤ) ∣ (a - 1) * (a + 1) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; rwa [ha]
  have hnotboth : ¬(((p : ℤ) ∣ a - 1) ∧ ((p : ℤ) ∣ a + 1)) := by
    rintro ⟨h1, h2⟩
    have htwo : (p : ℤ) ∣ 2 := by
      simpa [show (a + 1) - (a - 1) = 2 by ring] using dvd_sub h2 h1
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (Int.ofNat_dvd.mp htwo))
  have hcop_int : ∀ x : ℤ, ¬((p : ℤ) ∣ x) → IsCoprime ((p ^ k : ℕ) : ℤ) x := by
    intro x hx; rw [Nat.cast_pow]; refine IsCoprime.pow_left ?_
    rw [Int.isCoprime_iff_gcd_eq_one]
    have hnat : Nat.Coprime p x.natAbs :=
      hp.coprime_iff_not_dvd.mpr fun hd ↦ hx (Int.natCast_dvd.mpr hd)
    simpa [Int.gcd] using hnat
  have hcases : ((p ^ k : ℕ) : ℤ) ∣ (a - 1) ∨ ((p ^ k : ℕ) : ℤ) ∣ (a + 1) := by
    by_cases h1 : (p : ℤ) ∣ a - 1
    · exact Or.inl ((hcop_int (a + 1) fun h2 ↦ hnotboth ⟨h1, h2⟩).dvd_of_dvd_mul_right hdvd)
    · exact Or.inr ((hcop_int (a - 1) h1).dvd_of_dvd_mul_left hdvd)
  rcases hcases with h1 | h2
  · left; apply Units.ext
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h1
    push_cast at this; rw [ha] at this; exact sub_eq_zero.mp this
  · right; apply Units.ext
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr h2
    push_cast at this; rw [ha] at this; exact eq_neg_of_add_eq_zero_left this

private lemma generalized_wilson {p k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hk : 1 ≤ k) :
    (∏ j ∈ (range (p ^ k)).filter (fun j ↦ ¬p ∣ j), (j : ZMod (p ^ k))) = -1 := by
  have hp : p.Prime := Fact.out
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have h1ne : (1 : (ZMod (p ^ k))ˣ) ≠ -1 := by
    intro h; have h2 : (2 : ZMod (p ^ k)) = 0 := by
      have hv := congrArg Units.val h; simp only [Units.val_one, Units.val_neg] at hv
      linear_combination hv
    have hd : p ^ k ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (p ^ k)).mp (by simpa using h2)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp
      (dvd_trans (dvd_pow_self p (by omega)) hd))
  have hprod_u : (∏ u : (ZMod (p ^ k))ˣ, u) = -1 := by
    have hsplit : (Finset.univ : Finset (ZMod (p ^ k))ˣ) =
        insert 1 (insert (-1) (Finset.univ.filter (fun u ↦ u ≠ 1 ∧ u ≠ -1))) := by
      ext u; simp only [mem_univ, mem_insert, mem_filter, true_and, true_iff]; tauto
    rw [hsplit, Finset.prod_insert (by simp [h1ne]), Finset.prod_insert (by simp)]
    have hrest :
        (∏ u ∈ Finset.univ.filter (fun u : (ZMod (p ^ k))ˣ ↦ u ≠ 1 ∧ u ≠ -1), u) = 1 :=
      Finset.prod_involution (fun u _ ↦ u⁻¹) (fun u _ ↦ mul_inv_cancel u)
        (fun u hu _ hinv ↦ by
          simp only [mem_filter, mem_univ, true_and] at hu
          have hsq : u ^ 2 = 1 := by rw [sq]; conv_rhs => rw [← mul_inv_cancel u]; rw [hinv]
          rcases (zmod_pow_sq_eq_one_iff hp2 u).mp hsq with rfl | rfl <;> tauto)
        (fun u hu ↦ by
          simp only [mem_filter, mem_univ, true_and] at hu ⊢
          exact ⟨fun h ↦ hu.1 (inv_eq_one.mp h),
            fun h ↦ hu.2 (by rw [← inv_inv u, h, inv_neg, inv_one])⟩)
        (fun u _ ↦ inv_inv u)
    rw [hrest, mul_one, one_mul]
  have hbij : (∏ j ∈ (range (p ^ k)).filter (fun j ↦ ¬p ∣ j), (j : ZMod (p ^ k))) =
      ((∏ u : (ZMod (p ^ k))ˣ, u : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) := by
    rw [show ((∏ u : (ZMod (p ^ k))ˣ, u : (ZMod (p ^ k))ˣ) : ZMod (p ^ k)) =
      ∏ u : (ZMod (p ^ k))ˣ, (u : ZMod (p ^ k)) from
        map_prod (Units.coeHom (ZMod (p ^ k))) _ _]; symm
    refine Finset.prod_bij (fun u _ ↦ (u : ZMod (p ^ k)).val)
      (fun u _ ↦ mem_filter.mpr ⟨mem_range.mpr (ZMod.val_lt _), fun hd ↦ by
        have hcop := (ZMod.isUnit_iff_coprime (u : ZMod (p ^ k)).val (p ^ k)).mp (by simp)
        exact hp.not_dvd_one (hcop.symm ▸ Nat.dvd_gcd (dvd_pow_self p (by omega)) hd)⟩)
      (fun _ _ _ _ h ↦ Units.ext (ZMod.val_injective _ h))
      (fun j hj ↦ by
        simp only [mem_filter, mem_range] at hj
        have hu : IsUnit (j : ZMod (p ^ k)) := (ZMod.isUnit_iff_coprime j (p ^ k)).mpr
          ((hp.coprime_iff_not_dvd.mpr hj.2).symm.pow_right k)
        exact ⟨hu.unit, mem_univ _, by simp [ZMod.val_natCast_of_lt hj.1]⟩)
      (fun _ _ ↦ by simp)
  rw [hbij, hprod_u, Units.val_neg, Units.val_one]

private lemma gkGammaNat_succ {p : ℕ} [Fact p.Prime] (n : ℕ) :
    gkGammaNat p (n + 1) =
      if p ∣ n then -gkGammaNat p n else -(n : ℤ_[p]) * gkGammaNat p n := by
  unfold gkGammaNat
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hIco : Ico 1 (n + 1) = insert n (Ico 1 n) := by
      ext j; simp only [mem_Ico, mem_insert]; omega
    by_cases hpn : p ∣ n
    · rw [ite_eq_left hpn, hIco, Finset.filter_insert, ite_eq_right (not_not.mpr hpn), pow_succ]
      ring
    · rw [ite_eq_right hpn, hIco, Finset.filter_insert, ite_eq_left hpn,
        Finset.prod_insert (by simp), pow_succ]; ring

private lemma gkGammaNat_norm_one {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ‖gkGammaNat p n‖ = 1 := by
  have hp : p.Prime := Fact.out
  unfold gkGammaNat
  rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
    show ‖∏ j ∈ (Ico 1 n).filter (fun j ↦ ¬p ∣ j), (j : ℤ_[p])‖ =
      ∏ j ∈ (Ico 1 n).filter (fun j ↦ ¬p ∣ j), ‖(j : ℤ_[p])‖ by
      rw [PadicInt.norm_def, ← PadicInt.Coe.ringHom_apply, map_prod, norm_prod]; rfl]
  exact Finset.prod_eq_one fun j hj ↦
    PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr (mem_filter.mp hj).2)

private lemma gkGammaNat_morita_step {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n k : ℕ)
    (hk : 1 ≤ k) :
    ‖gkGammaNat p (n + p ^ k) - gkGammaNat p n‖ ≤ (p : ℝ) ^ (-(k : ℤ)) := by
  have hp : p.Prime := Fact.out
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub,
    sub_eq_zero]
  have hodd : Odd (p ^ k) := (hp.odd_of_ne_two hp2).pow
  have hblk : (∏ j ∈ (Ico (max 1 n) (n + p ^ k)).filter (fun j ↦ ¬p ∣ j),
      (j : ZMod (p ^ k))) = -1 := by
    rw [← generalized_wilson hp2 hk]
    refine Finset.prod_bij (fun j _ ↦ j % p ^ k)
      (fun j hj ↦ by
        simp only [mem_filter, mem_Ico, mem_range] at hj ⊢
        refine ⟨Nat.mod_lt j (pow_pos hp.pos k), fun hd ↦ hj.2 ?_⟩
        rw [← Nat.mod_add_div j (p ^ k)]
        exact dvd_add hd (dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        simp only [mem_filter, mem_Ico] at hj₁ hj₂
        have h1 := Nat.mod_add_div j₁ (p ^ k); have h2 := Nat.mod_add_div j₂ (p ^ k)
        have hq : j₁ / p ^ k = j₂ / p ^ k := by
          by_contra hne; rcases lt_or_gt_of_ne hne with hlt' | hgt'
          · have : p ^ k * (j₁ / p ^ k) + p ^ k ≤ p ^ k * (j₂ / p ^ k) := by
              rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hlt'
            omega
          · have : p ^ k * (j₂ / p ^ k) + p ^ k ≤ p ^ k * (j₁ / p ^ k) := by
              rw [← mul_add_one]; exact Nat.mul_le_mul_left _ hgt'
            omega
        rw [← h1, ← h2, h, hq])
      (fun r hr ↦ by
        simp only [mem_filter, mem_range] at hr
        have hr0 : 1 ≤ r := by
          by_contra h0; exact hr.2 (by rw [show r = 0 by omega]; exact dvd_zero p)
        set q := (n + p ^ k - 1 - r) / p ^ k; set j := r + q * p ^ k
        have hj_lt : j < n + p ^ k := by
          have := Nat.div_mul_le_self (n + p ^ k - 1 - r) (p ^ k); dsimp only [j, q]; omega
        have hj_ge : max 1 n ≤ j := by
          have h1 : n + p ^ k - 1 - r < (q + 1) * p ^ k := by
            simpa [q, mul_comm] using
              (Nat.div_lt_iff_lt_mul (pow_pos hp.pos k)).mp (Nat.lt_succ_self q)
          rw [add_mul, one_mul] at h1; exact max_le (by omega) (by omega)
        refine ⟨j, mem_filter.mpr ⟨mem_Ico.mpr ⟨hj_ge, hj_lt⟩, fun hd ↦ hr.2
          ((Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_pow_self p (by omega)) q)).mp hd)⟩,
          by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hr.1]⟩)
      (fun _ _ ↦ by rw [← ZMod.natCast_mod])
  unfold gkGammaNat
  have hsplit : (Ico 1 (n + p ^ k)).filter (fun j ↦ ¬p ∣ j) =
      (Ico 1 n).filter (fun j ↦ ¬p ∣ j) ∪
      (Ico (max 1 n) (n + p ^ k)).filter (fun j ↦ ¬p ∣ j) := by
    ext j; simp only [mem_filter, mem_union, mem_Ico]
    exact ⟨fun ⟨⟨h1, h2⟩, h3⟩ ↦
        (lt_or_ge j n).elim (fun h ↦ Or.inl ⟨⟨h1, h⟩, h3⟩)
          (fun h ↦ Or.inr ⟨⟨max_le h1 h, h2⟩, h3⟩),
      fun h ↦ h.elim (fun ⟨⟨h1, _⟩, h3⟩ ↦ ⟨⟨h1, by omega⟩, h3⟩)
        (fun ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨le_trans (le_max_left 1 n) h1, h2⟩, h3⟩)⟩
  have hdisj : Disjoint ((Ico 1 n).filter (fun j ↦ ¬p ∣ j))
      ((Ico (max 1 n) (n + p ^ k)).filter (fun j ↦ ¬p ∣ j)) :=
    Finset.disjoint_left.mpr fun j h1 h2 ↦ by
      simp only [mem_filter, mem_Ico] at h1 h2; have := le_trans (le_max_right 1 n) h2.1.1; omega
  rw [hsplit, Finset.prod_union hdisj, pow_add, hodd.neg_one_pow]
  simp only [map_mul, map_pow, map_neg, map_one, map_prod, map_natCast, hblk]; ring

private lemma gkGammaNat_lipschitz {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n₁ n₂ : ℕ) :
    ‖gkGammaNat p n₁ - gkGammaNat p n₂‖ ≤ ‖(n₁ : ℤ_[p]) - (n₂ : ℤ_[p])‖ := by
  wlog hle : n₁ ≤ n₂ generalizing n₁ n₂
  · rw [norm_sub_rev, norm_sub_rev (n₁ : ℤ_[p])]; exact this n₂ n₁ (le_of_not_ge hle)
  rcases eq_or_lt_of_le hle with rfl | hlt
  · simp
  · set d := n₂ - n₁; have hd0 : d ≠ 0 := by omega
    set k := multiplicity p d
    have hnorm : ‖(n₁ : ℤ_[p]) - (n₂ : ℤ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)) := by
      rw [norm_sub_rev, ← Nat.cast_sub hle, PadicInt.norm_def, PadicInt.coe_natCast,
        Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr hd0), Padic.valuation_natCast]
    rw [hnorm]
    rcases Nat.eq_zero_or_pos k with hk0 | hk
    · rw [hk0, Nat.cast_zero, neg_zero, zpow_zero]
      exact (ultra_sub_le _ _).trans
        (max_le (gkGammaNat_norm_one n₁).le (gkGammaNat_norm_one n₂).le)
    · obtain ⟨m, hm⟩ := pow_multiplicity_dvd p d
      have hn2 : n₂ = n₁ + m * p ^ k := by
        change n₂ - n₁ = p ^ k * m at hm; rw [mul_comm] at hm; omega
      rw [hn2, norm_sub_rev]
      suffices ∀ r : ℕ, ‖gkGammaNat p (n₁ + r * p ^ k) - gkGammaNat p n₁‖ ≤
          (p : ℝ) ^ (-(k : ℤ)) from this m
      intro r; induction r with
      | zero => simp
      | succ r ih =>
        rw [show n₁ + (r + 1) * p ^ k = (n₁ + r * p ^ k) + p ^ k by ring,
          show gkGammaNat p ((n₁ + r * p ^ k) + p ^ k) - gkGammaNat p n₁ =
            (gkGammaNat p ((n₁ + r * p ^ k) + p ^ k) - gkGammaNat p (n₁ + r * p ^ k)) +
            (gkGammaNat p (n₁ + r * p ^ k) - gkGammaNat p n₁) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans
          (max_le (gkGammaNat_morita_step hp2 (n₁ + r * p ^ k) k hk) ih)

private lemma gkPadicGamma_tendsto {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ_[p]) :
    Tendsto (fun k ↦ gkGammaNat p (x.appr k)) atTop (𝓝 (gkPadicGamma p x)) := by
  have hc : CauchySeq (fun k ↦ gkGammaNat p (x.appr k)) := by
    rw [Metric.cauchySeq_iff]; intro ε hε
    obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt (p := p) hε
    refine ⟨N, fun m hm n hn ↦ ?_⟩; rw [dist_eq_norm]
    refine (gkGammaNat_lipschitz hp2 _ _).trans_lt ?_
    rw [show (x.appr m : ℤ_[p]) - (x.appr n : ℤ_[p]) =
      (x - (x.appr n : ℤ_[p])) - (x - (x.appr m : ℤ_[p])) by ring]
    refine (ultra_sub_le _ _).trans_lt (max_lt ?_ ?_)
    · exact ((norm_sub_appr_le x n).trans (zpow_le_zpow_right₀
        (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega))).trans_lt hN
    · exact ((norm_sub_appr_le x m).trans (zpow_le_zpow_right₀
        (by exact_mod_cast (Fact.out : p.Prime).one_le) (by omega))).trans_lt hN
  exact tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete hc)

/-- **Morita's $p$-Adic Gamma Function — Complete Characterization**:
for an odd prime $p$, $\Gamma_p : \mathbb{Z}_p \to \mathbb{Z}_p$ agrees with
$\Gamma_p^{\mathrm{nat}}$ on $\mathbb{N}$, takes unit values ($\|\Gamma_p(x)\|_p = 1$), is
$1$-Lipschitz and continuous, satisfies the functional equations
$\Gamma_p(x + 1) = -x \Gamma_p(x)$ ($p \nmid x$) and $-\Gamma_p(x)$ ($p \mid x$), and obeys
Morita's reflection identity $\Gamma_p(x)\Gamma_p(1 - x) = (-1)^{R(x)}$. -/
theorem gkPadicGamma_props {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ n : ℕ, gkPadicGamma p (n : ℤ_[p]) = gkGammaNat p n) ∧
    (∀ x : ℤ_[p], ‖gkPadicGamma p x‖ = 1) ∧
    (∀ x y : ℤ_[p], ‖gkPadicGamma p x - gkPadicGamma p y‖ ≤ ‖x - y‖) ∧
    Continuous (gkPadicGamma p) ∧
    (∀ x : ℤ_[p], ‖x‖ = 1 → gkPadicGamma p (x + 1) = -x * gkPadicGamma p x) ∧
    (∀ x : ℤ_[p], ‖x‖ < 1 → gkPadicGamma p (x + 1) = -gkPadicGamma p x) ∧
    (∀ x : ℤ_[p], gkPadicGamma p x * gkPadicGamma p (1 - x) =
      (-1 : ℤ_[p]) ^ (gkResidueModP p x)) := by
  have hp : p.Prime := Fact.out
  have hlip : ∀ x y : ℤ_[p], ‖gkPadicGamma p x - gkPadicGamma p y‖ ≤ ‖x - y‖ := by
    intro x y
    exact le_of_tendsto_of_tendsto
      ((gkPadicGamma_tendsto hp2 x).sub (gkPadicGamma_tendsto hp2 y)).norm
      ((tendsto_appr x).sub (tendsto_appr y)).norm
      (Eventually.of_forall fun k ↦ gkGammaNat_lipschitz hp2 _ _)
  have hcont : Continuous (gkPadicGamma p) :=
    Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε, hε, fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢; exact (hlip y x).trans_lt hy⟩
  have hnat : ∀ n : ℕ, gkPadicGamma p (n : ℤ_[p]) = gkGammaNat p n := fun n ↦ by
    refine tendsto_nhds_unique (gkPadicGamma_tendsto hp2 (n : ℤ_[p])) ?_
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨N, hN⟩ := PadicInt.exists_pow_neg_lt (p := p) hε
    refine ⟨N, fun k hk ↦ ?_⟩; rw [dist_eq_norm]
    exact (gkGammaNat_lipschitz hp2 _ n).trans_lt (by
      rw [norm_sub_rev]
      exact ((norm_sub_appr_le (n : ℤ_[p]) k).trans
        (zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le) (by omega))).trans_lt hN)
  have hnorm1 : ∀ x : ℤ_[p], ‖gkPadicGamma p x‖ = 1 := fun x ↦
    tendsto_nhds_unique (gkPadicGamma_tendsto hp2 x).norm
      (tendsto_const_nhds.congr fun k ↦ (gkGammaNat_norm_one _).symm)
  have hsub1 : ∀ (x : ℤ_[p]) (k : ℕ), 1 ≤ k → ‖x - (x.appr k : ℤ_[p])‖ < 1 := by
    intro x k hk
    exact (norm_sub_appr_le x k).trans_lt ((zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le)
      (by omega : -(k : ℤ) ≤ -1)).trans_lt (by
        rw [zpow_neg_one]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt)))
  have hfe1 : ∀ x : ℤ_[p], ‖x‖ = 1 → gkPadicGamma p (x + 1) = -x * gkPadicGamma p x := by
    intro x hx
    refine tendsto_nhds_unique
      ((hcont.comp (continuous_id.add continuous_const)).continuousAt.tendsto.comp (tendsto_appr x))
      (((continuous_neg.mul hcont).continuousAt.tendsto.comp (tendsto_appr x)).congr' ?_)
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    change -(x.appr k : ℤ_[p]) * gkPadicGamma p (x.appr k : ℤ_[p]) =
      gkPadicGamma p ((x.appr k : ℤ_[p]) + 1)
    symm
    have hnd : ¬p ∣ x.appr k := by
      intro hd
      have hlt : ‖(x.appr k : ℤ_[p])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr
        (by obtain ⟨m, hm⟩ := hd; exact ⟨m, by simp [hm]⟩)
      have : ‖x‖ < 1 := by
        rw [show x = (x - (x.appr k : ℤ_[p])) + (x.appr k : ℤ_[p]) by ring]
        exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (hsub1 x k hk) hlt)
      linarith
    rw [show (x.appr k : ℤ_[p]) + 1 = ((x.appr k + 1 : ℕ) : ℤ_[p]) by push_cast; ring,
      hnat, hnat, gkGammaNat_succ, ite_eq_right hnd]
  have hfe0 : ∀ x : ℤ_[p], ‖x‖ < 1 → gkPadicGamma p (x + 1) = -gkPadicGamma p x := by
    intro x hx
    refine tendsto_nhds_unique
      ((hcont.comp (continuous_id.add continuous_const)).continuousAt.tendsto.comp (tendsto_appr x))
      ((hcont.neg.continuousAt.tendsto.comp (tendsto_appr x)).congr' ?_)
    filter_upwards [Filter.eventually_ge_atTop 1] with k hk
    change -gkPadicGamma p (x.appr k : ℤ_[p]) = gkPadicGamma p ((x.appr k : ℤ_[p]) + 1)
    symm
    have hd : p ∣ x.appr k := by
      have hlt : ‖(x.appr k : ℤ_[p])‖ < 1 := by
        rw [show (x.appr k : ℤ_[p]) = x - (x - (x.appr k : ℤ_[p])) by ring]
        exact (ultra_sub_le _ _).trans_lt (max_lt hx (hsub1 x k hk))
      exact by_contra fun hnd ↦
        (PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hnd) ▸ hlt).false
    rw [show (x.appr k : ℤ_[p]) + 1 = ((x.appr k + 1 : ℕ) : ℤ_[p]) by push_cast; ring,
      hnat, hnat, gkGammaNat_succ, ite_eq_left hd]
  have hrefl : ∀ x : ℤ_[p], gkPadicGamma p x * gkPadicGamma p (1 - x) =
      (-1 : ℤ_[p]) ^ (gkResidueModP p x) := by
    have hR_cont : Continuous (fun x : ℤ_[p] ↦ (-1 : ℤ_[p]) ^ (gkResidueModP p x)) := by
      rw [continuous_iff_continuousAt]; intro x
      have hopen : IsOpen {y : ℤ_[p] | ‖y - x‖ < 1} :=
        isOpen_lt (continuous_id.sub continuous_const).norm continuous_const
      refine (continuousAt_const (y := (-1 : ℤ_[p]) ^ gkResidueModP p x)).congr
        (Filter.eventually_of_mem (hopen.mem_nhds (by simp)) fun y hy ↦ ?_)
      have hmod : PadicInt.toZMod y = PadicInt.toZMod x := by
        rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZMod,
          PadicInt.maximalIdeal_eq_span_p, Ideal.mem_span_singleton,
          ← PadicInt.norm_lt_one_iff_dvd]
        exact Set.mem_ofPred_eq.mp hy
      simp [gkResidueModP, hmod]
    have hnat_r : ∀ n : ℕ, gkPadicGamma p (n : ℤ_[p]) * gkPadicGamma p (1 - (n : ℤ_[p])) =
        (-1 : ℤ_[p]) ^ (gkResidueModP p (n : ℤ_[p])) := fun n ↦ by
      induction n with
      | zero =>
        rw [Nat.cast_zero, sub_zero, show (0 : ℤ_[p]) = ((0 : ℕ) : ℤ_[p]) by simp,
          show (1 : ℤ_[p]) = ((1 : ℕ) : ℤ_[p]) by simp, hnat 0, hnat 1, gkGammaNat_eq,
          gkGammaNat_eq]
        simp only [pow_zero, pow_one, Ico_eq_empty_of_le (by decide : 0 ≤ 1), Ico_self,
          filter_empty, prod_empty, mul_one, one_mul, Nat.cast_zero, Nat.cast_one]
        have hR0 : gkResidueModP p (0 : ℤ_[p]) = p := by simp [gkResidueModP]
        rw [hR0, (hp.odd_of_ne_two hp2).neg_one_pow]
      | succ m ih =>
        have hRm : ∀ m : ℕ, gkResidueModP p (m : ℤ_[p]) = if m % p = 0 then p else m % p :=
          fun m ↦ by simp only [gkResidueModP, map_natCast, ZMod.val_natCast]
        rw [Nat.cast_succ, show 1 - ((m : ℤ_[p]) + 1) = -(m : ℤ_[p]) by ring]
        by_cases hpm : p ∣ m
        · have hlt : ‖(m : ℤ_[p])‖ < 1 := (PadicInt.norm_lt_one_iff_dvd _).mpr
            (by obtain ⟨q, rfl⟩ := hpm; exact ⟨q, by simp⟩)
          have hfe_m := hfe0 (-(m : ℤ_[p])) (by rwa [norm_neg])
          rw [show -(m : ℤ_[p]) + 1 = 1 - (m : ℤ_[p]) by ring] at hfe_m
          rw [hfe0 _ hlt, show -gkPadicGamma p (m : ℤ_[p]) * gkPadicGamma p (-(m : ℤ_[p])) =
              gkPadicGamma p (m : ℤ_[p]) * gkPadicGamma p (1 - (m : ℤ_[p])) by rw [hfe_m]; ring,
            ih, ← Nat.cast_succ, hRm m, hRm (m + 1), ite_eq_left (Nat.dvd_iff_mod_eq_zero.mp hpm),
            ite_eq_right fun h0 ↦
              hp.not_dvd_one ((Nat.dvd_add_right hpm).mp (Nat.dvd_of_mod_eq_zero h0)),
            show (m + 1) % p = 1 by
              rw [Nat.add_mod, Nat.dvd_iff_mod_eq_zero.mp hpm, zero_add,
                Nat.mod_mod, Nat.mod_eq_of_lt hp.one_lt],
            pow_one, (hp.odd_of_ne_two hp2).neg_one_pow]
        · have h1 : ‖(m : ℤ_[p])‖ = 1 :=
            PadicInt.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr hpm)
          have hfe_m := hfe1 (-(m : ℤ_[p])) (by rwa [norm_neg])
          rw [show -(m : ℤ_[p]) + 1 = 1 - (m : ℤ_[p]) by ring, neg_neg] at hfe_m
          rw [hfe1 _ h1, show -(m : ℤ_[p]) * gkPadicGamma p (m : ℤ_[p]) *
              gkPadicGamma p (-(m : ℤ_[p])) =
              -(gkPadicGamma p (m : ℤ_[p]) * gkPadicGamma p (1 - (m : ℤ_[p]))) by
                rw [hfe_m]; ring,
            ih, ← Nat.cast_succ, hRm m, hRm (m + 1), ite_eq_right (mt Nat.dvd_of_mod_eq_zero hpm)]
          have hlt_m : m % p < p := Nat.mod_lt m hp.pos
          by_cases hlast : m % p = p - 1
          · have h0 : (m + 1) % p = 0 := by
              rw [Nat.add_mod, hlast, Nat.mod_eq_of_lt hp.one_lt, Nat.sub_add_cancel hp.one_le,
                Nat.mod_self]
            rw [ite_eq_left h0, hlast, (hp.odd_of_ne_two hp2).neg_one_pow,
              (Nat.Prime.even_sub_one hp hp2).neg_one_pow]
          · have hsucc : (m + 1) % p = m % p + 1 := by
              rw [Nat.add_mod, Nat.mod_eq_of_lt hp.one_lt, Nat.mod_eq_of_lt (by omega)]
            rw [ite_eq_right (by omega), hsucc, pow_succ]; ring
    exact fun x ↦ congrFun ((hcont.mul (hcont.comp (continuous_const.sub continuous_id))).ext_on
      PadicInt.denseRange_natCast hR_cont (by rintro _ ⟨n, rfl⟩; exact hnat_r n)) x
  exact ⟨hnat, hnorm1, hlip, hcont, hfe1, hfe0, hrefl⟩

/-- Morita's $p$-adic Gamma function packaged as a unit-valued map
$\Gamma_p : \mathbb{Z}_p \to \mathbb{Z}_p^\times$. -/
def gkPadicGammaUnit (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ_[p]) : ℤ_[p]ˣ :=
  (PadicInt.isUnit_iff.mpr ((gkPadicGamma_props hp2).2.1 x)).unit

/-- Simplification: $\Gamma_p(0) = 1$ for every odd prime $p$. -/
@[simp] theorem gkPadicGamma_zero {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    gkPadicGamma p 0 = 1 := by
  simpa [gkGammaNat_eq] using (gkPadicGamma_props hp2).1 0

/-- Simplification: $\Gamma_p(1) = -1$ for every odd prime $p$. -/
@[simp] theorem gkPadicGamma_one {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    gkPadicGamma p 1 = -1 := by
  simpa [gkGammaNat_eq] using (gkPadicGamma_props hp2).1 1

/-- Simplification: underlying $\mathbb{Z}_p$-value of `gkPadicGammaUnit`. -/
@[simp] theorem gkPadicGammaUnit_val {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (x : ℤ_[p]) :
    (gkPadicGammaUnit p hp2 x : ℤ_[p]) = gkPadicGamma p x := by
  unfold gkPadicGammaUnit; rfl

end MoritaGamma

/-! ### 2. Dwork Exponential Valuation Bound and Boyarsky's Universal Identity -/

section Boyarsky

/-- Rational coefficients $a_n \in \mathbb{Q}$ of the Dwork exponential
$\theta(T) = \exp(T + T^p / p) = \sum_{n = 0}^\infty a_n T^n$, defined by
$a_0 = 1$ and $n a_n = a_{n - 1} + a_{n - p}$. -/
def gkDworkCoeff (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (gkDworkCoeff p n + if p ≤ n + 1 ∧ 0 < p then gkDworkCoeff p (n + 1 - p) else 0) /
      ((n + 1 : ℕ) : ℚ)
termination_by n => n
decreasing_by all_goals omega

/-- Base value $a_0 = 1$ for the Dwork exponential coefficients. -/
@[simp] theorem gkDworkCoeff_zero (p : ℕ) : gkDworkCoeff p 0 = 1 := by
  unfold gkDworkCoeff; rfl

/-- Recurrence $(n + 1) a_{n + 1} = a_n + a_{n + 1 - p}$ for the Dwork exponential coefficients. -/
theorem gkDworkCoeff_succ (p : ℕ) [Fact p.Prime] (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * gkDworkCoeff p (n + 1) =
      gkDworkCoeff p n + if p ≤ n + 1 then gkDworkCoeff p (n + 1 - p) else 0 := by
  conv_lhs => unfold gkDworkCoeff
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
  simp [(Fact.out : p.Prime).pos]

private def ahCoeff (p : ℕ) : ℕ → ℚ
  | 0 => 1
  | n + 1 =>
    (∑ r ∈ range (n + 2), if p ^ r ≤ n + 1 ∧ 0 < p ^ r then
      ahCoeff p (n + 1 - p ^ r) else 0) / ((n + 1 : ℕ) : ℚ)
termination_by n => n
decreasing_by omega

private lemma ahCoeff_succ {p : ℕ} [Fact p.Prime] (n : ℕ) :
    ((n + 1 : ℕ) : ℚ) * ahCoeff p (n + 1) =
      ∑ r ∈ range (n + 2), if p ^ r ≤ n + 1 then ahCoeff p (n + 1 - p ^ r) else 0 := by
  have hp : p.Prime := Fact.out
  conv_lhs => unfold ahCoeff
  rw [mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n))]
  exact Finset.sum_congr rfl fun r _ ↦ by simp [pow_pos hp.pos r]

private lemma poly_sum_coeff {R ι : Type*} [Semiring R] (s : Finset ι) (f : ι → R[X])
    (n : ℕ) : (∑ i ∈ s, f i).coeff n = ∑ i ∈ s, (f i).coeff n :=
  map_sum (Polynomial.lcoeff R n) f s

private lemma ahSeries_ode {p : ℕ} [Fact p.Prime] :
    psXDeriv (PowerSeries.mk (ahCoeff p)) =
      (PowerSeries.mk fun k ↦ if ∃ r < k + 1, k = p ^ r then (1 : ℚ) else 0) *
        PowerSeries.mk (ahCoeff p) := by
  have hp : p.Prime := Fact.out
  ext n; rcases Nat.eq_zero_or_pos n with rfl | hpos
  · simp only [psXDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_mul,
      Finset.Nat.antidiagonal_zero, sum_singleton, Nat.cast_zero, zero_mul]
    rw [ite_eq_right (by rintro ⟨r, _, hr⟩; exact (pow_pos hp.pos r).ne' hr.symm), zero_mul]
  · simp only [psXDeriv, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
    rw [show n = (n - 1) + 1 by omega, ahCoeff_succ (n - 1), show n - 1 + 1 = n by omega,
      ← Finset.sum_filter_add_sum_filter_not (antidiagonal n)
        (fun x ↦ ∃ r < x.1 + 1, x.1 = p ^ r)]
    have hz : ∑ x ∈ (antidiagonal n).filter (fun x ↦ ¬∃ r < x.1 + 1, x.1 = p ^ r),
        (if ∃ r < x.1 + 1, x.1 = p ^ r then (1 : ℚ) else 0) * ahCoeff p x.2 = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by rw [ite_eq_right (mem_filter.mp hx).2, zero_mul]
    rw [hz, add_zero, ← Finset.sum_filter]
    refine Finset.sum_bij (fun r _ ↦ (p ^ r, n - p ^ r))
      (fun r hr ↦ mem_filter.mpr ⟨mem_antidiagonal.mpr (Nat.add_sub_of_le (mem_filter.mp hr).2),
        ⟨r, Nat.lt_succ_of_lt (Nat.lt_pow_self hp.one_lt), rfl⟩⟩)
      (fun r₁ _ r₂ _ h ↦ Nat.pow_right_injective hp.two_le (congrArg Prod.fst h))
      (fun x hx ↦ by
        simp only [mem_filter, mem_antidiagonal] at hx; obtain ⟨r, _, hr⟩ := hx.2
        exact ⟨r, mem_filter.mpr ⟨mem_range.mpr (lt_of_lt_of_le (Nat.lt_pow_self hp.one_lt)
          (by omega)), by omega⟩, Prod.ext hr.symm (by omega)⟩)
      (fun r _ ↦ by
        rw [ite_eq_left ⟨r, Nat.lt_succ_of_lt (Nat.lt_pow_self hp.one_lt), rfl⟩, one_mul])

private lemma ahCoeff_norm_le_one {p : ℕ} [Fact p.Prime] :
    ∀ n : ℕ, ‖(ahCoeff p n : ℚ_[p])‖ ≤ 1 := by
  have hp : p.Prime := Fact.out
  have hpow_gt : ∀ r : ℕ, r < p ^ r := fun r ↦ Nat.lt_pow_self hp.one_lt
  have hfact_p : ∀ k : ℕ, 1 ≤ k →
      ‖(((p : ℚ) ^ k / (k.factorial : ℚ) : ℚ) : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
    intro k hk
    have hv : (p - 1) * multiplicity p k.factorial < k :=
      sub_one_mul_multiplicity_factorial_lt_of_ne_zero p (by omega)
    have hlt : multiplicity p k.factorial < k := calc
      multiplicity p k.factorial = 1 * multiplicity p k.factorial := (one_mul _).symm
      _ ≤ (p - 1) * multiplicity p k.factorial :=
        Nat.mul_le_mul_right _ (by have := hp.two_le; omega)
      _ < k := hv
    push_cast
    rw [norm_div, norm_pow, Padic.norm_p,
      Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
      Padic.valuation_natCast, div_eq_mul_inv, inv_pow, ← zpow_natCast, ← zpow_neg,
      ← zpow_neg, neg_neg, ← zpow_add₀ (by exact_mod_cast hp.ne_zero)]
    calc (p : ℝ) ^ (-(k : ℤ) + (multiplicity p k.factorial : ℤ))
        ≤ (p : ℝ) ^ (-1 : ℤ) := zpow_le_zpow_right₀ (by exact_mod_cast hp.one_le) (by omega)
      _ = (p : ℝ)⁻¹ := zpow_neg_one _
  let E : PowerSeries ℚ := PowerSeries.mk (ahCoeff p)
  let H : PowerSeries ℚ := PowerSeries.mk fun k ↦ (p : ℚ) ^ k / (k.factorial : ℚ)
  let U : PowerSeries ℚ := PowerSeries.mk fun k ↦ if ∃ r < k + 1, k = p ^ r then 1 else 0
  have hU0 : PowerSeries.coeff 0 U = 0 := by
    dsimp only [U]
    rw [PowerSeries.coeff_mk,
      ite_eq_right (by rintro ⟨r, _, hr⟩; exact (pow_pos hp.pos r).ne' hr.symm)]
  have hXE : psXDeriv E = U * E := ahSeries_ode
  have hXH : psXDeriv H = PowerSeries.C (p : ℚ) * (PowerSeries.X * H) := by
    ext n; rcases Nat.eq_zero_or_pos n with rfl | hpos
    · simp [psXDeriv]
    · simp only [psXDeriv, H, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul]
      rw [show n = (n - 1) + 1 by omega, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk,
        Nat.factorial_succ, pow_succ']
      push_cast; field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (n - 1)),
        Nat.cast_ne_zero.mpr (by omega : n - 1 + 1 ≠ 0)]
  have hU_sp : psExpand p U + PowerSeries.X = U := by
    ext n; simp only [map_add, psExpand, U, PowerSeries.coeff_mk, PowerSeries.coeff_X]
    by_cases hn1 : n = 1
    · subst hn1
      rw [ite_eq_right hp.not_dvd_one, zero_add, ite_eq_left rfl,
        ite_eq_left ⟨0, by decide, rfl⟩]
    · rw [ite_eq_right hn1, add_zero]
      by_cases hd : p ∣ n
      · rw [ite_eq_left hd]; obtain ⟨m, rfl⟩ := hd; rw [Nat.mul_div_right m hp.pos]
        by_cases hm : ∃ r < m + 1, m = p ^ r
        · obtain ⟨r, _, rfl⟩ := hm
          rw [ite_eq_left ⟨r, Nat.lt_succ_of_lt (hpow_gt r), rfl⟩,
            ite_eq_left ⟨r + 1, Nat.lt_succ_of_lt (by rw [← pow_succ']; exact hpow_gt (r + 1)),
              by rw [pow_succ']⟩]
        · rw [ite_eq_right hm, ite_eq_right]; rintro ⟨r, _, hr⟩
          rcases Nat.eq_zero_or_pos r with rfl | hr0
          · exact hn1 hr
          · have hm_eq : m = p ^ (r - 1) := Nat.eq_of_mul_eq_mul_left hp.pos
              (by rw [hr, ← pow_succ', Nat.sub_add_cancel hr0])
            exact hm ⟨r - 1, Nat.lt_succ_of_lt (hm_eq ▸ hpow_gt (r - 1)), hm_eq⟩
      · rw [ite_eq_right hd, ite_eq_right]; rintro ⟨r, _, rfl⟩
        rcases Nat.eq_zero_or_pos r with rfl | hr0
        · exact hn1 rfl
        · exact hd (dvd_pow_self p hr0.ne')
  have hEp_eq : E ^ p = psExpand p E * H := by
    refine psXDeriv_ode_unique (PowerSeries.C (p : ℚ) * U) (E ^ p) (psExpand p E * H) ?_ ?_ ?_ ?_
    · simp [E, H, ahCoeff, psExpand]
    · simp [hU0]
    · rw [psXDeriv_pow, hXE,
        show PowerSeries.C (p : ℚ) * (E ^ (p - 1) * (U * E)) =
          PowerSeries.C (p : ℚ) * U * (E ^ (p - 1) * E) by ring,
        ← pow_succ, Nat.sub_add_cancel hp.one_le]
    · rw [psXDeriv_mul, psXDeriv_expand p hp.pos, hXE, psExpand_mul p hp.pos, hXH,
        show PowerSeries.C (p : ℚ) * (psExpand p U * psExpand p E) * H +
            psExpand p E * (PowerSeries.C (p : ℚ) * (PowerSeries.X * H)) =
          PowerSeries.C (p : ℚ) * (psExpand p U + PowerSeries.X) * (psExpand p E * H) by ring,
        hU_sp]
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [ahCoeff]
    · have hc := congrArg (PowerSeries.coeff n) hEp_eq
      set E0 : PowerSeries ℚ := PowerSeries.mk fun k ↦ if k < n then ahCoeff p k else 0
      have hEp_n : PowerSeries.coeff n (E ^ p) =
          (p : ℚ) * ahCoeff p n + PowerSeries.coeff n (E0 ^ p) := by
        have htr : ∀ (A B : PowerSeries ℚ),
            (∀ k ≤ n, PowerSeries.coeff k A = PowerSeries.coeff k B) →
            ∀ m k, k ≤ n → PowerSeries.coeff k (A ^ m) = PowerSeries.coeff k (B ^ m) := by
          intro A B hAB m; induction m with
          | zero => intro _ _; rfl
          | succ r ihr =>
            intro k hk; rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
            exact Finset.sum_congr rfl fun x hx ↦ by
              rw [mem_antidiagonal] at hx; rw [ihr x.1 (by omega), hAB x.2 (by omega)]
        rw [htr E (PowerSeries.C (ahCoeff p n) * PowerSeries.X ^ n + E0) (fun k hk ↦ by
            simp only [E, E0, map_add, PowerSeries.coeff_mk, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_X_pow]
            by_cases hkn : k = n
            · subst hkn; simp
            · rw [ite_eq_right hkn, mul_zero, zero_add, ite_eq_left (by omega)]) p n le_rfl,
          add_pow, map_sum]
        have hsp : range (p + 1) = insert 0 (insert 1 (Ico 2 (p + 1))) := by
          ext j; simp only [mem_range, mem_insert, mem_Ico]; have := hp.two_le; omega
        rw [hsp, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have htail : ∑ j ∈ Ico 2 (p + 1), PowerSeries.coeff n
            ((PowerSeries.C (ahCoeff p n) * PowerSeries.X ^ n) ^ j * E0 ^ (p - j) *
              (p.choose j : PowerSeries ℚ)) = 0 :=
          Finset.sum_eq_zero fun j hj ↦ by
            have hj2 : 2 ≤ j := (mem_Ico.mp hj).1
            rw [mul_pow, ← map_pow, ← pow_mul, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul,
              PowerSeries.coeff_mul, Finset.sum_eq_zero fun x hx ↦ by
                rw [mem_antidiagonal] at hx
                rw [PowerSeries.coeff_X_pow, ite_eq_right (by nlinarith), zero_mul],
              mul_zero]
        have hj1 : PowerSeries.coeff n ((PowerSeries.C (ahCoeff p n) * PowerSeries.X ^ n) ^ 1 *
            E0 ^ (p - 1) * (p.choose 1 : PowerSeries ℚ)) = (p : ℚ) * ahCoeff p n := by
          rw [pow_one, Nat.choose_one_right,
            show PowerSeries.C (ahCoeff p n) * PowerSeries.X ^ n * E0 ^ (p - 1) *
                (p : PowerSeries ℚ) =
              PowerSeries.C ((p : ℚ) * ahCoeff p n) * (PowerSeries.X ^ n * E0 ^ (p - 1)) by
                rw [map_mul, map_natCast]; ring,
            PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
            Finset.sum_eq_single (n, 0) (fun x hx hne ↦ by
              rw [mem_antidiagonal] at hx; rw [PowerSeries.coeff_X_pow,
                ite_eq_right fun h ↦ hne (Prod.ext h (by omega)), zero_mul])
              (fun h ↦ absurd (mem_antidiagonal.mpr (add_zero n)) h),
            PowerSeries.coeff_X_pow, ite_eq_left rfl, one_mul,
            PowerSeries.coeff_zero_eq_constantCoeff,
            map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff]
          simp [E0, hnpos, ahCoeff]
        simp only [pow_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, one_mul, mul_one,
          hj1, htail, zero_add, add_comm]
      have hE0_mod : ‖((PowerSeries.coeff n (E0 ^ p) : ℚ) : ℚ_[p]) -
          (if p ∣ n then (ahCoeff p (n / p) : ℚ_[p]) else 0)‖ ≤ (p : ℝ)⁻¹ := by
        let cInt : ℕ → ℤ_[p] := fun k ↦
          if h : k < n then ⟨(ahCoeff p k : ℚ_[p]), ih k h⟩ else 0
        let Pz : ℤ_[p][X] := ∑ k ∈ range n, Polynomial.C (cInt k) * Polynomial.X ^ k
        have hPz_eq : ((Pz ^ p).coeff n : ℚ_[p]) =
            ((PowerSeries.coeff n (E0 ^ p) : ℚ) : ℚ_[p]) := by
          let φ : ℚ[X] →+* PowerSeries ℚ := Polynomial.coeToPowerSeries.ringHom
          let Pq : ℚ[X] := ∑ k ∈ range n, Polynomial.C (ahCoeff p k) * Polynomial.X ^ k
          have hE0_eq : E0 = φ Pq := by
            ext k; simp only [E0, Pq, φ, PowerSeries.coeff_mk,
              Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeff_coe,
              poly_sum_coeff, Polynomial.coeff_C_mul_X_pow]
            rw [Finset.sum_ite_eq (range n) k]; simp [mem_range]
          have hco : ∀ m k, (((Pz ^ m).coeff k : ℤ_[p]) : ℚ_[p]) =
              (((Pq ^ m).coeff k : ℚ) : ℚ_[p]) := by
            intro m; induction m with
            | zero => intro k; by_cases hk : k = 0 <;> simp [hk, Polynomial.coeff_one]
            | succ r ihr =>
              intro k; rw [pow_succ, pow_succ, Polynomial.coeff_mul, Polynomial.coeff_mul,
                PadicInt.coe_sum, Rat.cast_sum]
              refine Finset.sum_congr rfl fun x _ ↦ ?_
              rw [PadicInt.coe_mul, Rat.cast_mul, ihr x.1]; congr 1
              rw [show Pz.coeff x.2 = if x.2 < n then cInt x.2 else 0 by
                simp only [Pz, poly_sum_coeff, Polynomial.coeff_C_mul_X_pow,
                  Finset.sum_ite_eq, mem_range],
                show Pq.coeff x.2 = if x.2 < n then ahCoeff p x.2 else 0 by
                simp only [Pq, poly_sum_coeff, Polynomial.coeff_C_mul_X_pow,
                  Finset.sum_ite_eq, mem_range]]
              split_ifs with hxn <;> simp [cInt, hxn]
          rw [hco p n, hE0_eq, ← map_pow, Polynomial.coeToPowerSeries.ringHom_apply,
            Polynomial.coeff_coe]
        have hmod_p : PadicInt.toZMod ((Pz ^ p).coeff n) =
            if p ∣ n then PadicInt.toZMod (cInt (n / p)) else 0 := by
          rw [← Polynomial.coeff_map, Polynomial.map_pow,
            show Pz.map PadicInt.toZMod =
              ∑ k ∈ range n, Polynomial.C (PadicInt.toZMod (cInt k)) * Polynomial.X ^ k by
              simp [Pz, Polynomial.map_sum, Polynomial.map_mul, Polynomial.map_pow],
            poly_sum_pow_char p]
          simp only [poly_sum_coeff, mul_pow, ← Polynomial.C_pow, ← pow_mul,
            ZMod.pow_card, Polynomial.coeff_C_mul_X_pow]
          by_cases hd : p ∣ n
          · obtain ⟨m, rfl⟩ := hd
            have hmn : m < p * m := by nlinarith [hp.one_lt, show 0 < m by nlinarith]
            rw [ite_eq_left (dvd_mul_right p m), Nat.mul_div_right m hp.pos,
              Finset.sum_eq_single m (fun k _ hkm ↦ ite_eq_right fun h ↦
                hkm (Nat.eq_of_mul_eq_mul_left hp.pos (by linarith)))
                (fun h ↦ absurd (mem_range.mpr hmn) h),
              ite_eq_left (mul_comm p m)]
          · rw [ite_eq_right hd]
            exact Finset.sum_eq_zero fun k _ ↦
              ite_eq_right fun h ↦ hd ⟨k, by rw [h, mul_comm]⟩
        have hnorm_z :
            ‖(Pz ^ p).coeff n - (if p ∣ n then cInt (n / p) else 0)‖ ≤ (p : ℝ)⁻¹ := by
          simpa using (PadicInt.norm_le_pow_iff_mem_span_pow _ 1).mpr (by
            rw [pow_one, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
              RingHom.mem_ker, map_sub, hmod_p]; split_ifs <;> simp)
        rw [← hPz_eq]
        have hcInt_eq : ((if p ∣ n then cInt (n / p) else 0 : ℤ_[p]) : ℚ_[p]) =
            if p ∣ n then (ahCoeff p (n / p) : ℚ_[p]) else 0 := by
          split_ifs with hd
          · simp [cInt, Nat.div_lt_self hnpos hp.one_lt]
          · simp
        rw [← hcInt_eq, ← PadicInt.coe_sub, PadicInt.norm_coe]; exact hnorm_z
      have hRHS_mod : ‖((PowerSeries.coeff n (psExpand p E * H) : ℚ) : ℚ_[p]) -
          (if p ∣ n then (ahCoeff p (n / p) : ℚ_[p]) else 0)‖ ≤ (p : ℝ)⁻¹ := by
        rw [PowerSeries.coeff_mul, Rat.cast_sum]
        have hsp : antidiagonal n =
            insert (n, 0) ((antidiagonal n).filter (fun x ↦ 1 ≤ x.2)) := by
          ext x; simp only [mem_antidiagonal, mem_insert, mem_filter, Prod.ext_iff]; omega
        rw [hsp, Finset.sum_insert (by simp),
          show ((PowerSeries.coeff n (psExpand p E) * PowerSeries.coeff 0 H : ℚ) : ℚ_[p]) =
            if p ∣ n then (ahCoeff p (n / p) : ℚ_[p]) else 0 by
            simp only [psExpand, E, H, PowerSeries.coeff_mk, pow_zero, Nat.factorial_zero,
              Nat.cast_one, div_one, mul_one]; split_ifs <;> simp,
          add_sub_cancel_left]
        refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg
          (inv_nonneg.mpr (Nat.cast_nonneg p)) fun x hx ↦ ?_
        have hx1 : 1 ≤ x.2 := (mem_filter.mp hx).2
        have hx_sum : x.1 + x.2 = n := mem_antidiagonal.mp (mem_filter.mp hx).1
        rw [Rat.cast_mul, norm_mul]
        have h1 : ‖((PowerSeries.coeff x.1 (psExpand p E) : ℚ) : ℚ_[p])‖ ≤ 1 := by
          simp only [psExpand, E, PowerSeries.coeff_mk]
          split_ifs with hd
          · exact ih (x.1 / p) (lt_of_le_of_lt (Nat.div_le_self x.1 p) (by omega))
          · simp
        exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans (by simpa [H] using hfact_p x.2 hx1)
      have hpe : ‖(p : ℚ_[p]) * (ahCoeff p n : ℚ_[p])‖ ≤ (p : ℝ)⁻¹ := by
        rw [show (p : ℚ_[p]) * (ahCoeff p n : ℚ_[p]) =
            (((PowerSeries.coeff n (psExpand p E * H) : ℚ) : ℚ_[p]) -
              (if p ∣ n then (ahCoeff p (n / p) : ℚ_[p]) else 0)) -
            (((PowerSeries.coeff n (E0 ^ p) : ℚ) : ℚ_[p]) -
              (if p ∣ n then (ahCoeff p (n / p) : ℚ_[p]) else 0)) by
          have := congrArg (Rat.cast (K := ℚ_[p])) (hEp_n.symm.trans hc)
          push_cast at this; linear_combination this]
        exact (ultra_sub_le _ _).trans (max_le hRHS_mod hE0_mod)
      rw [norm_mul, Padic.norm_p] at hpe
      have hmul := mul_le_mul_of_nonneg_left hpe (Nat.cast_nonneg p)
      rwa [← mul_assoc, mul_inv_cancel₀ (by exact_mod_cast hp.ne_zero), one_mul] at hmul

/-- **Dwork Exponential Valuation Bound**: for an odd prime $p$ and all $n \in \mathbb{N}$,
$$\|a_n\|_p \le p^{\frac{2 p - 1}{p^2 (p - 1)} n},$$
so that for any $\pi$ with $\pi^{p - 1} = -p$, $\|a_n \pi^n\| \le p^{-\frac{p - 1}{p^2} n}$. -/
theorem gkDworkCoeff_norm_le {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (n : ℕ) :
    ‖(gkDworkCoeff p n : ℚ_[p])‖ ≤
      (p : ℝ) ^ (((2 * p - 1 : ℕ) : ℝ) / ((p ^ 2 * (p - 1) : ℕ) : ℝ) * (n : ℝ)) := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 0 < p - 1 := Nat.sub_pos_of_lt hp.one_lt
  set α : ℝ := ((2 * p - 1 : ℕ) : ℝ) / ((p ^ 2 * (p - 1) : ℕ) : ℝ)
  have hα_pos : 0 ≤ α := by positivity
  let A : PowerSeries ℚ := PowerSeries.mk (gkDworkCoeff p)
  let E : PowerSeries ℚ := PowerSeries.mk (ahCoeff p)
  let S : PowerSeries ℚ := PowerSeries.mk fun k ↦
    if ∃ r < k + 1, 2 ≤ r ∧ k = p ^ r then -(1 : ℚ) / (k : ℚ) else 0
  let G : PowerSeries ℚ := PowerSeries.mk fun n ↦
    ∑ k ∈ range (n + 1), PowerSeries.coeff n (S ^ k) / (k.factorial : ℚ)
  have hS0 : PowerSeries.coeff 0 S = 0 := by
    dsimp only [S]
    rw [PowerSeries.coeff_mk,
      ite_eq_right (by rintro ⟨r, _, _, hr⟩; exact (pow_pos hp.pos r).ne' hr.symm)]
  have hS_pow_zero : ∀ k m, m < k → PowerSeries.coeff m (S ^ k) = 0 := by
    intro k; induction k with
    | zero => intro m hm; omega
    | succ r ih =>
      intro m hm; rw [pow_succ, PowerSeries.coeff_mul]
      refine Finset.sum_eq_zero fun x hx ↦ ?_
      rw [mem_antidiagonal] at hx
      rcases Nat.eq_zero_or_pos x.2 with h2 | h2
      · rw [h2, hS0, mul_zero]
      · rw [ih x.1 (by omega), zero_mul]
  have hXS_coeff : ∀ k, PowerSeries.coeff k (psXDeriv S) =
      if ∃ r < k + 1, 2 ≤ r ∧ k = p ^ r then -1 else 0 := fun k ↦ by
    simp only [psXDeriv, S, PowerSeries.coeff_mk]
    split_ifs with h
    · obtain ⟨r, _, _, rfl⟩ := h
      have hne : ((p ^ r : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_pos hp.pos r).ne'
      field_simp [hne]
    · simp
  have hG_ode : psXDeriv G = psXDeriv S * G := by
    ext n; rcases Nat.eq_zero_or_pos n with rfl | hnpos
    · simp [psXDeriv, PowerSeries.coeff_mul]
    · simp only [psXDeriv, G, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
      have hL :
          (n : ℚ) * ∑ k ∈ range (n + 1), PowerSeries.coeff n (S ^ k) / (k.factorial : ℚ) =
          ∑ k ∈ Ico 1 (n + 1),
            PowerSeries.coeff n (psXDeriv (S ^ k)) / (k.factorial : ℚ) := by
        rw [Finset.mul_sum]
        have hrg : range (n + 1) = insert 0 (Ico 1 (n + 1)) := by
          ext k; simp only [mem_range, mem_insert, mem_Ico]; omega
        rw [hrg, Finset.sum_insert (by simp), pow_zero, PowerSeries.coeff_one,
          ite_eq_right hnpos.ne', zero_div, mul_zero, zero_add]
        exact Finset.sum_congr rfl fun k _ ↦ by simp [psXDeriv, mul_div_assoc]
      rw [hL]
      have hshift : ∑ k ∈ Ico 1 (n + 1),
          PowerSeries.coeff n (psXDeriv (S ^ k)) / (k.factorial : ℚ) =
          ∑ m ∈ range n, PowerSeries.coeff n (psXDeriv S * S ^ m) / (m.factorial : ℚ) := by
        refine Finset.sum_bij (fun k _ ↦ k - 1)
          (fun k hk ↦ by simp only [mem_Ico, mem_range] at hk ⊢; omega)
          (fun k₁ hk₁ k₂ hk₂ h ↦ by simp only [mem_Ico] at hk₁ hk₂; omega)
          (fun m hm ↦ ⟨m + 1, by simp only [mem_range, mem_Ico] at hm ⊢; omega,
            Nat.add_sub_cancel m 1⟩)
          fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (mem_Ico.mp hk).1
        have hfac : k.factorial = k * (k - 1).factorial := by
          conv_lhs => rw [← Nat.sub_add_cancel hk1]
          rw [Nat.factorial_succ, Nat.sub_add_cancel hk1]
        rw [psXDeriv_pow, PowerSeries.coeff_C_mul, mul_comm (S ^ (k - 1)), hfac, Nat.cast_mul,
          mul_div_mul_left _ _ (Nat.cast_ne_zero.mpr (by omega))]
      rw [hshift]
      simp_rw [PowerSeries.coeff_mul, Finset.sum_div]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      rw [mem_antidiagonal] at hx; simp_rw [mul_div_assoc, ← Finset.mul_sum]
      rcases Nat.eq_zero_or_pos x.1 with h1 | h1
      · rw [h1]; simp [psXDeriv]
      · simp only [psXDeriv, PowerSeries.coeff_mk]; congr 1
        refine (Finset.sum_subset (fun a ha ↦ mem_range.mpr ?_) fun k _ hk ↦ ?_).symm
        · have := mem_range.mp ha; omega
        · rw [hS_pow_zero k x.2 (by have := mt mem_range.mpr hk; omega), zero_div]
  have hA_eq : A = E * G := by
    let UA : PowerSeries ℚ := PowerSeries.mk fun k ↦ if k = 1 ∨ k = p then 1 else 0
    have hUA0 : PowerSeries.coeff 0 UA = 0 := by
      simp [UA, hp.ne_zero.symm]
    have hXA : psXDeriv A = UA * A := by
      ext n; rcases Nat.eq_zero_or_pos n with rfl | hpos
      · simp [psXDeriv, PowerSeries.coeff_mul, hUA0]
      · simp only [psXDeriv, A, UA, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
        rw [show n = (n - 1) + 1 by omega, gkDworkCoeff_succ p (n - 1), show n - 1 + 1 = n by omega]
        by_cases hpn : p ≤ n
        · rw [ite_eq_left hpn, ← Finset.sum_subset (s₁ := {(1, n - 1), (p, n - p)})
            (fun x hx ↦ by
              rcases mem_insert.mp hx with rfl | hx'
              · exact mem_antidiagonal.mpr (by omega)
              · rw [mem_singleton.mp hx']; exact mem_antidiagonal.mpr (by omega))
            (fun x hx hnot ↦ by
              rw [mem_antidiagonal] at hx; simp only [mem_insert, mem_singleton, not_or] at hnot
              rw [ite_eq_right fun h ↦ h.elim (fun h1 ↦ hnot.1 (Prod.ext h1 (by omega)))
                (fun hp' ↦ hnot.2 (Prod.ext hp' (by omega))), zero_mul]),
            Finset.sum_pair (fun h ↦ hp.one_lt.ne (congrArg Prod.fst h))]; simp
        · rw [ite_eq_right hpn, add_zero, Finset.sum_eq_single (1, n - 1)
            (fun x hx hne ↦ by
              rw [mem_antidiagonal] at hx
              rw [ite_eq_right fun h ↦ h.elim (fun h1 ↦ hne (Prod.ext h1 (by omega)))
                (by omega), zero_mul])
            (fun h ↦ absurd (mem_antidiagonal.mpr (by omega)) h)]; simp
    let UE : PowerSeries ℚ := PowerSeries.mk fun k ↦ if ∃ r < k + 1, k = p ^ r then 1 else 0
    have hXE : psXDeriv E = UE * E := ahSeries_ode
    have hU_eq : UE + psXDeriv S = UA := by
      ext k; simp only [map_add, UE, UA, PowerSeries.coeff_mk, hXS_coeff]
      by_cases h1 : k = 1
      · subst k
        rw [ite_eq_left ⟨0, by decide, rfl⟩, ite_eq_right (by
          rintro ⟨r, _, hr2, hr1⟩; exact (Nat.one_lt_pow (by omega) hp.one_lt).ne hr1),
          add_zero, ite_eq_left (Or.inl rfl)]
      · by_cases hpp : k = p
        · subst k
          rw [ite_eq_left ⟨1, Nat.lt_succ_of_lt hp.one_lt, by simp⟩,
            ite_eq_right (by
              rintro ⟨r, _, hr2, hrp⟩
              have : p < p ^ r := by simpa using Nat.pow_lt_pow_right hp.one_lt (by omega : 1 < r)
              omega), add_zero, ite_eq_left (Or.inr rfl)]
        · conv_rhs => rw [ite_eq_right (by tauto)]
          by_cases h2 : ∃ r < k + 1, 2 ≤ r ∧ k = p ^ r
          · obtain ⟨r, hr_m, hr2, rfl⟩ := h2
            rw [ite_eq_left ⟨r, hr_m, rfl⟩, ite_eq_left ⟨r, hr_m, hr2, rfl⟩, add_neg_cancel]
          · rw [ite_eq_right h2, add_zero, ite_eq_right]
            rintro ⟨r, hr_m, rfl⟩
            rcases r with _ | _ | r'
            · exact h1 rfl
            · exact hpp (pow_one p)
            · exact h2 ⟨r' + 2, hr_m, by omega, rfl⟩
    refine psXDeriv_ode_unique UA A (E * G) ?_ hUA0 hXA ?_
    · simp [A, E, G, ahCoeff, PowerSeries.coeff_zero_eq_constantCoeff]
    · rw [psXDeriv_mul, hXE, hG_ode, ← hU_eq]; ring
  have hS_bound : ∀ m : ℕ, ‖((PowerSeries.coeff m S : ℚ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (α * (m : ℝ) - 1 / ((p - 1 : ℕ) : ℝ)) := fun m ↦ by
    simp only [S, PowerSeries.coeff_mk]
    split_ifs with h
    · obtain ⟨r, _, hr2, rfl⟩ := h
      rw [Rat.cast_div, Rat.cast_neg, Rat.cast_one, Rat.cast_natCast, Nat.cast_pow, norm_div,
        norm_neg, norm_one, norm_pow, Padic.norm_p, inv_pow, div_inv_eq_mul, one_mul,
        ← Real.rpow_natCast]
      refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) ?_
      have hre : α * ((p ^ r : ℕ) : ℝ) - 1 / ((p - 1 : ℕ) : ℝ) =
          (((2 * p - 1 : ℕ) : ℝ) * ((p ^ (r - 2) : ℕ) : ℝ) - 1) /
            ((p - 1 : ℕ) : ℝ) := by
        have hp2_ne : ((p ^ 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 hp.ne_zero)
        have hp1_ne : ((p - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp1.ne'
        have hpr : ((p ^ r : ℕ) : ℝ) = ((p ^ 2 : ℕ) : ℝ) * ((p ^ (r - 2) : ℕ) : ℝ) := by
          exact_mod_cast (by rw [← pow_add, Nat.add_sub_cancel' hr2])
        simp only [α, Nat.cast_mul, hpr]; field_simp [hp2_ne, hp1_ne]
      rw [hre, le_div_iff₀ (by exact_mod_cast hp1)]
      have hnat_ineq : r * (p - 1) + 1 ≤ (2 * p - 1) * p ^ (r - 2) := by
        have hgen : ∀ t : ℕ, (t + 2) * (p - 1) + 1 ≤ (2 * p - 1) * p ^ t := fun t ↦ by
          induction t with
          | zero => simp; have := hp.two_le; omega
          | succ u ih =>
            rw [pow_succ, ← mul_assoc]
            have h3 : (2 * p - 1) * p ^ u * 3 ≤ (2 * p - 1) * p ^ u * p :=
              Nat.mul_le_mul_left _ (by have := hp.two_le; omega)
            nlinarith
        simpa [Nat.sub_add_cancel hr2] using hgen (r - 2)
      have hcast_ineq : ((r : ℝ) * ((p - 1 : ℕ) : ℝ) + 1) ≤
          ((2 * p - 1 : ℕ) : ℝ) * ((p ^ (r - 2) : ℕ) : ℝ) := by exact_mod_cast hnat_ineq
      linarith
    · rw [Rat.cast_zero, norm_zero]; exact Real.rpow_nonneg hp0.le _
  have hSk_bound : ∀ k m : ℕ, ‖((PowerSeries.coeff m (S ^ k) : ℚ) : ℚ_[p])‖ ≤
      (p : ℝ) ^ (α * (m : ℝ) - (k : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    intro k; induction k with
    | zero =>
      intro m; rw [pow_zero, PowerSeries.coeff_one]; split_ifs with hm
      · subst hm; simp
      · rw [Rat.cast_zero, norm_zero]; exact Real.rpow_nonneg hp0.le _
    | succ r ih =>
      intro m; rw [pow_succ, PowerSeries.coeff_mul, Rat.cast_sum]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.rpow_nonneg hp0.le _)
        fun x hx ↦ ?_
      rw [mem_antidiagonal] at hx; rw [Rat.cast_mul, norm_mul]
      calc ‖((PowerSeries.coeff x.1 (S ^ r) : ℚ) : ℚ_[p])‖ *
            ‖((PowerSeries.coeff x.2 S : ℚ) : ℚ_[p])‖
          ≤ (p : ℝ) ^ (α * (x.1 : ℝ) - (r : ℝ) / ((p - 1 : ℕ) : ℝ)) *
            (p : ℝ) ^ (α * (x.2 : ℝ) - 1 / ((p - 1 : ℕ) : ℝ)) :=
              mul_le_mul (ih x.1) (hS_bound x.2) (norm_nonneg _) (Real.rpow_nonneg hp0.le _)
        _ = (p : ℝ) ^ (α * (m : ℝ) - ((r + 1 : ℕ) : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
              rw [← Real.rpow_add hp0]; congr 1
              rw [← hx, Nat.cast_add, Nat.cast_add, Nat.cast_one]; ring
  have hG_bound : ∀ m : ℕ,
      ‖((PowerSeries.coeff m G : ℚ) : ℚ_[p])‖ ≤ (p : ℝ) ^ (α * (m : ℝ)) := by
    intro m; simp only [G, PowerSeries.coeff_mk, Rat.cast_sum]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.rpow_nonneg hp0.le _)
      fun k _ ↦ ?_
    rw [Rat.cast_div, Rat.cast_natCast, norm_div,
      Padic.norm_eq_zpow_neg_valuation (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
      Padic.valuation_natCast, zpow_neg, zpow_natCast, div_inv_eq_mul, ← Real.rpow_natCast]
    have hleg : (multiplicity p k.factorial : ℝ) ≤ (k : ℝ) / ((p - 1 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast hp1)]
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have h1 := (sub_one_mul_multiplicity_factorial_lt_of_ne_zero p hk.ne').le
        rw [mul_comm] at h1; exact_mod_cast h1
    calc ‖((PowerSeries.coeff m (S ^ k) : ℚ) : ℚ_[p])‖ *
            (p : ℝ) ^ (multiplicity p k.factorial : ℝ)
        ≤ (p : ℝ) ^ (α * (m : ℝ) - (k : ℝ) / ((p - 1 : ℕ) : ℝ)) *
          (p : ℝ) ^ ((k : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
            mul_le_mul (hSk_bound k m)
              (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le) hleg)
              (Real.rpow_nonneg hp0.le _) (Real.rpow_nonneg hp0.le _)
      _ = (p : ℝ) ^ (α * (m : ℝ)) := by rw [← Real.rpow_add hp0]; simp
  have hcA := congrArg (PowerSeries.coeff n) hA_eq
  simp only [A, PowerSeries.coeff_mk, PowerSeries.coeff_mul] at hcA; rw [hcA, Rat.cast_sum]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.rpow_nonneg hp0.le _)
    fun x hx ↦ ?_
  rw [mem_antidiagonal] at hx; rw [Rat.cast_mul, norm_mul]
  calc ‖((PowerSeries.coeff x.1 E : ℚ) : ℚ_[p])‖ *
        ‖((PowerSeries.coeff x.2 G : ℚ) : ℚ_[p])‖
      ≤ 1 * (p : ℝ) ^ (α * (x.2 : ℝ)) := mul_le_mul
        (by simpa [E] using ahCoeff_norm_le_one (p := p) x.1) (hG_bound x.2)
        (norm_nonneg _) zero_le_one
    _ ≤ (p : ℝ) ^ (α * (n : ℝ)) := by
        rw [one_mul]; refine Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hp.one_le)
          (mul_le_mul_of_nonneg_left (by exact_mod_cast (by omega : x.2 ≤ n)) hα_pos)

/-- **Boyarsky's Universal Series Identity**: for an odd prime $p$, $r \in \{0, \dots, p - 1\}$,
and $y \in \mathbb{Z}_p$:
$$\sum_{p m \ge r} a_{p m - r} \, p^m \, (y)_m =
  \begin{cases} \Gamma_p(p y) & (r = 0), \\ p y \, \Gamma_p(r + p y) & (1 \le r < p), \end{cases}$$
where $(y)_m = y(y + 1)\cdots(y + m - 1)$. -/
theorem gkBoyarsky_identity {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) :
    (∀ (r : ℕ) (y : ℤ_[p]), Summable fun m : ℕ ↦
      if r ≤ p * m then (gkDworkCoeff p (p * m - r) : ℚ_[p]) * (p : ℚ_[p]) ^ m *
        gkRisingFac (y : ℚ_[p]) m else 0) ∧
    (∀ (r : ℕ), r < p → ∀ y : ℤ_[p],
      (∑' m : ℕ, if r ≤ p * m then
          (gkDworkCoeff p (p * m - r) : ℚ_[p]) * (p : ℚ_[p]) ^ m *
            gkRisingFac (y : ℚ_[p]) m else 0) =
      if r = 0 then (gkPadicGamma p ((p : ℤ_[p]) * y) : ℚ_[p])
      else (p : ℚ_[p]) * (y : ℚ_[p]) *
        (gkPadicGamma p ((r : ℤ_[p]) + (p : ℤ_[p]) * y) : ℚ_[p])) := by
  have hp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  set α : ℝ := ((2 * p - 1 : ℕ) : ℝ) / ((p ^ 2 * (p - 1) : ℕ) : ℝ)
  have hβ_pos : 0 < 1 - α * (p : ℝ) := by
    have h1 : α * (p : ℝ) = ((2 * p - 1 : ℕ) : ℝ) / ((p * (p - 1) : ℕ) : ℝ) := by
      simp only [α, sq, Nat.cast_mul]
      field_simp [Nat.cast_ne_zero.mpr hp.ne_zero, Nat.cast_ne_zero.mpr (by omega : p - 1 ≠ 0)]
    have hp1 : 0 < p - 1 := by omega
    rw [h1, sub_pos, div_lt_one (by exact_mod_cast Nat.mul_pos hp.pos hp1)]
    exact_mod_cast (show 2 * p - 1 < p * (p - 1) by
      have h3 : 3 * (p - 1) ≤ p * (p - 1) := Nat.mul_le_mul_right (p - 1) hp3
      omega)
  have hterm_le : ∀ (r m : ℕ) (y : ℤ_[p]),
      ‖if r ≤ p * m then (gkDworkCoeff p (p * m - r) : ℚ_[p]) * (p : ℚ_[p]) ^ m *
        gkRisingFac (y : ℚ_[p]) m else 0‖ ≤ ((p : ℝ) ^ (-(1 - α * (p : ℝ)))) ^ m := by
    intro r m y; split_ifs with hrm
    · rw [norm_mul, norm_mul, norm_pow, Padic.norm_p]
      conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul hp0.le]
      refine (mul_le_of_le_one_right (by positivity)
        (gkRisingFac_norm_le_one (PadicInt.norm_le_one y) m)).trans ?_
      have h1 := gkDworkCoeff_norm_le hp2 (p * m - r)
      have h2 : α * ((p * m - r : ℕ) : ℝ) ≤ α * (p : ℝ) * (m : ℝ) := by
        rw [mul_assoc]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast Nat.sub_le (p * m) r
      calc ‖(gkDworkCoeff p (p * m - r) : ℚ_[p])‖ * (p : ℝ)⁻¹ ^ m
          ≤ (p : ℝ) ^ (α * (p : ℝ) * (m : ℝ)) * (p : ℝ) ^ (-(m : ℝ)) := by
            refine mul_le_mul (h1.trans (Real.rpow_le_rpow_of_exponent_le
              (by exact_mod_cast hp.one_le) h2)) ?_ (by positivity) (Real.rpow_nonneg hp0.le _)
            rw [Real.rpow_neg hp0.le, Real.rpow_natCast, inv_pow]
        _ = (p : ℝ) ^ (-(1 - α * (p : ℝ)) * (m : ℝ)) := by
            rw [← Real.rpow_add hp0]; congr 1; ring
    · rw [norm_zero]; exact pow_nonneg (Real.rpow_nonneg hp0.le _) m
  have hgeom : (p : ℝ) ^ (-(1 - α * (p : ℝ))) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_lt_zero.mpr hβ_pos)
  have hsum : ∀ (r : ℕ) (y : ℤ_[p]), Summable fun m : ℕ ↦
      if r ≤ p * m then (gkDworkCoeff p (p * m - r) : ℚ_[p]) * (p : ℚ_[p]) ^ m *
        gkRisingFac (y : ℚ_[p]) m else 0 := fun r y ↦
    NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
      rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
      exact squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ hterm_le r m y)
        (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp0.le _) hgeom)
  let L : ℕ → ℤ_[p] → ℚ_[p] := fun r y ↦ ∑' m : ℕ,
    if r ≤ p * m then (gkDworkCoeff p (p * m - r) : ℚ_[p]) * (p : ℚ_[p]) ^ m *
      gkRisingFac (y : ℚ_[p]) m else 0
  have hL_step : ∀ (r : ℕ) (y : ℤ_[p]),
      L (r + 1) y = -((r : ℚ_[p]) + (p : ℚ_[p]) * (y : ℚ_[p])) * L r y := by
    intro r y
    have hs1 : Summable fun m : ℕ ↦ if r ≤ p * m then (gkDworkCoeff p (p * m - r) : ℚ_[p]) *
        (p : ℚ_[p]) ^ (m + 1) * gkRisingFac (y : ℚ_[p]) (m + 1) else 0 :=
      NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero <| by
        rw [tendsto_zero_iff_norm_tendsto_zero, Nat.cofinite_eq_atTop]
        refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun m ↦ ?_)
          (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.rpow_nonneg hp0.le _) hgeom)
        split_ifs with hrm
        · have h1 := hterm_le r m y; rw [ite_eq_left hrm] at h1
          rw [pow_succ, gkRisingFac_succ,
            show (gkDworkCoeff p (p * m - r) : ℚ_[p]) * ((p : ℚ_[p]) ^ m * (p : ℚ_[p])) *
              (gkRisingFac (y : ℚ_[p]) m * ((y : ℚ_[p]) + (m : ℚ_[p]))) =
              ((gkDworkCoeff p (p * m - r) : ℚ_[p]) * (p : ℚ_[p]) ^ m *
                gkRisingFac (y : ℚ_[p]) m) *
                ((p : ℚ_[p]) * ((y : ℚ_[p]) + (m : ℚ_[p]))) by ring,
            norm_mul]
          refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans h1
          rw [norm_mul, Padic.norm_p]
          exact (mul_le_of_le_one_left (norm_nonneg _)
            (inv_le_one_of_one_le₀ (by exact_mod_cast hp.one_le))).trans
            ((IsUltrametricDist.norm_add_le_max _ _).trans
              (max_le (PadicInt.norm_le_one y) (PadicInt.norm_le_one (m : ℤ_[p]))))
        · rw [norm_zero]; exact pow_nonneg (Real.rpow_nonneg hp0.le _) m
    have hLHS : ∑' m : ℕ, (if r ≤ p * m then ((p * m - r : ℕ) : ℚ_[p]) *
        (gkDworkCoeff p (p * m - r) : ℚ_[p]) * (p : ℚ_[p]) ^ m *
          gkRisingFac (y : ℚ_[p]) m else 0) =
        L (r + 1) y + ∑' m : ℕ, (if r ≤ p * m then
          (gkDworkCoeff p (p * m - r) : ℚ_[p]) * (p : ℚ_[p]) ^ (m + 1) *
            gkRisingFac (y : ℚ_[p]) (m + 1) else 0) := by
      have hsh_eq : ∀ m : ℕ, (if r ≤ p * m then (gkDworkCoeff p (p * m - r) : ℚ_[p]) *
          (p : ℚ_[p]) ^ (m + 1) * gkRisingFac (y : ℚ_[p]) (m + 1) else 0) =
          if r + p ≤ p * (m + 1) then (gkDworkCoeff p (p * (m + 1) - r - p) : ℚ_[p]) *
            (p : ℚ_[p]) ^ (m + 1) * gkRisingFac (y : ℚ_[p]) (m + 1) else 0 := fun m ↦ by
        have hiff : r + p ≤ p * (m + 1) ↔ r ≤ p * m := by rw [mul_add, mul_one]; omega
        by_cases h : r ≤ p * m
        · rw [ite_eq_left h, ite_eq_left (hiff.mpr h),
            show p * (m + 1) - r - p = p * m - r by rw [mul_add, mul_one]; omega]
        · rw [ite_eq_right h, ite_eq_right (mt hiff.mp h)]
      have hsum_sh : Summable fun m : ℕ ↦ if r + p ≤ p * m then
          (gkDworkCoeff p (p * m - r - p) : ℚ_[p]) * (p : ℚ_[p]) ^ m *
            gkRisingFac (y : ℚ_[p]) m else 0 := by
        rw [← summable_nat_add_iff 1]; exact hs1.congr hsh_eq
      have hshift : (∑' m : ℕ, if r ≤ p * m then (gkDworkCoeff p (p * m - r) : ℚ_[p]) *
          (p : ℚ_[p]) ^ (m + 1) * gkRisingFac (y : ℚ_[p]) (m + 1) else 0) =
          ∑' m : ℕ, if r + p ≤ p * m then (gkDworkCoeff p (p * m - r - p) : ℚ_[p]) *
            (p : ℚ_[p]) ^ m * gkRisingFac (y : ℚ_[p]) m else 0 := by
        symm; rw [hsum_sh.tsum_eq_zero_add, mul_zero, ite_eq_right (by omega), zero_add]
        exact tsum_congr fun m ↦ (hsh_eq m).symm
      rw [hshift, ← (hsum (r + 1) y).tsum_add hsum_sh]
      refine tsum_congr fun m ↦ ?_
      by_cases hrm : r ≤ p * m
      · rw [ite_eq_left hrm]
        rcases eq_or_lt_of_le hrm with heq | hlt
        · rw [← heq, Nat.sub_self, Nat.cast_zero, zero_mul, zero_mul, zero_mul,
            ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
        · have hrec := congrArg (Rat.cast (K := ℚ_[p])) (gkDworkCoeff_succ p (p * m - r - 1))
          rw [show p * m - r - 1 + 1 = p * m - r by omega, Rat.cast_mul, Rat.cast_natCast,
            Rat.cast_add] at hrec
          rw [hrec, show p * m - (r + 1) = p * m - r - 1 by omega]
          by_cases hpr : r + p ≤ p * m
          · rw [ite_eq_left (by omega : p ≤ p * m - r),
              ite_eq_left (by omega : r + 1 ≤ p * m), ite_eq_left hpr]; ring
          · rw [ite_eq_right (by omega : ¬p ≤ p * m - r),
              ite_eq_left (by omega : r + 1 ≤ p * m),
              ite_eq_right hpr, Rat.cast_zero, add_zero, add_zero]
      · rw [ite_eq_right hrm, ite_eq_right (by omega), ite_eq_right (by omega), add_zero]
    have hLHS2 : ∑' m : ℕ, (if r ≤ p * m then ((p * m - r : ℕ) : ℚ_[p]) *
        (gkDworkCoeff p (p * m - r) : ℚ_[p]) * (p : ℚ_[p]) ^ m *
          gkRisingFac (y : ℚ_[p]) m else 0) =
        (∑' m : ℕ, if r ≤ p * m then (gkDworkCoeff p (p * m - r) : ℚ_[p]) *
          (p : ℚ_[p]) ^ (m + 1) * gkRisingFac (y : ℚ_[p]) (m + 1) else 0) -
        ((r : ℚ_[p]) + (p : ℚ_[p]) * (y : ℚ_[p])) * L r y := by
      rw [show ((r : ℚ_[p]) + (p : ℚ_[p]) * (y : ℚ_[p])) * L r y =
          ∑' m : ℕ, ((r : ℚ_[p]) + (p : ℚ_[p]) * (y : ℚ_[p])) * (if r ≤ p * m then
            (gkDworkCoeff p (p * m - r) : ℚ_[p]) * (p : ℚ_[p]) ^ m *
              gkRisingFac (y : ℚ_[p]) m else 0) from (tsum_mul_left).symm,
        ← hs1.tsum_sub ((hsum r y).mul_left _)]
      refine tsum_congr fun m ↦ ?_
      split_ifs with hrm
      · rw [Nat.cast_sub hrm, Nat.cast_mul, pow_succ, gkRisingFac_succ]; ring
      · simp
    linear_combination hLHS2 - hLHS
  have hL_wrap : ∀ y : ℤ_[p], L p y = (p : ℚ_[p]) * (y : ℚ_[p]) * L 0 (y + 1) := by
    intro y; dsimp only [L]
    rw [Summable.tsum_eq_zero_add (hsum p y), mul_zero, ite_eq_right (by omega), zero_add,
      ← tsum_mul_left]
    refine tsum_congr fun m ↦ ?_
    rw [ite_eq_left (by rw [mul_add, mul_one]; omega), ite_eq_left (Nat.zero_le _),
      show p * (m + 1) - p = p * m by rw [mul_add, mul_one, Nat.add_sub_cancel],
      Nat.sub_zero, pow_succ, gkRisingFac_shift, PadicInt.coe_add, PadicInt.coe_one]; ring
  have hL_cont : ∀ r : ℕ, Continuous (L r) := fun r ↦
    continuous_tsum (fun m ↦ by
      split_ifs
      · exact continuous_const.mul (gkRisingFac_continuous p m)
      · exact continuous_const)
      (summable_geometric_of_lt_one (Real.rpow_nonneg hp0.le _) hgeom)
      (fun m y ↦ hterm_le r m y)
  have hL_iter : ∀ (r : ℕ) (y : ℤ_[p]),
      L r y = (∏ j ∈ range r, -((j : ℚ_[p]) + (p : ℚ_[p]) * (y : ℚ_[p]))) * L 0 y := by
    intro r y; induction r with
    | zero => simp
    | succ k ih => rw [hL_step k y, ih, Finset.prod_range_succ]; ring
  have hL0_step : ∀ y : ℤ_[p],
      L 0 (y + 1) =
        -(∏ j ∈ Ico 1 p, ((j : ℚ_[p]) + (p : ℚ_[p]) * (y : ℚ_[p]))) * L 0 y := by
    have hnz : ∀ y : ℤ_[p], y ≠ 0 →
        L 0 (y + 1) =
          -(∏ j ∈ Ico 1 p, ((j : ℚ_[p]) + (p : ℚ_[p]) * (y : ℚ_[p]))) * L 0 y := by
      intro y hy
      have hpy : (p : ℚ_[p]) * (y : ℚ_[p]) ≠ 0 :=
        mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) (PadicInt.coe_ne_zero.mpr hy)
      apply mul_left_cancel₀ hpy
      rw [← hL_wrap y, hL_iter p y]
      have hrg : range p = insert 0 (Ico 1 p) := by
        ext j; simp only [mem_range, mem_insert, mem_Ico]; have := hp.pos; omega
      rw [hrg, Finset.prod_insert (by simp), Nat.cast_zero, zero_add,
        Finset.prod_neg, Nat.card_Ico, (Nat.Prime.even_sub_one hp hp2).neg_one_pow, one_mul]; ring
    intro y
    by_cases hy : y = 0
    · subst hy
      have hseq : Tendsto (fun k : ℕ ↦ (p : ℤ_[p]) ^ k) atTop (𝓝 (0 : ℤ_[p])) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        exact (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (Nat.cast_nonneg p))
          (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))).congr fun k ↦ by
            rw [norm_pow, PadicInt.norm_p]
      have h1 : Tendsto (fun k : ℕ ↦ L 0 ((p : ℤ_[p]) ^ k + 1)) atTop (𝓝 (L 0 (0 + 1))) :=
        ((hL_cont 0).comp (continuous_id.add (continuous_const (y := (1 : ℤ_[p]))))).continuousAt
          |>.tendsto.comp hseq
      let G0 : ℤ_[p] → ℚ_[p] := fun z ↦
        -(∏ j ∈ Ico 1 p, ((j : ℚ_[p]) + (p : ℚ_[p]) * (z : ℚ_[p]))) * L 0 z
      have hG0_cont : Continuous G0 := by
        have hprod : ∀ s : Finset ℕ, Continuous fun z : ℤ_[p] ↦
            ∏ j ∈ s, ((j : ℚ_[p]) + (p : ℚ_[p]) * (z : ℚ_[p])) := by
          classical
          intro s; induction s using Finset.induction_on with
          | empty => simpa using continuous_const
          | insert a s ha ih =>
            simp_rw [Finset.prod_insert ha]
            exact (continuous_const.add
              (continuous_const.mul PadicInt.isOpenEmbedding_coe.continuous)).mul ih
        exact (hprod (Ico 1 p)).neg.mul (hL_cont 0)
      have h2 : Tendsto (fun k : ℕ ↦ G0 ((p : ℤ_[p]) ^ k)) atTop (𝓝 (G0 0)) :=
        hG0_cont.continuousAt.tendsto.comp hseq
      exact tendsto_nhds_unique h1 (h2.congr fun k ↦ (hnz _ (pow_ne_zero k
        (Nat.cast_ne_zero.mpr hp.ne_zero))).symm)
    · exact hnz y hy
  have hlt_p : ∀ y : ℤ_[p], ‖(p : ℤ_[p]) * y‖ < 1 := fun y ↦ by
    rw [norm_mul, PadicInt.norm_p]
    exact (mul_le_of_le_one_right (inv_nonneg.mpr (Nat.cast_nonneg p))
      (PadicInt.norm_le_one y)).trans_lt (inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.one_lt))
  have hG_iter : ∀ (r : ℕ), r ≤ p → ∀ y : ℤ_[p],
      (gkPadicGamma p ((r : ℤ_[p]) + (p : ℤ_[p]) * y) : ℚ_[p]) =
      (if r = 0 then 1
        else -(∏ j ∈ Ico 1 r, -((j : ℚ_[p]) + (p : ℚ_[p]) * (y : ℚ_[p])))) *
        (gkPadicGamma p ((p : ℤ_[p]) * y) : ℚ_[p]) := by
    intro r hr y; induction r with
    | zero => simp
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hkpos
      · rw [Nat.cast_one, add_comm, (gkPadicGamma_props hp2).2.2.2.2.2.1 _ (hlt_p y),
          PadicInt.coe_neg]; simp
      · have h1 : ‖(k : ℤ_[p]) + (p : ℤ_[p]) * y‖ = 1 := by
          have hk1 : ‖(k : ℤ_[p])‖ = 1 := PadicInt.norm_natCast_eq_one_iff.mpr
            (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hkpos (by omega)))
          rw [IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by rw [hk1]; exact (hlt_p y).ne'),
            hk1, max_eq_left (hlt_p y).le]
        rw [Nat.cast_succ,
          show (k : ℤ_[p]) + 1 + (p : ℤ_[p]) * y =
            ((k : ℤ_[p]) + (p : ℤ_[p]) * y) + 1 by ring,
          (gkPadicGamma_props hp2).2.2.2.2.1 _ h1, PadicInt.coe_mul, PadicInt.coe_neg,
          PadicInt.coe_add, PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_natCast,
          ih (by omega), ite_eq_right hkpos.ne', ite_eq_right (Nat.succ_ne_zero k)]
        have hIco : Ico 1 (k + 1) = insert k (Ico 1 k) := by
          ext j; simp only [mem_Ico, mem_insert]; omega
        rw [hIco, Finset.prod_insert (by simp)]; ring
  have hL0_eq : ∀ y : ℤ_[p], L 0 y = (gkPadicGamma p ((p : ℤ_[p]) * y) : ℚ_[p]) := by
    have hnat0 : ∀ q : ℕ,
        L 0 (q : ℤ_[p]) = (gkPadicGamma p ((p : ℤ_[p]) * (q : ℤ_[p])) : ℚ_[p]) := by
      intro q; induction q with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, gkPadicGamma_zero hp2, PadicInt.coe_one, L]
        rw [tsum_eq_single 0 (fun m hm ↦ by
          obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
          rw [gkRisingFac_shift, PadicInt.coe_zero, zero_mul, mul_zero, ite_self])]
        simp [gkRisingFac]
      | succ k ih =>
        rw [Nat.cast_succ, hL0_step (k : ℤ_[p]), ih, mul_add, mul_one,
          add_comm ((p : ℤ_[p]) * k), hG_iter p le_rfl (k : ℤ_[p]), ite_eq_right hp.ne_zero,
          Finset.prod_neg, Nat.card_Ico, (Nat.Prime.even_sub_one hp hp2).neg_one_pow, one_mul]
    have hcG : Continuous (fun y : ℤ_[p] ↦ (gkPadicGamma p ((p : ℤ_[p]) * y) : ℚ_[p])) :=
      PadicInt.isOpenEmbedding_coe.continuous.comp
        ((gkPadicGamma_props hp2).2.2.2.1.comp (continuous_const.mul continuous_id))
    exact fun y ↦ congrFun ((hL_cont 0).ext_on PadicInt.denseRange_natCast hcG
      (by rintro _ ⟨q, rfl⟩; exact hnat0 q)) y
  refine ⟨hsum, fun r hr y ↦ ?_⟩
  rcases Nat.eq_zero_or_pos r with rfl | hrpos
  · simpa [L] using hL0_eq y
  · rw [ite_eq_right hrpos.ne']
    change L r y = _
    rw [hL_iter r y, hL0_eq y, hG_iter r hr.le y, ite_eq_right hrpos.ne']
    have hrg : range r = insert 0 (Ico 1 r) := by
      ext j; simp only [mem_range, mem_insert, mem_Ico]; omega
    rw [hrg, Finset.prod_insert (by simp), Nat.cast_zero, zero_add]; ring

end Boyarsky

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
