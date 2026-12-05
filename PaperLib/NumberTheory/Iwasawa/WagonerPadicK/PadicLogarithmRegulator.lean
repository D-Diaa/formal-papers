/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import PaperLib.NumberTheory.Iwasawa.WagonerPadicK.ContinuousLazardChern
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# Wagoner's $p$-adic Matrix Logarithm and Borel–Wagoner Regulator Bounds

Formalizes Wagoner's $p$-adic matrix logarithm and Borel–Wagoner continuous $K$-theory regulator
tower (Wagoner 1976, *SLNM* **551**, pp. 241–248) over `ContinuousLazardChern`: integral Mercator
coefficients, stabilized mod-$p^M$ matrix logarithm (`padicMatrixLogMod`), formal Mercator
additivity and global $K_1$-regulator (`wagonerK1RegulatorMod`), Henselian/Nakayama surjectivity,
$(p - 1)$-torsion kernel bounds, and concrete evaluations over $\mathbb{Z}_5$ and $\mathbb{Z}_7$.
-/

public noncomputable section

open Matrix
open scoped BigOperators
open PaperLib.NumberTheory.Iwasawa.WagonerPadicK.ContinuousLazardChern

namespace PaperLib.NumberTheory.Iwasawa.WagonerPadicK.PadicLogarithmRegulator

/-! ### 1. $p$-adic Valuation Bounds and Integral Mercator Coefficients -/

/-- Wagoner's convergence regime ($k \ge 1$ for $p \ge 3$, $k \ge 2$ for $p = 2$). -/
def IsWagonerLogExponent (p k : ℕ) : Prop := (3 ≤ p ∧ 1 ≤ k) ∨ (p = 2 ∧ 2 ≤ k)

/-- Odd primes $p \ge 3$ satisfy `IsWagonerLogExponent p k` for $k \ge 1$. -/
theorem isWagonerLogExponent_odd {p k : ℕ} (hp : 3 ≤ p) (hk : 1 ≤ k) : IsWagonerLogExponent p k :=
  Or.inl ⟨hp, hk⟩

/-- At $p = 2$, every $k \ge 2$ satisfies `IsWagonerLogExponent 2 k`. -/
theorem isWagonerLogExponent_two {k : ℕ} (hk : 2 ≤ k) : IsWagonerLogExponent 2 k := Or.inr ⟨rfl, hk⟩

/-- Every `IsWagonerLogExponent p k` satisfies $p \ge 2$ and $k \ge 1$. -/
theorem two_le_and_one_le_of_isWagonerLogExponent {p k : ℕ} (h : IsWagonerLogExponent p k) :
    2 ≤ p ∧ 1 ≤ k := by
  rcases h with ⟨hp, hk⟩ | ⟨hp, hk⟩
  · exact ⟨by omega, hk⟩
  · exact ⟨by omega, by omega⟩

/-- Exact natural $p$-adic valuation $v_p(j)$. -/
@[expose] def natPadicOrd (p j : ℕ) : ℕ := j.factorization p

/-- Prime-to-$p$ factor $u_p(j) = j / p^{v_p(j)}$. -/
@[expose] def natPadicUnitPart (p j : ℕ) : ℕ := j / p ^ natPadicOrd p j

/-- Exact factorization $p^{v_p(j)} \cdot u_p(j) = j$. -/
theorem pow_natPadicOrd_mul_unitPart (p j : ℕ) :
    p ^ natPadicOrd p j * natPadicUnitPart p j = j := Nat.ordProj_mul_ordCompl_eq_self j p

/-- Coprimality $\gcd(p, u_p(j)) = 1$ for $j \ge 1$. -/
theorem coprime_natPadicUnitPart (p j : ℕ) [hp : Fact p.Prime] (hj : 1 ≤ j) :
    p.Coprime (natPadicUnitPart p j) := Nat.coprime_ordCompl hp.out (by omega)

/-- Vanishing of $v_p(j)$ whenever $p \nmid j$. -/
theorem natPadicOrd_eq_zero_of_not_dvd {p j : ℕ} (hndvd : ¬ p ∣ j) : natPadicOrd p j = 0 := by
  by_contra hne
  exact hndvd (dvd_trans (dvd_pow_self p hne)
    ⟨natPadicUnitPart p j, (pow_natPadicOrd_mul_unitPart p j).symm⟩)

/-- Vanishing $v_p(1) = 0$. -/
@[simp] theorem natPadicOrd_one {p : ℕ} [hp : Fact p.Prime] : natPadicOrd p 1 = 0 :=
  natPadicOrd_eq_zero_of_not_dvd fun h ↦ not_le_of_gt hp.out.one_lt (Nat.le_of_dvd Nat.one_pos h)

/-- Unit part $u_p(1) = 1$. -/
@[simp] theorem natPadicUnitPart_one {p : ℕ} [Fact p.Prime] : natPadicUnitPart p 1 = 1 := by
  have h := pow_natPadicOrd_mul_unitPart p 1
  rwa [natPadicOrd_one, pow_zero, one_mul] at h

/-- Self-valuation $v_p(p) = 1$ for every prime $p$. -/
@[simp] theorem natPadicOrd_self (p : ℕ) [hp : Fact p.Prime] : natPadicOrd p p = 1 := by
  have hp2 : 2 ≤ p := hp.out.two_le
  have hfact := pow_natPadicOrd_mul_unitPart p p
  have hcop := coprime_natPadicUnitPart p p (by omega)
  by_cases hv0 : natPadicOrd p p = 0
  · rw [hv0, pow_zero, one_mul] at hfact
    rw [hfact, Nat.coprime_self] at hcop
    omega
  · by_cases hv1 : natPadicOrd p p = 1
    · exact hv1
    · have hle_j := Nat.le_of_dvd (by omega) ⟨natPadicUnitPart p p, hfact.symm⟩
      have hpow_ge : p ^ 2 ≤ p ^ natPadicOrd p p := Nat.pow_le_pow_right (by omega) (by omega)
      have hp_sq : p * 2 ≤ p ^ 2 := sq p ▸ Nat.mul_le_mul_left p hp2
      omega

private theorem succ_le_two_pow : ∀ v : ℕ, v + 1 ≤ 2 ^ v
  | 0 => by simp
  | v + 1 => by
      have := succ_le_two_pow v
      rw [pow_succ' 2 v]
      omega

private theorem two_mul_add_one_le_three_pow : ∀ v : ℕ, 1 ≤ v → 2 * v + 1 ≤ 3 ^ v
  | 0, hv => absurd hv (by omega)
  | 1, _ => by norm_num
  | v + 2, _ => by
      have := two_mul_add_one_le_three_pow (v + 1) (by omega)
      rw [show 3 ^ (v + 2) = 3 * 3 ^ (v + 1) from pow_succ' 3 (v + 1)]
      omega

private theorem pow_natPadicOrd_le {p j : ℕ} (hj : 1 ≤ j) : p ^ natPadicOrd p j ≤ j :=
  Nat.le_of_dvd hj ⟨natPadicUnitPart p j, (pow_natPadicOrd_mul_unitPart p j).symm⟩

/-- Bound $v_p(j) \le M$ for $p \ge 2$ and $1 \le j \le 2 M$. -/
theorem natPadicOrd_le_of_le_two_mul {p M j : ℕ} (hp : 2 ≤ p) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * M) :
    natPadicOrd p j ≤ M := by
  by_contra hgt
  have hbase := succ_le_two_pow M
  have h2 := (Nat.pow_le_pow_left hp (M + 1)).trans
    (Nat.pow_le_pow_right (by omega) (by omega) : p ^ (M + 1) ≤ p ^ natPadicOrd p j)
  have h4 := pow_natPadicOrd_le (p := p) hj1
  omega

/-- Cauchy valuation growth $v_p(j) + M + 1 \le k j$ for $j > 2 M$. -/
theorem cauchy_exponent_bound {p k M j : ℕ} (hexp : IsWagonerLogExponent p k) (hj : 2 * M < j) :
    natPadicOrd p j + M + 1 ≤ k * j := by
  have hpow_le := pow_natPadicOrd_le (p := p) (show 1 ≤ j by omega)
  rcases hexp with ⟨hp3, hk1⟩ | ⟨rfl, hk2⟩
  · have hkj := Nat.le_mul_of_pos_left j (show 0 < k by omega)
    by_cases hv : natPadicOrd p j = 0
    · omega
    · have h3 := (two_mul_add_one_le_three_pow (natPadicOrd p j) (by omega)).trans
        (Nat.pow_le_pow_left hp3 (natPadicOrd p j))
      omega
  · have h2 := succ_le_two_pow (natPadicOrd 2 j)
    have hkj := Nat.mul_le_mul_right j hk2
    omega

/-- Strict positivity $v_p(j) + 1 \le k j$ for $j \ge 1$. -/
theorem natPadicOrd_add_one_le_mul {p k j : ℕ} (hexp : IsWagonerLogExponent p k) (hj : 1 ≤ j) :
    natPadicOrd p j + 1 ≤ k * j := cauchy_exponent_bound (M := 0) hexp (by omega)

/-- Tangent valuation bound $v_p(j) + k + 1 \le k j$ for $j \ge 2$. -/
theorem tangent_exponent_bound_succ {p k j : ℕ} (hexp : IsWagonerLogExponent p k) (hj : 2 ≤ j) :
    natPadicOrd p j + k + 1 ≤ k * j := by
  have hpow_le := pow_natPadicOrd_le (p := p) (show 1 ≤ j by omega)
  rcases hexp with ⟨hp3, hk1⟩ | ⟨rfl, hk2⟩
  · have hsub := Nat.mul_le_mul_right (j - 1) hk1
    have hdist : k + k * (j - 1) = k * j := by
      rcases j with _ | j'
      · omega
      · simp only [Nat.add_sub_cancel]
        ring
    by_cases hv : natPadicOrd p j = 0
    · omega
    · have h3 := (two_mul_add_one_le_three_pow (natPadicOrd p j) (by omega)).trans
        (Nat.pow_le_pow_left hp3 (natPadicOrd p j))
      omega
  · by_cases hj2 : j = 2
    · subst hj2
      let _ : Fact (Nat.Prime 2) := ⟨by norm_num⟩
      rw [natPadicOrd_self 2]
      omega
    · have h2 := succ_le_two_pow (natPadicOrd 2 j)
      have hprod := Nat.mul_le_mul_left (k - 1) (show 3 ≤ j by omega)
      have hexpnd : (k - 1) * j + j = k * j := by
        rcases k with _ | k'
        · omega
        · simp only [Nat.add_sub_cancel]
          ring
      omega

/-- Odd-prime quadratic bound $v_p(j) + 2 k \le k j$ for $p \ge 3$, $k \ge 1$, $j \ge 2$. -/
theorem odd_prime_quadratic_exponent_bound {p k j : ℕ} (hp3 : 3 ≤ p) (hk1 : 1 ≤ k) (hj : 2 ≤ j) :
    natPadicOrd p j + 2 * k ≤ k * j := by
  by_cases hj2 : j = 2
  · subst hj2
    have hndvd : ¬ p ∣ 2 := fun hdvd ↦ by
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    rw [natPadicOrd_eq_zero_of_not_dvd hndvd]
    omega
  · have hpow_le := pow_natPadicOrd_le (p := p) (show 1 ≤ j by omega)
    have hv_plus_two : natPadicOrd p j + 2 ≤ j := by
      by_cases hv0 : natPadicOrd p j = 0
      · omega
      · by_cases hv1 : natPadicOrd p j = 1
        · rw [hv1, pow_one] at hpow_le
          omega
        · have h3 := (two_mul_add_one_le_three_pow (natPadicOrd p j) (by omega)).trans
            (Nat.pow_le_pow_left hp3 (natPadicOrd p j))
          omega
    have hprod := Nat.mul_le_mul_right (k - 1) (show 3 ≤ j by omega)
    have hexpnd : j * (k - 1) + j = k * j := by
      rcases k with _ | k'
      · omega
      · simp only [Nat.add_sub_cancel]
        ring
    omega

/-- **Sharpness at $p = 2, k = 1$**: `IsWagonerLogExponent 2 1` and $v_2(2) + 2 \le 2$ fail. -/
theorem not_isWagonerLogExponent_two_one :
    ¬ IsWagonerLogExponent 2 1 ∧ ¬ (natPadicOrd 2 2 + 1 + 1 ≤ 1 * 2) := by
  let _ : Fact (Nat.Prime 2) := ⟨by norm_num⟩
  refine ⟨fun hexp ↦ ?_, ?_⟩
  · rcases hexp with ⟨hp3, _⟩ | ⟨_, hk2⟩
    · omega
    · omega
  · rw [natPadicOrd_self 2]
    omega

/-- Invertibility of $u_p(j)$ in $\mathbb{Z}_p$ for $j \ge 1$. -/
theorem isUnit_natPadicUnitPart (p j : ℕ) [Fact p.Prime] (hj : 1 ≤ j) :
    IsUnit ((natPadicUnitPart p j : ℕ) : ℤ_[p]) := by
  refine isUnit_padicInt_of_toZMod_ne_zero p ?_
  rw [map_natCast]
  exact ((ZMod.isUnit_iff_coprime (natPadicUnitPart p j) p).mpr
    (coprime_natPadicUnitPart p j hj).symm).ne_zero

/-- Inverse in $\mathbb{Z}_p$ of $u_p(j)$ for $j \ge 1$. -/
@[expose] def padicUnitPartInv (p j : ℕ) [Fact p.Prime] : ℤ_[p] :=
  if hj : 1 ≤ j then (((isUnit_natPadicUnitPart p j hj).unit⁻¹ : ℤ_[p]ˣ) : ℤ_[p]) else 0

/-- Multiplicative inverse law $u_p(j) \cdot \mathrm{padicUnitPartInv}(p, j) = 1$. -/
theorem natPadicUnitPart_mul_inv (p j : ℕ) [Fact p.Prime] (hj : 1 ≤ j) :
    ((natPadicUnitPart p j : ℕ) : ℤ_[p]) * padicUnitPartInv p j = 1 := by
  unfold padicUnitPartInv
  split_ifs
  exact IsUnit.mul_val_inv (isUnit_natPadicUnitPart p j hj)

/-- Value $\mathrm{padicUnitPartInv}(p, 1) = 1$. -/
@[simp] theorem padicUnitPartInv_one (p : ℕ) [Fact p.Prime] : padicUnitPartInv p 1 = 1 := by
  have h := natPadicUnitPart_mul_inv p 1 le_rfl
  rwa [natPadicUnitPart_one, Nat.cast_one, one_mul] at h

/-- Integral Mercator coefficient $(-1)^{j-1} p^{k j} / j \in \mathbb{Z}_p$. -/
@[expose] def mercatorCoeff (p k j : ℕ) [Fact p.Prime] : ℤ_[p] :=
  if 1 ≤ j then
    (-1 : ℤ_[p]) ^ (j - 1) * ((p : ℤ_[p]) ^ (k * j - natPadicOrd p j)) * padicUnitPartInv p j
  else 0

/-- Divided Mercator coefficient $p^{-1} (-1)^{j-1} p^{k j} / j \in \mathbb{Z}_p$. -/
@[expose] def dividedMercatorCoeff (p k j : ℕ) [Fact p.Prime] : ℤ_[p] :=
  if 1 ≤ j then
    (-1 : ℤ_[p]) ^ (j - 1) * ((p : ℤ_[p]) ^ (k * j - natPadicOrd p j - 1)) * padicUnitPartInv p j
  else 0

private theorem mercatorCoeff_of_pos {p k j : ℕ} [Fact p.Prime] (hj : 1 ≤ j) :
    mercatorCoeff p k j = (-1 : ℤ_[p]) ^ (j - 1) *
      ((p : ℤ_[p]) ^ (k * j - natPadicOrd p j)) * padicUnitPartInv p j := by
  unfold mercatorCoeff
  split_ifs
  rfl

private theorem dividedMercatorCoeff_of_pos {p k j : ℕ} [Fact p.Prime] (hj : 1 ≤ j) :
    dividedMercatorCoeff p k j = (-1 : ℤ_[p]) ^ (j - 1) *
      ((p : ℤ_[p]) ^ (k * j - natPadicOrd p j - 1)) * padicUnitPartInv p j := by
  unfold dividedMercatorCoeff
  split_ifs
  rfl

/-- Zero-index value of `mercatorCoeff`. -/
@[simp] theorem mercatorCoeff_zero (p k : ℕ) [Fact p.Prime] : mercatorCoeff p k 0 = 0 := rfl

/-- First-order value $\mathrm{mercatorCoeff}(p, k, 1) = p^k$. -/
@[simp] theorem mercatorCoeff_one (p k : ℕ) [Fact p.Prime] :
    mercatorCoeff p k 1 = (p : ℤ_[p]) ^ k := by
  rw [mercatorCoeff_of_pos le_rfl, Nat.sub_self, pow_zero, one_mul, mul_one, natPadicOrd_one,
    Nat.sub_zero, padicUnitPartInv_one, mul_one]

/-- First-order divided value $\mathrm{dividedMercatorCoeff}(p, k, 1) = p^{k-1}$. -/
@[simp] theorem dividedMercatorCoeff_one (p k : ℕ) [Fact p.Prime] :
    dividedMercatorCoeff p k 1 = (p : ℤ_[p]) ^ (k - 1) := by
  rw [dividedMercatorCoeff_of_pos le_rfl, Nat.sub_self, pow_zero, one_mul, mul_one, natPadicOrd_one,
    Nat.sub_zero, padicUnitPartInv_one, mul_one]

/-- Relation $p \cdot \mathrm{dividedMercatorCoeff}(p, k, j) = \mathrm{mercatorCoeff}(p, k, j)$. -/
theorem p_mul_dividedMercatorCoeff_eq (p k j : ℕ) [Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (hj : 1 ≤ j) :
    (p : ℤ_[p]) * dividedMercatorCoeff p k j = mercatorCoeff p k j := by
  have hbound := natPadicOrd_add_one_le_mul hexp hj
  have hexp_eq : k * j - natPadicOrd p j = (k * j - natPadicOrd p j - 1) + 1 := by omega
  rw [dividedMercatorCoeff_of_pos hj, mercatorCoeff_of_pos hj]
  conv_rhs => rw [hexp_eq, pow_succ]
  ring

/-- Characteristic equation $j \cdot \mathrm{mercatorCoeff}(p, k, j) = (-1)^{j-1} p^{k j}$. -/
theorem mul_mercatorCoeff_eq (p k j : ℕ) [Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (hj : 1 ≤ j) :
    ((j : ℕ) : ℤ_[p]) * mercatorCoeff p k j = (-1 : ℤ_[p]) ^ (j - 1) * ((p : ℤ_[p]) ^ (k * j)) := by
  have hbound := natPadicOrd_add_one_le_mul hexp hj
  have hj_eq : ((j : ℕ) : ℤ_[p]) =
      ((p : ℤ_[p]) ^ natPadicOrd p j) * ((natPadicUnitPart p j : ℕ) : ℤ_[p]) := by
    exact_mod_cast (pow_natPadicOrd_mul_unitPart p j).symm
  have hpow : ((p : ℤ_[p]) ^ (k * j)) =
      ((p : ℤ_[p]) ^ natPadicOrd p j) * ((p : ℤ_[p]) ^ (k * j - natPadicOrd p j)) := by
    rw [← pow_add, show natPadicOrd p j + (k * j - natPadicOrd p j) = k * j by omega]
  rw [mercatorCoeff_of_pos hj, hj_eq, hpow]
  calc ((p : ℤ_[p]) ^ natPadicOrd p j * (natPadicUnitPart p j : ℤ_[p])) *
        ((-1 : ℤ_[p]) ^ (j - 1) * (p : ℤ_[p]) ^ (k * j - natPadicOrd p j) * padicUnitPartInv p j)
      = (-1 : ℤ_[p]) ^ (j - 1) *
          ((p : ℤ_[p]) ^ natPadicOrd p j * (p : ℤ_[p]) ^ (k * j - natPadicOrd p j)) *
          ((natPadicUnitPart p j : ℤ_[p]) * padicUnitPartInv p j) := by ring
    _ = _ := by rw [natPadicUnitPart_mul_inv p j hj, mul_one]

private theorem toZModPow_eq_zero_of_pow_le {p M e : ℕ} [Fact p.Prime] (hMe : M ≤ e) (z : ℤ_[p]) :
    PadicInt.toZModPow M (((p : ℤ_[p]) ^ e) * z) = 0 := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  exact ⟨((p : ℤ_[p]) ^ (e - M)) * z, by rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hMe]⟩

private theorem toZModPow_dividedCoeff_mul_eq_zero {p k M j : ℕ} [Fact p.Prime] (hj : 1 ≤ j)
    (hb : natPadicOrd p j + M + 1 ≤ k * j) (z : ℤ_[p]) :
    PadicInt.toZModPow M (dividedMercatorCoeff p k j * z) = 0 := by
  rw [dividedMercatorCoeff_of_pos hj]
  have hrew : ((-1 : ℤ_[p]) ^ (j - 1) * ((p : ℤ_[p]) ^ (k * j - natPadicOrd p j - 1)) *
      padicUnitPartInv p j) * z = ((p : ℤ_[p]) ^ (k * j - natPadicOrd p j - 1)) *
        ((-1 : ℤ_[p]) ^ (j - 1) * padicUnitPartInv p j * z) := by ring
  rw [hrew]
  exact toZModPow_eq_zero_of_pow_le (by omega) _

/-- Modulo-$p^M$ vanishing of `dividedMercatorCoeff` and `mercatorCoeff` for $j > 2 M$. -/
theorem toZModPow_mercatorCoeff_eq_zero_of_gt (p k M j : ℕ) [Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (hj : 2 * M < j) :
    PadicInt.toZModPow M (dividedMercatorCoeff p k j) = 0 ∧
      PadicInt.toZModPow M (mercatorCoeff p k j) = 0 := by
  have hdiv : PadicInt.toZModPow M (dividedMercatorCoeff p k j) = 0 := by
    simpa only [mul_one] using toZModPow_dividedCoeff_mul_eq_zero (p := p) (k := k) (M := M)
      (j := j) (by omega) (cauchy_exponent_bound hexp hj) 1
  exact ⟨hdiv, by rw [← p_mul_dividedMercatorCoeff_eq p k j hexp (by omega), map_mul, hdiv,
    mul_zero]⟩

private theorem zmod_pow_zero_eq (p : ℕ) (a b : ZMod (p ^ 0)) : a = b := by
  let _ : NeZero (p ^ 0) := ⟨by simp⟩
  apply ZMod.val_injective
  have ha : a.val < 1 := pow_zero p ▸ a.val_lt
  have hb : b.val < 1 := pow_zero p ▸ b.val_lt
  omega

/-! ### 2. Wagoner's Modulo-$p^M$ $p$-adic Matrix Logarithm -/

/-- Truncated $N$-term $p$-adic matrix Mercator series. -/
@[expose] def matrixLogTrunc (p n k N : ℕ) [Fact p.Prime]
    (X : Matrix (Fin n) (Fin n) ℤ_[p]) : Matrix (Fin n) (Fin n) ℤ_[p] :=
  ∑ i ∈ Finset.range N, mercatorCoeff p k (i + 1) • (X ^ (i + 1))

/-- Vanishing of `matrixLogTrunc` at `0`. -/
@[simp] theorem matrixLogTrunc_zero (p n k N : ℕ) [Fact p.Prime] :
    matrixLogTrunc p n k N (0 : Matrix (Fin n) (Fin n) ℤ_[p]) = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ by rw [zero_pow (by omega), smul_zero]

/-- Truncation schedule recording shift, precision, and cutoff. -/
structure MatrixLogSchedule where
  /-- Congruence valuation shift $k$ in $I + p^k X$. -/
  valShift : ℕ
  /-- Target congruence precision level $M$. -/
  precision : ℕ
  /-- Finite Mercator truncation length $N$. -/
  truncCutoff : ℕ

/-- Canonical stabilized schedule $(k, M, 2 M)$. -/
@[expose] def canonicalLogSchedule (k M : ℕ) : MatrixLogSchedule := ⟨k, M, 2 * M⟩

/-- Precision of `canonicalLogSchedule`. -/
@[simp] theorem canonicalLogSchedule_precision (k M : ℕ) :
    (canonicalLogSchedule k M).precision = M := rfl

/-- Cutoff of `canonicalLogSchedule`. -/
@[simp] theorem canonicalLogSchedule_truncCutoff (k M : ℕ) :
    (canonicalLogSchedule k M).truncCutoff = 2 * M := rfl

/-- Stabilization predicate on `MatrixLogSchedule`. -/
def IsStabilizedSchedule (p : ℕ) (S : MatrixLogSchedule) : Prop :=
  IsWagonerLogExponent p S.valShift ∧ 2 * S.precision ≤ S.truncCutoff

/-- `canonicalLogSchedule k M` is stabilized under `IsWagonerLogExponent p k`. -/
theorem isStabilizedSchedule_canonical {p k M : ℕ} (hexp : IsWagonerLogExponent p k) :
    IsStabilizedSchedule p (canonicalLogSchedule k M) := ⟨hexp, le_rfl⟩

/-- Cauchy stabilization of `matrixLogTrunc` modulo $p^M$ for $N \ge 2 M$. -/
theorem padicMatrixLevelHom_matrixLogTrunc_eq (p n k M N : ℕ) [Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (hMN : 2 * M ≤ N) (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    padicMatrixLevelHom p n M (matrixLogTrunc p n k N X) =
      padicMatrixLevelHom p n M (matrixLogTrunc p n k (2 * M) X) := by
  induction N, hMN using Nat.le_induction with
  | base => rfl
  | succ N hle ih =>
      have hsucc : matrixLogTrunc p n k (N + 1) X =
          matrixLogTrunc p n k N X + mercatorCoeff p k (N + 1) • (X ^ (N + 1)) :=
        Finset.sum_range_succ _ N
      have hzero : padicMatrixLevelHom p n M (mercatorCoeff p k (N + 1) • (X ^ (N + 1))) = 0 := by
        ext r s
        rw [padicMatrixLevelHom_apply]
        change PadicInt.toZModPow M (mercatorCoeff p k (N + 1) * (X ^ (N + 1)) r s) = 0
        rw [map_mul, (toZModPow_mercatorCoeff_eq_zero_of_gt p k M (N + 1) hexp (by omega)).2,
          zero_mul]
      rw [hsucc, map_add, ih, hzero, add_zero]

/-- Wagoner's modulo-$p^M$ matrix logarithm $\log_p(I + p^k X) \bmod p^M$. -/
@[expose] def padicMatrixLogMod (p n k M : ℕ) [Fact p.Prime]
    (X : Matrix (Fin n) (Fin n) ℤ_[p]) : Matrix (Fin n) (Fin n) (ZMod (p ^ M)) :=
  padicMatrixLevelHom p n M (matrixLogTrunc p n k (2 * M) X)

/-- Vanishing of `padicMatrixLogMod` at $X = 0$. -/
@[simp] theorem padicMatrixLogMod_zero (p n k M : ℕ) [Fact p.Prime] :
    padicMatrixLogMod p n k M 0 = 0 := by rw [padicMatrixLogMod, matrixLogTrunc_zero, map_zero]

/-- Projective transition compatibility of `padicMatrixLogMod` across $L \le M$. -/
theorem zmodMatrixTransHom_padicMatrixLogMod (p n k L M : ℕ) [Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (hLM : L ≤ M) (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    zmodMatrixTransHom p n L M hLM (padicMatrixLogMod p n k M X) = padicMatrixLogMod p n k L X := by
  have hcomp := RingHom.congr_fun (zmodMatrixTransHom_comp_padicMatrixLevelHom p n L M hLM)
    (matrixLogTrunc p n k (2 * M) X)
  change (zmodMatrixTransHom p n L M hLM).comp (padicMatrixLevelHom p n M)
      (matrixLogTrunc p n k (2 * M) X) = padicMatrixLogMod p n k L X
  rw [hcomp]
  exact padicMatrixLevelHom_matrixLogTrunc_eq p n k L (2 * M) hexp (by omega) X

private theorem padicMatrixLevelHom_smul_pow (p n M j : ℕ) [Fact p.Prime] (c : ℤ_[p])
    (X : Matrix (Fin n) (Fin n) ℤ_[p]) : padicMatrixLevelHom p n M (c • (X ^ j)) =
      PadicInt.toZModPow M c • ((padicMatrixLevelHom p n M X) ^ j) := by
  ext r s
  rw [padicMatrixLevelHom_apply, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul,
    map_mul, ← map_pow (padicMatrixLevelHom p n M) X j, padicMatrixLevelHom_apply]

/-- Modulo-$p^M$ congruence well-definedness of `padicMatrixLogMod`. -/
theorem padicMatrixLogMod_congr_mod (p n k M : ℕ) [Fact p.Prime]
    {X Y : Matrix (Fin n) (Fin n) ℤ_[p]}
    (hXY : padicMatrixLevelHom p n M X = padicMatrixLevelHom p n M Y) :
    padicMatrixLogMod p n k M X = padicMatrixLogMod p n k M Y := by
  simp only [padicMatrixLogMod, matrixLogTrunc, map_sum, padicMatrixLevelHom_smul_pow, hXY]

/-- $\mathrm{GL}_n(\mathbb{Z}_p)$-conjugation equivariance of `padicMatrixLogMod`. -/
theorem padicMatrixLogMod_conj_gl (p n k M : ℕ) [Fact p.Prime]
    (g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]) (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    padicMatrixLogMod p n k M (g.val * X * (g⁻¹).val) =
      (padicGlLevelHom p n M g).val * padicMatrixLogMod p n k M X *
        ((padicGlLevelHom p n M g)⁻¹).val := by
  have hpow : ∀ m : ℕ, (g.val * X * (g⁻¹).val) ^ m = g.val * (X ^ m) * (g⁻¹).val := fun m ↦ by
    induction m with
    | zero => rw [pow_zero, pow_zero, mul_one, ← Units.val_mul, mul_inv_cancel, Units.val_one]
    | succ m ih =>
        rw [pow_succ, ih]
        calc g.val * X ^ m * (g⁻¹).val * (g.val * X * (g⁻¹).val)
            = g.val * X ^ m * ((g⁻¹).val * g.val) * X * (g⁻¹).val := by simp only [mul_assoc]
          _ = g.val * X ^ (m + 1) * (g⁻¹).val := by
                rw [← Units.val_mul, inv_mul_cancel, Units.val_one, mul_one,
                  mul_assoc g.val (X ^ m) X, ← pow_succ]
  have htrunc : matrixLogTrunc p n k (2 * M) (g.val * X * (g⁻¹).val) =
      g.val * matrixLogTrunc p n k (2 * M) X * (g⁻¹).val := by
    unfold matrixLogTrunc
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hpow (i + 1), Matrix.mul_smul, Matrix.smul_mul]
  rw [padicMatrixLogMod, htrunc, map_mul, map_mul, ← map_inv, padicGlLevelHom_val,
    padicGlLevelHom_val, padicMatrixLogMod]

private theorem padicMatrixLogMod_eq_linear_of_bound (p n k M : ℕ) [Fact p.Prime]
    (hhigher : ∀ j : ℕ, 2 ≤ j → natPadicOrd p j + M ≤ k * j) (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    padicMatrixLogMod p n k M X = ((p : ZMod (p ^ M)) ^ k) • padicMatrixLevelHom p n M X := by
  by_cases hM : M = 0
  · subst hM
    exact Matrix.ext fun _ _ ↦ zmod_pow_zero_eq p _ _
  · rw [padicMatrixLogMod]
    have hsplit : matrixLogTrunc p n k (2 * M) X = mercatorCoeff p k 1 • (X ^ 1) +
        ∑ i ∈ Finset.Ico 1 (2 * M), mercatorCoeff p k (i + 1) • (X ^ (i + 1)) := by
      unfold matrixLogTrunc
      rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ 2 * M by omega), Finset.sum_range_one]
    have htail : (∑ i ∈ Finset.Ico 1 (2 * M),
        padicMatrixLevelHom p n M (mercatorCoeff p k (i + 1) • (X ^ (i + 1)))) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
      have hb := hhigher (i + 1) (by omega)
      rw [padicMatrixLevelHom_smul_pow, mercatorCoeff_of_pos (by omega)]
      have hrew : (-1 : ℤ_[p]) ^ (i + 1 - 1) *
          ((p : ℤ_[p]) ^ (k * (i + 1) - natPadicOrd p (i + 1))) * padicUnitPartInv p (i + 1) =
          ((p : ℤ_[p]) ^ (k * (i + 1) - natPadicOrd p (i + 1))) *
            ((-1 : ℤ_[p]) ^ (i + 1 - 1) * padicUnitPartInv p (i + 1)) := by ring
      rw [hrew, toZModPow_eq_zero_of_pow_le (by omega), zero_smul]
    rw [hsplit, map_add, map_sum, htail, add_zero, padicMatrixLevelHom_smul_pow, mercatorCoeff_one,
      pow_one, map_pow, map_natCast]

/-- **Lazard First-Order Tangent Congruence**: $\log_p(I + p^k X) \equiv p^k X \pmod{p^{k+1}}$. -/
theorem padicMatrixLogMod_mod_succ_eq_linear (p n k : ℕ) [Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    padicMatrixLogMod p n k (k + 1) X =
      ((p : ZMod (p ^ (k + 1))) ^ k) • padicMatrixLevelHom p n (k + 1) X :=
  padicMatrixLogMod_eq_linear_of_bound p n k (k + 1) (fun _ ↦ tangent_exponent_bound_succ hexp) X

/-- **Odd-Prime Quadratic Tangent Congruence**: $\log_p(I + p^k X) \equiv p^k X \pmod{p^{2k}}$. -/
theorem padicMatrixLogMod_mod_two_k_eq_linear (p n k : ℕ) [Fact p.Prime]
    (hp3 : 3 ≤ p) (hk1 : 1 ≤ k) (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    padicMatrixLogMod p n k (2 * k) X =
      ((p : ZMod (p ^ (2 * k))) ^ k) • padicMatrixLevelHom p n (2 * k) X :=
  padicMatrixLogMod_eq_linear_of_bound p n k (2 * k)
    (fun _ ↦ odd_prime_quadratic_exponent_bound hp3 hk1) X

/-! ### 3. Formal Mercator Additivity, $1$-Units, and Wagoner's $K_1$-Regulator -/

/-- Truncated scalar Mercator series. -/
@[expose] def scalarLogTrunc (p k N : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℤ_[p] :=
  ∑ i ∈ Finset.range N, mercatorCoeff p k (i + 1) * x ^ (i + 1)

/-- Truncated divided scalar Mercator series. -/
@[expose] def dividedScalarLogTrunc (p k N : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ℤ_[p] :=
  ∑ i ∈ Finset.range N, dividedMercatorCoeff p k (i + 1) * x ^ (i + 1)

/-- Relation $p \cdot \mathrm{dividedScalarLogTrunc} = \mathrm{scalarLogTrunc}$. -/
theorem p_mul_dividedScalarLogTrunc_eq (p k N : ℕ) [Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (x : ℤ_[p]) :
    (p : ℤ_[p]) * dividedScalarLogTrunc p k N x = scalarLogTrunc p k N x := by
  unfold dividedScalarLogTrunc scalarLogTrunc
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← mul_assoc, p_mul_dividedMercatorCoeff_eq p k (i + 1) hexp (by omega)]

/-- Trace of `matrixLogTrunc` on a diagonal matrix equals the sum of `scalarLogTrunc`. -/
theorem trace_matrixLogTrunc_diagonal (p n k N : ℕ) [Fact p.Prime] (d : Fin n → ℤ_[p]) :
    (matrixLogTrunc p n k N (Matrix.diagonal d)).trace =
      ∑ r : Fin n, scalarLogTrunc p k N (d r) := by
  unfold matrixLogTrunc scalarLogTrunc
  rw [Matrix.trace_sum, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.diagonal_pow]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.smul_apply, Matrix.diagonal_apply_eq,
    Pi.pow_apply, smul_eq_mul]

/-- Modulo-$p^M$ scalar $p$-adic logarithm. -/
@[expose] def padicScalarLogMod (p k M : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ZMod (p ^ M) :=
  PadicInt.toZModPow M (scalarLogTrunc p k (2 * M) x)

/-- Modulo-$p^M$ divided scalar $p$-adic logarithm. -/
@[expose] def dividedScalarLogMod (p k M : ℕ) [Fact p.Prime] (x : ℤ_[p]) : ZMod (p ^ M) :=
  PadicInt.toZModPow M (dividedScalarLogTrunc p k (2 * M) x)

/-- Zero-argument vanishing of `padicScalarLogMod` and `dividedScalarLogMod`. -/
@[simp] theorem scalarLogMod_zero_both (p k M : ℕ) [Fact p.Prime] :
    padicScalarLogMod p k M 0 = 0 ∧ dividedScalarLogMod p k M 0 = 0 := by
  have hs : scalarLogTrunc p k (2 * M) 0 = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by rw [zero_pow (by omega), mul_zero]
  have hd : dividedScalarLogTrunc p k (2 * M) 0 = 0 :=
    Finset.sum_eq_zero fun _ _ ↦ by rw [zero_pow (by omega), mul_zero]
  rw [padicScalarLogMod, dividedScalarLogMod, hs, hd, map_zero]
  exact ⟨rfl, rfl⟩

private def formalLogPoly (K : Type*) [Field K] (N : ℕ) : Polynomial K :=
  ∑ i ∈ Finset.range N, Polynomial.C ((-1 : K) ^ i / ((i + 1 : ℕ) : K)) * Polynomial.X ^ (i + 1)

private theorem one_add_X_mul_deriv_formalLog (K : Type*) [Field K] [CharZero K] (N : ℕ) :
    (1 + Polynomial.X) * Polynomial.derivative (formalLogPoly K N) =
      1 - (-Polynomial.X : Polynomial K) ^ N := by
  have hderiv : Polynomial.derivative (formalLogPoly K N) =
      ∑ i ∈ Finset.range N, (-Polynomial.X : Polynomial K) ^ i := by
    induction N with
    | zero => simp [formalLogPoly]
    | succ N ih =>
        unfold formalLogPoly
        rw [Finset.sum_range_succ, map_add, Finset.sum_range_succ]
        change Polynomial.derivative (formalLogPoly K N) + Polynomial.derivative
          (Polynomial.C ((-1 : K) ^ N / ((N + 1 : ℕ) : K)) * Polynomial.X ^ (N + 1)) = _
        rw [ih]
        refine congrArg ((∑ i ∈ Finset.range N, (-Polynomial.X : Polynomial K) ^ i) + ·) ?_
        have hne : ((N + 1 : ℕ) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N)
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
        simp only [Nat.add_sub_cancel]
        rw [← mul_assoc, ← map_mul, div_mul_cancel₀ _ hne,
          show (-Polynomial.X : Polynomial K) = Polynomial.C (-1 : K) * Polynomial.X by simp,
          mul_pow, ← map_pow]
  have hgeom : ∀ m : ℕ,
      (1 + Polynomial.X) * ∑ i ∈ Finset.range m, (-Polynomial.X : Polynomial K) ^ i =
        1 - (-Polynomial.X : Polynomial K) ^ m := fun m ↦ by
    induction m with
    | zero => simp
    | succ m ih =>
        rw [Finset.sum_range_succ, mul_add, ih, pow_succ]
        ring
  rw [hderiv, hgeom N]

private theorem coeff_zero_below_of_quad_mul {K : Type*} [Field K] (c₁ c₂ : K) (N : ℕ)
    (P Q : Polynomial K)
    (heq : (1 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2) * P =
      Polynomial.X ^ N * Q) : ∀ m : ℕ, m < N → P.coeff m = 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
      intro hm
      have hrhs : (Polynomial.X ^ N * Q).coeff m = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · omega
        · rfl
      have hlhs := congrArg (fun R : Polynomial K ↦ R.coeff m) heq
      have hexp : (1 + Polynomial.C c₁ * Polynomial.X + Polynomial.C c₂ * Polynomial.X ^ 2) * P =
          P + Polynomial.C c₁ * (Polynomial.X * P) + Polynomial.C c₂ * (Polynomial.X ^ 2 * P) := by
        ring
      rw [hrhs, hexp, Polynomial.coeff_add, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        Polynomial.coeff_C_mul] at hlhs
      have hx2_lt : ∀ k < 2, (Polynomial.X ^ 2 * P).coeff k = 0 := fun k hk ↦ by
        rw [Polynomial.coeff_X_pow_mul']
        split_ifs with hle
        · omega
        · rfl
      rcases m with _ | _ | m'
      · rwa [Polynomial.coeff_X_mul_zero, hx2_lt 0 (by omega), mul_zero, mul_zero, add_zero,
          add_zero] at hlhs
      · rwa [Polynomial.coeff_X_mul, hx2_lt 1 (by omega), ih 0 (by omega) (by omega), mul_zero,
          mul_zero, add_zero, add_zero] at hlhs
      · have hx2 : (Polynomial.X ^ 2 * P).coeff (m' + 2) = P.coeff m' := by
          rw [Polynomial.coeff_X_pow_mul']
          split_ifs with hle
          · exact congrArg P.coeff (by omega)
          · omega
        rwa [Polynomial.coeff_X_mul, hx2, ih (m' + 1) (by omega) (by omega),
          ih m' (by omega) (by omega), mul_zero, mul_zero, add_zero, add_zero] at hlhs

private theorem mercatorDiffPoly_coeff_eq_zero {K : Type*} [Field K] [CharZero K]
    (a b : K) (N : ℕ) :
    let u : Polynomial K := Polynomial.C a * Polynomial.X
    let v : Polynomial K := Polynomial.C b * Polynomial.X
    let w : Polynomial K :=
      Polynomial.C a * Polynomial.X + Polynomial.C b * Polynomial.X +
        Polynomial.C (a * b) * Polynomial.X ^ 2
    let D : Polynomial K :=
      (formalLogPoly K N).comp w - (formalLogPoly K N).comp u - (formalLogPoly K N).comp v
    ∀ r : ℕ, r ≤ N → D.coeff r = 0 := by
  intro u v w D r hr
  have hcomp_id : ∀ q : Polynomial K,
      (1 + q) * (Polynomial.derivative (formalLogPoly K N)).comp q = 1 - (-q) ^ N := fun q ↦ by
    simpa only [Polynomial.mul_comp, Polynomial.add_comp, Polynomial.sub_comp,
      Polynomial.one_comp, Polynomial.X_comp, Polynomial.pow_comp, Polynomial.neg_comp] using
      congrArg (fun P : Polynomial K ↦ P.comp q) (one_add_X_mul_deriv_formalLog K N)
  have h1w : 1 + w = (1 + u) * (1 + v) := by
    simp only [u, v, w, map_mul]
    ring
  have hdw : Polynomial.derivative w = Polynomial.C a * (1 + v) + Polynomial.C b * (1 + u) := by
    simp only [u, v, w, map_add, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow,
      Polynomial.derivative_X, mul_one]
    change Polynomial.C a + Polynomial.C b +
        Polynomial.C (a * b) * (Polynomial.C ((2 : ℕ) : K) * Polynomial.X ^ 1) = _
    rw [pow_one, ← mul_assoc, ← map_mul, show a * b * ((2 : ℕ) : K) = a * b + b * a by
      rw [Nat.cast_ofNat]
      ring, map_add, map_mul, map_mul, add_mul]
    ring
  have hderiv : (1 + u) * (1 + v) * Polynomial.derivative D =
      (-u) ^ N * (Polynomial.C a * (1 + v)) + (-v) ^ N * (Polynomial.C b * (1 + u)) -
        (-w) ^ N * (Polynomial.C a * (1 + v) + Polynomial.C b * (1 + u)) := by
    have hdu : Polynomial.derivative u = Polynomial.C a := by simp [u]
    have hdv : Polynomial.derivative v = Polynomial.C b := by simp [v]
    simp only [D, map_sub, Polynomial.derivative_comp, hdu, hdv, hdw]
    have tw : (1 + u) * (1 + v) * ((Polynomial.C a * (1 + v) + Polynomial.C b * (1 + u)) *
          (Polynomial.derivative (formalLogPoly K N)).comp w) =
        (1 - (-w) ^ N) * (Polynomial.C a * (1 + v) + Polynomial.C b * (1 + u)) := by
      rw [← h1w, mul_left_comm (1 + w), hcomp_id w, mul_comm]
    have tu : (1 + u) * (1 + v) *
        (Polynomial.C a * (Polynomial.derivative (formalLogPoly K N)).comp u) =
        (1 - (-u) ^ N) * (Polynomial.C a * (1 + v)) := by
      calc (1 + u) * (1 + v) * (Polynomial.C a * (Polynomial.derivative (formalLogPoly K N)).comp u)
          = ((1 + u) * (Polynomial.derivative (formalLogPoly K N)).comp u) *
              (Polynomial.C a * (1 + v)) := by ring
        _ = (1 - (-u) ^ N) * (Polynomial.C a * (1 + v)) := by rw [hcomp_id u]
    have tv : (1 + u) * (1 + v) *
        (Polynomial.C b * (Polynomial.derivative (formalLogPoly K N)).comp v) =
        (1 - (-v) ^ N) * (Polynomial.C b * (1 + u)) := by
      calc (1 + u) * (1 + v) * (Polynomial.C b * (Polynomial.derivative (formalLogPoly K N)).comp v)
          = ((1 + v) * (Polynomial.derivative (formalLogPoly K N)).comp v) *
              (Polynomial.C b * (1 + u)) := by ring
        _ = (1 - (-v) ^ N) * (Polynomial.C b * (1 + u)) := by rw [hcomp_id v]
    rw [mul_sub, mul_sub, tw, tu, tv]
    ring
  have hu_neg : -u = Polynomial.X * Polynomial.C (-a) := by
    simp only [u, map_neg]
    ring
  have hv_neg : -v = Polynomial.X * Polynomial.C (-b) := by
    simp only [v, map_neg]
    ring
  have hw_neg : -w = Polynomial.X *
      (-(Polynomial.C a + Polynomial.C b + Polynomial.C (a * b) * Polynomial.X)) := by
    simp only [w]
    ring
  have hlhs_quad : (1 + u) * (1 + v) =
      1 + Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) * Polynomial.X ^ 2 := by
    simp only [u, v, map_add, map_mul]
    ring
  have hfactor :
      (1 + Polynomial.C (a + b) * Polynomial.X + Polynomial.C (a * b) * Polynomial.X ^ 2) *
        Polynomial.derivative D = Polynomial.X ^ N *
          (Polynomial.C ((-a) ^ N) * (Polynomial.C a * (1 + v)) +
            Polynomial.C ((-b) ^ N) * (Polynomial.C b * (1 + u)) -
            (-(Polynomial.C a + Polynomial.C b + Polynomial.C (a * b) * Polynomial.X)) ^ N *
              (Polynomial.C a * (1 + v) + Polynomial.C b * (1 + u))) := by
    rw [← hlhs_quad, hderiv, hu_neg, hv_neg, hw_neg, mul_pow, mul_pow, mul_pow, ← map_pow,
      ← map_pow]
    ring
  have hdz0 := coeff_zero_below_of_quad_mul (a + b) (a * b) N (Polynomial.derivative D) _ hfactor
  rcases r with _ | m
  · rw [Polynomial.coeff_zero_eq_eval_zero]
    have hf0 : (formalLogPoly K N).eval 0 = 0 := by
      unfold formalLogPoly
      rw [← Polynomial.coe_evalRingHom, map_sum]
      exact Finset.sum_eq_zero fun i _ ↦ by simp [zero_pow (Nat.succ_ne_zero i)]
    simp only [D, u, v, w, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_comp, Polynomial.eval_X, zero_pow (by omega : 2 ≠ 0),
      mul_zero, add_zero, hf0, sub_self]
  · have hdz : (Polynomial.derivative D).coeff m = 0 := hdz0 m (by omega)
    rw [Polynomial.coeff_derivative] at hdz
    have hne : ((m : K) + 1) ≠ 0 := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m) : ((m + 1 : ℕ) : K) ≠ 0)
    exact (mul_eq_zero.mp hdz).resolve_right hne

private def intDiffTerm {p : ℕ} [Fact p.Prime] (x y : ℤ_[p]) (j : ℕ) : Polynomial ℤ_[p] :=
  (Polynomial.C x * Polynomial.X + Polynomial.C y * Polynomial.X +
      Polynomial.C (x * y) * Polynomial.X ^ 2) ^ j -
    (Polynomial.C x * Polynomial.X) ^ j - (Polynomial.C y * Polynomial.X) ^ j

/-- **Mercator Additivity Divisibility Theorem**: $p^M$ divides the divided Mercator additivity
defect at $z = x + y + p^k x y$. -/
theorem dvd_dividedScalarLogTrunc_add_defect (p k M : ℕ) [hp : Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (x y : ℤ_[p]) :
    let z : ℤ_[p] := x + y + ((p : ℤ_[p]) ^ k) * x * y
    ((p : ℤ_[p]) ^ M) ∣ (dividedScalarLogTrunc p k (2 * M) z -
      dividedScalarLogTrunc p k (2 * M) x - dividedScalarLogTrunc p k (2 * M) y) := by
  intro z
  by_cases hM : M = 0
  · subst hM
    exact pow_zero (p : ℤ_[p]) ▸ one_dvd _
  · obtain ⟨hp2, hk1⟩ := two_le_and_one_le_of_isWagonerLogExponent hexp
    let N := 2 * M
    let ι : ℤ_[p] →+* ℚ_[p] := algebraMap ℤ_[p] ℚ_[p]
    let u : Polynomial ℚ_[p] := Polynomial.C (ι x) * Polynomial.X
    let v : Polynomial ℚ_[p] := Polynomial.C (ι y) * Polynomial.X
    let w : Polynomial ℚ_[p] := u + v + Polynomial.C (ι x * ι y) * Polynomial.X ^ 2
    let D := (formalLogPoly ℚ_[p] N).comp w - (formalLogPoly ℚ_[p] N).comp u -
      (formalLogPoly ℚ_[p] N).comp v
    have hD_low : ∀ r ≤ N, D.coeff r = 0 := mercatorDiffPoly_coeff_eq_zero (ι x) (ι y) N
    have hD_sum : D = ∑ i ∈ Finset.range N,
        Polynomial.C ((-1 : ℚ_[p]) ^ i / ((i + 1 : ℕ) : ℚ_[p])) *
          (intDiffTerm x y (i + 1)).map ι := by
      simp only [D, formalLogPoly, Polynomial.sum_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← mul_sub, ← mul_sub]
      refine congrArg (Polynomial.C ((-1 : ℚ_[p]) ^ i / ((i + 1 : ℕ) : ℚ_[p])) * ·) ?_
      simp only [intDiffTerm, u, v, w, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_mul,
        Polynomial.map_pow, Polynomial.map_C, Polynomial.map_X, map_mul]
    let δdiv := dividedScalarLogTrunc p k N z - dividedScalarLogTrunc p k N x -
      dividedScalarLogTrunc p k N y
    let δ := scalarLogTrunc p k N z - scalarLogTrunc p k N x - scalarLogTrunc p k N y
    have hp_δ : (p : ℤ_[p]) * δdiv = δ := by
      simp only [δdiv, δ, mul_sub, p_mul_dividedScalarLogTrunc_eq p k N hexp]
    have hcoeff_q : ∀ i : ℕ, ι (mercatorCoeff p k (i + 1)) =
        ((-1 : ℚ_[p]) ^ i / ((i + 1 : ℕ) : ℚ_[p])) * ((p : ℚ_[p]) ^ (k * (i + 1))) := fun i ↦ by
      have hmul := congrArg ι (mul_mercatorCoeff_eq p k (i + 1) hexp (by omega))
      rw [map_mul, map_natCast, map_mul, map_pow, map_neg, map_one, map_pow, map_natCast,
        Nat.add_sub_cancel] at hmul
      rw [div_mul_eq_mul_div, eq_div_iff (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)), mul_comm,
        hmul]
    have heval_δ : ι δ = D.eval ((p : ℚ_[p]) ^ k) := by
      rw [hD_sum, ← Polynomial.coe_evalRingHom, map_sum]
      simp only [Polynomial.coe_evalRingHom, Polynomial.eval_C, δ, scalarLogTrunc,
        ← Finset.sum_sub_distrib, map_sum, map_sub, map_mul, map_pow, hcoeff_q]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hmap_ev : ((intDiffTerm x y (i + 1)).map ι).eval ((p : ℚ_[p]) ^ k) =
          ι ((intDiffTerm x y (i + 1)).eval ((p : ℤ_[p]) ^ k)) := by
        rw [show ((p : ℚ_[p]) ^ k) = ι ((p : ℤ_[p]) ^ k) by simp, Polynomial.eval_map,
          Polynomial.eval₂_at_apply]
      have hz_ev : (intDiffTerm x y (i + 1)).eval ((p : ℤ_[p]) ^ k) =
          ((p : ℤ_[p]) ^ (k * (i + 1))) * (z ^ (i + 1) - x ^ (i + 1) - y ^ (i + 1)) := by
        simp only [intDiffTerm, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, z]
        have h1 : x * (p : ℤ_[p]) ^ k + y * (p : ℤ_[p]) ^ k + x * y * ((p : ℤ_[p]) ^ k) ^ 2 =
            ((p : ℤ_[p]) ^ k) * (x + y + ((p : ℤ_[p]) ^ k) * x * y) := by ring
        rw [h1, mul_pow, mul_pow, mul_pow, ← pow_mul]
        ring
      rw [hmap_ev, hz_ev, map_mul, map_pow, map_natCast, map_sub, map_sub, map_pow, map_pow,
        map_pow]
      ring
    let termZ (r i : ℕ) : ℤ_[p] :=
      (-1 : ℤ_[p]) ^ i * ((p : ℤ_[p]) ^ (k * r - natPadicOrd p (i + 1) - (M + 1))) *
        padicUnitPartInv p (i + 1) * (intDiffTerm x y (i + 1)).coeff r
    let rem : ℤ_[p] := ∑ r ∈ D.support, ∑ i ∈ Finset.range N, termZ r i
    have hrem_cast : ι (((p : ℤ_[p]) ^ (M + 1)) * rem) = D.eval ((p : ℚ_[p]) ^ k) := by
      rw [Polynomial.eval_eq_sum, Polynomial.sum_def, map_mul]
      simp only [rem, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_ge : N + 1 ≤ r := by
        by_contra hlt
        exact (Polynomial.mem_support_iff.mp hr) (hD_low r (by omega))
      rw [← pow_mul, hD_sum, ← Polynomial.lcoeff_apply, map_sum (Polynomial.lcoeff ℚ_[p] r),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_lt := Finset.mem_range.mp hi
      have hv_le := natPadicOrd_le_of_le_two_mul hp2 (by omega) (show i + 1 ≤ 2 * M by omega)
      have hkr_ge : 2 * M + 1 ≤ k * r :=
        (show 2 * M + 1 ≤ r by omega).trans (Nat.le_mul_of_pos_left r (by omega))
      have hj_z : ((i + 1 : ℕ) : ℤ_[p]) * (((p : ℤ_[p]) ^ (M + 1)) * termZ r i) =
          (-1 : ℤ_[p]) ^ i * (intDiffTerm x y (i + 1)).coeff r * ((p : ℤ_[p]) ^ (k * r)) := by
        have hj_eq : ((i + 1 : ℕ) : ℤ_[p]) =
            ((p : ℤ_[p]) ^ natPadicOrd p (i + 1)) * ((natPadicUnitPart p (i + 1) : ℕ) : ℤ_[p]) := by
          exact_mod_cast (pow_natPadicOrd_mul_unitPart p (i + 1)).symm
        have hpow_z : ((p : ℤ_[p]) ^ (k * r)) = ((p : ℤ_[p]) ^ (M + 1)) *
            ((p : ℤ_[p]) ^ (k * r - natPadicOrd p (i + 1) - (M + 1))) *
            ((p : ℤ_[p]) ^ natPadicOrd p (i + 1)) := by
          rw [← pow_add, ← pow_add, show (M + 1) + (k * r - natPadicOrd p (i + 1) - (M + 1)) +
            natPadicOrd p (i + 1) = k * r by omega]
        simp only [termZ]
        rw [hj_eq, hpow_z]
        calc ((p : ℤ_[p]) ^ natPadicOrd p (i + 1) * (natPadicUnitPart p (i + 1) : ℤ_[p])) *
              ((p : ℤ_[p]) ^ (M + 1) * ((-1 : ℤ_[p]) ^ i *
                (p : ℤ_[p]) ^ (k * r - natPadicOrd p (i + 1) - (M + 1)) *
                padicUnitPartInv p (i + 1) * (intDiffTerm x y (i + 1)).coeff r))
            = (-1 : ℤ_[p]) ^ i * (intDiffTerm x y (i + 1)).coeff r *
                ((p : ℤ_[p]) ^ (M + 1) * (p : ℤ_[p]) ^ (k * r - natPadicOrd p (i + 1) - (M + 1)) *
                  (p : ℤ_[p]) ^ natPadicOrd p (i + 1)) *
                ((natPadicUnitPart p (i + 1) : ℤ_[p]) * padicUnitPartInv p (i + 1)) := by ring
          _ = _ := by rw [natPadicUnitPart_mul_inv p (i + 1) (by omega), mul_one]
      have hne_i : ((i + 1 : ℕ) : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero i)
      have hj_q := congrArg ι hj_z
      simp only [map_mul, map_pow, map_neg, map_one, map_natCast] at hj_q ⊢
      rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, Polynomial.coeff_map,
        div_mul_eq_mul_div, div_mul_eq_mul_div, eq_div_iff hne_i,
        mul_comm _ ((i + 1 : ℕ) : ℚ_[p])]
      exact hj_q
    have hp_z_eq : (p : ℤ_[p]) * δdiv = ((p : ℤ_[p]) ^ (M + 1)) * rem :=
      PadicInt.coe_inj.mp (by
        change ι ((p : ℤ_[p]) * δdiv) = ι (((p : ℤ_[p]) ^ (M + 1)) * rem)
        rw [hp_δ, heval_δ, hrem_cast])
    refine ⟨rem, mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : ℤ_[p]) ≠ 0) ?_⟩
    rw [hp_z_eq, pow_succ']
    ring

/-- **Divided Mercator Additivity Law** modulo $p^M$. -/
theorem dividedScalarLogMod_add_law (p k M : ℕ) [Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (x y : ℤ_[p]) :
    dividedScalarLogMod p k M (x + y + ((p : ℤ_[p]) ^ k) * x * y) =
      dividedScalarLogMod p k M x + dividedScalarLogMod p k M y := by
  have hker : dividedScalarLogTrunc p k (2 * M) (x + y + ((p : ℤ_[p]) ^ k) * x * y) -
      dividedScalarLogTrunc p k (2 * M) x - dividedScalarLogTrunc p k (2 * M) y ∈
        RingHom.ker (PadicInt.toZModPow M) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
    exact dvd_dividedScalarLogTrunc_add_defect p k M hexp x y
  rw [RingHom.mem_ker, map_sub, map_sub, ← dividedScalarLogMod, ← dividedScalarLogMod,
    ← dividedScalarLogMod] at hker
  refine eq_of_sub_eq_zero ?_
  rw [← hker]
  abel

/-- **Scalar Mercator Additivity Law** modulo $p^M$. -/
theorem padicScalarLogMod_add_law (p k M : ℕ) [Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (x y : ℤ_[p]) :
    padicScalarLogMod p k M (x + y + ((p : ℤ_[p]) ^ k) * x * y) =
      padicScalarLogMod p k M x + padicScalarLogMod p k M y := by
  have hrel : ∀ w : ℤ_[p],
      padicScalarLogMod p k M w = (p : ZMod (p ^ M)) * dividedScalarLogMod p k M w := fun w ↦ by
    rw [padicScalarLogMod, ← p_mul_dividedScalarLogTrunc_eq p k (2 * M) hexp w, map_mul,
      map_natCast, dividedScalarLogMod]
  rw [hrel, hrel, hrel, dividedScalarLogMod_add_law p k M hexp x y, mul_add]

/-- Subgroup $U^{(k)}(\mathbb{Z}_p) = 1 + p^k \mathbb{Z}_p \le \mathbb{Z}_p^\times$. -/
@[expose] def padicOneUnits (p k : ℕ) [Fact p.Prime] : Subgroup ℤ_[p]ˣ :=
  (Units.map (PadicInt.toZModPow k).toMonoidHom).ker

/-- Divisibility criterion $u \in U^{(k)}(\mathbb{Z}_p) \iff p^k \mid (u - 1)$. -/
theorem mem_padicOneUnits_iff_dvd (p k : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    u ∈ padicOneUnits p k ↔ ((p : ℤ_[p]) ^ k) ∣ ((u : ℤ_[p]) - 1) := by
  rw [padicOneUnits, MonoidHom.mem_ker, Units.ext_iff]
  change PadicInt.toZModPow k (u : ℤ_[p]) = 1 ↔ _
  rw [← sub_eq_zero, ← map_one (PadicInt.toZModPow k), ← map_sub, ← RingHom.mem_ker,
    PadicInt.ker_toZModPow, Ideal.mem_span_singleton]

/-- Invertibility of $1 + p^k x$ in $\mathbb{Z}_p$ for $k \ge 1$. -/
theorem isUnit_one_add_padicPow_mul (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (x : ℤ_[p]) :
    IsUnit (1 + ((p : ℤ_[p]) ^ k) * x) := by
  refine isUnit_padicInt_of_toZMod_ne_zero p ?_
  have hp0 : PadicInt.toZMod (p : ℤ_[p]) = 0 := by rw [map_natCast, ZMod.natCast_self]
  rw [map_add, map_one, map_mul, map_pow, hp0, zero_pow (by omega), zero_mul, add_zero]
  exact one_ne_zero

/-- Constructive principal $1$-unit $1 + p^k x \in \mathbb{Z}_p^\times$. -/
@[expose] def principalScalarUnit (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (x : ℤ_[p]) : ℤ_[p]ˣ :=
  (isUnit_one_add_padicPow_mul p k hk x).unit

/-- Coercion value of `principalScalarUnit`. -/
@[simp] theorem principalScalarUnit_val (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (x : ℤ_[p]) :
    ((principalScalarUnit p k hk x : ℤ_[p]ˣ) : ℤ_[p]) = 1 + ((p : ℤ_[p]) ^ k) * x := rfl

/-- Membership `principalScalarUnit p k hk x ∈ padicOneUnits p k`. -/
theorem principalScalarUnit_mem (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) (x : ℤ_[p]) :
    principalScalarUnit p k hk x ∈ padicOneUnits p k := by
  rw [mem_padicOneUnits_iff_dvd, principalScalarUnit_val]
  exact ⟨x, by ring⟩

/-- Perturbation extractor $u \mapsto p^{-k}(u - 1) \in \mathbb{Z}_p$. -/
def scalarUnitPerturbation (p k : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) : ℤ_[p] :=
  @dite _ (u ∈ padicOneUnits p k) (Classical.propDecidable _)
    (fun hu ↦ Classical.choose ((mem_padicOneUnits_iff_dvd p k u).mp hu)) (fun _ ↦ 0)

/-- Reconstruction identity $1 + p^k \cdot \mathrm{scalarUnitPerturbation}(u) = u$. -/
theorem one_add_pow_mul_scalarUnitPerturbation (p k : ℕ) [Fact p.Prime]
    {u : ℤ_[p]ˣ} (hu : u ∈ padicOneUnits p k) :
    1 + ((p : ℤ_[p]) ^ k) * scalarUnitPerturbation p k u = (u : ℤ_[p]) := by
  have hpert : scalarUnitPerturbation p k u =
      Classical.choose ((mem_padicOneUnits_iff_dvd p k u).mp hu) := by
    unfold scalarUnitPerturbation
    split_ifs
    rfl
  rw [hpert, ← Classical.choose_spec ((mem_padicOneUnits_iff_dvd p k u).mp hu)]
  ring

/-- Left-inverse `scalarUnitPerturbation (principalScalarUnit x) = x`. -/
@[simp] theorem scalarUnitPerturbation_principal (p k : ℕ) [hp : Fact p.Prime] (hk : 1 ≤ k)
    (x : ℤ_[p]) : scalarUnitPerturbation p k (principalScalarUnit p k hk x) = x := by
  have h := one_add_pow_mul_scalarUnitPerturbation p k (principalScalarUnit_mem p k hk x)
  rw [principalScalarUnit_val] at h
  exact mul_left_cancel₀ (pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)) (add_left_cancel h)

private theorem scalarUnitPerturbation_mul (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k)
    {u v : ℤ_[p]ˣ} (hu : u ∈ padicOneUnits p k) (hv : v ∈ padicOneUnits p k) :
    scalarUnitPerturbation p k (u * v) = scalarUnitPerturbation p k u +
      scalarUnitPerturbation p k v +
        ((p : ℤ_[p]) ^ k) * scalarUnitPerturbation p k u * scalarUnitPerturbation p k v := by
  let x := scalarUnitPerturbation p k u
  let y := scalarUnitPerturbation p k v
  have hprod : u * v = principalScalarUnit p k hk (x + y + ((p : ℤ_[p]) ^ k) * x * y) := by
    apply Units.ext
    rw [Units.val_mul, ← one_add_pow_mul_scalarUnitPerturbation p k hu,
      ← one_add_pow_mul_scalarUnitPerturbation p k hv, principalScalarUnit_val]
    ring
  rw [hprod, scalarUnitPerturbation_principal]

private theorem scalarUnitPerturbation_one (p k : ℕ) [Fact p.Prime] (hk : 1 ≤ k) :
    scalarUnitPerturbation p k 1 = 0 := by
  have h1 : (1 : ℤ_[p]ˣ) = principalScalarUnit p k hk 0 := Units.ext (by simp)
  rw [h1, scalarUnitPerturbation_principal]

/-- Modulo-$p^M$ $1$-unit logarithm homomorphism. -/
@[expose] def oneUnitLogHom (p k M : ℕ) [Fact p.Prime] (hexp : IsWagonerLogExponent p k) :
    Additive (padicOneUnits p k) →+ ZMod (p ^ M) where
  toFun u := padicScalarLogMod p k M (scalarUnitPerturbation p k (Additive.toMul u).1)
  map_zero' := by
    change padicScalarLogMod p k M (scalarUnitPerturbation p k 1) = 0
    rw [scalarUnitPerturbation_one p k (two_le_and_one_le_of_isWagonerLogExponent hexp).2,
      (scalarLogMod_zero_both p k M).1]
  map_add' u v := by
    change padicScalarLogMod p k M
        (scalarUnitPerturbation p k ((Additive.toMul u).1 * (Additive.toMul v).1)) = _
    rw [scalarUnitPerturbation_mul p k (two_le_and_one_le_of_isWagonerLogExponent hexp).2
      (Additive.toMul u).2 (Additive.toMul v).2]
    exact padicScalarLogMod_add_law p k M hexp _ _

/-- Modulo-$p^M$ divided $1$-unit logarithm homomorphism. -/
@[expose] def dividedOneUnitLogHom (p k M : ℕ) [Fact p.Prime] (hexp : IsWagonerLogExponent p k) :
    Additive (padicOneUnits p k) →+ ZMod (p ^ M) where
  toFun u := dividedScalarLogMod p k M (scalarUnitPerturbation p k (Additive.toMul u).1)
  map_zero' := by
    change dividedScalarLogMod p k M (scalarUnitPerturbation p k 1) = 0
    rw [scalarUnitPerturbation_one p k (two_le_and_one_le_of_isWagonerLogExponent hexp).2,
      (scalarLogMod_zero_both p k M).2]
  map_add' u v := by
    change dividedScalarLogMod p k M
        (scalarUnitPerturbation p k ((Additive.toMul u).1 * (Additive.toMul v).1)) = _
    rw [scalarUnitPerturbation_mul p k (two_le_and_one_le_of_isWagonerLogExponent hexp).2
      (Additive.toMul u).2 (Additive.toMul v).2]
    exact dividedScalarLogMod_add_law p k M hexp _ _

/-- Evaluation of `oneUnitLogHom` and `dividedOneUnitLogHom` on `principalScalarUnit`. -/
@[simp] theorem oneUnitLogHom_principal_both (p k M : ℕ) [Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (x : ℤ_[p]) :
    let hk := (two_le_and_one_le_of_isWagonerLogExponent hexp).2
    oneUnitLogHom p k M hexp
        (Additive.ofMul ⟨principalScalarUnit p k hk x, principalScalarUnit_mem p k hk x⟩) =
      padicScalarLogMod p k M x ∧
    dividedOneUnitLogHom p k M hexp
        (Additive.ofMul ⟨principalScalarUnit p k hk x, principalScalarUnit_mem p k hk x⟩) =
      dividedScalarLogMod p k M x := by
  intro hk
  exact ⟨by
    change padicScalarLogMod p k M (scalarUnitPerturbation p k (principalScalarUnit p k hk x)) = _
    rw [scalarUnitPerturbation_principal], by
    change dividedScalarLogMod p k M (scalarUnitPerturbation p k (principalScalarUnit p k hk x)) = _
    rw [scalarUnitPerturbation_principal]⟩

/-- Fermat's congruence $u^{p-1} \in U^{(1)}(\mathbb{Z}_p)$. -/
theorem pow_pred_mem_padicOneUnits (p : ℕ) [Fact p.Prime] (u : ℤ_[p]ˣ) :
    u ^ (p - 1) ∈ padicOneUnits p 1 := by
  rw [mem_padicOneUnits_iff_dvd, pow_one]
  have hker_p : RingHom.ker PadicInt.toZMod = Ideal.span {(p : ℤ_[p])} :=
    PadicInt.ker_toZMod.trans PadicInt.maximalIdeal_eq_span_p
  rw [← Ideal.mem_span_singleton, ← hker_p, RingHom.mem_ker, map_sub, map_one, sub_eq_zero,
    Units.val_pow_eq_pow_val, map_pow]
  exact ZMod.pow_card_sub_one_eq_one ((Units.map PadicInt.toZMod.toMonoidHom u).isUnit).ne_zero

/-- Multiplicative Fermat projection $\mathbb{Z}_p^\times \to U^{(1)}(\mathbb{Z}_p)$. -/
@[expose] def unitFermatProj (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ →* padicOneUnits p 1 where
  toFun u := ⟨u ^ (p - 1), pow_pred_mem_padicOneUnits p u⟩
  map_one' := Subtype.ext (one_pow (p - 1))
  map_mul' u v := Subtype.ext (mul_pow u v (p - 1))

/-- Coprimality $\gcd(p - 1, p^M) = 1$ for $p \ge 2$. -/
theorem coprime_pred_pow_prime {p : ℕ} (hp : 2 ≤ p) (M : ℕ) : (p - 1).Coprime (p ^ M) := by
  refine Nat.Coprime.pow_right M ?_
  rw [Nat.coprime_iff_gcd_eq_one]
  refine Nat.eq_one_of_dvd_one ((Nat.dvd_add_right (Nat.gcd_dvd_left (p - 1) p)).mp ?_)
  rw [show (p - 1) + 1 = p by omega]
  exact Nat.gcd_dvd_right (p - 1) p

/-- Global Iwasawa–Wagoner $K_1$-regulator homomorphism for $p \ge 3$. -/
@[expose] def wagonerK1RegulatorMod (p n M : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    Additive (Matrix.GeneralLinearGroup (Fin n) ℤ_[p]) →+ ZMod (p ^ M) where
  toFun g :=
    ((((ZMod.isUnit_iff_coprime (p - 1) (p ^ M)).mpr
      (coprime_pred_pow_prime hp.out.two_le M)).unit⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M)) *
      dividedOneUnitLogHom p 1 M (isWagonerLogExponent_odd hp3 le_rfl)
        (Additive.ofMul (unitFermatProj p (Matrix.GeneralLinearGroup.det (Additive.toMul g))))
  map_zero' := by rw [toMul_zero, map_one, map_one, ofMul_one, map_zero, mul_zero]
  map_add' g h := by rw [toMul_add, map_mul, map_mul, ofMul_mul, map_add, mul_add]

/-- Determinant maps `padicCongruenceKernel p n k` into `padicOneUnits p k`. -/
theorem det_mem_padicOneUnits_of_mem_kernel (p n k : ℕ) [Fact p.Prime]
    {g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]} (hg : g ∈ padicCongruenceKernel p n k) :
    Matrix.GeneralLinearGroup.det g ∈ padicOneUnits p k := by
  rw [padicOneUnits, MonoidHom.mem_ker, Units.ext_iff]
  change PadicInt.toZModPow k g.val.det = 1
  have hg1 : padicMatrixLevelHom p n k g.val = 1 := (mem_padicCongruenceKernel_iff p n k g).mp hg
  have hmap : (PadicInt.toZModPow k).mapMatrix g.val = padicMatrixLevelHom p n k g.val :=
    Matrix.ext fun _ _ ↦ (padicMatrixLevelHom_apply p n k g.val _ _).symm
  rw [(PadicInt.toZModPow k).map_det, hmap, hg1, Matrix.det_one]

/-- On $\Gamma_n(\mathbb{Z}_p, p)$, `wagonerK1RegulatorMod` agrees with `dividedOneUnitLogHom` on
$\det g$. -/
theorem wagonerK1RegulatorMod_on_kernel (p n M : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {g : Matrix.GeneralLinearGroup (Fin n) ℤ_[p]} (hg : g ∈ padicCongruenceKernel p n 1) :
    wagonerK1RegulatorMod p n M hp3 (Additive.ofMul g) =
      dividedOneUnitLogHom p 1 M (isWagonerLogExponent_odd hp3 le_rfl)
        (Additive.ofMul ⟨Matrix.GeneralLinearGroup.det g,
          det_mem_padicOneUnits_of_mem_kernel p n 1 hg⟩) := by
  let u₁ : padicOneUnits p 1 :=
    ⟨Matrix.GeneralLinearGroup.det g, det_mem_padicOneUnits_of_mem_kernel p n 1 hg⟩
  have hfermat : unitFermatProj p (Matrix.GeneralLinearGroup.det g) = u₁ ^ (p - 1) :=
    Subtype.ext rfl
  have hisu : IsUnit ((p - 1 : ℕ) : ZMod (p ^ M)) :=
    (ZMod.isUnit_iff_coprime (p - 1) (p ^ M)).mpr (coprime_pred_pow_prime hp.out.two_le M)
  unfold wagonerK1RegulatorMod
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_ofMul]
  rw [hfermat, ofMul_pow (p - 1) u₁, map_nsmul, nsmul_eq_mul, ← mul_assoc,
    IsUnit.val_inv_mul hisu, one_mul]

/-- **Wagoner's Trace-Logarithm Determinant Identity Modulo $p^{2k}$**. -/
theorem oneUnitLog_det_eq_trace_matrixLog_mod_two_k (p n k : ℕ) [Fact p.Prime]
    (hp3 : 3 ≤ p) (hk1 : 1 ≤ k) (X : Matrix (Fin n) (Fin n) ℤ_[p]) :
    let g := principalCongruenceUnit p n k hk1 X
    oneUnitLogHom p k (2 * k) (isWagonerLogExponent_odd hp3 hk1)
        (Additive.ofMul ⟨Matrix.GeneralLinearGroup.det g, det_mem_padicOneUnits_of_mem_kernel p n k
          (principalCongruenceUnit_mem_kernel p n k hk1 X)⟩) =
      (padicMatrixLogMod p n k (2 * k) X).trace := by
  intro g
  have htr_rhs : (padicMatrixLogMod p n k (2 * k) X).trace =
      ((p : ZMod (p ^ (2 * k))) ^ k) * PadicInt.toZModPow (2 * k) X.trace := by
    rw [padicMatrixLogMod_mod_two_k_eq_linear p n k hp3 hk1 X, Matrix.trace_smul, smul_eq_mul]
    refine congrArg (((p : ZMod (p ^ (2 * k))) ^ k) * ·) ?_
    simp only [Matrix.trace, Matrix.diag_apply, padicMatrixLevelHom_apply, map_sum]
  let y := scalarUnitPerturbation p k (Matrix.GeneralLinearGroup.det g)
  have hscal_lin : padicScalarLogMod p k (2 * k) y =
      ((p : ZMod (p ^ (2 * k))) ^ k) * PadicInt.toZModPow (2 * k) y := by
    have h00 := congrFun (congrFun
      (padicMatrixLogMod_mod_two_k_eq_linear p 1 k hp3 hk1 (Matrix.diagonal fun _ ↦ y)) 0) 0
    rw [padicMatrixLogMod, padicMatrixLevelHom_apply, Matrix.smul_apply, padicMatrixLevelHom_apply,
      Matrix.diagonal_apply_eq, smul_eq_mul] at h00
    have hent : matrixLogTrunc p 1 k (2 * (2 * k)) (Matrix.diagonal fun _ ↦ y) 0 0 =
        scalarLogTrunc p k (2 * (2 * k)) y := by
      unfold matrixLogTrunc scalarLogTrunc
      rw [Matrix.sum_apply]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [Matrix.diagonal_pow, Matrix.smul_apply, Matrix.diagonal_apply_eq, Pi.pow_apply,
          smul_eq_mul]
    rwa [hent, ← padicScalarLogMod] at h00
  have hmap := congrArg (PadicInt.toZModPow (2 * k)) (one_add_pow_mul_scalarUnitPerturbation p k
    (det_mem_padicOneUnits_of_mem_kernel p n k (principalCongruenceUnit_mem_kernel p n k hk1 X)))
  rw [map_add, map_one, map_mul, map_pow, map_natCast,
    det_principalCongruenceUnit_mod_two_m p n k hk1 X] at hmap
  change padicScalarLogMod p k (2 * k) y = (padicMatrixLogMod p n k (2 * k) X).trace
  rw [hscal_lin, add_left_cancel hmap, htr_rhs]

/-! ### 4. Higher Borel–Wagoner $p$-adic Regulator Index and Kernel Torsion Bounds -/

/-- Borel–Wagoner projective $p$-adic regulator tower. -/
structure WagonerRegulatorTower (K : Type*) [AddGroup K] (p r : ℕ) where
  /-- Motivic / Adams weight $i \ge 1$ of the $p$-adic regulator. -/
  weight : ℕ
  /-- Congruence-level regulator homomorphism $K \to (\mathbb{Z}/p^m\mathbb{Z})^r$. -/
  levelHom : ∀ m : ℕ, K →+ (Fin r → ZMod (p ^ m))

/-- Projective transition compatibility. -/
def IsProjectiveRegulator {K : Type*} [AddGroup K] {p r : ℕ}
    (R : WagonerRegulatorTower K p r) : Prop :=
  ∀ (k m : ℕ) (hkm : k ≤ m) (x : K) (i : Fin r),
    ZMod.castHom (Nat.pow_dvd_pow p hkm) (ZMod (p ^ k)) (R.levelHom m x i) = R.levelHom k x i

/-- Global $p$-adic regulator kernel $\bigcap_{m \ge 0} \ker(R_m)$. -/
@[expose] def globalRegulatorKer {K : Type*} [AddGroup K] {p r : ℕ}
    (R : WagonerRegulatorTower K p r) : AddSubgroup K := ⨅ m : ℕ, (R.levelHom m).ker

/-- Bounded-torsion relative kernel predicate. -/
def HasKernelTorsionExponent {K : Type*} [AddGroup K] {p r : ℕ}
    (R : WagonerRegulatorTower K p r) (N : AddSubgroup K) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∀ x ∈ globalRegulatorKer R, e • x ∈ N

private theorem nsmul_pow_eq_of_cast_one_eq {p m : ℕ} [hp : Fact p.Prime] {a b : ZMod (p ^ (m + 1))}
    (hcast : ZMod.castHom (Nat.pow_dvd_pow p (show 1 ≤ m + 1 by omega)) (ZMod (p ^ 1)) a =
      ZMod.castHom (Nat.pow_dvd_pow p (show 1 ≤ m + 1 by omega)) (ZMod (p ^ 1)) b) :
    (p ^ m) • a = (p ^ m) • b := by
  let _ : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
  let d : ZMod (p ^ (m + 1)) := a - b
  have hmap := map_natCast
    (ZMod.castHom (Nat.pow_dvd_pow p (show 1 ≤ m + 1 by omega)) (ZMod (p ^ 1))) d.val
  rw [ZMod.natCast_zmod_val d, show d = a - b from rfl, map_sub, hcast, sub_self] at hmap
  obtain ⟨s, hs⟩ := (ZMod.natCast_eq_zero_iff d.val (p ^ 1)).mp hmap.symm
  rw [pow_one] at hs
  have hmul : ((p ^ m : ℕ) : ZMod (p ^ (m + 1))) * ((d.val : ℕ) : ZMod (p ^ (m + 1))) = 0 := by
    rw [hs, ← Nat.cast_mul, ← mul_assoc, ← pow_succ, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  rwa [ZMod.natCast_zmod_val d, ← nsmul_eq_mul, smul_sub, sub_eq_zero] at hmul

/-- **Borel–Wagoner Henselian / Nakayama Tower Surjectivity**: level-$1$ surjectivity implies
surjectivity at every level $m \ge 0$. -/
theorem levelHom_surjective_of_level_one {K : Type*} [AddGroup K] {p r : ℕ} [hp : Fact p.Prime]
    (R : WagonerRegulatorTower K p r) (hproj : IsProjectiveRegulator R)
    (hsurj1 : Function.Surjective (R.levelHom 1)) :
    ∀ m : ℕ, Function.Surjective (R.levelHom m) := by
  intro m
  induction m with
  | zero => exact fun _ ↦ ⟨0, funext fun _ ↦ zmod_pow_zero_eq p _ _⟩
  | succ m ih =>
      let _ : NeZero (p ^ (m + 1)) := ⟨pow_ne_zero _ hp.out.ne_zero⟩
      intro v
      obtain ⟨x₀, hx₀⟩ := ih fun i ↦
        ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) (v i)
      let w : Fin r → ZMod (p ^ (m + 1)) := v - R.levelHom (m + 1) x₀
      have hw_ker : ∀ i : Fin r, p ^ m ∣ (w i).val := fun i ↦ by
        have hmap := map_natCast
          (ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m))) (w i).val
        have hcast0 :
            ZMod.castHom (Nat.pow_dvd_pow p (Nat.le_succ m)) (ZMod (p ^ m)) (w i) = 0 := by
          change ZMod.castHom _ _ (v i - R.levelHom (m + 1) x₀ i) = 0
          rw [map_sub, hproj m (m + 1) (Nat.le_succ m) x₀ i, congrFun hx₀ i, sub_self]
        rw [ZMod.natCast_zmod_val (w i), hcast0] at hmap
        exact (ZMod.natCast_eq_zero_iff (w i).val (p ^ m)).mp hmap.symm
      choose q hq using hw_ker
      obtain ⟨y, hy⟩ := hsurj1 (fun i ↦ ((q i : ℕ) : ZMod (p ^ 1)))
      refine ⟨x₀ + (p ^ m) • y, ?_⟩
      rw [map_add, map_nsmul]
      ext i
      have h1 : (p ^ m) • (R.levelHom (m + 1) y i) =
          (p ^ m) • ((q i : ℕ) : ZMod (p ^ (m + 1))) :=
        nsmul_pow_eq_of_cast_one_eq (by
          rw [hproj 1 (m + 1) (by omega) y i, map_natCast]
          exact congrFun hy i)
      have hpy : ((p ^ m) • R.levelHom (m + 1) y) i = w i := by
        change (p ^ m) • (R.levelHom (m + 1) y i) = w i
        rw [h1, nsmul_eq_mul, ← Nat.cast_mul, ← hq i, ZMod.natCast_zmod_val]
      change R.levelHom (m + 1) x₀ i + ((p ^ m) • R.levelHom (m + 1) y) i = v i
      rw [hpy]
      change R.levelHom (m + 1) x₀ i + (v i - R.levelHom (m + 1) x₀ i) = v i
      abel

/-- Exact level-$m$ regulator quotient cardinality $|K / \ker(R_m)| = p^{r m}$. -/
theorem card_quotient_levelHom_ker_eq {K : Type*} [AddGroup K] {p r : ℕ} [Fact p.Prime]
    (R : WagonerRegulatorTower K p r) (hproj : IsProjectiveRegulator R)
    (hsurj1 : Function.Surjective (R.levelHom 1)) (m : ℕ) :
    Nat.card (K ⧸ (R.levelHom m).ker) = p ^ (r * m) := by
  let e := QuotientAddGroup.quotientKerEquivOfSurjective (R.levelHom m)
    (levelHom_surjective_of_level_one R hproj hsurj1 m)
  rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card]
  simp only [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ZMod.card,
    ← pow_mul, mul_comm m r]

/-- **Injectivity of the Divided $1$-Unit Logarithm Tower for $p \ge 3$**. -/
theorem dividedOneUnitLogHom_tower_injective (p : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p)
    {u : Additive (padicOneUnits p 1)}
    (hzero : ∀ M : ℕ, dividedOneUnitLogHom p 1 M (isWagonerLogExponent_odd hp3 le_rfl) u = 0) :
    u = 0 := by
  let x : ℤ_[p] := scalarUnitPerturbation p 1 (Additive.toMul u).1
  suffices hx0 : x = 0 by
    refine Additive.toMul.injective (Subtype.ext (Units.ext ?_))
    have hrec := one_add_pow_mul_scalarUnitPerturbation p 1 (Additive.toMul u).2
    change 1 + ((p : ℤ_[p]) ^ 1) * x = ((Additive.toMul u).1 : ℤ_[p]) at hrec
    rw [← hrec, hx0, mul_zero, add_zero]
    rfl
  by_contra hx_ne
  have hex_m : ∃ M : ℕ, PadicInt.toZModPow M x ≠ 0 := by
    by_contra hall
    refine hx_ne (padicInt_eq_of_forall_toZModPow_eq p fun M ↦ ?_)
    rw [map_zero]
    exact Classical.not_not.mp (not_exists.mp hall M)
  classical
  let M₀ : ℕ := Nat.find hex_m
  have hM₀_spec : PadicInt.toZModPow M₀ x ≠ 0 := Nat.find_spec hex_m
  have hM₀_pos : 1 ≤ M₀ := by
    by_contra h0
    have hM0 : M₀ = 0 := by omega
    rw [hM0] at hM₀_spec
    exact hM₀_spec (zmod_pow_zero_eq p _ _)
  let m : ℕ := M₀ - 1
  have hM₀_eq : M₀ = m + 1 := by omega
  obtain ⟨y, hy⟩ : ((p : ℤ_[p]) ^ m) ∣ x := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
    by_contra hne
    exact Nat.find_min hex_m (by omega) hne
  have hlog0 : dividedScalarLogMod p 1 (m + 1) x = 0 := hzero (m + 1)
  rw [dividedScalarLogMod] at hlog0
  have hsplit : dividedScalarLogTrunc p 1 (2 * (m + 1)) x = dividedMercatorCoeff p 1 1 * x ^ 1 +
      ∑ i ∈ Finset.Ico 1 (2 * (m + 1)), dividedMercatorCoeff p 1 (i + 1) * x ^ (i + 1) := by
    unfold dividedScalarLogTrunc
    rw [← Finset.sum_range_add_sum_Ico _ (show 1 ≤ 2 * (m + 1) by omega), Finset.sum_range_one]
  rw [hsplit, dividedMercatorCoeff_one, Nat.sub_self, pow_zero, one_mul, pow_one x, map_add,
    map_sum] at hlog0
  have htail : (∑ i ∈ Finset.Ico 1 (2 * (m + 1)),
      PadicInt.toZModPow (m + 1) (dividedMercatorCoeff p 1 (i + 1) * x ^ (i + 1))) = 0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hb := odd_prime_quadratic_exponent_bound hp3 le_rfl (show 2 ≤ i + 1 by omega)
    rw [hy, mul_pow, ← pow_mul, dividedMercatorCoeff_of_pos (by omega)]
    have hrew : ((-1 : ℤ_[p]) ^ (i + 1 - 1) *
        ((p : ℤ_[p]) ^ (1 * (i + 1) - natPadicOrd p (i + 1) - 1)) * padicUnitPartInv p (i + 1)) *
          (((p : ℤ_[p]) ^ (m * (i + 1))) * y ^ (i + 1)) =
        ((p : ℤ_[p]) ^ ((1 * (i + 1) - natPadicOrd p (i + 1) - 1) + m * (i + 1))) *
          ((-1 : ℤ_[p]) ^ (i + 1 - 1) * padicUnitPartInv p (i + 1) * y ^ (i + 1)) := by
      rw [pow_add]
      ring
    rw [hrew]
    have hm_mul : 2 * m ≤ m * (i + 1) := mul_comm 2 m ▸ Nat.mul_le_mul_left m (by omega)
    exact toZModPow_eq_zero_of_pow_le (by omega) _
  rw [htail, add_zero, ← hM₀_eq] at hlog0
  exact hM₀_spec hlog0

/-- Wagoner's rank-$1$, weight-$1$ $K_1$-regulator tower. -/
@[expose] def k1RegulatorTower (p n : ℕ) [Fact p.Prime] (hp3 : 3 ≤ p) :
    WagonerRegulatorTower (Additive (Matrix.GeneralLinearGroup (Fin n) ℤ_[p])) p 1 where
  weight := 1
  levelHom m :=
    { toFun := fun g _ ↦ wagonerK1RegulatorMod p n m hp3 g
      map_zero' := funext fun _ ↦ map_zero _
      map_add' := fun g h ↦ funext fun _ ↦ map_add _ g h }

private theorem dividedScalarLogTrunc_mod_eq (p k L N : ℕ) [Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (hLN : 2 * L ≤ N) (x : ℤ_[p]) :
    PadicInt.toZModPow L (dividedScalarLogTrunc p k N x) = dividedScalarLogMod p k L x := by
  induction N, hLN using Nat.le_induction with
  | base => rfl
  | succ N hle ih =>
      have hsucc : dividedScalarLogTrunc p k (N + 1) x =
          dividedScalarLogTrunc p k N x + dividedMercatorCoeff p k (N + 1) * x ^ (N + 1) :=
        Finset.sum_range_succ _ N
      rw [hsucc, map_add, ih,
        toZModPow_dividedCoeff_mul_eq_zero (by omega) (cauchy_exponent_bound hexp (by omega)),
        add_zero]

private theorem zmod_cast_dividedScalarLogMod (p k L M : ℕ) [Fact p.Prime]
    (hexp : IsWagonerLogExponent p k) (hLM : L ≤ M) (x : ℤ_[p]) :
    ZMod.castHom (Nat.pow_dvd_pow p hLM) (ZMod (p ^ L)) (dividedScalarLogMod p k M x) =
      dividedScalarLogMod p k L x := by
  have hcomp := RingHom.congr_fun (PadicInt.zmod_cast_comp_toZModPow L M hLM)
    (dividedScalarLogTrunc p k (2 * M) x)
  rw [dividedScalarLogMod]
  change (ZMod.castHom (Nat.pow_dvd_pow p hLM) (ZMod (p ^ L))).comp (PadicInt.toZModPow M)
      (dividedScalarLogTrunc p k (2 * M) x) = dividedScalarLogMod p k L x
  rw [hcomp]
  exact dividedScalarLogTrunc_mod_eq p k L (2 * M) hexp (by omega) x

/-- Projective coherence of `k1RegulatorTower`. -/
theorem isProjectiveRegulator_k1RegulatorTower (p n : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p) :
    IsProjectiveRegulator (k1RegulatorTower p n hp3) := by
  intro L M hLM g _
  change ZMod.castHom (Nat.pow_dvd_pow p hLM) (ZMod (p ^ L))
      (wagonerK1RegulatorMod p n M hp3 g) = wagonerK1RegulatorMod p n L hp3 g
  unfold wagonerK1RegulatorMod
  dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [map_mul]
  let x := scalarUnitPerturbation p 1
    (unitFermatProj p (Matrix.GeneralLinearGroup.det (Additive.toMul g))).1
  have hlog := zmod_cast_dividedScalarLogMod p 1 L M (isWagonerLogExponent_odd hp3 le_rfl) hLM x
  let hisuM : IsUnit ((p - 1 : ℕ) : ZMod (p ^ M)) :=
    (ZMod.isUnit_iff_coprime (p - 1) (p ^ M)).mpr (coprime_pred_pow_prime hp.out.two_le M)
  let hisuL : IsUnit ((p - 1 : ℕ) : ZMod (p ^ L)) :=
    (ZMod.isUnit_iff_coprime (p - 1) (p ^ L)).mpr (coprime_pred_pow_prime hp.out.two_le L)
  let invM : ZMod (p ^ M) := ((hisuM.unit⁻¹ : (ZMod (p ^ M))ˣ) : ZMod (p ^ M))
  let invL : ZMod (p ^ L) := ((hisuL.unit⁻¹ : (ZMod (p ^ L))ˣ) : ZMod (p ^ L))
  change ZMod.castHom (Nat.pow_dvd_pow p hLM) (ZMod (p ^ L)) invM *
      ZMod.castHom (Nat.pow_dvd_pow p hLM) (ZMod (p ^ L)) (dividedScalarLogMod p 1 M x) =
    invL * dividedScalarLogMod p 1 L x
  rw [hlog]
  refine congrArg (· * dividedScalarLogMod p 1 L x) ?_
  have hmul : ((p - 1 : ℕ) : ZMod (p ^ L)) *
      ZMod.castHom (Nat.pow_dvd_pow p hLM) (ZMod (p ^ L)) invM = 1 := by
    have hmap := congrArg (ZMod.castHom (Nat.pow_dvd_pow p hLM) (ZMod (p ^ L)))
      (IsUnit.mul_val_inv hisuM)
    rwa [map_mul, map_natCast, map_one] at hmap
  calc ZMod.castHom (Nat.pow_dvd_pow p hLM) (ZMod (p ^ L)) invM
      = invL * (((p - 1 : ℕ) : ZMod (p ^ L)) *
          ZMod.castHom (Nat.pow_dvd_pow p hLM) (ZMod (p ^ L)) invM) := by
            rw [← mul_assoc, IsUnit.val_inv_mul hisuL, one_mul]
    _ = invL := by rw [hmul, mul_one]

/-- **Surjectivity of Wagoner's Global $K_1$-Regulator Tower** for $p \ge 3$ and $n \ge 1$. -/
theorem wagonerK1RegulatorMod_surjective (p n M : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    (hn : 1 ≤ n) : Function.Surjective (wagonerK1RegulatorMod p n M hp3) := by
  have hsurj1 : Function.Surjective ((k1RegulatorTower p n hp3).levelHom 1) := by
    let _ : NeZero (p ^ 1) := ⟨pow_ne_zero 1 hp.out.ne_zero⟩
    intro v
    let a : ZMod (p ^ 1) := v 0
    let c : ℤ_[p] := (a.val : ℤ_[p])
    let i₀ : Fin n := ⟨0, hn⟩
    let X : Matrix (Fin n) (Fin n) ℤ_[p] := Matrix.diagonal fun i ↦ if i = i₀ then c else 0
    let g := principalCongruenceUnit p n 1 le_rfl X
    have hmem : g ∈ padicCongruenceKernel p n 1 := principalCongruenceUnit_mem_kernel p n 1 le_rfl X
    refine ⟨Additive.ofMul g, funext fun idx ↦ ?_⟩
    rw [Subsingleton.elim idx 0]
    change wagonerK1RegulatorMod p n 1 hp3 (Additive.ofMul g) = a
    rw [wagonerK1RegulatorMod_on_kernel p n 1 hp3 hmem]
    have hdet_g : Matrix.GeneralLinearGroup.det g = principalScalarUnit p 1 le_rfl c := by
      apply Units.ext
      change g.val.det = 1 + ((p : ℤ_[p]) ^ 1) * c
      have hdiag : g.val = Matrix.diagonal fun i : Fin n ↦
          if i = i₀ then 1 + ((p : ℤ_[p]) ^ 1) * c else 1 := by
        refine Matrix.ext fun r s ↦ ?_
        rw [principalCongruenceUnit_val]
        by_cases hrs : r = s
        · subst hrs
          by_cases hr0 : r = i₀
          · subst hr0
            simp [X]
          · simp [X, hr0]
        · simp [X, hrs]
      rw [hdiag, Matrix.det_diagonal, Finset.prod_ite_eq' Finset.univ i₀]
      simp
    have hsub : (⟨Matrix.GeneralLinearGroup.det g,
          det_mem_padicOneUnits_of_mem_kernel p n 1 hmem⟩ : padicOneUnits p 1) =
        ⟨principalScalarUnit p 1 le_rfl c, principalScalarUnit_mem p 1 le_rfl c⟩ :=
      Subtype.ext hdet_g
    rw [hsub, (oneUnitLogHom_principal_both p 1 1 (isWagonerLogExponent_odd hp3 le_rfl) c).2]
    change PadicInt.toZModPow 1 (dividedScalarLogTrunc p 1 2 c) = a
    unfold dividedScalarLogTrunc
    rw [Finset.sum_range_succ, Finset.sum_range_one, dividedMercatorCoeff_one, Nat.sub_self,
      pow_zero, one_mul, pow_one c, map_add,
      toZModPow_dividedCoeff_mul_eq_zero (by omega)
        (odd_prime_quadratic_exponent_bound hp3 le_rfl le_rfl), add_zero]
    change PadicInt.toZModPow 1 ((a.val : ℕ) : ℤ_[p]) = a
    rw [map_natCast, ZMod.natCast_zmod_val]
  intro b
  obtain ⟨g, hg⟩ := levelHom_surjective_of_level_one (k1RegulatorTower p n hp3)
    (isProjectiveRegulator_k1RegulatorTower p n hp3) hsurj1 M (fun _ ↦ b)
  exact ⟨g, congrFun hg 0⟩

/-- **Kernel $(p - 1)$-Torsion Bound on `k1RegulatorTower`**: every $g \in \ker(R_{K_1})$ satisfies
$(\det g)^{p-1} = 1$. -/
theorem det_ker_k1RegulatorTower_pow_pred_eq_one (p n : ℕ) [hp : Fact p.Prime] (hp3 : 3 ≤ p)
    {g : Additive (Matrix.GeneralLinearGroup (Fin n) ℤ_[p])}
    (hg : g ∈ globalRegulatorKer (k1RegulatorTower p n hp3)) :
    (Matrix.GeneralLinearGroup.det (Additive.toMul g)) ^ (p - 1) = 1 := by
  rw [globalRegulatorKer, AddSubgroup.mem_iInf] at hg
  let u : Additive (padicOneUnits p 1) :=
    Additive.ofMul (unitFermatProj p (Matrix.GeneralLinearGroup.det (Additive.toMul g)))
  have hu0 : u = 0 := by
    refine dividedOneUnitLogHom_tower_injective p hp3 fun M ↦ ?_
    have hgM : wagonerK1RegulatorMod p n M hp3 g = 0 := congrFun (hg M) 0
    unfold wagonerK1RegulatorMod at hgM
    dsimp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk] at hgM
    have hisu : IsUnit ((p - 1 : ℕ) : ZMod (p ^ M)) :=
      (ZMod.isUnit_iff_coprime (p - 1) (p ^ M)).mpr (coprime_pred_pow_prime hp.out.two_le M)
    have hcancel := congrArg (((p - 1 : ℕ) : ZMod (p ^ M)) * ·) hgM
    rwa [mul_zero, ← mul_assoc, IsUnit.mul_val_inv hisu, one_mul] at hcancel
  exact congrArg Subtype.val (Additive.ofMul.injective hu0)

/-! ### 5. Concrete Ground Evaluations over $\mathbb{Z}_5$ and $\mathbb{Z}_7$ -/

private theorem dividedScalarLogMod_prime_sq_one (p : ℕ) [Fact p.Prime] (hp5 : 5 ≤ p)
    (inv2 : ZMod (p ^ 2)) (hinv2 : (2 : ZMod (p ^ 2)) * inv2 = 1) :
    dividedScalarLogMod p 1 2 1 = 1 - (p : ZMod (p ^ 2)) * inv2 := by
  have hndvd : ∀ j : ℕ, 2 ≤ j → j ≤ 4 → ¬ p ∣ j := fun j hj2 hj4 h ↦ by
    have hle := Nat.le_of_dvd (by omega) h
    omega
  have hu2 : PadicInt.toZModPow 2 (padicUnitPartInv p 2) = inv2 := by
    have hpart2 : natPadicUnitPart p 2 = 2 := by
      have hf := pow_natPadicOrd_mul_unitPart p 2
      rwa [natPadicOrd_eq_zero_of_not_dvd (hndvd 2 le_rfl (by omega)), pow_zero, one_mul] at hf
    have hmul := congrArg (PadicInt.toZModPow 2) (natPadicUnitPart_mul_inv p 2 (by omega))
    rw [hpart2, map_mul, map_natCast, map_one] at hmul
    have hcast2 : (((2 : ℕ) : ZMod (p ^ 2)) : ZMod (p ^ 2)) = 2 := rfl
    rw [hcast2] at hmul
    rw [← one_mul (PadicInt.toZModPow 2 _), ← hinv2, mul_comm (2 : ZMod (p ^ 2)) inv2,
      mul_assoc, hmul, mul_one]
  have hb4 : natPadicOrd p 4 + 2 + 1 ≤ 1 * 4 := by
    rw [natPadicOrd_eq_zero_of_not_dvd (hndvd 4 (by omega) le_rfl)]
    omega
  have hb3 : natPadicOrd p 3 + 2 + 1 ≤ 1 * 3 := by
    rw [natPadicOrd_eq_zero_of_not_dvd (hndvd 3 (by omega) (by omega))]
  change PadicInt.toZModPow 2 (dividedScalarLogTrunc p 1 4 1) = _
  unfold dividedScalarLogTrunc
  rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    map_add, map_add, map_add, toZModPow_dividedCoeff_mul_eq_zero (by omega) hb4,
    toZModPow_dividedCoeff_mul_eq_zero (by omega) hb3, add_zero, add_zero, one_pow, mul_one,
    dividedMercatorCoeff_one, Nat.sub_self, pow_zero, map_one, one_pow, mul_one,
    dividedMercatorCoeff_of_pos (by omega),
    natPadicOrd_eq_zero_of_not_dvd (hndvd 2 le_rfl (by omega))]
  change (1 : ZMod (p ^ 2)) +
      PadicInt.toZModPow 2 ((-1 : ℤ_[p]) ^ 1 * ((p : ℤ_[p]) ^ 1) * padicUnitPartInv p 2) = _
  rw [map_mul, map_mul, pow_one, pow_one, map_neg, map_one, map_natCast, hu2]
  ring

/-- Concrete $\mathbb{Z}/25\mathbb{Z}$ Mercator evaluation over $\mathbb{Z}_5$. -/
theorem ground_zmod25_mercator_quadratic :
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hlt hdvd ↦ by
      have hmod := Nat.dvd_iff_mod_eq_zero.mp hdvd
      rcases (show m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl
      · omega
      · omega
      · omega⟩⟩
    padicScalarLogMod 5 1 2 1 = (5 : ZMod 25) ∧
      dividedScalarLogMod 5 1 2 1 = (11 : ZMod 25) ∧
      dividedScalarLogMod 5 1 2 7 = (22 : ZMod 25) := by
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have hdiv1 : dividedScalarLogMod 5 1 2 1 = (11 : ZMod 25) := by
    rw [dividedScalarLogMod_prime_sq_one 5 le_rfl (13 : ZMod 25) rfl]
    rfl
  have hscal1 : padicScalarLogMod 5 1 2 1 = (5 : ZMod 25) := by
    rw [padicScalarLogMod,
      ← p_mul_dividedScalarLogTrunc_eq 5 1 (2 * 2) (isWagonerLogExponent_odd (by omega) le_rfl) 1,
      map_mul, map_natCast, ← dividedScalarLogMod, hdiv1]
    rfl
  have hdiv7 : dividedScalarLogMod 5 1 2 7 = (22 : ZMod 25) := by
    have h7 : (1 : ℤ_[5]) + 1 + ((5 : ℕ) : ℤ_[5]) ^ 1 * 1 * 1 = 7 := by norm_num
    rw [← h7, dividedScalarLogMod_add_law 5 1 2 (isWagonerLogExponent_odd (by omega) le_rfl) 1 1,
      hdiv1]
    rfl
  exact ⟨hscal1, hdiv1, hdiv7⟩

/-- Concrete $2 \times 2$ matrix logarithm and $K_1$-regulator over $\mathbb{Z}_5$ modulo $25$. -/
theorem ground_padic5_matrix_regulator_mod25 :
    have _ : Fact (Nat.Prime 5) := ⟨Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hlt hdvd ↦ by
      have hmod := Nat.dvd_iff_mod_eq_zero.mp hdvd
      rcases (show m = 2 ∨ m = 3 ∨ m = 4 by omega) with rfl | rfl | rfl
      · omega
      · omega
      · omega⟩⟩
    (padicMatrixLogMod 5 2 1 2 (1 : Matrix (Fin 2) (Fin 2) ℤ_[5])).trace = (10 : ZMod 25) ∧
      Function.Surjective (wagonerK1RegulatorMod 5 2 2 (by omega)) := by
  let _ : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  refine ⟨?_, wagonerK1RegulatorMod_surjective 5 2 2 (by omega) (by omega)⟩
  have hlin := padicMatrixLogMod_mod_two_k_eq_linear 5 2 1 (by omega) le_rfl
    (1 : Matrix (Fin 2) (Fin 2) ℤ_[5])
  change (padicMatrixLogMod 5 2 1 (2 * 1) (1 : Matrix (Fin 2) (Fin 2) ℤ_[5])).trace = (10 : ZMod 25)
  rw [hlin, map_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, pow_one]
  rfl

/-- Concrete $\mathbb{Z}_7$ divided logarithm, matrix trace-logarithm, and quotient index $49$. -/
theorem ground_padic7_regulator_and_index :
    have _ : Fact (Nat.Prime 7) := ⟨Nat.prime_def_lt'.mpr ⟨by omega, fun m hm2 hlt hdvd ↦ by
      have hmod := Nat.dvd_iff_mod_eq_zero.mp hdvd
      rcases (show m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl
      · omega
      · omega
      · omega
      · omega
      · omega⟩⟩
    dividedScalarLogMod 7 1 2 1 = (22 : ZMod 49) ∧
      (padicMatrixLogMod 7 2 1 2 (1 : Matrix (Fin 2) (Fin 2) ℤ_[7])).trace = (14 : ZMod 49) ∧
      Nat.card (Additive (Matrix.GeneralLinearGroup (Fin 2) ℤ_[7]) ⧸
        ((k1RegulatorTower 7 2 (by omega)).levelHom 2).ker) = 49 := by
  let _ : Fact (Nat.Prime 7) := ⟨by norm_num⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [dividedScalarLogMod_prime_sq_one 7 (by omega) (25 : ZMod 49) rfl]
    rfl
  · have hlin := padicMatrixLogMod_mod_two_k_eq_linear 7 2 1 (by omega) le_rfl
      (1 : Matrix (Fin 2) (Fin 2) ℤ_[7])
    change (padicMatrixLogMod 7 2 1 (2 * 1) (1 : Matrix (Fin 2) (Fin 2) ℤ_[7])).trace =
      (14 : ZMod 49)
    rw [hlin, map_one, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, pow_one]
    rfl
  · have hsurj1 : Function.Surjective ((k1RegulatorTower 7 2 (by omega)).levelHom 1) := fun v ↦ by
      obtain ⟨g, hg⟩ := wagonerK1RegulatorMod_surjective 7 2 1 (by omega) (by omega) (v 0)
      exact ⟨g, funext fun idx ↦ by rwa [Subsingleton.elim idx 0]⟩
    rw [card_quotient_levelHom_ker_eq (k1RegulatorTower 7 2 (by omega))
      (isProjectiveRegulator_k1RegulatorTower 7 2 (by omega)) hsurj1 2]
    norm_num

end PaperLib.NumberTheory.Iwasawa.WagonerPadicK.PadicLogarithmRegulator
