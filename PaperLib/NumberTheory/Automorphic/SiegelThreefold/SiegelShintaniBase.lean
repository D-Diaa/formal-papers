/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSphericalFun
public import Mathlib.RingTheory.PowerSeries.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Shintani Whittaker Functions and Integral Hecke Operators $T(p^k)$ for $\mathrm{GSp}_4$

Develops the Shintani / Casselman--Shalika spherical Whittaker function and the family of integral
similitude-$p^k$ spherical Hecke operators $T(p^k)$ on $\mathrm{GSp}_4(\mathbb{Q}_p)$
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. The Shintani / Casselman--Shalika spherical Whittaker function $W_\alpha^{\mathrm{CS}}(v)$,
   its $W(C_2)$-invariance, dominance support, and exact generating series for both the degree-$4$
   spinor Euler factor and the degree-$5$ standard Euler factor.
2. The genuine integral similitude-$p^k$ Hecke operator $T(p^k) \in
   \mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$ for every $k \in \mathbb{N}$, proving
   $T(1) = 1$, $T(p) = T(p)$, $T(p^2) = T_0(p^2) + T_1(p^2) + R_p$, and the exact Satake
   coefficient formula $[\mathcal{S}(T(p^k))](a, b, k) = 1 + \min(a, b, k - a, k - b)(1 - p^{-1})$.

## Main definitions

* `shintaniWhittaker`, `spinorEulerSeries`, `standardEulerSeries`, `andrianovTpk`.

## Main results

* `shintaniWhittaker_weyl_invariant`, `shintaniWhittaker_support_and_values`,
  `spinorEulerSeries_eq`, `shintani_geom_mul_one_sub`,
  `shintani_spinor_generating_series`, `shintani_standard_generating_series`.
* `andrianovTpk_apply`, `andrianovTpk_small`, `satakeCoeff_andrianovTpk`.

## References

* T. Shintani, *On an explicit formula for class-$1$ ``Whittaker functions'' on $\mathrm{GL}_n$
  over $\mathfrak{P}$-adic fields*, Proc. Japan Acad. **52** (1976), no. 4, 180--182,
  doi:10.3792/pja/1195518347.
* W. Casselman and J. Shalika, *The unramified principal series of $p$-adic groups. II. The
  Whittaker function*, Compositio Math. **41** (1980), no. 2, 207--231.
* A. N. Andrianov, *Euler products corresponding to Siegel modular forms of genus $2$*,
  Russian Math. Surveys **29** (1974), no. 3, 45--116, doi:10.1070/rm1974v029n03abeh001285.

## Tags

Shintani formula, Casselman-Shalika Whittaker function, integral Hecke operator, GSp(4)
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Shintani / Casselman--Shalika Whittaker Function and Euler Generating Series -/

section ShintaniWhittaker

private lemma spw_e {K : Type*} [Field K] (α0 α1 α2 : Kˣ) :
    satakeParamWeyl .e α0 α1 α2 = (α0, α1, α2) := (satakeParamWeyl_eval α0 α1 α2).1
private lemma spw_s1 {K : Type*} [Field K] (α0 α1 α2 : Kˣ) :
    satakeParamWeyl .s1 α0 α1 α2 = (α0, α2, α1) := (satakeParamWeyl_eval α0 α1 α2).2.1
private lemma spw_s2 {K : Type*} [Field K] (α0 α1 α2 : Kˣ) :
    satakeParamWeyl .s2 α0 α1 α2 = (α0 * α2, α1, α2⁻¹) := (satakeParamWeyl_eval α0 α1 α2).2.2.1
private lemma spw_s12 {K : Type*} [Field K] (α0 α1 α2 : Kˣ) :
    satakeParamWeyl .s12 α0 α1 α2 = (α0 * α1, α2, α1⁻¹) := (satakeParamWeyl_eval α0 α1 α2).2.2.2.1
private lemma spw_s21 {K : Type*} [Field K] (α0 α1 α2 : Kˣ) :
    satakeParamWeyl .s21 α0 α1 α2 = (α0 * α2, α2⁻¹, α1) := (satakeParamWeyl_eval α0 α1 α2).2.2.2.2.1
private lemma spw_s121 {K : Type*} [Field K] (α0 α1 α2 : Kˣ) :
    satakeParamWeyl .s121 α0 α1 α2 = (α0 * α1, α1⁻¹, α2) :=
  (satakeParamWeyl_eval α0 α1 α2).2.2.2.2.2.1
private lemma spw_s212 {K : Type*} [Field K] (α0 α1 α2 : Kˣ) :
    satakeParamWeyl .s212 α0 α1 α2 = (α0 * α1 * α2, α2⁻¹, α1⁻¹) :=
  (satakeParamWeyl_eval α0 α1 α2).2.2.2.2.2.2.1
private lemma spw_w0 {K : Type*} [Field K] (α0 α1 α2 : Kˣ) :
    satakeParamWeyl .w0 α0 α1 α2 = (α0 * α1 * α2, α1⁻¹, α2⁻¹) :=
  (satakeParamWeyl_eval α0 α1 α2).2.2.2.2.2.2.2

/-- Shintani / Casselman--Shalika spherical Whittaker function on $\mathrm{GSp}_4(\mathbb{Q}_p)$:
$W_\alpha^{\mathrm{CS}}(v) = p^{-(2 v.a + v.b)} \chi_v^{\mathrm{Weyl}}(\alpha)$ for dominant
$v \in X_*(T)^+$ and $0$ otherwise. -/
def shintaniWhittaker (p : ℕ) {K : Type*} [Field K] (α0 α1 α2 : Kˣ) (v : CartanCochar) : K :=
  if v.b ≤ v.a ∧ v.c ≤ 2 * v.b then
    (p : K) ^ (-(2 * v.a + v.b)) * c2WeylChar α0 α1 α2 v
  else 0

/-- $W(C_2)$-invariance of the spherical Whittaker function in the Satake parameter $\alpha$. -/
theorem shintaniWhittaker_weyl_invariant (p : ℕ) {K : Type*} [Field K] (w : CartanWeyl)
    (α0 α1 α2 : Kˣ) (v : CartanCochar) :
    let β := satakeParamWeyl w α0 α1 α2
    shintaniWhittaker p β.1 β.2.1 β.2.2 v = shintaniWhittaker p α0 α1 α2 v := by
  dsimp only [shintaniWhittaker]
  by_cases h : v.b ≤ v.a ∧ v.c ≤ 2 * v.b
  · simp only [h, c2WeylChar_weyl_invariant]
  · simp [h]

/-- Support vanishing outside $X_*(T)^+$ and explicit values of $W_\alpha^{\mathrm{CS}}$ at
$(0,0,0), (1,1,2), (1,1,1), (2,1,2)$. -/
theorem shintaniWhittaker_support_and_values (p : ℕ) {K : Type*} [Field K] (α0 α1 α2 : Kˣ)
    (hreg : satakeRegularParam α1 α2) :
    (∀ v : CartanCochar, ¬CartanIsDominant v → shintaniWhittaker p α0 α1 α2 v = 0) ∧
    shintaniWhittaker p α0 α1 α2 ⟨0, 0, 0⟩ = 1 ∧
    shintaniWhittaker p α0 α1 α2 ⟨1, 1, 2⟩ =
      (p : K) ^ (-3 : ℤ) * ((α0 : K) ^ 2 * (α1 : K) * (α2 : K)) ∧
    shintaniWhittaker p α0 α1 α2 ⟨1, 1, 1⟩ =
      (p : K) ^ (-3 : ℤ) * ((α0 : K) * (1 + (α1 : K)) * (1 + (α2 : K))) ∧
    shintaniWhittaker p α0 α1 α2 ⟨2, 1, 2⟩ =
      (p : K) ^ (-5 : ℤ) * ((α0 : K) ^ 2 * ((α1 : K) + (α2 : K) + (α1 : K) ^ 2 * (α2 : K) +
        (α1 : K) * (α2 : K) ^ 2 + (α1 : K) * (α2 : K))) := by
  have hg := c2WeylChar_generators α0 α1 α2 hreg
  refine ⟨fun v hv ↦ ?_, ?_, ?_, ?_, ?_⟩
  · unfold shintaniWhittaker; rw [cartanIsDominant_iff] at hv; simp [hv]
  · unfold shintaniWhittaker; simp [hg.1]
  · unfold shintaniWhittaker; rw [hg.2.1]; norm_num
  · unfold shintaniWhittaker; rw [hg.2.2.1]; norm_num
  · unfold shintaniWhittaker; rw [hg.2.2.2]; norm_num

/-- Degree-$4$ spinor Euler factor polynomial in `PowerSeries K`:
$Q^{\mathrm{spin}}(\alpha; X) = (1 - \alpha_0 X)(1 - \alpha_0 \alpha_1 X)(1 - \alpha_0 \alpha_2 X)
(1 - \alpha_0 \alpha_1 \alpha_2 X)$. -/
noncomputable def spinorEulerSeries {K : Type*} [Field K] (α0 α1 α2 : Kˣ) : PowerSeries K :=
  (1 - PowerSeries.C (α0 : K) * PowerSeries.X) *
  (1 - PowerSeries.C ((α0 : K) * (α1 : K)) * PowerSeries.X) *
  (1 - PowerSeries.C ((α0 : K) * (α2 : K)) * PowerSeries.X) *
  (1 - PowerSeries.C ((α0 : K) * (α1 : K) * (α2 : K)) * PowerSeries.X)

/-- Explicit formula for `spinorEulerSeries`. -/
theorem spinorEulerSeries_eq {K : Type*} [Field K] (α0 α1 α2 : Kˣ) :
    spinorEulerSeries α0 α1 α2 =
      (1 - PowerSeries.C (α0 : K) * PowerSeries.X) *
      (1 - PowerSeries.C ((α0 : K) * (α1 : K)) * PowerSeries.X) *
      (1 - PowerSeries.C ((α0 : K) * (α2 : K)) * PowerSeries.X) *
      (1 - PowerSeries.C ((α0 : K) * (α1 : K) * (α2 : K)) * PowerSeries.X) := by
  rfl

/-- Constant term of `spinorEulerSeries` is $1$. -/
@[simp]
theorem spinorEulerSeries_constantCoeff {K : Type*} [Field K] (α0 α1 α2 : Kˣ) :
    PowerSeries.constantCoeff (spinorEulerSeries α0 α1 α2) = 1 := by
  rw [spinorEulerSeries_eq]; simp

/-- Degree-$5$ standard Euler factor polynomial in `PowerSeries K`:
$Q^{\mathrm{std}}(\alpha; X) = (1 - X)(1 - \alpha_1 X)(1 - \alpha_1^{-1} X)
(1 - \alpha_2 X)(1 - \alpha_2^{-1} X)$. -/
noncomputable def standardEulerSeries {K : Type*} [Field K] (α1 α2 : Kˣ) : PowerSeries K :=
  (1 - PowerSeries.X) *
  (1 - PowerSeries.C (α1 : K) * PowerSeries.X) *
  (1 - PowerSeries.C (α1 : K)⁻¹ * PowerSeries.X) *
  (1 - PowerSeries.C (α2 : K) * PowerSeries.X) *
  (1 - PowerSeries.C (α2 : K)⁻¹ * PowerSeries.X)

/-- Constant term of `standardEulerSeries` is $1$. -/
@[simp]
theorem standardEulerSeries_constantCoeff {K : Type*} [Field K] (α1 α2 : Kˣ) :
    PowerSeries.constantCoeff (standardEulerSeries α1 α2) = 1 := by
  unfold standardEulerSeries; simp

/-- Geometric power series identity $\bigl(\sum_{k \ge 0} r^k X^k\bigr)(1 - r X) = 1$. -/
theorem shintani_geom_mul_one_sub {R : Type*} [CommRing R] (r : R) :
    PowerSeries.mk (fun k ↦ r ^ k) * (1 - PowerSeries.C r * PowerSeries.X) = 1 := by
  ext n
  rw [mul_sub, mul_one, map_sub, PowerSeries.coeff_one, PowerSeries.coeff_mk, ← mul_assoc]
  cases n with
  | zero => simp [PowerSeries.coeff_zero_mul_X]
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, pow_succ]
    ring

private lemma powerSeries_coeff_sum {R : Type*} [CommRing R] {ι : Type*} (s : Finset ι)
    (F : ι → PowerSeries R) (n : ℕ) :
    PowerSeries.coeff n (∑ i ∈ s, F i) = ∑ i ∈ s, PowerSeries.coeff n (F i) :=
  map_sum (PowerSeries.coeff n) F s

/-- Shintani / Casselman--Shalika spinor generating series:
$\bigl(\sum_{k \ge 0} p^{3 k} W_\alpha^{\mathrm{CS}}(k, k, k) X^k\bigr) \cdot
Q^{\mathrm{spin}}(\alpha; X) = 1$ in `PowerSeries K`. -/
theorem shintani_spinor_generating_series (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) (hreg : satakeRegularParam α1 α2) :
    PowerSeries.mk (fun k ↦ (p : K) ^ (3 * k) * shintaniWhittaker p α0 α1 α2 ⟨k, k, k⟩) *
      spinorEulerSeries α0 α1 α2 = 1 := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h0z : (α0 : K) ≠ 0 := α0.ne_zero
  have h1z : (α1 : K) ≠ 0 := α1.ne_zero
  have h2z : (α2 : K) ≠ 0 := α2.ne_zero
  let Dρ : K := c2WeylDenom α1 α2 * ((α0 * α1 ^ 2 * α2 : Kˣ) : K)
  have hDρ : Dρ ≠ 0 := mul_ne_zero (c2WeylDenom_ne_zero α1 α2 hreg) (Units.ne_zero _)
  have hnorm : ∀ k : ℕ,
      (p : K) ^ (3 * k) * shintaniWhittaker p α0 α1 α2 ⟨k, k, k⟩ =
        c2WeylChar α0 α1 α2 ⟨k, k, k⟩ := fun k ↦ by
    unfold shintaniWhittaker
    have hdom : (k : ℤ) ≤ (k : ℤ) ∧ (k : ℤ) ≤ 2 * (k : ℤ) := ⟨le_rfl, by omega⟩
    simp only [hdom, and_self, ↓reduceIte, ← mul_assoc]
    rw [show -(2 * (k : ℤ) + (k : ℤ)) = -((3 * k : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero (3 * k) hp0), one_mul]
  let ρw : CartanWeyl → K := fun w ↦
    let β := satakeParamWeyl w α0 α1 α2
    ((-1 : K) ^ cartanWeylLength w) * ((β.1 * β.2.1 ^ 2 * β.2.2 : Kˣ) : K)
  let rw_spin : CartanWeyl → K := fun w ↦
    let β := satakeParamWeyl w α0 α1 α2
    ((β.1 * β.2.1 * β.2.2 : Kˣ) : K)
  have hmulD : PowerSeries.C Dρ *
      PowerSeries.mk (fun k ↦ (p : K) ^ (3 * k) * shintaniWhittaker p α0 α1 α2 ⟨k, k, k⟩) =
      ∑ w : CartanWeyl, PowerSeries.C (ρw w) * PowerSeries.mk (fun k ↦ rw_spin w ^ k) := by
    ext k
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hnorm k, mul_comm Dρ,
      c2WeylChar_mul_denom α0 α1 α2 hreg ⟨k, k, k⟩, powerSeries_coeff_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    dsimp only [ρw, rw_spin]
    simp only [zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val]; ring
  set f0 : PowerSeries K := 1 - PowerSeries.C (α0 : K) * PowerSeries.X
  set f1 : PowerSeries K := 1 - PowerSeries.C ((α0 : K) * (α1 : K)) * PowerSeries.X
  set f2 : PowerSeries K := 1 - PowerSeries.C ((α0 : K) * (α2 : K)) * PowerSeries.X
  set f12 : PowerSeries K := 1 - PowerSeries.C ((α0 : K) * (α1 : K) * (α2 : K)) * PowerSeries.X
  have hQ_eq : spinorEulerSeries α0 α1 α2 = f0 * f1 * f2 * f12 := rfl
  have hr_vals : rw_spin .e = (α0 : K) * (α1 : K) * (α2 : K) ∧
      rw_spin .s1 = (α0 : K) * (α1 : K) * (α2 : K) ∧
      rw_spin .s2 = (α0 : K) * (α1 : K) ∧
      rw_spin .s12 = (α0 : K) * (α2 : K) ∧
      rw_spin .s21 = (α0 : K) * (α1 : K) ∧
      rw_spin .s121 = (α0 : K) * (α2 : K) ∧
      rw_spin .s212 = (α0 : K) ∧
      rw_spin .w0 = (α0 : K) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (dsimp only [rw_spin];
        simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
          Units.val_mul, Units.val_inv_eq_inv_val]) <;>
      field_simp [h0z, h1z, h2z]
  have hpoly : PowerSeries.C Dρ *
      (PowerSeries.mk (fun k ↦ (p : K) ^ (3 * k) * shintaniWhittaker p α0 α1 α2 ⟨k, k, k⟩) *
        spinorEulerSeries α0 α1 α2) = PowerSeries.C Dρ := by
    rw [← mul_assoc, hmulD, Finset.sum_mul, cartanWeyl_sum_univ, hQ_eq]
    have hg0 : PowerSeries.mk (fun k ↦ (α0 : K) ^ k) * f0 = 1 :=
      shintani_geom_mul_one_sub _
    have hg1 : PowerSeries.mk (fun k ↦ ((α0 : K) * (α1 : K)) ^ k) * f1 = 1 :=
      shintani_geom_mul_one_sub _
    have hg2 : PowerSeries.mk (fun k ↦ ((α0 : K) * (α2 : K)) ^ k) * f2 = 1 :=
      shintani_geom_mul_one_sub _
    have hg12 : PowerSeries.mk (fun k ↦ ((α0 : K) * (α1 : K) * (α2 : K)) ^ k) * f12 = 1 :=
      shintani_geom_mul_one_sub _
    rw [hr_vals.1, hr_vals.2.1, hr_vals.2.2.1, hr_vals.2.2.2.1, hr_vals.2.2.2.2.1,
      hr_vals.2.2.2.2.2.1, hr_vals.2.2.2.2.2.2.1, hr_vals.2.2.2.2.2.2.2]
    have hsimp :
        PowerSeries.C (ρw .e) * PowerSeries.mk (fun k ↦ ((α0 : K) * (α1 : K) * (α2 : K)) ^ k) *
          (f0 * f1 * f2 * f12) +
        PowerSeries.C (ρw .s1) * PowerSeries.mk (fun k ↦ ((α0 : K) * (α1 : K) * (α2 : K)) ^ k) *
          (f0 * f1 * f2 * f12) +
        PowerSeries.C (ρw .s2) * PowerSeries.mk (fun k ↦ ((α0 : K) * (α1 : K)) ^ k) *
          (f0 * f1 * f2 * f12) +
        PowerSeries.C (ρw .s12) * PowerSeries.mk (fun k ↦ ((α0 : K) * (α2 : K)) ^ k) *
          (f0 * f1 * f2 * f12) +
        PowerSeries.C (ρw .s21) * PowerSeries.mk (fun k ↦ ((α0 : K) * (α1 : K)) ^ k) *
          (f0 * f1 * f2 * f12) +
        PowerSeries.C (ρw .s121) * PowerSeries.mk (fun k ↦ ((α0 : K) * (α2 : K)) ^ k) *
          (f0 * f1 * f2 * f12) +
        PowerSeries.C (ρw .s212) * PowerSeries.mk (fun k ↦ (α0 : K) ^ k) *
          (f0 * f1 * f2 * f12) +
        PowerSeries.C (ρw .w0) * PowerSeries.mk (fun k ↦ (α0 : K) ^ k) *
          (f0 * f1 * f2 * f12) =
        PowerSeries.C (ρw .e + ρw .s1) * (f0 * f1 * f2) +
        PowerSeries.C (ρw .s2 + ρw .s21) * (f0 * f2 * f12) +
        PowerSeries.C (ρw .s12 + ρw .s121) * (f0 * f1 * f12) +
        PowerSeries.C (ρw .s212 + ρw .w0) * (f1 * f2 * f12) := by
      have c12 : ∀ r : K, PowerSeries.C r *
          PowerSeries.mk (fun k ↦ ((α0 : K) * (α1 : K) * (α2 : K)) ^ k) *
          (f0 * f1 * f2 * f12) = PowerSeries.C r * (f0 * f1 * f2) := fun r ↦ by
        calc _ = PowerSeries.C r *
              ((PowerSeries.mk (fun k ↦ ((α0 : K) * (α1 : K) * (α2 : K)) ^ k) * f12) *
                (f0 * f1 * f2)) := by ring
          _ = PowerSeries.C r * (f0 * f1 * f2) := by rw [hg12, one_mul]
      have c1 : ∀ r : K, PowerSeries.C r *
          PowerSeries.mk (fun k ↦ ((α0 : K) * (α1 : K)) ^ k) *
          (f0 * f1 * f2 * f12) = PowerSeries.C r * (f0 * f2 * f12) := fun r ↦ by
        calc _ = PowerSeries.C r *
              ((PowerSeries.mk (fun k ↦ ((α0 : K) * (α1 : K)) ^ k) * f1) *
                (f0 * f2 * f12)) := by ring
          _ = PowerSeries.C r * (f0 * f2 * f12) := by rw [hg1, one_mul]
      have c2 : ∀ r : K, PowerSeries.C r *
          PowerSeries.mk (fun k ↦ ((α0 : K) * (α2 : K)) ^ k) *
          (f0 * f1 * f2 * f12) = PowerSeries.C r * (f0 * f1 * f12) := fun r ↦ by
        calc _ = PowerSeries.C r *
              ((PowerSeries.mk (fun k ↦ ((α0 : K) * (α2 : K)) ^ k) * f2) *
                (f0 * f1 * f12)) := by ring
          _ = PowerSeries.C r * (f0 * f1 * f12) := by rw [hg2, one_mul]
      have c0 : ∀ r : K, PowerSeries.C r * PowerSeries.mk (fun k ↦ (α0 : K) ^ k) *
          (f0 * f1 * f2 * f12) = PowerSeries.C r * (f1 * f2 * f12) := fun r ↦ by
        calc _ = PowerSeries.C r *
              ((PowerSeries.mk (fun k ↦ (α0 : K) ^ k) * f0) * (f1 * f2 * f12)) := by ring
          _ = PowerSeries.C r * (f1 * f2 * f12) := by rw [hg0, one_mul]
      rw [c12, c12, c1, c2, c1, c2, c0, c0]; simp only [map_add]; ring
    rw [hsimp]
    have hD_val : Dρ = (α0 : K) * ((α1 : K) - (α2 : K)) * ((α2 : K) - 1) * ((α1 : K) - 1) *
        ((α1 : K) * (α2 : K) - 1) / ((α1 : K) * (α2 : K)) := by
      dsimp only [Dρ]; rw [c2WeylDenom_eq]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]
      field_simp [h1z, h2z]
    have hc0 : (ρw .e + ρw .s1) + (ρw .s2 + ρw .s21) + (ρw .s12 + ρw .s121) +
        (ρw .s212 + ρw .w0) = Dρ := by
      rw [hD_val]; dsimp only [ρw]
      simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
        cartanWeyl_length_inv_eval.1, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val]
      field_simp [h0z, h1z, h2z]; ring
    have hc1 : (ρw .e + ρw .s1) * ((α0 : K) + (α0 : K) * (α1 : K) + (α0 : K) * (α2 : K)) +
        (ρw .s2 + ρw .s21) *
          ((α0 : K) + (α0 : K) * (α2 : K) + (α0 : K) * (α1 : K) * (α2 : K)) +
        (ρw .s12 + ρw .s121) *
          ((α0 : K) + (α0 : K) * (α1 : K) + (α0 : K) * (α1 : K) * (α2 : K)) +
        (ρw .s212 + ρw .w0) *
          ((α0 : K) * (α1 : K) + (α0 : K) * (α2 : K) + (α0 : K) * (α1 : K) * (α2 : K)) = 0 := by
      dsimp only [ρw]
      simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
        cartanWeyl_length_inv_eval.1, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val]
      field_simp [h0z, h1z, h2z]; ring
    have hc2 : (ρw .e + ρw .s1) *
          ((α0 : K) * ((α0 : K) * (α1 : K)) + (α0 : K) * ((α0 : K) * (α2 : K)) +
            ((α0 : K) * (α1 : K)) * ((α0 : K) * (α2 : K))) +
        (ρw .s2 + ρw .s21) *
          ((α0 : K) * ((α0 : K) * (α2 : K)) + (α0 : K) * ((α0 : K) * (α1 : K) * (α2 : K)) +
            ((α0 : K) * (α2 : K)) * ((α0 : K) * (α1 : K) * (α2 : K))) +
        (ρw .s12 + ρw .s121) *
          ((α0 : K) * ((α0 : K) * (α1 : K)) + (α0 : K) * ((α0 : K) * (α1 : K) * (α2 : K)) +
            ((α0 : K) * (α1 : K)) * ((α0 : K) * (α1 : K) * (α2 : K))) +
        (ρw .s212 + ρw .w0) *
          (((α0 : K) * (α1 : K)) * ((α0 : K) * (α2 : K)) +
            ((α0 : K) * (α1 : K)) * ((α0 : K) * (α1 : K) * (α2 : K)) +
            ((α0 : K) * (α2 : K)) * ((α0 : K) * (α1 : K) * (α2 : K))) = 0 := by
      dsimp only [ρw]
      simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
        cartanWeyl_length_inv_eval.1, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val]
      field_simp [h0z, h1z, h2z]; ring
    have hc3 : (ρw .e + ρw .s1) *
          ((α0 : K) * ((α0 : K) * (α1 : K)) * ((α0 : K) * (α2 : K))) +
        (ρw .s2 + ρw .s21) *
          ((α0 : K) * ((α0 : K) * (α2 : K)) * ((α0 : K) * (α1 : K) * (α2 : K))) +
        (ρw .s12 + ρw .s121) *
          ((α0 : K) * ((α0 : K) * (α1 : K)) * ((α0 : K) * (α1 : K) * (α2 : K))) +
        (ρw .s212 + ρw .w0) *
          (((α0 : K) * (α1 : K)) * ((α0 : K) * (α2 : K)) *
            ((α0 : K) * (α1 : K) * (α2 : K))) = 0 := by
      dsimp only [ρw]
      simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
        cartanWeyl_length_inv_eval.1, Units.val_mul, Units.val_pow_eq_pow_val,
        Units.val_inv_eq_inv_val]
      field_simp [h0z, h1z, h2z]; ring
    have hexp : ∀ (A B C1 D1 a b c d : K),
        PowerSeries.C A * ((1 - PowerSeries.C a * PowerSeries.X) *
            (1 - PowerSeries.C b * PowerSeries.X) * (1 - PowerSeries.C c * PowerSeries.X)) +
        PowerSeries.C B * ((1 - PowerSeries.C a * PowerSeries.X) *
            (1 - PowerSeries.C c * PowerSeries.X) * (1 - PowerSeries.C d * PowerSeries.X)) +
        PowerSeries.C C1 * ((1 - PowerSeries.C a * PowerSeries.X) *
            (1 - PowerSeries.C b * PowerSeries.X) * (1 - PowerSeries.C d * PowerSeries.X)) +
        PowerSeries.C D1 * ((1 - PowerSeries.C b * PowerSeries.X) *
            (1 - PowerSeries.C c * PowerSeries.X) * (1 - PowerSeries.C d * PowerSeries.X)) =
        PowerSeries.C (A + B + C1 + D1) -
        PowerSeries.C (A * (a + b + c) + B * (a + c + d) + C1 * (a + b + d) +
          D1 * (b + c + d)) * PowerSeries.X +
        PowerSeries.C (A * (a * b + a * c + b * c) + B * (a * c + a * d + c * d) +
          C1 * (a * b + a * d + b * d) + D1 * (b * c + b * d + c * d)) * PowerSeries.X ^ 2 -
        PowerSeries.C (A * (a * b * c) + B * (a * c * d) + C1 * (a * b * d) +
          D1 * (b * c * d)) * PowerSeries.X ^ 3 := by
      intro A B C1 D1 a b c d
      simp only [map_add, map_mul]; ring
    dsimp only [f0, f1, f2, f12]
    rw [hexp, hc0, hc1, hc2, hc3]; simp
  ext n
  have h := congrArg (PowerSeries.coeff n) hpoly
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C] at h
  apply mul_left_cancel₀ hDρ
  rw [h, PowerSeries.coeff_one]; by_cases hn : n = 0 <;> simp [hn]

/-- Shintani / Casselman--Shalika standard generating series:
$\bigl(\sum_{k \ge 0} p^{2 k} W_\alpha^{\mathrm{CS}}(k, 0, 0) X^k\bigr) \cdot
Q^{\mathrm{std}}(\alpha; X) = 1 - X^2$ in `PowerSeries K`. -/
theorem shintani_standard_generating_series (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] (α0 α1 α2 : Kˣ) (hreg : satakeRegularParam α1 α2) :
    PowerSeries.mk (fun k ↦ (p : K) ^ (2 * k) * shintaniWhittaker p α0 α1 α2 ⟨k, 0, 0⟩) *
      standardEulerSeries α1 α2 = 1 - PowerSeries.X ^ 2 := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h0z : (α0 : K) ≠ 0 := α0.ne_zero
  have h1z : (α1 : K) ≠ 0 := α1.ne_zero
  have h2z : (α2 : K) ≠ 0 := α2.ne_zero
  let Dρ : K := c2WeylDenom α1 α2 * ((α0 * α1 ^ 2 * α2 : Kˣ) : K)
  have hDρ : Dρ ≠ 0 := mul_ne_zero (c2WeylDenom_ne_zero α1 α2 hreg) (Units.ne_zero _)
  have hnorm : ∀ k : ℕ,
      (p : K) ^ (2 * k) * shintaniWhittaker p α0 α1 α2 ⟨k, 0, 0⟩ =
        c2WeylChar α0 α1 α2 ⟨k, 0, 0⟩ := fun k ↦ by
    unfold shintaniWhittaker
    have hdom : (0 : ℤ) ≤ (k : ℤ) ∧ (0 : ℤ) ≤ 2 * (0 : ℤ) := ⟨Int.natCast_nonneg k, by omega⟩
    simp only [hdom, and_self, ↓reduceIte, ← mul_assoc]
    rw [show -(2 * (k : ℤ) + (0 : ℤ)) = -((2 * k : ℕ) : ℤ) by push_cast; ring,
      zpow_neg, zpow_natCast, mul_inv_cancel₀ (pow_ne_zero (2 * k) hp0), one_mul]
  let ρw : CartanWeyl → K := fun w ↦
    let β := satakeParamWeyl w α0 α1 α2
    ((-1 : K) ^ cartanWeylLength w) * ((β.1 * β.2.1 ^ 2 * β.2.2 : Kˣ) : K)
  let rw_std : CartanWeyl → K := fun w ↦ ((satakeParamWeyl w α0 α1 α2).2.1 : K)
  have hmulD : PowerSeries.C Dρ *
      PowerSeries.mk (fun k ↦ (p : K) ^ (2 * k) * shintaniWhittaker p α0 α1 α2 ⟨k, 0, 0⟩) =
      ∑ w : CartanWeyl, PowerSeries.C (ρw w) * PowerSeries.mk (fun k ↦ rw_std w ^ k) := by
    ext k
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk, hnorm k, mul_comm Dρ,
      c2WeylChar_mul_denom α0 α1 α2 hreg ⟨k, 0, 0⟩, powerSeries_coeff_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]
    dsimp only [ρw, rw_std]
    simp only [zpow_zero, one_mul, mul_one, zpow_natCast, Units.val_pow_eq_pow_val]; ring
  set g0 : PowerSeries K := 1 - PowerSeries.X
  set g1 : PowerSeries K := 1 - PowerSeries.C (α1 : K) * PowerSeries.X
  set g1i : PowerSeries K := 1 - PowerSeries.C (α1 : K)⁻¹ * PowerSeries.X
  set g2 : PowerSeries K := 1 - PowerSeries.C (α2 : K) * PowerSeries.X
  set g2i : PowerSeries K := 1 - PowerSeries.C (α2 : K)⁻¹ * PowerSeries.X
  have hQ_eq : standardEulerSeries α1 α2 = g0 * g1 * g1i * g2 * g2i := rfl
  have hpoly : PowerSeries.C Dρ *
      (PowerSeries.mk (fun k ↦ (p : K) ^ (2 * k) * shintaniWhittaker p α0 α1 α2 ⟨k, 0, 0⟩) *
        standardEulerSeries α1 α2) = PowerSeries.C Dρ * (1 - PowerSeries.X ^ 2) := by
    rw [← mul_assoc, hmulD, Finset.sum_mul, cartanWeyl_sum_univ, hQ_eq]
    have hg1 := shintani_geom_mul_one_sub (α1 : K)
    have hg1i := shintani_geom_mul_one_sub (α1 : K)⁻¹
    have hg2 := shintani_geom_mul_one_sub (α2 : K)
    have hg2i := shintani_geom_mul_one_sub (α2 : K)⁻¹
    simp only [rw_std, spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
      Units.val_inv_eq_inv_val]
    have c1 : ∀ r : K, PowerSeries.C r * PowerSeries.mk (fun k ↦ (α1 : K) ^ k) *
        (g0 * g1 * g1i * g2 * g2i) = PowerSeries.C r * (g0 * g1i * g2 * g2i) := fun r ↦ by
      calc _ = PowerSeries.C r * ((PowerSeries.mk (fun k ↦ (α1 : K) ^ k) * g1) *
            (g0 * g1i * g2 * g2i)) := by ring
        _ = _ := by rw [hg1, one_mul]
    have c1i : ∀ r : K, PowerSeries.C r * PowerSeries.mk (fun k ↦ (α1 : K)⁻¹ ^ k) *
        (g0 * g1 * g1i * g2 * g2i) = PowerSeries.C r * (g0 * g1 * g2 * g2i) := fun r ↦ by
      calc _ = PowerSeries.C r * ((PowerSeries.mk (fun k ↦ (α1 : K)⁻¹ ^ k) * g1i) *
            (g0 * g1 * g2 * g2i)) := by ring
        _ = _ := by rw [hg1i, one_mul]
    have c2 : ∀ r : K, PowerSeries.C r * PowerSeries.mk (fun k ↦ (α2 : K) ^ k) *
        (g0 * g1 * g1i * g2 * g2i) = PowerSeries.C r * (g0 * g1 * g1i * g2i) := fun r ↦ by
      calc _ = PowerSeries.C r * ((PowerSeries.mk (fun k ↦ (α2 : K) ^ k) * g2) *
            (g0 * g1 * g1i * g2i)) := by ring
        _ = _ := by rw [hg2, one_mul]
    have c2i : ∀ r : K, PowerSeries.C r * PowerSeries.mk (fun k ↦ (α2 : K)⁻¹ ^ k) *
        (g0 * g1 * g1i * g2 * g2i) = PowerSeries.C r * (g0 * g1 * g1i * g2) := fun r ↦ by
      calc _ = PowerSeries.C r * ((PowerSeries.mk (fun k ↦ (α2 : K)⁻¹ ^ k) * g2i) *
            (g0 * g1 * g1i * g2)) := by ring
        _ = _ := by rw [hg2i, one_mul]
    rw [c1, c2, c1, c2, c2i, c1i, c2i, c1i]
    have hfactor :
        PowerSeries.C (ρw .e) * (g0 * g1i * g2 * g2i) +
        PowerSeries.C (ρw .s1) * (g0 * g1 * g1i * g2i) +
        PowerSeries.C (ρw .s2) * (g0 * g1i * g2 * g2i) +
        PowerSeries.C (ρw .s12) * (g0 * g1 * g1i * g2i) +
        PowerSeries.C (ρw .s21) * (g0 * g1 * g1i * g2) +
        PowerSeries.C (ρw .s121) * (g0 * g1 * g2 * g2i) +
        PowerSeries.C (ρw .s212) * (g0 * g1 * g1i * g2) +
        PowerSeries.C (ρw .w0) * (g0 * g1 * g2 * g2i) =
        g0 * (PowerSeries.C (ρw .e + ρw .s2) * (g1i * g2 * g2i) +
          PowerSeries.C (ρw .s121 + ρw .w0) * (g1 * g2 * g2i) +
          PowerSeries.C (ρw .s1 + ρw .s12) * (g1 * g1i * g2i) +
          PowerSeries.C (ρw .s21 + ρw .s212) * (g1 * g1i * g2)) := by
      simp only [map_add]; ring
    rw [hfactor]
    have hD_val : Dρ = (α0 : K) * ((α1 : K) - (α2 : K)) * ((α2 : K) - 1) * ((α1 : K) - 1) *
        ((α1 : K) * (α2 : K) - 1) / ((α1 : K) * (α2 : K)) := by
      dsimp only [Dρ]; rw [c2WeylDenom_eq]
      simp only [Units.val_mul, Units.val_pow_eq_pow_val]; field_simp [h1z, h2z]
    have hinner :
        PowerSeries.C (ρw .e + ρw .s2) * (g1i * g2 * g2i) +
        PowerSeries.C (ρw .s121 + ρw .w0) * (g1 * g2 * g2i) +
        PowerSeries.C (ρw .s1 + ρw .s12) * (g1 * g1i * g2i) +
        PowerSeries.C (ρw .s21 + ρw .s212) * (g1 * g1i * g2) =
        PowerSeries.C Dρ * (1 + PowerSeries.X) := by
      set A := ρw .e + ρw .s2; set B := ρw .s121 + ρw .w0
      set C1 := ρw .s1 + ρw .s12; set D1 := ρw .s21 + ρw .s212
      set a := (α1 : K); set b := (α1 : K)⁻¹; set c := (α2 : K); set d := (α2 : K)⁻¹
      have hexp :
          PowerSeries.C A * ((1 - PowerSeries.C b * PowerSeries.X) *
            (1 - PowerSeries.C c * PowerSeries.X) * (1 - PowerSeries.C d * PowerSeries.X)) +
          PowerSeries.C B * ((1 - PowerSeries.C a * PowerSeries.X) *
            (1 - PowerSeries.C c * PowerSeries.X) * (1 - PowerSeries.C d * PowerSeries.X)) +
          PowerSeries.C C1 * ((1 - PowerSeries.C a * PowerSeries.X) *
            (1 - PowerSeries.C b * PowerSeries.X) * (1 - PowerSeries.C d * PowerSeries.X)) +
          PowerSeries.C D1 * ((1 - PowerSeries.C a * PowerSeries.X) *
            (1 - PowerSeries.C b * PowerSeries.X) * (1 - PowerSeries.C c * PowerSeries.X)) =
          PowerSeries.C (A + B + C1 + D1) -
          PowerSeries.C (A * (b + c + d) + B * (a + c + d) + C1 * (a + b + d) +
            D1 * (a + b + c)) * PowerSeries.X +
          PowerSeries.C (A * (b * c + b * d + c * d) + B * (a * c + a * d + c * d) +
            C1 * (a * b + a * d + b * d) + D1 * (a * b + a * c + b * c)) * PowerSeries.X ^ 2 -
          PowerSeries.C (A * (b * c * d) + B * (a * c * d) + C1 * (a * b * d) +
            D1 * (a * b * c)) * PowerSeries.X ^ 3 := by
        simp only [map_add, map_mul]; ring
      have k0 : A + B + C1 + D1 = Dρ := by
        rw [hD_val]; dsimp only [A, B, C1, D1, ρw]
        simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
          cartanWeyl_length_inv_eval.1, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_inv_eq_inv_val]
        field_simp [h0z, h1z, h2z]; ring
      have k1 : A * (b + c + d) + B * (a + c + d) + C1 * (a + b + d) +
          D1 * (a + b + c) = -Dρ := by
        rw [hD_val]; dsimp only [A, B, C1, D1, a, b, c, d, ρw]
        simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
          cartanWeyl_length_inv_eval.1, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_inv_eq_inv_val]
        field_simp [h0z, h1z, h2z]; ring
      have k2 : A * (b * c + b * d + c * d) + B * (a * c + a * d + c * d) +
          C1 * (a * b + a * d + b * d) + D1 * (a * b + a * c + b * c) = 0 := by
        dsimp only [A, B, C1, D1, a, b, c, d, ρw]
        simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
          cartanWeyl_length_inv_eval.1, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_inv_eq_inv_val]
        field_simp [h0z, h1z, h2z]; ring
      have k3 : A * (b * c * d) + B * (a * c * d) + C1 * (a * b * d) +
          D1 * (a * b * c) = 0 := by
        dsimp only [A, B, C1, D1, a, b, c, d, ρw]
        simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
          cartanWeyl_length_inv_eval.1, Units.val_mul, Units.val_pow_eq_pow_val,
          Units.val_inv_eq_inv_val]
        field_simp [h0z, h1z, h2z]; ring
      dsimp only [g1, g1i, g2, g2i]; rw [hexp, k0, k1, k2, k3]; simp [mul_add]
    rw [hinner]; dsimp only [g0]; ring
  ext n
  have h := congrArg (PowerSeries.coeff n) hpoly
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul] at h
  exact mul_left_cancel₀ hDρ h

end ShintaniWhittaker

/-! ### 2. Integral Similitude-$p^k$ Hecke Operators $T(p^k)$ and Their Satake Transform -/

section IntegralHeckeOperators

/-- The genuine integral similitude-$p^k$ spherical Hecke operator
$T(p^k) = \mathbf{1}_{\{g \in M_4(\mathbb{Z}_p) \cap \mathrm{GSp}_4(\mathbb{Q}_p) \mid
\|\mu(g)\|_p = p^{-k}\}} \in \mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$. -/
noncomputable def andrianovTpk (p : ℕ) [Fact p.Prime] (k : ℕ) : GSp4Hecke p where
  toFun g :=
    if ‖(g.sim : ℚ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)) ∧ ∀ i j : Fin 4, ‖g.mat i j‖ ≤ 1 then 1 else 0
  biInv k1 hk1 k2 hk2 g := by
    have hk1' := (cartanCompactSubgroup_mem_iff k1).mp hk1
    have hk2' := (cartanCompactSubgroup_mem_iff k2).mp hk2
    have hsim : ‖((k1 * g * k2).sim : ℚ_[p])‖ = ‖(g.sim : ℚ_[p])‖ := by
      simp [cartanGSp4_mul_sim, Units.val_mul, norm_mul, hk1'.1, hk2'.1]
    have hentry : (∀ i j : Fin 4, ‖(k1 * g * k2).mat i j‖ ≤ 1) ↔
        (∀ i j : Fin 4, ‖g.mat i j‖ ≤ 1) := by
      constructor
      · intro h
        have hg : g = k1⁻¹ * (k1 * g * k2) * k2⁻¹ := by group
        rw [hg]
        exact cartan_entry_norm_mul_compact ((cartanCompactSubgroup p).inv_mem hk1)
          ((cartanCompactSubgroup p).inv_mem hk2) zero_le_one h
      · intro h; exact cartan_entry_norm_mul_compact hk1 hk2 zero_le_one h
    simp only [hsim, hentry]
  finSupp := by
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
    let box : Finset CartanCochar :=
      ((Finset.range (k + 1)) ×ˢ (Finset.range (k + 1))).image fun ab ↦
        ⟨(ab.1 : ℤ), (ab.2 : ℤ), (k : ℤ)⟩
    have hV_fin : Set.Finite {v : CartanDomCochar | v.val ∈ box} :=
      box.finite_toSet.preimage fun u _ v _ h ↦ CartanDomCochar.ext h
    have hU_fin : Set.Finite (⋃ v ∈ {v : CartanDomCochar | v.val ∈ box},
        {q : GSp4LeftCoset p | Quotient.liftOn' q (fun g ↦ cartanDomInvariant p g = v)
          (fun a b hab ↦ propext (by
            have hmem : a⁻¹ * b ∈ cartanCompactSubgroup p := QuotientGroup.leftRel_apply.mp hab
            have hEq : b = 1 * a * (a⁻¹ * b) := by group
            rw [hEq, (cartanDomInvariant_laws p a).2.2.1 1 (cartanCompactSubgroup p).one_mem
              (a⁻¹ * b) hmem]))}) :=
      hV_fin.biUnion fun v _ ↦ cartan_doubleCoset_leftCosets_finite p v
    refine hU_fin.subset fun q hq ↦ ?_
    induction q using Quotient.inductionOn' with
    | h g =>
      rw [Function.mem_support] at hq
      have hcond : ‖(g.sim : ℚ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)) ∧
          ∀ i j : Fin 4, ‖g.mat i j‖ ≤ 1 := by
        by_cases hc : ‖(g.sim : ℚ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)) ∧
            ∀ i j : Fin 4, ‖g.mat i j‖ ≤ 1
        · exact hc
        · exfalso; exact hq (by dsimp only [Quotient.liftOn'_mk'']; simp only [hc, ↓reduceIte])
      let v := cartanDomInvariant p g
      rcases (cartanDomInvariant_laws p g).1 with ⟨k1, hk1, k2, hk2, hgeq⟩
      have hk1' := (cartanCompactSubgroup_mem_iff k1).mp hk1
      have hk2' := (cartanCompactSubgroup_mem_iff k2).mp hk2
      have hvc : v.val.c = (k : ℤ) := by
        have hs := hcond.1
        rw [hgeq, cartanGSp4_mul_sim, cartanGSp4_mul_sim, cartanCocharMat_sim, Units.val_mul,
          Units.val_mul, norm_mul, norm_mul, hk1'.1, hk2'.1, one_mul, mul_one,
          cartan_norm_primeUnit_zpow] at hs
        have := (zpow_right_strictMono₀ hp1).injective hs; dsimp only [v]; omega
      have hva : v.val.a ≤ (k : ℤ) := by
        have htv : cartanCocharMat p v.val = k1⁻¹ * g * k2⁻¹ := by
          change g = k1 * cartanCocharMat p v.val * k2 at hgeq; rw [hgeq]; group
        have h22 := cartan_entry_norm_mul_compact ((cartanCompactSubgroup p).inv_mem hk1)
          ((cartanCompactSubgroup p).inv_mem hk2) zero_le_one hcond.2 2 2
        rw [← htv, cartanCocharMat_mat_apply] at h22
        simp only [cartanVec4_eval, ↓reduceIte, cartan_norm_primeUnit_zpow, neg_sub] at h22
        rw [← zpow_zero (p : ℝ)] at h22
        have := (zpow_le_zpow_iff_right₀ hp1).mp h22; omega
      have hdom := (cartanIsDominant_iff v.val).mp v.isDom
      have hv_in : v.val ∈ box := Finset.mem_image.mpr
        ⟨(v.val.a.toNat, v.val.b.toNat),
          Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
            Finset.mem_range.mpr (by omega)⟩, by ext <;> dsimp only <;> omega⟩
      exact Set.mem_biUnion hv_in rfl

/-- Evaluation formula for `andrianovTpk`. -/
theorem andrianovTpk_apply {p : ℕ} [Fact p.Prime] (k : ℕ) (g : CartanGSp4 ℚ_[p]) :
    (andrianovTpk p k).toFun g =
      if ‖(g.sim : ℚ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)) ∧ ∀ i j : Fin 4, ‖g.mat i j‖ ≤ 1
      then 1 else 0 := by
  rfl

/-- Identification of the small integral Hecke operators:
$T(1) = 1$, $T(p)$ is the primary generator, and $T(p^2) = T_0(p^2) + T_1(p^2) + R_p$. -/
theorem andrianovTpk_small (p : ℕ) [Fact p.Prime] :
    andrianovTpk p 0 = 1 ∧
    andrianovTpk p 1 = gsp4HeckeTp p ∧
    andrianovTpk p 2 = gsp4HeckeT0p2 p + gsp4HeckeT1p2 p + gsp4HeckeRp p := by
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hchar_dom : ∀ (k : ℕ) (g : CartanGSp4 ℚ_[p]),
      (‖(g.sim : ℚ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)) ∧ ∀ i j : Fin 4, ‖g.mat i j‖ ≤ 1) ↔
      let v := cartanDomInvariant p g
      v.val.c = (k : ℤ) ∧ v.val.a ≤ (k : ℤ) := by
    intro k g
    let v := cartanDomInvariant p g
    rcases (cartanDomInvariant_laws p g).1 with ⟨k1, hk1, k2, hk2, hgeq⟩
    have hk1' := (cartanCompactSubgroup_mem_iff k1).mp hk1
    have hk2' := (cartanCompactSubgroup_mem_iff k2).mp hk2
    have hsim : ‖(g.sim : ℚ_[p])‖ = (p : ℝ) ^ (-v.val.c) := by
      rw [hgeq, cartanGSp4_mul_sim, cartanGSp4_mul_sim, cartanCocharMat_sim, Units.val_mul,
        Units.val_mul, norm_mul, norm_mul, hk1'.1, hk2'.1, one_mul, mul_one,
        cartan_norm_primeUnit_zpow]
    constructor
    · rintro ⟨hs, he⟩
      rw [hsim] at hs
      have hvc : v.val.c = (k : ℤ) := by
        have := (zpow_right_strictMono₀ hp1).injective hs; omega
      have htv : cartanCocharMat p v.val = k1⁻¹ * g * k2⁻¹ := by
        change g = k1 * cartanCocharMat p v.val * k2 at hgeq; rw [hgeq]; group
      have h22 := cartan_entry_norm_mul_compact ((cartanCompactSubgroup p).inv_mem hk1)
        ((cartanCompactSubgroup p).inv_mem hk2) zero_le_one he 2 2
      rw [← htv, cartanCocharMat_mat_apply] at h22
      simp only [cartanVec4_eval, ↓reduceIte, cartan_norm_primeUnit_zpow, neg_sub] at h22
      rw [← zpow_zero (p : ℝ)] at h22
      have hle22 := (zpow_le_zpow_iff_right₀ hp1).mp h22
      exact ⟨hvc, by dsimp only [v] at hvc hle22 ⊢; omega⟩
    · rintro ⟨hvc, hva⟩
      refine ⟨by rw [hsim, hvc], ?_⟩
      rw [hgeq]
      have hle := cartan_entry_norm_mul_compact hk1 hk2
        (zpow_nonneg (zero_le_one.trans hp1.le) _) (cartanCocharMat_entry_norm_le v.isDom)
      intro i j
      exact le_trans (hle i j) (by
        rw [← zpow_zero (p : ℝ)]
        exact zpow_le_zpow_right₀ hp1.le (by dsimp only [v]; omega))
  refine ⟨?_, ?_, ?_⟩
  · ext g
    rw [andrianovTpk_apply]; simp only [hchar_dom 0 g]; simp only [Nat.cast_zero]
    have hiff : ((cartanDomInvariant p g).val.c = 0 ∧ (cartanDomInvariant p g).val.a ≤ 0) ↔
        g ∈ cartanCompactSubgroup p := by
      have hdom := (cartanIsDominant_iff (cartanDomInvariant p g).val).mp
        (cartanDomInvariant p g).isDom
      let v0 : CartanDomCochar := ⟨0, (cartanIsDominant_iff 0).mpr ⟨by simp, by simp⟩⟩
      have hv0_iff : cartanDomInvariant p g = v0 ↔ g ∈ cartanCompactSubgroup p := by
        rw [(cartanDomInvariant_laws p g).2.1 v0]
        simp only [v0, (cartanCocharMat_hom p 0 0).1, mul_one]
        exact ⟨fun ⟨k1, hk1, k2, hk2, h⟩ ↦ h ▸ (cartanCompactSubgroup p).mul_mem hk1 hk2,
          fun hg ↦ ⟨g, hg, 1, (cartanCompactSubgroup p).one_mem, (mul_one g).symm⟩⟩
      rw [← hv0_iff]
      exact ⟨fun ⟨_, _⟩ ↦ CartanDomCochar.ext (by
          ext <;> simp only [v0, cartanCochar_zero_a, cartanCochar_zero_b, cartanCochar_zero_c] <;>
            omega),
        fun h ↦ by rw [h]; simp [v0]⟩
    by_cases hg : g ∈ cartanCompactSubgroup p
    · rw [(gsp4Hecke_algebra_apply 0 0 0 g).2.1 hg]; simp [hiff, hg]
    · rw [(gsp4Hecke_algebra_apply 0 0 0 g).2.2.1 hg]; simp [hiff, hg]
  · ext g
    rw [andrianovTpk_apply, (gsp4Hecke_generators_eq p).2.2.1, gsp4HeckeBasis_apply]
    simp only [hchar_dom 1 g]; simp only [Nat.cast_one]
    have hdom := (cartanIsDominant_iff (cartanDomInvariant p g).val).mp
      (cartanDomInvariant p g).isDom
    have hiff : ((cartanDomInvariant p g).val.c = 1 ∧ (cartanDomInvariant p g).val.a ≤ 1) ↔
        cartanDomInvariant p g =
          ⟨⟨1, 1, 1⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩ :=
      ⟨fun ⟨_, _⟩ ↦ CartanDomCochar.ext (by ext <;> dsimp only <;> omega),
        fun h ↦ by rw [h]; simp⟩
    simp [hiff]
  · ext g
    have hadd : ∀ f1 f2 : GSp4Hecke p, (f1 + f2).toFun g = f1.toFun g + f2.toFun g :=
      fun f1 f2 ↦ (gsp4Hecke_algebra_apply f1 f2 0 g).2.2.2.1
    rw [andrianovTpk_apply, hadd, hadd, (gsp4Hecke_generators_eq p).1,
      (gsp4Hecke_generators_eq p).2.2.2.1, (gsp4Hecke_generators_eq p).2.2.2.2,
      gsp4HeckeBasis_apply, gsp4HeckeBasis_apply, gsp4HeckeBasis_apply]
    simp only [hchar_dom 2 g]; simp only [Nat.cast_ofNat]
    have hdom := (cartanIsDominant_iff (cartanDomInvariant p g).val).mp
      (cartanDomInvariant p g).isDom
    let v0 : CartanDomCochar := ⟨⟨2, 2, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
    let v1 : CartanDomCochar := ⟨⟨2, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
    let v2 : CartanDomCochar := ⟨⟨1, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
    by_cases hc : (cartanDomInvariant p g).val.c = 2 ∧ (cartanDomInvariant p g).val.a ≤ 2
    · simp only [hc, and_self, ↓reduceIte]
      have hcases : cartanDomInvariant p g = v0 ∨ cartanDomInvariant p g = v1 ∨
          cartanDomInvariant p g = v2 := by
        have : ((cartanDomInvariant p g).val.a = 2 ∧ (cartanDomInvariant p g).val.b = 2) ∨
            ((cartanDomInvariant p g).val.a = 2 ∧ (cartanDomInvariant p g).val.b = 1) ∨
            ((cartanDomInvariant p g).val.a = 1 ∧ (cartanDomInvariant p g).val.b = 1) := by omega
        rcases this with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
        · exact Or.inl (CartanDomCochar.ext (by ext <;> dsimp only [v0] <;> omega))
        · exact Or.inr (Or.inl (CartanDomCochar.ext (by ext <;> dsimp only [v1] <;> omega)))
        · exact Or.inr (Or.inr (CartanDomCochar.ext (by ext <;> dsimp only [v2] <;> omega)))
      rcases hcases with h | h | h <;>
        (rw [h]; simp [v0, v1, v2, CartanDomCochar.ext_iff, CartanCochar.ext_iff])
    · simp only [hc, ↓reduceIte]
      have n0 : cartanDomInvariant p g ≠ v0 := fun h ↦ hc (by rw [h]; simp [v0])
      have n1 : cartanDomInvariant p g ≠ v1 := fun h ↦ hc (by rw [h]; simp [v1])
      have n2 : cartanDomInvariant p g ≠ v2 := fun h ↦ hc (by rw [h]; simp [v2])
      dsimp only [v0, v1, v2] at n0 n1 n2; simp [n0, n1, n2]

private lemma satakePadicRep_card_shift_le {p : ℕ} [Fact p.Prime] {K j : ℕ} (hjk : j ≤ K)
    (z : ℚ_[p]) (hz : ‖z‖ ≤ (p : ℝ) ^ K) :
    (∑ m : Fin (p ^ K), if ‖satakePadicRep p K m + z‖ ≤ (p : ℝ) ^ j then (1 : ℚ) else 0) =
      (p : ℚ) ^ j := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have h1le : (1 : ℝ) ≤ (p : ℝ) ^ j := one_le_pow₀ hp1.le
  have hMpos : 0 < p ^ K := pow_pos hp.pos K
  rcases ((satakePadicRep_existsUnique K).2.2 (-z) (by rwa [norm_neg])).exists with ⟨m0, hm0⟩
  have hz0 : ‖z + satakePadicRep p K m0‖ ≤ 1 := by
    rwa [show z + satakePadicRep p K m0 = -(-z - satakePadicRep p K m0) by ring, norm_neg]
  let σ : Fin (p ^ K) ≃ Fin (p ^ K) :=
    { toFun := fun m ↦ ⟨(m.val + m0.val) % p ^ K, Nat.mod_lt _ hMpos⟩
      invFun := fun m ↦ ⟨(m.val + (p ^ K - m0.val)) % p ^ K, Nat.mod_lt _ hMpos⟩
      left_inv := fun m ↦ Fin.ext (by
        have h1 : m.val < p ^ K := m.isLt; have h2 : m0.val < p ^ K := m0.isLt
        dsimp only; rw [Nat.mod_add_mod,
          show m.val + m0.val + (p ^ K - m0.val) = m.val + p ^ K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h1])
      right_inv := fun m ↦ Fin.ext (by
        have h1 : m.val < p ^ K := m.isLt; have h2 : m0.val < p ^ K := m0.isLt
        dsimp only; rw [Nat.mod_add_mod,
          show m.val + (p ^ K - m0.val) + m0.val = m.val + p ^ K by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt h1]) }
  have hshift : ∀ m : Fin (p ^ K),
      ‖satakePadicRep p K (σ m) + z‖ ≤ (p : ℝ) ^ j ↔
        ‖satakePadicRep p K m‖ ≤ (p : ℝ) ^ j := fun m ↦ by
    have hmod_le : ‖satakePadicRep p K (σ m) - satakePadicRep p K m0 -
        satakePadicRep p K m‖ ≤ 1 := by
      have hdvd : (p : ℤ) ^ K ∣
          (((σ m).val : ℤ) - (m0.val : ℤ) - (m.val : ℤ)) := by
        dsimp only [σ]
        have hdiv : (((m.val + m0.val) % p ^ K : ℕ) : ℤ) +
            (p : ℤ) ^ K * (((m.val + m0.val) / p ^ K : ℕ) : ℤ) = (m.val : ℤ) + (m0.val : ℤ) := by
          have h := Nat.mod_add_div (m.val + m0.val) (p ^ K)
          have h' : (((m.val + m0.val) % p ^ K + p ^ K * ((m.val + m0.val) / p ^ K) : ℕ) : ℤ) =
              ((m.val + m0.val : ℕ) : ℤ) := by exact_mod_cast h
          simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow] at h'; exact h'
        refine ⟨-(((m.val + m0.val) / p ^ K : ℕ) : ℤ), ?_⟩
        change (((m.val + m0.val) % p ^ K : ℕ) : ℤ) - (m0.val : ℤ) - (m.val : ℤ) = _
        linarith
      rcases hdvd with ⟨q, hq⟩
      have heq : satakePadicRep p K (σ m) - satakePadicRep p K m0 - satakePadicRep p K m =
          (q : ℚ_[p]) := by
        simp only [satakePadicRep_eq]
        have h1 : ((σ m).val : ℚ_[p]) - (m0.val : ℚ_[p]) - (m.val : ℚ_[p]) =
            (q : ℚ_[p]) * (p : ℚ_[p]) ^ K := by
          have : (((σ m).val : ℤ) - (m0.val : ℤ) - (m.val : ℤ) : ℤ) = (p : ℤ) ^ K * q := hq
          have hc := congrArg (Int.cast (R := ℚ_[p])) this
          push_cast at hc; rw [hc]; ring
        have hcancel : (p : ℚ_[p]) ^ K *
            ((cartanPrimeUnit p ^ (-(K : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) = 1 := by
          rw [← cartanPrimeUnit_val p, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val,
            Units.val_pow_eq_pow_val, mul_inv_cancel₀ (pow_ne_zero K (cartanPrimeUnit p).ne_zero)]
        calc ((σ m).val : ℚ_[p]) * ((cartanPrimeUnit p ^ (-(K : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) -
              (m0.val : ℚ_[p]) * ((cartanPrimeUnit p ^ (-(K : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) -
              (m.val : ℚ_[p]) * ((cartanPrimeUnit p ^ (-(K : ℤ)) : ℚ_[p]ˣ) : ℚ_[p])
            = (((σ m).val : ℚ_[p]) - (m0.val : ℚ_[p]) - (m.val : ℚ_[p])) *
              ((cartanPrimeUnit p ^ (-(K : ℤ)) : ℚ_[p]ˣ) : ℚ_[p]) := by ring
          _ = (q : ℚ_[p]) * ((p : ℚ_[p]) ^ K *
              ((cartanPrimeUnit p ^ (-(K : ℤ)) : ℚ_[p]ˣ) : ℚ_[p])) := by rw [h1]; ring
          _ = (q : ℚ_[p]) := by rw [hcancel, mul_one]
      rw [heq]; exact Padic.norm_int_le_one q
    have herr : ‖(satakePadicRep p K (σ m) + z) - satakePadicRep p K m‖ ≤ 1 := by
      rw [show (satakePadicRep p K (σ m) + z) - satakePadicRep p K m =
        (satakePadicRep p K (σ m) - satakePadicRep p K m0 - satakePadicRep p K m) +
        (z + satakePadicRep p K m0) by ring]
      exact (Padic.nonarchimedean _ _).trans (max_le hmod_le hz0)
    constructor
    · intro h
      rw [show satakePadicRep p K m = (satakePadicRep p K (σ m) + z) +
        -((satakePadicRep p K (σ m) + z) - satakePadicRep p K m) by ring]
      exact (Padic.nonarchimedean _ _).trans (max_le h (by rw [norm_neg]; exact herr.trans h1le))
    · intro h
      rw [show satakePadicRep p K (σ m) + z = satakePadicRep p K m +
        ((satakePadicRep p K (σ m) + z) - satakePadicRep p K m) by ring]
      exact (Padic.nonarchimedean _ _).trans (max_le h (herr.trans h1le))
  rw [← Equiv.sum_comp σ]
  simp_rw [hshift]
  rw [← Finset.sum_filter, Finset.sum_const, satakePadicRep_card_le hjk, nsmul_eq_mul, mul_one,
    Nat.cast_pow]

/-- Exact Satake coefficient formula for $T(p^k)$ on every cocharacter $w \in X_*(T)$:
$[\mathcal{S}(T(p^k))](a, b, c) = 1 + \min(a, b, k - a, k - b)(1 - p^{-1})$ when $c = k$ and
$0 \le a, b \le k$, and $0$ otherwise. -/
theorem satakeCoeff_andrianovTpk {p : ℕ} [Fact p.Prime] (k : ℕ) (w : CartanCochar) :
    satakeCoeff p (andrianovTpk p k) w =
      if w.c = (k : ℤ) ∧ 0 ≤ w.a ∧ w.a ≤ (k : ℤ) ∧ 0 ≤ w.b ∧ w.b ≤ (k : ℤ) then
        1 + ((min (min w.a w.b) (min ((k : ℤ) - w.a) ((k : ℤ) - w.b)) : ℤ) : ℚ) *
          (1 - (p : ℚ)⁻¹)
      else 0 := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hdom_case : ∀ v : CartanDomCochar,
      satakeCoeff p (andrianovTpk p k) v.val =
        if v.val.c = (k : ℤ) ∧ 0 ≤ v.val.a ∧ v.val.a ≤ (k : ℤ) ∧ 0 ≤ v.val.b ∧
            v.val.b ≤ (k : ℤ) then
          1 + ((min (min v.val.a v.val.b)
            (min ((k : ℤ) - v.val.a) ((k : ℤ) - v.val.b)) : ℤ) : ℚ) * (1 - (p : ℚ)⁻¹)
        else 0 := by
    intro v
    have hvdom := (cartanIsDominant_iff v.val).mp v.isDom
    by_cases hbox : v.val.c = (k : ℤ) ∧ 0 ≤ v.val.a ∧ v.val.a ≤ (k : ℤ) ∧ 0 ≤ v.val.b ∧
        v.val.b ≤ (k : ℤ)
    · simp only [hbox, and_self, ↓reduceIte]
      have hmin_eq : min (min v.val.a v.val.b) (min ((k : ℤ) - v.val.a) ((k : ℤ) - v.val.b)) =
          (k : ℤ) - v.val.a := by omega
      rw [hmin_eq]
      let aN : ℕ := v.val.a.toNat; let bN : ℕ := v.val.b.toNat
      have haN : (aN : ℤ) = v.val.a := Int.toNat_of_nonneg hbox.2.1
      have hbN : (bN : ℤ) = v.val.b := Int.toNat_of_nonneg hbox.2.2.2.1
      have hdom_N : bN ≤ aN ∧ k ≤ 2 * bN ∧ aN ≤ k := by omega
      have hint_iff : ∀ (x s1 s2 s3 : ℚ_[p]),
          (‖((cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).sim : ℚ_[p])‖ =
              (p : ℝ) ^ (-(k : ℤ)) ∧
            ∀ i j : Fin 4, ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat i j‖ ≤ 1) ↔
          ‖x‖ ≤ (p : ℝ) ^ (k - bN) ∧ ‖s1 + x * s2‖ ≤ (p : ℝ) ^ aN ∧
          ‖s2‖ ≤ (p : ℝ) ^ bN ∧ ‖s3‖ ≤ (p : ℝ) ^ bN ∧ ‖x * s3‖ ≤ (p : ℝ) ^ aN := by
        intro x s1 s2 s3
        have hpe : ∀ (e : ℕ) (z : ℚ_[p]),
            (p : ℝ) ^ (-(e : ℤ)) * ‖z‖ ≤ 1 ↔ ‖z‖ ≤ (p : ℝ) ^ e := fun e z ↦ by
          have hp_pos : (0 : ℝ) < (p : ℝ) ^ e := pow_pos (zero_lt_one.trans hp1) e
          rw [zpow_neg, zpow_natCast]
          constructor
          · intro h
            have h1 := mul_le_mul_of_nonneg_left h hp_pos.le
            rwa [← mul_assoc, mul_inv_cancel₀ hp_pos.ne', one_mul, mul_one] at h1
          · intro h
            have h1 := mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hp_pos.le)
            rwa [inv_mul_cancel₀ hp_pos.ne'] at h1
        have hsim_eq : ‖((cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).sim : ℚ_[p])‖ =
            (p : ℝ) ^ (-(k : ℤ)) := by
          rw [cartanGSp4_mul_sim, cartanCocharMat_sim, cartanUnipMat_sim, mul_one,
            cartan_norm_primeUnit_zpow, hbox.1]
        have hdiag_le : ∀ e : ℤ, 0 ≤ e → (p : ℝ) ^ (-e) ≤ 1 := fun e he ↦ by
          rw [← zpow_zero (p : ℝ)]; exact zpow_le_zpow_right₀ hp1.le (by omega)
        have hmat_iff : (∀ i j : Fin 4,
              ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat i j‖ ≤ 1) ↔
            ‖x‖ ≤ (p : ℝ) ^ aN ∧ ‖x‖ ≤ (p : ℝ) ^ (k - bN) ∧ ‖s1 + x * s2‖ ≤ (p : ℝ) ^ aN ∧
            ‖s2 + x * s3‖ ≤ (p : ℝ) ^ aN ∧ ‖s2‖ ≤ (p : ℝ) ^ bN ∧ ‖s3‖ ≤ (p : ℝ) ^ bN := by
          have h01 : ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat 0 1‖ ≤ 1 ↔
              ‖x‖ ≤ (p : ℝ) ^ aN := by
            simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
              cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
              ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, norm_mul,
              cartan_norm_primeUnit_zpow, ← haN]
            exact hpe aN x
          have h32 : ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat 3 2‖ ≤ 1 ↔
              ‖x‖ ≤ (p : ℝ) ^ (k - bN) := by
            simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
              cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
              ↓reduceIte, Fin.reduceEq, zero_mul, add_zero, zero_add, mul_neg, norm_neg,
              norm_mul, cartan_norm_primeUnit_zpow]
            rw [show v.val.c - v.val.b = ((k - bN : ℕ) : ℤ) by omega]; exact hpe (k - bN) x
          have h02 : ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat 0 2‖ ≤ 1 ↔
              ‖s1 + x * s2‖ ≤ (p : ℝ) ^ aN := by
            simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
              cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
              ↓reduceIte, Fin.reduceEq, zero_mul, add_zero, norm_mul,
              cartan_norm_primeUnit_zpow, ← haN]
            exact hpe aN (s1 + x * s2)
          have h03 : ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat 0 3‖ ≤ 1 ↔
              ‖s2 + x * s3‖ ≤ (p : ℝ) ^ aN := by
            simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
              cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
              ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, norm_mul,
              cartan_norm_primeUnit_zpow, ← haN]
            exact hpe aN (s2 + x * s3)
          have h12 : ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat 1 2‖ ≤ 1 ↔
              ‖s2‖ ≤ (p : ℝ) ^ bN := by
            simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
              cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
              ↓reduceIte, Fin.reduceEq, zero_mul, add_zero, zero_add, norm_mul,
              cartan_norm_primeUnit_zpow, ← hbN]
            exact hpe bN s2
          have h13 : ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat 1 3‖ ≤ 1 ↔
              ‖s3‖ ≤ (p : ℝ) ^ bN := by
            simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
              cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
              ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, add_zero, zero_add, norm_mul,
              cartan_norm_primeUnit_zpow, ← hbN]
            exact hpe bN s3
          constructor
          · intro h; exact ⟨h01.mp (h 0 1), h32.mp (h 3 2), h02.mp (h 0 2), h03.mp (h 0 3),
              h12.mp (h 1 2), h13.mp (h 1 3)⟩
          · rintro ⟨c1, c2, c3, c4, c5, c6⟩ i j
            fin_cases i <;> fin_cases j
            · change ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat 0 0‖ ≤ 1
              simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
                cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
                ↓reduceIte, Fin.reduceEq, mul_zero, mul_one, add_zero, cartan_norm_primeUnit_zpow]
              exact hdiag_le v.val.a hbox.2.1
            · exact h01.mpr c1
            · exact h02.mpr c3
            · exact h03.mpr c4
            · simp [cartanGSp4_mul_mat, Matrix.mul_apply, cartanCocharMat_mat_apply,
                cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval]
            · change ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat 1 1‖ ≤ 1
              simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
                cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
                ↓reduceIte, Fin.reduceEq, mul_zero, zero_mul, mul_one, add_zero, zero_add,
                cartan_norm_primeUnit_zpow]
              exact hdiag_le v.val.b hbox.2.2.2.1
            · exact h12.mpr c5
            · exact h13.mpr c6
            · simp [cartanGSp4_mul_mat, Matrix.mul_apply, cartanCocharMat_mat_apply,
                cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval]
            · simp [cartanGSp4_mul_mat, Matrix.mul_apply, cartanCocharMat_mat_apply,
                cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval]
            · change ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat 2 2‖ ≤ 1
              simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
                cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
                ↓reduceIte, Fin.reduceEq, zero_mul, mul_one, add_zero, zero_add,
                cartan_norm_primeUnit_zpow]
              exact hdiag_le (v.val.c - v.val.a) (by omega)
            · simp [cartanGSp4_mul_mat, Matrix.mul_apply, cartanCocharMat_mat_apply,
                cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval]
            · simp [cartanGSp4_mul_mat, Matrix.mul_apply, cartanCocharMat_mat_apply,
                cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval]
            · simp [cartanGSp4_mul_mat, Matrix.mul_apply, cartanCocharMat_mat_apply,
                cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval]
            · exact h32.mpr c2
            · change ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat 3 3‖ ≤ 1
              simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
                cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
                ↓reduceIte, Fin.reduceEq, zero_mul, mul_one, zero_add, cartan_norm_primeUnit_zpow]
              exact hdiag_le (v.val.c - v.val.b) (by omega)
        rw [hmat_iff]
        have hba : (p : ℝ) ^ bN ≤ (p : ℝ) ^ aN := pow_le_pow_right₀ hp1.le hdom_N.1
        have hka : (p : ℝ) ^ (k - bN) ≤ (p : ℝ) ^ aN := pow_le_pow_right₀ hp1.le (by omega)
        constructor
        · rintro ⟨_, _, c2, c3, c4, c5, c6⟩
          refine ⟨c2, c3, c5, c6, ?_⟩
          rw [show x * s3 = (s2 + x * s3) + -s2 by ring]
          exact (Padic.nonarchimedean _ _).trans (max_le c4 (by rw [norm_neg]; exact c5.trans hba))
        · rintro ⟨c2, c3, c5, c6, c7⟩
          refine ⟨hsim_eq, c2.trans hka, c2, c3, ?_, c5, c6⟩
          exact (Padic.nonarchimedean _ _).trans (max_le (c5.trans hba) c7)
      have hB : ∀ (x s1 s2 s3 : ℚ_[p]),
          (andrianovTpk p k).toFun (cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3) ≠ 0 →
            ‖x‖ ≤ (p : ℝ) ^ k ∧ ‖s1‖ ≤ (p : ℝ) ^ (2 * k) ∧
            ‖s2‖ ≤ (p : ℝ) ^ k ∧ ‖s3‖ ≤ (p : ℝ) ^ k := by
        intro x s1 s2 s3 hne
        rw [andrianovTpk_apply] at hne
        have hc : ‖x‖ ≤ (p : ℝ) ^ (k - bN) ∧ ‖s1 + x * s2‖ ≤ (p : ℝ) ^ aN ∧
            ‖s2‖ ≤ (p : ℝ) ^ bN ∧ ‖s3‖ ≤ (p : ℝ) ^ bN ∧ ‖x * s3‖ ≤ (p : ℝ) ^ aN :=
          (hint_iff x s1 s2 s3).mp (by
            by_cases h : ‖((cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).sim : ℚ_[p])‖ =
                (p : ℝ) ^ (-(k : ℤ)) ∧
              ∀ i j : Fin 4, ‖(cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3).mat i j‖ ≤ 1
            · exact h
            · exfalso; exact hne (by simp only [h, ↓reduceIte]))
        have hx : ‖x‖ ≤ (p : ℝ) ^ k := hc.1.trans (pow_le_pow_right₀ hp1.le (by omega))
        have hs2 : ‖s2‖ ≤ (p : ℝ) ^ k := hc.2.2.1.trans (pow_le_pow_right₀ hp1.le (by omega))
        have hs3 : ‖s3‖ ≤ (p : ℝ) ^ k := hc.2.2.2.1.trans (pow_le_pow_right₀ hp1.le (by omega))
        have hs1 : ‖s1‖ ≤ (p : ℝ) ^ (2 * k) := by
          rw [show s1 = (s1 + x * s2) + -(x * s2) by ring]
          refine (Padic.nonarchimedean _ _).trans (max_le
            (hc.2.1.trans (pow_le_pow_right₀ hp1.le (by omega))) ?_)
          rw [norm_neg, norm_mul, show (p : ℝ) ^ (2 * k) = (p : ℝ) ^ k * (p : ℝ) ^ k by ring]
          exact mul_le_mul hx hs2 (norm_nonneg _) (pow_nonneg (zero_le_one.trans hp1.le) _)
        exact ⟨hx, hs1, hs2, hs3⟩
      rw [satake_coeff_eq_box_sum (andrianovTpk p k) v.val hB]
      simp_rw [andrianovTpk_apply, hint_iff]
      have hsum_s1s2 : ∀ (x : Fin (p ^ k)),
          (∑ s1 : Fin (p ^ (2 * k)), ∑ s2 : Fin (p ^ k), ∑ s3 : Fin (p ^ k),
            if ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) ∧
               ‖satakePadicRep p (2 * k) s1 + satakePadicRep p k x * satakePadicRep p k s2‖ ≤
                 (p : ℝ) ^ aN ∧
               ‖satakePadicRep p k s2‖ ≤ (p : ℝ) ^ bN ∧
               ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN ∧
               ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN
            then (1 : ℚ) else 0) =
          (p : ℚ) ^ aN * (p : ℚ) ^ bN *
            ∑ s3 : Fin (p ^ k),
              if ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) ∧
                 ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN ∧
                 ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN
              then (1 : ℚ) else 0 := by
        intro x
        rw [Finset.sum_comm]
        have hstep1 : ∀ s2 : Fin (p ^ k),
            (∑ s1 : Fin (p ^ (2 * k)), ∑ s3 : Fin (p ^ k),
              if ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) ∧
                 ‖satakePadicRep p (2 * k) s1 + satakePadicRep p k x * satakePadicRep p k s2‖ ≤
                   (p : ℝ) ^ aN ∧
                 ‖satakePadicRep p k s2‖ ≤ (p : ℝ) ^ bN ∧
                 ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN ∧
                 ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN
              then (1 : ℚ) else 0) =
            (if ‖satakePadicRep p k s2‖ ≤ (p : ℝ) ^ bN then (p : ℚ) ^ aN else 0) *
            (∑ s3 : Fin (p ^ k),
              if ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) ∧
                 ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN ∧
                 ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN
              then (1 : ℚ) else 0) := by
          intro s2
          by_cases hs2 : ‖satakePadicRep p k s2‖ ≤ (p : ℝ) ^ bN
          · simp only [hs2, ↓reduceIte, true_and]
            have hz_le : ‖satakePadicRep p k x * satakePadicRep p k s2‖ ≤ (p : ℝ) ^ (2 * k) := by
              rw [norm_mul, show (p : ℝ) ^ (2 * k) = (p : ℝ) ^ k * (p : ℝ) ^ k by ring]
              exact mul_le_mul ((satakePadicRep_existsUnique k).1 x)
                ((satakePadicRep_existsUnique k).1 s2) (norm_nonneg _)
                (pow_nonneg (zero_le_one.trans hp1.le) _)
            have hfac : ∀ (s1 : Fin (p ^ (2 * k))) (s3 : Fin (p ^ k)),
                (if ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) ∧
                    ‖satakePadicRep p (2 * k) s1 +
                      satakePadicRep p k x * satakePadicRep p k s2‖ ≤ (p : ℝ) ^ aN ∧
                    ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN ∧
                    ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN
                  then (1 : ℚ) else 0) =
                (if ‖satakePadicRep p (2 * k) s1 +
                    satakePadicRep p k x * satakePadicRep p k s2‖ ≤ (p : ℝ) ^ aN
                  then (1 : ℚ) else 0) *
                (if ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) ∧
                    ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN ∧
                    ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN
                  then (1 : ℚ) else 0) := fun s1 s3 ↦ by
              by_cases h1 : ‖satakePadicRep p (2 * k) s1 +
                satakePadicRep p k x * satakePadicRep p k s2‖ ≤ (p : ℝ) ^ aN <;>
                by_cases h2 : ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) ∧
                  ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN ∧
                  ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN <;>
                simp [h1, h2]
            simp_rw [hfac, ← Finset.mul_sum, ← Finset.sum_mul]
            rw [satakePadicRep_card_shift_le (K := 2 * k) (j := aN) (by omega) _ hz_le]
          · simp [hs2]
        simp_rw [hstep1, ← Finset.sum_mul]
        have hs2_cnt : (∑ s2 : Fin (p ^ k),
            if ‖satakePadicRep p k s2‖ ≤ (p : ℝ) ^ bN then (p : ℚ) ^ aN else 0) =
            (p : ℚ) ^ aN * (p : ℚ) ^ bN := by
          have : ∀ s2 : Fin (p ^ k),
              (if ‖satakePadicRep p k s2‖ ≤ (p : ℝ) ^ bN then (p : ℚ) ^ aN else 0) =
              (p : ℚ) ^ aN * (if ‖satakePadicRep p k s2‖ ≤ (p : ℝ) ^ bN then 1 else 0) :=
            fun s2 ↦ by by_cases h : ‖satakePadicRep p k s2‖ ≤ (p : ℝ) ^ bN <;> simp [h]
          simp_rw [this, ← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const]
          rw [satakePadicRep_card_le (k := k) (j := bN) (by omega), nsmul_eq_mul, mul_one,
            Nat.cast_pow]
        rw [hs2_cnt]
      simp_rw [hsum_s1s2, ← Finset.mul_sum]
      have hxs3_sum : (∑ x : Fin (p ^ k), ∑ s3 : Fin (p ^ k),
          if ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) ∧
             ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN ∧
             ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN
          then (1 : ℚ) else 0) =
          (p : ℚ) ^ aN + ((k - aN : ℕ) : ℚ) * ((p : ℚ) - 1) * (p : ℚ) ^ (aN - 1) := by
        let f : Fin (p ^ k) → ℚ := fun x ↦ ∑ s3 : Fin (p ^ k),
          if ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) ∧
             ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN ∧
             ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN
          then (1 : ℚ) else 0
        have hball : ∀ x : Fin (p ^ k), ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (aN - bN) →
            f x = (p : ℚ) ^ bN := fun x hx ↦ by
          dsimp only [f]
          have hkx : ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) :=
            hx.trans (pow_le_pow_right₀ hp1.le (by omega))
          have hterm : ∀ s3 : Fin (p ^ k),
              (if ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) ∧
                  ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN ∧
                  ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN
                then (1 : ℚ) else 0) =
              if ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN then 1 else 0 := fun s3 ↦ by
            by_cases hs3 : ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN
            · have hmul : ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN := by
                rw [norm_mul, show (p : ℝ) ^ aN = (p : ℝ) ^ (aN - bN) * (p : ℝ) ^ bN by
                  rw [← pow_add, Nat.sub_add_cancel hdom_N.1]]
                exact mul_le_mul hx hs3 (norm_nonneg _) (pow_nonneg (zero_le_one.trans hp1.le) _)
              simp only [hkx, hs3, hmul, and_self, ↓reduceIte]
            · simp [hs3]
          simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const]
          rw [satakePadicRep_card_le (k := k) (j := bN) (by omega), nsmul_eq_mul, mul_one,
            Nat.cast_pow]
        have hshell : ∀ j ∈ Finset.Icc 1 (k - aN), ∀ x : Fin (p ^ k),
            ‖satakePadicRep p k x‖ = (p : ℝ) ^ (aN - bN + j) →
            f x = (p : ℚ) ^ (bN - j) := fun j hj x hx ↦ by
          have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
          have hjk : j ≤ k - aN := (Finset.mem_Icc.mp hj).2
          dsimp only [f]
          have hkx : (p : ℝ) ^ (aN - bN + j) ≤ (p : ℝ) ^ (k - bN) :=
            pow_le_pow_right₀ hp1.le (by omega)
          have hterm : ∀ s3 : Fin (p ^ k),
              (if ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) ∧
                  ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN ∧
                  ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN
                then (1 : ℚ) else 0) =
              if ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ (bN - j) then 1 else 0 := fun s3 ↦ by
            have hiff : (‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) ∧
                ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ bN ∧
                ‖satakePadicRep p k x * satakePadicRep p k s3‖ ≤ (p : ℝ) ^ aN) ↔
                ‖satakePadicRep p k s3‖ ≤ (p : ℝ) ^ (bN - j) := by
              rw [norm_mul, hx]
              have hp_pos : (0 : ℝ) < (p : ℝ) ^ (aN - bN + j) :=
                pow_pos (zero_lt_one.trans hp1) _
              have hpa : (p : ℝ) ^ aN = (p : ℝ) ^ (aN - bN + j) * (p : ℝ) ^ (bN - j) := by
                rw [← pow_add]; congr 1; omega
              constructor
              · rintro ⟨_, _, hm⟩
                rw [hpa] at hm; exact le_of_mul_le_mul_left hm hp_pos
              · intro hs3
                refine ⟨hkx, hs3.trans (pow_le_pow_right₀ hp1.le (by omega)), ?_⟩
                rw [hpa]; exact mul_le_mul_of_nonneg_left hs3 hp_pos.le
            simp only [hiff]
          simp_rw [hterm, ← Finset.sum_filter, Finset.sum_const]
          rw [satakePadicRep_card_le (k := k) (j := bN - j) (by omega), nsmul_eq_mul, mul_one,
            Nat.cast_pow]
        let S0 : Finset (Fin (p ^ k)) :=
          Finset.univ.filter fun x ↦ ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (aN - bN)
        let Sj : ℕ → Finset (Fin (p ^ k)) := fun j ↦
          Finset.univ.filter fun x ↦ ‖satakePadicRep p k x‖ = (p : ℝ) ^ (aN - bN + j)
        have hpart : (∑ x : Fin (p ^ k), f x) =
            (∑ x ∈ S0, f x) + ∑ j ∈ Finset.Icc 1 (k - aN), ∑ x ∈ Sj j, f x := by
          have hdisj : Set.PairwiseDisjoint (Finset.Icc 1 (k - aN) : Set ℕ) Sj := by
            intro j1 _ j2 _ hne
            change Disjoint (Sj j1) (Sj j2)
            rw [Finset.disjoint_left]
            intro x hx1 hx2
            have e1 := (Finset.mem_filter.mp hx1).2
            have e2 := (Finset.mem_filter.mp hx2).2
            rw [e1] at e2
            have := (pow_right_strictMono₀ hp1).injective e2; omega
          have hdisj0 : Disjoint S0 ((Finset.Icc 1 (k - aN)).biUnion Sj) := by
            rw [Finset.disjoint_left]
            intro x hx0 hxU
            rcases Finset.mem_biUnion.mp hxU with ⟨j, hj, hxj⟩
            have hle := (Finset.mem_filter.mp hx0).2
            have heq := (Finset.mem_filter.mp hxj).2
            rw [heq] at hle
            have hj1 := (Finset.mem_Icc.mp hj).1
            have := (pow_le_pow_iff_right₀ hp1).mp hle; omega
          have hU : (∑ x ∈ S0, f x) + ∑ j ∈ Finset.Icc 1 (k - aN), ∑ x ∈ Sj j, f x =
              ∑ x ∈ S0 ∪ (Finset.Icc 1 (k - aN)).biUnion Sj, f x := by
            rw [Finset.sum_union hdisj0, Finset.sum_biUnion hdisj]
          rw [hU]
          refine (Finset.sum_subset (Finset.subset_univ _) fun x _ hnot ↦ ?_).symm
          have hgt : ¬‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (k - bN) := by
            intro hle
            by_cases hle0 : ‖satakePadicRep p k x‖ ≤ (p : ℝ) ^ (aN - bN)
            · exact hnot (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle0⟩))
            · push Not at hle0
              have hnz : satakePadicRep p k x ≠ 0 := norm_ne_zero_iff.mp (by
                have : (0 : ℝ) < (p : ℝ) ^ (aN - bN) := pow_pos (zero_lt_one.trans hp1) _
                linarith)
              rw [Padic.norm_eq_zpow_neg_valuation hnz] at hle hle0
              rw [← zpow_natCast] at hle hle0
              have h1 := (zpow_lt_zpow_iff_right₀ hp1).mp hle0
              have h2 := (zpow_le_zpow_iff_right₀ hp1).mp hle
              let j : ℕ := (-(satakePadicRep p k x).valuation - (aN - bN : ℕ)).toNat
              have hj_in : j ∈ Finset.Icc 1 (k - aN) := Finset.mem_Icc.mpr (by omega)
              have hx_in : x ∈ Sj j := Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                rw [Padic.norm_eq_zpow_neg_valuation hnz, ← zpow_natCast]; congr 1; omega⟩
              exact hnot (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨j, hj_in, hx_in⟩))
          dsimp only [f]; refine Finset.sum_eq_zero fun s3 _ ↦ ?_; simp [hgt]
        change (∑ x : Fin (p ^ k), f x) = _
        rw [hpart]
        have hS0 : (∑ x ∈ S0, f x) = (p : ℚ) ^ aN := by
          rw [Finset.sum_congr rfl fun x hx ↦ hball x (Finset.mem_filter.mp hx).2,
            Finset.sum_const, satakePadicRep_card_le (k := k) (j := aN - bN) (by omega),
            nsmul_eq_mul, Nat.cast_pow, ← pow_add, Nat.sub_add_cancel hdom_N.1]
        have hSj : ∀ j ∈ Finset.Icc 1 (k - aN),
            (∑ x ∈ Sj j, f x) = ((p : ℚ) - 1) * (p : ℚ) ^ (aN - 1) := fun j hj ↦ by
          have hj1 := (Finset.mem_Icc.mp hj).1; have hjk := (Finset.mem_Icc.mp hj).2
          rw [Finset.sum_congr rfl fun x hx ↦ hshell j hj x (Finset.mem_filter.mp hx).2,
            Finset.sum_const,
            satakePadicRep_card_eq (k := k) (j := aN - bN + j) (by omega) (by omega), nsmul_eq_mul]
          have ha_pos : 1 ≤ aN := by omega
          have hp_ge : 1 ≤ p := hp.one_lt.le
          rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp_ge, Nat.cast_one]
          rw [mul_right_comm, ← pow_add, show aN - bN + j - 1 + (bN - j) = aN - 1 by omega]; ring
        rw [hS0, Finset.sum_congr rfl hSj, Finset.sum_const, Nat.card_Icc,
          Nat.add_sub_cancel, nsmul_eq_mul]; ring
      rw [hxs3_sum]
      have hpow_eq : (p : ℚ) ^ (-(2 * v.val.a + v.val.b)) * ((p : ℚ) ^ aN * (p : ℚ) ^ bN) =
          ((p : ℚ) ^ aN)⁻¹ := by
        rw [← haN, ← hbN, ← zpow_natCast (p : ℚ) aN, ← zpow_natCast (p : ℚ) bN,
          ← zpow_add₀ hp0, ← zpow_add₀ hp0, ← zpow_neg]
        congr 1; omega
      rw [← mul_assoc, hpow_eq]
      by_cases hka : k = aN
      · rw [← haN, hka]; simp [hp0]
      · have ha_pos : 1 ≤ aN := by omega
        have hpa : (p : ℚ) ^ aN = (p : ℚ) * (p : ℚ) ^ (aN - 1) := by
          rw [← pow_succ', Nat.sub_add_cancel ha_pos]
        rw [show ((k - aN : ℕ) : ℚ) = (((k : ℤ) - v.val.a : ℤ) : ℚ) by
          rw [← haN]; push_cast [Nat.cast_sub hdom_N.2.2]; ring]
        field_simp [hp0, pow_ne_zero aN hp0, pow_ne_zero (aN - 1) hp0]; rw [hpa]; ring
    · simp only [hbox, ↓reduceIte]
      rw [satakeCoeff_eq]
      have hzero : ∀ q : GSp4LeftCoset p,
          (if cartanIwasawaCochar p q = v.val then gsp4HeckeCoset (andrianovTpk p k) q else 0) =
          0 := fun q ↦ by
        induction q using Quotient.inductionOn' with
        | h g =>
          by_cases hq : cartanIwasawaCochar p (g : GSp4LeftCoset p) = v.val
          · simp only [hq, ↓reduceIte, (gsp4HeckeCoset_spec _ g).1, andrianovTpk_apply]
            have hnot : ¬(‖(g.sim : ℚ_[p])‖ = (p : ℝ) ^ (-(k : ℤ)) ∧
                ∀ i j : Fin 4, ‖g.mat i j‖ ≤ 1) := by
              rintro ⟨hsim, hentry⟩
              rw [(cartanIwasawaCochar_laws p 0 0 0 0 0 g).1] at hq
              rcases (cartanIwasawaCocharG_spec p g).1 with ⟨x, s1, s2, s3, kg, hkg, hgeq⟩
              rw [hq] at hgeq
              have hkg' := (cartanCompactSubgroup_mem_iff kg).mp hkg
              have hvc : v.val.c = (k : ℤ) := by
                rw [hgeq] at hsim
                simp only [cartanGSp4_mul_sim, cartanCocharMat_sim, cartanUnipMat_sim,
                  Units.val_mul, norm_mul, hkg'.1, mul_one, cartan_norm_primeUnit_zpow] at hsim
                have := (zpow_right_strictMono₀ hp1).injective hsim; omega
              have htu_entry := cartan_entry_norm_mul_compact (cartanCompactSubgroup p).one_mem
                ((cartanCompactSubgroup p).inv_mem hkg) zero_le_one hentry
              have htu_eq : cartanCocharMat p v.val * cartanUnipMat x s1 s2 s3 =
                  1 * g * kg⁻¹ := by rw [hgeq]; group
              have h22 := htu_entry 2 2
              rw [← htu_eq] at h22
              simp only [cartanGSp4_mul_mat, Matrix.mul_apply, Fin.sum_univ_four,
                cartanCocharMat_mat_apply, cartanUnipMat_mat, cartanMat4_apply, cartanVec4_eval,
                ↓reduceIte, Fin.reduceEq, zero_mul, mul_one, add_zero, zero_add,
                cartan_norm_primeUnit_zpow, neg_sub] at h22
              rw [← zpow_zero (p : ℝ)] at h22
              have := (zpow_le_zpow_iff_right₀ hp1).mp h22
              exact hbox ⟨hvc, by omega, by omega, by omega, by omega⟩
            simp only [hnot, ↓reduceIte]
          · simp [hq]
      simp [hzero]
  rcases (cartan_existsUnique_dominant_conjugate w).exists with ⟨v, hvdom, σ, hσ⟩
  let vd : CartanDomCochar := ⟨v, hvdom⟩
  have hinv_sat : satakeCoeff p (andrianovTpk p k) w = satakeCoeff p (andrianovTpk p k) vd.val := by
    have hinv := (satakeInvariantSubalgebra_mem_iff ℚ _).mp
      (satakeTransform_weyl_invariant p (andrianovTpk p k)) σ
    have hc := congrArg (fun P : SatakeLaurent ℚ ↦ P.coeff v) hinv
    rw [(satakeWeylAct_single_coeff ℚ σ v 0 _).2.2,
      show σ⁻¹ • v = w by rw [← hσ, inv_smul_smul], satakeTransform_coeff,
      satakeTransform_coeff] at hc
    exact hc
  have hrhs_inv : ∀ (τ : CartanWeyl) (u : CartanCochar),
      ((τ • u).c = (k : ℤ) ∧ 0 ≤ (τ • u).a ∧ (τ • u).a ≤ (k : ℤ) ∧
        0 ≤ (τ • u).b ∧ (τ • u).b ≤ (k : ℤ) ↔
        u.c = (k : ℤ) ∧ 0 ≤ u.a ∧ u.a ≤ (k : ℤ) ∧ 0 ≤ u.b ∧ u.b ≤ (k : ℤ)) ∧
      (u.c = (k : ℤ) →
        min (min (τ • u).a (τ • u).b) (min ((k : ℤ) - (τ • u).a) ((k : ℤ) - (τ • u).b)) =
        min (min u.a u.b) (min ((k : ℤ) - u.a) ((k : ℤ) - u.b))) := fun τ u ↦ by
    have hsm := cartanWeyl_smul_eval u
    refine ⟨⟨fun h ↦ ?_, fun h ↦ ?_⟩, fun h ↦ ?_⟩ <;>
      cases τ <;>
      simp only [hsm.1, hsm.2.1, hsm.2.2.1, hsm.2.2.2.1, hsm.2.2.2.2.1, hsm.2.2.2.2.2.1,
        hsm.2.2.2.2.2.2.1, hsm.2.2.2.2.2.2.2] at h ⊢ <;>
      omega
  rw [hinv_sat, hdom_case vd]
  have h1 := (hrhs_inv σ w).1; have h2 := (hrhs_inv σ w).2
  have hvd : vd.val = σ • w := hσ.symm
  by_cases hcond : w.c = (k : ℤ) ∧ 0 ≤ w.a ∧ w.a ≤ (k : ℤ) ∧ 0 ≤ w.b ∧ w.b ≤ (k : ℤ)
  · have hcond' : vd.val.c = (k : ℤ) ∧ 0 ≤ vd.val.a ∧ vd.val.a ≤ (k : ℤ) ∧
        0 ≤ vd.val.b ∧ vd.val.b ≤ (k : ℤ) := by rw [hvd]; exact h1.mpr hcond
    simp only [hcond', hcond, and_self, ↓reduceIte]
    rw [hvd, h2 hcond.1]
  · have hcond' : ¬(vd.val.c = (k : ℤ) ∧ 0 ≤ vd.val.a ∧ vd.val.a ≤ (k : ℤ) ∧
        0 ≤ vd.val.b ∧ vd.val.b ≤ (k : ℤ)) := fun h ↦ hcond (h1.mp (hvd ▸ h))
    simp only [hcond', hcond, ↓reduceIte]

end IntegralHeckeOperators

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
