/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelSphericalBase
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Harish-Chandra $c$-Function, Macdonald Formula, Plancherel Density, and Tempered Bounds

Develops the explicit Macdonald and Plancherel theory for $\mathrm{GSp}_4(\mathbb{Q}_p)$
unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. The Harish-Chandra $c$-function $c_p(\alpha)$ for $C_2$, Macdonald's sum identity
   $\sum_{w \in W(C_2)} c_p(w \cdot \alpha) = W_{C_2}(p^{-1})$, and conjugation symmetry on
   $\mathbb{T}^2$.
2. The Weyl denominator skew-symmetry with $\rho = (2, 1, 1)$, Weyl characters
   $\chi_v^{\mathrm{Weyl}}(\alpha)$, Macdonald's explicit formula $\omega_\alpha^{\mathrm{Mac}}(v)$
   and its $16$-term Weyl-character expansion, and exact agreement with
   $\omega_\alpha^{\mathrm{sph}}(t_v)$ on all fundamental Hecke generators.
3. The spherical Plancherel density $\mu_{\mathrm{Pl}}(\alpha)$: $W(C_2)$-invariance, positivity
   off root walls, wall vanishing, and uniform upper bound.
4. Macdonald positivity on positive reals, the Harish-Chandra $\Xi$-function, and the uniform
   tempered bound $\|\omega_\alpha^{\mathrm{sph}}(g)\| \le \Xi_p(g) \le 1$ for every
   $g \in \mathrm{GSp}_4(\mathbb{Q}_p)$.

## Main definitions

* `satakeRegularParam`, `hcRootFactor`, `hcCFunction`, `c2Poincare`, `c2WeylDenom`, `c2WeylChar`,
  `macdonaldSpherical`, `plancherelRootFactor`, `sphericalPlancherelDensity`,
  `harishChandraUnit`, `harishChandraXi`.

## Main results

* `satakeRegularParam_weyl`, `c2Poincare_ne_zero`, `hcCFunction_sum_weyl`,
  `hcCFunction_star_eq_w0`, `c2WeylDenom_ne_zero`, `c2WeylDenom_skew`,
  `c2WeylChar_weyl_invariant`, `c2WeylChar_generators`, `macdonaldSpherical_weyl_and_zero`,
  `macdonaldSpherical_eq_weylChar_sum`, `macdonaldSpherical_eq_zonal_generators`.
* `sphericalPlancherelDensity_eq_hcCFunction`, `sphericalPlancherelDensity_weyl_invariant`,
  `sphericalPlancherelDensity_nonneg_pos_vanish`, `satakeCoeff_basis_nonneg`,
  `macdonald_zonal_pos`, `harishChandraXi_spec`, `zonalSphericalFun_tempered_bound`.

## References

* I. G. Macdonald, *Spherical Functions on a Group of $p$-adic Type*, Ramanujan Inst. Publ.
  **2**, Univ. of Madras, 1971; Springer, 2026, doi:10.1007/978-3-032-15671-6.
* W. Casselman and J. Shalika, *The unramified principal series of $p$-adic groups. II. The
  Whittaker function*, Compositio Math. **41** (1980), no. 2, 207--231.

## Tags

Macdonald formula, Harish-Chandra c-function, Plancherel density, Harish-Chandra Xi-function,
tempered bound, GSp(4)
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Harish-Chandra $c$-Function, Weyl Denominator, and Macdonald Sum Identity -/

section HarishChandraCFunction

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

/-- Regularity condition on Satake parameters: $(\alpha_1, \alpha_2)$ avoids the four $C_2$ root
hyperplanes $\alpha_1 = 1$, $\alpha_2 = 1$, $\alpha_1 = \alpha_2$, $\alpha_1 \alpha_2 = 1$. -/
def satakeRegularParam {K : Type*} [Field K] (α1 α2 : Kˣ) : Prop :=
  (α1 : K) ≠ 1 ∧ (α2 : K) ≠ 1 ∧ (α1 : K) ≠ (α2 : K) ∧ (α1 : K) * (α2 : K) ≠ 1

/-- Regularity of Satake parameters is preserved under the $W(C_2)$ action. -/
theorem satakeRegularParam_weyl {K : Type*} [Field K] (w : CartanWeyl) (α0 α1 α2 : Kˣ)
    (hreg : satakeRegularParam α1 α2) :
    let β := satakeParamWeyl w α0 α1 α2
    satakeRegularParam β.2.1 β.2.2 := by
  rcases hreg with ⟨h1, h2, h12, hm⟩
  have h1z : (α1 : K) ≠ 0 := α1.ne_zero
  have h2z : (α2 : K) ≠ 0 := α2.ne_zero
  have h1i : (α1 : K)⁻¹ ≠ 1 := fun h ↦ h1 (inv_eq_one.mp h)
  have h2i : (α2 : K)⁻¹ ≠ 1 := fun h ↦ h2 (inv_eq_one.mp h)
  have h12i : (α1 : K)⁻¹ ≠ (α2 : K)⁻¹ := fun h ↦ h12 (inv_injective h)
  have hmi : (α1 : K)⁻¹ * (α2 : K)⁻¹ ≠ 1 := fun h ↦ hm (by
    rw [← mul_inv, inv_eq_one] at h; exact h)
  have h1_2i : (α1 : K) ≠ (α2 : K)⁻¹ := fun h ↦ hm (by rw [h, inv_mul_cancel₀ h2z])
  have h2_1i : (α2 : K) ≠ (α1 : K)⁻¹ := fun h ↦ hm (by rw [h, mul_inv_cancel₀ h1z])
  have hm1 : (α1 : K) * (α2 : K)⁻¹ ≠ 1 := fun h ↦ h12 (by
    have := congrArg (· * (α2 : K)) h
    rwa [mul_assoc, inv_mul_cancel₀ h2z, mul_one, one_mul] at this)
  have hm2 : (α2 : K) * (α1 : K)⁻¹ ≠ 1 := fun h ↦ h12 (by
    have := congrArg (· * (α1 : K)) h; rw [mul_assoc, inv_mul_cancel₀ h1z, mul_one, one_mul] at this
    exact this.symm)
  cases w <;>
    simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
      satakeRegularParam, Units.val_inv_eq_inv_val]
  · exact ⟨h1, h2, h12, hm⟩
  · exact ⟨h2, h1, h12.symm, by rwa [mul_comm]⟩
  · exact ⟨h1, h2i, h1_2i, hm1⟩
  · exact ⟨h2, h1i, h2_1i, hm2⟩
  · exact ⟨h2i, h1, h1_2i.symm, by rwa [mul_comm]⟩
  · exact ⟨h1i, h2, h2_1i.symm, by rwa [mul_comm]⟩
  · exact ⟨h2i, h1i, h12i.symm, by rwa [mul_comm]⟩
  · exact ⟨h1i, h2i, h12i, hmi⟩

/-- Rank-$1$ Harish-Chandra $c$-factor $(1 - q r^{-1}) / (1 - r^{-1})$. -/
def hcRootFactor {K : Type*} [Field K] (q r : K) : K :=
  (1 - q * r⁻¹) / (1 - r⁻¹)

/-- Harish-Chandra $c$-function for $\mathrm{GSp}_4$ ($C_2$ root system):
$c_p(\alpha) = \prod_{r \in \{\alpha_1/\alpha_2, \alpha_2, \alpha_1, \alpha_1\alpha_2\}}
\frac{1 - p^{-1} r^{-1}}{1 - r^{-1}}$. -/
def hcCFunction (p : ℕ) {K : Type*} [Field K] (_α0 α1 α2 : Kˣ) : K :=
  hcRootFactor (p : K)⁻¹ ((α1 : K) * (α2 : K)⁻¹) * hcRootFactor (p : K)⁻¹ (α2 : K) *
    hcRootFactor (p : K)⁻¹ (α1 : K) * hcRootFactor (p : K)⁻¹ ((α1 : K) * (α2 : K))

/-- Poincaré polynomial of $W(C_2)$ evaluated at $p^{-1}$:
$W_{C_2}(p^{-1}) = (1 + p^{-1})^2 (1 + p^{-2})$. -/
def c2Poincare (p : ℕ) {K : Type*} [Field K] : K :=
  (1 + (p : K)⁻¹) ^ 2 * (1 + (p : K)⁻¹ ^ 2)

/-- Positivity of $W_{C_2}(p^{-1})$ in $\mathbb{R}$ and non-vanishing in any `CharZero` field. -/
theorem c2Poincare_ne_zero {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [CharZero K] :
    (c2Poincare p : K) ≠ 0 := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp1 : (p : K) + 1 ≠ 0 := by
    have : (p + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero p
    exact_mod_cast this
  have hp2 : (p : K) ^ 2 + 1 ≠ 0 := by
    have : (p ^ 2 + 1 : ℕ) ≠ 0 := Nat.succ_ne_zero (p ^ 2)
    exact_mod_cast this
  unfold c2Poincare
  have h1 : (1 + (p : K)⁻¹) = ((p : K) + 1) / (p : K) := by field_simp [hp0]
  have h2 : (1 + (p : K)⁻¹ ^ 2) = ((p : K) ^ 2 + 1) / (p : K) ^ 2 := by field_simp [hp0]
  rw [h1, h2]
  exact mul_ne_zero (pow_ne_zero 2 (div_ne_zero hp1 hp0))
    (div_ne_zero hp2 (pow_ne_zero 2 hp0))

private lemma hcRootFactor_eq_div {K : Type*} [Field K] (q r : K) (hr : r ≠ 0) :
    hcRootFactor q r = (r - q) / (r - 1) := by
  unfold hcRootFactor
  by_cases hr1 : r = 1
  · subst hr1; simp
  · have h1 : (1 : K) - r⁻¹ ≠ 0 := sub_ne_zero.mpr (Ne.symm fun h ↦ hr1 (inv_eq_one.mp h))
    have h2 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    field_simp [hr, h1, h2]

private lemma hcRootFactor_inv_eq_div {K : Type*} [Field K] (q r : K) (hr : r ≠ 0) :
    hcRootFactor q r⁻¹ = (q * r - 1) / (r - 1) := by
  unfold hcRootFactor
  by_cases hr1 : r = 1
  · subst hr1; simp
  · have h2 : r - 1 ≠ 0 := sub_ne_zero.mpr hr1
    rw [inv_inv]
    have h1 : 1 - r ≠ 0 := sub_ne_zero.mpr (Ne.symm hr1)
    field_simp [h1, h2]; ring

private lemma hcCFunction_weyl_forms (p : ℕ) {K : Type*} [Field K] (α0 α1 α2 : Kˣ)
    (hreg : satakeRegularParam α1 α2) :
    let a1 : K := (α1 : K); let a2 : K := (α2 : K); let q : K := (p : K)⁻¹
    let D : K := (a1 - a2) * (a2 - 1) * (a1 - 1) * (a1 * a2 - 1)
    hcCFunction p α0 α1 α2 =
      ((a1 - q * a2) * (a2 - q) * (a1 - q) * (a1 * a2 - q)) / D ∧
    hcCFunction p α0 α2 α1 =
      -((a2 - q * a1) * (a1 - q) * (a2 - q) * (a1 * a2 - q)) / D ∧
    hcCFunction p (α0 * α2) α1 α2⁻¹ =
      ((a1 * a2 - q) * (q * a2 - 1) * (a1 - q) * (a1 - q * a2)) / D ∧
    hcCFunction p (α0 * α1) α2 α1⁻¹ =
      -((a1 * a2 - q) * (q * a1 - 1) * (a2 - q) * (a2 - q * a1)) / D ∧
    hcCFunction p (α0 * α2) α2⁻¹ α1 =
      ((q * a1 * a2 - 1) * (a1 - q) * (q * a2 - 1) * (a1 - q * a2)) / D ∧
    hcCFunction p (α0 * α1) α1⁻¹ α2 =
      -((q * a1 * a2 - 1) * (a2 - q) * (q * a1 - 1) * (a2 - q * a1)) / D ∧
    hcCFunction p (α0 * α1 * α2) α2⁻¹ α1⁻¹ =
      -((q * a2 - a1) * (q * a1 - 1) * (q * a2 - 1) * (q * a1 * a2 - 1)) / D ∧
    hcCFunction p (α0 * α1 * α2) α1⁻¹ α2⁻¹ =
      ((q * a1 - a2) * (q * a2 - 1) * (q * a1 - 1) * (q * a1 * a2 - 1)) / D := by
  rcases hreg with ⟨h1, h2, h12, hm⟩
  dsimp only
  have ha1 : (α1 : K) ≠ 0 := α1.ne_zero; have ha2 : (α2 : K) ≠ 0 := α2.ne_zero
  have hd1 : (α1 : K) - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hd2 : (α2 : K) - 1 ≠ 0 := sub_ne_zero.mpr h2
  have hd12 : (α1 : K) - (α2 : K) ≠ 0 := sub_ne_zero.mpr h12
  have hdm : (α1 : K) * (α2 : K) - 1 ≠ 0 := sub_ne_zero.mpr hm
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold hcCFunction
    rw [hcRootFactor_eq_div _ ((α1 : K) * (α2 : K)⁻¹) (mul_ne_zero ha1 (inv_ne_zero ha2)),
      hcRootFactor_eq_div _ (α2 : K) ha2, hcRootFactor_eq_div _ (α1 : K) ha1,
      hcRootFactor_eq_div _ ((α1 : K) * (α2 : K)) (mul_ne_zero ha1 ha2)]
    field_simp [ha2, hd1, hd2, hd12, hdm]
  · unfold hcCFunction
    rw [hcRootFactor_eq_div _ ((α2 : K) * (α1 : K)⁻¹) (mul_ne_zero ha2 (inv_ne_zero ha1)),
      hcRootFactor_eq_div _ (α1 : K) ha1, hcRootFactor_eq_div _ (α2 : K) ha2,
      hcRootFactor_eq_div _ ((α2 : K) * (α1 : K)) (mul_ne_zero ha2 ha1)]
    field_simp [ha1, hd1, hd2, hd12, hdm]; ring
  · unfold hcCFunction; simp only [Units.val_inv_eq_inv_val, inv_inv]
    rw [hcRootFactor_eq_div _ ((α1 : K) * (α2 : K)) (mul_ne_zero ha1 ha2),
      hcRootFactor_inv_eq_div _ (α2 : K) ha2, hcRootFactor_eq_div _ (α1 : K) ha1,
      hcRootFactor_eq_div _ ((α1 : K) * (α2 : K)⁻¹) (mul_ne_zero ha1 (inv_ne_zero ha2))]
    field_simp [ha2, hd1, hd2, hd12, hdm]
  · unfold hcCFunction; simp only [Units.val_inv_eq_inv_val, inv_inv]
    rw [hcRootFactor_eq_div _ ((α2 : K) * (α1 : K)) (mul_ne_zero ha2 ha1),
      hcRootFactor_inv_eq_div _ (α1 : K) ha1, hcRootFactor_eq_div _ (α2 : K) ha2,
      hcRootFactor_eq_div _ ((α2 : K) * (α1 : K)⁻¹) (mul_ne_zero ha2 (inv_ne_zero ha1))]
    field_simp [ha1, hd1, hd2, hd12, hdm]; ring
  · unfold hcCFunction; simp only [Units.val_inv_eq_inv_val]
    rw [show (α2 : K)⁻¹ * (α1 : K)⁻¹ = ((α1 : K) * (α2 : K))⁻¹ by rw [mul_inv, mul_comm],
      hcRootFactor_inv_eq_div _ ((α1 : K) * (α2 : K)) (mul_ne_zero ha1 ha2),
      hcRootFactor_eq_div _ (α1 : K) ha1, hcRootFactor_inv_eq_div _ (α2 : K) ha2,
      show (α2 : K)⁻¹ * (α1 : K) = (α1 : K) * (α2 : K)⁻¹ by ring,
      hcRootFactor_eq_div _ ((α1 : K) * (α2 : K)⁻¹) (mul_ne_zero ha1 (inv_ne_zero ha2))]
    field_simp [ha2, hd1, hd2, hd12, hdm]
  · unfold hcCFunction; simp only [Units.val_inv_eq_inv_val]
    rw [show (α1 : K)⁻¹ * (α2 : K)⁻¹ = ((α1 : K) * (α2 : K))⁻¹ by rw [mul_inv],
      hcRootFactor_inv_eq_div _ ((α1 : K) * (α2 : K)) (mul_ne_zero ha1 ha2),
      hcRootFactor_eq_div _ (α2 : K) ha2, hcRootFactor_inv_eq_div _ (α1 : K) ha1,
      show (α1 : K)⁻¹ * (α2 : K) = (α2 : K) * (α1 : K)⁻¹ by ring,
      hcRootFactor_eq_div _ ((α2 : K) * (α1 : K)⁻¹) (mul_ne_zero ha2 (inv_ne_zero ha1))]
    field_simp [ha1, hd1, hd2, hd12, hdm]; ring
  · unfold hcCFunction; simp only [Units.val_inv_eq_inv_val, inv_inv]
    rw [show (α2 : K)⁻¹ * (α1 : K) = (α1 : K) * (α2 : K)⁻¹ by ring,
      hcRootFactor_eq_div _ ((α1 : K) * (α2 : K)⁻¹) (mul_ne_zero ha1 (inv_ne_zero ha2)),
      hcRootFactor_inv_eq_div _ (α1 : K) ha1, hcRootFactor_inv_eq_div _ (α2 : K) ha2,
      show (α2 : K)⁻¹ * (α1 : K)⁻¹ = ((α1 : K) * (α2 : K))⁻¹ by rw [mul_inv, mul_comm],
      hcRootFactor_inv_eq_div _ ((α1 : K) * (α2 : K)) (mul_ne_zero ha1 ha2)]
    field_simp [ha2, hd1, hd2, hd12, hdm]; ring
  · unfold hcCFunction; simp only [Units.val_inv_eq_inv_val, inv_inv]
    rw [show (α1 : K)⁻¹ * (α2 : K) = (α2 : K) * (α1 : K)⁻¹ by ring,
      hcRootFactor_eq_div _ ((α2 : K) * (α1 : K)⁻¹) (mul_ne_zero ha2 (inv_ne_zero ha1)),
      hcRootFactor_inv_eq_div _ (α2 : K) ha2, hcRootFactor_inv_eq_div _ (α1 : K) ha1,
      show (α1 : K)⁻¹ * (α2 : K)⁻¹ = ((α1 : K) * (α2 : K))⁻¹ by rw [mul_inv],
      hcRootFactor_inv_eq_div _ ((α1 : K) * (α2 : K)) (mul_ne_zero ha1 ha2)]
    field_simp [ha1, hd1, hd2, hd12, hdm]; ring

/-- Macdonald's sum identity for the Harish-Chandra $c$-function on $C_2$:
$\sum_{w \in W(C_2)} c_p(w \cdot \alpha) = W_{C_2}(p^{-1}) = (1 + p^{-1})^2 (1 + p^{-2})$. -/
theorem hcCFunction_sum_weyl (p : ℕ) {K : Type*} [Field K] (α0 α1 α2 : Kˣ)
    (hreg : satakeRegularParam α1 α2) :
    (∑ w : CartanWeyl,
      let β := satakeParamWeyl w α0 α1 α2
      hcCFunction p β.1 β.2.1 β.2.2) = c2Poincare p := by
  have hc := hcCFunction_weyl_forms p α0 α1 α2 hreg
  rcases hreg with ⟨h1, h2, h12, hm⟩
  have hD : ((α1 : K) - (α2 : K)) * ((α2 : K) - 1) * ((α1 : K) - 1) *
      ((α1 : K) * (α2 : K) - 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (sub_ne_zero.mpr h12) (sub_ne_zero.mpr h2))
      (sub_ne_zero.mpr h1)) (sub_ne_zero.mpr hm)
  rw [cartanWeyl_sum_univ]
  simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0]
  rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1, hc.2.2.2.2.1, hc.2.2.2.2.2.1, hc.2.2.2.2.2.2.1,
    hc.2.2.2.2.2.2.2]
  unfold c2Poincare
  apply mul_right_cancel₀ hD
  field_simp [hD]; ring

/-- Conjugation symmetry of the Harish-Chandra $c$-function on the unitary torus $\mathbb{T}^2$:
for $\|\alpha_1\| = \|\alpha_2\| = 1$ in $\mathbb{C}$,
$\overline{c_p(\alpha)} = c_p(w_0 \cdot \alpha)$. -/
theorem hcCFunction_star_eq_w0 (p : ℕ) (α0 α1 α2 : ℂˣ)
    (h1 : ‖(α1 : ℂ)‖ = 1) (h2 : ‖(α2 : ℂ)‖ = 1) :
    star (hcCFunction p α0 α1 α2) =
      let β := satakeParamWeyl .w0 α0 α1 α2
      hcCFunction p β.1 β.2.1 β.2.2 := by
  have hstar_inv : ∀ u : ℂˣ, ‖(u : ℂ)‖ = 1 → star (u : ℂ) = (u : ℂ)⁻¹ := fun u hu ↦ by
    have hm : (u : ℂ) * star (u : ℂ) = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]; norm_num
    exact eq_inv_of_mul_eq_one_right hm
  have h1s : star (α1 : ℂ) = (α1 : ℂ)⁻¹ := hstar_inv α1 h1
  have h2s : star (α2 : ℂ) = (α2 : ℂ)⁻¹ := hstar_inv α2 h2
  have hfac : ∀ r : ℂ, star (hcRootFactor (p : ℂ)⁻¹ r) = hcRootFactor (p : ℂ)⁻¹ (star r) := by
    intro r; unfold hcRootFactor
    simp only [star_div₀, star_sub, star_one, star_mul', star_inv₀, Complex.star_def,
      Complex.conj_natCast]
  dsimp only; rw [spw_w0]; unfold hcCFunction
  simp only [star_mul', hfac, h1s, h2s, star_inv₀, Units.val_inv_eq_inv_val]

end HarishChandraCFunction

/-! ### 2. Weyl Denominator, Weyl Characters, and Macdonald's Explicit Formula -/

section MacdonaldFormula

/-- The $C_2$ Weyl denominator $\Delta(\alpha_1, \alpha_2) = \prod_{r \in \Phi^+} (1 - r^{-1})$. -/
def c2WeylDenom {K : Type*} [Field K] (α1 α2 : Kˣ) : K :=
  (1 - (α2 : K) * (α1 : K)⁻¹) * (1 - (α2 : K)⁻¹) * (1 - (α1 : K)⁻¹) *
    (1 - ((α1 : K) * (α2 : K))⁻¹)

/-- Explicit formula for `c2WeylDenom`. -/
theorem c2WeylDenom_eq {K : Type*} [Field K] (α1 α2 : Kˣ) :
    c2WeylDenom α1 α2 =
      (1 - (α2 : K) * (α1 : K)⁻¹) * (1 - (α2 : K)⁻¹) * (1 - (α1 : K)⁻¹) *
        (1 - ((α1 : K) * (α2 : K))⁻¹) := by
  rfl

/-- Non-vanishing of the Weyl denominator on regular Satake parameters. -/
theorem c2WeylDenom_ne_zero {K : Type*} [Field K] (α1 α2 : Kˣ)
    (hreg : satakeRegularParam α1 α2) : c2WeylDenom α1 α2 ≠ 0 := by
  rcases hreg with ⟨h1, h2, h12, hm⟩
  have h1z : (α1 : K) ≠ 0 := α1.ne_zero
  unfold c2WeylDenom
  refine mul_ne_zero (mul_ne_zero (mul_ne_zero ?_ ?_) ?_) ?_
  · exact sub_ne_zero.mpr (Ne.symm fun h ↦ h12 (by
      have := congrArg (· * (α1 : K)) h
      rw [mul_assoc, inv_mul_cancel₀ h1z, mul_one, one_mul] at this; exact this.symm))
  · exact sub_ne_zero.mpr (Ne.symm fun h ↦ h2 (inv_eq_one.mp h))
  · exact sub_ne_zero.mpr (Ne.symm fun h ↦ h1 (inv_eq_one.mp h))
  · exact sub_ne_zero.mpr (Ne.symm fun h ↦ hm (inv_eq_one.mp h))

/-- Weyl skew-symmetry of $\Delta(\alpha) \cdot \alpha(\rho)$ for $\rho = (2, 1, 1)$:
$\Delta(w \cdot \alpha)\,(w \cdot \alpha)(\rho) = \mathrm{sgn}(w)\,\Delta(\alpha)\,\alpha(\rho)$
for all $w \in W(C_2)$. -/
theorem c2WeylDenom_skew {K : Type*} [Field K] (w : CartanWeyl) (α0 α1 α2 : Kˣ) :
    let β := satakeParamWeyl w α0 α1 α2
    c2WeylDenom β.2.1 β.2.2 * ((β.1 * β.2.1 ^ 2 * β.2.2 : Kˣ) : K) =
      ((-1 : K) ^ cartanWeylLength w) * (c2WeylDenom α1 α2 * ((α0 * α1 ^ 2 * α2 : Kˣ) : K)) := by
  have h1z : (α1 : K) ≠ 0 := α1.ne_zero; have h2z : (α2 : K) ≠ 0 := α2.ne_zero
  cases w <;>
    simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
      c2WeylDenom, cartanWeyl_length_inv_eval.1, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val] <;>
    first | (ring; done) | (field_simp [h1z, h2z]; ring)

/-- Weyl character $\chi_v^{\mathrm{Weyl}}(\alpha) = \sum_{w \in W(C_2)}
(w \cdot \alpha)(v) / \Delta((w \cdot \alpha)_1, (w \cdot \alpha)_2)$. -/
def c2WeylChar {K : Type*} [Field K] (α0 α1 α2 : Kˣ) (v : CartanCochar) : K :=
  ∑ w : CartanWeyl,
    let β := satakeParamWeyl w α0 α1 α2
    ((β.1 ^ v.c * β.2.1 ^ v.a * β.2.2 ^ v.b : Kˣ) : K) / c2WeylDenom β.2.1 β.2.2

private lemma satakeParamWeyl_mul {K : Type*} [Field K] (w1 w2 : CartanWeyl) (α0 α1 α2 : Kˣ) :
    let β := satakeParamWeyl w2 α0 α1 α2
    satakeParamWeyl w1 β.1 β.2.1 β.2.2 = satakeParamWeyl (w2 * w1) α0 α1 α2 := by
  have hm_s1 : CartanWeyl.e * .s1 = .s1 ∧ CartanWeyl.s1 * .s1 = .e ∧
      CartanWeyl.s2 * .s1 = .s21 ∧ CartanWeyl.s12 * .s1 = .s121 ∧
      CartanWeyl.s21 * .s1 = .s2 ∧ CartanWeyl.s121 * .s1 = .s12 ∧
      CartanWeyl.s212 * .s1 = .w0 ∧ CartanWeyl.w0 * .s1 = .s212 := by decide
  have hm_s2 : CartanWeyl.e * .s2 = .s2 ∧ CartanWeyl.s1 * .s2 = .s12 ∧
      CartanWeyl.s2 * .s2 = .e ∧ CartanWeyl.s12 * .s2 = .s1 ∧
      CartanWeyl.s21 * .s2 = .s212 ∧ CartanWeyl.s121 * .s2 = .w0 ∧
      CartanWeyl.s212 * .s2 = .s21 ∧ CartanWeyl.w0 * .s2 = .s121 := by decide
  have hs1 : ∀ (w : CartanWeyl) (a0 a1 a2 : Kˣ),
      let β := satakeParamWeyl w a0 a1 a2
      satakeParamWeyl .s1 β.1 β.2.1 β.2.2 = satakeParamWeyl (w * .s1) a0 a1 a2 := by
    intro w a0 a1 a2
    cases w <;>
      simp only [hm_s1, spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0]
  have hs2 : ∀ (w : CartanWeyl) (a0 a1 a2 : Kˣ),
      let β := satakeParamWeyl w a0 a1 a2
      satakeParamWeyl .s2 β.1 β.2.1 β.2.2 = satakeParamWeyl (w * .s2) a0 a1 a2 := by
    intro w a0 a1 a2
    cases w <;>
      simp only [hm_s2, spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
        Prod.mk.injEq, Units.ext_iff, Units.val_mul, Units.val_inv_eq_inv_val, inv_inv,
        and_true] <;>
      first | (ring; done) | field_simp [a0.ne_zero, a1.ne_zero, a2.ne_zero]
  have hstep : ∀ u v : CartanWeyl,
      (∀ (w : CartanWeyl) (a0 a1 a2 : Kˣ),
        let β := satakeParamWeyl w a0 a1 a2
        satakeParamWeyl u β.1 β.2.1 β.2.2 = satakeParamWeyl (w * u) a0 a1 a2) →
      (∀ (w : CartanWeyl) (a0 a1 a2 : Kˣ),
        let β := satakeParamWeyl w a0 a1 a2
        satakeParamWeyl v β.1 β.2.1 β.2.2 = satakeParamWeyl (w * v) a0 a1 a2) →
      ∀ (w : CartanWeyl) (a0 a1 a2 : Kˣ),
        let β := satakeParamWeyl w a0 a1 a2
        satakeParamWeyl (u * v) β.1 β.2.1 β.2.2 = satakeParamWeyl (w * (u * v)) a0 a1 a2 := by
    intro u v hu hv w a0 a1 a2
    dsimp only
    rw [← mul_assoc, ← hv (w * u) a0 a1 a2, ← hu w a0 a1 a2]
    exact (hv u (satakeParamWeyl w a0 a1 a2).1 (satakeParamWeyl w a0 a1 a2).2.1
      (satakeParamWeyl w a0 a1 a2).2.2).symm
  have hword : CartanWeyl.s12 = .s1 * .s2 ∧ CartanWeyl.s21 = .s2 * .s1 ∧
      CartanWeyl.s121 = .s12 * .s1 ∧ CartanWeyl.s212 = .s21 * .s2 ∧
      CartanWeyl.w0 = .s121 * .s2 := by decide
  have hs12 := hword.1.symm ▸ hstep .s1 .s2 hs1 hs2
  have hs21 := hword.2.1.symm ▸ hstep .s2 .s1 hs2 hs1
  have hs121 := hword.2.2.1.symm ▸ hstep .s12 .s1 hs12 hs1
  have hs212 := hword.2.2.2.1.symm ▸ hstep .s21 .s2 hs21 hs2
  have hw0 := hword.2.2.2.2.symm ▸ hstep .s121 .s2 hs121 hs2
  cases w1 with
  | e => dsimp only; rw [spw_e, show w2 * .e = w2 from mul_one w2]
  | s1 => exact hs1 w2 α0 α1 α2
  | s2 => exact hs2 w2 α0 α1 α2
  | s12 => exact hs12 w2 α0 α1 α2
  | s21 => exact hs21 w2 α0 α1 α2
  | s121 => exact hs121 w2 α0 α1 α2
  | s212 => exact hs212 w2 α0 α1 α2
  | w0 => exact hw0 w2 α0 α1 α2

/-- $W(C_2)$-invariance of the Weyl character $\chi_v^{\mathrm{Weyl}}(\alpha)$. -/
theorem c2WeylChar_weyl_invariant {K : Type*} [Field K] (σ : CartanWeyl) (α0 α1 α2 : Kˣ)
    (v : CartanCochar) :
    let β := satakeParamWeyl σ α0 α1 α2
    c2WeylChar β.1 β.2.1 β.2.2 v = c2WeylChar α0 α1 α2 v := by
  dsimp only [c2WeylChar]
  refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun w ↦ ?_
  simp only [Equiv.coe_mulLeft, satakeParamWeyl_mul]

/-- Weyl character numerator identity: multiplying $\chi_v^{\mathrm{Weyl}}(\alpha)$ by
$\Delta(\alpha) \alpha(\rho)$ yields the alternating Weyl sum
$\sum_{w \in W(C_2)} \mathrm{sgn}(w)\,(w \cdot \alpha)(v + \rho)$. -/
theorem c2WeylChar_mul_denom {K : Type*} [Field K] (α0 α1 α2 : Kˣ)
    (hreg : satakeRegularParam α1 α2) (v : CartanCochar) :
    c2WeylChar α0 α1 α2 v * (c2WeylDenom α1 α2 * ((α0 * α1 ^ 2 * α2 : Kˣ) : K)) =
      ∑ w : CartanWeyl,
        let β := satakeParamWeyl w α0 α1 α2
        ((-1 : K) ^ cartanWeylLength w) *
          ((β.1 ^ v.c * β.2.1 ^ v.a * β.2.2 ^ v.b : Kˣ) : K) *
          ((β.1 * β.2.1 ^ 2 * β.2.2 : Kˣ) : K) := by
  unfold c2WeylChar; rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hsk := c2WeylDenom_skew w α0 α1 α2
  have hregw := satakeRegularParam_weyl w α0 α1 α2 hreg
  have hΔw : c2WeylDenom (satakeParamWeyl w α0 α1 α2).2.1 (satakeParamWeyl w α0 α1 α2).2.2 ≠ 0 :=
    c2WeylDenom_ne_zero _ _ hregw
  have hsgn2 : ((-1 : K) ^ cartanWeylLength w) * ((-1 : K) ^ cartanWeylLength w) = 1 := by
    rw [← mul_pow]; norm_num
  have hinv : c2WeylDenom α1 α2 * ((α0 * α1 ^ 2 * α2 : Kˣ) : K) =
      ((-1 : K) ^ cartanWeylLength w) *
        (c2WeylDenom (satakeParamWeyl w α0 α1 α2).2.1 (satakeParamWeyl w α0 α1 α2).2.2 *
          (((satakeParamWeyl w α0 α1 α2).1 * (satakeParamWeyl w α0 α1 α2).2.1 ^ 2 *
            (satakeParamWeyl w α0 α1 α2).2.2 : Kˣ) : K)) := by
    rw [hsk, ← mul_assoc, hsgn2, one_mul]
  rw [hinv]; field_simp [hΔw]

/-- Explicit closed forms of the Weyl character $\chi_v^{\mathrm{Weyl}}(\alpha)$ at
$v \in \{(0,0,0), (1,1,2), (1,1,1), (2,1,2)\}$. -/
theorem c2WeylChar_generators {K : Type*} [Field K] (α0 α1 α2 : Kˣ)
    (hreg : satakeRegularParam α1 α2) :
    c2WeylChar α0 α1 α2 ⟨0, 0, 0⟩ = 1 ∧
    c2WeylChar α0 α1 α2 ⟨1, 1, 2⟩ = (α0 : K) ^ 2 * (α1 : K) * (α2 : K) ∧
    c2WeylChar α0 α1 α2 ⟨1, 1, 1⟩ = (α0 : K) * (1 + (α1 : K)) * (1 + (α2 : K)) ∧
    c2WeylChar α0 α1 α2 ⟨2, 1, 2⟩ =
      (α0 : K) ^ 2 * ((α1 : K) + (α2 : K) + (α1 : K) ^ 2 * (α2 : K) +
        (α1 : K) * (α2 : K) ^ 2 + (α1 : K) * (α2 : K)) := by
  have h1z : (α1 : K) ≠ 0 := α1.ne_zero; have h2z : (α2 : K) ≠ 0 := α2.ne_zero
  have h0z : (α0 : K) ≠ 0 := α0.ne_zero
  have hΔ : c2WeylDenom α1 α2 ≠ 0 := c2WeylDenom_ne_zero α1 α2 hreg
  have hrewrite := c2WeylChar_mul_denom α0 α1 α2 hreg
  have hden_ne : c2WeylDenom α1 α2 * ((α0 * α1 ^ 2 * α2 : Kˣ) : K) ≠ 0 :=
    mul_ne_zero hΔ (Units.ne_zero _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · apply mul_right_cancel₀ hden_ne; rw [hrewrite, cartanWeyl_sum_univ]
    simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
      cartanWeyl_length_inv_eval.1, c2WeylDenom, zpow_zero, one_mul, mul_one, Units.val_one,
      Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    field_simp [h0z, h1z, h2z]; ring
  · apply mul_right_cancel₀ hden_ne; rw [hrewrite, cartanWeyl_sum_univ]
    simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
      cartanWeyl_length_inv_eval.1, c2WeylDenom, zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl,
      zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    field_simp [h0z, h1z, h2z]; ring
  · apply mul_right_cancel₀ hden_ne; rw [hrewrite, cartanWeyl_sum_univ]
    simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
      cartanWeyl_length_inv_eval.1, c2WeylDenom, zpow_one, Units.val_mul, Units.val_pow_eq_pow_val,
      Units.val_inv_eq_inv_val]
    field_simp [h0z, h1z, h2z]; ring
  · apply mul_right_cancel₀ hden_ne; rw [hrewrite, cartanWeyl_sum_univ]
    simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
      cartanWeyl_length_inv_eval.1, c2WeylDenom, zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl,
      zpow_natCast, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    field_simp [h0z, h1z, h2z]; ring

/-- Macdonald's explicit formula for the zonal spherical function on $\mathrm{GSp}_4(\mathbb{Q}_p)$:
$\omega_\alpha^{\mathrm{Mac}}(v) = \frac{p^{-(2 v.a + v.b)}}{W_{C_2}(p^{-1})}
\sum_{w \in W(C_2)} c_p(w \cdot \alpha)\,(w \cdot \alpha)(v)$. -/
def macdonaldSpherical (p : ℕ) {K : Type*} [Field K] (α0 α1 α2 : Kˣ) (v : CartanCochar) : K :=
  (p : K) ^ (-(2 * v.a + v.b)) / c2Poincare p *
    ∑ w : CartanWeyl,
      let β := satakeParamWeyl w α0 α1 α2
      hcCFunction p β.1 β.2.1 β.2.2 *
        ((β.1 ^ v.c * β.2.1 ^ v.a * β.2.2 ^ v.b : Kˣ) : K)

/-- $W(C_2)$-invariance and normalization $\omega_\alpha^{\mathrm{Mac}}(0) = 1$ of Macdonald's
formula. -/
theorem macdonaldSpherical_weyl_and_zero (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] (α0 α1 α2 : Kˣ) (hreg : satakeRegularParam α1 α2) :
    (∀ (σ : CartanWeyl) (v : CartanCochar),
      let β := satakeParamWeyl σ α0 α1 α2
      macdonaldSpherical p β.1 β.2.1 β.2.2 v = macdonaldSpherical p α0 α1 α2 v) ∧
    macdonaldSpherical p α0 α1 α2 0 = 1 := by
  refine ⟨fun σ v ↦ ?_, ?_⟩
  · dsimp only [macdonaldSpherical]; congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft σ) _ _ fun w ↦ ?_
    simp only [Equiv.coe_mulLeft, satakeParamWeyl_mul]
  · unfold macdonaldSpherical
    simp only [cartanCochar_zero_a, cartanCochar_zero_b, cartanCochar_zero_c, mul_zero, add_zero,
      neg_zero, zpow_zero, mul_one, Units.val_one]
    rw [hcCFunction_sum_weyl p α0 α1 α2 hreg, div_mul_cancel₀ _ c2Poincare_ne_zero]

/-- Casselman--Shalika / Macdonald $16$-term Weyl-character expansion:
$\omega_\alpha^{\mathrm{Mac}}(v) = \frac{p^{-(2 v.a + v.b)}}{W_{C_2}(p^{-1})}
\sum_{S \subseteq \Phi^+} (-p^{-1})^{|S|} \chi_{v - \sum S}^{\mathrm{Weyl}}(\alpha)$,
where $\Phi^+_{\mathrm{cochar}} = \{(1,-1,0), (0,1,0), (1,0,0), (1,1,0)\}$. -/
theorem macdonaldSpherical_eq_weylChar_sum (p : ℕ) {K : Type*} [Field K]
    (α0 α1 α2 : Kˣ) (v : CartanCochar) :
    let r : Fin 4 → CartanCochar :=
      ![⟨1, -1, 0⟩, ⟨0, 1, 0⟩, ⟨1, 0, 0⟩, ⟨1, 1, 0⟩]
    macdonaldSpherical p α0 α1 α2 v =
      (p : K) ^ (-(2 * v.a + v.b)) / c2Poincare p *
        ∑ S : Finset (Fin 4), (-(p : K)⁻¹) ^ S.card *
          c2WeylChar α0 α1 α2 (v - ∑ i ∈ S, r i) := by
  intro r
  unfold macdonaldSpherical c2WeylChar; congr 1
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  set β := satakeParamWeyl w α0 α1 α2
  have hprod_num : ∀ (q b1 b2 : K),
      (1 - q * (b2 * b1⁻¹)) * (1 - q * b2⁻¹) * (1 - q * b1⁻¹) * (1 - q * (b1 * b2)⁻¹) =
      ∑ S : Finset (Fin 4), (-q) ^ S.card *
        ∏ i ∈ S, (![b2 * b1⁻¹, b2⁻¹, b1⁻¹, (b1 * b2)⁻¹] : Fin 4 → K) i := by
    intro q b1 b2
    have h4 : ((-q) * (b2 * b1⁻¹) + 1) * ((-q) * b2⁻¹ + 1) *
        ((-q) * b1⁻¹ + 1) * ((-q) * (b1 * b2)⁻¹ + 1) =
        ∏ i : Fin 4, ((-q) * (![b2 * b1⁻¹, b2⁻¹, b1⁻¹, (b1 * b2)⁻¹] : Fin 4 → K) i + 1) := by
      rw [Fin.prod_univ_four]; simp
    rw [show (1 - q * (b2 * b1⁻¹)) * (1 - q * b2⁻¹) * (1 - q * b1⁻¹) *
      (1 - q * (b1 * b2)⁻¹) = ((-q) * (b2 * b1⁻¹) + 1) * ((-q) * b2⁻¹ + 1) *
        ((-q) * b1⁻¹ + 1) * ((-q) * (b1 * b2)⁻¹ + 1) by ring,
      h4, Fintype.prod_add]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const]
  have hhc : hcCFunction p β.1 β.2.1 β.2.2 =
      ((1 - (p : K)⁻¹ * ((β.2.2 : K) * (β.2.1 : K)⁻¹)) * (1 - (p : K)⁻¹ * (β.2.2 : K)⁻¹) *
        (1 - (p : K)⁻¹ * (β.2.1 : K)⁻¹) * (1 - (p : K)⁻¹ * ((β.2.1 : K) * (β.2.2 : K))⁻¹)) /
        c2WeylDenom β.2.1 β.2.2 := by
    unfold hcCFunction hcRootFactor c2WeylDenom
    rw [show ((β.2.1 : K) * (β.2.2 : K)⁻¹)⁻¹ = (β.2.2 : K) * (β.2.1 : K)⁻¹ by
      rw [mul_inv, inv_inv, mul_comm]]
    simp only [div_mul_div_comm]
  rw [hhc, hprod_num (p : K)⁻¹ (β.2.1 : K) (β.2.2 : K), div_eq_mul_inv, Finset.sum_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hchar : (((β.1 ^ (v - ∑ i ∈ S, r i).c * β.2.1 ^ (v - ∑ i ∈ S, r i).a *
        β.2.2 ^ (v - ∑ i ∈ S, r i).b : Kˣ) : K)) =
      (∏ i ∈ S, (![(β.2.2 : K) * (β.2.1 : K)⁻¹, (β.2.2 : K)⁻¹, (β.2.1 : K)⁻¹,
        ((β.2.1 : K) * (β.2.2 : K))⁻¹] : Fin 4 → K) i) *
      ((β.1 ^ v.c * β.2.1 ^ v.a * β.2.2 ^ v.b : Kˣ) : K) := by
    have hsum_neg : ∀ T : Finset (Fin 4),
        ((β.1 ^ (-(∑ i ∈ T, r i).c) * β.2.1 ^ (-(∑ i ∈ T, r i).a) *
          β.2.2 ^ (-(∑ i ∈ T, r i).b) : Kˣ) : K) =
        ∏ i ∈ T, (![(β.2.2 : K) * (β.2.1 : K)⁻¹, (β.2.2 : K)⁻¹, (β.2.1 : K)⁻¹,
          ((β.2.1 : K) * (β.2.2 : K))⁻¹] : Fin 4 → K) i := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simp
      | cons i s hi ih =>
        rw [Finset.sum_cons, Finset.prod_cons, ← ih]
        simp only [cartanCochar_add_a, cartanCochar_add_b, cartanCochar_add_c, neg_add, zpow_add,
          Units.val_mul]
        have hi_eq : ((β.1 ^ (-(r i).c) * β.2.1 ^ (-(r i).a) * β.2.2 ^ (-(r i).b) : Kˣ) : K) =
            (![(β.2.2 : K) * (β.2.1 : K)⁻¹, (β.2.2 : K)⁻¹, (β.2.1 : K)⁻¹,
              ((β.2.1 : K) * (β.2.2 : K))⁻¹] : Fin 4 → K) i := by
          fin_cases i <;>
            simp [r, Units.val_inv_eq_inv_val, mul_comm]
        rw [← hi_eq]; simp only [Units.val_mul]; ring
    rw [← hsum_neg S, sub_eq_add_neg]
    simp only [cartanCochar_add_a, cartanCochar_add_b, cartanCochar_add_c, cartanCochar_neg_a,
      cartanCochar_neg_b, cartanCochar_neg_c, zpow_add, Units.val_mul]
    ring
  rw [hchar]; ring

/-- Exact agreement of Macdonald's explicit formula with the genuine zonal spherical function
$\omega_\alpha^{\mathrm{sph}}(t_v)$ on all six canonical Hecke generators
$v \in \{(0,0,0), (1,1,2), (-1,-1,-2), (1,1,1), (2,1,2), (2,2,2)\}$. -/
theorem macdonaldSpherical_eq_zonal_generators (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] (α0 α1 α2 : Kˣ) (hreg : satakeRegularParam α1 α2) :
    macdonaldSpherical p α0 α1 α2 ⟨0, 0, 0⟩ =
      zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨0, 0, 0⟩) ∧
    macdonaldSpherical p α0 α1 α2 ⟨1, 1, 2⟩ =
      zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨1, 1, 2⟩) ∧
    macdonaldSpherical p α0 α1 α2 ⟨-1, -1, -2⟩ =
      zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨-1, -1, -2⟩) ∧
    macdonaldSpherical p α0 α1 α2 ⟨1, 1, 1⟩ =
      zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨1, 1, 1⟩) ∧
    macdonaldSpherical p α0 α1 α2 ⟨2, 1, 2⟩ =
      zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨2, 1, 2⟩) ∧
    macdonaldSpherical p α0 α1 α2 ⟨2, 2, 2⟩ =
      zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨2, 2, 2⟩) := by
  have hp0 : (p : K) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have h1z : (α1 : K) ≠ 0 := α1.ne_zero; have h2z : (α2 : K) ≠ 0 := α2.ne_zero
  have h0z : (α0 : K) ≠ 0 := α0.ne_zero
  have hWne : (c2Poincare p : K) ≠ 0 := c2Poincare_ne_zero
  have hW_eq : (c2Poincare p : K) =
      (((p : K) + 1) ^ 2 * ((p : K) ^ 2 + 1)) / (p : K) ^ 4 := by
    unfold c2Poincare; field_simp [hp0]
  have h0 : macdonaldSpherical p α0 α1 α2 ⟨0, 0, 0⟩ =
      zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨0, 0, 0⟩) := by
    have h1 := (macdonaldSpherical_weyl_and_zero p α0 α1 α2 hreg).2
    have h2 : cartanCocharMat p ⟨0, 0, 0⟩ = 1 := (cartanCocharMat_hom p 0 0).1
    rw [h2, (zonalSphericalFun_biInv α0 α1 α2).2]; exact h1
  have hRp : macdonaldSpherical p α0 α1 α2 ⟨1, 1, 2⟩ =
      zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨1, 1, 2⟩) := by
    let vRp : CartanDomCochar := ⟨⟨1, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
    have hinv : cartanDomInvariant p (cartanCocharMat p vRp.val) = vRp :=
      (cartanDomInvariant_laws p 1).2.2.2.1 vRp
    have hsat : satakeTransform p (gsp4HeckeBasis p vRp) =
        ((p : ℚ) ^ (-3 : ℤ)) • (satakeX0 ℚ ^ 2 * satakeX1 ℚ * satakeX2 ℚ) := by
      have h := (satakeTransform_Rp p).1; rwa [(gsp4Hecke_generators_eq p).1] at h
    have hvol : gsp4DoubleCosetVol p (cartanCocharMat p vRp.val) = 1 := by
      rw [(gsp4DoubleCosetVol_spec _).1, hinv, hsat, map_smul, map_mul, map_mul, map_pow,
        (satakeEval_generators _ _ _ 0).2.1, (satakeEval_generators _ _ _ 0).2.2.1,
        (satakeEval_generators _ _ _ 0).2.2.2.1]
      simp only [Units.val_one, Units.val_pow_eq_pow_val, satakeUnitP_val, smul_eq_mul]
      field_simp [hpq]
    have hZ : zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨1, 1, 2⟩) =
        (p : K) ^ (-3 : ℤ) * ((α0 : K) ^ 2 * (α1 : K) * (α2 : K)) := by
      rw [zonalSphericalFun_eq]
      change satakeEval α0 α1 α2 (satakeTransform p (gsp4HeckeBasis p
        (cartanDomInvariant p (cartanCocharMat p vRp.val)))) /
        (gsp4DoubleCosetVol p (cartanCocharMat p vRp.val) : K) = _
      rw [hinv, hvol, hsat, Rat.cast_one, div_one, map_smul, map_mul, map_mul, map_pow,
        (satakeEval_generators _ _ _ 0).2.1, (satakeEval_generators _ _ _ 0).2.2.1,
        (satakeEval_generators _ _ _ 0).2.2.2.1, Algebra.smul_def, eq_ratCast]
      push_cast; rfl
    have hfix : ∀ w : CartanWeyl,
        let β := satakeParamWeyl w α0 α1 α2
        ((β.1 ^ (2 : ℤ) * β.2.1 ^ (1 : ℤ) * β.2.2 ^ (1 : ℤ) : Kˣ) : K) =
          (α0 : K) ^ 2 * (α1 : K) * (α2 : K) := fun w ↦ by
      cases w <;> simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
        zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, Units.val_mul,
        Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] <;>
        field_simp [h0z, h1z, h2z]
    rw [hZ]; unfold macdonaldSpherical
    simp_rw [hfix, ← Finset.sum_mul, hcCFunction_sum_weyl p α0 α1 α2 hreg]
    rw [show (p : K) ^ (-(2 * (1 : ℤ) + 1)) = (p : K) ^ (-3 : ℤ) by norm_num]
    field_simp [hWne]
  have hRpInv : macdonaldSpherical p α0 α1 α2 ⟨-1, -1, -2⟩ =
      zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨-1, -1, -2⟩) := by
    let vI : CartanDomCochar := ⟨⟨-1, -1, -2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
    have hinv : cartanDomInvariant p (cartanCocharMat p vI.val) = vI :=
      (cartanDomInvariant_laws p 1).2.2.2.1 vI
    have hsat : satakeTransform p (gsp4HeckeBasis p vI) =
        ((p : ℚ) ^ (3 : ℤ)) • (satakeX0Inv ℚ ^ 2 * satakeX1Inv ℚ * satakeX2Inv ℚ) := by
      have h := (satakeTransform_Rp p).2.1; rwa [(gsp4Hecke_generators_eq p).2.1] at h
    have hvol : gsp4DoubleCosetVol p (cartanCocharMat p vI.val) = 1 := by
      rw [(gsp4DoubleCosetVol_spec _).1, hinv, hsat, map_smul, map_mul, map_mul, map_pow,
        (satakeEval_generators _ _ _ 0).2.2.2.2.1, (satakeEval_generators _ _ _ 0).2.2.2.2.2.1,
        (satakeEval_generators _ _ _ 0).2.2.2.2.2.2]
      simp only [inv_one, Units.val_one, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        satakeUnitP_val, smul_eq_mul]
      field_simp [hpq]
    have hZ : zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨-1, -1, -2⟩) =
        (p : K) ^ (3 : ℤ) * ((α0 : K)⁻¹ ^ 2 * (α1 : K)⁻¹ * (α2 : K)⁻¹) := by
      rw [zonalSphericalFun_eq]
      change satakeEval α0 α1 α2 (satakeTransform p (gsp4HeckeBasis p
        (cartanDomInvariant p (cartanCocharMat p vI.val)))) /
        (gsp4DoubleCosetVol p (cartanCocharMat p vI.val) : K) = _
      rw [hinv, hvol, hsat, Rat.cast_one, div_one, map_smul, map_mul, map_mul, map_pow,
        (satakeEval_generators _ _ _ 0).2.2.2.2.1, (satakeEval_generators _ _ _ 0).2.2.2.2.2.1,
        (satakeEval_generators _ _ _ 0).2.2.2.2.2.2, Algebra.smul_def, eq_ratCast]
      simp only [Units.val_inv_eq_inv_val]; push_cast; rfl
    have hfix : ∀ w : CartanWeyl,
        let β := satakeParamWeyl w α0 α1 α2
        ((β.1 ^ (-2 : ℤ) * β.2.1 ^ (-1 : ℤ) * β.2.2 ^ (-1 : ℤ) : Kˣ) : K) =
          (α0 : K)⁻¹ ^ 2 * (α1 : K)⁻¹ * (α2 : K)⁻¹ := fun w ↦ by
      cases w <;> simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
        zpow_neg, zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, Units.val_mul,
        Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val] <;>
        field_simp [h0z, h1z, h2z]
    rw [hZ]; unfold macdonaldSpherical
    simp_rw [hfix, ← Finset.sum_mul, hcCFunction_sum_weyl p α0 α1 α2 hreg]
    rw [show (p : K) ^ (-(2 * (-1 : ℤ) + -1)) = (p : K) ^ (3 : ℤ) by norm_num]
    field_simp [hWne]
  have hM_eq : ∀ v : CartanCochar, ∀ R : K,
      (∑ w : CartanWeyl,
        let β := satakeParamWeyl w α0 α1 α2
        hcCFunction p β.1 β.2.1 β.2.2 *
          ((β.1 ^ v.c * β.2.1 ^ v.a * β.2.2 ^ v.b : Kˣ) : K)) =
      R * (p : K) ^ (2 * v.a + v.b) * c2Poincare p →
      macdonaldSpherical p α0 α1 α2 v = R := fun v R hR ↦ by
    unfold macdonaldSpherical; rw [hR]
    have hpz : (p : K) ^ (-(2 * v.a + v.b)) * (p : K) ^ (2 * v.a + v.b) = 1 := by
      rw [← zpow_add₀ hp0, neg_add_cancel, zpow_zero]
    calc (p : K) ^ (-(2 * v.a + v.b)) / c2Poincare p *
          (R * (p : K) ^ (2 * v.a + v.b) * c2Poincare p)
        = R * ((p : K) ^ (-(2 * v.a + v.b)) * (p : K) ^ (2 * v.a + v.b)) *
          (c2Poincare p / c2Poincare p) := by ring
      _ = R := by rw [hpz, div_self hWne, mul_one, mul_one]
  have hc_forms := hcCFunction_weyl_forms p α0 α1 α2 hreg
  rcases hreg with ⟨h1, h2, h12, hm⟩
  set a1 : K := (α1 : K); set a2 : K := (α2 : K); set a0 : K := (α0 : K); set q : K := (p : K)⁻¹
  have hd1 : a1 - 1 ≠ 0 := sub_ne_zero.mpr h1
  have hd2 : a2 - 1 ≠ 0 := sub_ne_zero.mpr h2
  have hd12 : a1 - a2 ≠ 0 := sub_ne_zero.mpr h12
  have hdm : a1 * a2 - 1 ≠ 0 := sub_ne_zero.mpr hm
  let D : K := (a1 - a2) * (a2 - 1) * (a1 - 1) * (a1 * a2 - 1)
  have hD : D ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero hd12 hd2) hd1) hdm
  have hTp : macdonaldSpherical p α0 α1 α2 ⟨1, 1, 1⟩ =
      zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨1, 1, 1⟩) := by
    let vTp : CartanDomCochar := ⟨⟨1, 1, 1⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
    have hinv : cartanDomInvariant p (cartanCocharMat p vTp.val) = vTp :=
      (cartanDomInvariant_laws p 1).2.2.2.1 vTp
    have hsat : satakeTransform p (gsp4HeckeBasis p vTp) =
        satakeX0 ℚ * (1 + satakeX1 ℚ) * (1 + satakeX2 ℚ) := by
      have h := satakeTransform_Tp p; rwa [(gsp4Hecke_generators_eq p).2.2.1] at h
    have hvol : gsp4DoubleCosetVol p (cartanCocharMat p vTp.val) =
        ((p : ℚ) + 1) * ((p : ℚ) ^ 2 + 1) := by
      rw [(gsp4DoubleCosetVol_spec _).1, hinv, hsat, map_mul, map_mul, map_add, map_add, map_one,
        (satakeEval_generators _ _ _ 0).2.1, (satakeEval_generators _ _ _ 0).2.2.1,
        (satakeEval_generators _ _ _ 0).2.2.2.1]
      simp only [Units.val_one, Units.val_pow_eq_pow_val, satakeUnitP_val]; ring
    have hZ : zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨1, 1, 1⟩) =
        (a0 * (1 + a1) * (1 + a2)) / (((p : K) + 1) * ((p : K) ^ 2 + 1)) := by
      rw [zonalSphericalFun_eq]
      change satakeEval α0 α1 α2 (satakeTransform p (gsp4HeckeBasis p
        (cartanDomInvariant p (cartanCocharMat p vTp.val)))) /
        (gsp4DoubleCosetVol p (cartanCocharMat p vTp.val) : K) = _
      rw [hinv, hvol, hsat, map_mul, map_mul, map_add, map_add, map_one,
        (satakeEval_generators _ _ _ 0).2.1, (satakeEval_generators _ _ _ 0).2.2.1,
        (satakeEval_generators _ _ _ 0).2.2.2.1]
      push_cast; rfl
    rw [hZ]; refine hM_eq ⟨1, 1, 1⟩ _ ?_
    rw [cartanWeyl_sum_univ]
    simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0]
    rw [hc_forms.1, hc_forms.2.1, hc_forms.2.2.1, hc_forms.2.2.2.1, hc_forms.2.2.2.2.1,
      hc_forms.2.2.2.2.2.1, hc_forms.2.2.2.2.2.2.1, hc_forms.2.2.2.2.2.2.2, hW_eq]
    simp only [zpow_one, Units.val_mul, Units.val_inv_eq_inv_val]
    have hp1ne : (p : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
    have hp2ne : (p : K) ^ 2 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (p ^ 2)
    have h3z : (p : K) ^ (2 * (1 : ℤ) + 1) = (p : K) ^ 3 := by norm_num
    rw [h3z]; apply mul_right_cancel₀ hD
    dsimp only [D, q]; field_simp [hp0, hp1ne, hp2ne, h1z, h2z, hd1, hd2, hd12, hdm]; ring
  have hT1 : macdonaldSpherical p α0 α1 α2 ⟨2, 1, 2⟩ =
      zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨2, 1, 2⟩) := by
    let v1 : CartanDomCochar := ⟨⟨2, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
    have hinv : cartanDomInvariant p (cartanCocharMat p v1.val) = v1 :=
      (cartanDomInvariant_laws p 1).2.2.2.1 v1
    have hsat : satakeTransform p (gsp4HeckeBasis p v1) =
        ((p : ℚ) ^ (-1 : ℤ)) • (satakeX0 ℚ ^ 2 *
          (satakeX1 ℚ + satakeX2 ℚ + satakeX1 ℚ ^ 2 * satakeX2 ℚ +
            satakeX1 ℚ * satakeX2 ℚ ^ 2 +
            (1 - (p : ℚ) ^ (-2 : ℤ)) • (satakeX1 ℚ * satakeX2 ℚ))) := by
      have h := satakeTransform_T1p2 p; rwa [(gsp4Hecke_generators_eq p).2.2.2.1] at h
    have hvol : gsp4DoubleCosetVol p (cartanCocharMat p v1.val) =
        (p : ℚ) * ((p : ℚ) + 1) * ((p : ℚ) ^ 2 + 1) := by
      rw [(gsp4DoubleCosetVol_spec _).1, hinv, hsat]
      simp only [map_smul, map_mul, map_add, map_pow, (satakeEval_generators _ _ _ 0).2.1,
        (satakeEval_generators _ _ _ 0).2.2.1, (satakeEval_generators _ _ _ 0).2.2.2.1,
        Units.val_one, Units.val_pow_eq_pow_val, satakeUnitP_val, smul_eq_mul,
        show (-1 : ℤ) = -(1 : ℕ) from rfl, show (-2 : ℤ) = -(2 : ℕ) from rfl,
        zpow_neg, zpow_natCast]
      field_simp [hpq]; ring
    have hZ : zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨2, 1, 2⟩) =
        (q * (a0 ^ 2 * (a1 + a2 + a1 ^ 2 * a2 + a1 * a2 ^ 2 + (1 - q ^ 2) * (a1 * a2)))) /
          ((p : K) * ((p : K) + 1) * ((p : K) ^ 2 + 1)) := by
      rw [zonalSphericalFun_eq]
      change satakeEval α0 α1 α2 (satakeTransform p (gsp4HeckeBasis p
        (cartanDomInvariant p (cartanCocharMat p v1.val)))) /
        (gsp4DoubleCosetVol p (cartanCocharMat p v1.val) : K) = _
      rw [hinv, hvol, hsat]
      simp only [map_smul, map_mul, map_add, map_pow, (satakeEval_generators _ _ _ 0).2.1,
        (satakeEval_generators _ _ _ 0).2.2.1, (satakeEval_generators _ _ _ 0).2.2.2.1]
      simp only [Algebra.smul_def, eq_ratCast]
      dsimp only [q, a0, a1, a2]; push_cast
      rw [zpow_neg, zpow_one, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, inv_pow]
    rw [hZ]; refine hM_eq ⟨2, 1, 2⟩ _ ?_
    have hp1ne : (p : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
    have hp2ne : (p : K) ^ 2 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (p ^ 2)
    have h5z : (p : K) ^ (2 * (2 : ℤ) + 1) = (p : K) ^ 5 := by norm_num
    rw [h5z, cartanWeyl_sum_univ]
    simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0]
    rw [hc_forms.1, hc_forms.2.1, hc_forms.2.2.1, hc_forms.2.2.2.1, hc_forms.2.2.2.2.1,
      hc_forms.2.2.2.2.2.1, hc_forms.2.2.2.2.2.2.1, hc_forms.2.2.2.2.2.2.2, hW_eq]
    simp only [zpow_one, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    apply mul_right_cancel₀ hD
    dsimp only [D, q]; field_simp [hp0, hp1ne, hp2ne, h1z, h2z, hd1, hd2, hd12, hdm]; ring
  have hT0 : macdonaldSpherical p α0 α1 α2 ⟨2, 2, 2⟩ =
      zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨2, 2, 2⟩) := by
    let v0 : CartanDomCochar := ⟨⟨2, 2, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
    have hinv : cartanDomInvariant p (cartanCocharMat p v0.val) = v0 :=
      (cartanDomInvariant_laws p 1).2.2.2.1 v0
    have hsat : satakeTransform p (gsp4HeckeBasis p v0) =
        (satakeX0 ℚ * (1 + satakeX1 ℚ) * (1 + satakeX2 ℚ)) ^ 2 -
        ((p : ℚ) + 1) • satakeTransform p (gsp4HeckeT1p2 p) -
        (((p : ℚ) + 1) * ((p : ℚ) ^ 2 + 1)) • satakeTransform p (gsp4HeckeRp p) := by
      have h := satakeTransform_T0p2 p; rwa [(gsp4Hecke_generators_eq p).2.2.2.2] at h
    have hvol : gsp4DoubleCosetVol p (cartanCocharMat p v0.val) =
        (p : ℚ) ^ 3 * ((p : ℚ) + 1) * ((p : ℚ) ^ 2 + 1) := by
      rw [(gsp4DoubleCosetVol_spec _).1, hinv, hsat, satakeTransform_T1p2, (satakeTransform_Rp p).1]
      simp only [map_sub, map_smul, map_mul, map_add, map_pow, map_one,
        (satakeEval_generators _ _ _ 0).2.1, (satakeEval_generators _ _ _ 0).2.2.1,
        (satakeEval_generators _ _ _ 0).2.2.2.1, Units.val_one, Units.val_pow_eq_pow_val,
        satakeUnitP_val, smul_eq_mul, show (-1 : ℤ) = -(1 : ℕ) from rfl,
        show (-2 : ℤ) = -(2 : ℕ) from rfl, show (-3 : ℤ) = -(3 : ℕ) from rfl,
        zpow_neg, zpow_natCast]
      field_simp [hpq]; ring
    have hZ : zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨2, 2, 2⟩) =
        ((a0 * (1 + a1) * (1 + a2)) ^ 2 -
          ((p : K) + 1) * (q * (a0 ^ 2 * (a1 + a2 + a1 ^ 2 * a2 + a1 * a2 ^ 2 +
            (1 - q ^ 2) * (a1 * a2)))) -
          (((p : K) + 1) * ((p : K) ^ 2 + 1)) * (q ^ 3 * (a0 ^ 2 * a1 * a2))) /
          ((p : K) ^ 3 * ((p : K) + 1) * ((p : K) ^ 2 + 1)) := by
      rw [zonalSphericalFun_eq]
      change satakeEval α0 α1 α2 (satakeTransform p (gsp4HeckeBasis p
        (cartanDomInvariant p (cartanCocharMat p v0.val)))) /
        (gsp4DoubleCosetVol p (cartanCocharMat p v0.val) : K) = _
      rw [hinv, hvol, hsat, satakeTransform_T1p2, (satakeTransform_Rp p).1]
      simp only [map_sub, map_smul, map_mul, map_add, map_pow, map_one,
        (satakeEval_generators _ _ _ 0).2.1, (satakeEval_generators _ _ _ 0).2.2.1,
        (satakeEval_generators _ _ _ 0).2.2.2.1]
      simp only [Algebra.smul_def, eq_ratCast]
      dsimp only [q, a0, a1, a2]; push_cast
      rw [zpow_neg, zpow_one, zpow_neg, show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, inv_pow,
        zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast, inv_pow]
    rw [hZ]; refine hM_eq ⟨2, 2, 2⟩ _ ?_
    have hp1ne : (p : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero p
    have hp2ne : (p : K) ^ 2 + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (p ^ 2)
    have h6z : (p : K) ^ (2 * (2 : ℤ) + 2) = (p : K) ^ 6 := by norm_num
    rw [h6z, cartanWeyl_sum_univ]
    simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0]
    rw [hc_forms.1, hc_forms.2.1, hc_forms.2.2.1, hc_forms.2.2.2.1, hc_forms.2.2.2.2.1,
      hc_forms.2.2.2.2.2.1, hc_forms.2.2.2.2.2.2.1, hc_forms.2.2.2.2.2.2.2, hW_eq]
    simp only [show (2 : ℤ) = (2 : ℕ) from rfl, zpow_natCast, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val]
    apply mul_right_cancel₀ hD
    dsimp only [D, q]; field_simp [hp0, hp1ne, hp2ne, h1z, h2z, hd1, hd2, hd12, hdm]; ring
  exact ⟨h0, hRp, hRpInv, hTp, hT1, hT0⟩

end MacdonaldFormula

/-! ### 3. Spherical Plancherel Density for $\mathrm{GSp}_4(\mathbb{Q}_p)$ -/

section PlancherelDensity

/-- Rank-$1$ Plancherel factor $\frac{(1 - r)(1 - r^{-1})}{(1 - q r)(1 - q r^{-1})}$. -/
def plancherelRootFactor {K : Type*} [Field K] (q r : K) : K :=
  ((1 - r) * (1 - r⁻¹)) / ((1 - q * r) * (1 - q * r⁻¹))

/-- Spherical Plancherel density on the unramified unitary dual of $\mathrm{GSp}_4(\mathbb{Q}_p)$:
$\mu_{\mathrm{Pl}}(\alpha) = \frac{W_{C_2}(p^{-1})}{8}
\prod_{r \in \Phi^+} \frac{(1 - r)(1 - r^{-1})}{(1 - p^{-1} r)(1 - p^{-1} r^{-1})}$. -/
def sphericalPlancherelDensity (p : ℕ) {K : Type*} [Field K] (_α0 α1 α2 : Kˣ) : K :=
  c2Poincare p / 8 *
    (plancherelRootFactor (p : K)⁻¹ ((α1 : K) * (α2 : K)⁻¹) *
      plancherelRootFactor (p : K)⁻¹ (α2 : K) *
      plancherelRootFactor (p : K)⁻¹ (α1 : K) *
      plancherelRootFactor (p : K)⁻¹ ((α1 : K) * (α2 : K)))

/-- Identification of the spherical Plancherel density with
$W_{C_2}(p^{-1}) / \bigl(8\, c_p(\alpha)\, c_p(w_0 \cdot \alpha)\bigr)$ off the root walls. -/
theorem sphericalPlancherelDensity_eq_hcCFunction (p : ℕ) {K : Type*} [Field K]
    (α0 α1 α2 : Kˣ) (hreg : satakeRegularParam α1 α2)
    (hnum : ∀ r ∈ ([(α1 : K) * (α2 : K)⁻¹, (α2 : K), (α1 : K), (α1 : K) * (α2 : K)] : List K),
      1 - (p : K)⁻¹ * r ≠ 0 ∧ 1 - (p : K)⁻¹ * r⁻¹ ≠ 0) :
    sphericalPlancherelDensity p α0 α1 α2 =
      c2Poincare p /
        (8 * hcCFunction p α0 α1 α2 *
          let β := satakeParamWeyl .w0 α0 α1 α2
          hcCFunction p β.1 β.2.1 β.2.2) := by
  have hfac : ∀ r : K, r ≠ 0 → 1 - r ≠ 0 → 1 - r⁻¹ ≠ 0 →
      1 - (p : K)⁻¹ * r ≠ 0 → 1 - (p : K)⁻¹ * r⁻¹ ≠ 0 →
      plancherelRootFactor (p : K)⁻¹ r =
        (hcRootFactor (p : K)⁻¹ r * hcRootFactor (p : K)⁻¹ r⁻¹)⁻¹ := fun r _ h1 h2 h3 h4 ↦ by
    unfold plancherelRootFactor hcRootFactor; rw [inv_inv]; field_simp [h1, h2, h3, h4]
  have hreg' := hreg; rcases hreg' with ⟨h1, h2, h12, hm⟩
  have h1z : (α1 : K) ≠ 0 := α1.ne_zero; have h2z : (α2 : K) ≠ 0 := α2.ne_zero
  have hr_ne : ∀ r : K, r ≠ 0 → r ≠ 1 → 1 - r ≠ 0 ∧ 1 - r⁻¹ ≠ 0 := fun r _ hr1 ↦
    ⟨sub_ne_zero.mpr (Ne.symm hr1), sub_ne_zero.mpr (Ne.symm fun h ↦ hr1 (inv_eq_one.mp h))⟩
  have hr12 : (α1 : K) * (α2 : K)⁻¹ ≠ 1 := fun h ↦ h12 (by
    have := congrArg (· * (α2 : K)) h
    rwa [mul_assoc, inv_mul_cancel₀ h2z, mul_one, one_mul] at this)
  have e1 := hfac _ (mul_ne_zero h1z (inv_ne_zero h2z)) (hr_ne _ (mul_ne_zero h1z (inv_ne_zero h2z))
    hr12).1 (hr_ne _ (mul_ne_zero h1z (inv_ne_zero h2z)) hr12).2
    (hnum _ (by simp)).1 (hnum _ (by simp)).2
  have e2 := hfac _ h2z (hr_ne _ h2z h2).1 (hr_ne _ h2z h2).2
    (hnum _ (by simp)).1 (hnum _ (by simp)).2
  have e3 := hfac _ h1z (hr_ne _ h1z h1).1 (hr_ne _ h1z h1).2
    (hnum _ (by simp)).1 (hnum _ (by simp)).2
  have e4 := hfac _ (mul_ne_zero h1z h2z) (hr_ne _ (mul_ne_zero h1z h2z) hm).1
    (hr_ne _ (mul_ne_zero h1z h2z) hm).2 (hnum _ (by simp)).1 (hnum _ (by simp)).2
  unfold sphericalPlancherelDensity
  rw [e1, e2, e3, e4]
  dsimp only; rw [spw_w0]
  simp only [hcCFunction, Units.val_inv_eq_inv_val]
  rw [show ((α1 : K) * (α2 : K)⁻¹)⁻¹ = (α1 : K)⁻¹ * (α2 : K)⁻¹⁻¹ by rw [mul_inv, inv_inv, mul_comm],
    show ((α1 : K) * (α2 : K))⁻¹ = (α1 : K)⁻¹ * (α2 : K)⁻¹ by rw [mul_inv, mul_comm]]
  field_simp

/-- $W(C_2)$-invariance of the spherical Plancherel density. -/
theorem sphericalPlancherelDensity_weyl_invariant (p : ℕ) {K : Type*} [Field K]
    (w : CartanWeyl) (α0 α1 α2 : Kˣ) :
    let β := satakeParamWeyl w α0 α1 α2
    sphericalPlancherelDensity p β.1 β.2.1 β.2.2 =
      sphericalPlancherelDensity p α0 α1 α2 := by
  have hinv : ∀ (q r : K), plancherelRootFactor q r⁻¹ = plancherelRootFactor q r := fun q r ↦ by
    unfold plancherelRootFactor; rw [inv_inv]; ring
  cases w <;>
    simp only [spw_e, spw_s1, spw_s2, spw_s12, spw_s21, spw_s121, spw_s212, spw_w0,
      sphericalPlancherelDensity, Units.val_inv_eq_inv_val, inv_inv]
  · rw [show (α2 : K) * (α1 : K)⁻¹ = ((α1 : K) * (α2 : K)⁻¹)⁻¹ by rw [mul_inv, inv_inv, mul_comm],
      hinv (p : K)⁻¹ ((α1 : K) * (α2 : K)⁻¹), mul_comm (α2 : K) (α1 : K)]; ring
  · rw [hinv (p : K)⁻¹ (α2 : K)]; ring
  · rw [show (α2 : K) * (α1 : K)⁻¹ = ((α1 : K) * (α2 : K)⁻¹)⁻¹ by rw [mul_inv, inv_inv, mul_comm],
      hinv (p : K)⁻¹ ((α1 : K) * (α2 : K)⁻¹), hinv (p : K)⁻¹ (α1 : K), mul_comm (α2 : K) (α1 : K)]
    ring
  · rw [show (α2 : K)⁻¹ * (α1 : K)⁻¹ = ((α1 : K) * (α2 : K))⁻¹ by rw [mul_inv, mul_comm],
      hinv (p : K)⁻¹ ((α1 : K) * (α2 : K)), hinv (p : K)⁻¹ (α2 : K), mul_comm (α2 : K)⁻¹ (α1 : K)]
    ring
  · rw [show (α1 : K)⁻¹ * (α2 : K)⁻¹ = ((α1 : K) * (α2 : K))⁻¹ by rw [mul_inv],
      hinv (p : K)⁻¹ ((α1 : K) * (α2 : K)), hinv (p : K)⁻¹ (α1 : K),
      show (α1 : K)⁻¹ * (α2 : K) = ((α1 : K) * (α2 : K)⁻¹)⁻¹ by rw [mul_inv, inv_inv, mul_comm],
      hinv (p : K)⁻¹ ((α1 : K) * (α2 : K)⁻¹)]; ring
  · rw [show (α2 : K)⁻¹ * (α1 : K)⁻¹ = ((α1 : K) * (α2 : K))⁻¹ by rw [mul_inv, mul_comm],
      hinv (p : K)⁻¹ ((α1 : K) * (α2 : K)), hinv (p : K)⁻¹ (α1 : K), hinv (p : K)⁻¹ (α2 : K),
      mul_comm (α2 : K)⁻¹ (α1 : K)]; ring
  · rw [show (α1 : K)⁻¹ * (α2 : K) = ((α1 : K) * (α2 : K)⁻¹)⁻¹ by rw [mul_inv, inv_inv, mul_comm],
      hinv (p : K)⁻¹ ((α1 : K) * (α2 : K)⁻¹),
      show (α1 : K)⁻¹ * (α2 : K)⁻¹ = ((α1 : K) * (α2 : K))⁻¹ by rw [mul_inv],
      hinv (p : K)⁻¹ ((α1 : K) * (α2 : K)), hinv (p : K)⁻¹ (α1 : K), hinv (p : K)⁻¹ (α2 : K)]

/-- Exact real-valued positivity, wall-vanishing, and uniform upper bound for the spherical
Plancherel density on the unitary torus $\mathbb{T}^2$ ($\|\alpha_1\| = \|\alpha_2\| = 1$). -/
theorem sphericalPlancherelDensity_nonneg_pos_vanish (p : ℕ) [Fact p.Prime] (α0 α1 α2 : ℂˣ)
    (h1 : ‖(α1 : ℂ)‖ = 1) (h2 : ‖(α2 : ℂ)‖ = 1) :
    (sphericalPlancherelDensity p α0 α1 α2).im = 0 ∧
    0 ≤ (sphericalPlancherelDensity p α0 α1 α2).re ∧
    (0 < (sphericalPlancherelDensity p α0 α1 α2).re ↔ satakeRegularParam α1 α2) ∧
    (sphericalPlancherelDensity p α0 α1 α2).re ≤
      c2Poincare p / 8 * (2 / (1 - (p : ℝ)⁻¹)) ^ 8 := by
  have hp : p.Prime := Fact.out
  have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hpinv_lt : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp1
  have h1mp_pos : 0 < 1 - (p : ℝ)⁻¹ := sub_pos.mpr hpinv_lt
  have hfactor : ∀ r : ℂ, ‖r‖ = 1 →
      plancherelRootFactor (p : ℂ)⁻¹ r =
        ((‖1 - r‖ ^ 2 / ‖1 - ((p : ℝ)⁻¹ : ℂ) * r‖ ^ 2 : ℝ) : ℂ) ∧
      0 ≤ ‖1 - r‖ ^ 2 / ‖1 - ((p : ℝ)⁻¹ : ℂ) * r‖ ^ 2 ∧
      (0 < ‖1 - r‖ ^ 2 / ‖1 - ((p : ℝ)⁻¹ : ℂ) * r‖ ^ 2 ↔ r ≠ 1) ∧
      ‖1 - r‖ ^ 2 / ‖1 - ((p : ℝ)⁻¹ : ℂ) * r‖ ^ 2 ≤ (2 / (1 - (p : ℝ)⁻¹)) ^ 2 := by
    intro r hr
    have hrinv : r⁻¹ = star r := by
      have hm : r * star r = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hr]; norm_num
      exact (eq_inv_of_mul_eq_one_right hm).symm
    have hden_ge : 1 - (p : ℝ)⁻¹ ≤ ‖1 - ((p : ℝ)⁻¹ : ℂ) * r‖ := by
      have htri := norm_sub_norm_le (1 : ℂ) (((p : ℝ)⁻¹ : ℂ) * r)
      have hnorm_pr : ‖((p : ℝ)⁻¹ : ℂ) * r‖ = (p : ℝ)⁻¹ := by
        rw [norm_mul, hr, mul_one, norm_inv, Complex.norm_real, Real.norm_natCast]
      rw [norm_one, hnorm_pr] at htri; exact htri
    have hden_pos : 0 < ‖1 - ((p : ℝ)⁻¹ : ℂ) * r‖ := lt_of_lt_of_le h1mp_pos hden_ge
    have hnum_le : ‖1 - r‖ ≤ 2 := by
      calc ‖1 - r‖ ≤ ‖(1 : ℂ)‖ + ‖r‖ := norm_sub_le _ _
        _ = 2 := by rw [norm_one, hr]; norm_num
    have heq : plancherelRootFactor (p : ℂ)⁻¹ r =
        ((‖1 - r‖ ^ 2 / ‖1 - ((p : ℝ)⁻¹ : ℂ) * r‖ ^ 2 : ℝ) : ℂ) := by
      unfold plancherelRootFactor
      have hnum : (1 - r) * (1 - r⁻¹) = ((‖1 - r‖ ^ 2 : ℝ) : ℂ) := by
        rw [hrinv, show 1 - star r = star (1 - r) by simp, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      have hden : (1 - (p : ℂ)⁻¹ * r) * (1 - (p : ℂ)⁻¹ * r⁻¹) =
          ((‖1 - ((p : ℝ)⁻¹ : ℂ) * r‖ ^ 2 : ℝ) : ℂ) := by
        have hp_cast : ((p : ℂ)⁻¹) = ((p : ℝ)⁻¹ : ℂ) := by push_cast; rfl
        rw [hp_cast, hrinv, show 1 - ((p : ℝ)⁻¹ : ℂ) * star r =
          star (1 - ((p : ℝ)⁻¹ : ℂ) * r) by
            simp only [star_sub, star_one, star_mul', Complex.star_def, map_inv₀,
              Complex.conj_ofReal],
          Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hnum, hden, Complex.ofReal_div]
    refine ⟨heq, by positivity, ?_, ?_⟩
    · rw [div_pos_iff_of_pos_right (pow_pos hden_pos 2), sq_pos_iff, norm_ne_zero_iff,
        sub_ne_zero, ne_comm]
    · rw [div_pow]
      exact div_le_div₀ (by positivity) (pow_le_pow_left₀ (norm_nonneg _) hnum_le 2)
        (pow_pos h1mp_pos 2) (pow_le_pow_left₀ h1mp_pos.le hden_ge 2)
  have hn12 : ‖(α1 : ℂ) * (α2 : ℂ)⁻¹‖ = 1 := by rw [norm_mul, norm_inv, h1, h2]; norm_num
  have hnm : ‖(α1 : ℂ) * (α2 : ℂ)‖ = 1 := by rw [norm_mul, h1, h2]; norm_num
  have f1 := hfactor ((α1 : ℂ) * (α2 : ℂ)⁻¹) hn12
  have f2 := hfactor (α2 : ℂ) h2
  have f3 := hfactor (α1 : ℂ) h1
  have f4 := hfactor ((α1 : ℂ) * (α2 : ℂ)) hnm
  let x1 : ℝ := ‖1 - (α1 : ℂ) * (α2 : ℂ)⁻¹‖ ^ 2 /
    ‖1 - ((p : ℝ)⁻¹ : ℂ) * ((α1 : ℂ) * (α2 : ℂ)⁻¹)‖ ^ 2
  let x2 : ℝ := ‖1 - (α2 : ℂ)‖ ^ 2 / ‖1 - ((p : ℝ)⁻¹ : ℂ) * (α2 : ℂ)‖ ^ 2
  let x3 : ℝ := ‖1 - (α1 : ℂ)‖ ^ 2 / ‖1 - ((p : ℝ)⁻¹ : ℂ) * (α1 : ℂ)‖ ^ 2
  let x4 : ℝ := ‖1 - (α1 : ℂ) * (α2 : ℂ)‖ ^ 2 / ‖1 - ((p : ℝ)⁻¹ : ℂ) * ((α1 : ℂ) * (α2 : ℂ))‖ ^ 2
  have hreal : sphericalPlancherelDensity p α0 α1 α2 =
      ((c2Poincare p / 8 * (x1 * x2 * x3 * x4) : ℝ) : ℂ) := by
    unfold sphericalPlancherelDensity
    rw [f1.1, f2.1, f3.1, f4.1]
    have hW : (c2Poincare p : ℂ) = ((c2Poincare p : ℝ) : ℂ) := by
      unfold c2Poincare; push_cast; rfl
    rw [hW]; dsimp only [x1, x2, x3, x4]; push_cast; rfl
  have hWpos : (0 : ℝ) < c2Poincare p / 8 := by unfold c2Poincare; positivity
  rw [hreal, Complex.ofReal_im, Complex.ofReal_re]
  refine ⟨rfl, mul_nonneg hWpos.le (mul_nonneg (mul_nonneg (mul_nonneg f1.2.1 f2.2.1) f3.2.1)
    f4.2.1), ?_, ?_⟩
  · have hpos_iff : 0 < c2Poincare p / 8 * (x1 * x2 * x3 * x4) ↔
        0 < x1 ∧ 0 < x2 ∧ 0 < x3 ∧ 0 < x4 := by
      constructor
      · intro h
        have hp' : 0 < x1 * x2 * x3 * x4 := pos_of_mul_pos_right h hWpos.le
        have hx4 : 0 < x4 := lt_of_le_of_ne f4.2.1 fun he ↦ by
          rw [← he, mul_zero] at hp'; exact lt_irrefl _ hp'
        have hp3 : 0 < x1 * x2 * x3 := pos_of_mul_pos_left hp' f4.2.1
        have hx3 : 0 < x3 := lt_of_le_of_ne f3.2.1 fun he ↦ by
          rw [← he, mul_zero] at hp3; exact lt_irrefl _ hp3
        have hp2 : 0 < x1 * x2 := pos_of_mul_pos_left hp3 f3.2.1
        have hx2 : 0 < x2 := lt_of_le_of_ne f2.2.1 fun he ↦ by
          rw [← he, mul_zero] at hp2; exact lt_irrefl _ hp2
        have hx1 : 0 < x1 := pos_of_mul_pos_left hp2 f2.2.1
        exact ⟨hx1, hx2, hx3, hx4⟩
      · rintro ⟨h1', h2', h3', h4'⟩
        exact mul_pos hWpos (mul_pos (mul_pos (mul_pos h1' h2') h3') h4')
    rw [hpos_iff, f1.2.2.1, f2.2.2.1, f3.2.2.1, f4.2.2.1]
    unfold satakeRegularParam
    have h12_iff : (α1 : ℂ) * (α2 : ℂ)⁻¹ ≠ 1 ↔ (α1 : ℂ) ≠ (α2 : ℂ) := by
      constructor
      · intro h heq; exact h (by rw [heq, mul_inv_cancel₀ α2.ne_zero])
      · intro h heq; exact h (by
          have := congrArg (· * (α2 : ℂ)) heq
          rwa [mul_assoc, inv_mul_cancel₀ α2.ne_zero, mul_one, one_mul] at this)
    rw [h12_iff]; tauto
  · have hbound : x1 * x2 * x3 * x4 ≤ (2 / (1 - (p : ℝ)⁻¹)) ^ 8 := by
      have hM : 0 ≤ (2 / (1 - (p : ℝ)⁻¹)) ^ 2 := by positivity
      calc x1 * x2 * x3 * x4
          ≤ (2 / (1 - (p : ℝ)⁻¹)) ^ 2 * (2 / (1 - (p : ℝ)⁻¹)) ^ 2 *
            (2 / (1 - (p : ℝ)⁻¹)) ^ 2 * (2 / (1 - (p : ℝ)⁻¹)) ^ 2 :=
            mul_le_mul (mul_le_mul (mul_le_mul f1.2.2.2 f2.2.2.2 f2.2.1 hM) f3.2.2.2 f3.2.1
              (mul_nonneg hM hM)) f4.2.2.2 f4.2.1 (mul_nonneg (mul_nonneg hM hM) hM)
        _ = (2 / (1 - (p : ℝ)⁻¹)) ^ 8 := by ring
    exact mul_le_mul_of_nonneg_left hbound hWpos.le

end PlancherelDensity

/-! ### 4. Macdonald Positivity, Harish-Chandra $\Xi$-Function, and Tempered Boundedness -/

section PositivityAndTemperedBound

/-- Every Satake coefficient of a double-coset basis element $\mathbf{1}_{K_p t_v K_p}$ is
nonnegative. -/
theorem satakeCoeff_basis_nonneg {p : ℕ} [Fact p.Prime] (v : CartanDomCochar)
    (w : CartanCochar) : 0 ≤ satakeCoeff p (gsp4HeckeBasis p v) w := by
  have hp0 : (0 : ℚ) ≤ (p : ℚ) := by positivity
  rw [satakeCoeff_eq]
  refine mul_nonneg (zpow_nonneg hp0 _) (finsum_nonneg fun q ↦ ?_)
  by_cases h : cartanIwasawaCochar p q = w
  · simp only [h, ↓reduceIte]
    induction q using Quotient.inductionOn' with
    | h x =>
      rw [(gsp4HeckeCoset_spec _ x).1, gsp4HeckeBasis_apply]
      by_cases hx : cartanDomInvariant p x = v <;> simp [hx]
  · simp [h]

private lemma satakeEval_eq_support_sum {K : Type*} [Field K] [CharZero K] (α0 α1 α2 : Kˣ)
    (P : SatakeLaurent ℚ) :
    satakeEval α0 α1 α2 P =
      ∑ w ∈ P.coeff.support, (P.coeff w : K) * ((α0 ^ w.c * α1 ^ w.a * α2 ^ w.b : Kˣ) : K) := by
  have hdec : P = ∑ w ∈ P.coeff.support, AddMonoidAlgebra.single w (P.coeff w) := by
    apply AddMonoidAlgebra.ext; ext u
    rw [satakeLaurent_coeff_sum]
    simp only [AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finset.sum_ite_eq']
    by_cases h : u ∈ P.coeff.support
    · simp [h]
    · simp only [h, ↓reduceIte]
      exact Finsupp.notMem_support_iff.mp h
  conv_lhs => rw [hdec]
  rw [map_sum]
  refine Finset.sum_congr rfl fun w _ ↦ satakeEval_single α0 α1 α2 w (P.coeff w)

/-- Macdonald positivity: for positive real Satake parameters $\alpha_0, \alpha_1, \alpha_2 > 0$,
the zonal spherical function is strictly positive everywhere on $\mathrm{GSp}_4(\mathbb{Q}_p)$. -/
theorem macdonald_zonal_pos {p : ℕ} [Fact p.Prime] (α0 α1 α2 : ℝˣ)
    (h0 : 0 < (α0 : ℝ)) (h1 : 0 < (α1 : ℝ)) (h2 : 0 < (α2 : ℝ)) (g : CartanGSp4 ℚ_[p]) :
    0 < zonalSphericalFun p α0 α1 α2 g := by
  let v := cartanDomInvariant p g
  let P := satakeTransform p (gsp4HeckeBasis p v)
  have hvol_pos : (0 : ℝ) < (gsp4DoubleCosetVol p g : ℝ) := by
    have hq : (0 : ℚ) < gsp4DoubleCosetVol p g :=
      lt_of_lt_of_le zero_lt_one (gsp4DoubleCosetVol_spec g).2.1
    exact_mod_cast hq
  rw [zonalSphericalFun_eq]
  refine div_pos ?_ hvol_pos
  change 0 < satakeEval α0 α1 α2 P
  rw [satakeEval_eq_support_sum]
  have hv_mem : v.val ∈ P.coeff.support := by
    rw [Finsupp.mem_support_iff]
    dsimp only [P]; rw [satakeTransform_coeff, satakeCoeff_dom_leading]
    exact zpow_ne_zero _ (by exact_mod_cast (Fact.out : p.Prime).ne_zero)
  have hterm_nn : ∀ w ∈ P.coeff.support,
      0 ≤ (P.coeff w : ℝ) * ((α0 ^ w.c * α1 ^ w.a * α2 ^ w.b : ℝˣ) : ℝ) := fun w _ ↦ by
    have hc : (0 : ℝ) ≤ (P.coeff w : ℝ) := by
      dsimp only [P]; rw [satakeTransform_coeff]
      exact_mod_cast satakeCoeff_basis_nonneg v w
    refine mul_nonneg hc ?_
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
    exact mul_nonneg (mul_nonneg (zpow_nonneg h0.le _) (zpow_nonneg h1.le _))
      (zpow_nonneg h2.le _)
  have hv_pos : 0 < (P.coeff v.val : ℝ) *
      ((α0 ^ v.val.c * α1 ^ v.val.a * α2 ^ v.val.b : ℝˣ) : ℝ) := by
    have hc : (0 : ℝ) < (P.coeff v.val : ℝ) := by
      dsimp only [P]; rw [satakeTransform_coeff]
      have hq : (0 : ℚ) < satakeCoeff p (gsp4HeckeBasis p v) v.val := by
        rw [satakeCoeff_dom_leading]; exact zpow_pos (by exact_mod_cast (Fact.out : p.Prime).pos) _
      exact_mod_cast hq
    refine mul_pos hc ?_
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val]
    exact mul_pos (mul_pos (zpow_pos h0 _) (zpow_pos h1 _)) (zpow_pos h2 _)
  exact lt_of_lt_of_le hv_pos (Finset.single_le_sum hterm_nn hv_mem)

/-- Real unit $p^{3/2} = (\sqrt{p})^3 \in \mathbb{R}^\times$. -/
noncomputable def harishChandraUnit (p : ℕ) [Fact p.Prime] : ℝˣ :=
  Units.mk0 (Real.sqrt (p : ℝ) ^ 3)
    (pow_ne_zero 3 (Real.sqrt_ne_zero'.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)))

/-- Underlying real value of `harishChandraUnit p` is $(\sqrt{p})^3$. -/
@[simp]
theorem harishChandraUnit_val (p : ℕ) [Fact p.Prime] :
    ((harishChandraUnit p : ℝˣ) : ℝ) = Real.sqrt (p : ℝ) ^ 3 := by
  simp [harishChandraUnit]

/-- Harish-Chandra's spherical $\Xi$-function on $\mathrm{GSp}_4(\mathbb{Q}_p)$:
$\Xi_p(g) = \omega_{(p^{3/2}, 1, 1)}^{\mathrm{sph}}(g)$. -/
noncomputable def harishChandraXi (p : ℕ) [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) : ℝ :=
  zonalSphericalFun p (harishChandraUnit p) 1 1 g

/-- Normalization $\Xi_p(1) = 1$ at the identity element. -/
@[simp]
theorem harishChandraXi_one (p : ℕ) [Fact p.Prime] : harishChandraXi p 1 = 1 := by
  exact (zonalSphericalFun_biInv (harishChandraUnit p) 1 1).2

/-- Basic properties of $\Xi_p$: $K_p$-bi-invariance, $\Xi_p(1) = 1$, and strict positivity
everywhere on $\mathrm{GSp}_4(\mathbb{Q}_p)$. -/
theorem harishChandraXi_spec {p : ℕ} [Fact p.Prime] (g : CartanGSp4 ℚ_[p]) :
    (∀ k1, k1 ∈ cartanCompactSubgroup p → ∀ k2, k2 ∈ cartanCompactSubgroup p →
      harishChandraXi p (k1 * g * k2) = harishChandraXi p g) ∧
    harishChandraXi p 1 = 1 ∧
    0 < harishChandraXi p g := by
  have hu_pos : 0 < (harishChandraUnit p : ℝ) := by
    simp only [harishChandraUnit, Units.val_mk0]
    exact pow_pos (Real.sqrt_pos.mpr (by exact_mod_cast (Fact.out : p.Prime).pos)) 3
  exact ⟨fun k1 hk1 k2 hk2 ↦ (zonalSphericalFun_biInv _ 1 1).1 g k1 hk1 k2 hk2,
    (zonalSphericalFun_biInv _ 1 1).2, macdonald_zonal_pos _ 1 1 hu_pos zero_lt_one zero_lt_one g⟩

/-- Harish-Chandra / Macdonald uniform tempered bound: for any complex tempered Satake parameter
$(\alpha_0, \alpha_1, \alpha_2) \in (\mathbb{C}^\times)^3$ with $\|\alpha_0\| = p^{3/2}$ and
$\|\alpha_1\| = \|\alpha_2\| = 1$, and for **every** $g \in \mathrm{GSp}_4(\mathbb{Q}_p)$,
$\|\omega_\alpha^{\mathrm{sph}}(g)\| \le \Xi_p(g) \le 1$, with unit modulus on the center
$\|\omega_\alpha^{\mathrm{sph}}(p I_4)\| = 1$. -/
theorem zonalSphericalFun_tempered_bound {p : ℕ} [Fact p.Prime] (α0 α1 α2 : ℂˣ)
    (h0 : ‖(α0 : ℂ)‖ = Real.sqrt (p : ℝ) ^ 3) (h1 : ‖(α1 : ℂ)‖ = 1) (h2 : ‖(α2 : ℂ)‖ = 1)
    (g : CartanGSp4 ℚ_[p]) :
    ‖zonalSphericalFun p α0 α1 α2 g‖ ≤ harishChandraXi p g ∧
    harishChandraXi p g ≤ 1 ∧
    ‖zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨1, 1, 2⟩)‖ = 1 := by
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hsq_pos : (0 : ℝ) < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
  have hsq2 : Real.sqrt (p : ℝ) ^ 2 = (p : ℝ) := Real.sq_sqrt hp_pos.le
  let v := cartanDomInvariant p g
  let P := satakeTransform p (gsp4HeckeBasis p v)
  have hvol_pos : (0 : ℝ) < (gsp4DoubleCosetVol p g : ℝ) := by
    have hq : (0 : ℚ) < gsp4DoubleCosetVol p g :=
      lt_of_lt_of_le zero_lt_one (gsp4DoubleCosetVol_spec g).2.1
    exact_mod_cast hq
  have hbound1 : ‖zonalSphericalFun p α0 α1 α2 g‖ ≤ harishChandraXi p g := by
    unfold harishChandraXi; rw [zonalSphericalFun_eq, zonalSphericalFun_eq]
    rw [norm_div, show ‖((gsp4DoubleCosetVol p g : ℚ) : ℂ)‖ = (gsp4DoubleCosetVol p g : ℝ) by
      rw [show ((gsp4DoubleCosetVol p g : ℚ) : ℂ) = ((gsp4DoubleCosetVol p g : ℝ) : ℂ) by
        push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg hvol_pos.le]]
    refine div_le_div_of_nonneg_right ?_ hvol_pos.le
    change ‖satakeEval α0 α1 α2 P‖ ≤ satakeEval (harishChandraUnit p) 1 1 P
    rw [satakeEval_eq_support_sum, satakeEval_eq_support_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun w _ ↦ ?_)
    have hc_nn : (0 : ℝ) ≤ (P.coeff w : ℝ) := by
      dsimp only [P]; rw [satakeTransform_coeff]
      exact_mod_cast satakeCoeff_basis_nonneg v w
    rw [norm_mul, show ‖((P.coeff w : ℚ) : ℂ)‖ = (P.coeff w : ℝ) by
      rw [show ((P.coeff w : ℚ) : ℂ) = ((P.coeff w : ℝ) : ℂ) by push_cast; rfl,
        Complex.norm_real, Real.norm_of_nonneg hc_nn]]
    simp only [Units.val_mul, Units.val_zpow_eq_zpow_val, one_zpow, mul_one,
      norm_mul, norm_zpow, h0, h1, h2, harishChandraUnit, Units.val_mk0]
    exact le_rfl
  have hbound2 : harishChandraXi p g ≤ 1 := by
    unfold harishChandraXi; rw [zonalSphericalFun_eq]
    rw [div_le_one hvol_pos]
    let uP : ℝˣ := Units.mk0 (p : ℝ) hp_pos.ne'
    have hvol_ev : (gsp4DoubleCosetVol p g : ℝ) = satakeEval (1 : ℝˣ) (uP ^ 2) uP P := by
      have hq := (gsp4DoubleCosetVol_spec g).1
      rw [hq, satakeEval_eq_support_sum, satakeEval_eq_support_sum, Rat.cast_sum]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      dsimp only [P, v]
      simp only [Rat.cast_mul, Rat.cast_id, Rat.cast_one, Units.val_mul, Units.val_zpow_eq_zpow_val,
        Units.val_pow_eq_pow_val, Units.val_one, satakeUnitP_val, uP, Units.val_mk0, Rat.cast_zpow,
        Rat.cast_pow, Rat.cast_natCast]
    have hvol_w0 : (gsp4DoubleCosetVol p g : ℝ) =
        satakeEval (uP ^ 3) ((uP ^ 2)⁻¹) uP⁻¹ P := by
      have hinv := (satakeInvariantSubalgebra_mem_iff ℚ P).mp
        (satakeTransform_weyl_invariant p (gsp4HeckeBasis p v)) .w0
      have hact := satakeEval_weylAct (K := ℝ) .w0 (1 : ℝˣ) (uP ^ 2) uP P
      rw [hinv] at hact
      rw [hvol_ev, hact, spw_w0]
      have h0eq : (1 : ℝˣ) * uP ^ 2 * uP = uP ^ 3 := by ext; simp; ring
      rw [h0eq]
    have hsum_le : 2 * satakeEval (harishChandraUnit p) 1 1 P ≤
        satakeEval (1 : ℝˣ) (uP ^ 2) uP P + satakeEval (uP ^ 3) ((uP ^ 2)⁻¹) uP⁻¹ P := by
      rw [satakeEval_eq_support_sum, satakeEval_eq_support_sum, satakeEval_eq_support_sum,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun w _ ↦ ?_
      have hc_nn : (0 : ℝ) ≤ (P.coeff w : ℝ) := by
        dsimp only [P]; rw [satakeTransform_coeff]
        exact_mod_cast satakeCoeff_basis_nonneg v w
      let x : ℝ := Real.sqrt (p : ℝ) ^ (2 * w.a + w.b)
      let y : ℝ := Real.sqrt (p : ℝ) ^ (3 * w.c - (2 * w.a + w.b))
      have hx2 : x ^ 2 = ((1 ^ w.c * (uP ^ 2) ^ w.a * uP ^ w.b : ℝˣ) : ℝ) := by
        simp only [x, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
          one_zpow, one_mul, uP, Units.val_mk0]
        rw [← zpow_natCast (Real.sqrt (p : ℝ) ^ (2 * w.a + w.b)) 2, ← zpow_mul, mul_comm,
          zpow_mul, zpow_natCast, hsq2, ← zpow_natCast (p : ℝ) 2, ← zpow_mul,
          ← zpow_add₀ hp_pos.ne']
        congr 1
      have hy2 : y ^ 2 = (((uP ^ 3) ^ w.c * ((uP ^ 2)⁻¹) ^ w.a * uP⁻¹ ^ w.b : ℝˣ) : ℝ) := by
        simp only [y, Units.val_mul, Units.val_zpow_eq_zpow_val, Units.val_pow_eq_pow_val,
          Units.val_inv_eq_inv_val, uP, Units.val_mk0]
        rw [← zpow_natCast (Real.sqrt (p : ℝ) ^ (3 * w.c - (2 * w.a + w.b))) 2, ← zpow_mul,
          mul_comm, zpow_mul, zpow_natCast, hsq2, ← zpow_natCast (p : ℝ) 3, ← zpow_mul,
          inv_zpow, inv_zpow, ← zpow_neg, ← zpow_neg, ← zpow_natCast (p : ℝ) 2, ← zpow_mul,
          ← zpow_add₀ hp_pos.ne', ← zpow_add₀ hp_pos.ne']
        congr 1; ring
      have hxy : x * y = ((harishChandraUnit p ^ w.c * 1 ^ w.a * 1 ^ w.b : ℝˣ) : ℝ) := by
        simp only [x, y, Units.val_zpow_eq_zpow_val, one_zpow, mul_one, harishChandraUnit,
          Units.val_mk0]
        rw [← zpow_add₀ hsq_pos.ne', ← zpow_natCast (Real.sqrt (p : ℝ)) 3, ← zpow_mul]
        congr 1; ring
      rw [← hxy, ← hx2, ← hy2]
      have ham : 2 * (x * y) ≤ x ^ 2 + y ^ 2 := by nlinarith [sq_nonneg (x - y)]
      have := mul_le_mul_of_nonneg_left ham hc_nn
      linarith
    linarith
  have hcenter : ‖zonalSphericalFun p α0 α1 α2 (cartanCocharMat p ⟨1, 1, 2⟩)‖ = 1 := by
    let vRp : CartanDomCochar := ⟨⟨1, 1, 2⟩, (cartanIsDominant_iff _).mpr ⟨by simp, by simp⟩⟩
    have hinv : cartanDomInvariant p (cartanCocharMat p vRp.val) = vRp :=
      (cartanDomInvariant_laws p 1).2.2.2.1 vRp
    have hsat : satakeTransform p (gsp4HeckeBasis p vRp) =
        ((p : ℚ) ^ (-3 : ℤ)) • (satakeX0 ℚ ^ 2 * satakeX1 ℚ * satakeX2 ℚ) := by
      have h := (satakeTransform_Rp p).1; rwa [(gsp4Hecke_generators_eq p).1] at h
    have hvol : gsp4DoubleCosetVol p (cartanCocharMat p vRp.val) = 1 := by
      have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
      rw [(gsp4DoubleCosetVol_spec _).1, hinv, hsat, map_smul, map_mul, map_mul, map_pow,
        (satakeEval_generators _ _ _ 0).2.1, (satakeEval_generators _ _ _ 0).2.2.1,
        (satakeEval_generators _ _ _ 0).2.2.2.1]
      simp only [Units.val_one, Units.val_pow_eq_pow_val, satakeUnitP_val, smul_eq_mul]
      field_simp [hpq]
    rw [zonalSphericalFun_eq]
    change ‖satakeEval α0 α1 α2 (satakeTransform p (gsp4HeckeBasis p
      (cartanDomInvariant p (cartanCocharMat p vRp.val)))) /
      (gsp4DoubleCosetVol p (cartanCocharMat p vRp.val) : ℂ)‖ = 1
    rw [hinv, hvol, hsat, Rat.cast_one, div_one, map_smul, map_mul, map_mul, map_pow,
      (satakeEval_generators _ _ _ 0).2.1, (satakeEval_generators _ _ _ 0).2.2.1,
      (satakeEval_generators _ _ _ 0).2.2.2.1, Algebra.smul_def, eq_ratCast]
    rw [norm_mul, norm_mul, norm_mul, norm_pow, h0, h1, h2, mul_one, mul_one]
    have hpm : ‖(((p : ℚ) ^ (-3 : ℤ) : ℚ) : ℂ)‖ = ((p : ℝ) ^ 3)⁻¹ := by
      rw [show (((p : ℚ) ^ (-3 : ℤ) : ℚ) : ℂ) = ((((p : ℝ) ^ 3)⁻¹ : ℝ) : ℂ) by
        push_cast; rw [zpow_neg, show (3 : ℤ) = (3 : ℕ) from rfl, zpow_natCast],
        Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hpm, show (Real.sqrt (p : ℝ) ^ 3) ^ 2 = (Real.sqrt (p : ℝ) ^ 2) ^ 3 by ring, hsq2]
    exact inv_mul_cancel₀ (pow_ne_zero 3 hp_pos.ne')
  exact ⟨hbound1, hbound2, hcenter⟩

end PositivityAndTemperedBound

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
