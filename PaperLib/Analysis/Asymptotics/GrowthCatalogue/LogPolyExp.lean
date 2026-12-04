/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Order.Floor
import TauCeti.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Logarithmic, Polynomial, Exponential, and Factorial Growth Catalogue

This module provides a unified catalogue of classical asymptotic comparison theorems under
standard Lean axioms, complementing `Mathlib` (`Asymptotics.IsBigO.natCast_atTop`,
`Asymptotics.IsLittleO.natCast_atTop`, `Asymptotics.IsEquivalent.log`,
`isLittleO_log_rpow_rpow_atTop`, `isLittleO_rpow_exp_pos_mul_atTop`,
`isLittleO_abs_log_rpow_rpow_nhdsGT_zero`, `Polynomial.isEquivalent_cobounded_leading_monomial`,
`Polynomial.isEquivalent_atTop_lead`, `Polynomial.isEquivalent_atTop_div`,
`Polynomial.div_tendsto_atTop_leadingCoeff_div_of_degree_eq`,
`Polynomial.div_tendsto_atTop_zero_of_degree_lt`) and `TauCeti`
(`TauCeti.isLittleO_rpow_rpow_atTop`):

1. General eventually-nonnegative and norm sandwich criteria for `=O` and `=Θ`, discrete–continuous
   transfer between `atTop` on `ℝ` and `ℕ`, and logarithm preservation of asymptotic equivalence.
2. The real growth hierarchy at `+∞`:
   `(log (log x)) ^ a ≪ (log x) ^ b ≪ x ^ c ≪ exp (d * x ^ e)` and `x ^ a ≪ b ^ x` (`b > 1`),
   together with explicit non-asymptotic polylogarithmic-to-power dominance bounds.
3. The discrete factorial hierarchy on `ℕ`: `b ^ n, exp (d * n), n ^ a ≪ n! ≪ n ^ n`.
4. The dual right-hand growth hierarchy at `𝓝[>] 0` for powers, iterated logarithms, and
   stretched exponentials `exp (±d / x ^ e)`.
5. Leading-term asymptotic equivalences and `=Θ` bounds for polynomials and rational functions
   along `Bornology.cobounded 𝕜` (over any normed field `𝕜`) and along `atTop` on `ℝ` and `ℕ`.

## Main results

- **Sandwich, transfer, and logarithm of `~`**:
  `PaperLib.Asymptotics.GrowthCat.isBigO_of_eventually_le_mul`,
  `PaperLib.Asymptotics.GrowthCat.isTheta_of_eventually_sandwich`,
  `PaperLib.Asymptotics.GrowthCat.isTheta_of_eventually_norm_sandwich`,
  `PaperLib.Asymptotics.GrowthCat.isTheta_natCast_of_real`,
  `PaperLib.Asymptotics.GrowthCat.isEquivalent_natCast_of_real`,
  `PaperLib.Asymptotics.GrowthCat.isBigO_floor_of_nat`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_floor_of_nat`,
  `PaperLib.Asymptotics.GrowthCat.isTheta_floor_of_nat`,
  `PaperLib.Asymptotics.GrowthCat.isEquivalent_floor_of_nat`,
  `PaperLib.Asymptotics.GrowthCat.log_sub_log_tendsto_zero_of_isEquivalent`,
  `PaperLib.Asymptotics.GrowthCat.isEquivalent_log_of_isEquivalent`,
  `PaperLib.Asymptotics.GrowthCat.isEquivalent_log_of_isEquivalent_nhdsGT_zero`.
- **`atTop` growth hierarchy on `ℝ`**:
  `PaperLib.Asymptotics.GrowthCat.isLittleO_log_log_log_atTop`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_log_log_rpow_log_rpow_atTop`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_log_pow_rpow_atTop`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_log_rpow_pow_atTop`,
  `PaperLib.Asymptotics.GrowthCat.isBigO_rpow_rpow_atTop`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_rpow_mul_log_rpow_rpow_atTop`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_rpow_exp_mul_rpow_atTop`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_exp_mul_rpow_of_lt_coeff`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_exp_mul_rpow_of_lt_exp`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_rpow_base_rpow_atTop`.
- **Explicit non-asymptotic polylogarithmic-to-power bounds**:
  `PaperLib.Asymptotics.GrowthCat.exists_one_add_log_rpow_le`,
  `PaperLib.Asymptotics.GrowthCat.exists_nat_one_add_log_rpow_le`.
- **Discrete factorial hierarchy on `ℕ`**:
  `PaperLib.Asymptotics.GrowthCat.isLittleO_pow_factorial_atTop`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_exp_mul_factorial_atTop`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_rpow_factorial_atTop`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_factorial_pow_self_atTop`.
- **Right-hand `0⁺` growth hierarchy at `𝓝[>] 0`**:
  `PaperLib.Asymptotics.GrowthCat.isLittleO_rpow_rpow_nhdsGT_zero`,
  `PaperLib.Asymptotics.GrowthCat.isBigO_rpow_rpow_nhdsGT_zero`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_rpow_mul_abs_log_rpow_nhdsGT_zero`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_log_abs_log_rpow_abs_log_rpow_nhdsGT_zero`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_exp_neg_div_rpow_rpow_nhdsGT_zero`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_exp_neg_inv_rpow_nhdsGT_zero`,
  `PaperLib.Asymptotics.GrowthCat.isLittleO_rpow_exp_div_rpow_nhdsGT_zero`.
- **Polynomial and rational leading-term asymptotics**:
  `PaperLib.Asymptotics.GrowthCat.isEquivalent_poly_lead_nat`,
  `PaperLib.Asymptotics.GrowthCat.isEquivalent_poly_div_lead_cobounded`,
  `PaperLib.Asymptotics.GrowthCat.isTheta_poly_pow_atTop`.

## References

* [D. E. Knuth, *The Art of Computer Programming, Vol. 1: Fundamental Algorithms*][knuth1997]
  (1997), Addison-Wesley, Reading, MA, Section 1.2.11, ISBN 0-201-89683-4, Zbl 0895.68055.

## Tags

asymptotics, big-O, little-o, asymptotic equivalence, logarithm, exponential, factorial, polynomial
-/

public section

open Filter Asymptotics
open scoped Topology Asymptotics

namespace PaperLib.Asymptotics.GrowthCat

/-! ### Section 1: General Sandwich, `ℝ ↔ ℕ` Transfer, and Logarithm of `IsEquivalent` -/

/-- If `f` and `g` are eventually nonnegative along `l` and `f ≤ c * g` eventually with `0 ≤ c`,
then `f =O[l] g`. -/
theorem isBigO_of_eventually_le_mul {α : Type*} {l : Filter α} {f g : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ᶠ x in l, 0 ≤ f x) (hg : ∀ᶠ x in l, 0 ≤ g x)
    (h : ∀ᶠ x in l, f x ≤ c * g x) :
    f =O[l] g := by
  have hcg : f =O[l] fun x ↦ c * g x := by
    refine IsBigO.of_bound 1 ?_
    filter_upwards [hf, hg, h] with x hfx hgx hfg
    rw [one_mul, Real.norm_of_nonneg hfx, Real.norm_of_nonneg (mul_nonneg hc hgx)]
    exact hfg
  exact hcg.trans (isBigO_const_mul_self c g l)

/-- If `g` is eventually nonnegative and `c₁ * g ≤ f ≤ c₂ * g` eventually with `0 < c₁`,
then `f =Θ[l] g`. -/
theorem isTheta_of_eventually_sandwich {α : Type*} {l : Filter α} {f g : α → ℝ} {c₁ c₂ : ℝ}
    (hc₁ : 0 < c₁) (hg : ∀ᶠ x in l, 0 ≤ g x)
    (hlo : ∀ᶠ x in l, c₁ * g x ≤ f x) (hhi : ∀ᶠ x in l, f x ≤ c₂ * g x) :
    f =Θ[l] g := by
  have hf : ∀ᶠ x in l, 0 ≤ f x := by
    filter_upwards [hg, hlo] with x hgx hx
    exact (mul_nonneg hc₁.le hgx).trans hx
  refine ⟨IsBigO.of_bound c₂ ?_, IsBigO.of_bound c₁⁻¹ ?_⟩
  · filter_upwards [hf, hg, hhi] with x hfx hgx hx
    rwa [Real.norm_of_nonneg hfx, Real.norm_of_nonneg hgx]
  · filter_upwards [hf, hg, hlo] with x hfx hgx hx
    rw [Real.norm_of_nonneg hgx, Real.norm_of_nonneg hfx]
    exact (le_inv_mul_iff₀ hc₁).mpr hx

/-- If `c₁ * ‖g x‖ ≤ ‖f x‖ ≤ c₂ * ‖g x‖` eventually with `0 < c₁`, then `f =Θ[l] g`. -/
theorem isTheta_of_eventually_norm_sandwich {α E F : Type*} [Norm E] [Norm F] {l : Filter α}
    {f : α → E} {g : α → F} {c₁ c₂ : ℝ} (hc₁ : 0 < c₁)
    (hlo : ∀ᶠ x in l, c₁ * ‖g x‖ ≤ ‖f x‖) (hhi : ∀ᶠ x in l, ‖f x‖ ≤ c₂ * ‖g x‖) :
    f =Θ[l] g :=
  ⟨IsBigO.of_bound c₂ hhi,
    IsBigO.of_bound c₁⁻¹ (hlo.mono fun _ hx ↦ (le_inv_mul_iff₀ hc₁).mpr hx)⟩

/-- Restriction of `=Θ[atTop]` from `ℝ` to `ℕ` via `Nat.cast`. -/
theorem isTheta_natCast_of_real {E F : Type*} [Norm E] [Norm F] {f : ℝ → E} {g : ℝ → F}
    (h : f =Θ[atTop] g) :
    (fun n : ℕ ↦ f n) =Θ[atTop] (fun n : ℕ ↦ g n) :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

/-- Restriction of `~[atTop]` from `ℝ` to `ℕ` via `Nat.cast`. -/
theorem isEquivalent_natCast_of_real {E : Type*} [NormedAddCommGroup E] {f g : ℝ → E}
    (h : f ~[atTop] g) :
    (fun n : ℕ ↦ f n) ~[atTop] (fun n : ℕ ↦ g n) :=
  h.comp_tendsto tendsto_natCast_atTop_atTop

/-- Extension of `=O[atTop]` from `ℕ` to `ℝ` via `Nat.floor`. -/
theorem isBigO_floor_of_nat {E F : Type*} [Norm E] [Norm F] {f : ℕ → E} {g : ℕ → F}
    (h : f =O[atTop] g) :
    (fun x : ℝ ↦ f ⌊x⌋₊) =O[atTop] (fun x : ℝ ↦ g ⌊x⌋₊) :=
  h.comp_tendsto tendsto_nat_floor_atTop

/-- Extension of `=o[atTop]` from `ℕ` to `ℝ` via `Nat.floor`. -/
theorem isLittleO_floor_of_nat {E F : Type*} [Norm E] [Norm F] {f : ℕ → E} {g : ℕ → F}
    (h : f =o[atTop] g) :
    (fun x : ℝ ↦ f ⌊x⌋₊) =o[atTop] (fun x : ℝ ↦ g ⌊x⌋₊) :=
  h.comp_tendsto tendsto_nat_floor_atTop

/-- Extension of `=Θ[atTop]` from `ℕ` to `ℝ` via `Nat.floor`. -/
theorem isTheta_floor_of_nat {E F : Type*} [Norm E] [Norm F] {f : ℕ → E} {g : ℕ → F}
    (h : f =Θ[atTop] g) :
    (fun x : ℝ ↦ f ⌊x⌋₊) =Θ[atTop] (fun x : ℝ ↦ g ⌊x⌋₊) :=
  h.comp_tendsto tendsto_nat_floor_atTop

/-- Extension of `~[atTop]` from `ℕ` to `ℝ` via `Nat.floor`. -/
theorem isEquivalent_floor_of_nat {E : Type*} [NormedAddCommGroup E] {f g : ℕ → E}
    (h : f ~[atTop] g) :
    (fun x : ℝ ↦ f ⌊x⌋₊) ~[atTop] (fun x : ℝ ↦ g ⌊x⌋₊) :=
  h.comp_tendsto tendsto_nat_floor_atTop

/-- If `f ~[l] g` and `g` is eventually positive, then `log (f x) - log (g x) → 0` along `l`. -/
theorem log_sub_log_tendsto_zero_of_isEquivalent {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hfg : f ~[l] g) (hg : ∀ᶠ x in l, 0 < g x) :
    Tendsto (fun x ↦ Real.log (f x) - Real.log (g x)) l (𝓝 0) := by
  have hf : ∀ᶠ x in l, 0 < f x := hfg.eventually_pos hg
  have hdiv : Tendsto (f / g) l (𝓝 1) :=
    (isEquivalent_iff_tendsto_one (hg.mono fun _ h ↦ h.ne')).mp hfg
  have hlog : Tendsto (fun x ↦ Real.log (f x / g x)) l (𝓝 0) := by
    simpa only [Pi.div_apply, Real.log_one] using hdiv.log one_ne_zero
  refine hlog.congr' ?_
  filter_upwards [hf, hg] with x hfx hgx
  exact Real.log_div hfx.ne' hgx.ne'

/-- If `f ~[l] g`, `g` is eventually positive, and `|log (g x)| → ∞`, then
`log (f x) ~[l] log (g x)`. -/
theorem isEquivalent_log_of_isEquivalent {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hfg : f ~[l] g) (hg : ∀ᶠ x in l, 0 < g x)
    (hlog : Tendsto (fun x ↦ |Real.log (g x)|) l atTop) :
    (fun x ↦ Real.log (f x)) ~[l] (fun x ↦ Real.log (g x)) := by
  have hsub : (fun x ↦ Real.log (f x) - Real.log (g x)) =o[l] fun _ ↦ (1 : ℝ) :=
    (isLittleO_one_iff ℝ).mpr (log_sub_log_tendsto_zero_of_isEquivalent hfg hg)
  have hone : (fun _ ↦ (1 : ℝ)) =o[l] fun x ↦ Real.log (g x) :=
    (isLittleO_one_left_iff ℝ).mpr (by simpa only [Real.norm_eq_abs] using hlog)
  exact IsLittleO.isEquivalent (hsub.trans hone)

/-- If `f ~[l] g` and `g → 0⁺` along `l`, then `log (f x) ~[l] log (g x)`. -/
theorem isEquivalent_log_of_isEquivalent_nhdsGT_zero {α : Type*} {l : Filter α} {f g : α → ℝ}
    (hfg : f ~[l] g) (hg : Tendsto g l (𝓝[>] 0)) :
    (fun x ↦ Real.log (f x)) ~[l] (fun x ↦ Real.log (g x)) :=
  isEquivalent_log_of_isEquivalent hfg (hg.eventually self_mem_nhdsWithin)
    ((tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero).comp hg)

/-! ### Section 2: Real Growth Hierarchy at `+∞` -/

/-- Iterated logarithm is little-o of logarithm at `+∞`: `log (log x) = o(log x)`. -/
theorem isLittleO_log_log_log_atTop :
    (fun x : ℝ ↦ Real.log (Real.log x)) =o[atTop] Real.log :=
  Real.isLittleO_log_id_atTop.comp_tendsto Real.tendsto_log_atTop

/-- Any real power of `log (log x)` is little-o of any positive power of `log x` at `+∞`. -/
theorem isLittleO_log_log_rpow_log_rpow_atTop (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x : ℝ ↦ (Real.log (Real.log x)) ^ a) =o[atTop] (fun x : ℝ ↦ (Real.log x) ^ b) :=
  (_root_.isLittleO_log_rpow_rpow_atTop a hb).comp_tendsto Real.tendsto_log_atTop

/-- Any natural power of `log x` is little-o of any positive real power `x ^ b` at `+∞`. -/
theorem isLittleO_log_pow_rpow_atTop (k : ℕ) {b : ℝ} (hb : 0 < b) :
    (fun x : ℝ ↦ (Real.log x) ^ k) =o[atTop] (fun x : ℝ ↦ x ^ b) := by
  simpa only [Real.rpow_natCast] using _root_.isLittleO_log_rpow_rpow_atTop (k : ℝ) hb

/-- Any real power of `log x` is little-o of any positive natural power `x ^ k` at `+∞`. -/
theorem isLittleO_log_rpow_pow_atTop (a : ℝ) {k : ℕ} (hk : 0 < k) :
    (fun x : ℝ ↦ (Real.log x) ^ a) =o[atTop] (fun x : ℝ ↦ x ^ k) := by
  simpa only [Real.rpow_natCast] using
    _root_.isLittleO_log_rpow_rpow_atTop a (Nat.cast_pos.mpr hk)

/-- Weak comparison of real powers at `+∞`: if `a ≤ b`, then `x ^ a = O(x ^ b)`. -/
theorem isBigO_rpow_rpow_atTop {a b : ℝ} (hab : a ≤ b) :
    (fun x : ℝ ↦ x ^ a) =O[atTop] (fun x : ℝ ↦ x ^ b) := by
  rcases hab.eq_or_lt with rfl | h
  · exact isBigO_refl _ _
  · exact (TauCeti.isLittleO_rpow_rpow_atTop h).isBigO

/-- If `a < b`, then `x ^ a * (log x) ^ c = o(x ^ b)` at `+∞` for any real `c`. -/
theorem isLittleO_rpow_mul_log_rpow_rpow_atTop {a b : ℝ} (c : ℝ) (hab : a < b) :
    (fun x : ℝ ↦ x ^ a * (Real.log x) ^ c) =o[atTop] (fun x : ℝ ↦ x ^ b) := by
  have h1 : (fun x : ℝ ↦ x ^ a * (Real.log x) ^ c) =o[atTop]
      (fun x : ℝ ↦ x ^ a * x ^ (b - a)) :=
    (isBigO_refl (fun x : ℝ ↦ x ^ a) atTop).mul_isLittleO
      (_root_.isLittleO_log_rpow_rpow_atTop c (sub_pos.mpr hab))
  refine h1.congr' EventuallyEq.rfl ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  rw [← Real.rpow_add hx, add_sub_cancel]

/-- Any real power `x ^ a` is little-o of a stretched exponential `exp (d * x ^ e)` at `+∞`
whenever `0 < d` and `0 < e`. -/
theorem isLittleO_rpow_exp_mul_rpow_atTop (a : ℝ) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    (fun x : ℝ ↦ x ^ a) =o[atTop] (fun x : ℝ ↦ Real.exp (d * x ^ e)) := by
  have h1 := (isLittleO_rpow_exp_pos_mul_atTop (a / e) hd).comp_tendsto (tendsto_rpow_atTop he)
  refine h1.congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
  simp only [Function.comp_apply, ← Real.rpow_mul hx.le, mul_div_cancel₀ _ he.ne']

/-- Stretched exponentials with the same positive exponent `e` compare by their coefficients:
if `d₁ < d₂` and `0 < e`, then `exp (d₁ * x ^ e) = o(exp (d₂ * x ^ e))` at `+∞`. -/
theorem isLittleO_exp_mul_rpow_of_lt_coeff {d₁ d₂ e : ℝ} (hd : d₁ < d₂) (he : 0 < e) :
    (fun x : ℝ ↦ Real.exp (d₁ * x ^ e)) =o[atTop] (fun x : ℝ ↦ Real.exp (d₂ * x ^ e)) := by
  refine isLittleO_of_tendsto (fun _ h ↦ (Real.exp_ne_zero _ h).elim) ?_
  have htop : Tendsto (fun x : ℝ ↦ (d₂ - d₁) * x ^ e) atTop atTop :=
    (tendsto_rpow_atTop he).const_mul_atTop (sub_pos.mpr hd)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-((d₂ - d₁) * x ^ e))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)
  refine hexp.congr fun x ↦ ?_
  rw [← Real.exp_sub]
  congr 1
  ring

/-- Stretched exponentials with a strictly larger positive exponent dominate:
if `0 < d₂` and `0 ≤ e₁ < e₂`, then `exp (d₁ * x ^ e₁) = o(exp (d₂ * x ^ e₂))` at `+∞`. -/
theorem isLittleO_exp_mul_rpow_of_lt_exp {d₁ d₂ e₁ e₂ : ℝ} (hd₂ : 0 < d₂) (he₁ : 0 ≤ e₁)
    (he : e₁ < e₂) :
    (fun x : ℝ ↦ Real.exp (d₁ * x ^ e₁)) =o[atTop] (fun x : ℝ ↦ Real.exp (d₂ * x ^ e₂)) := by
  refine isLittleO_of_tendsto (fun _ h ↦ (Real.exp_ne_zero _ h).elim) ?_
  have he₂ : 0 < e₂ := he₁.trans_lt he
  have ho : (fun x : ℝ ↦ d₁ * x ^ e₁) =o[atTop] (fun x : ℝ ↦ d₂ * x ^ e₂) :=
    ((TauCeti.isLittleO_rpow_rpow_atTop he).const_mul_left d₁).const_mul_right hd₂.ne'
  have heq : (fun x : ℝ ↦ d₂ * x ^ e₂ - d₁ * x ^ e₁) ~[atTop] (fun x : ℝ ↦ d₂ * x ^ e₂) :=
    IsEquivalent.refl.sub_isLittleO ho
  have htop : Tendsto (fun x : ℝ ↦ d₂ * x ^ e₂ - d₁ * x ^ e₁) atTop atTop :=
    heq.symm.tendsto_atTop ((tendsto_rpow_atTop he₂).const_mul_atTop hd₂)
  have hexp : Tendsto (fun x : ℝ ↦ Real.exp (-(d₂ * x ^ e₂ - d₁ * x ^ e₁))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)
  refine hexp.congr fun x ↦ ?_
  rw [← Real.exp_sub]
  congr 1
  ring

/-- Any real power `x ^ a` is little-o of an exponential base `b ^ x` at `+∞` when `1 < b`. -/
theorem isLittleO_rpow_base_rpow_atTop (a : ℝ) {b : ℝ} (hb : 1 < b) :
    (fun x : ℝ ↦ x ^ a) =o[atTop] (fun x : ℝ ↦ b ^ x) := by
  have hbpos : 0 < b := zero_lt_one.trans hb
  refine (isLittleO_rpow_exp_pos_mul_atTop a (Real.log_pos hb)).congr' EventuallyEq.rfl ?_
  exact Eventually.of_forall fun x ↦ (Real.rpow_def_of_pos hbpos x).symm

/-! #### Explicit Non-Asymptotic Polylogarithmic-to-Power Bounds -/

/-- Explicit polylogarithmic-to-power upper bound: for every `K ≥ 0` and `η > 0`, there
exists `C > 0` such that `(1 + Real.log x) ^ K ≤ C * x ^ η` for all `x ≥ 1`. -/
theorem exists_one_add_log_rpow_le {K η : ℝ} (hK : 0 ≤ K) (hη : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ K ≤ C * x ^ η := by
  rcases hK.eq_or_lt with rfl | hK_pos
  · refine ⟨1, one_pos, fun x hx ↦ ?_⟩
    simpa only [Real.rpow_zero, one_mul] using Real.one_le_rpow hx hη.le
  · let α : ℝ := min 1 (η / K)
    have hα_pos : 0 < α := lt_min one_pos (div_pos hη hK_pos)
    have hα_le_one : α ≤ 1 := min_le_left 1 (η / K)
    have hαK_le_η : α * K ≤ η := (le_div_iff₀ hK_pos).mp (min_le_right 1 (η / K))
    refine ⟨(α⁻¹) ^ K, Real.rpow_pos_of_pos (inv_pos.mpr hα_pos) K, fun x hx ↦ ?_⟩
    have hx_pos : 0 < x := zero_lt_one.trans_le hx
    have hlog_nonneg : 0 ≤ 1 + Real.log x := by
      linarith [Real.log_nonneg hx]
    have hexp : α * (1 + Real.log x) ≤ x ^ α := by
      calc
        α * (1 + Real.log x) = α + α * Real.log x := by ring
        _ ≤ 1 + α * Real.log x := by gcongr
        _ = α * Real.log x + 1 := add_comm _ _
        _ ≤ Real.exp (α * Real.log x) := Real.add_one_le_exp _
        _ = x ^ α := by rw [Real.rpow_def_of_pos hx_pos, mul_comm]
    have hrpow : (α * (1 + Real.log x)) ^ K ≤ (x ^ α) ^ K :=
      Real.rpow_le_rpow (mul_nonneg hα_pos.le hlog_nonneg) hexp hK_pos.le
    have hpow_le : α ^ K * (1 + Real.log x) ^ K ≤ x ^ η := by
      calc
        α ^ K * (1 + Real.log x) ^ K = (α * (1 + Real.log x)) ^ K :=
          (Real.mul_rpow hα_pos.le hlog_nonneg).symm
        _ ≤ (x ^ α) ^ K := hrpow
        _ = x ^ (α * K) := (Real.rpow_mul hx_pos.le α K).symm
        _ ≤ x ^ η := Real.rpow_le_rpow_of_exponent_le hx hαK_le_η
    calc
      (1 + Real.log x) ^ K = ((α⁻¹) ^ K * α ^ K) * (1 + Real.log x) ^ K := by
        rw [← Real.mul_rpow (inv_pos.mpr hα_pos).le hα_pos.le, inv_mul_cancel₀ hα_pos.ne',
          Real.one_rpow, one_mul]
      _ = (α⁻¹) ^ K * (α ^ K * (1 + Real.log x) ^ K) := mul_assoc _ _ _
      _ ≤ (α⁻¹) ^ K * x ^ η :=
        mul_le_mul_of_nonneg_left hpow_le (Real.rpow_nonneg (inv_pos.mpr hα_pos).le K)

/-- Effective integer threshold for polylogarithmic-to-power dominance: for every `E ≥ 0`
and `η > 0`, there exists `N₀ ≥ 2` such that
`(1 + Real.log (N : ℝ)) ^ E ≤ (N : ℝ) ^ η` for all `N ≥ N₀`. -/
theorem exists_nat_one_add_log_rpow_le {E η : ℝ} (hE : 0 ≤ E) (hη : 0 < η) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N → (1 + Real.log (N : ℝ)) ^ E ≤ (N : ℝ) ^ η := by
  obtain ⟨C, hC_pos, hC⟩ := exists_one_add_log_rpow_le hE (half_pos hη)
  refine ⟨max 2 (⌈C ^ (2 / η)⌉₊ + 1), le_max_left _ _, fun N hN ↦ ?_⟩
  have h2N : (2 : ℝ) ≤ (N : ℝ) := by
    exact_mod_cast (le_max_left 2 (⌈C ^ (2 / η)⌉₊ + 1)).trans hN
  have h1N : (1 : ℝ) ≤ (N : ℝ) := one_le_two.trans h2N
  have hN_pos : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le h1N
  have hceil_le : C ^ (2 / η) ≤ (N : ℝ) := by
    have hnat : ⌈C ^ (2 / η)⌉₊ ≤ N :=
      (Nat.le_succ _).trans ((le_max_right 2 _).trans hN)
    exact (Nat.le_ceil _).trans (by exact_mod_cast hnat)
  have hC_le : C ≤ (N : ℝ) ^ (η / 2) := by
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hC_pos.le _) hceil_le (half_pos hη).le
    have hexp : (2 / η) * (η / 2) = 1 := by
      field_simp
    rwa [← Real.rpow_mul hC_pos.le, hexp, Real.rpow_one] at hpow
  calc
    (1 + Real.log (N : ℝ)) ^ E ≤ C * (N : ℝ) ^ (η / 2) := hC (N : ℝ) h1N
    _ ≤ (N : ℝ) ^ (η / 2) * (N : ℝ) ^ (η / 2) :=
      mul_le_mul_of_nonneg_right hC_le (Real.rpow_nonneg hN_pos.le _)
    _ = (N : ℝ) ^ (η / 2 + η / 2) := (Real.rpow_add hN_pos _ _).symm
    _ = (N : ℝ) ^ η := by rw [add_halves]

/-! ### Section 3: Discrete Factorial Hierarchy on `ℕ` -/

/-- Any exponential sequence `b ^ n` is little-o of `n!` as `n → ∞`. -/
theorem isLittleO_pow_factorial_atTop (b : ℝ) :
    (fun n : ℕ ↦ b ^ n) =o[atTop] (fun n : ℕ ↦ (n.factorial : ℝ)) :=
  isLittleO_of_tendsto (fun n h ↦ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n) h).elim)
    (FloorSemiring.tendsto_pow_div_factorial_atTop b)

/-- For any real `d`, `exp (d * n) = o(n!)` as `n → ∞`. -/
theorem isLittleO_exp_mul_factorial_atTop (d : ℝ) :
    (fun n : ℕ ↦ Real.exp (d * (n : ℝ))) =o[atTop] (fun n : ℕ ↦ (n.factorial : ℝ)) := by
  refine (isLittleO_pow_factorial_atTop (Real.exp d)).congr' ?_ EventuallyEq.rfl
  exact Eventually.of_forall fun n ↦ by simp only [← Real.exp_nat_mul, mul_comm]

/-- For any real `a`, `n ^ a = o(n!)` as `n → ∞`. -/
theorem isLittleO_rpow_factorial_atTop (a : ℝ) :
    (fun n : ℕ ↦ (n : ℝ) ^ a) =o[atTop] (fun n : ℕ ↦ (n.factorial : ℝ)) :=
  (isLittleO_rpow_exp_pos_mul_atTop a one_pos).natCast_atTop.trans
    (isLittleO_exp_mul_factorial_atTop 1)

/-- The factorial is little-o of the self-power: `n! = o(n ^ n)` as `n → ∞`. -/
theorem isLittleO_factorial_pow_self_atTop :
    (fun n : ℕ ↦ (n.factorial : ℝ)) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ n) := by
  refine isLittleO_of_tendsto' ?_ tendsto_factorial_div_pow_self_atTop
  filter_upwards [eventually_gt_atTop 0] with n hn h
  exact (pow_ne_zero n (Nat.cast_ne_zero.mpr hn.ne') h).elim

/-! ### Section 4: Right-Hand `0⁺` Hierarchy at `𝓝[>] 0` -/

/-- Strict comparison of real powers at `0⁺`: if `b < a`, then `x ^ a = o(x ^ b)` as `x → 0⁺`. -/
theorem isLittleO_rpow_rpow_nhdsGT_zero {a b : ℝ} (hab : b < a) :
    (fun x : ℝ ↦ x ^ a) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ b) := by
  have h1 := (TauCeti.isLittleO_rpow_rpow_atTop (neg_lt_neg hab)).comp_tendsto
    tendsto_inv_nhdsGT_zero
  refine h1.congr' ?_ ?_ <;>
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Function.comp_apply, Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]

/-- Weak comparison of real powers at `0⁺`: if `b ≤ a`, then `x ^ a = O(x ^ b)` as `x → 0⁺`. -/
theorem isBigO_rpow_rpow_nhdsGT_zero {a b : ℝ} (hab : b ≤ a) :
    (fun x : ℝ ↦ x ^ a) =O[𝓝[>] 0] (fun x : ℝ ↦ x ^ b) := by
  rcases hab.eq_or_lt with rfl | h
  · exact isBigO_refl _ _
  · exact (isLittleO_rpow_rpow_nhdsGT_zero h).isBigO

/-- If `b < a`, then `x ^ a * |log x| ^ c = o(x ^ b)` as `x → 0⁺` for any real `c`. -/
theorem isLittleO_rpow_mul_abs_log_rpow_nhdsGT_zero {a b : ℝ} (c : ℝ) (hab : b < a) :
    (fun x : ℝ ↦ x ^ a * |Real.log x| ^ c) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ b) := by
  have h1 : (fun x : ℝ ↦ x ^ a * |Real.log x| ^ c) =o[𝓝[>] 0]
      (fun x : ℝ ↦ x ^ a * x ^ (b - a)) :=
    (isBigO_refl (fun x : ℝ ↦ x ^ a) (𝓝[>] 0)).mul_isLittleO
      (_root_.isLittleO_abs_log_rpow_rpow_nhdsGT_zero c (sub_neg.mpr hab))
  refine h1.congr' EventuallyEq.rfl ?_
  filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
  rw [← Real.rpow_add hx, add_sub_cancel]

/-- Any real power of `log |log x|` is little-o of any positive power of `|log x|` as `x → 0⁺`. -/
theorem isLittleO_log_abs_log_rpow_abs_log_rpow_nhdsGT_zero (a : ℝ) {b : ℝ} (hb : 0 < b) :
    (fun x : ℝ ↦ (Real.log |Real.log x|) ^ a) =o[𝓝[>] 0] (fun x : ℝ ↦ |Real.log x| ^ b) :=
  (_root_.isLittleO_log_rpow_rpow_atTop a hb).comp_tendsto
    (tendsto_abs_atBot_atTop.comp Real.tendsto_log_nhdsGT_zero)

/-- Stretched exponential decay dominates every power at `0⁺`: if `0 < d` and `0 < e`, then
`exp (-d / x ^ e) = o(x ^ a)` as `x → 0⁺`. -/
theorem isLittleO_exp_neg_div_rpow_rpow_nhdsGT_zero (a : ℝ) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    (fun x : ℝ ↦ Real.exp (-d / x ^ e)) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ a) := by
  refine isLittleO_of_tendsto' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x) h
    exact ((Real.rpow_pos_of_pos hx a).ne' h).elim
  · have hlim : Tendsto (fun x : ℝ ↦ (x⁻¹) ^ a / Real.exp (d * (x⁻¹) ^ e)) (𝓝[>] 0) (𝓝 0) :=
      (isLittleO_rpow_exp_mul_rpow_atTop a hd he).tendsto_div_nhds_zero.comp
        tendsto_inv_nhdsGT_zero
    refine hlim.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    rw [Real.inv_rpow hx.le, Real.inv_rpow hx.le, ← div_eq_mul_inv, neg_div, Real.exp_neg,
      div_eq_mul_inv, mul_comm, ← div_eq_mul_inv]

/-- Exponential decay `exp (-d / x)` dominates every power `x ^ a` as `x → 0⁺` when `0 < d`. -/
theorem isLittleO_exp_neg_inv_rpow_nhdsGT_zero (a : ℝ) {d : ℝ} (hd : 0 < d) :
    (fun x : ℝ ↦ Real.exp (-d / x)) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ a) := by
  simpa only [Real.rpow_one] using isLittleO_exp_neg_div_rpow_rpow_nhdsGT_zero a hd one_pos

/-- Stretched exponential blow-up dominates every power at `0⁺`: if `0 < d` and `0 < e`, then
`x ^ a = o(exp (d / x ^ e))` as `x → 0⁺`. -/
theorem isLittleO_rpow_exp_div_rpow_nhdsGT_zero (a : ℝ) {d e : ℝ} (hd : 0 < d) (he : 0 < e) :
    (fun x : ℝ ↦ x ^ a) =o[𝓝[>] 0] (fun x : ℝ ↦ Real.exp (d / x ^ e)) := by
  have h1 := (isLittleO_rpow_exp_mul_rpow_atTop (-a) hd he).comp_tendsto tendsto_inv_nhdsGT_zero
  refine h1.congr' ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Function.comp_apply, Real.inv_rpow hx.le, Real.rpow_neg hx.le, inv_inv]
  · filter_upwards [self_mem_nhdsWithin] with x (hx : 0 < x)
    simp only [Function.comp_apply, Real.inv_rpow hx.le, div_eq_mul_inv]

/-! ### Section 5: Polynomial and Rational Leading-Term Extensions -/

/-- A real polynomial evaluated at natural numbers is asymptotically equivalent to its leading
monomial at `+∞`. -/
theorem isEquivalent_poly_lead_nat (p : Polynomial ℝ) :
    (fun n : ℕ ↦ p.eval (n : ℝ)) ~[atTop]
      (fun n : ℕ ↦ p.leadingCoeff * (n : ℝ) ^ p.natDegree) :=
  isEquivalent_natCast_of_real (Polynomial.isEquivalent_atTop_lead p)

/-- Over any normed field `𝕜`, the quotient of two polynomials is asymptotically equivalent to the
quotient of their leading monomials along `Bornology.cobounded 𝕜`. -/
theorem isEquivalent_poly_div_lead_cobounded {𝕜 : Type*} [NormedField 𝕜] (p q : Polynomial 𝕜) :
    (fun x : 𝕜 ↦ p.eval x / q.eval x) ~[Bornology.cobounded 𝕜]
      (fun x : 𝕜 ↦ (p.leadingCoeff / q.leadingCoeff) * x ^ ((p.natDegree : ℤ) - q.natDegree)) := by
  have hdiv := (Polynomial.isEquivalent_cobounded_leading_monomial (P := p)).div
    (Polynomial.isEquivalent_cobounded_leading_monomial (P := q))
  refine hdiv.trans_eventuallyEq ?_
  filter_upwards [Bornology.eventually_ne_cobounded (0 : 𝕜)] with x hx
  simp only [Pi.div_apply, mul_div_mul_comm, zpow_sub₀ hx, zpow_natCast]

/-- A nonzero real polynomial is `=Θ[atTop]` to `x ^ p.natDegree`. -/
theorem isTheta_poly_pow_atTop (p : Polynomial ℝ) (hp : p ≠ 0) :
    (fun x : ℝ ↦ p.eval x) =Θ[atTop] (fun x : ℝ ↦ x ^ p.natDegree) :=
  (Polynomial.isEquivalent_atTop_lead p).isTheta.trans
    ((isTheta_const_mul_left (Polynomial.leadingCoeff_ne_zero.mpr hp)).mpr (isTheta_refl _ _))

-- Non-vacuity sanity witnesses across the logarithmic, factorial, `0⁺`, and polynomial scales.
example : (fun x : ℝ ↦ Real.log x ^ (2 : ℕ)) =o[atTop] (fun x : ℝ ↦ x ^ (1 : ℝ)) :=
  isLittleO_log_pow_rpow_atTop 2 one_pos

example :
    ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x → (1 + Real.log x) ^ (2 : ℝ) ≤ C * x ^ (1 / 2 : ℝ) :=
  exists_one_add_log_rpow_le zero_le_two (half_pos one_pos)

example :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      (1 + Real.log (N : ℝ)) ^ (3 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) :=
  exists_nat_one_add_log_rpow_le (by norm_num) (half_pos one_pos)

example : (fun n : ℕ ↦ (n : ℝ) ^ (3 : ℝ)) =o[atTop] (fun n : ℕ ↦ (n.factorial : ℝ)) :=
  isLittleO_rpow_factorial_atTop 3

example : (fun x : ℝ ↦ Real.exp (-1 / x)) =o[𝓝[>] 0] (fun x : ℝ ↦ x ^ (5 : ℝ)) :=
  isLittleO_exp_neg_inv_rpow_nhdsGT_zero 5 one_pos

example : (fun x : ℝ ↦ (Polynomial.X ^ 2 + 1 : Polynomial ℝ).eval x) =Θ[atTop]
    (fun x : ℝ ↦ x ^ (2 : ℕ)) := by
  have hne : (Polynomial.X ^ 2 + 1 : Polynomial ℝ) ≠ 0 := fun h ↦ by
    simpa using congrArg (Polynomial.eval (0 : ℝ)) h
  have hdeg : (Polynomial.X ^ 2 + 1 : Polynomial ℝ).natDegree = 2 := by
    simpa only [map_one] using
      Polynomial.natDegree_X_pow_add_C (n := 2) (r := (1 : ℝ))
  simpa only [hdeg] using isTheta_poly_pow_atTop (Polynomial.X ^ 2 + 1) hne

end PaperLib.Asymptotics.GrowthCat
