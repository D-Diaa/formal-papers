/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.Automorphic.SiegelThreefold.SiegelShintaniBase

import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Andrianov Rationality Theorem and Andrianov--Shintani Local Euler Factors for $\mathrm{GSp}_4$

Proves Andrianov's Rationality Theorem, the explicit $4$-term linear recurrence among the integral
Hecke operators $T(p^k)$, and the Andrianov--Shintani relation linking spinor Euler factors to
Shintani Whittaker values and local Siegel Fourier--Bessel generating series unconditionally under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):
1. **Andrianov's Rationality Theorem**: in $\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p),
   K_p)\llbracket X \rrbracket$,
   $\bigl(\sum_{k \ge 0} T(p^k) X^k\bigr) \cdot Q_p^{\mathrm{spin}}(X) = 1 - p^2 R_p X^2$.
2. Explicit $4$-term linear recurrence among $T(p^k)$ for all $k \ge 4$ (with $k = 2, 3$).
3. The **Andrianov--Shintani relation** expressing Hecke eigenvalues $\lambda_\alpha(p^k)$ via
   Shintani Whittaker values $W_\alpha^{\mathrm{CS}}(k, k, k)$ and proving the local Siegel
   Fourier--Bessel rationality formula
   $\bigl(\sum_{k \ge 0} a(p^k S) X^k\bigr) Q^{\mathrm{spin}}(\alpha; X) =
   a_0 (1 - \varepsilon p^{-1} \alpha_0^2 \alpha_1 \alpha_2 X^2)$.

## Main definitions

* `andrianovHeckeSeries`, `heckeSpinorEigenvalue`, `andrianovBesselCoeff`.

## Main results

* `andrianov_rationality`, `andrianov_recurrence`, `andrianov_eigenvalue_series`,
  `andrianov_shintani_whittaker_hecke`, `andrianov_fourier_euler_factor`.

## References

* A. N. Andrianov, *Euler products corresponding to Siegel modular forms of genus $2$*,
  Russian Math. Surveys **29** (1974), no. 3, 45--116, doi:10.1070/rm1974v029n03abeh001285.
* A. N. Andrianov, *Quadratic Forms and Hecke Operators*, Grundlehren Math. Wiss. **286**,
  Springer, 1987, doi:10.1007/978-3-642-70341-6.
* T. Shintani, *On an explicit formula for class-$1$ ``Whittaker functions'' on $\mathrm{GL}_n$
  over $\mathfrak{P}$-adic fields*, Proc. Japan Acad. **52** (1976), no. 4, 180--182,
  doi:10.3792/pja/1195518347.

## Tags

Andrianov rationality theorem, Hecke power series, spinor Euler factor, Bessel series, GSp(4)
-/

public section

open Finset
open scoped BigOperators

namespace PaperLib.NumberTheory.Automorphic.SiegelThreefold

/-! ### 1. Andrianov's Rationality Theorem and $4$-Term Recurrence -/

section AndrianovRationality

/-- Formal Hecke power series $\sum_{k \ge 0} T(p^k) X^k \in
\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)\llbracket X \rrbracket$. -/
noncomputable def andrianovHeckeSeries (p : ℕ) [Fact p.Prime] : PowerSeries (GSp4Hecke p) :=
  PowerSeries.mk (andrianovTpk p)

/-- Coefficient extraction for `andrianovHeckeSeries`. -/
@[simp]
theorem andrianovHeckeSeries_coeff (p : ℕ) [Fact p.Prime] (k : ℕ) :
    PowerSeries.coeff k (andrianovHeckeSeries p) = andrianovTpk p k := by
  rw [andrianovHeckeSeries, PowerSeries.coeff_mk]

/-- Constant term of `andrianovHeckeSeries` is $1$. -/
@[simp]
theorem andrianovHeckeSeries_constantCoeff (p : ℕ) [Fact p.Prime] :
    PowerSeries.constantCoeff (andrianovHeckeSeries p) = 1 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, andrianovHeckeSeries_coeff]
  exact (andrianovTpk_small p).1

private lemma powerSeries_map_coe {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
    (P : Polynomial R) :
    PowerSeries.map φ (P : PowerSeries R) = ((P.map φ : Polynomial S) : PowerSeries S) := by
  ext n
  rw [PowerSeries.coeff_map, Polynomial.coeff_coe, Polynomial.coeff_coe, Polynomial.coeff_map]

/-- **Andrianov's Rationality Theorem**: in $\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p),
K_p)\llbracket X \rrbracket$,
$\bigl(\sum_{k \ge 0} T(p^k) X^k\bigr) \cdot Q_p^{\mathrm{spin}}(X) = 1 - p^2 R_p X^2$. -/
theorem andrianov_rationality (p : ℕ) [Fact p.Prime] :
    andrianovHeckeSeries p * (gsp4SpinorPoly p : PowerSeries (GSp4Hecke p)) =
      1 - PowerSeries.C (((p : ℚ) ^ 2) • gsp4HeckeRp p) * PowerSeries.X ^ 2 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  apply PowerSeries.map_injective (satakeTransform p).toRingHom (satakeTransform_injective p)
  rw [map_mul, map_sub, map_one, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    powerSeries_map_coe, gsp4SpinorPoly_satake_factor]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, (satakeTransform_Rp p).1,
    smul_smul, show (p : ℚ) ^ 2 * (p : ℚ) ^ (-3 : ℤ) = (p : ℚ)⁻¹ by field_simp [hp0]]
  let X0 := satakeX0 ℚ; let X1 := satakeX1 ℚ; let X2 := satakeX2 ℚ
  have hS_Q : (((1 - Polynomial.C X0 * Polynomial.X) *
        (1 - Polynomial.C (X0 * X1) * Polynomial.X) *
        (1 - Polynomial.C (X0 * X2) * Polynomial.X) *
        (1 - Polynomial.C (X0 * X1 * X2) * Polynomial.X) : Polynomial (SatakeLaurent ℚ)) :
        PowerSeries (SatakeLaurent ℚ)) =
      (1 - PowerSeries.C X0 * PowerSeries.X) *
      (1 - PowerSeries.C (X0 * X1) * PowerSeries.X) *
      (1 - PowerSeries.C (X0 * X2) * PowerSeries.X) *
      (1 - PowerSeries.C (X0 * X1 * X2) * PowerSeries.X) := by
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_C,
      Polynomial.coe_X]
  rw [hS_Q]
  let box : PowerSeries (SatakeLaurent ℚ) := PowerSeries.mk fun k ↦
    ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1), satakeMon ℚ ⟨a, b, k⟩
  let pyr : PowerSeries (SatakeLaurent ℚ) := PowerSeries.mk fun k ↦
    ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
      ((min (min a b) (min (k - a) (k - b)) : ℕ) : ℚ) • satakeMon ℚ ⟨a, b, k⟩
  have hbox_coeff : ∀ (k : ℕ) (u : CartanCochar),
      (PowerSeries.coeff k box).coeff u =
        if u.c = (k : ℤ) ∧ 0 ≤ u.a ∧ u.a ≤ (k : ℤ) ∧ 0 ≤ u.b ∧ u.b ≤ (k : ℤ) then 1 else 0 := by
    intro k u
    rw [PowerSeries.coeff_mk, satakeLaurent_coeff_sum]
    simp_rw [satakeLaurent_coeff_sum, (satakeMon_mul_one ℚ _ 0).2.2,
      AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : u.c = (k : ℤ) ∧ 0 ≤ u.a ∧ u.a ≤ (k : ℤ) ∧ 0 ≤ u.b ∧ u.b ≤ (k : ℤ)
    · simp only [h, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single u.a.toNat]
      · rw [Finset.sum_eq_single u.b.toNat]
        · have heq : (⟨(u.a.toNat : ℤ), (u.b.toNat : ℤ), (k : ℤ)⟩ : CartanCochar) = u := by
            ext <;> dsimp only <;> omega
          simp only [heq, ↓reduceIte]
        · intro b _ hne
          have : (⟨(u.a.toNat : ℤ), (b : ℤ), (k : ℤ)⟩ : CartanCochar) ≠ u := fun he ↦
            hne (by have := congrArg CartanCochar.b he; dsimp only at this; omega)
          simp only [this, ↓reduceIte]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro a _ hne
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have : (⟨(a : ℤ), (b : ℤ), (k : ℤ)⟩ : CartanCochar) ≠ u := fun he ↦
          hne (by have := congrArg CartanCochar.a he; dsimp only at this; omega)
        simp only [this, ↓reduceIte]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have : (⟨(a : ℤ), (b : ℤ), (k : ℤ)⟩ : CartanCochar) ≠ u := fun he ↦ by
        subst he; dsimp only at h; exact h ⟨rfl, by omega, by omega, by omega, by omega⟩
      simp only [this, ↓reduceIte]
  have hpyr_coeff : ∀ (k : ℕ) (u : CartanCochar),
      (PowerSeries.coeff k pyr).coeff u =
        if u.c = (k : ℤ) ∧ 0 ≤ u.a ∧ u.a ≤ (k : ℤ) ∧ 0 ≤ u.b ∧ u.b ≤ (k : ℤ) then
          ((min (min u.a u.b) (min ((k : ℤ) - u.a) ((k : ℤ) - u.b)) : ℤ) : ℚ)
        else 0 := by
    intro k u
    rw [PowerSeries.coeff_mk, satakeLaurent_coeff_sum]
    simp_rw [satakeLaurent_coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      (satakeMon_mul_one ℚ _ 0).2.2, AddMonoidAlgebra.coeff_single, Finsupp.single_apply]
    by_cases h : u.c = (k : ℤ) ∧ 0 ≤ u.a ∧ u.a ≤ (k : ℤ) ∧ 0 ≤ u.b ∧ u.b ≤ (k : ℤ)
    · simp only [h, and_self, ↓reduceIte]
      rw [Finset.sum_eq_single u.a.toNat]
      · rw [Finset.sum_eq_single u.b.toNat]
        · have heq : (⟨(u.a.toNat : ℤ), (u.b.toNat : ℤ), (k : ℤ)⟩ : CartanCochar) = u := by
            ext <;> dsimp only <;> omega
          simp only [heq, ↓reduceIte, mul_one]
          exact_mod_cast (show ((min (min u.a.toNat u.b.toNat)
            (min (k - u.a.toNat) (k - u.b.toNat)) : ℕ) : ℤ) =
            min (min u.a u.b) (min ((k : ℤ) - u.a) ((k : ℤ) - u.b)) by omega)
        · intro b _ hne
          have : (⟨(u.a.toNat : ℤ), (b : ℤ), (k : ℤ)⟩ : CartanCochar) ≠ u := fun he ↦
            hne (by have := congrArg CartanCochar.b he; dsimp only at this; omega)
          simp only [this, ↓reduceIte, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
      · intro a _ hne
        refine Finset.sum_eq_zero fun b _ ↦ ?_
        have : (⟨(a : ℤ), (b : ℤ), (k : ℤ)⟩ : CartanCochar) ≠ u := fun he ↦
          hne (by have := congrArg CartanCochar.a he; dsimp only at this; omega)
        simp only [this, ↓reduceIte, mul_zero]
      · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun a ha ↦ Finset.sum_eq_zero fun b hb ↦ ?_
      have ha' := Finset.mem_range.mp ha; have hb' := Finset.mem_range.mp hb
      have : (⟨(a : ℤ), (b : ℤ), (k : ℤ)⟩ : CartanCochar) ≠ u := fun he ↦ by
        subst he; dsimp only at h; exact h ⟨rfl, by omega, by omega, by omega, by omega⟩
      simp only [this, ↓reduceIte, mul_zero]
  have hS_decomp : PowerSeries.map (satakeTransform p).toRingHom (andrianovHeckeSeries p) =
      box + PowerSeries.C ((1 - (p : ℚ)⁻¹) • (1 : SatakeLaurent ℚ)) * pyr := by
    ext k u
    rw [PowerSeries.coeff_map, andrianovHeckeSeries, PowerSeries.coeff_mk,
      AlgHom.toRingHom_eq_coe, RingHom.coe_coe, satakeTransform_coeff, satakeCoeff_andrianovTpk,
      map_add, PowerSeries.coeff_C_mul, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
      smul_mul_assoc, one_mul, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul,
      hbox_coeff, hpyr_coeff]
    by_cases h : u.c = (k : ℤ) ∧ 0 ≤ u.a ∧ u.a ≤ (k : ℤ) ∧ 0 ≤ u.b ∧ u.b ≤ (k : ℤ)
    · simp only [h, and_self, ↓reduceIte]; ring
    · simp only [h, ↓reduceIte, mul_zero, add_zero]
  have hmon_shift : ∀ (v : CartanCochar) (P : SatakeLaurent ℚ) (u : CartanCochar),
      (satakeMon ℚ v * P).coeff u = P.coeff (u - v) := fun v P u ↦ by
    rw [(satakeMon_mul_one ℚ v 0).2.2]
    have hiff : ∀ x : CartanCochar, v + x = u ↔ x = u - v := fun x ↦
      ⟨fun h ↦ eq_sub_of_add_eq' h, fun h ↦ by rw [h, add_sub_cancel]⟩
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add x y hx hy =>
      rw [mul_add, AddMonoidAlgebra.coeff_add, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, Finsupp.add_apply, hx, hy]
    | single w r =>
      rw [AddMonoidAlgebra.single_mul_single, one_mul, AddMonoidAlgebra.coeff_single,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply, Finsupp.single_apply]
      simp only [hiff]
  have hX0 : X0 = satakeMon ℚ ⟨0, 0, 1⟩ := (satakeX_identities ℚ).1
  have hX01 : X0 * X1 = satakeMon ℚ ⟨1, 0, 1⟩ := by
    dsimp only [X1]; rw [hX0, (satakeX_identities ℚ).2.1, (satakeMon_mul_one ℚ _ _).1]; congr 1
  have hX02 : X0 * X2 = satakeMon ℚ ⟨0, 1, 1⟩ := by
    dsimp only [X2]; rw [hX0, (satakeX_identities ℚ).2.2.1, (satakeMon_mul_one ℚ _ _).1]; congr 1
  have hX012 : X0 * X1 * X2 = satakeMon ℚ ⟨1, 1, 1⟩ := by
    dsimp only [X2]; rw [hX01, (satakeX_identities ℚ).2.2.1, (satakeMon_mul_one ℚ _ _).1]; congr 1
  have hX0012 : X0 ^ 2 * X1 * X2 = satakeMon ℚ ⟨1, 1, 2⟩ := by
    rw [show X0 ^ 2 * X1 * X2 = X0 * (X0 * X1 * X2) by ring, hX012, hX0,
      (satakeMon_mul_one ℚ _ _).1]; congr 1
  -- Step 1: box * (1 - X0*X1*X2*X) * (1 - X0*X) = geom(X0*X2) + geom(X0*X1) - 1
  have hbox_step : box * (1 - PowerSeries.C (X0 * X1 * X2) * PowerSeries.X) *
      (1 - PowerSeries.C X0 * PowerSeries.X) =
      PowerSeries.mk (fun k ↦ (X0 * X2) ^ k) + PowerSeries.mk (fun k ↦ (X0 * X1) ^ k) - 1 := by
    have hpow_mon : ∀ (v : CartanCochar) (n : ℕ),
        satakeMon ℚ v ^ n = satakeMon ℚ ⟨n * v.a, n * v.b, n * v.c⟩ := fun v n ↦ by
      induction n with
      | zero =>
        rw [pow_zero, ← (satakeMon_mul_one ℚ 0 0).2.1]
        congr 1; ext <;> simp [cartanCochar_zero_a, cartanCochar_zero_b, cartanCochar_zero_c]
      | succ m ih =>
        rw [pow_succ, ih, (satakeMon_mul_one ℚ _ _).1]
        congr 1; ext <;> simp [cartanCochar_add_a, cartanCochar_add_b, cartanCochar_add_c] <;> ring
    have hexp : box * (1 - PowerSeries.C (X0 * X1 * X2) * PowerSeries.X) *
        (1 - PowerSeries.C X0 * PowerSeries.X) =
        box - PowerSeries.C (X0 * X1 * X2) * (box * PowerSeries.X) -
        PowerSeries.C X0 * (box * PowerSeries.X) +
        PowerSeries.C (X0 ^ 2 * X1 * X2) * (box * PowerSeries.X ^ 2) := by
      have hC : PowerSeries.C (X0 * X1 * X2) * PowerSeries.C X0 =
          PowerSeries.C (X0 ^ 2 * X1 * X2) := by rw [← map_mul]; congr 1; ring
      linear_combination box * PowerSeries.X ^ 2 * hC
    ext n u
    rw [hexp]
    simp only [map_sub, map_add, PowerSeries.coeff_one, PowerSeries.coeff_mk,
      PowerSeries.coeff_C_mul, AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
      Finsupp.sub_apply, Finsupp.add_apply]
    have h01_k : ((X0 * X1) ^ n).coeff u = if u = ⟨n, 0, n⟩ then 1 else 0 := by
      rw [hX01, hpow_mon, (satakeMon_mul_one ℚ _ 0).2.2, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]; simp only [mul_one, mul_zero, eq_comm]
    have h02_k : ((X0 * X2) ^ n).coeff u = if u = ⟨0, n, n⟩ then 1 else 0 := by
      rw [hX02, hpow_mon, (satakeMon_mul_one ℚ _ 0).2.2, AddMonoidAlgebra.coeff_single,
        Finsupp.single_apply]; simp only [mul_one, mul_zero, eq_comm]
    have h1_u : (1 : SatakeLaurent ℚ).coeff u = if u = 0 then 1 else 0 := by
      rw [← (satakeMon_mul_one ℚ 0 0).2.1, (satakeMon_mul_one ℚ 0 0).2.2,
        AddMonoidAlgebra.coeff_single, Finsupp.single_apply]; simp only [eq_comm]
    rw [h01_k, h02_k]
    cases n with
    | zero =>
      simp only [PowerSeries.coeff_zero_mul_X, PowerSeries.coeff_mul_X_pow',
        show ¬(2 ≤ 0) by omega, ↓reduceIte, mul_zero, AddMonoidAlgebra.coeff_zero,
        Finsupp.zero_apply, sub_zero, add_zero, hbox_coeff, h1_u, Nat.cast_zero,
        CartanCochar.ext_iff, cartanCochar_zero_a, cartanCochar_zero_b, cartanCochar_zero_c]
      by_cases h0 : u.a = 0 ∧ u.b = 0 ∧ u.c = 0
      · simp [h0]
      · have hnot : ¬(u.c = 0 ∧ 0 ≤ u.a ∧ u.a ≤ 0 ∧ 0 ≤ u.b ∧ u.b ≤ 0) := by omega
        simp [h0, hnot]
    | succ m =>
      cases m with
      | zero =>
        rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow', hX012, hX0]
        simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, mul_zero, Nat.succ_ne_zero,
          AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, add_zero, hmon_shift,
          hbox_coeff, Nat.cast_zero, CartanCochar.ext_iff, sub_eq_add_neg, cartanCochar_add_a,
          cartanCochar_add_b, cartanCochar_add_c, cartanCochar_neg_a, cartanCochar_neg_b,
          cartanCochar_neg_c]
        by_cases hc : u.c = ((0 + 1 : ℕ) : ℤ)
        · split_ifs <;> first | (norm_num; done) | omega
        · have h2 : u.c + -1 ≠ 0 := by omega
          simp only [hc, h2, false_and, and_false, ↓reduceIte, add_zero, neg_zero]
      | succ r =>
        rw [PowerSeries.coeff_succ_mul_X, PowerSeries.coeff_mul_X_pow', hX0012, hX012, hX0]
        simp only [show 2 ≤ r + 1 + 1 by omega, show r + 1 + 1 - 2 = r by omega, ↓reduceIte,
          Nat.succ_ne_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply, hmon_shift,
          hbox_coeff, CartanCochar.ext_iff, sub_eq_add_neg, cartanCochar_add_a, cartanCochar_add_b,
          cartanCochar_add_c, cartanCochar_neg_a, cartanCochar_neg_b, cartanCochar_neg_c]
        by_cases hc : u.c = ((r + 1 + 1 : ℕ) : ℤ)
        · split_ifs <;> first | (norm_num; done) | omega
        · have h2 : u.c + -1 ≠ ((r + 1 : ℕ) : ℤ) := by omega
          have h3 : u.c + -2 ≠ (r : ℤ) := by omega
          simp only [hc, h2, h3, false_and, and_false, ↓reduceIte, add_zero, neg_zero]
  -- Step 2: box * Q_spin_satake = 1 - C (X0^2 * X1 * X2) * X^2
  have hbox_rat : box *
      ((1 - PowerSeries.C X0 * PowerSeries.X) *
       (1 - PowerSeries.C (X0 * X1) * PowerSeries.X) *
       (1 - PowerSeries.C (X0 * X2) * PowerSeries.X) *
       (1 - PowerSeries.C (X0 * X1 * X2) * PowerSeries.X)) =
      1 - PowerSeries.C (X0 ^ 2 * X1 * X2) * PowerSeries.X ^ 2 := by
    have hreord : box *
        ((1 - PowerSeries.C X0 * PowerSeries.X) *
         (1 - PowerSeries.C (X0 * X1) * PowerSeries.X) *
         (1 - PowerSeries.C (X0 * X2) * PowerSeries.X) *
         (1 - PowerSeries.C (X0 * X1 * X2) * PowerSeries.X)) =
        (box * (1 - PowerSeries.C (X0 * X1 * X2) * PowerSeries.X) *
          (1 - PowerSeries.C X0 * PowerSeries.X)) *
        ((1 - PowerSeries.C (X0 * X1) * PowerSeries.X) *
         (1 - PowerSeries.C (X0 * X2) * PowerSeries.X)) := by ring
    rw [hreord, hbox_step, sub_mul, add_mul, one_mul]
    have hg1 : PowerSeries.mk (fun k ↦ (X0 * X1) ^ k) *
        ((1 - PowerSeries.C (X0 * X1) * PowerSeries.X) *
         (1 - PowerSeries.C (X0 * X2) * PowerSeries.X)) =
        1 - PowerSeries.C (X0 * X2) * PowerSeries.X := by
      rw [← mul_assoc, shintani_geom_mul_one_sub, one_mul]
    have hg2 : PowerSeries.mk (fun k ↦ (X0 * X2) ^ k) *
        ((1 - PowerSeries.C (X0 * X1) * PowerSeries.X) *
         (1 - PowerSeries.C (X0 * X2) * PowerSeries.X)) =
        1 - PowerSeries.C (X0 * X1) * PowerSeries.X := by
      rw [mul_comm (1 - PowerSeries.C (X0 * X1) * PowerSeries.X), ← mul_assoc,
        shintani_geom_mul_one_sub, one_mul]
    rw [hg1, hg2]
    have hCmul : PowerSeries.C (X0 * X1) * PowerSeries.C (X0 * X2) =
        PowerSeries.C (X0 ^ 2 * X1 * X2) := by rw [← map_mul]; congr 1; ring
    linear_combination -PowerSeries.X ^ 2 * hCmul
  -- Step 3: (1 - C (X0^2*X1*X2) * X^2) * pyr = C (X0^2*X1*X2) * X^2 * box
  have hpyr_rel : (1 - PowerSeries.C (X0 ^ 2 * X1 * X2) * PowerSeries.X ^ 2) * pyr =
      PowerSeries.C (X0 ^ 2 * X1 * X2) * PowerSeries.X ^ 2 * box := by
    ext n u
    rw [sub_mul, one_mul, mul_assoc (PowerSeries.C _), mul_assoc (PowerSeries.C _), map_sub,
      PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul',
      PowerSeries.coeff_X_pow_mul']
    cases n with
    | zero =>
      simp only [show ¬(2 ≤ 0) by omega, ↓reduceIte, mul_zero, sub_zero, hpyr_coeff,
        Nat.cast_zero, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
      by_cases h : u.c = 0 ∧ 0 ≤ u.a ∧ u.a ≤ 0 ∧ 0 ≤ u.b ∧ u.b ≤ 0
      · simp only [h, and_self, ↓reduceIte]
        have hmin : min (min u.a u.b) (min (0 - u.a) (0 - u.b)) = 0 := by omega
        rw [hmin, Int.cast_zero]
      · simp only [h, ↓reduceIte]
    | succ m =>
      cases m with
      | zero =>
        simp only [show ¬(2 ≤ 1) by omega, ↓reduceIte, mul_zero, sub_zero, hpyr_coeff,
          zero_add, Nat.cast_one, AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
        by_cases h : u.c = 1 ∧ 0 ≤ u.a ∧ u.a ≤ 1 ∧ 0 ≤ u.b ∧ u.b ≤ 1
        · simp only [h, and_self, ↓reduceIte]
          have hmin : min (min u.a u.b) (min (1 - u.a) (1 - u.b)) = 0 := by omega
          rw [hmin, Int.cast_zero]
        · simp only [h, ↓reduceIte]
      | succ r =>
        rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
        simp only [show 2 ≤ r + 1 + 1 by omega, show r + 1 + 1 - 2 = r by omega, ↓reduceIte,
          hX0012, hmon_shift, hpyr_coeff, hbox_coeff, sub_eq_add_neg, cartanCochar_add_a,
          cartanCochar_add_b, cartanCochar_add_c, cartanCochar_neg_a, cartanCochar_neg_b,
          cartanCochar_neg_c]
        split_ifs with h1 h2
        · have hmin : min (min u.a u.b) (min (((r + 1 + 1 : ℕ) : ℤ) + -u.a)
              (((r + 1 + 1 : ℕ) : ℤ) + -u.b)) =
              min (min (u.a + -1) (u.b + -1))
                (min ((r : ℤ) + -(u.a + -1)) ((r : ℤ) + -(u.b + -1))) + 1 := by omega
          rw [hmin]; push_cast; ring
        · have hmin : min (min u.a u.b) (min (((r + 1 + 1 : ℕ) : ℤ) + -u.a)
              (((r + 1 + 1 : ℕ) : ℤ) + -u.b)) = 0 := by omega
          rw [hmin]; simp
        · exfalso; omega
        · simp
  -- Step 4: Cancel the unit (1 - C (X0^2*X1*X2) * X^2) to obtain pyr * Q_spin_satake
  have hpyr_rat : pyr *
      ((1 - PowerSeries.C X0 * PowerSeries.X) *
       (1 - PowerSeries.C (X0 * X1) * PowerSeries.X) *
       (1 - PowerSeries.C (X0 * X2) * PowerSeries.X) *
       (1 - PowerSeries.C (X0 * X1 * X2) * PowerSeries.X)) =
      PowerSeries.C (X0 ^ 2 * X1 * X2) * PowerSeries.X ^ 2 := by
    let U : PowerSeries (SatakeLaurent ℚ) :=
      1 - PowerSeries.C (X0 ^ 2 * X1 * X2) * PowerSeries.X ^ 2
    have hU_unit : IsUnit U := by
      rw [PowerSeries.isUnit_iff_constantCoeff]
      simp [U]
    have hmulU : U * (pyr *
        ((1 - PowerSeries.C X0 * PowerSeries.X) *
         (1 - PowerSeries.C (X0 * X1) * PowerSeries.X) *
         (1 - PowerSeries.C (X0 * X2) * PowerSeries.X) *
         (1 - PowerSeries.C (X0 * X1 * X2) * PowerSeries.X))) =
        U * (PowerSeries.C (X0 ^ 2 * X1 * X2) * PowerSeries.X ^ 2) := by
      calc _ = (U * pyr) *
            ((1 - PowerSeries.C X0 * PowerSeries.X) *
             (1 - PowerSeries.C (X0 * X1) * PowerSeries.X) *
             (1 - PowerSeries.C (X0 * X2) * PowerSeries.X) *
             (1 - PowerSeries.C (X0 * X1 * X2) * PowerSeries.X)) := by ring
        _ = (PowerSeries.C (X0 ^ 2 * X1 * X2) * PowerSeries.X ^ 2) *
            (box * ((1 - PowerSeries.C X0 * PowerSeries.X) *
             (1 - PowerSeries.C (X0 * X1) * PowerSeries.X) *
             (1 - PowerSeries.C (X0 * X2) * PowerSeries.X) *
             (1 - PowerSeries.C (X0 * X1 * X2) * PowerSeries.X))) := by rw [hpyr_rel]; ring
        _ = U * (PowerSeries.C (X0 ^ 2 * X1 * X2) * PowerSeries.X ^ 2) := by
            rw [hbox_rat]; dsimp only [U]; ring
    exact hU_unit.mul_left_cancel hmulU
  -- Step 5: Combine box + (1 - p⁻¹) • pyr
  rw [← AlgHom.toRingHom_eq_coe, hS_decomp, add_mul, mul_assoc (PowerSeries.C _), hbox_rat,
    hpyr_rat]
  have hcomb : PowerSeries.C ((1 - (p : ℚ)⁻¹) • (1 : SatakeLaurent ℚ)) *
      (PowerSeries.C (X0 ^ 2 * X1 * X2) * PowerSeries.X ^ 2) =
      PowerSeries.C ((1 - (p : ℚ)⁻¹) • (X0 ^ 2 * X1 * X2)) * PowerSeries.X ^ 2 := by
    rw [← mul_assoc, ← map_mul, smul_mul_assoc, one_mul]
  rw [hcomb]
  have hsub_C : PowerSeries.C (X0 ^ 2 * X1 * X2) -
      PowerSeries.C ((1 - (p : ℚ)⁻¹) • (X0 ^ 2 * X1 * X2)) =
      PowerSeries.C ((p : ℚ)⁻¹ • (X0 ^ 2 * X1 * X2)) := by
    rw [← map_sub]; congr 1
    rw [sub_smul, one_smul]; abel
  change _ = 1 - PowerSeries.C ((p : ℚ)⁻¹ • (X0 ^ 2 * X1 * X2)) * PowerSeries.X ^ 2
  linear_combination -PowerSeries.X ^ 2 * hsub_C

/-- Explicit linear recurrence relations among $T(p^k)$ in
$\mathcal{H}(\mathrm{GSp}_4(\mathbb{Q}_p), K_p)$ for all $k \ge 4$ (together with $k = 2, 3$). -/
theorem andrianov_recurrence (p : ℕ) [Fact p.Prime] :
    let B2 : GSp4Hecke p :=
      (p : ℚ) • gsp4HeckeT1p2 p + ((p : ℚ) ^ 3 + (p : ℚ)) • gsp4HeckeRp p
    let B3 : GSp4Hecke p := ((p : ℚ) ^ 3) • (gsp4HeckeRp p * gsp4HeckeTp p)
    let B4 : GSp4Hecke p := ((p : ℚ) ^ 6) • gsp4HeckeRp p ^ 2
    andrianovTpk p 2 - andrianovTpk p 1 * gsp4HeckeTp p + B2 =
      -(((p : ℚ) ^ 2) • gsp4HeckeRp p) ∧
    andrianovTpk p 3 =
      andrianovTpk p 2 * gsp4HeckeTp p - andrianovTpk p 1 * B2 + B3 ∧
    ∀ k : ℕ,
      andrianovTpk p (k + 4) =
        andrianovTpk p (k + 3) * gsp4HeckeTp p -
        andrianovTpk p (k + 2) * B2 +
        andrianovTpk p (k + 1) * B3 -
        andrianovTpk p k * B4 := by
  intro B2 B3 B4
  have hrat := andrianov_rationality p
  have hQ_ps : (gsp4SpinorPoly p : PowerSeries (GSp4Hecke p)) =
      1 - PowerSeries.C (gsp4HeckeTp p) * PowerSeries.X +
      PowerSeries.C B2 * PowerSeries.X ^ 2 -
      PowerSeries.C B3 * PowerSeries.X ^ 3 +
      PowerSeries.C B4 * PowerSeries.X ^ 4 := by
    rw [gsp4SpinorPoly_eq]
    simp only [Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_mul, Polynomial.coe_pow,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
    rfl
  rw [hQ_ps] at hrat
  have hcoeff : ∀ n : ℕ,
      PowerSeries.coeff n (andrianovHeckeSeries p *
        (1 - PowerSeries.C (gsp4HeckeTp p) * PowerSeries.X +
          PowerSeries.C B2 * PowerSeries.X ^ 2 -
          PowerSeries.C B3 * PowerSeries.X ^ 3 +
          PowerSeries.C B4 * PowerSeries.X ^ 4)) =
      PowerSeries.coeff n (1 - PowerSeries.C (((p : ℚ) ^ 2) • gsp4HeckeRp p) *
        PowerSeries.X ^ 2) := fun n ↦ congrArg (PowerSeries.coeff n) hrat
  have hexpand : ∀ n : ℕ,
      PowerSeries.coeff n (andrianovHeckeSeries p *
        (1 - PowerSeries.C (gsp4HeckeTp p) * PowerSeries.X +
          PowerSeries.C B2 * PowerSeries.X ^ 2 -
          PowerSeries.C B3 * PowerSeries.X ^ 3 +
          PowerSeries.C B4 * PowerSeries.X ^ 4)) =
      andrianovTpk p n -
      (if 1 ≤ n then andrianovTpk p (n - 1) * gsp4HeckeTp p else 0) +
      (if 2 ≤ n then andrianovTpk p (n - 2) * B2 else 0) -
      (if 3 ≤ n then andrianovTpk p (n - 3) * B3 else 0) +
      (if 4 ≤ n then andrianovTpk p (n - 4) * B4 else 0) := fun n ↦ by
    have hmul : andrianovHeckeSeries p *
        (1 - PowerSeries.C (gsp4HeckeTp p) * PowerSeries.X +
          PowerSeries.C B2 * PowerSeries.X ^ 2 -
          PowerSeries.C B3 * PowerSeries.X ^ 3 +
          PowerSeries.C B4 * PowerSeries.X ^ 4) =
        andrianovHeckeSeries p -
        (andrianovHeckeSeries p * PowerSeries.X ^ 1) * PowerSeries.C (gsp4HeckeTp p) +
        (andrianovHeckeSeries p * PowerSeries.X ^ 2) * PowerSeries.C B2 -
        (andrianovHeckeSeries p * PowerSeries.X ^ 3) * PowerSeries.C B3 +
        (andrianovHeckeSeries p * PowerSeries.X ^ 4) * PowerSeries.C B4 := by ring
    rw [hmul]
    simp only [map_add, map_sub, PowerSeries.coeff_mul_C, PowerSeries.coeff_mul_X_pow',
      andrianovHeckeSeries, PowerSeries.coeff_mk, ite_mul, zero_mul]
  have hrhs : ∀ n : ℕ,
      PowerSeries.coeff n (1 - PowerSeries.C (((p : ℚ) ^ 2) • gsp4HeckeRp p) *
        PowerSeries.X ^ 2) =
      (if n = 0 then (1 : GSp4Hecke p) else 0) -
      (if n = 2 then ((p : ℚ) ^ 2) • gsp4HeckeRp p else 0) := fun n ↦ by
    rw [map_sub, PowerSeries.coeff_one, PowerSeries.coeff_C_mul_X_pow]
  refine ⟨?_, ?_, fun k ↦ ?_⟩
  · have h2 := hcoeff 2; rw [hexpand 2, hrhs 2] at h2
    simp only [show (1 : ℕ) ≤ 2 by omega, show (2 : ℕ) ≤ 2 by omega, show ¬(3 ≤ 2) by omega,
      show ¬(4 ≤ 2) by omega, show (2 : ℕ) ≠ 0 by omega, ↓reduceIte, sub_zero, add_zero, zero_sub,
      (andrianovTpk_small p).1, one_mul] at h2
    exact h2
  · have h3 := hcoeff 3; rw [hexpand 3, hrhs 3] at h3
    simp only [show (1 : ℕ) ≤ 3 by omega, show (2 : ℕ) ≤ 3 by omega, show (3 : ℕ) ≤ 3 by omega,
      show ¬(4 ≤ 3) by omega, show (3 : ℕ) ≠ 0 by omega, show (3 : ℕ) ≠ 2 by omega, ↓reduceIte,
      sub_zero, add_zero, (andrianovTpk_small p).1, one_mul] at h3
    linear_combination h3
  · have hk := hcoeff (k + 4); rw [hexpand (k + 4), hrhs (k + 4)] at hk
    simp only [show 1 ≤ k + 4 by omega, show 2 ≤ k + 4 by omega, show 3 ≤ k + 4 by omega,
      show 4 ≤ k + 4 by omega, show k + 4 ≠ 0 by omega, show k + 4 ≠ 2 by omega, ↓reduceIte,
      sub_zero, show k + 4 - 1 = k + 3 by omega, show k + 4 - 2 = k + 2 by omega,
      show k + 4 - 3 = k + 1 by omega, show k + 4 - 4 = k by omega] at hk
    linear_combination hk

end AndrianovRationality

/-! ### 2. Andrianov--Shintani Relation for Spinor Euler Factors and Fourier Series -/

section AndrianovShintaniRelation

/-- Local Hecke eigenvalue $\lambda_\alpha(p^k) = \mathrm{ev}_\alpha(\mathcal{S}(T(p^k)))$ of
the integral operator $T(p^k)$ on an unramified eigenform with Satake parameter $\alpha$. -/
noncomputable def heckeSpinorEigenvalue (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) (k : ℕ) : K :=
  satakeEval α0 α1 α2 (satakeTransform p (andrianovTpk p k))

/-- Normalization $\lambda_\alpha(1) = 1$ at $k = 0$. -/
@[simp]
theorem heckeSpinorEigenvalue_zero (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) : heckeSpinorEigenvalue p α0 α1 α2 0 = 1 := by
  unfold heckeSpinorEigenvalue
  rw [(andrianovTpk_small p).1, map_one, map_one]

/-- Local eigenvalue generating series:
$\bigl(\sum_{k \ge 0} \lambda_\alpha(p^k) X^k\bigr) \cdot Q^{\mathrm{spin}}(\alpha; X) =
1 - p^{-1} \alpha_0^2 \alpha_1 \alpha_2 X^2$. -/
theorem andrianov_eigenvalue_series (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) :
    PowerSeries.mk (heckeSpinorEigenvalue p α0 α1 α2) * spinorEulerSeries α0 α1 α2 =
      1 - PowerSeries.C ((p : K)⁻¹ * ((α0 : K) ^ 2 * (α1 : K) * (α2 : K))) * PowerSeries.X ^ 2 := by
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  let φ : GSp4Hecke p →+* K := ((satakeEval α0 α1 α2).comp (satakeTransform p)).toRingHom
  have h := congrArg (PowerSeries.map φ) (andrianov_rationality p)
  rw [map_mul, map_sub, map_one, map_mul, map_pow, PowerSeries.map_C, PowerSeries.map_X,
    powerSeries_map_coe] at h
  have hser : PowerSeries.map φ (andrianovHeckeSeries p) =
      PowerSeries.mk (heckeSpinorEigenvalue p α0 α1 α2) := by
    ext k; rw [PowerSeries.coeff_map, andrianovHeckeSeries, PowerSeries.coeff_mk,
      PowerSeries.coeff_mk]; rfl
  have hQ : ((gsp4SpinorPoly p).map φ : PowerSeries K) = spinorEulerSeries α0 α1 α2 := by
    have hcomp : φ = (satakeEval α0 α1 α2).toRingHom.comp (satakeTransform p).toRingHom := rfl
    rw [hcomp, ← Polynomial.map_map, gsp4SpinorPoly_satake_factor]
    simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_C,
      Polynomial.map_X, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_mul,
      (satakeEval_generators α0 α1 α2 0).2.1, (satakeEval_generators α0 α1 α2 0).2.2.1,
      (satakeEval_generators α0 α1 α2 0).2.2.2.1, Polynomial.coe_mul, Polynomial.coe_sub,
      Polynomial.coe_one, Polynomial.coe_C, Polynomial.coe_X]
    rw [spinorEulerSeries_eq]; simp only [map_mul]
  have hRp : φ (((p : ℚ) ^ 2) • gsp4HeckeRp p) =
      (p : K)⁻¹ * ((α0 : K) ^ 2 * (α1 : K) * (α2 : K)) := by
    change satakeEval α0 α1 α2 (satakeTransform p (((p : ℚ) ^ 2) • gsp4HeckeRp p)) = _
    rw [map_smul, (satakeTransform_Rp p).1, smul_smul,
      show (p : ℚ) ^ 2 * (p : ℚ) ^ (-3 : ℤ) = (p : ℚ)⁻¹ by field_simp [hp0],
      map_smul, map_mul, map_mul, map_pow, (satakeEval_generators α0 α1 α2 0).2.1,
      (satakeEval_generators α0 α1 α2 0).2.2.1, (satakeEval_generators α0 α1 α2 0).2.2.2.1,
      Algebra.smul_def, eq_ratCast]
    push_cast; rfl
  rwa [hser, hQ, hRp] at h

/-- **Andrianov--Shintani Whittaker--Hecke identity**: for every $k \in \mathbb{N}$ and regular
Satake parameter $\alpha$, the Hecke eigenvalue $\lambda_\alpha(p^k)$ is expressed directly in
terms of the Shintani Whittaker values $W_\alpha^{\mathrm{CS}}(k, k, k)$:
$\lambda_\alpha(p^k) = p^{3 k} W_\alpha^{\mathrm{CS}}(k, k, k) -
\mathbf{1}_{k \ge 2} \cdot p^{-1} \alpha_0^2 \alpha_1 \alpha_2 \cdot
p^{3 (k - 2)} W_\alpha^{\mathrm{CS}}(k - 2, k - 2, k - 2)$. -/
theorem andrianov_shintani_whittaker_hecke (p : ℕ) [Fact p.Prime] {K : Type*} [Field K]
    [CharZero K] (α0 α1 α2 : Kˣ) (hreg : satakeRegularParam α1 α2) (k : ℕ) :
    heckeSpinorEigenvalue p α0 α1 α2 k =
      (p : K) ^ (3 * k) * shintaniWhittaker p α0 α1 α2 ⟨k, k, k⟩ -
      if 2 ≤ k then
        (p : K)⁻¹ * ((α0 : K) ^ 2 * (α1 : K) * (α2 : K)) *
          ((p : K) ^ (3 * (k - 2)) * shintaniWhittaker p α0 α1 α2 ⟨k - 2, k - 2, k - 2⟩)
      else 0 := by
  let S_W : PowerSeries K :=
    PowerSeries.mk fun n ↦ (p : K) ^ (3 * n) * shintaniWhittaker p α0 α1 α2 ⟨n, n, n⟩
  let c : K := (p : K)⁻¹ * ((α0 : K) ^ 2 * (α1 : K) * (α2 : K))
  have hQ_unit : IsUnit (spinorEulerSeries α0 α1 α2) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, spinorEulerSeries_eq]; simp
  have hps : PowerSeries.mk (heckeSpinorEigenvalue p α0 α1 α2) =
      S_W * (1 - PowerSeries.C c * PowerSeries.X ^ 2) := by
    apply hQ_unit.mul_right_cancel
    rw [andrianov_eigenvalue_series p α0 α1 α2]
    symm
    calc (S_W * (1 - PowerSeries.C c * PowerSeries.X ^ 2)) * spinorEulerSeries α0 α1 α2
        = (S_W * spinorEulerSeries α0 α1 α2) * (1 - PowerSeries.C c * PowerSeries.X ^ 2) := by
          ring
      _ = 1 - PowerSeries.C c * PowerSeries.X ^ 2 := by
          rw [shintani_spinor_generating_series p α0 α1 α2 hreg, one_mul]
  have hk := congrArg (PowerSeries.coeff k) hps
  rw [PowerSeries.coeff_mk, mul_sub, mul_one, map_sub, PowerSeries.coeff_mk,
    show S_W * (PowerSeries.C c * PowerSeries.X ^ 2) =
      PowerSeries.C c * (S_W * PowerSeries.X ^ 2) by ring,
    PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow'] at hk
  rw [hk]; by_cases h2 : 2 ≤ k <;> simp [h2, S_W, c]

/-- Local Siegel Fourier--Bessel coefficient sequence associated to a primitive half-integral
matrix $S$ with quadratic character value $\varepsilon = \chi_S(p) \in K$ and initial value $a_0$:
$a_k = a_0 \bigl(p^{3 k} W_\alpha^{\mathrm{CS}}(k, k, k) - \mathbf{1}_{k \ge 2} \varepsilon p^{-1}
\alpha_0^2 \alpha_1 \alpha_2 \cdot p^{3 (k - 2)} W_\alpha^{\mathrm{CS}}(k - 2, k - 2, k - 2)\bigr)$.
-/
def andrianovBesselCoeff (p : ℕ) {K : Type*} [Field K] (α0 α1 α2 : Kˣ) (a0 ε : K) (k : ℕ) : K :=
  a0 * ((p : K) ^ (3 * k) * shintaniWhittaker p α0 α1 α2 ⟨k, k, k⟩ -
    if 2 ≤ k then
      ε * (p : K)⁻¹ * ((α0 : K) ^ 2 * (α1 : K) * (α2 : K)) *
        ((p : K) ^ (3 * (k - 2)) * shintaniWhittaker p α0 α1 α2 ⟨k - 2, k - 2, k - 2⟩)
    else 0)

/-- Vanishing of `andrianovBesselCoeff` when the initial value $a_0 = 0$. -/
@[simp]
theorem andrianovBesselCoeff_zero_a0 (p : ℕ) {K : Type*} [Field K] (α0 α1 α2 : Kˣ) (ε : K)
    (k : ℕ) : andrianovBesselCoeff p α0 α1 α2 0 ε k = 0 := by
  simp [andrianovBesselCoeff]

/-- **Andrianov--Shintani Local Fourier--Euler Factor Theorem**: for any initial value $a_0$ and
local character $\varepsilon = \chi_S(p) \in K$:
1. $\bigl(\sum_{k \ge 0} a(p^k S) X^k\bigr) \cdot Q^{\mathrm{spin}}(\alpha; X) =
   a_0 \bigl(1 - \varepsilon p^{-1} \alpha_0^2 \alpha_1 \alpha_2 X^2\bigr)$;
2. When $\varepsilon = 1$ (split character), $a(p^k S) = a_0 \cdot \lambda_\alpha(p^k)$ for all $k$;
3. When $\varepsilon = 0$ (ramified character), $\bigl(\sum_{k \ge 0} a(p^k S) X^k\bigr) \cdot
   Q^{\mathrm{spin}}(\alpha; X) = a_0$. -/
theorem andrianov_fourier_euler_factor (p : ℕ) [Fact p.Prime] {K : Type*} [Field K] [CharZero K]
    (α0 α1 α2 : Kˣ) (hreg : satakeRegularParam α1 α2) (a0 ε : K) :
    PowerSeries.mk (andrianovBesselCoeff p α0 α1 α2 a0 ε) * spinorEulerSeries α0 α1 α2 =
      PowerSeries.C a0 *
        (1 - PowerSeries.C (ε * (p : K)⁻¹ * ((α0 : K) ^ 2 * (α1 : K) * (α2 : K))) *
          PowerSeries.X ^ 2) ∧
    (∀ k : ℕ, andrianovBesselCoeff p α0 α1 α2 a0 1 k =
      a0 * heckeSpinorEigenvalue p α0 α1 α2 k) ∧
    PowerSeries.mk (andrianovBesselCoeff p α0 α1 α2 a0 0) * spinorEulerSeries α0 α1 α2 =
      PowerSeries.C a0 := by
  let S_W : PowerSeries K :=
    PowerSeries.mk fun n ↦ (p : K) ^ (3 * n) * shintaniWhittaker p α0 α1 α2 ⟨n, n, n⟩
  have hmain : ∀ e : K,
      PowerSeries.mk (andrianovBesselCoeff p α0 α1 α2 a0 e) * spinorEulerSeries α0 α1 α2 =
      PowerSeries.C a0 *
        (1 - PowerSeries.C (e * (p : K)⁻¹ * ((α0 : K) ^ 2 * (α1 : K) * (α2 : K))) *
          PowerSeries.X ^ 2) := fun e ↦ by
    let ce : K := e * (p : K)⁻¹ * ((α0 : K) ^ 2 * (α1 : K) * (α2 : K))
    have hser : PowerSeries.mk (andrianovBesselCoeff p α0 α1 α2 a0 e) =
        PowerSeries.C a0 * (S_W * (1 - PowerSeries.C ce * PowerSeries.X ^ 2)) := by
      ext k
      rw [PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, mul_sub, mul_one, map_sub,
        show S_W * (PowerSeries.C ce * PowerSeries.X ^ 2) =
          PowerSeries.C ce * (S_W * PowerSeries.X ^ 2) by ring,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_X_pow']
      unfold andrianovBesselCoeff
      by_cases h2 : 2 ≤ k <;> simp [h2, S_W, ce]
    rw [hser]
    calc PowerSeries.C a0 * (S_W * (1 - PowerSeries.C ce * PowerSeries.X ^ 2)) *
            spinorEulerSeries α0 α1 α2
        = PowerSeries.C a0 * ((S_W * spinorEulerSeries α0 α1 α2) *
            (1 - PowerSeries.C ce * PowerSeries.X ^ 2)) := by ring
      _ = PowerSeries.C a0 * (1 - PowerSeries.C ce * PowerSeries.X ^ 2) := by
          rw [shintani_spinor_generating_series p α0 α1 α2 hreg, one_mul]
  refine ⟨hmain ε, fun k ↦ ?_, ?_⟩
  · unfold andrianovBesselCoeff
    rw [andrianov_shintani_whittaker_hecke p α0 α1 α2 hreg k]
    simp only [one_mul]
  · rw [hmain 0]; simp

end AndrianovShintaniRelation

end PaperLib.NumberTheory.Automorphic.SiegelThreefold
