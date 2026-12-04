/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Aleph

import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Strong Limit Cardinals and the Beth Hierarchy

This module develops (under standard Lean axioms) the existence, unboundedness, arithmetic closure,
and sharpness properties of strong limit cardinals along the Beth hierarchy:

1. **Beth strong limits above any ordinal**: for every ordinal $\alpha$, $\beth_{\alpha + \omega}$
   is an uncountable strong limit cardinal (`PaperLib.Cardinal.isStrongLimit_beth_add_omega`,
   `PaperLib.Cardinal.aleph0_lt_beth_add_omega`), and consequently every cardinal $\mu$ is strictly
   bounded above by an uncountable strong limit cardinal
   (`PaperLib.Cardinal.exists_uncountable_isStrongLimit_gt`).
2. **Closure under cardinal arithmetic**: uncountable strong limit cardinals are closed under
   binary addition (`PaperLib.Cardinal.isStrongLimit_add_lt`), binary multiplication
   (`PaperLib.Cardinal.isStrongLimit_mul_lt`), and binary cardinal exponentiation
   (`PaperLib.Cardinal.isStrongLimit_power_lt`).
3. **Positive and negative witnesses**: $\beth_\omega$ is an uncountable strong limit cardinal
   (`PaperLib.Cardinal.isStrongLimit_beth_omega`, `PaperLib.Cardinal.aleph0_lt_beth_omega`),
   whereas $1$ and every successor cardinal $\mu^+$ fail to be strong limits
   (`PaperLib.Cardinal.not_isStrongLimit_one`, `PaperLib.Cardinal.not_isStrongLimit_succ`).

## Main results

- `PaperLib.Cardinal.isStrongLimit_beth_add_omega`, `PaperLib.Cardinal.aleph0_lt_beth_add_omega`,
  `PaperLib.Cardinal.exists_uncountable_isStrongLimit_gt`.
- `PaperLib.Cardinal.isStrongLimit_add_lt`, `PaperLib.Cardinal.isStrongLimit_mul_lt`,
  `PaperLib.Cardinal.isStrongLimit_power_lt`.
- `PaperLib.Cardinal.isStrongLimit_beth_omega`, `PaperLib.Cardinal.aleph0_lt_beth_omega`,
  `PaperLib.Cardinal.not_isStrongLimit_one`, `PaperLib.Cardinal.not_isStrongLimit_succ`.

## References

- Thomas Jech, *Set Theory*, 3rd millennium ed., Springer-Verlag, Berlin, 2003,
  `doi:10.1007/3-540-44761-x`, ISBN `978-3-540-44085-7`.
- Kenneth Kunen, *Set Theory: An Introduction to Independence Proofs*, North-Holland, Amsterdam,
  1980, ISBN `978-0-444-85401-8`.
-/

public section

open _root_.Cardinal
open scoped Cardinal Ordinal

universe u

namespace PaperLib.Cardinal

/-- For any ordinal `o`, the Beth cardinal `ℶ_ (o + ω)` is a strong limit cardinal. -/
theorem isStrongLimit_beth_add_omega (o : Ordinal.{u}) : (ℶ_ (o + ω)).IsStrongLimit :=
  isStrongLimit_beth.2 (Ordinal.isSuccLimit_add o Ordinal.isSuccLimit_omega0).isSuccPrelimit

/-- For any ordinal `o`, the Beth cardinal `ℶ_ (o + ω)` is strictly greater than `ℵ₀`. -/
theorem aleph0_lt_beth_add_omega (o : Ordinal.{u}) : ℵ₀ < ℶ_ (o + ω) := by
  rw [← beth_zero, beth_lt_beth]
  exact Ordinal.omega0_pos.trans_le le_add_self

/-- Above every cardinal `c`, there exists an uncountable strong limit cardinal `κ`. -/
theorem exists_uncountable_isStrongLimit_gt (c : Cardinal.{u}) :
    ∃ κ : Cardinal.{u}, ℵ₀ < κ ∧ κ.IsStrongLimit ∧ c < κ := by
  refine ⟨ℶ_ (c.ord + ω), aleph0_lt_beth_add_omega c.ord,
    isStrongLimit_beth_add_omega c.ord, ?_⟩
  exact (le_beth_ord c).trans_lt
    (beth_lt_beth.2 (lt_add_of_pos_right c.ord Ordinal.omega0_pos))

/-- Uncountable strong limit cardinals are closed under binary cardinal addition. -/
theorem isStrongLimit_add_lt {κ : Cardinal.{u}} (hκ₀ : ℵ₀ < κ) (hκ : κ.IsStrongLimit)
    {a b : Cardinal.{u}} (ha : a < κ) (hb : b < κ) : a + b < κ := by
  let c := max (max a b) ℵ₀
  have hc : c < κ := max_lt (max_lt ha hb) hκ₀
  have hadd : a + b ≤ c :=
    (add_le_add ((le_max_left a b).trans (le_max_left _ _))
      ((le_max_right a b).trans (le_max_left _ _))).trans_eq
      (add_eq_self (le_max_right _ _))
  exact hadd.trans_lt ((cantor c).trans (hκ.isStrongPrelimit hc))

/-- Uncountable strong limit cardinals are closed under binary cardinal multiplication. -/
theorem isStrongLimit_mul_lt {κ : Cardinal.{u}} (hκ₀ : ℵ₀ < κ) (hκ : κ.IsStrongLimit)
    {a b : Cardinal.{u}} (ha : a < κ) (hb : b < κ) : a * b < κ := by
  let c := max (max a b) ℵ₀
  have hc : c < κ := max_lt (max_lt ha hb) hκ₀
  have hmul : a * b ≤ c :=
    (mul_le_mul' ((le_max_left a b).trans (le_max_left _ _))
      ((le_max_right a b).trans (le_max_left _ _))).trans_eq
      (mul_eq_self (le_max_right _ _))
  exact hmul.trans_lt ((cantor c).trans (hκ.isStrongPrelimit hc))

/-- Uncountable strong limit cardinals are closed under binary cardinal exponentiation. -/
theorem isStrongLimit_power_lt {κ : Cardinal.{u}} (hκ₀ : ℵ₀ < κ) (hκ : κ.IsStrongLimit)
    {a b : Cardinal.{u}} (ha : a < κ) (hb : b < κ) : a ^ b < κ := by
  let c := max (max a b) ℵ₀
  have hc : c < κ := max_lt (max_lt ha hb) hκ₀
  have hc0 : ℵ₀ ≤ c := le_max_right _ _
  have hc_ne : c ≠ 0 := (aleph0_pos.trans_le hc0).ne'
  have hpow : a ^ b ≤ 2 ^ c :=
    ((power_le_power_right ((le_max_left a b).trans (le_max_left _ _))).trans
      (power_le_power_left hc_ne ((le_max_right a b).trans (le_max_left _ _)))).trans_eq
      (power_self_eq hc0)
  exact hpow.trans_lt (hκ.isStrongPrelimit hc)

/-- The Beth cardinal `ℶ_ ω` is a strong limit cardinal. -/
theorem isStrongLimit_beth_omega : (ℶ_ (ω : Ordinal.{u})).IsStrongLimit := by
  simpa only [zero_add] using isStrongLimit_beth_add_omega (0 : Ordinal.{u})

/-- The Beth cardinal `ℶ_ ω` is strictly greater than `ℵ₀`. -/
theorem aleph0_lt_beth_omega : ℵ₀ < (ℶ_ (ω : Ordinal.{u})) := by
  simpa only [zero_add] using aleph0_lt_beth_add_omega (0 : Ordinal.{u})

/-- The cardinal `1` is not a strong limit cardinal. -/
theorem not_isStrongLimit_one : ¬ (1 : Cardinal.{u}).IsStrongLimit := by
  intro h
  have hlt : (2 : Cardinal.{u}) ^ (0 : Cardinal.{u}) < 1 := h.isStrongPrelimit zero_lt_one
  simp at hlt

/-- No successor cardinal `Order.succ c` is a strong limit cardinal. -/
theorem not_isStrongLimit_succ (c : Cardinal.{u}) : ¬ (Order.succ c).IsStrongLimit :=
  fun h ↦ Order.not_isSuccLimit_succ c h.isSuccLimit

end PaperLib.Cardinal
