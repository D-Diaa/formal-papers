/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.SpecialFunctions.PowerSum.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.WLOG

/-!
# Distributivity, Dual Cancellation, Power Reindexing, and Qualitative Modes for Power Sums

This module establishes the full and conormal distributivity laws relating `(*)`,
`ENNReal.cotensor`, and `ENNReal.mulImp` with `ENNReal.pAdd` and `ENNReal.pCoadd` on `ℝ≥0∞`,
together with the mixed max-product inequality, dual cancellation thresholds, exponent reindexing
identities across finite positive exponents, and qualitative Boolean truth projections (`0 < ·`
and `1 ≤ ·`).

All results are proved under standard Lean axioms.

## Main results

- `ENNReal.mul_pAdd`, `ENNReal.pAdd_mul`, `ENNReal.cotensor_pCoadd`, `ENNReal.pCoadd_cotensor`,
  `ENNReal.cotensor_pAdd`, `ENNReal.pAdd_cotensor`, `ENNReal.mul_pCoadd`, `ENNReal.pCoadd_mul`:
  full and conormal distributivity of multiplication and cotensor over `pAdd` and `pCoadd`.
- `ENNReal.mulImp_pCoadd_right`, `ENNReal.pAdd_mulImp_left`, `ENNReal.mulImp_pAdd_right`,
  `ENNReal.pCoadd_mulImp_left`, `ENNReal.cotensor_mulImp_cotensor`: residuated implication laws.
- `ENNReal.pAdd_mul_pCoadd_le_sup_mul`: mixed max-product bound.
- `ENNReal.one_le_pCoadd_pAdd_iff`, `ENNReal.pCoadd_pAdd_inv_eq_one`,
  `ENNReal.one_le_pCoadd_top_pAdd`: exact dual cancellation thresholds and identities.
- `ENNReal.rpow_pAdd`, `ENNReal.rpow_pCoadd`: power reindexing across finite positive exponents.
- `ENNReal.pos_mul_iff`, `ENNReal.pos_pAdd_iff`, `ENNReal.pos_pCoadd_iff`,
  `ENNReal.pos_cotensor_of_pos`, `ENNReal.pos_or_of_pos_cotensor`,
  `ENNReal.one_le_mul_of_one_le`, `ENNReal.one_le_cotensor_of_one_le`,
  `ENNReal.one_le_or_of_one_le_cotensor`, `ENNReal.one_le_pAdd_of_one_le_or`,
  `ENNReal.one_le_pAdd_top_iff`, `ENNReal.one_le_or_of_one_le_pAdd_top`,
  `ENNReal.exists_lt_one_one_le_pAdd`, `ENNReal.one_le_and_of_one_le_pCoadd`,
  `ENNReal.one_le_pCoadd_top_iff`, `ENNReal.one_le_pCoadd_top_of_one_le`,
  `ENNReal.two_inv_rpow_le_pCoadd_of_one_le`, `ENNReal.pCoadd_one_one_lt_one`,
  `ENNReal.one_le_inv_of_lt_one`: qualitative Boolean truth projections and counterexamples.
-/

public section

noncomputable section

open scoped ENNReal NNReal

namespace ENNReal

/-! ### Distributivity laws -/

private theorem mul_sup_eq_sup_mul (a b c : ℝ≥0∞) : a * (b ⊔ c) = (a * b) ⊔ (a * c) := by
  rcases le_total b c with hbc | hcb
  · rw [sup_eq_right.mpr hbc, sup_eq_right.mpr (by gcongr)]
  · rw [sup_eq_left.mpr hcb, sup_eq_left.mpr (by gcongr)]

/-- Multiplication left-distributes over `ENNReal.pAdd` for `0 < p`. -/
theorem mul_pAdd {p : ℝ≥0∞} (hp : 0 < p) (a b c : ℝ≥0∞) :
    a * pAdd p b c = pAdd p (a * b) (a * c) := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simpa only [pAdd_top] using mul_sup_eq_sup_mul a b c
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  have hri : 0 ≤ p.toReal⁻¹ := (inv_pos.mpr hr).le
  rw [pAdd_of_ne_top hpt, pAdd_of_ne_top hpt]
  calc
    a * (b ^ p.toReal + c ^ p.toReal) ^ p.toReal⁻¹
        = (a ^ p.toReal) ^ p.toReal⁻¹ * (b ^ p.toReal + c ^ p.toReal) ^ p.toReal⁻¹ := by
          rw [ENNReal.rpow_rpow_inv hr.ne']
    _ = (a ^ p.toReal * (b ^ p.toReal + c ^ p.toReal)) ^ p.toReal⁻¹ := by
          rw [← ENNReal.mul_rpow_of_nonneg _ _ hri]
    _ = ((a * b) ^ p.toReal + (a * c) ^ p.toReal) ^ p.toReal⁻¹ := by
          rw [mul_add, ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_rpow_of_nonneg _ _ hr.le]

/-- Multiplication right-distributes over `ENNReal.pAdd` for `0 < p`. -/
theorem pAdd_mul {p : ℝ≥0∞} (hp : 0 < p) (a b c : ℝ≥0∞) :
    pAdd p a b * c = pAdd p (a * c) (b * c) := by
  simp only [mul_comm _ c, mul_pAdd hp]

/-- Disjunctive multiplication left-distributes over `ENNReal.pCoadd` for `0 < p`. -/
theorem cotensor_pCoadd {p : ℝ≥0∞} (hp : 0 < p) (a b c : ℝ≥0∞) :
    cotensor a (pCoadd p b c) = pCoadd p (cotensor a b) (cotensor a c) := by
  rw [cotensor_def, inv_pCoadd, mul_pAdd hp, ← inv_cotensor, ← inv_cotensor, pCoadd_def]

/-- Disjunctive multiplication right-distributes over `ENNReal.pCoadd` for `0 < p`. -/
theorem pCoadd_cotensor {p : ℝ≥0∞} (hp : 0 < p) (a b c : ℝ≥0∞) :
    cotensor (pCoadd p a b) c = pCoadd p (cotensor a c) (cotensor b c) := by
  simp only [cotensor_comm _ c, cotensor_pCoadd hp]

/-- Conormal distributivity: disjunctive multiplication left-distributes over `ENNReal.pAdd`
for `0 < p`. -/
theorem cotensor_pAdd {p : ℝ≥0∞} (hp : 0 < p) (a b c : ℝ≥0∞) :
    cotensor a (pAdd p b c) = pAdd p (cotensor a b) (cotensor a c) := by
  rcases eq_or_ne a ⊤ with rfl | hat
  · rw [top_cotensor, top_cotensor, top_cotensor, pAdd_top_right hp]
  rcases eq_or_ne a 0 with rfl | ha0
  · by_cases hbc : b = ⊤ ∨ c = ⊤
    · rcases hbc with rfl | rfl
      · rw [top_pAdd hp, cotensor_top, top_pAdd hp]
      · rw [pAdd_top_right hp, cotensor_top, pAdd_top_right hp]
    · obtain ⟨hbt, hct⟩ := not_or.mp hbc
      have hpbt : pAdd p b c ≠ ⊤ := by simp [hp, hbt, hct]
      rw [zero_cotensor_of_ne_top hpbt, zero_cotensor_of_ne_top hbt,
        zero_cotensor_of_ne_top hct, pAdd_zero hp]
  · rw [cotensor_eq_mul (Or.inl ha0) (Or.inl hat), mul_pAdd hp,
      cotensor_eq_mul (Or.inl ha0) (Or.inl hat), cotensor_eq_mul (Or.inl ha0) (Or.inl hat)]

/-- Conormal distributivity: disjunctive multiplication right-distributes over `ENNReal.pAdd`
for `0 < p`. -/
theorem pAdd_cotensor {p : ℝ≥0∞} (hp : 0 < p) (a b c : ℝ≥0∞) :
    cotensor (pAdd p a b) c = pAdd p (cotensor a c) (cotensor b c) := by
  simp only [cotensor_comm _ c, cotensor_pAdd hp]

/-- Conormal distributivity: multiplication left-distributes over `ENNReal.pCoadd` for `0 < p`. -/
theorem mul_pCoadd {p : ℝ≥0∞} (hp : 0 < p) (a b c : ℝ≥0∞) :
    a * pCoadd p b c = pCoadd p (a * b) (a * c) := by
  rcases eq_or_ne a 0 with rfl | ha0
  · simp [hp]
  rcases eq_or_ne a ⊤ with rfl | hat
  · by_cases hbc : b = 0 ∨ c = 0
    · rcases hbc with rfl | rfl
      · simp [hp]
      · simp [hp]
    · obtain ⟨hb0, hc0⟩ := not_or.mp hbc
      have hpc0 : pCoadd p b c ≠ 0 := by simp [hp, hb0, hc0]
      rw [top_mul hpc0, top_mul hb0, top_mul hc0, pCoadd_top_right hp]
  · rw [← cotensor_eq_mul (Or.inl ha0) (Or.inl hat),
      ← cotensor_eq_mul (Or.inl ha0) (Or.inl hat),
      ← cotensor_eq_mul (Or.inl ha0) (Or.inl hat), cotensor_pCoadd hp]

/-- Conormal distributivity: multiplication right-distributes over `ENNReal.pCoadd` for `0 < p`. -/
theorem pCoadd_mul {p : ℝ≥0∞} (hp : 0 < p) (a b c : ℝ≥0∞) :
    pCoadd p a b * c = pCoadd p (a * c) (b * c) := by
  simp only [mul_comm _ c, mul_pCoadd hp]

/-- `ENNReal.mulImp` right-distributes over `ENNReal.pCoadd` for `0 < p`. -/
theorem mulImp_pCoadd_right {p : ℝ≥0∞} (hp : 0 < p) (c a b : ℝ≥0∞) :
    mulImp c (pCoadd p a b) = pCoadd p (mulImp c a) (mulImp c b) := by
  simp only [mulImp_eq_inv_cotensor, cotensor_pCoadd hp]

/-- `ENNReal.mulImp` sends `ENNReal.pAdd` on the left to `ENNReal.pCoadd` for `0 < p`. -/
theorem pAdd_mulImp_left {p : ℝ≥0∞} (hp : 0 < p) (a b c : ℝ≥0∞) :
    mulImp (pAdd p a b) c = pCoadd p (mulImp a c) (mulImp b c) := by
  rw [mulImp_def, pAdd_mul hp, inv_pAdd, ← mulImp_def, ← mulImp_def]

/-- `ENNReal.mulImp` right-distributes over `ENNReal.pAdd` for `0 < p`. -/
theorem mulImp_pAdd_right {p : ℝ≥0∞} (hp : 0 < p) (c a b : ℝ≥0∞) :
    mulImp c (pAdd p a b) = pAdd p (mulImp c a) (mulImp c b) := by
  simp only [mulImp_eq_inv_cotensor, cotensor_pAdd hp]

/-- `ENNReal.mulImp` sends `ENNReal.pCoadd` on the left to `ENNReal.pAdd` for `0 < p`. -/
theorem pCoadd_mulImp_left {p : ℝ≥0∞} (hp : 0 < p) (a b c : ℝ≥0∞) :
    mulImp (pCoadd p a b) c = pAdd p (mulImp a c) (mulImp b c) := by
  rw [mulImp_def, pCoadd_mul hp, inv_pCoadd, ← mulImp_def, ← mulImp_def]

/-- Disjunctive multiplication of two multiplicative implications equals implication from the
conjunctive product to the disjunctive product. -/
theorem cotensor_mulImp_cotensor (a b c d : ℝ≥0∞) :
    cotensor (mulImp a b) (mulImp c d) = mulImp (a * c) (cotensor b d) := by
  simp only [mulImp_eq_inv_cotensor, ← cotensor_inv_inv]
  calc
    cotensor (cotensor a⁻¹ b) (cotensor c⁻¹ d)
        = cotensor a⁻¹ (cotensor b (cotensor c⁻¹ d)) := cotensor_assoc _ _ _
    _ = cotensor a⁻¹ (cotensor (cotensor b c⁻¹) d) := by rw [cotensor_assoc b c⁻¹ d]
    _ = cotensor a⁻¹ (cotensor (cotensor c⁻¹ b) d) := by rw [cotensor_comm b c⁻¹]
    _ = cotensor a⁻¹ (cotensor c⁻¹ (cotensor b d)) := by rw [cotensor_assoc c⁻¹ b d]
    _ = cotensor (cotensor a⁻¹ c⁻¹) (cotensor b d) := (cotensor_assoc _ _ _).symm

/-! ### Mixing, dual cancellation, and exponent reindexing -/

/-- Mixed product inequality: `pAdd p a b * pCoadd p c d ≤ (a * c) ⊔ (b * d)` for `0 < p`. -/
theorem pAdd_mul_pCoadd_le_sup_mul {p : ℝ≥0∞} (hp : 0 < p) (a b c d : ℝ≥0∞) :
    pAdd p a b * pCoadd p c d ≤ (a * c) ⊔ (b * d) := by
  -- Step 1: Tropical case `p = ⊤` reduces to `(a ⊔ b) * (c ⊓ d) ≤ (a * c) ⊔ (b * d)`.
  rcases eq_or_ne p ⊤ with rfl | hpt
  · simp only [pAdd_top, pCoadd_top]
    rcases le_total a b with hab | hba
    · rw [sup_eq_right.mpr hab]
      exact (by gcongr; exact inf_le_right : b * (c ⊓ d) ≤ b * d).trans le_sup_right
    · rw [sup_eq_left.mpr hba]
      exact (by gcongr; exact inf_le_left : a * (c ⊓ d) ≤ a * c).trans le_sup_left
  -- Step 2: By symmetry, assume `b * d ≤ a * c` and clear `{0, ⊤}` boundary cases.
  wlog h : b * d ≤ a * c generalizing a b c d
  · have h' : a * c ≤ b * d := (le_total (b * d) (a * c)).resolve_left h
    rw [pAdd_comm, pCoadd_comm, sup_comm]
    exact this b a d c h'
  rw [sup_eq_left.mpr h]
  obtain rfl | ha0 := eq_or_ne a 0
  · rw [zero_mul, nonpos_iff_eq_zero, mul_eq_zero] at h
    rcases h with rfl | rfl <;> simp [hp]
  obtain rfl | hc0 := eq_or_ne c 0
  · rw [mul_zero, nonpos_iff_eq_zero, mul_eq_zero] at h
    rcases h with rfl | rfl <;> simp [hp]
  obtain rfl | hb0 := eq_or_ne b 0
  · rw [pAdd_zero hp]
    gcongr
    exact pCoadd_le_left hp c d
  obtain rfl | hd0 := eq_or_ne d 0
  · rw [pCoadd_zero hp, mul_zero]
    exact zero_le
  obtain rfl | hat := eq_or_ne a ⊤
  · rw [top_mul hc0]
    exact le_top
  obtain rfl | hct := eq_or_ne c ⊤
  · rw [mul_top ha0]
    exact le_top
  obtain rfl | hbt := eq_or_ne b ⊤
  · rw [top_mul hd0, top_le_iff] at h
    rw [h]
    exact le_top
  obtain rfl | hdt := eq_or_ne d ⊤
  · rw [mul_top hb0, top_le_iff] at h
    rw [h]
    exact le_top
  -- Step 3: On `(0, ⊤)`, raise to `p.toReal` and clear the harmonic denominator.
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  rw [← ENNReal.rpow_le_rpow_iff hr, ENNReal.mul_rpow_of_nonneg _ _ hr.le,
    pAdd_rpow_toReal hp hpt, pCoadd_rpow_toReal hp hpt]
  have hci0 : c⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hct
  have hciT : c⁻¹ ≠ ⊤ := inv_ne_top.mpr hc0
  have hdi0 : d⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hdt
  have hdiT : d⁻¹ ≠ ⊤ := inv_ne_top.mpr hd0
  have hden0 : c⁻¹ ^ p.toReal + d⁻¹ ^ p.toReal ≠ 0 := by
    simp [ENNReal.rpow_eq_zero_iff_of_pos hr, hci0]
  have hdenT : c⁻¹ ^ p.toReal + d⁻¹ ^ p.toReal ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨ENNReal.rpow_ne_top_of_ne_zero hci0 hciT,
      ENNReal.rpow_ne_top_of_ne_zero hdi0 hdiT⟩
  rw [ENNReal.mul_inv_le_iff hden0 hdenT, mul_add]
  have hc_term : (a * c) ^ p.toReal * c⁻¹ ^ p.toReal = a ^ p.toReal := by
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hr.le, ENNReal.mul_inv_cancel_right hc0 hct]
  have hd_term : b ^ p.toReal ≤ (a * c) ^ p.toReal * d⁻¹ ^ p.toReal := by
    calc
      b ^ p.toReal = (b * d * d⁻¹) ^ p.toReal := by rw [ENNReal.mul_inv_cancel_right hd0 hdt]
      _ = (b * d) ^ p.toReal * d⁻¹ ^ p.toReal := ENNReal.mul_rpow_of_nonneg _ _ hr.le
      _ ≤ (a * c) ^ p.toReal * d⁻¹ ^ p.toReal := by gcongr
  rw [hc_term]
  exact add_le_add le_rfl hd_term

private theorem inv_one_add_add_inv_one_add_le_one (u v : ℝ≥0∞) :
    (1 + u)⁻¹ + (1 + v)⁻¹ ≤ 1 ↔ u⁻¹ ≤ v := by
  -- Step 1: Discharge `{0, ⊤}` boundary cases directly in `ℝ≥0∞`.
  obtain rfl | hu0 := eq_or_ne u 0
  · simp only [add_zero, inv_one, ENNReal.inv_zero, top_le_iff]
    rw [show (1 : ℝ≥0∞) + (1 + v)⁻¹ ≤ 1 ↔ (1 + v)⁻¹ ≤ 0 by
      simpa using ENNReal.add_le_add_iff_left (a := (1 : ℝ≥0∞)) one_ne_top (b := (1 + v)⁻¹)
        (c := 0)]
    simp [nonpos_iff_eq_zero]
  obtain rfl | huT := eq_or_ne u ⊤
  · simp [ENNReal.inv_le_one]
  obtain rfl | hv0 := eq_or_ne v 0
  · simp only [add_zero, inv_one, nonpos_iff_eq_zero, ENNReal.inv_eq_zero]
    rw [show (1 + u)⁻¹ + 1 ≤ 1 ↔ (1 + u)⁻¹ ≤ 0 by
      simpa using ENNReal.add_le_add_iff_right (a := (1 : ℝ≥0∞)) one_ne_top (b := (1 + u)⁻¹)
        (c := 0)]
    simp [nonpos_iff_eq_zero]
  obtain rfl | hvT := eq_or_ne v ⊤
  · simp [ENNReal.inv_le_one]
  -- Step 2: Lift positive finite `u, v` to `ℝ` and clear `(1 + u) * (1 + v) > 0`.
  lift u to ℝ≥0 using huT
  lift v to ℝ≥0 using hvT
  rw [ne_eq, coe_eq_zero] at hu0 hv0
  rw [← coe_inv hu0]
  have h1u : (1 + u : ℝ≥0) ≠ 0 := by positivity
  have h1v : (1 + v : ℝ≥0) ≠ 0 := by positivity
  have hcoe : (1 + (u : ℝ≥0∞))⁻¹ + (1 + (v : ℝ≥0∞))⁻¹ =
      (((1 + u : ℝ≥0)⁻¹ + (1 + v : ℝ≥0)⁻¹ : ℝ≥0) : ℝ≥0∞) := by
    rw [← coe_one, ← coe_add, ← coe_add, ← coe_inv h1u, ← coe_inv h1v, coe_add]
  rw [hcoe, ← coe_one, coe_le_coe, coe_le_coe]
  change ((1 + (u : ℝ))⁻¹ + (1 + (v : ℝ))⁻¹ ≤ 1 ↔ (u : ℝ)⁻¹ ≤ (v : ℝ))
  have hu_pos : (0 : ℝ) < u := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu0)
  have hv_pos : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv0)
  have h1u_pos : (0 : ℝ) < 1 + u := by positivity
  have h1v_pos : (0 : ℝ) < 1 + v := by positivity
  rw [inv_le_iff_one_le_mul₀ hu_pos]
  constructor
  · intro h
    have hmul : ((1 + (u : ℝ))⁻¹ + (1 + (v : ℝ))⁻¹) * ((1 + (u : ℝ)) * (1 + (v : ℝ))) ≤
        1 * ((1 + (u : ℝ)) * (1 + (v : ℝ))) := by gcongr
    have hlhs : ((1 + (u : ℝ))⁻¹ + (1 + (v : ℝ))⁻¹) * ((1 + (u : ℝ)) * (1 + (v : ℝ))) =
        (1 + v) + (1 + u) := by
      field_simp
    rw [hlhs, one_mul] at hmul
    nlinarith
  · intro h
    have hnum : (1 + (v : ℝ)) + (1 + (u : ℝ)) ≤ (1 + (u : ℝ)) * (1 + (v : ℝ)) := by nlinarith
    have hdiv : ((1 + (v : ℝ)) + (1 + (u : ℝ))) / ((1 + (u : ℝ)) * (1 + (v : ℝ))) ≤ 1 :=
      (div_le_one (by positivity)).mpr hnum
    have heq : (1 + (u : ℝ))⁻¹ + (1 + (v : ℝ))⁻¹ =
        ((1 + (v : ℝ)) + (1 + (u : ℝ))) / ((1 + (u : ℝ)) * (1 + (v : ℝ))) := by
      field_simp
    linarith

private theorem inv_one_add_add_inv_one_add_inv (u : ℝ≥0∞) :
    (1 + u)⁻¹ + (1 + u⁻¹)⁻¹ = 1 := by
  obtain rfl | hu0 := eq_or_ne u 0
  · simp
  obtain rfl | huT := eq_or_ne u ⊤
  · simp
  lift u to ℝ≥0 using huT
  rw [ne_eq, coe_eq_zero] at hu0
  have h1u : (1 + u : ℝ≥0) ≠ 0 := by positivity
  have h1ui : (1 + u⁻¹ : ℝ≥0) ≠ 0 := by positivity
  rw [← coe_inv hu0, ← coe_one, ← coe_add, ← coe_add, ← coe_inv h1u, ← coe_inv h1ui, ← coe_add,
    coe_inj]
  ext
  push_cast
  have hu_pos : (0 : ℝ) < u := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hu0)
  field_simp
  ring

private theorem inv_rpow_inv_rpow {r : ℝ} (hr : r ≠ 0) (u : ℝ≥0∞) :
    ((u ^ r⁻¹)⁻¹) ^ r = u⁻¹ := by
  rw [ENNReal.inv_rpow, ENNReal.rpow_inv_rpow hr]

/-- Exact threshold for `1 ≤ pCoadd p (pAdd p 1 x) (pAdd p y 1)` at finite exponents `0 < p < ⊤`. -/
theorem one_le_pCoadd_pAdd_iff {p : ℝ≥0∞} (hp0 : 0 < p) (hpT : p < ⊤) (x y : ℝ≥0∞) :
    1 ≤ pCoadd p (pAdd p 1 x) (pAdd p y 1) ↔ x⁻¹ ≤ y := by
  have hpt : p ≠ ⊤ := hpT.ne
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp0.ne' hpt
  rw [pCoadd_def, ENNReal.one_le_inv, pAdd_of_ne_top hpt, ENNReal.rpow_inv_le_iff hr,
    ENNReal.one_rpow, pAdd_of_ne_top hpt, pAdd_of_ne_top hpt, ENNReal.one_rpow]
  rw [inv_rpow_inv_rpow hr.ne', add_comm (y ^ p.toReal) 1, inv_rpow_inv_rpow hr.ne',
    inv_one_add_add_inv_one_add_le_one, ← ENNReal.inv_rpow, ENNReal.rpow_le_rpow_iff hr]

/-- Exact unit identity `pCoadd p (pAdd p 1 x) (pAdd p x⁻¹ 1) = 1` for all `0 < p`. -/
theorem pCoadd_pAdd_inv_eq_one {p : ℝ≥0∞} (hp : 0 < p) (x : ℝ≥0∞) :
    pCoadd p (pAdd p 1 x) (pAdd p x⁻¹ 1) = 1 := by
  rcases eq_or_ne p ⊤ with rfl | hpt
  · rw [pCoadd_top, pAdd_top, pAdd_top]
    rcases le_total x 1 with hx | hx
    · rw [sup_eq_left.mpr hx, sup_eq_left.mpr (ENNReal.one_le_inv.mpr hx)]
      exact inf_of_le_left (ENNReal.one_le_inv.mpr hx)
    · rw [sup_eq_right.mpr hx, sup_eq_right.mpr (ENNReal.inv_le_one.mpr hx)]
      exact inf_of_le_right hx
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  rw [pCoadd_def, pAdd_of_ne_top hpt, pAdd_of_ne_top hpt, pAdd_of_ne_top hpt,
    ENNReal.one_rpow, inv_rpow_inv_rpow hr.ne', add_comm (x⁻¹ ^ p.toReal) 1,
    inv_rpow_inv_rpow hr.ne', ENNReal.inv_rpow, inv_one_add_add_inv_one_add_inv,
    ENNReal.one_rpow, inv_one]

/-- In the tropical case `p = ⊤`, `1 ≤ pCoadd ⊤ (pAdd ⊤ 1 x) (pAdd ⊤ y 1)` holds unconditionally. -/
theorem one_le_pCoadd_top_pAdd (x y : ℝ≥0∞) :
    1 ≤ pCoadd ⊤ (pAdd ⊤ 1 x) (pAdd ⊤ y 1) := by
  rw [pCoadd_top, pAdd_top, pAdd_top]
  exact le_inf le_sup_left le_sup_right

/-- Power reindexing isomorphism for `ENNReal.pAdd` between finite positive exponents. -/
theorem rpow_pAdd {p q : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ⊤) (hq : 0 < q) (hqt : q ≠ ⊤)
    (a b : ℝ≥0∞) :
    (pAdd p a b) ^ (p.toReal / q.toReal) =
      pAdd q (a ^ (p.toReal / q.toReal)) (b ^ (p.toReal / q.toReal)) := by
  have hpr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  have hqr : 0 < q.toReal := ENNReal.toReal_pos hq.ne' hqt
  rw [pAdd_of_ne_top hpt, pAdd_of_ne_top hqt, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, div_mul_cancel₀ _ hqr.ne']
  congr 2
  field_simp

/-- Power reindexing isomorphism for `ENNReal.pCoadd` between finite positive exponents. -/
theorem rpow_pCoadd {p q : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ⊤) (hq : 0 < q) (hqt : q ≠ ⊤)
    (a b : ℝ≥0∞) :
    (pCoadd p a b) ^ (p.toReal / q.toReal) =
      pCoadd q (a ^ (p.toReal / q.toReal)) (b ^ (p.toReal / q.toReal)) := by
  rw [pCoadd_def, pCoadd_def, ENNReal.inv_rpow, rpow_pAdd hp hpt hq hqt,
    ENNReal.inv_rpow, ENNReal.inv_rpow]

/-! ### Qualitative modes (`0 < ·` and `1 ≤ ·`) -/

/-- Additive qualitative mode preserves conjunctive multiplication as conjunction. -/
theorem pos_mul_iff (a b : ℝ≥0∞) : 0 < a * b ↔ 0 < a ∧ 0 < b :=
  ENNReal.mul_pos_iff

/-- Additive qualitative mode preserves `ENNReal.pAdd` as disjunction for `0 < p`. -/
@[simp]
theorem pos_pAdd_iff {p : ℝ≥0∞} (hp : 0 < p) (a b : ℝ≥0∞) :
    0 < pAdd p a b ↔ 0 < a ∨ 0 < b := by
  rw [pos_iff_ne_zero, ne_eq, pAdd_eq_zero_iff hp, not_and_or]
  simp [pos_iff_ne_zero]

/-- Additive qualitative mode preserves `ENNReal.pCoadd` as conjunction for `0 < p`. -/
@[simp]
theorem pos_pCoadd_iff {p : ℝ≥0∞} (hp : 0 < p) (a b : ℝ≥0∞) :
    0 < pCoadd p a b ↔ 0 < a ∧ 0 < b := by
  simp [pos_iff_ne_zero, pCoadd_eq_zero_iff hp]

/-- Disjunctive multiplication is positive whenever both factors are positive. -/
theorem pos_cotensor_of_pos {a b : ℝ≥0∞} (ha : 0 < a) (hb : 0 < b) : 0 < cotensor a b :=
  pos_cotensor_iff.mpr (Or.inl ⟨ha, hb⟩)

/-- If `0 < cotensor a b`, then at least one factor is positive. -/
theorem pos_or_of_pos_cotensor {a b : ℝ≥0∞} (h : 0 < cotensor a b) : 0 < a ∨ 0 < b := by
  rcases pos_cotensor_iff.mp h with ⟨ha, _⟩ | rfl | rfl
  · exact Or.inl ha
  · exact Or.inl zero_lt_top
  · exact Or.inr zero_lt_top

/-- Multiplicative qualitative mode (`1 ≤ ·`) is laxly preserved by multiplication. -/
theorem one_le_mul_of_one_le {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ a * b :=
  one_le_mul_of_one_le_of_one_le ha hb

/-- `1 ≤ a` and `1 ≤ b` imply `1 ≤ cotensor a b`. -/
theorem one_le_cotensor_of_one_le {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) : 1 ≤ cotensor a b :=
  (one_le_mul_of_one_le ha hb).trans (mul_le_cotensor a b)

/-- Multiplicative qualitative mode (`1 ≤ ·`) is colaxly preserved by `ENNReal.cotensor`:
`1 ≤ cotensor a b → 1 ≤ a ∨ 1 ≤ b`. -/
theorem one_le_or_of_one_le_cotensor {a b : ℝ≥0∞} (h : 1 ≤ cotensor a b) : 1 ≤ a ∨ 1 ≤ b := by
  by_contra hnot
  obtain ⟨ha, hb⟩ := not_or.mp hnot
  rw [not_le] at ha hb
  have hlt : cotensor a b < 1 := by
    rw [cotensor_eq_mul_of_ne_top (ha.trans one_lt_top).ne (hb.trans one_lt_top).ne]
    calc
      a * b ≤ 1 * b := by gcongr
      _ = b := one_mul b
      _ < 1 := hb
  exact h.not_gt hlt

/-- Multiplicative qualitative mode (`1 ≤ ·`) is laxly preserved by `ENNReal.pAdd` for `0 < p`. -/
theorem one_le_pAdd_of_one_le_or {p : ℝ≥0∞} (hp : 0 < p) {a b : ℝ≥0∞} (h : 1 ≤ a ∨ 1 ≤ b) :
    1 ≤ pAdd p a b := by
  rcases h with ha | hb
  · exact ha.trans (left_le_pAdd hp a b)
  · exact hb.trans (right_le_pAdd hp a b)

/-- At `p = ⊤`, `1 ≤ pAdd ⊤ a b ↔ 1 ≤ a ∨ 1 ≤ b`. -/
theorem one_le_pAdd_top_iff (a b : ℝ≥0∞) : 1 ≤ pAdd ⊤ a b ↔ 1 ≤ a ∨ 1 ≤ b := by
  rw [pAdd_top, le_sup_iff]

/-- At `p = ⊤`, `1 ≤ pAdd ⊤ a b → 1 ≤ a ∨ 1 ≤ b`. -/
theorem one_le_or_of_one_le_pAdd_top {a b : ℝ≥0∞} (h : 1 ≤ pAdd ⊤ a b) : 1 ≤ a ∨ 1 ≤ b :=
  (one_le_pAdd_top_iff a b).mp h

/-- For `0 < p < ⊤`, `1 ≤ pAdd p a a` can hold with `a < 1`, witnessing that `1 ≤ pAdd p · ·`
does not imply `1 ≤ a ∨ 1 ≤ b` when `p < ⊤`. -/
theorem exists_lt_one_one_le_pAdd {p : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ⊤) :
    ∃ a : ℝ≥0∞, a < 1 ∧ 1 ≤ pAdd p a a := by
  refine ⟨(2 : ℝ≥0∞)⁻¹ ^ p.toReal⁻¹, ?_, ?_⟩
  · have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
    exact ENNReal.rpow_lt_one (ENNReal.inv_lt_one.mpr one_lt_two) (inv_pos.mpr hr)
  · rw [pAdd_self hp, ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
      ENNReal.mul_inv_cancel two_ne_zero ofNat_ne_top, ENNReal.one_rpow]

/-- Multiplicative qualitative mode (`1 ≤ ·`) is colaxly preserved by `ENNReal.pCoadd` for `0 < p`:
`1 ≤ pCoadd p a b → 1 ≤ a ∧ 1 ≤ b`. -/
theorem one_le_and_of_one_le_pCoadd {p : ℝ≥0∞} (hp : 0 < p) {a b : ℝ≥0∞}
    (h : 1 ≤ pCoadd p a b) : 1 ≤ a ∧ 1 ≤ b :=
  ⟨h.trans (pCoadd_le_left hp a b), h.trans (pCoadd_le_right hp a b)⟩

/-- At `p = ⊤`, `1 ≤ pCoadd ⊤ a b ↔ 1 ≤ a ∧ 1 ≤ b`. -/
theorem one_le_pCoadd_top_iff (a b : ℝ≥0∞) : 1 ≤ pCoadd ⊤ a b ↔ 1 ≤ a ∧ 1 ≤ b := by
  rw [pCoadd_top, le_inf_iff]

/-- At `p = ⊤`, `1 ≤ a → 1 ≤ b → 1 ≤ pCoadd ⊤ a b`. -/
theorem one_le_pCoadd_top_of_one_le {a b : ℝ≥0∞} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    1 ≤ pCoadd ⊤ a b :=
  (one_le_pCoadd_top_iff a b).mpr ⟨ha, hb⟩

/-- Quantitative lower bound for `ENNReal.pCoadd` when `1 ≤ a` and `1 ≤ b`:
`(2 : ℝ≥0∞)⁻¹ ^ p.toReal⁻¹ ≤ pCoadd p a b` for `0 < p`. -/
theorem two_inv_rpow_le_pCoadd_of_one_le {p : ℝ≥0∞} (hp : 0 < p) {a b : ℝ≥0∞}
    (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (2 : ℝ≥0∞)⁻¹ ^ p.toReal⁻¹ ≤ pCoadd p a b := by
  calc
    (2 : ℝ≥0∞)⁻¹ ^ p.toReal⁻¹ = (2 : ℝ≥0∞)⁻¹ ^ p.toReal⁻¹ * 1 := (mul_one _).symm
    _ = pCoadd p 1 1 := (pCoadd_self hp 1).symm
    _ ≤ pCoadd p a b := pCoadd_mono ha hb

/-- For finite `0 < p < ⊤`, `pCoadd p 1 1 < 1`, witnessing that `1 ≤ a ∧ 1 ≤ b` does not
imply `1 ≤ pCoadd p a b` when `p < ⊤`. -/
theorem pCoadd_one_one_lt_one {p : ℝ≥0∞} (hp : 0 < p) (hpt : p ≠ ⊤) :
    pCoadd p 1 1 < 1 := by
  have hr : 0 < p.toReal := ENNReal.toReal_pos hp.ne' hpt
  rw [pCoadd_self hp, mul_one]
  exact ENNReal.rpow_lt_one (ENNReal.inv_lt_one.mpr one_lt_two) (inv_pos.mpr hr)

/-- Inversion maps values below `1` to values at least `1`. -/
theorem one_le_inv_of_lt_one {a : ℝ≥0∞} (ha : a < 1) : 1 ≤ a⁻¹ :=
  ENNReal.one_le_inv.mpr ha.le

end ENNReal
