/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import PaperLib.Analysis.Sobolev.OneDimensionalExtension.Basic
import Mathlib.LinearAlgebra.Vandermonde

/-!
# Hestenes Reflection Weights, Smooth Cutoffs, and Uniform `L^q` Boundedness

This module formalizes the real-variable and `L^q` core of the Hestenes--Rogers extension
operator from bounded intervals to the real line:

1. **Lagrange reflection weights**: existence of weights `c_0, ..., c_m : ℝ` at nodes
   `α_j = -(j + 1)⁻¹ < 0` satisfying `∑ j, c_j * α_j ^ i = 1` for all `0 ≤ i ≤ m` via
   Vandermonde invertibility (`OneDimensionalSobolev.exists_lagrange_reflection_weights`,
   `OneDimensionalSobolev.hestenesWeights`, `OneDimensionalSobolev.hestenesWeights_spec`,
   `OneDimensionalSobolev.hestenesWeights_spec_nat`).
2. **Smooth cutoff and Hestenes extension**: the `C^∞` cutoff
   `OneDimensionalSobolev.hestenesCutoff`, the endpoint-localized pieces
   `OneDimensionalSobolev.hestenesLeft` and `OneDimensionalSobolev.hestenesRight`, the one-sided
   reflection operator `OneDimensionalSobolev.hestenesReflect`, and the interval-to-line Hestenes
   extension `OneDimensionalSobolev.hestenesExtend`, together with exact reproduction on `[a, b]`
   and `(a, b)` and linearity.
3. **Measurability, congruence a.e., and uniform `L^q` boundedness**: affine Lebesgue measure
   helpers (`OneDimensionalSobolev.map_affine_volume`,
   `OneDimensionalSobolev.quasiMeasurePreserving_affine_volume`,
   `OneDimensionalSobolev.mapsTo_Ioo_left`, `OneDimensionalSobolev.mapsTo_Ioo_right`), a.e.
   congruence and measurability (`OneDimensionalSobolev.hestenesExtend_congr_ae`,
   `OneDimensionalSobolev.measurable_hestenesExtend`,
   `OneDimensionalSobolev.aestronglyMeasurable_hestenesExtend`), the one-sided reflection `L^q`
   estimate (`OneDimensionalSobolev.eLpNorm_reflectSum_le`), and uniform `L^q` boundedness for all
   `a < b` and `1 ≤ q ≤ ∞` with constant depending only on `m`
   (`OneDimensionalSobolev.eLpNorm_hestenesExtend_le`).

## Main declarations

* `OneDimensionalSobolev.exists_lagrange_reflection_weights`,
  `OneDimensionalSobolev.hestenesWeights`, `OneDimensionalSobolev.hestenesWeights_spec`,
  `OneDimensionalSobolev.hestenesWeights_spec_nat`
* `OneDimensionalSobolev.hestenesCutoff`, `OneDimensionalSobolev.hestenesCutoff_def`,
  `OneDimensionalSobolev.contDiff_hestenesCutoff`,
  `OneDimensionalSobolev.continuous_hestenesCutoff`,
  `OneDimensionalSobolev.measurable_hestenesCutoff`,
  `OneDimensionalSobolev.hestenesCutoff_nonneg`, `OneDimensionalSobolev.hestenesCutoff_le_one`,
  `OneDimensionalSobolev.abs_hestenesCutoff_le_one`,
  `OneDimensionalSobolev.abs_one_sub_hestenesCutoff_le_one`,
  `OneDimensionalSobolev.hestenesCutoff_eq_one_of_le`,
  `OneDimensionalSobolev.hestenesCutoff_eq_zero_of_ge`
* `OneDimensionalSobolev.hestenesLeft`, `OneDimensionalSobolev.hestenesLeft_def`,
  `OneDimensionalSobolev.hestenesRight`, `OneDimensionalSobolev.hestenesRight_def`,
  `OneDimensionalSobolev.hestenesReflect`, `OneDimensionalSobolev.hestenesReflect_def`,
  `OneDimensionalSobolev.hestenesReflect_of_nonneg`,
  `OneDimensionalSobolev.hestenesReflect_of_neg`, `OneDimensionalSobolev.hestenesExtend`,
  `OneDimensionalSobolev.hestenesExtend_def`
* `OneDimensionalSobolev.hestenesExtend_eqOn_Icc`,
  `OneDimensionalSobolev.hestenesExtend_eqOn_Ioo`,
  `OneDimensionalSobolev.hestenesExtend_of_mem_Ioo`, `OneDimensionalSobolev.hestenesExtend_zero`,
  `OneDimensionalSobolev.hestenesExtend_add`, `OneDimensionalSobolev.hestenesExtend_smul`,
  `OneDimensionalSobolev.hestenesExtend_neg`, `OneDimensionalSobolev.hestenesExtend_sub`
* `OneDimensionalSobolev.map_affine_volume`,
  `OneDimensionalSobolev.quasiMeasurePreserving_affine_volume`,
  `OneDimensionalSobolev.mapsTo_Ioo_left`, `OneDimensionalSobolev.mapsTo_Ioo_right`,
  `OneDimensionalSobolev.hestenesExtend_congr_ae`,
  `OneDimensionalSobolev.measurable_hestenesExtend`,
  `OneDimensionalSobolev.aestronglyMeasurable_hestenesExtend`,
  `OneDimensionalSobolev.eLpNorm_reflectSum_le`,
  `OneDimensionalSobolev.eLpNorm_hestenesExtend_le`
-/

public section

noncomputable section

open Filter MeasureTheory Set TauCeti TopologicalSpace
open scoped ContDiff ENNReal Topology

namespace OneDimensionalSobolev

/-! ### Section 1: Lagrange reflection weights -/

section ReflectionWeights

/-- **Existence of Lagrange reflection weights.** For every `m : ℕ`, there exist real weights
`c : Fin (m + 1) → ℝ` satisfying `∑ j, c j * (-((j.1 : ℝ) + 1)⁻¹) ^ i.1 = 1` for all
`i : Fin (m + 1)`. -/
theorem exists_lagrange_reflection_weights (m : ℕ) :
    ∃ c : Fin (m + 1) → ℝ,
      ∀ i : Fin (m + 1), ∑ j : Fin (m + 1), c j * (-((j.1 : ℝ) + 1)⁻¹) ^ i.1 = 1 := by
  let α : Fin (m + 1) → ℝ := fun j ↦ -((j.1 : ℝ) + 1)⁻¹
  let V : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ := Matrix.vandermonde α
  have hdetV : V.det ≠ 0 := by
    refine Matrix.det_vandermonde_ne_zero_iff.mpr fun i j hij ↦ ?_
    have hij' : (i.1 : ℝ) + 1 = (j.1 : ℝ) + 1 := by
      simpa only [α, neg_inj, inv_inj] using hij
    exact Fin.ext (by exact_mod_cast add_right_cancel hij')
  have hdetT : V.transpose.det ≠ 0 := by rw [Matrix.det_transpose]; exact hdetV
  let c : Fin (m + 1) → ℝ := V.transpose.det⁻¹ • V.transpose.cramer (fun _ ↦ (1 : ℝ))
  refine ⟨c, fun i ↦ ?_⟩
  have hmul : V.transpose.mulVec c = fun _ ↦ (1 : ℝ) := by
    rw [show c = V.transpose.det⁻¹ • V.transpose.cramer (fun _ ↦ (1 : ℝ)) from rfl,
      Matrix.mulVec_smul, Matrix.mulVec_cramer, smul_smul, inv_mul_cancel₀ hdetT, one_smul]
  simpa only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, V, Matrix.vandermonde_apply,
    mul_comm] using congrFun hmul i

/-- Canonical Lagrange reflection weights `c_0, ..., c_m` at `1` for nodes `-(j + 1)⁻¹ < 0`. -/
noncomputable def hestenesWeights (m : ℕ) : Fin (m + 1) → ℝ :=
  (exists_lagrange_reflection_weights m).choose

/-- Defining moment identity `∑ j, hestenesWeights m j * (-((j.1 : ℝ) + 1)⁻¹) ^ i.1 = 1` for
`i : Fin (m + 1)`. -/
theorem hestenesWeights_spec (m : ℕ) (i : Fin (m + 1)) :
    ∑ j : Fin (m + 1), hestenesWeights m j * (-((j.1 : ℝ) + 1)⁻¹) ^ i.1 = 1 :=
  (exists_lagrange_reflection_weights m).choose_spec i

/-- Moment identity for `hestenesWeights` indexed by a natural number `i ≤ m`. -/
theorem hestenesWeights_spec_nat (m : ℕ) {i : ℕ} (hi : i ≤ m) :
    ∑ j : Fin (m + 1), hestenesWeights m j * (-((j.1 : ℝ) + 1)⁻¹) ^ i = 1 :=
  hestenesWeights_spec m ⟨i, Nat.lt_succ_of_le hi⟩

end ReflectionWeights

/-! ### Section 2: Smooth cutoff, reflection, and Hestenes extension operator -/

section HestenesDefinition

/-- Smooth cutoff on `[a, b]` transitioning from `1` on `(-∞, (2a + b)/3]` to `0` on
`[(a + 2b)/3, ∞)` when `a < b`. -/
def hestenesCutoff (a b : ℝ) (x : ℝ) : ℝ :=
  1 - Real.smoothTransition ((x - (2 * a + b) / 3) / ((b - a) / 3))

/-- Definitional formula for `OneDimensionalSobolev.hestenesCutoff`. -/
theorem hestenesCutoff_def (a b x : ℝ) :
    hestenesCutoff a b x = 1 - Real.smoothTransition ((x - (2 * a + b) / 3) / ((b - a) / 3)) :=
  (rfl)

/-- `OneDimensionalSobolev.hestenesCutoff a b` is globally `C^∞` on `ℝ`. -/
theorem contDiff_hestenesCutoff (a b : ℝ) : ContDiff ℝ ∞ (hestenesCutoff a b) :=
  contDiff_const.sub (Real.smoothTransition.contDiff.comp (by fun_prop))

/-- `OneDimensionalSobolev.hestenesCutoff a b` is continuous on `ℝ`. -/
theorem continuous_hestenesCutoff (a b : ℝ) : Continuous (hestenesCutoff a b) :=
  (contDiff_hestenesCutoff a b).continuous

/-- `OneDimensionalSobolev.hestenesCutoff a b` is Borel measurable on `ℝ`. -/
theorem measurable_hestenesCutoff (a b : ℝ) : Measurable (hestenesCutoff a b) :=
  (continuous_hestenesCutoff a b).measurable

/-- `0 ≤ hestenesCutoff a b x` for every `x : ℝ`. -/
theorem hestenesCutoff_nonneg (a b x : ℝ) : 0 ≤ hestenesCutoff a b x :=
  sub_nonneg.mpr (Real.smoothTransition.le_one _)

/-- `hestenesCutoff a b x ≤ 1` for every `x : ℝ`. -/
theorem hestenesCutoff_le_one (a b x : ℝ) : hestenesCutoff a b x ≤ 1 :=
  sub_le_self _ (Real.smoothTransition.nonneg _)

/-- `|hestenesCutoff a b x| ≤ 1` for every `x : ℝ`. -/
theorem abs_hestenesCutoff_le_one (a b x : ℝ) : |hestenesCutoff a b x| ≤ 1 :=
  abs_le.mpr ⟨by linarith [hestenesCutoff_nonneg a b x], hestenesCutoff_le_one a b x⟩

/-- `|1 - hestenesCutoff a b x| ≤ 1` for every `x : ℝ`. -/
theorem abs_one_sub_hestenesCutoff_le_one (a b x : ℝ) : |1 - hestenesCutoff a b x| ≤ 1 :=
  abs_le.mpr
    ⟨by linarith [hestenesCutoff_le_one a b x], by linarith [hestenesCutoff_nonneg a b x]⟩

/-- When `a < b`, `hestenesCutoff a b` equals `1` on `(-∞, (2a + b)/3]`. -/
theorem hestenesCutoff_eq_one_of_le {a b : ℝ} (hab : a < b) {x : ℝ}
    (hx : x ≤ (2 * a + b) / 3) : hestenesCutoff a b x = 1 := by
  have harg : (x - (2 * a + b) / 3) / ((b - a) / 3) ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) (by linarith)
  rw [hestenesCutoff_def, Real.smoothTransition.zero_of_nonpos harg, sub_zero]

/-- When `a < b`, `hestenesCutoff a b` equals `0` on `[(a + 2b)/3, ∞)`. -/
theorem hestenesCutoff_eq_zero_of_ge {a b : ℝ} (hab : a < b) {x : ℝ}
    (hx : (a + 2 * b) / 3 ≤ x) : hestenesCutoff a b x = 0 := by
  have harg : 1 ≤ (x - (2 * a + b) / 3) / ((b - a) / 3) := by
    rw [one_le_div (by linarith)]; linarith
  rw [hestenesCutoff_def, Real.smoothTransition.one_of_one_le harg, sub_self]

/-- Left-endpoint localized piece `v_L(t) = 1_{[0, b - a)}(t) χ(a + t) u(a + t)`. -/
def hestenesLeft (a b : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Ico (0 : ℝ) (b - a)).indicator (fun s ↦ hestenesCutoff a b (a + s) * u (a + s)) t

/-- Definitional formula for `OneDimensionalSobolev.hestenesLeft`. -/
theorem hestenesLeft_def (a b : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    hestenesLeft a b u t =
      (Ico (0 : ℝ) (b - a)).indicator (fun s ↦ hestenesCutoff a b (a + s) * u (a + s)) t :=
  (rfl)

@[simp]
theorem hestenesLeft_zero (a b : ℝ) : hestenesLeft a b 0 = 0 := by
  ext t; simp [hestenesLeft_def]

@[simp]
theorem hestenesLeft_add (a b : ℝ) (u v : ℝ → ℝ) :
    hestenesLeft a b (u + v) = hestenesLeft a b u + hestenesLeft a b v := by
  ext t; by_cases ht : t ∈ Ico (0 : ℝ) (b - a) <;> simp [hestenesLeft_def, ht, mul_add]

@[simp]
theorem hestenesLeft_smul (a b c : ℝ) (u : ℝ → ℝ) :
    hestenesLeft a b (c • u) = c • hestenesLeft a b u := by
  ext t; by_cases ht : t ∈ Ico (0 : ℝ) (b - a) <;> simp [hestenesLeft_def, ht, smul_eq_mul]; ring

/-- Right-endpoint localized piece `v_R(t) = 1_{[0, b - a)}(t) (1 - χ(b - t)) u(b - t)`. -/
def hestenesRight (a b : ℝ) (u : ℝ → ℝ) (t : ℝ) : ℝ :=
  (Ico (0 : ℝ) (b - a)).indicator (fun s ↦ (1 - hestenesCutoff a b (b - s)) * u (b - s)) t

/-- Definitional formula for `OneDimensionalSobolev.hestenesRight`. -/
theorem hestenesRight_def (a b : ℝ) (u : ℝ → ℝ) (t : ℝ) :
    hestenesRight a b u t =
      (Ico (0 : ℝ) (b - a)).indicator (fun s ↦ (1 - hestenesCutoff a b (b - s)) * u (b - s)) t :=
  (rfl)

@[simp]
theorem hestenesRight_zero (a b : ℝ) : hestenesRight a b 0 = 0 := by
  ext t; simp [hestenesRight_def]

@[simp]
theorem hestenesRight_add (a b : ℝ) (u v : ℝ → ℝ) :
    hestenesRight a b (u + v) = hestenesRight a b u + hestenesRight a b v := by
  ext t; by_cases ht : t ∈ Ico (0 : ℝ) (b - a) <;> simp [hestenesRight_def, ht, mul_add]

@[simp]
theorem hestenesRight_smul (a b c : ℝ) (u : ℝ → ℝ) :
    hestenesRight a b (c • u) = c • hestenesRight a b u := by
  ext t; by_cases ht : t ∈ Ico (0 : ℝ) (b - a) <;> simp [hestenesRight_def, ht, smul_eq_mul]; ring

/-- One-sided order-`m` Hestenes reflection operator across `t = 0`: equal to `v t` for `t ≥ 0`
and `∑ j, hestenesWeights m j * v (-((j.1 : ℝ) + 1)⁻¹ * t)` for `t < 0`. -/
def hestenesReflect (m : ℕ) (v : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then v t else
    ∑ j : Fin (m + 1), hestenesWeights m j * v (-((j.1 : ℝ) + 1)⁻¹ * t)

/-- Definitional formula for `OneDimensionalSobolev.hestenesReflect`. -/
theorem hestenesReflect_def (m : ℕ) (v : ℝ → ℝ) (t : ℝ) :
    hestenesReflect m v t =
      if 0 ≤ t then v t else
        ∑ j : Fin (m + 1), hestenesWeights m j * v (-((j.1 : ℝ) + 1)⁻¹ * t) :=
  (rfl)

@[simp, grind =]
theorem hestenesReflect_of_nonneg {m : ℕ} {v : ℝ → ℝ} {t : ℝ} (ht : 0 ≤ t) :
    hestenesReflect m v t = v t := ite_eq_left ht

@[simp, grind =]
theorem hestenesReflect_of_neg {m : ℕ} {v : ℝ → ℝ} {t : ℝ} (ht : t < 0) :
    hestenesReflect m v t =
      ∑ j : Fin (m + 1), hestenesWeights m j * v (-((j.1 : ℝ) + 1)⁻¹ * t) :=
  ite_eq_right (not_le.mpr ht)

@[simp]
theorem hestenesReflect_zero (m : ℕ) : hestenesReflect m 0 = 0 := by
  ext t; by_cases ht : 0 ≤ t <;> simp [ht, not_le.mp]

@[simp]
theorem hestenesReflect_add (m : ℕ) (v w : ℝ → ℝ) :
    hestenesReflect m (v + w) = hestenesReflect m v + hestenesReflect m w := by
  ext t; by_cases ht : 0 ≤ t <;> simp [ht, not_le.mp, mul_add, Finset.sum_add_distrib]

@[simp]
theorem hestenesReflect_smul (m : ℕ) (c : ℝ) (v : ℝ → ℝ) :
    hestenesReflect m (c • v) = c • hestenesReflect m v := by
  ext t; by_cases ht : 0 ≤ t <;> simp [ht, not_le.mp, Finset.mul_sum, mul_left_comm]

/-- Order-`m` Hestenes extension operator from `(a, b)` to `ℝ`, defined by reflecting the
left- and right-cutoff pieces across `a` and `b`. -/
def hestenesExtend (a b : ℝ) (m : ℕ) (u : ℝ → ℝ) (x : ℝ) : ℝ :=
  hestenesReflect m (hestenesLeft a b u) (x - a) +
    hestenesReflect m (hestenesRight a b u) (b - x)

/-- Definitional formula for `OneDimensionalSobolev.hestenesExtend`. -/
theorem hestenesExtend_def (a b : ℝ) (m : ℕ) (u : ℝ → ℝ) (x : ℝ) :
    hestenesExtend a b m u x =
      hestenesReflect m (hestenesLeft a b u) (x - a) +
        hestenesReflect m (hestenesRight a b u) (b - x) :=
  (rfl)

/-- For `a < b`, `hestenesExtend a b m u` agrees with `u` on `[a, b]`. -/
theorem hestenesExtend_eqOn_Icc {a b : ℝ} (hab : a < b) (m : ℕ) (u : ℝ → ℝ) :
    EqOn (hestenesExtend a b m u) u (Icc a b) := by
  intro x hx
  have hxL : 0 ≤ x - a := sub_nonneg.mpr hx.1
  have hxR : 0 ≤ b - x := sub_nonneg.mpr hx.2
  rw [hestenesExtend_def, hestenesReflect_of_nonneg hxL, hestenesReflect_of_nonneg hxR]
  rcases eq_or_lt_of_le hx.2 with rfl | hxb
  · have hnot : x - a ∉ Ico (0 : ℝ) (x - a) := fun h ↦ lt_irrefl _ h.2
    have hmem : (0 : ℝ) ∈ Ico (0 : ℝ) (x - a) := ⟨le_rfl, sub_pos.mpr hab⟩
    rw [hestenesLeft_def, hestenesRight_def, Set.indicator_of_notMem hnot, sub_self,
      Set.indicator_of_mem hmem, sub_zero, hestenesCutoff_eq_zero_of_ge hab (by linarith)]
    ring
  · have hmemL : x - a ∈ Ico (0 : ℝ) (b - a) := ⟨hxL, sub_lt_sub_right hxb a⟩
    rcases eq_or_lt_of_le hx.1 with rfl | hax
    · have hnot : b - a ∉ Ico (0 : ℝ) (b - a) := fun h ↦ lt_irrefl _ h.2
      have hmem0 : (0 : ℝ) ∈ Ico (0 : ℝ) (b - a) := ⟨le_rfl, sub_pos.mpr hab⟩
      rw [hestenesLeft_def, hestenesRight_def, sub_self, Set.indicator_of_mem hmem0,
        Set.indicator_of_notMem hnot, add_zero, hestenesCutoff_eq_one_of_le hab (by linarith),
        add_zero, one_mul]
    · have hmemR : b - x ∈ Ico (0 : ℝ) (b - a) := ⟨hxR, sub_lt_sub_left hax b⟩
      rw [hestenesLeft_def, hestenesRight_def, Set.indicator_of_mem hmemL,
        Set.indicator_of_mem hmemR, show a + (x - a) = x from by ring,
        show b - (b - x) = x from by ring]
      ring

/-- **Reproduction on `(a, b)` (Part (i)).** For `a < b`, `hestenesExtend a b m u` agrees with
`u` everywhere on `(a, b)`. -/
theorem hestenesExtend_eqOn_Ioo {a b : ℝ} (hab : a < b) (m : ℕ) (u : ℝ → ℝ) :
    EqOn (hestenesExtend a b m u) u (Ioo a b) :=
  (hestenesExtend_eqOn_Icc hab m u).mono Ioo_subset_Icc_self

@[simp]
theorem hestenesExtend_of_mem_Ioo {a b : ℝ} (hab : a < b) (m : ℕ) (u : ℝ → ℝ) {x : ℝ}
    (hx : x ∈ Ioo a b) : hestenesExtend a b m u x = u x :=
  hestenesExtend_eqOn_Ioo hab m u hx

@[simp]
theorem hestenesExtend_zero (a b : ℝ) (m : ℕ) : hestenesExtend a b m 0 = 0 := by
  ext x; simp [hestenesExtend_def]

/-- **Additivity (Part (i)).** `hestenesExtend a b m` is additive in `u`. -/
@[simp]
theorem hestenesExtend_add (a b : ℝ) (m : ℕ) (u v : ℝ → ℝ) :
    hestenesExtend a b m (u + v) = hestenesExtend a b m u + hestenesExtend a b m v := by
  ext x
  simp only [hestenesExtend_def, hestenesLeft_add, hestenesRight_add, hestenesReflect_add,
    Pi.add_apply]
  ring

/-- **Homogeneity (Part (i)).** `hestenesExtend a b m` commutes with real scalar multiplication. -/
@[simp]
theorem hestenesExtend_smul (a b : ℝ) (m : ℕ) (c : ℝ) (u : ℝ → ℝ) :
    hestenesExtend a b m (c • u) = c • hestenesExtend a b m u := by
  ext x
  simp only [hestenesExtend_def, hestenesLeft_smul, hestenesRight_smul, hestenesReflect_smul,
    Pi.smul_apply, smul_eq_mul]
  ring

/-- `hestenesExtend a b m` commutes with negation. -/
theorem hestenesExtend_neg (a b : ℝ) (m : ℕ) (u : ℝ → ℝ) :
    hestenesExtend a b m (-u) = -hestenesExtend a b m u := by
  simpa only [neg_one_smul] using hestenesExtend_smul a b m (-1) u

/-- `hestenesExtend a b m` commutes with subtraction. -/
theorem hestenesExtend_sub (a b : ℝ) (m : ℕ) (u v : ℝ → ℝ) :
    hestenesExtend a b m (u - v) = hestenesExtend a b m u - hestenesExtend a b m v := by
  simpa only [sub_eq_add_neg] using
    (hestenesExtend_add a b m u (-v)).trans (congrArg _ (hestenesExtend_neg a b m v))

end HestenesDefinition

/-! ### Section 3: Measurability, congruence a.e., and uniform `L^q` boundedness -/

section LpBoundedness

/-- Pushforward of Lebesgue measure `volume` on `ℝ` under an invertible affine map
`x ↦ s * x + c` (`s ≠ 0`) equals `ENNReal.ofReal |s⁻¹| • volume`. -/
theorem map_affine_volume {s : ℝ} (hs : s ≠ 0) (c : ℝ) :
    Measure.map (fun x : ℝ ↦ s * x + c) volume = ENNReal.ofReal |s⁻¹| • volume := by
  have hfun : (fun x : ℝ ↦ s * x + c) = (· + c) ∘ (s • ·) := by ext x; simp [smul_eq_mul]
  rw [hfun, ← Measure.map_map (measurable_add_const c) (measurable_const_smul s),
    Measure.map_addHaar_smul volume hs, Measure.map_smul _ (measurable_add_const c).aemeasurable,
    map_add_right_eq_self]
  simp

/-- Every invertible affine map `x ↦ s * x + c` (`s ≠ 0`) is quasi-measure-preserving for
Lebesgue measure `volume` on `ℝ`. -/
theorem quasiMeasurePreserving_affine_volume {s : ℝ} (hs : s ≠ 0) (c : ℝ) :
    QuasiMeasurePreserving (fun x : ℝ ↦ s * x + c) volume volume :=
  QuasiMeasurePreserving.of_map_le_smul ((measurable_const_mul s).add_const c)
    (map_affine_volume hs c).le

/-- The left-endpoint parameterization `t ↦ 1 * t + a` maps `(0, b - a)` into `(a, b)`. -/
theorem mapsTo_Ioo_left (a b : ℝ) :
    MapsTo (fun t : ℝ ↦ 1 * t + a) (Ioo 0 (b - a)) (Ioo a b) := fun _ ht ↦ by
  simp only [mem_Ioo] at ht ⊢; constructor <;> linarith

/-- The right-endpoint parameterization `t ↦ -1 * t + b` maps `(0, b - a)` into `(a, b)`. -/
theorem mapsTo_Ioo_right (a b : ℝ) :
    MapsTo (fun t : ℝ ↦ (-1 : ℝ) * t + b) (Ioo 0 (b - a)) (Ioo a b) := fun _ ht ↦ by
  simp only [mem_Ioo] at ht ⊢; constructor <;> linarith

private theorem hestenesSide_congr_ae {a b s c : ℝ} (hs : s ≠ 0)
    (hmaps : MapsTo (fun t : ℝ ↦ s * t + c) (Ioo 0 (b - a)) (Ioo a b))
    (ψ : ℝ → ℝ) {u₁ u₂ : ℝ → ℝ} (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) :
    (Ico (0 : ℝ) (b - a)).indicator (fun t ↦ ψ t * u₁ (s * t + c)) =ᵐ[volume.restrict (Ioi 0)]
      (Ico (0 : ℝ) (b - a)).indicator (fun t ↦ ψ t * u₂ (s * t + c)) := by
  have hqmp := (quasiMeasurePreserving_affine_volume hs c).restrict hmaps
  rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
  filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp (hqmp.ae h)] with t ht htI
  by_cases htb : t < b - a
  · have hmem : t ∈ Ico (0 : ℝ) (b - a) := ⟨htI.le, htb⟩
    rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, ht ⟨htI, htb⟩]
  · have hnot : t ∉ Ico (0 : ℝ) (b - a) := fun hc ↦ htb hc.2
    rw [Set.indicator_of_notMem hnot, Set.indicator_of_notMem hnot]

private theorem hestenesReflect_congr_ae (m : ℕ) {v₁ v₂ : ℝ → ℝ}
    (h : v₁ =ᵐ[volume.restrict (Ioi 0)] v₂) :
    hestenesReflect m v₁ =ᵐ[volume] hestenesReflect m v₂ := by
  have hj : ∀ j : Fin (m + 1),
      (fun t : ℝ ↦ v₁ (-((j.1 : ℝ) + 1)⁻¹ * t)) =ᵐ[volume.restrict (Iio 0)]
        fun t : ℝ ↦ v₂ (-((j.1 : ℝ) + 1)⁻¹ * t) := fun j ↦ by
    have hs : -((j.1 : ℝ) + 1)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
    have hmaps : MapsTo (fun t : ℝ ↦ -((j.1 : ℝ) + 1)⁻¹ * t + 0) (Iio 0) (Ioi 0) := fun t ht ↦ by
      simpa only [add_zero, mem_Ioi] using
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr (by positivity))) ht
    filter_upwards [((quasiMeasurePreserving_affine_volume hs 0).restrict hmaps).ae h]
      with t ht
    simpa only [add_zero] using ht
  filter_upwards [volume.ae_ne (0 : ℝ), (ae_restrict_iff' measurableSet_Ioi).mp h,
    (ae_restrict_iff' measurableSet_Iio).mp (ae_all_iff.mpr hj)] with t ht0 hpos hneg
  rcases lt_or_gt_of_ne ht0 with hlt | hgt
  · rw [hestenesReflect_of_neg hlt, hestenesReflect_of_neg hlt]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg _ (hneg hlt j)
  · rw [hestenesReflect_of_nonneg hgt.le, hestenesReflect_of_nonneg hgt.le]
    exact hpos hgt

/-- `hestenesExtend a b m` respects almost-everywhere equality on `(a, b)`. -/
theorem hestenesExtend_congr_ae {a b : ℝ} (_hab : a < b) (m : ℕ) {u₁ u₂ : ℝ → ℝ}
    (h : u₁ =ᵐ[volume.restrict (Ioo a b)] u₂) :
    hestenesExtend a b m u₁ =ᵐ[volume] hestenesExtend a b m u₂ := by
  have hL_side : hestenesLeft a b u₁ =ᵐ[volume.restrict (Ioi 0)] hestenesLeft a b u₂ := by
    have h0 := hestenesSide_congr_ae one_ne_zero (mapsTo_Ioo_left a b)
      (fun t ↦ hestenesCutoff a b (a + t)) h
    have h1 : ∀ u : ℝ → ℝ, (Ico (0 : ℝ) (b - a)).indicator
        (fun t ↦ hestenesCutoff a b (a + t) * u (1 * t + a)) = hestenesLeft a b u := fun u ↦ by
      rw [show (fun t ↦ hestenesCutoff a b (a + t) * u (1 * t + a)) =
          fun t ↦ hestenesCutoff a b (a + t) * u (a + t) from
        funext fun t ↦ by rw [one_mul, add_comm t a]]
      exact funext fun t ↦ (hestenesLeft_def a b u t).symm
    rwa [h1 u₁, h1 u₂] at h0
  have hR_side : hestenesRight a b u₁ =ᵐ[volume.restrict (Ioi 0)] hestenesRight a b u₂ := by
    have h0 := hestenesSide_congr_ae (by norm_num : (-1 : ℝ) ≠ 0) (mapsTo_Ioo_right a b)
      (fun t ↦ 1 - hestenesCutoff a b (b - t)) h
    have h1 : ∀ u : ℝ → ℝ, (Ico (0 : ℝ) (b - a)).indicator
        (fun t ↦ (1 - hestenesCutoff a b (b - t)) * u (-1 * t + b)) = hestenesRight a b u :=
      fun u ↦ by
        rw [show (fun t ↦ (1 - hestenesCutoff a b (b - t)) * u (-1 * t + b)) =
            fun t ↦ (1 - hestenesCutoff a b (b - t)) * u (b - t) from
          funext fun t ↦ by rw [neg_one_mul, neg_add_eq_sub]]
        exact funext fun t ↦ (hestenesRight_def a b u t).symm
    rwa [h1 u₁, h1 u₂] at h0
  have hqL := quasiMeasurePreserving_affine_volume one_ne_zero (-a)
  have hqR := quasiMeasurePreserving_affine_volume (by norm_num : (-1 : ℝ) ≠ 0) b
  filter_upwards [hqL.ae (hestenesReflect_congr_ae m hL_side),
    hqR.ae (hestenesReflect_congr_ae m hR_side)] with x hxL hxR
  have hxL' : hestenesReflect m (hestenesLeft a b u₁) (x - a) =
      hestenesReflect m (hestenesLeft a b u₂) (x - a) := by
    simpa only [one_mul, ← sub_eq_add_neg] using hxL
  have hxR' : hestenesReflect m (hestenesRight a b u₁) (b - x) =
      hestenesReflect m (hestenesRight a b u₂) (b - x) := by
    simpa only [neg_one_mul, neg_add_eq_sub] using hxR
  simp only [hestenesExtend_def, hxL', hxR']

/-- `hestenesExtend a b m u` is Borel measurable whenever `u` is Borel measurable. -/
theorem measurable_hestenesExtend (a b : ℝ) (m : ℕ) {u : ℝ → ℝ} (hu : Measurable u) :
    Measurable (hestenesExtend a b m u) := by
  have hmL : Measurable (hestenesLeft a b u) := Measurable.indicator
    (((measurable_hestenesCutoff a b).comp (measurable_const_add a)).mul
      (hu.comp (measurable_const_add a))) measurableSet_Ico
  have hmR : Measurable (hestenesRight a b u) := Measurable.indicator
    ((measurable_const.sub ((measurable_hestenesCutoff a b).comp (measurable_const_sub b))).mul
      (hu.comp (measurable_const_sub b))) measurableSet_Ico
  have hmRefl : ∀ {v : ℝ → ℝ}, Measurable v → Measurable (hestenesReflect m v) := fun hv ↦
    Measurable.ite measurableSet_Ici hv (Finset.measurable_sum Finset.univ fun j _ ↦
      measurable_const.mul (hv.comp (measurable_const_mul _)))
  exact ((hmRefl hmL).comp (measurable_sub_const a)).add
    ((hmRefl hmR).comp (measurable_const_sub b))

/-- `hestenesExtend a b m u` is `AEStronglyMeasurable` on `ℝ` whenever `u` is
`AEStronglyMeasurable` on `(a, b)`. -/
theorem aestronglyMeasurable_hestenesExtend {a b : ℝ} (hab : a < b) (m : ℕ) {u : ℝ → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ioo a b))) :
    AEStronglyMeasurable (hestenesExtend a b m u) volume :=
  (measurable_hestenesExtend a b m hu.stronglyMeasurable_mk.measurable).aestronglyMeasurable.congr
    (hestenesExtend_congr_ae hab m hu.ae_eq_mk).symm

/-- General weighted one-sided reflection `L^q` estimate across `t = 0`: for `1 ≤ q ≤ ∞`,
`‖t ↦ if 0 ≤ t then v t else ∑ j, w j * v (-((j + 1)⁻¹) * t)‖_{L^q(ℝ)}` is bounded by
`(1 + ∑ j, |w j| * (j + 1)) * ‖v‖_{L^q(0, ∞)}`. -/
theorem eLpNorm_reflectSum_le (m : ℕ) (w : Fin (m + 1) → ℝ) (v : ℝ → ℝ)
    {q : ℝ≥0∞} (hq : 1 ≤ q) :
    eLpNorm (fun t : ℝ ↦ if 0 ≤ t then v t else
        ∑ j : Fin (m + 1), w j * v (-((j.1 : ℝ) + 1)⁻¹ * t)) q volume ≤
      ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |w j| * ((j.1 : ℝ) + 1)) *
        eLpNorm v q (volume.restrict (Ioi 0)) := by
  have hsplit : (fun t : ℝ ↦ if 0 ≤ t then v t else
        ∑ j : Fin (m + 1), w j * v (-((j.1 : ℝ) + 1)⁻¹ * t)) =
      (Ici (0 : ℝ)).indicator v + ∑ j : Fin (m + 1), (Iio (0 : ℝ)).indicator
          (fun t : ℝ ↦ w j * v (-((j.1 : ℝ) + 1)⁻¹ * t)) := by
    ext t; simp only [Pi.add_apply, Finset.sum_apply]
    by_cases ht : 0 ≤ t <;> simp [ht, not_lt.mpr, not_le.mp]
  rw [hsplit]
  have hterm0 : eLpNorm ((Ici (0 : ℝ)).indicator v) q volume =
      eLpNorm v q (volume.restrict (Ioi 0)) := by
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ici.nullMeasurableSet,
      restrict_Ioi_eq_restrict_Ici]
  have htermj : ∀ j : Fin (m + 1),
      eLpNorm ((Iio (0 : ℝ)).indicator (fun t : ℝ ↦ w j * v (-((j.1 : ℝ) + 1)⁻¹ * t)))
        q volume ≤
        ENNReal.ofReal (|w j| * ((j.1 : ℝ) + 1)) * eLpNorm v q (volume.restrict (Ioi 0)) := by
    intro j
    rw [eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Iio.nullMeasurableSet]
    have hsm : eLpNorm (fun t : ℝ ↦ w j * v (-((j.1 : ℝ) + 1)⁻¹ * t)) q (volume.restrict (Iio 0)) =
        ENNReal.ofReal |w j| *
          eLpNorm (fun t : ℝ ↦ v (-((j.1 : ℝ) + 1)⁻¹ * t)) q (volume.restrict (Iio 0)) := by
      simpa only [Pi.smul_def, smul_eq_mul, Real.eNorm_eq_ofReal_abs] using
        eLpNorm_const_smul (w j) (fun t : ℝ ↦ v (-((j.1 : ℝ) + 1)⁻¹ * t)) q
          (volume.restrict (Iio 0))
    have hs : -((j.1 : ℝ) + 1)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
    have hmaps : MapsTo (fun t : ℝ ↦ -((j.1 : ℝ) + 1)⁻¹ * t + 0) (Iio 0) (Ioi 0) := fun t ht ↦ by
      simpa only [add_zero, mem_Ioi] using
        mul_pos_of_neg_of_neg (neg_lt_zero.mpr (inv_pos.mpr (by positivity))) ht
    have haff := eLpNorm_comp_affine_le (mu := volume) (Omega := ⟨Ioi 0, isOpen_Ioi⟩)
      (Omega' := ⟨Iio 0, isOpen_Iio⟩) hs 0 hmaps v q
    simp only [add_zero, Opens.coe_mk] at haff
    have habs_inv : |(-((j.1 : ℝ) + 1)⁻¹)⁻¹| = (j.1 : ℝ) + 1 := by
      rw [inv_neg, inv_inv, abs_neg, abs_of_pos (by positivity)]
    have hpow : ENNReal.ofReal ((j.1 : ℝ) + 1) ^ (1 / q).toReal ≤
        ENNReal.ofReal ((j.1 : ℝ) + 1) := by
      have h1x : 1 ≤ ENNReal.ofReal ((j.1 : ℝ) + 1) := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [show (0 : ℝ) ≤ j.1 from Nat.cast_nonneg _])
      have hexp : (1 / q).toReal ≤ 1 := by
        have hqinv : 1 / q ≤ 1 := by rw [one_div]; exact ENNReal.inv_le_one.mpr hq
        simpa only [ENNReal.toReal_one] using ENNReal.toReal_mono ENNReal.one_ne_top hqinv
      simpa only [ENNReal.rpow_one] using ENNReal.rpow_le_rpow_of_exponent_le h1x hexp
    rw [hsm, ENNReal.ofReal_mul (abs_nonneg _), mul_assoc]
    gcongr
    refine haff.trans ?_
    rw [habs_inv]
    gcongr
  calc
    eLpNorm ((Ici (0 : ℝ)).indicator v + ∑ j : Fin (m + 1), (Iio (0 : ℝ)).indicator
          (fun t : ℝ ↦ w j * v (-((j.1 : ℝ) + 1)⁻¹ * t))) q volume
        ≤ eLpNorm ((Ici (0 : ℝ)).indicator v) q volume + eLpNorm (∑ j : Fin (m + 1),
            (Iio (0 : ℝ)).indicator (fun t : ℝ ↦ w j * v (-((j.1 : ℝ) + 1)⁻¹ * t))) q volume :=
          eLpNorm_add_le hq
    _ ≤ eLpNorm v q (volume.restrict (Ioi 0)) + ∑ j : Fin (m + 1),
          ENNReal.ofReal (|w j| * ((j.1 : ℝ) + 1)) * eLpNorm v q (volume.restrict (Ioi 0)) := by
          rw [hterm0]
          exact add_le_add le_rfl ((eLpNorm_sum_le hq).trans (Finset.sum_le_sum fun j _ ↦ htermj j))
    _ = ENNReal.ofReal (1 + ∑ j : Fin (m + 1), |w j| * ((j.1 : ℝ) + 1)) *
          eLpNorm v q (volume.restrict (Ioi 0)) := by
          rw [← Finset.sum_mul, ENNReal.ofReal_add zero_le_one
            (Finset.sum_nonneg fun j _ ↦ by positivity), ENNReal.ofReal_one,
            ENNReal.ofReal_sum_of_nonneg fun j _ ↦ by positivity, add_mul, one_mul]

private theorem eLpNorm_indicator_cutoff_affine_le {a b s c : ℝ} (hs : s ≠ 0) (hsabs : |s| = 1)
    (hmaps : MapsTo (fun t : ℝ ↦ s * t + c) (Ioo 0 (b - a)) (Ioo a b))
    {ψ : ℝ → ℝ} (hψC : Continuous ψ) (hψ1 : ∀ t, |ψ t| ≤ 1)
    {q : ℝ≥0∞} {u : ℝ → ℝ} (hu : MemLp u q (volume.restrict (Ioo a b))) :
    eLpNorm ((Ico (0 : ℝ) (b - a)).indicator (fun t ↦ ψ t * u (s * t + c))) q
        (volume.restrict (Ioi 0)) ≤
      eLpNorm u q (volume.restrict (Ioo a b)) := by
  let g : ℝ → ℝ := (Ico (0 : ℝ) (b - a)).indicator (fun t ↦ ψ t * u (s * t + c))
  have hm_u := memLp_comp_affine (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
    (Omega' := ⟨Ioo 0 (b - a), isOpen_Ioo⟩) hs c hmaps hu
  have hmeas_Ioo : AEStronglyMeasurable g (volume.restrict (Ioo 0 (b - a))) :=
    (hψC.aestronglyMeasurable.mul hm_u.aestronglyMeasurable).congr <|
      (ae_restrict_iff' measurableSet_Ioo).mpr <| Eventually.of_forall fun t ht ↦ by
        dsimp only [g]
        rw [Set.indicator_of_mem (show t ∈ Ico 0 (b - a) from ⟨ht.1.le, ht.2⟩), Pi.mul_apply]
  have hind : g =ᵐ[volume.restrict (Ioi 0)] (Ioo (0 : ℝ) (b - a)).indicator g := by
    rw [EventuallyEq, ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t ht ↦ ?_
    by_cases htb : t < b - a
    · rw [Set.indicator_of_mem (show t ∈ Ioo 0 (b - a) from ⟨ht, htb⟩)]
    · dsimp only [g]
      rw [Set.indicator_of_notMem (fun (h : t ∈ Ioo 0 (b - a)) ↦ htb h.2),
        Set.indicator_of_notMem (fun (h : t ∈ Ico 0 (b - a)) ↦ htb h.2)]
  rw [show ((Ico (0 : ℝ) (b - a)).indicator fun t ↦ ψ t * u (s * t + c)) = g from rfl,
    eLpNorm_congr_ae hind,
    eLpNorm_indicator_eq_eLpNorm_restrict measurableSet_Ioo.nullMeasurableSet,
    Measure.restrict_restrict_of_subset Ioo_subset_Ioi_self]
  have hmono : eLpNorm g q (volume.restrict (Ioo 0 (b - a))) ≤
      ENNReal.ofReal 1 *
        eLpNorm (fun t : ℝ ↦ u (s * t + c)) q (volume.restrict (Ioo 0 (b - a))) := by
    refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul hmeas_Ioo ?_ q
    rw [ae_restrict_iff' measurableSet_Ioo]
    refine Eventually.of_forall fun t ht ↦ ?_
    dsimp only [g]
    rw [Set.indicator_of_mem (show t ∈ Ico 0 (b - a) from ⟨ht.1.le, ht.2⟩),
      one_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (hψ1 t)
  rw [ENNReal.ofReal_one, one_mul] at hmono
  have haff := eLpNorm_comp_affine_le (mu := volume) (Omega := ⟨Ioo a b, isOpen_Ioo⟩)
    (Omega' := ⟨Ioo 0 (b - a), isOpen_Ioo⟩) hs c hmaps u q
  rw [abs_inv, hsabs, inv_one, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul, Opens.coe_mk,
    Opens.coe_mk] at haff
  exact hmono.trans haff

/-- **Uniform `L^q` boundedness of `hestenesExtend` (Part (ii)).** For every `m : ℕ`, there
exists `C₁ > 0` depending only on `m` (independent of `a < b`, `1 ≤ q ≤ ∞`, and `u`) such that
for every `a < b`, `1 ≤ q`, and `u ∈ L^q(a, b)`, `hestenesExtend a b m u ∈ L^q(ℝ)` with
`‖hestenesExtend a b m u‖_{L^q(ℝ)} ≤ C₁ ‖u‖_{L^q(a, b)}`. -/
theorem eLpNorm_hestenesExtend_le (m : ℕ) :
    ∃ C₁ > 0, ∀ {a b : ℝ}, a < b → ∀ {q : ℝ≥0∞}, 1 ≤ q → ∀ {u : ℝ → ℝ},
      MemLp u q (volume.restrict (Ioo a b)) →
        MemLp (hestenesExtend a b m u) q volume ∧
        eLpNorm (hestenesExtend a b m u) q volume ≤
          ENNReal.ofReal C₁ * eLpNorm u q (volume.restrict (Ioo a b)) := by
  let C_refl : ℝ := 1 + ∑ j : Fin (m + 1), |hestenesWeights m j| * ((j.1 : ℝ) + 1)
  have hC_refl_pos : 0 < C_refl := by
    have hsum : 0 ≤ ∑ j : Fin (m + 1), |hestenesWeights m j| * ((j.1 : ℝ) + 1) :=
      Finset.sum_nonneg fun j _ ↦ by positivity
    linarith
  refine ⟨2 * C_refl, by positivity, fun {a b} _hab {q} hq {u} hu ↦ ?_⟩
  have hL_Ioi : eLpNorm (hestenesLeft a b u) q (volume.restrict (Ioi 0)) ≤
      eLpNorm u q (volume.restrict (Ioo a b)) := by
    have hC : Continuous (fun t ↦ hestenesCutoff a b (a + t)) :=
      (continuous_hestenesCutoff a b).comp (continuous_const_add a)
    have h := eLpNorm_indicator_cutoff_affine_le one_ne_zero abs_one (mapsTo_Ioo_left a b)
      hC (fun t ↦ abs_hestenesCutoff_le_one a b (a + t)) hu
    have h1 : (Ico (0 : ℝ) (b - a)).indicator
        (fun t ↦ hestenesCutoff a b (a + t) * u (1 * t + a)) = hestenesLeft a b u := by
      rw [show (fun t ↦ hestenesCutoff a b (a + t) * u (1 * t + a)) =
          fun t ↦ hestenesCutoff a b (a + t) * u (a + t) from
        funext fun t ↦ by rw [one_mul, add_comm t a]]
      exact funext fun t ↦ (hestenesLeft_def a b u t).symm
    rwa [h1] at h
  have hR_Ioi : eLpNorm (hestenesRight a b u) q (volume.restrict (Ioi 0)) ≤
      eLpNorm u q (volume.restrict (Ioo a b)) := by
    have hC : Continuous (fun t ↦ 1 - hestenesCutoff a b (b - t)) :=
      continuous_const.sub
        ((continuous_hestenesCutoff a b).comp (continuous_const.sub continuous_id))
    have h := eLpNorm_indicator_cutoff_affine_le (by norm_num : (-1 : ℝ) ≠ 0) (by norm_num)
      (mapsTo_Ioo_right a b) hC (fun t ↦ abs_one_sub_hestenesCutoff_le_one a b (b - t)) hu
    have h1 : (Ico (0 : ℝ) (b - a)).indicator
        (fun t ↦ (1 - hestenesCutoff a b (b - t)) * u (-1 * t + b)) = hestenesRight a b u := by
      rw [show (fun t ↦ (1 - hestenesCutoff a b (b - t)) * u (-1 * t + b)) =
          fun t ↦ (1 - hestenesCutoff a b (b - t)) * u (b - t) from
        funext fun t ↦ by rw [neg_one_mul, neg_add_eq_sub]]
      exact funext fun t ↦ (hestenesRight_def a b u t).symm
    rwa [h1] at h
  have hL_shift : eLpNorm (fun x : ℝ ↦ hestenesReflect m (hestenesLeft a b u) (x - a)) q volume ≤
      eLpNorm (hestenesReflect m (hestenesLeft a b u)) q volume := by
    have haff := eLpNorm_comp_affine_le (mu := volume) (Omega := ⊤) (Omega' := ⊤)
      one_ne_zero (-a) (mapsTo_univ _ _) (hestenesReflect m (hestenesLeft a b u)) q
    simpa only [Opens.coe_top, Measure.restrict_univ, one_mul, ← sub_eq_add_neg, inv_one, abs_one,
      ENNReal.ofReal_one, ENNReal.one_rpow] using haff
  have hR_shift : eLpNorm (fun x : ℝ ↦ hestenesReflect m (hestenesRight a b u) (b - x)) q volume ≤
      eLpNorm (hestenesReflect m (hestenesRight a b u)) q volume := by
    have haff := eLpNorm_comp_affine_le (mu := volume) (Omega := ⊤) (Omega' := ⊤)
      (by norm_num : (-1 : ℝ) ≠ 0) b (mapsTo_univ _ _) (hestenesReflect m (hestenesRight a b u)) q
    simpa only [Opens.coe_top, Measure.restrict_univ, neg_one_mul, neg_add_eq_sub, inv_neg,
      inv_one, abs_neg, abs_one, ENNReal.ofReal_one, ENNReal.one_rpow, one_mul] using haff
  have hL_refl : eLpNorm (hestenesReflect m (hestenesLeft a b u)) q volume ≤
      ENNReal.ofReal C_refl * eLpNorm u q (volume.restrict (Ioo a b)) := by
    have h0 : eLpNorm (fun t : ℝ ↦ if 0 ≤ t then hestenesLeft a b u t else
          ∑ j : Fin (m + 1), hestenesWeights m j *
            hestenesLeft a b u (-((j.1 : ℝ) + 1)⁻¹ * t)) q volume ≤
        ENNReal.ofReal C_refl * eLpNorm u q (volume.restrict (Ioo a b)) :=
      (eLpNorm_reflectSum_le m (hestenesWeights m) (hestenesLeft a b u) hq).trans (by gcongr)
    rwa [show (fun t : ℝ ↦ if 0 ≤ t then hestenesLeft a b u t else
        ∑ j : Fin (m + 1), hestenesWeights m j * hestenesLeft a b u (-((j.1 : ℝ) + 1)⁻¹ * t)) =
      hestenesReflect m (hestenesLeft a b u) from
      funext fun t ↦ (hestenesReflect_def m (hestenesLeft a b u) t).symm] at h0
  have hR_refl : eLpNorm (hestenesReflect m (hestenesRight a b u)) q volume ≤
      ENNReal.ofReal C_refl * eLpNorm u q (volume.restrict (Ioo a b)) := by
    have h0 : eLpNorm (fun t : ℝ ↦ if 0 ≤ t then hestenesRight a b u t else
          ∑ j : Fin (m + 1), hestenesWeights m j *
            hestenesRight a b u (-((j.1 : ℝ) + 1)⁻¹ * t)) q volume ≤
        ENNReal.ofReal C_refl * eLpNorm u q (volume.restrict (Ioo a b)) :=
      (eLpNorm_reflectSum_le m (hestenesWeights m) (hestenesRight a b u) hq).trans (by gcongr)
    rwa [show (fun t : ℝ ↦ if 0 ≤ t then hestenesRight a b u t else
        ∑ j : Fin (m + 1), hestenesWeights m j * hestenesRight a b u (-((j.1 : ℝ) + 1)⁻¹ * t)) =
      hestenesReflect m (hestenesRight a b u) from
      funext fun t ↦ (hestenesReflect_def m (hestenesRight a b u) t).symm] at h0
  have hbound : eLpNorm (hestenesExtend a b m u) q volume ≤
      ENNReal.ofReal (2 * C_refl) * eLpNorm u q (volume.restrict (Ioo a b)) := by
    rw [show hestenesExtend a b m u =
        (fun x : ℝ ↦ hestenesReflect m (hestenesLeft a b u) (x - a)) +
          fun x : ℝ ↦ hestenesReflect m (hestenesRight a b u) (b - x) from
        funext fun x ↦ hestenesExtend_def a b m u x]
    calc
      eLpNorm ((fun x : ℝ ↦ hestenesReflect m (hestenesLeft a b u) (x - a)) +
          fun x : ℝ ↦ hestenesReflect m (hestenesRight a b u) (b - x)) q volume
          ≤ eLpNorm (fun x : ℝ ↦ hestenesReflect m (hestenesLeft a b u) (x - a)) q volume +
              eLpNorm (fun x : ℝ ↦ hestenesReflect m (hestenesRight a b u) (b - x)) q volume :=
            eLpNorm_add_le hq
      _ ≤ ENNReal.ofReal C_refl * eLpNorm u q (volume.restrict (Ioo a b)) +
            ENNReal.ofReal C_refl * eLpNorm u q (volume.restrict (Ioo a b)) :=
          add_le_add (hL_shift.trans hL_refl) (hR_shift.trans hR_refl)
      _ = ENNReal.ofReal (2 * C_refl) * eLpNorm u q (volume.restrict (Ioo a b)) := by
          rw [← two_mul, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_assoc]
  exact ⟨hbound.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eLpNorm_lt_top), hbound⟩

end LpBoundedness

end OneDimensionalSobolev

end
