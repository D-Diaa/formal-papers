module

public import PaperLib.InformationTheory.Coding.CompletelyRegular
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Data.Nat.Choose.Basic
public import TauCeti.InformationTheory.Coding.Binary.Basic
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Weight.Enumerator

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring

/-!
# Quaternary Lee Weight, Gray Map, and Wan's Linearity Criterion over $\mathbb{Z}_4$

This module develops the Lee metric, dyadic decomposition, Gray map, binary Gray image, Lee
weight enumerator, Wan's linearity criterion for Gray images of quaternary linear codes, and
the $\mathbb{Z}_4$ inner-product carry formula for lifted binary vectors:

1. **Elementwise and word-level Lee weight and Lee distance over `ZMod 4`**:
   `InformationTheory.quaternaryLeeWeightElem` assigning weights `0, 1, 2, 1` to `0, 1, 2, 3`,
   word-level `InformationTheory.quaternaryLeeWeight`, and the metric
   `InformationTheory.quaternaryLeeDist`.
2. **Dyadic decomposition and Gray isometry**:
   `InformationTheory.modTwoHom`, `InformationTheory.liftZMod2`, `InformationTheory.highBit`,
   `InformationTheory.twoMulOfZMod2`, the unique representation
   `InformationTheory.eq_liftZMod2_add_twoMulOfZMod2`, the Gray bijection
   `InformationTheory.quaternaryGrayMap ι : (ι → ZMod 4) ≃ (ι ⊕ ι → ZMod 2)`, and the
   weight/distance isometries `InformationTheory.hammingNorm_quaternaryGrayMap` and
   `InformationTheory.hammingDist_quaternaryGrayMap`.
3. **Binary Gray images and Lee weight enumerators**:
   `InformationTheory.quaternaryGrayImage`, `Set.quaternaryLeeWeightDistribution`,
   `Set.quaternaryLeeWeightEnumerator`, `Set.quaternaryLeeMinDist`, and exact preservation under
   the Gray map (`InformationTheory.weightDistribution_quaternaryGrayImage`,
   `InformationTheory.weightEnumerator_quaternaryGrayImage`,
   `InformationTheory.hammingMinDist_quaternaryGrayImage`).
4. **Wan's linearity criterion**:
   `InformationTheory.quaternaryGrayMap_add_eq_add_twoMul`, `InformationTheory.IsLinearGrayImage`,
   `InformationTheory.isLinearGrayImage_iff_forall_mem`, and
   `InformationTheory.isLinearGrayImage_iff_span`.
5. **Character-sum Lee weight and $\mathbb{Z}_4$ inner-product carry formula**:
   `InformationTheory.two_mul_quaternaryLeeWeightElem_eq`,
   `InformationTheory.two_mul_quaternaryLeeWeight_eq`,
   `InformationTheory.sum_liftZMod2_mul_eq`, and
   `InformationTheory.sum_liftZMod2_mul_eq_of_card_inter_le_one`, plus concrete non-vacuity
   witnesses `InformationTheory.quaternaryLeeWeight_grayMap_witness` and
   `InformationTheory.isLinearGrayImage_witness`.

## Main declarations

* `InformationTheory.quaternaryLeeWeightElem`, `InformationTheory.quaternaryLeeWeight`,
  `InformationTheory.quaternaryLeeDist`
* `InformationTheory.modTwoHom`, `InformationTheory.liftZMod2`, `InformationTheory.highBit`,
  `InformationTheory.twoMulOfZMod2`, `InformationTheory.eq_liftZMod2_add_twoMulOfZMod2`
* `InformationTheory.quaternaryGrayMap`, `InformationTheory.hammingNorm_quaternaryGrayMap`,
  `InformationTheory.hammingDist_quaternaryGrayMap`, `InformationTheory.quaternaryGrayImage`
* `Set.quaternaryLeeWeightDistribution`, `Set.quaternaryLeeWeightEnumerator`,
  `Set.quaternaryLeeMinDist`, `InformationTheory.weightDistribution_quaternaryGrayImage`,
  `InformationTheory.weightEnumerator_quaternaryGrayImage`,
  `InformationTheory.hammingMinDist_quaternaryGrayImage`
* `InformationTheory.quaternaryGrayMap_add_eq_add_twoMul`, `InformationTheory.IsLinearGrayImage`,
  `InformationTheory.isLinearGrayImage_iff_forall_mem`,
  `InformationTheory.isLinearGrayImage_iff_span`
* `InformationTheory.two_mul_quaternaryLeeWeightElem_eq`,
  `InformationTheory.two_mul_quaternaryLeeWeight_eq`,
  `InformationTheory.sum_liftZMod2_mul_eq`,
  `InformationTheory.sum_liftZMod2_mul_eq_of_card_inter_le_one`
* `InformationTheory.quaternaryLeeWeight_grayMap_witness`,
  `InformationTheory.isLinearGrayImage_witness`
-/

public section

open Finset PaperLib.InformationTheory.Coding TauCeti

namespace InformationTheory

private theorem zmod2_eq_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr rfl

private theorem zmod4_eq_cases (x : ZMod 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  fin_cases x
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr (Or.inl rfl))
  · exact Or.inr (Or.inr (Or.inr rfl))

/-! ### 1. Elementwise and Word-Level Lee Weight over `ZMod 4` -/

/-- The Lee weight of an element `x : ZMod 4`, assigning `0, 1, 2, 1` to `0, 1, 2, 3`. -/
@[expose] def quaternaryLeeWeightElem (x : ZMod 4) : ℕ :=
  min x.val (4 - x.val)

/-- Definitional unfolding of `quaternaryLeeWeightElem`. -/
theorem quaternaryLeeWeightElem_def (x : ZMod 4) :
    quaternaryLeeWeightElem x = min x.val (4 - x.val) :=
  rfl

@[simp, grind =]
theorem quaternaryLeeWeightElem_zero : quaternaryLeeWeightElem 0 = 0 := by decide

@[simp, grind =]
theorem quaternaryLeeWeightElem_one : quaternaryLeeWeightElem 1 = 1 := by decide

@[simp, grind =]
theorem quaternaryLeeWeightElem_two : quaternaryLeeWeightElem 2 = 2 := by decide

@[simp, grind =]
theorem quaternaryLeeWeightElem_three : quaternaryLeeWeightElem 3 = 1 := by decide

/-- Negation in `ZMod 4` preserves elementwise Lee weight. -/
@[simp, grind =]
theorem quaternaryLeeWeightElem_neg (x : ZMod 4) :
    quaternaryLeeWeightElem (-x) = quaternaryLeeWeightElem x := by
  rcases zmod4_eq_cases x with rfl | rfl | rfl | rfl <;> decide

/-- Every element of `ZMod 4` has Lee weight at most `2`. -/
theorem quaternaryLeeWeightElem_le_two (x : ZMod 4) :
    quaternaryLeeWeightElem x ≤ 2 := by
  rcases zmod4_eq_cases x with rfl | rfl | rfl | rfl <;> decide

/-- An element of `ZMod 4` has Lee weight `0` if and only if it is `0`. -/
@[simp, grind =]
theorem quaternaryLeeWeightElem_eq_zero_iff (x : ZMod 4) :
    quaternaryLeeWeightElem x = 0 ↔ x = 0 := by
  rcases zmod4_eq_cases x with rfl | rfl | rfl | rfl <;> decide

private theorem quaternaryLeeWeightElem_add_le (x y : ZMod 4) :
    quaternaryLeeWeightElem (x + y) ≤
      quaternaryLeeWeightElem x + quaternaryLeeWeightElem y := by
  rcases zmod4_eq_cases x with rfl | rfl | rfl | rfl <;>
    rcases zmod4_eq_cases y with rfl | rfl | rfl | rfl <;> decide

section WordLee

variable {ι : Type*} [Fintype ι]

/-- The Lee weight of a finite-length quaternary word `w : ι → ZMod 4`. -/
@[expose] def quaternaryLeeWeight (w : ι → ZMod 4) : ℕ :=
  ∑ i : ι, quaternaryLeeWeightElem (w i)

/-- Definitional unfolding of `quaternaryLeeWeight`. -/
theorem quaternaryLeeWeight_def (w : ι → ZMod 4) :
    quaternaryLeeWeight w = ∑ i : ι, quaternaryLeeWeightElem (w i) :=
  rfl

@[simp, grind =]
theorem quaternaryLeeWeight_zero : quaternaryLeeWeight (0 : ι → ZMod 4) = 0 := by
  simp [quaternaryLeeWeight_def]

@[simp, grind =]
theorem quaternaryLeeWeight_neg (w : ι → ZMod 4) :
    quaternaryLeeWeight (-w) = quaternaryLeeWeight w := by
  simp [quaternaryLeeWeight_def]

@[simp, grind =]
theorem quaternaryLeeWeight_eq_zero_iff (w : ι → ZMod 4) :
    quaternaryLeeWeight w = 0 ↔ w = 0 := by
  rw [quaternaryLeeWeight_def, Finset.sum_eq_zero_iff]
  simp [funext_iff]

/-- The Lee weight of a quaternary word of length `n` is at most `2 * n`. -/
theorem quaternaryLeeWeight_le_two_mul_card (w : ι → ZMod 4) :
    quaternaryLeeWeight w ≤ 2 * Fintype.card ι := by
  calc
    quaternaryLeeWeight w = ∑ i : ι, quaternaryLeeWeightElem (w i) := quaternaryLeeWeight_def w
    _ ≤ ∑ _i : ι, 2 := Finset.sum_le_sum fun i _ ↦ quaternaryLeeWeightElem_le_two (w i)
    _ = 2 * Fintype.card ι := by simp [mul_comm]

/-- The Lee distance between two quaternary words `w₁, w₂ : ι → ZMod 4`. -/
@[expose] def quaternaryLeeDist (w₁ w₂ : ι → ZMod 4) : ℕ :=
  quaternaryLeeWeight (w₁ - w₂)

/-- Definitional unfolding of `quaternaryLeeDist`. -/
theorem quaternaryLeeDist_def (w₁ w₂ : ι → ZMod 4) :
    quaternaryLeeDist w₁ w₂ = quaternaryLeeWeight (w₁ - w₂) :=
  rfl

@[simp, grind =]
theorem quaternaryLeeDist_self (w : ι → ZMod 4) : quaternaryLeeDist w w = 0 := by
  simp [quaternaryLeeDist_def]

/-- Lee distance on `ι → ZMod 4` is symmetric. -/
theorem quaternaryLeeDist_comm (w₁ w₂ : ι → ZMod 4) :
    quaternaryLeeDist w₁ w₂ = quaternaryLeeDist w₂ w₁ := by
  rw [quaternaryLeeDist_def, quaternaryLeeDist_def, ← neg_sub w₂ w₁, quaternaryLeeWeight_neg]

/-- Lee distance on `ι → ZMod 4` satisfies the triangle inequality. -/
theorem quaternaryLeeDist_triangle (w₁ w₂ w₃ : ι → ZMod 4) :
    quaternaryLeeDist w₁ w₃ ≤ quaternaryLeeDist w₁ w₂ + quaternaryLeeDist w₂ w₃ := by
  rw [quaternaryLeeDist_def, quaternaryLeeDist_def, quaternaryLeeDist_def,
    quaternaryLeeWeight_def, quaternaryLeeWeight_def, quaternaryLeeWeight_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [Pi.sub_apply, Pi.sub_apply, Pi.sub_apply,
    show w₁ i - w₃ i = (w₁ i - w₂ i) + (w₂ i - w₃ i) by ring]
  exact quaternaryLeeWeightElem_add_le _ _

@[simp, grind =]
theorem quaternaryLeeDist_eq_zero_iff (w₁ w₂ : ι → ZMod 4) :
    quaternaryLeeDist w₁ w₂ = 0 ↔ w₁ = w₂ := by
  rw [quaternaryLeeDist_def, quaternaryLeeWeight_eq_zero_iff, sub_eq_zero]

end WordLee

/-! ### 2. Dyadic Decomposition and Gray Map over `ZMod 4` -/

/-- The canonical ring homomorphism `α : ZMod 4 →+* ZMod 2` reducing modulo `2`. -/
@[expose] def modTwoHom : ZMod 4 →+* ZMod 2 :=
  ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2)

/-- Definitional unfolding of `modTwoHom`. -/
theorem modTwoHom_def : modTwoHom = ZMod.castHom (by decide : 2 ∣ 4) (ZMod 2) :=
  rfl

@[simp, grind =]
theorem modTwoHom_zero : modTwoHom 0 = 0 := map_zero modTwoHom

@[simp, grind =]
theorem modTwoHom_one : modTwoHom 1 = 1 := map_one modTwoHom

@[simp, grind =]
theorem modTwoHom_two : modTwoHom 2 = 0 := by
  rw [show (2 : ZMod 4) = 1 + 1 by decide, map_add, modTwoHom_one]
  decide

@[simp, grind =]
theorem modTwoHom_three : modTwoHom 3 = 1 := by
  rw [show (3 : ZMod 4) = 2 + 1 by decide, map_add, modTwoHom_two, modTwoHom_one, zero_add]

/-- The canonical `{0, 1}` lift `ZMod 2 → ZMod 4` sending `a ↦ (a.val : ZMod 4)`. -/
@[expose] def liftZMod2 (a : ZMod 2) : ZMod 4 :=
  (a.val : ZMod 4)

/-- Definitional unfolding of `liftZMod2`. -/
theorem liftZMod2_def (a : ZMod 2) : liftZMod2 a = (a.val : ZMod 4) :=
  rfl

@[simp, grind =]
theorem liftZMod2_zero : liftZMod2 0 = 0 := by unfold liftZMod2; decide

@[simp, grind =]
theorem liftZMod2_one : liftZMod2 1 = 1 := by unfold liftZMod2; decide

@[simp, grind =]
theorem modTwoHom_liftZMod2 (a : ZMod 2) : modTwoHom (liftZMod2 a) = a := by
  rcases zmod2_eq_cases a with rfl | rfl <;>
    simp only [liftZMod2_zero, liftZMod2_one, modTwoHom_zero, modTwoHom_one]

/-- The high bit `b ∈ ZMod 2` in the dyadic expansion `x = liftZMod2 a + 2 * liftZMod2 b`. -/
@[expose] def highBit (x : ZMod 4) : ZMod 2 :=
  ((x.val / 2 : ℕ) : ZMod 2)

/-- Definitional unfolding of `highBit`. -/
theorem highBit_def (x : ZMod 4) : highBit x = ((x.val / 2 : ℕ) : ZMod 2) :=
  rfl

@[simp, grind =]
theorem highBit_zero : highBit 0 = 0 := by unfold highBit; decide

@[simp, grind =]
theorem highBit_one : highBit 1 = 0 := by unfold highBit; decide

@[simp, grind =]
theorem highBit_two : highBit 2 = 1 := by unfold highBit; decide

@[simp, grind =]
theorem highBit_three : highBit 3 = 1 := by unfold highBit; decide

/-- The additive embedding `ZMod 2 →+ ZMod 4` sending `b ↦ 2 * liftZMod2 b`. -/
@[expose] def twoMulOfZMod2 : ZMod 2 →+ ZMod 4 where
  toFun b := 2 * liftZMod2 b
  map_zero' := by unfold liftZMod2; decide
  map_add' a b := by
    rcases zmod2_eq_cases a with rfl | rfl <;> rcases zmod2_eq_cases b with rfl | rfl <;>
      simp only [liftZMod2_zero, liftZMod2_one] <;> decide

/-- Definitional unfolding of `twoMulOfZMod2`. -/
theorem twoMulOfZMod2_def (b : ZMod 2) : twoMulOfZMod2 b = 2 * liftZMod2 b :=
  rfl

@[simp, grind =]
theorem twoMulOfZMod2_zero : twoMulOfZMod2 0 = 0 := by unfold twoMulOfZMod2 liftZMod2; decide

@[simp, grind =]
theorem twoMulOfZMod2_one : twoMulOfZMod2 1 = 2 := by unfold twoMulOfZMod2 liftZMod2; decide

@[simp, grind =]
theorem modTwoHom_twoMulOfZMod2 (b : ZMod 2) : modTwoHom (twoMulOfZMod2 b) = 0 := by
  rcases zmod2_eq_cases b with rfl | rfl <;>
    simp only [twoMulOfZMod2_zero, twoMulOfZMod2_one, modTwoHom_zero, modTwoHom_two]

/-- Every element `x : ZMod 4` decomposes as
`liftZMod2 (modTwoHom x) + twoMulOfZMod2 (highBit x)`. -/
theorem eq_liftZMod2_add_twoMulOfZMod2 (x : ZMod 4) :
    x = liftZMod2 (modTwoHom x) + twoMulOfZMod2 (highBit x) := by
  rcases zmod4_eq_cases x with rfl | rfl | rfl | rfl <;>
    simp only [modTwoHom_zero, modTwoHom_one, modTwoHom_two, modTwoHom_three,
      highBit_zero, highBit_one, highBit_two, highBit_three,
      liftZMod2_zero, liftZMod2_one, twoMulOfZMod2_zero, twoMulOfZMod2_one] <;> decide

@[simp, grind =]
theorem modTwoHom_liftZMod2_add_twoMulOfZMod2 (a b : ZMod 2) :
    modTwoHom (liftZMod2 a + twoMulOfZMod2 b) = a := by
  rcases zmod2_eq_cases a with rfl | rfl <;> rcases zmod2_eq_cases b with rfl | rfl <;>
    simp only [liftZMod2_zero, liftZMod2_one, twoMulOfZMod2_zero, twoMulOfZMod2_one,
      add_zero, zero_add, show (1 : ZMod 4) + 2 = 3 by decide,
      modTwoHom_zero, modTwoHom_one, modTwoHom_two, modTwoHom_three]

@[simp, grind =]
theorem highBit_liftZMod2_add_twoMulOfZMod2 (a b : ZMod 2) :
    highBit (liftZMod2 a + twoMulOfZMod2 b) = b := by
  rcases zmod2_eq_cases a with rfl | rfl <;> rcases zmod2_eq_cases b with rfl | rfl <;>
    simp only [liftZMod2_zero, liftZMod2_one, twoMulOfZMod2_zero, twoMulOfZMod2_one,
      add_zero, zero_add, show (1 : ZMod 4) + 2 = 3 by decide,
      highBit_zero, highBit_one, highBit_two, highBit_three]

/-- Uniqueness of the dyadic representation `liftZMod2 a + twoMulOfZMod2 b` in `ZMod 4`. -/
theorem liftZMod2_add_twoMulOfZMod2_inj {a₁ b₁ a₂ b₂ : ZMod 2}
    (h : liftZMod2 a₁ + twoMulOfZMod2 b₁ = liftZMod2 a₂ + twoMulOfZMod2 b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨?_, ?_⟩
  · simpa using congrArg modTwoHom h
  · simpa using congrArg highBit h

/-- Scalar multiplication by `r : ZMod 4` on `twoMulOfZMod2 b` factors through `modTwoHom r`. -/
theorem zmod4_mul_twoMulOfZMod2 (r : ZMod 4) (b : ZMod 2) :
    r * twoMulOfZMod2 b = twoMulOfZMod2 (modTwoHom r * b) := by
  rcases zmod4_eq_cases r with rfl | rfl | rfl | rfl <;>
    rcases zmod2_eq_cases b with rfl | rfl <;>
    simp only [modTwoHom_zero, modTwoHom_one, modTwoHom_two, modTwoHom_three,
      twoMulOfZMod2_zero, twoMulOfZMod2_one, mul_zero, mul_one, zero_mul] <;> decide

/-- Elementwise Lee weight of `x : ZMod 4` in terms of `modTwoHom x` and `highBit x`. -/
theorem quaternaryLeeWeightElem_eq_val_add (x : ZMod 4) :
    quaternaryLeeWeightElem x = (highBit x).val + (modTwoHom x + highBit x).val := by
  rcases zmod4_eq_cases x with rfl | rfl | rfl | rfl <;>
    simp only [quaternaryLeeWeightElem_zero, quaternaryLeeWeightElem_one,
      quaternaryLeeWeightElem_two, quaternaryLeeWeightElem_three,
      highBit_zero, highBit_one, highBit_two, highBit_three,
      modTwoHom_zero, modTwoHom_one, modTwoHom_two, modTwoHom_three] <;> decide

private theorem zmod2_add_cancel_right (a b : ZMod 2) : b + (a + b) = a := by
  rcases zmod2_eq_cases a with rfl | rfl <;> rcases zmod2_eq_cases b with rfl | rfl <;> decide

private theorem zmod2_add_add_left (a b : ZMod 2) : (a + b) + a = b := by
  rcases zmod2_eq_cases a with rfl | rfl <;> rcases zmod2_eq_cases b with rfl | rfl <;> decide

/-- The Gray map `φ : (ι → ZMod 4) ≃ (ι ⊕ ι → ZMod 2)` sending `u = a + 2b ↦ (b, a + b)`. -/
@[expose] def quaternaryGrayMap (ι : Type*) : (ι → ZMod 4) ≃ (ι ⊕ ι → ZMod 2) where
  toFun u := Sum.elim (fun i ↦ highBit (u i)) (fun i ↦ modTwoHom (u i) + highBit (u i))
  invFun v i :=
    liftZMod2 (v (Sum.inl i) + v (Sum.inr i)) + twoMulOfZMod2 (v (Sum.inl i))
  left_inv u := by
    ext i
    simp only [Sum.elim_inl, Sum.elim_inr, zmod2_add_cancel_right]
    exact (eq_liftZMod2_add_twoMulOfZMod2 (u i)).symm
  right_inv v := by
    ext x
    cases x with
    | inl i => simp
    | inr i =>
      simp only [Sum.elim_inr, modTwoHom_liftZMod2_add_twoMulOfZMod2,
        highBit_liftZMod2_add_twoMulOfZMod2]
      exact zmod2_add_add_left _ _

/-- Definitional unfolding of `quaternaryGrayMap`. -/
theorem quaternaryGrayMap_def {ι : Type*} (u : ι → ZMod 4) :
    quaternaryGrayMap ι u =
      Sum.elim (fun i ↦ highBit (u i)) (fun i ↦ modTwoHom (u i) + highBit (u i)) :=
  rfl

@[simp, grind =]
theorem quaternaryGrayMap_apply_inl {ι : Type*} (u : ι → ZMod 4) (i : ι) :
    quaternaryGrayMap ι u (Sum.inl i) = highBit (u i) :=
  rfl

@[simp, grind =]
theorem quaternaryGrayMap_apply_inr {ι : Type*} (u : ι → ZMod 4) (i : ι) :
    quaternaryGrayMap ι u (Sum.inr i) = modTwoHom (u i) + highBit (u i) :=
  rfl

@[simp, grind =]
theorem quaternaryGrayMap_symm_apply {ι : Type*} (v : ι ⊕ ι → ZMod 2) (i : ι) :
    (quaternaryGrayMap ι).symm v i =
      liftZMod2 (v (Sum.inl i) + v (Sum.inr i)) + twoMulOfZMod2 (v (Sum.inl i)) :=
  rfl

@[simp, grind =]
theorem quaternaryGrayMap_zero {ι : Type*} :
    quaternaryGrayMap ι 0 = 0 := by
  ext x
  cases x <;> simp

/-- The Gray map preserves weight: `hammingNorm (quaternaryGrayMap ι u) = quaternaryLeeWeight u`. -/
theorem hammingNorm_quaternaryGrayMap {ι : Type*} [Fintype ι] (u : ι → ZMod 4) :
    hammingNorm (quaternaryGrayMap ι u) = quaternaryLeeWeight u := by
  rw [← sum_val_eq_hammingNorm, Fintype.sum_sum_type, quaternaryLeeWeight_def,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [quaternaryLeeWeightElem_eq_val_add]

private theorem grayDist_coord (x y : ZMod 4) :
    (-highBit x + highBit y).val +
      (-(modTwoHom x + highBit x) + (modTwoHom y + highBit y)).val =
    quaternaryLeeWeightElem (y - x) := by
  rcases zmod4_eq_cases x with rfl | rfl | rfl | rfl <;>
    rcases zmod4_eq_cases y with rfl | rfl | rfl | rfl <;>
    simp only [highBit_zero, highBit_one, highBit_two, highBit_three,
      modTwoHom_zero, modTwoHom_one, modTwoHom_two, modTwoHom_three] <;> decide

/-- The Gray map is an isometry from `(ι → ZMod 4, d_L)` to `(ι ⊕ ι → ZMod 2, d_H)`. -/
theorem hammingDist_quaternaryGrayMap {ι : Type*} [Fintype ι] (u v : ι → ZMod 4) :
    hammingDist (quaternaryGrayMap ι u) (quaternaryGrayMap ι v) = quaternaryLeeDist u v := by
  rw [hammingDist_eq_hammingNorm, ← sum_val_eq_hammingNorm, Fintype.sum_sum_type,
    quaternaryLeeDist_def, quaternaryLeeWeight_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.add_apply, Pi.neg_apply, Pi.sub_apply, sub_eq_neg_add, quaternaryGrayMap_apply_inl,
    quaternaryGrayMap_apply_inr]
  rw [grayDist_coord (u i) (v i), ← quaternaryLeeWeightElem_neg (v i - u i), neg_sub,
    sub_eq_neg_add]

/-! ### 3. Binary Gray Image, Lee Weight Distribution, and Weight Enumerator -/

/-- The binary Gray image `φ(C) ⊆ (ι ⊕ ι → ZMod 2)` of a quaternary code `C ⊆ (ι → ZMod 4)`. -/
def quaternaryGrayImage {ι : Type*} (C : Set (ι → ZMod 4)) : Set (ι ⊕ ι → ZMod 2) :=
  quaternaryGrayMap ι '' C

/-- Definitional unfolding of `quaternaryGrayImage`. -/
theorem quaternaryGrayImage_def {ι : Type*} (C : Set (ι → ZMod 4)) :
    quaternaryGrayImage C = quaternaryGrayMap ι '' C := by
  unfold quaternaryGrayImage
  rfl

@[simp, grind =]
theorem mem_quaternaryGrayImage_iff {ι : Type*} (C : Set (ι → ZMod 4)) (v : ι ⊕ ι → ZMod 2) :
    v ∈ quaternaryGrayImage C ↔ (quaternaryGrayMap ι).symm v ∈ C := by
  rw [quaternaryGrayImage_def]
  exact ⟨fun ⟨x, hx, hxv⟩ ↦ by subst hxv; simpa using hx,
    fun hv ↦ ⟨(quaternaryGrayMap ι).symm v, hv, (quaternaryGrayMap ι).apply_symm_apply v⟩⟩

/-- The binary Gray image has the same cardinality as the parent quaternary code. -/
theorem natCard_quaternaryGrayImage {ι : Type*} (C : Set (ι → ZMod 4)) :
    Nat.card (quaternaryGrayImage C) = Nat.card C := by
  rw [quaternaryGrayImage_def]
  exact Nat.card_image_of_injective (quaternaryGrayMap ι).injective C

end InformationTheory

namespace Set

open InformationTheory PaperLib.InformationTheory.Coding TauCeti

/-- The Lee weight distribution of a quaternary code `C ⊆ (ι → ZMod 4)` at weight `w`. -/
noncomputable def quaternaryLeeWeightDistribution {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 4)) (w : ℕ) : ℕ :=
  Nat.card {x // x ∈ C ∧ quaternaryLeeWeight x = w}

/-- Definitional unfolding of `Set.quaternaryLeeWeightDistribution`. -/
theorem quaternaryLeeWeightDistribution_def {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 4)) (w : ℕ) :
    C.quaternaryLeeWeightDistribution w = Nat.card {x // x ∈ C ∧ quaternaryLeeWeight x = w} := by
  unfold quaternaryLeeWeightDistribution
  rfl

/-- For a finite quaternary code `C`, `quaternaryLeeWeightDistribution C w` counts a filter. -/
theorem quaternaryLeeWeightDistribution_eq_card_filter {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 4)} (hC : C.Finite) (w : ℕ) :
    C.quaternaryLeeWeightDistribution w =
      #{x ∈ hC.toFinset | quaternaryLeeWeight x = w} := by
  refine (Nat.card_eq_card_finite_toFinset
    (hC.subset (t := {x | x ∈ C ∧ quaternaryLeeWeight x = w}) fun _ hx ↦ hx.1)).trans ?_
  congr 1
  ext x
  simp

/-- The homogeneous Lee weight enumerator of `C ⊆ (ι → ZMod 4)` in `MvPolynomial (Fin 2) ℤ`. -/
noncomputable def quaternaryLeeWeightEnumerator {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 4)) : MvPolynomial (Fin 2) ℤ :=
  ∑ w ∈ Finset.range (2 * Fintype.card ι + 1),
    MvPolynomial.C (C.quaternaryLeeWeightDistribution w : ℤ) *
      MvPolynomial.X 0 ^ (2 * Fintype.card ι - w) * MvPolynomial.X 1 ^ w

/-- Definitional unfolding of `Set.quaternaryLeeWeightEnumerator`. -/
theorem quaternaryLeeWeightEnumerator_def {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 4)) :
    C.quaternaryLeeWeightEnumerator =
      ∑ w ∈ Finset.range (2 * Fintype.card ι + 1),
        MvPolynomial.C (C.quaternaryLeeWeightDistribution w : ℤ) *
          MvPolynomial.X 0 ^ (2 * Fintype.card ι - w) * MvPolynomial.X 1 ^ w := by
  unfold quaternaryLeeWeightEnumerator
  rfl

/-- Codeword-sum expansion of `Set.quaternaryLeeWeightEnumerator` for finite `C`. -/
theorem quaternaryLeeWeightEnumerator_eq_sum {ι : Type*} [Fintype ι]
    {C : Set (ι → ZMod 4)} (hC : C.Finite) :
    C.quaternaryLeeWeightEnumerator =
      ∑ c ∈ hC.toFinset,
        MvPolynomial.X 0 ^ (2 * Fintype.card ι - quaternaryLeeWeight c) *
          MvPolynomial.X 1 ^ quaternaryLeeWeight c := by
  classical
  rw [quaternaryLeeWeightEnumerator_def,
    ← Finset.sum_fiberwise_of_maps_to (g := quaternaryLeeWeight)
      (t := Finset.range (2 * Fintype.card ι + 1))
      fun x _ ↦ Finset.mem_range_succ_iff.mpr (quaternaryLeeWeight_le_two_mul_card x)]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_congr rfl fun c hc ↦ by rw [(Finset.mem_filter.mp hc).2],
    Finset.sum_const, nsmul_eq_mul, quaternaryLeeWeightDistribution_eq_card_filter hC,
    map_natCast, mul_assoc]

/-- The minimum Lee distance of a quaternary code `C ⊆ (ι → ZMod 4)`. -/
noncomputable def quaternaryLeeMinDist {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 4)) : ℕ :=
  sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ quaternaryLeeDist x y = d}

/-- Definitional unfolding of `Set.quaternaryLeeMinDist`. -/
theorem quaternaryLeeMinDist_def {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 4)) :
    C.quaternaryLeeMinDist = sInf {d | ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧ quaternaryLeeDist x y = d} := by
  unfold quaternaryLeeMinDist
  rfl

end Set

namespace InformationTheory

/-- The binary Hamming weight distribution of `quaternaryGrayImage C` equals the Lee weight
distribution of `C`. -/
theorem weightDistribution_quaternaryGrayImage {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 4)) (w : ℕ) :
    (quaternaryGrayImage C).weightDistribution w = C.quaternaryLeeWeightDistribution w := by
  rw [Set.weightDistribution_def, Set.quaternaryLeeWeightDistribution_def]
  refine Nat.card_congr
    { toFun := fun v ↦ ⟨(quaternaryGrayMap ι).symm v.1,
        (mem_quaternaryGrayImage_iff C v.1).mp v.2.1, by
        have h := hammingNorm_quaternaryGrayMap ((quaternaryGrayMap ι).symm v.1)
        simp only [Equiv.apply_symm_apply] at h
        exact h.symm.trans v.2.2⟩
      invFun := fun c ↦ ⟨quaternaryGrayMap ι c.1,
        (mem_quaternaryGrayImage_iff C (quaternaryGrayMap ι c.1)).mpr
          (by simpa using c.2.1),
        (hammingNorm_quaternaryGrayMap c.1).trans c.2.2⟩
      left_inv := fun v ↦ Subtype.ext ((quaternaryGrayMap ι).apply_symm_apply v.1)
      right_inv := fun c ↦ Subtype.ext ((quaternaryGrayMap ι).symm_apply_apply c.1) }

/-- The homogeneous binary Hamming weight enumerator of `quaternaryGrayImage C` equals the
homogeneous Lee weight enumerator of `C`. -/
theorem weightEnumerator_quaternaryGrayImage {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 4)) :
    (quaternaryGrayImage C).weightEnumerator = C.quaternaryLeeWeightEnumerator := by
  rw [Set.weightEnumerator_def, Set.quaternaryLeeWeightEnumerator_def, Fintype.card_sum, two_mul]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [weightDistribution_quaternaryGrayImage]

/-- The minimum Hamming distance of `quaternaryGrayImage C` equals the minimum Lee distance
of `C`. -/
theorem hammingMinDist_quaternaryGrayImage {ι : Type*} [Fintype ι]
    (C : Set (ι → ZMod 4)) :
    (quaternaryGrayImage C).hammingMinDist = C.quaternaryLeeMinDist := by
  rw [Set.hammingMinDist_def, Set.quaternaryLeeMinDist_def]
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, quaternaryGrayImage_def, Set.mem_image, exists_exists_and_eq_and]
  constructor
  · rintro ⟨x, hx, y, hy, hne, hd⟩
    refine ⟨x, hx, y, hy, fun hxy ↦ hne (congrArg _ hxy), ?_⟩
    rwa [hammingDist_quaternaryGrayMap] at hd
  · rintro ⟨x, hx, y, hy, hne, hd⟩
    refine ⟨x, hx, y, hy, fun hxy ↦ hne ((quaternaryGrayMap ι).injective hxy), ?_⟩
    rwa [hammingDist_quaternaryGrayMap]

/-! ### 4. Wan's Linearity Criterion for Binary Gray Images -/

private lemma zmod4_add_table :
    (1 : ZMod 4) + 1 = 2 ∧ (1 : ZMod 4) + 2 = 3 ∧ (1 : ZMod 4) + 3 = 0 ∧
    (2 : ZMod 4) + 1 = 3 ∧ (2 : ZMod 4) + 2 = 0 ∧ (2 : ZMod 4) + 3 = 1 ∧
    (3 : ZMod 4) + 1 = 0 ∧ (3 : ZMod 4) + 2 = 1 ∧ (3 : ZMod 4) + 3 = 2 := by
  decide

private theorem grayAdd_coord_inl (a b : ZMod 4) :
    highBit a + highBit b = highBit (a + b + twoMulOfZMod2 (modTwoHom a * modTwoHom b)) := by
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := zmod4_add_table
  rcases zmod4_eq_cases a with rfl | rfl | rfl | rfl <;>
    rcases zmod4_eq_cases b with rfl | rfl | rfl | rfl <;>
    simp only [modTwoHom_zero, modTwoHom_one, modTwoHom_two, modTwoHom_three,
      highBit_zero, highBit_one, highBit_two, highBit_three,
      twoMulOfZMod2_zero, twoMulOfZMod2_one, mul_zero, mul_one,
      add_zero, zero_add, h11, h12, h13, h21, h22, h23, h31, h32, h33] <;> decide

private theorem grayAdd_coord_inr (a b : ZMod 4) :
    (modTwoHom a + highBit a) + (modTwoHom b + highBit b) =
      modTwoHom (a + b + twoMulOfZMod2 (modTwoHom a * modTwoHom b)) +
        highBit (a + b + twoMulOfZMod2 (modTwoHom a * modTwoHom b)) := by
  obtain ⟨h11, h12, h13, h21, h22, h23, h31, h32, h33⟩ := zmod4_add_table
  rcases zmod4_eq_cases a with rfl | rfl | rfl | rfl <;>
    rcases zmod4_eq_cases b with rfl | rfl | rfl | rfl <;>
    simp only [modTwoHom_zero, modTwoHom_one, modTwoHom_two, modTwoHom_three,
      highBit_zero, highBit_one, highBit_two, highBit_three,
      twoMulOfZMod2_zero, twoMulOfZMod2_one, mul_zero, mul_one,
      add_zero, zero_add, h11, h12, h13, h21, h22, h23, h31, h32, h33] <;> decide

/-- Fundamental Gray addition identity: `φ(x) + φ(y) = φ(x + y + 2 α(x) * α(y))`. -/
theorem quaternaryGrayMap_add_eq_add_twoMul {ι : Type*} (x y : ι → ZMod 4) :
    quaternaryGrayMap ι x + quaternaryGrayMap ι y =
      quaternaryGrayMap ι (x + y + fun i ↦ twoMulOfZMod2 (modTwoHom (x i) * modTwoHom (y i))) := by
  ext z
  cases z with
  | inl i => exact grayAdd_coord_inl (x i) (y i)
  | inr i => exact grayAdd_coord_inr (x i) (y i)

/-- A quaternary code `C ⊆ (ι → ZMod 4)` has a *linear Gray image* if `quaternaryGrayImage C`
is the underlying set of a binary linear code `L : LinearCode (ZMod 2) (ι ⊕ ι)`. -/
def IsLinearGrayImage {ι : Type*} (C : Set (ι → ZMod 4)) : Prop :=
  ∃ L : LinearCode (ZMod 2) (ι ⊕ ι), (L : Set (ι ⊕ ι → ZMod 2)) = quaternaryGrayImage C

/-- Definitional characterization of `IsLinearGrayImage`. -/
theorem isLinearGrayImage_def {ι : Type*} (C : Set (ι → ZMod 4)) :
    IsLinearGrayImage C ↔
      ∃ L : LinearCode (ZMod 2) (ι ⊕ ι), (L : Set (ι ⊕ ι → ZMod 2)) = quaternaryGrayImage C :=
  Iff.rfl

/-- A quaternary linear code `C` has a linear Gray image if and only if `C` is closed under the
quadratic operation `(x, y) ↦ 2 α(x) * α(y)`. -/
theorem isLinearGrayImage_iff_forall_mem {ι : Type*} (C : LinearCode (ZMod 4) ι) :
    IsLinearGrayImage (C : Set (ι → ZMod 4)) ↔
      ∀ x ∈ C, ∀ y ∈ C,
        (fun i ↦ twoMulOfZMod2 (modTwoHom (x i) * modTwoHom (y i))) ∈ C := by
  constructor
  · rintro ⟨L, hL⟩ x hx y hy
    have hx' : quaternaryGrayMap ι x ∈ L := by
      rw [← SetLike.mem_coe, hL]
      exact ⟨x, hx, rfl⟩
    have hy' : quaternaryGrayMap ι y ∈ L := by
      rw [← SetLike.mem_coe, hL]
      exact ⟨y, hy, rfl⟩
    have hsum : quaternaryGrayMap ι x + quaternaryGrayMap ι y ∈ L := L.add_mem hx' hy'
    rw [← SetLike.mem_coe, hL, quaternaryGrayMap_add_eq_add_twoMul,
      mem_quaternaryGrayImage_iff, Equiv.symm_apply_apply] at hsum
    have hsub := C.sub_mem hsum (C.add_mem hx hy)
    simpa [add_sub_cancel_left] using hsub
  · intro hclosed
    let L : LinearCode (ZMod 2) (ι ⊕ ι) :=
      { carrier := quaternaryGrayImage (C : Set (ι → ZMod 4))
        zero_mem' := ⟨0, C.zero_mem, quaternaryGrayMap_zero⟩
        add_mem' := by
          rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
          rw [quaternaryGrayMap_add_eq_add_twoMul]
          exact ⟨_, C.add_mem (C.add_mem hx hy) (hclosed x hx y hy), rfl⟩
        smul_mem' := by
          rintro c _ ⟨x, hx, rfl⟩
          rcases zmod2_eq_cases c with rfl | rfl
          · exact ⟨0, C.zero_mem, by simp⟩
          · exact ⟨x, hx, by simp⟩ }
    exact ⟨L, rfl⟩

/-- **Wan's Linearity Criterion** (`[Wan 1997, Corollary 3.17]`): a quaternary linear code `C`
spanned by a family `(x_a)_{a ∈ κ}` has a linear Gray image if and only if
`2 α(x_a) * α(x_b) ∈ C` for all `a, b ∈ κ`. -/
theorem isLinearGrayImage_iff_span {ι κ : Type*} (C : LinearCode (ZMod 4) ι)
    (x : κ → ι → ZMod 4) (hspan : Submodule.span (ZMod 4) (Set.range x) = C) :
    IsLinearGrayImage (C : Set (ι → ZMod 4)) ↔
      ∀ a b : κ,
        (fun i ↦ twoMulOfZMod2 (modTwoHom (x a i) * modTwoHom (x b i))) ∈ C := by
  rw [isLinearGrayImage_iff_forall_mem]
  constructor
  · intro h a b
    have ha : x a ∈ C := hspan ▸ Submodule.subset_span ⟨a, rfl⟩
    have hb : x b ∈ C := hspan ▸ Submodule.subset_span ⟨b, rfl⟩
    exact h (x a) ha (x b) hb
  · intro hgen
    let quad (u v : ι → ZMod 4) : ι → ZMod 4 :=
      fun i ↦ twoMulOfZMod2 (modTwoHom (u i) * modTwoHom (v i))
    have hquad_add_left : ∀ u₁ u₂ v, quad (u₁ + u₂) v = quad u₁ v + quad u₂ v := by
      intro u₁ u₂ v
      ext i
      simp [quad, add_mul, map_add]
    have hquad_add_right : ∀ u v₁ v₂, quad u (v₁ + v₂) = quad u v₁ + quad u v₂ := by
      intro u v₁ v₂
      ext i
      simp [quad, mul_add, map_add]
    have hquad_smul_left : ∀ (r : ZMod 4) u v, quad (r • u) v = r • quad u v := by
      intro r u v
      ext i
      simp only [quad, Pi.smul_apply, smul_eq_mul, map_mul, mul_assoc]
      exact (zmod4_mul_twoMulOfZMod2 r _).symm
    have hquad_smul_right : ∀ (r : ZMod 4) u v, quad u (r • v) = r • quad u v := by
      intro r u v
      ext i
      simp only [quad, Pi.smul_apply, smul_eq_mul, map_mul]
      rw [mul_left_comm]
      exact (zmod4_mul_twoMulOfZMod2 r _).symm
    have hstep1 : ∀ a : κ, ∀ v ∈ C, quad (x a) v ∈ C := by
      intro a v hv
      rw [← hspan] at hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · rintro _ ⟨b, rfl⟩
        exact hgen a b
      · change quad (x a) 0 ∈ C
        have h0 : quad (x a) 0 = 0 := by ext i; simp [quad]
        rw [h0]
        exact C.zero_mem
      · intro v₁ v₂ _ _ hv₁ hv₂
        change quad (x a) (v₁ + v₂) ∈ C
        rw [hquad_add_right]
        exact C.add_mem hv₁ hv₂
      · intro r v₁ _ hv₁
        change quad (x a) (r • v₁) ∈ C
        rw [hquad_smul_right]
        exact C.smul_mem r hv₁
    intro u hu v hv
    rw [← hspan] at hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨a, rfl⟩
      exact hstep1 a v hv
    · change quad 0 v ∈ C
      have h0 : quad 0 v = 0 := by ext i; simp [quad]
      rw [h0]
      exact C.zero_mem
    · intro u₁ u₂ _ _ hu₁ hu₂
      change quad (u₁ + u₂) v ∈ C
      rw [hquad_add_left]
      exact C.add_mem hu₁ hu₂
    · intro r u₁ _ hu₁
      change quad (r • u₁) v ∈ C
      rw [hquad_smul_left]
      exact C.smul_mem r hu₁

/-! ### 5. Character-Sum Lee Weight and $\mathbb{Z}_4$ Inner-Product Carry Formula -/

/-- Character-sum formula for twice the elementwise Lee weight of `x : ZMod 4`. -/
theorem two_mul_quaternaryLeeWeightElem_eq (x : ZMod 4) :
    2 * (quaternaryLeeWeightElem x : ℤ) =
      2 - (-1 : ℤ) ^ (highBit x).val - (-1 : ℤ) ^ (modTwoHom x + highBit x).val := by
  rcases zmod4_eq_cases x with rfl | rfl | rfl | rfl <;>
    simp only [quaternaryLeeWeightElem_zero, quaternaryLeeWeightElem_one,
      quaternaryLeeWeightElem_two, quaternaryLeeWeightElem_three,
      highBit_zero, highBit_one, highBit_two, highBit_three,
      modTwoHom_zero, modTwoHom_one, modTwoHom_two, modTwoHom_three,
      add_zero, zero_add] <;> norm_num <;> rfl

/-- Character-sum formula for twice the Lee weight of a finite quaternary word `w : ι → ZMod 4`. -/
theorem two_mul_quaternaryLeeWeight_eq {ι : Type*} [Fintype ι] (w : ι → ZMod 4) :
    2 * (quaternaryLeeWeight w : ℤ) =
      2 * Fintype.card ι - ∑ i : ι, (-1 : ℤ) ^ (highBit (w i)).val -
        ∑ i : ι, (-1 : ℤ) ^ (modTwoHom (w i) + highBit (w i)).val := by
  rw [quaternaryLeeWeight_def, Nat.cast_sum, Finset.mul_sum]
  simp_rw [two_mul_quaternaryLeeWeightElem_eq, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_comm (Fintype.card ι : ℤ) 2]

private lemma liftZMod2_mul_eq_ite (a b : ZMod 2) :
    liftZMod2 a * liftZMod2 b = if a ≠ 0 ∧ b ≠ 0 then (1 : ZMod 4) else 0 := by
  rcases zmod2_eq_cases a with rfl | rfl <;> rcases zmod2_eq_cases b with rfl | rfl <;> decide

private lemma choose_two_add_four_mul_mod_two (r q : ℕ) :
    Nat.choose (r + 4 * q) 2 % 2 = Nat.choose r 2 % 2 := by
  cases q with
  | zero => simp
  | succ q' =>
    have hmul :
        (r + 4 * (q' + 1)) * (r + 4 * (q' + 1) - 1) =
          r * (r - 1) + 2 * (2 * ((q' + 1) * (2 * r + 4 * q' + 3))) := by
      cases r with
      | zero =>
        have hsub : 4 * (q' + 1) - 1 = 3 + 4 * q' := by omega
        simp only [zero_add, hsub]
        ring
      | succ r' =>
        have hsub : r' + 1 + 4 * (q' + 1) - 1 = r' + 4 * (q' + 1) := by omega
        have hsub2 : r' + 1 - 1 = r' := by omega
        rw [hsub, hsub2]
        ring
    have hdiv :
        Nat.choose (r + 4 * (q' + 1)) 2 =
          Nat.choose r 2 + 2 * ((q' + 1) * (2 * r + 4 * q' + 3)) := by
      rw [Nat.choose_two_right, Nat.choose_two_right, hmul, Nat.add_mul_div_left _ _ (by decide)]
    omega

private lemma natCast_zmod4_eq_liftZMod2_add_twoMulOfZMod2 (k : ℕ) :
    (k : ZMod 4) =
      liftZMod2 (k : ZMod 2) + twoMulOfZMod2 ((Nat.choose k 2 : ℕ) : ZMod 2) := by
  have hk : (k : ZMod 4) = ((k % 4 : ℕ) : ZMod 4) := by
    have h4 : ((4 : ℕ) : ZMod 4) = 0 := by decide
    conv_lhs => rw [← Nat.mod_add_div k 4]
    rw [Nat.cast_add, Nat.cast_mul, h4, zero_mul, add_zero]
  have hk2 : (k : ZMod 2) = ((k % 4 : ℕ) : ZMod 2) := by
    have h42 : ((4 : ℕ) : ZMod 2) = 0 := by decide
    conv_lhs => rw [← Nat.mod_add_div k 4]
    rw [Nat.cast_add, Nat.cast_mul, h42, zero_mul, add_zero]
  have hc2 : ((Nat.choose k 2 : ℕ) : ZMod 2) = ((Nat.choose (k % 4) 2 : ℕ) : ZMod 2) := by
    have hmod : Nat.choose k 2 % 2 = Nat.choose (k % 4) 2 % 2 := by
      conv_lhs => rw [← Nat.mod_add_div k 4]
      exact choose_two_add_four_mul_mod_two (k % 4) (k / 4)
    exact (ZMod.natCast_eq_natCast_iff' _ _ 2).mpr hmod
  rw [hk, hk2, hc2]
  have hr : k % 4 < 4 := Nat.mod_lt k (by decide)
  interval_cases k % 4 <;> decide

/-- Exact $\mathbb{Z}_4$ inner-product carry formula for lifted binary vectors:
`∑ i, liftZMod2 (x i) * liftZMod2 (y i)` equals `liftZMod2 (x ⬝ᵥ y)` plus the $2$-torsion carry
`2 * (Nat.choose (wordSupport x ∩ wordSupport y).card 2 : ZMod 2)`. -/
theorem sum_liftZMod2_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (x y : ι → ZMod 2) :
    (∑ i : ι, liftZMod2 (x i) * liftZMod2 (y i)) =
      liftZMod2 (x ⬝ᵥ y) +
        twoMulOfZMod2 ((Nat.choose (wordSupport x ∩ wordSupport y).card 2 : ℕ) : ZMod 2) := by
  set k : ℕ := (wordSupport x ∩ wordSupport y).card
  have hsum4 : (∑ i : ι, liftZMod2 (x i) * liftZMod2 (y i)) = (k : ZMod 4) := by
    simp_rw [liftZMod2_mul_eq_ite]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext i
    simp [mem_wordSupport]
  have hdot2 : x ⬝ᵥ y = (k : ZMod 2) := by
    change (∑ i : ι, x i * y i) = (k : ZMod 2)
    have hterm : ∀ i : ι, x i * y i = if x i ≠ 0 ∧ y i ≠ 0 then (1 : ZMod 2) else 0 := by
      intro i
      generalize x i = a
      generalize y i = b
      rcases zmod2_eq_cases a with rfl | rfl <;> rcases zmod2_eq_cases b with rfl | rfl <;> decide
    simp_rw [hterm]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    congr 2
    ext i
    simp [mem_wordSupport]
  rw [hsum4, hdot2]
  exact natCast_zmod4_eq_liftZMod2_add_twoMulOfZMod2 k

/-- When `x` and `y` overlap in at most one coordinate, the $\mathbb{Z}_4$ inner product of their
lifts has zero carry. -/
theorem sum_liftZMod2_mul_eq_of_card_inter_le_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x y : ι → ZMod 2} (h : (wordSupport x ∩ wordSupport y).card ≤ 1) :
    (∑ i : ι, liftZMod2 (x i) * liftZMod2 (y i)) = liftZMod2 (x ⬝ᵥ y) := by
  rw [sum_liftZMod2_mul_eq]
  have hchoose : Nat.choose (wordSupport x ∩ wordSupport y).card 2 = 0 :=
    Nat.choose_eq_zero_of_lt (by omega)
  simp [hchoose]

/-! ### 6. Concrete Non-Vacuity Witnesses -/

/-- Concrete Gray-isometry witness on `Fin 2 → ZMod 4` exercising all four elements `0, 1, 2, 3`. -/
theorem quaternaryLeeWeight_grayMap_witness :
    let w₁ : Fin 2 → ZMod 4 := ![3, 2]
    let w₂ : Fin 2 → ZMod 4 := ![1, 0]
    quaternaryLeeWeight w₁ = 3 ∧
      hammingNorm (quaternaryGrayMap (Fin 2) w₁) = 3 ∧
      quaternaryLeeDist w₁ w₂ = 4 ∧
      hammingDist (quaternaryGrayMap (Fin 2) w₁) (quaternaryGrayMap (Fin 2) w₂) = 4 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · decide
  · rw [hammingNorm_quaternaryGrayMap]; decide
  · decide
  · rw [hammingDist_quaternaryGrayMap]; decide

/-- Concrete witness distinguishing linear and nonlinear Gray images: `span {(1, 1, 0), (1, 0, 1)}`
over `ZMod 4` has a nonlinear Gray image, whereas `span {(2, 2)}` has a linear Gray image. -/
theorem isLinearGrayImage_witness :
    let C₁ : LinearCode (ZMod 4) (Fin 3) :=
      Submodule.span (ZMod 4) {![(1 : ZMod 4), 1, 0], ![(1 : ZMod 4), 0, 1]}
    let C₂ : LinearCode (ZMod 4) (Fin 2) := Submodule.span (ZMod 4) {![(2 : ZMod 4), 2]}
    ¬ IsLinearGrayImage (C₁ : Set (Fin 3 → ZMod 4)) ∧
      IsLinearGrayImage (C₂ : Set (Fin 2 → ZMod 4)) := by
  intro C₁ C₂
  let g : Fin 2 → Fin 3 → ZMod 4 := ![ ![(1 : ZMod 4), 1, 0], ![(1 : ZMod 4), 0, 1] ]
  have hspan₁ : Submodule.span (ZMod 4) (Set.range g) = C₁ := by
    have hr : Set.range g = {![(1 : ZMod 4), 1, 0], ![(1 : ZMod 4), 0, 1]} := by
      ext v
      simp only [Set.mem_range, Fin.exists_fin_two, g, Matrix.cons_val_zero, Matrix.cons_val_one,
        Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    rw [hr]
  have hspan₂ : Submodule.span (ZMod 4) (Set.range fun _ : Unit ↦ ![(2 : ZMod 4), 2]) = C₂ := by
    simp [C₂]
  refine ⟨?_, ?_⟩
  · rw [isLinearGrayImage_iff_span C₁ g hspan₁]
    intro h
    have hmem : (![(2 : ZMod 4), 0, 0]) ∈ C₁ := by
      have h01 := h 0 1
      convert h01 using 1
      ext i
      fin_cases i <;> simp [g]
    rw [← hspan₁, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    rcases hmem with ⟨c, hc⟩
    rw [Finsupp.sum_of_support_subset c (Finset.subset_univ _) (fun i a ↦ a • g i)
        (fun _ _ ↦ zero_smul _ _), Fin.sum_univ_two] at hc
    have h0 := congrFun hc 0
    have h1 := congrFun hc 1
    have h2 := congrFun hc 2
    change c 0 * 1 + c 1 * 1 = 2 at h0
    change c 0 * 1 + c 1 * 0 = 0 at h1
    change c 0 * 0 + c 1 * 1 = 0 at h2
    simp only [mul_one, mul_zero, add_zero, zero_add] at h0 h1 h2
    rw [h1, h2] at h0
    exact absurd h0 (by decide)
  · rw [isLinearGrayImage_iff_span C₂ _ hspan₂]
    intro _ _
    have hzero :
        (fun i : Fin 2 ↦
          twoMulOfZMod2 (modTwoHom ((![(2 : ZMod 4), 2]) i) *
            modTwoHom ((![(2 : ZMod 4), 2]) i))) = 0 := by
      ext i
      fin_cases i <;> simp
    rw [hzero]
    exact C₂.zero_mem

end InformationTheory
