module

public import PaperLib.NumberTheory.DifferingDegreeForms.Defs
public import PaperLib.NumberTheory.Analytic.DifferingDegreeForms.MultilinearForms

import Mathlib.Algebra.Order.Chebyshev
import PaperLib.NumberTheory.Analytic.DifferingDegreeForms.AbelSummation

/-!
# Asymmetric Weyl Differencing and Abel-Summation Phase Removal

This module establishes the asymmetric Van der Corput / Weyl differencing inequality (one
`q`-shifted averaging step followed by `d - 2` unshifted Weyl steps) and removes both the rational
approximation `a / q` (via congruence modulo `q`) and the small residual phase `β₁ · F` (via
multidimensional Abel summation from `AbelSummation.lean`), bounding each inner exponential sum by
a product of `Real.expSumCap` factors in the multilinear form of `G`.

All declarations in this module are proved under standard Lean axioms.
-/

public section

open Finset

namespace PaperLib.NumberTheory.Analytic.DifferingDegreeForms

/-- Real representative of a `UnitAddCircle` element whose absolute value equals its torus norm. -/
theorem exists_real_lift_unitAddCircle (t : UnitAddCircle) :
    ∃ r : ℝ, (r : UnitAddCircle) = t ∧ |r| = ‖t‖ := by
  induction t using QuotientAddGroup.induction_on with | H x =>
  refine ⟨x - round x, ?_, ?_⟩
  · have hz : (((round x : ℤ) : ℝ) : UnitAddCircle) = 0 :=
      norm_eq_zero.mp (by
        rw [← Real.distInt_eq_norm_unitAddCircle, Real.distInt_eq_zero_iff]
        exact ⟨round x, rfl⟩)
    rw [QuotientAddGroup.mk_sub, hz, sub_zero]
  · rw [← Real.distInt_def, Real.distInt_eq_norm_unitAddCircle]

/-- Shifted intersection box `B ∩ (B - v)` of an integer coordinate box `∏ [A i, B i]`. -/
def shiftedBox {n : ℕ} (A B v : Fin n → ℤ) : (Fin n → ℤ) × (Fin n → ℤ) :=
  (fun i ↦ max (A i) (A i - v i), fun i ↦ min (B i) (B i - v i))

theorem mem_shiftedBox_iff {n : ℕ} {A B v x : Fin n → ℤ} :
    x ∈ CircleMethod.intBoxFinset n (shiftedBox A B v).1 (shiftedBox A B v).2 ↔
      x ∈ CircleMethod.intBoxFinset n A B ∧ x + v ∈ CircleMethod.intBoxFinset n A B := by
  simp only [CircleMethod.mem_intBoxFinset_iff, shiftedBox, max_le_iff, le_min_iff, Pi.add_apply]
  constructor
  · intro h
    refine ⟨fun i ↦ ⟨(h i).1.1, (h i).2.1⟩, fun i ↦ ?_⟩
    have h1 := (h i).1.2
    have h2 := (h i).2.2
    exact ⟨by omega, by omega⟩
  · rintro ⟨h1, h2⟩ i
    have ha := (h2 i).1
    have hb := (h2 i).2
    exact ⟨⟨(h1 i).1, by omega⟩, ⟨(h1 i).2, by omega⟩⟩

theorem shiftedBox_bounds {n : ℕ} {A B v : Fin n → ℤ} {X : ℝ}
    (hAB : ∀ i, -X ≤ (A i : ℝ) ∧ (B i : ℝ) ≤ X) :
    ∀ i, -X ≤ ((shiftedBox A B v).1 i : ℝ) ∧ ((shiftedBox A B v).2 i : ℝ) ≤ X :=
  fun i ↦ by
    simp only [shiftedBox]
    exact ⟨(hAB i).1.trans (Int.cast_le.mpr (le_max_left _ _)),
      (Int.cast_le.mpr (min_le_left _ _)).trans (hAB i).2⟩

/-- Iterated shifted intersection box along a list of differencing vectors. -/
def iterBox {n : ℕ} (A B : Fin n → ℤ) :
    List (Fin n → ℤ) → (Fin n → ℤ) × (Fin n → ℤ)
  | [] => (A, B)
  | v :: vs => shiftedBox (iterBox A B vs).1 (iterBox A B vs).2 v

theorem iterBox_bounds {n : ℕ} {A B : Fin n → ℤ} {X : ℝ}
    (hAB : ∀ i, -X ≤ (A i : ℝ) ∧ (B i : ℝ) ≤ X) (vs : List (Fin n → ℤ)) :
    ∀ i, -X ≤ ((iterBox A B vs).1 i : ℝ) ∧ ((iterBox A B vs).2 i : ℝ) ≤ X := by
  induction vs with
  | nil => exact hAB
  | cons v vs ih => exact shiftedBox_bounds ih

/-- Differencing-tuple box `(-H₁, H₁)^n × ((-H₂, H₂)^n)^r`. -/
def weylDiffBox {n : ℕ} (H₁ H₂ : ℕ) (r : ℕ) : Finset (Fin (r + 1) → Fin n → ℤ) :=
  Fintype.piFinset fun i : Fin (r + 1) ↦
    Fintype.piFinset fun _ : Fin n ↦
      if i.val = 0 then Ioo (-(H₁ : ℤ)) (H₁ : ℤ) else Ioo (-(H₂ : ℤ)) (H₂ : ℤ)

@[simp]
theorem mem_weylDiffBox {n H₁ H₂ r : ℕ} {h : Fin (r + 1) → Fin n → ℤ} :
    h ∈ weylDiffBox (n := n) H₁ H₂ r ↔
      ∀ (i : Fin (r + 1)) (a : Fin n),
        h i a ∈ if i.val = 0 then Ioo (-(H₁ : ℤ)) (H₁ : ℤ) else Ioo (-(H₂ : ℤ)) (H₂ : ℤ) := by
  simp only [weylDiffBox, Fintype.mem_piFinset]

/-- Scaled tuple multiplying slot `0` by `q` and leaving slots `i ≥ 1` unchanged. -/
def scaledTuple {n d : ℕ} (q : ℕ) (h : Fin (d - 1) → Fin n → ℤ) :
    Fin (d - 1) → Fin n → ℤ :=
  fun i ↦ if i.val = 0 then (q : ℤ) • h i else h i

@[simp]
theorem scaledTuple_apply {n d : ℕ} (q : ℕ) (h : Fin (d - 1) → Fin n → ℤ) (i : Fin (d - 1)) :
    scaledTuple q h i = if i.val = 0 then (q : ℤ) • h i else h i := by rfl

/-- Recursive list of scaled differencing vectors matching `iterBox`. -/
def weylScaledList {n : ℕ} (q : ℕ) : ∀ {r : ℕ},
    (Fin (r + 1) → Fin n → ℤ) → List (Fin n → ℤ)
  | 0, h => [(q : ℤ) • h 0]
  | _ + 1, h => h (Fin.last _) :: weylScaledList q (fun i ↦ h (Fin.castSucc i))

theorem weylScaledList_perm {n : ℕ} (q : ℕ) : ∀ {r : ℕ} (h : Fin (r + 1) → Fin n → ℤ),
    (weylScaledList q h).Perm
      (List.ofFn fun i : Fin (r + 1) ↦ if i.val = 0 then (q : ℤ) • h i else h i)
  | 0, h => by simp [weylScaledList]
  | r + 1, h => by
    rw [weylScaledList, List.ofFn_succ', List.concat_eq_append]
    have hlast : ¬ (Fin.last (r + 1) : Fin (r + 2)).val = 0 := by simp
    simp only [hlast, ↓reduceIte]
    have ih := weylScaledList_perm q (fun i : Fin (r + 1) ↦ h (Fin.castSucc i))
    have heq : (List.ofFn fun i : Fin (r + 1) ↦
        if (Fin.castSucc i).val = 0 then (q : ℤ) • h (Fin.castSucc i)
        else h (Fin.castSucc i)) =
        (List.ofFn fun i : Fin (r + 1) ↦
          if i.val = 0 then (q : ℤ) • h (Fin.castSucc i) else h (Fin.castSucc i)) := by rfl
    rw [heq]
    exact (List.Perm.cons _ ih).trans (List.perm_append_singleton _ _).symm

private lemma norm_sum_sq_eq_double_sum {ι : Type*} (S : Finset ι) (f : ι → ℂ) :
    ((‖∑ x ∈ S, f x‖ ^ 2 : ℝ) : ℂ) = ∑ x ∈ S, ∑ y ∈ S, f x * star (f y) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [mul_sum]
  rfl

private lemma norm_sum_intBox_sq_le_vdc_shift {n : ℕ} {A B : Fin n → ℤ} {X : ℝ} (hX : 1 ≤ X)
    (hAB : ∀ i, -X ≤ (A i : ℝ) ∧ (B i : ℝ) ≤ X) {q H₁ : ℕ} (hH₁ : 1 ≤ H₁)
    (hqH₁ : (q : ℝ) * (H₁ : ℝ) ≤ X) (φ : (Fin n → ℤ) → UnitAddCircle) :
    ‖∑ x ∈ CircleMethod.intBoxFinset n A B, UnitAddCircle.stdExp (φ x)‖ ^ 2 ≤
      (5 * X) ^ n * ((H₁ : ℝ) ^ n)⁻¹ *
        ∑ h₁ ∈ Fintype.piFinset (fun _ : Fin n ↦ Ioo (-(H₁ : ℤ)) (H₁ : ℤ)),
          ‖∑ x ∈ CircleMethod.intBoxFinset n (shiftedBox A B ((q : ℤ) • h₁)).1
              (shiftedBox A B ((q : ℤ) • h₁)).2,
            UnitAddCircle.stdExp (fwdDiff ((q : ℤ) • h₁) φ x)‖ := by
  let Box := CircleMethod.intBoxFinset n A B
  let UBox : Finset (Fin n → ℤ) := Fintype.piFinset fun _ : Fin n ↦ Ico (0 : ℤ) (H₁ : ℤ)
  let YBox : Finset (Fin n → ℤ) := CircleMethod.symmIntBox n (2 * X)
  let B₁Box : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Ioo (-(H₁ : ℤ)) (H₁ : ℤ)
  let f : (Fin n → ℤ) → ℂ := fun x ↦ if x ∈ Box then UnitAddCircle.stdExp (φ x) else 0
  have hU_card : #UBox = H₁ ^ n := by
    rw [Fintype.card_piFinset_const, Int.card_Ico]; simp
  have hY_card : (#YBox : ℝ) ≤ (5 * X) ^ n := by
    rw [CircleMethod.card_symmIntBox_of_nonneg n (by linarith), Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n
    have hfl : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
    push_cast; linarith
  have hS_avg : (((H₁ : ℝ) ^ n : ℝ) : ℂ) * (∑ x ∈ Box, UnitAddCircle.stdExp (φ x)) =
      ∑ y ∈ YBox, ∑ u ∈ UBox, f (y + (q : ℤ) • u) := by
    have hinner : ∀ u ∈ UBox, ∑ y ∈ YBox, f (y + (q : ℤ) • u) =
        ∑ x ∈ Box, UnitAddCircle.stdExp (φ x) := fun u hu ↦ by
      rw [Fintype.mem_piFinset] at hu
      let g : (Fin n → ℤ) → (Fin n → ℤ) := fun y ↦ y + (q : ℤ) • u
      have hginj : Function.Injective g := fun y₁ y₂ h ↦ by
        ext i; have := congrFun h i; dsimp [g] at this; omega
      have hsub : Box ⊆ YBox.image g := by
        intro x hx
        rw [mem_image]
        refine ⟨x - (q : ℤ) • u, ?_, by ext i; simp [g]⟩
        rw [CircleMethod.mem_symmIntBox_iff]
        rw [CircleMethod.mem_intBoxFinset_iff] at hx
        intro i
        have hui := mem_Ico.mp (hu i)
        have hxi := hx i
        have hxi_abs : |(x i : ℝ)| ≤ X := abs_le.mpr
          ⟨(hAB i).1.trans (Int.cast_le.mpr hxi.1), (Int.cast_le.mpr hxi.2).trans (hAB i).2⟩
        have hqu0 : (0 : ℝ) ≤ (q : ℝ) * (u i : ℝ) := by
          have : (0 : ℝ) ≤ (u i : ℝ) := by exact_mod_cast hui.1
          positivity
        have hqu1 : (q : ℝ) * (u i : ℝ) ≤ X := by
          have : (u i : ℝ) ≤ (H₁ : ℝ) := by exact_mod_cast hui.2.le
          nlinarith
        have hsub_cast : (((x - (q : ℤ) • u) i : ℤ) : ℝ) = (x i : ℝ) - (q : ℝ) * (u i : ℝ) := by
          simp only [Pi.sub_apply, Pi.smul_apply]
          rw [zsmul_eq_mul]; push_cast; rfl
        rw [hsub_cast, abs_le]
        rw [abs_le] at hxi_abs
        constructor <;> linarith
      calc
        ∑ y ∈ YBox, f (y + (q : ℤ) • u) = ∑ x ∈ YBox.image g, f x :=
          (sum_image fun y₁ _ y₂ _ h ↦ hginj h).symm
        _ = ∑ x ∈ Box, f x := by
          refine (sum_subset hsub ?_).symm
          intro x _ hxnot; simp [f, hxnot]
        _ = ∑ x ∈ Box, UnitAddCircle.stdExp (φ x) :=
          sum_congr rfl fun x hx ↦ by simp [f, hx]
    rw [sum_comm, sum_congr rfl hinner, sum_const, hU_card, nsmul_eq_mul]
    push_cast; rfl
  have hnorm_avg : ((H₁ : ℝ) ^ n) ^ 2 * ‖∑ x ∈ Box, UnitAddCircle.stdExp (φ x)‖ ^ 2 ≤
      (#YBox : ℝ) * ∑ y ∈ YBox, ‖∑ u ∈ UBox, f (y + (q : ℤ) • u)‖ ^ 2 := by
    have hlhs : (H₁ : ℝ) ^ n * ‖∑ x ∈ Box, UnitAddCircle.stdExp (φ x)‖ =
        ‖∑ y ∈ YBox, ∑ u ∈ UBox, f (y + (q : ℤ) • u)‖ := by
      rw [← hS_avg, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have htri : ‖∑ y ∈ YBox, ∑ u ∈ UBox, f (y + (q : ℤ) • u)‖ ≤
        ∑ y ∈ YBox, ‖∑ u ∈ UBox, f (y + (q : ℤ) • u)‖ := norm_sum_le _ _
    have hcs := sq_sum_le_card_mul_sum_sq (s := YBox)
      (f := fun y ↦ ‖∑ u ∈ UBox, f (y + (q : ℤ) • u)‖)
    have hsq : ((H₁ : ℝ) ^ n) ^ 2 * ‖∑ x ∈ Box, UnitAddCircle.stdExp (φ x)‖ ^ 2 ≤
        (∑ y ∈ YBox, ‖∑ u ∈ UBox, f (y + (q : ℤ) • u)‖) ^ 2 := by
      rw [← mul_pow, hlhs]
      exact pow_le_pow_left₀ (norm_nonneg _) htri 2
    exact hsq.trans (by simpa [nsmul_eq_mul] using hcs)
  have hexpand : ∑ y ∈ YBox, ‖∑ u ∈ UBox, f (y + (q : ℤ) • u)‖ ^ 2 ≤
      (H₁ : ℝ) ^ n * ∑ h₁ ∈ B₁Box,
        ‖∑ x ∈ CircleMethod.intBoxFinset n (shiftedBox A B ((q : ℤ) • h₁)).1
            (shiftedBox A B ((q : ℤ) • h₁)).2,
          UnitAddCircle.stdExp (fwdDiff ((q : ℤ) • h₁) φ x)‖ := by
    have hC : ((∑ y ∈ YBox, ‖∑ u ∈ UBox, f (y + (q : ℤ) • u)‖ ^ 2 : ℝ) : ℂ) =
        ∑ u₁ ∈ UBox, ∑ u₂ ∈ UBox,
          ∑ x ∈ CircleMethod.intBoxFinset n (shiftedBox A B ((q : ℤ) • (u₁ - u₂))).1
              (shiftedBox A B ((q : ℤ) • (u₁ - u₂))).2,
            UnitAddCircle.stdExp (fwdDiff ((q : ℤ) • (u₁ - u₂)) φ x) := by
      rw [Complex.ofReal_sum]
      simp_rw [norm_sum_sq_eq_double_sum]
      rw [sum_comm]
      refine sum_congr rfl fun u₁ hu₁ ↦ ?_
      rw [sum_comm]
      refine sum_congr rfl fun u₂ hu₂ ↦ ?_
      rw [Fintype.mem_piFinset] at hu₁ hu₂
      let g : (Fin n → ℤ) → (Fin n → ℤ) := fun y ↦ y + (q : ℤ) • u₂
      have hginj : Function.Injective g := fun y₁ y₂ h ↦ by
        ext i; have := congrFun h i; dsimp [g] at this; omega
      let Sbox := CircleMethod.intBoxFinset n (shiftedBox A B ((q : ℤ) • (u₁ - u₂))).1
        (shiftedBox A B ((q : ℤ) • (u₁ - u₂))).2
      have hsub : Sbox ⊆ YBox.image g := by
        intro x hx
        rw [mem_shiftedBox_iff] at hx
        rw [mem_image]
        refine ⟨x - (q : ℤ) • u₂, ?_, by ext i; simp [g]⟩
        rw [CircleMethod.mem_symmIntBox_iff]
        have hx1 := CircleMethod.mem_intBoxFinset_iff.mp hx.1
        intro i
        have hui := mem_Ico.mp (hu₂ i)
        have hxi_abs : |(x i : ℝ)| ≤ X := abs_le.mpr
          ⟨(hAB i).1.trans (Int.cast_le.mpr (hx1 i).1),
            (Int.cast_le.mpr (hx1 i).2).trans (hAB i).2⟩
        have hqu0 : (0 : ℝ) ≤ (q : ℝ) * (u₂ i : ℝ) := by
          have : (0 : ℝ) ≤ (u₂ i : ℝ) := by exact_mod_cast hui.1
          positivity
        have hqu1 : (q : ℝ) * (u₂ i : ℝ) ≤ X := by
          have : (u₂ i : ℝ) ≤ (H₁ : ℝ) := by exact_mod_cast hui.2.le
          nlinarith
        have hsub_cast : (((x - (q : ℤ) • u₂) i : ℤ) : ℝ) =
            (x i : ℝ) - (q : ℝ) * (u₂ i : ℝ) := by
          simp only [Pi.sub_apply, Pi.smul_apply]
          rw [zsmul_eq_mul]; push_cast; rfl
        rw [hsub_cast, abs_le]
        rw [abs_le] at hxi_abs
        constructor <;> linarith
      have hrew : ∀ y : Fin n → ℤ, y + (q : ℤ) • u₁ = g y + (q : ℤ) • (u₁ - u₂) := fun y ↦ by
        ext i
        change y i + (q : ℤ) * u₁ i = (y i + (q : ℤ) * u₂ i) + (q : ℤ) * (u₁ i - u₂ i)
        ring
      have hstep : ∑ y ∈ YBox, f (y + (q : ℤ) • u₁) * star (f (y + (q : ℤ) • u₂)) =
          ∑ x ∈ YBox.image g, f (x + (q : ℤ) • (u₁ - u₂)) * star (f x) := by
        rw [sum_image fun y₁ _ y₂ _ h ↦ hginj h]
        refine sum_congr rfl fun y _ ↦ by rw [hrew y]
      rw [hstep, ← sum_subset hsub]
      · refine sum_congr rfl fun x hx ↦ ?_
        have hx' : x ∈ Box ∧ x + (q : ℤ) • (u₁ - u₂) ∈ Box := mem_shiftedBox_iff.mp hx
        have hf1 : f (x + (q : ℤ) • (u₁ - u₂)) =
            UnitAddCircle.stdExp (φ (x + (q : ℤ) • (u₁ - u₂))) := by
          simp only [f, hx'.2, ↓reduceIte]
        have hf2 : f x = UnitAddCircle.stdExp (φ x) := by simp only [f, hx'.1, ↓reduceIte]
        rw [hf1, hf2]
        have hstar : star (UnitAddCircle.stdExp (φ x)) = UnitAddCircle.stdExp (-φ x) := by
          induction (φ x) using QuotientAddGroup.induction_on with | H r =>
          rw [← QuotientAddGroup.mk_neg, UnitAddCircle.stdExp_coe, UnitAddCircle.stdExp_coe,
            CircleMethod.star_stdExp]
        rw [hstar, ← UnitAddCircle.stdExp_add, fwdDiff_def, ← sub_eq_add_neg]
      · intro x _ hxnot
        have hnot' : ¬ (x ∈ Box ∧ x + (q : ℤ) • (u₁ - u₂) ∈ Box) :=
          fun h ↦ hxnot (mem_shiftedBox_iff.mpr h)
        by_cases hx1 : x ∈ Box
        · have hx2 : x + (q : ℤ) • (u₁ - u₂) ∉ Box := fun h ↦ hnot' ⟨hx1, h⟩
          have hf1 : f (x + (q : ℤ) • (u₁ - u₂)) = 0 := by simp only [f, hx2, ↓reduceIte]
          rw [hf1, zero_mul]
        · have hf2 : f x = 0 := by simp only [f, hx1, ↓reduceIte]
          rw [hf2, star_zero, mul_zero]
    have hnorm_le : ∑ y ∈ YBox, ‖∑ u ∈ UBox, f (y + (q : ℤ) • u)‖ ^ 2 ≤
        ∑ u₁ ∈ UBox, ∑ u₂ ∈ UBox,
          ‖∑ x ∈ CircleMethod.intBoxFinset n (shiftedBox A B ((q : ℤ) • (u₁ - u₂))).1
              (shiftedBox A B ((q : ℤ) • (u₁ - u₂))).2,
            UnitAddCircle.stdExp (fwdDiff ((q : ℤ) • (u₁ - u₂)) φ x)‖ := by
      have hnn : 0 ≤ ∑ y ∈ YBox, ‖∑ u ∈ UBox, f (y + (q : ℤ) • u)‖ ^ 2 :=
        sum_nonneg fun _ _ ↦ sq_nonneg _
      rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, hC]
      refine (norm_sum_le _ _).trans ?_
      exact sum_le_sum fun u₁ _ ↦ norm_sum_le _ _
    refine hnorm_le.trans ?_
    let Sterm : (Fin n → ℤ) → ℝ := fun h₁ ↦
      ‖∑ x ∈ CircleMethod.intBoxFinset n (shiftedBox A B ((q : ℤ) • h₁)).1
          (shiftedBox A B ((q : ℤ) • h₁)).2,
        UnitAddCircle.stdExp (fwdDiff ((q : ℤ) • h₁) φ x)‖
    have hdiff_mem : ∀ u₁ ∈ UBox, ∀ u₂ ∈ UBox, u₁ - u₂ ∈ B₁Box :=
      fun u₁ hu₁ u₂ hu₂ ↦ by
        rw [Fintype.mem_piFinset] at hu₁ hu₂ ⊢
        intro i
        have h1 := mem_Ico.mp (hu₁ i)
        have h2 := mem_Ico.mp (hu₂ i)
        rw [mem_Ioo, Pi.sub_apply]
        omega
    have hfiber : ∀ u₂ ∈ UBox, ∑ u₁ ∈ UBox, Sterm (u₁ - u₂) ≤ ∑ h₁ ∈ B₁Box, Sterm h₁ :=
      fun u₂ hu₂ ↦ by
        have hinj : Function.Injective (fun u₁ : Fin n → ℤ ↦ u₁ - u₂) := fun a b h ↦ by
          ext i; have := congrFun h i; simp only [Pi.sub_apply] at this; omega
        rw [← sum_image (f := Sterm) (g := fun u₁ ↦ u₁ - u₂) (fun a _ b _ h ↦ hinj h)]
        refine sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ norm_nonneg _)
        intro h₁ hh₁
        rcases mem_image.mp hh₁ with ⟨u₁, hu₁, rfl⟩
        exact hdiff_mem u₁ hu₁ u₂ hu₂
    rw [sum_comm]
    calc
      ∑ u₂ ∈ UBox, ∑ u₁ ∈ UBox, Sterm (u₁ - u₂) ≤ ∑ _u₂ ∈ UBox, ∑ h₁ ∈ B₁Box, Sterm h₁ :=
        sum_le_sum hfiber
      _ = (H₁ : ℝ) ^ n * ∑ h₁ ∈ B₁Box, Sterm h₁ := by
        rw [sum_const, hU_card, nsmul_eq_mul, Nat.cast_pow]
  have hH₁_pos : 0 < (H₁ : ℝ) ^ n := by positivity
  have hcomb : ((H₁ : ℝ) ^ n) ^ 2 * ‖∑ x ∈ Box, UnitAddCircle.stdExp (φ x)‖ ^ 2 ≤
      (5 * X) ^ n * (H₁ : ℝ) ^ n * ∑ h₁ ∈ B₁Box,
        ‖∑ x ∈ CircleMethod.intBoxFinset n (shiftedBox A B ((q : ℤ) • h₁)).1
            (shiftedBox A B ((q : ℤ) • h₁)).2,
          UnitAddCircle.stdExp (fwdDiff ((q : ℤ) • h₁) φ x)‖ := by
    refine hnorm_avg.trans ?_
    calc
      (#YBox : ℝ) * ∑ y ∈ YBox, ‖∑ u ∈ UBox, f (y + (q : ℤ) • u)‖ ^ 2 ≤
          (5 * X) ^ n * ((H₁ : ℝ) ^ n * ∑ h₁ ∈ B₁Box,
            ‖∑ x ∈ CircleMethod.intBoxFinset n (shiftedBox A B ((q : ℤ) • h₁)).1
                (shiftedBox A B ((q : ℤ) • h₁)).2,
              UnitAddCircle.stdExp (fwdDiff ((q : ℤ) • h₁) φ x)‖) :=
        mul_le_mul hY_card hexpand (sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
      _ = (5 * X) ^ n * (H₁ : ℝ) ^ n * ∑ h₁ ∈ B₁Box,
            ‖∑ x ∈ CircleMethod.intBoxFinset n (shiftedBox A B ((q : ℤ) • h₁)).1
                (shiftedBox A B ((q : ℤ) • h₁)).2,
              UnitAddCircle.stdExp (fwdDiff ((q : ℤ) • h₁) φ x)‖ := by ring
  have hdiv := div_le_div_of_nonneg_right hcomb (sq_nonneg ((H₁ : ℝ) ^ n))
  rw [mul_div_cancel_left₀ _ (pow_ne_zero 2 hH₁_pos.ne')] at hdiv
  refine hdiv.trans_eq ?_
  dsimp only [B₁Box]
  field_simp [hH₁_pos.ne']

private lemma norm_sum_intBox_sq_le_weyl {n : ℕ} {A B : Fin n → ℤ} {X : ℝ} (hX : 0 ≤ X)
    (hAB : ∀ i, -X ≤ (A i : ℝ) ∧ (B i : ℝ) ≤ X) (φ : (Fin n → ℤ) → UnitAddCircle) :
    let H₂ : ℕ := 2 * ⌊X⌋₊ + 1
    ‖∑ x ∈ CircleMethod.intBoxFinset n A B, UnitAddCircle.stdExp (φ x)‖ ^ 2 ≤
      ∑ h ∈ Fintype.piFinset (fun _ : Fin n ↦ Ioo (-(H₂ : ℤ)) (H₂ : ℤ)),
        ‖∑ x ∈ CircleMethod.intBoxFinset n (shiftedBox A B h).1 (shiftedBox A B h).2,
          UnitAddCircle.stdExp (fwdDiff h φ x)‖ := by
  intro H₂
  let Box := CircleMethod.intBoxFinset n A B
  let B₂Box : Finset (Fin n → ℤ) :=
    Fintype.piFinset fun _ : Fin n ↦ Ioo (-(H₂ : ℤ)) (H₂ : ℤ)
  have hC : ((‖∑ x ∈ Box, UnitAddCircle.stdExp (φ x)‖ ^ 2 : ℝ) : ℂ) =
      ∑ h ∈ B₂Box,
        ∑ x ∈ CircleMethod.intBoxFinset n (shiftedBox A B h).1 (shiftedBox A B h).2,
          UnitAddCircle.stdExp (fwdDiff h φ x) := by
    rw [norm_sum_sq_eq_double_sum]
    have hdiff : ∀ x ∈ Box, ∀ y ∈ Box, x - y ∈ B₂Box := fun x hx y hy ↦ by
      rw [CircleMethod.mem_intBoxFinset_iff] at hx hy
      rw [Fintype.mem_piFinset]
      intro i
      rw [mem_Ioo, Pi.sub_apply]
      have hfl : (⌊X⌋₊ : ℤ) = ⌊X⌋ := Int.natCast_floor_eq_floor hX
      have hxi_lo : -(⌊X⌋ : ℤ) ≤ x i := by
        rw [neg_le, Int.le_floor, Int.cast_neg, neg_le]
        exact (hAB i).1.trans (Int.cast_le.mpr (hx i).1)
      have hxi_hi : x i ≤ ⌊X⌋ :=
        Int.le_floor.mpr ((Int.cast_le.mpr (hx i).2).trans (hAB i).2)
      have hyi_lo : -(⌊X⌋ : ℤ) ≤ y i := by
        rw [neg_le, Int.le_floor, Int.cast_neg, neg_le]
        exact (hAB i).1.trans (Int.cast_le.mpr (hy i).1)
      have hyi_hi : y i ≤ ⌊X⌋ :=
        Int.le_floor.mpr ((Int.cast_le.mpr (hy i).2).trans (hAB i).2)
      dsimp [H₂]; omega
    rw [sum_comm]
    have hrew : ∀ y ∈ Box,
        ∑ x ∈ Box, UnitAddCircle.stdExp (φ x) * star (UnitAddCircle.stdExp (φ y)) =
        ∑ h ∈ B₂Box, if y ∈ CircleMethod.intBoxFinset n (shiftedBox A B h).1 (shiftedBox A B h).2
          then UnitAddCircle.stdExp (fwdDiff h φ y) else 0 := fun y hy ↦ by
      have hinj : Function.Injective (fun x : Fin n → ℤ ↦ x - y) := fun a b h ↦ by
        ext i; have := congrFun h i; simp only [Pi.sub_apply] at this; omega
      have hsub : Box.image (fun x ↦ x - y) ⊆ B₂Box := fun h hh ↦ by
        rcases mem_image.mp hh with ⟨x, hx, rfl⟩
        exact hdiff x hx y hy
      rw [← sum_subset hsub]
      · rw [sum_image fun a _ b _ h ↦ hinj h]
        refine sum_congr rfl fun x hx ↦ ?_
        have hmem : y ∈ CircleMethod.intBoxFinset n (shiftedBox A B (x - y)).1
            (shiftedBox A B (x - y)).2 := by
          rw [mem_shiftedBox_iff]
          exact ⟨hy, by rwa [add_sub_cancel]⟩
        simp only [hmem, ↓reduceIte]
        have hstar : star (UnitAddCircle.stdExp (φ y)) = UnitAddCircle.stdExp (-φ y) := by
          induction (φ y) using QuotientAddGroup.induction_on with | H r =>
          rw [← QuotientAddGroup.mk_neg, UnitAddCircle.stdExp_coe, UnitAddCircle.stdExp_coe,
            CircleMethod.star_stdExp]
        rw [hstar, ← UnitAddCircle.stdExp_add, fwdDiff_def, add_sub_cancel, sub_eq_add_neg]
      · intro h _ hnot
        have hmem : y ∉ CircleMethod.intBoxFinset n (shiftedBox A B h).1 (shiftedBox A B h).2 := by
          intro hm
          rw [mem_shiftedBox_iff] at hm
          exact hnot (mem_image.mpr ⟨y + h, hm.2, by ext i; simp⟩)
        simp [hmem]
    rw [sum_congr rfl hrew, sum_comm]
    refine sum_congr rfl fun h _ ↦ ?_
    rw [← sum_filter]
    refine sum_congr ?_ fun _ _ ↦ rfl
    ext y
    simp only [mem_filter, mem_shiftedBox_iff, and_iff_right_iff_imp]
    exact fun hm ↦ hm.1
  have hnn : 0 ≤ ‖∑ x ∈ Box, UnitAddCircle.stdExp (φ x)‖ ^ 2 := sq_nonneg _
  rw [← Real.norm_of_nonneg hnn, ← Complex.norm_real, hC]
  exact norm_sum_le _ _

private lemma card_weylDiffBox_le {n : ℕ} {X : ℝ} (hX : 1 ≤ X) {H₁ : ℕ} (hH₁ : 1 ≤ H₁) (r : ℕ) :
    let H₂ : ℕ := 2 * ⌊X⌋₊ + 1
    (#(weylDiffBox (n := n) H₁ H₂ r) : ℝ) ≤ (2 * (H₁ : ℝ)) ^ n * ((6 * X) ^ n) ^ r := by
  intro H₂
  rw [weylDiffBox, Fintype.card_piFinset, Nat.cast_prod]
  have hB₁ : (#(Fintype.piFinset fun _ : Fin n ↦ Ioo (-(H₁ : ℤ)) (H₁ : ℤ)) : ℝ) ≤
      (2 * (H₁ : ℝ)) ^ n := by
    rw [Fintype.card_piFinset_const, Int.card_Ioo, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n
    have hle : ((H₁ : ℤ) - -(H₁ : ℤ) - 1).toNat ≤ 2 * H₁ := by omega
    have hleR : (((H₁ : ℤ) - -(H₁ : ℤ) - 1).toNat : ℝ) ≤ (2 * H₁ : ℕ) :=
      Nat.cast_le.mpr hle
    simpa [Nat.cast_mul] using hleR
  have hB₂ : (#(Fintype.piFinset fun _ : Fin n ↦ Ioo (-(H₂ : ℤ)) (H₂ : ℤ)) : ℝ) ≤
      (6 * X) ^ n := by
    rw [Fintype.card_piFinset_const, Int.card_Ioo, Nat.cast_pow]
    refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ n
    have hle : ((H₂ : ℤ) - -(H₂ : ℤ) - 1).toNat ≤ 2 * H₂ := by omega
    have hleR : (((H₂ : ℤ) - -(H₂ : ℤ) - 1).toNat : ℝ) ≤ 2 * (H₂ : ℝ) := by
      have : (((H₂ : ℤ) - -(H₂ : ℤ) - 1).toNat : ℝ) ≤ (2 * H₂ : ℕ) := Nat.cast_le.mpr hle
      simpa [Nat.cast_mul] using this
    have hH₂ : (H₂ : ℝ) ≤ 3 * X := by
      have hfl : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
      dsimp [H₂]; push_cast; linarith
    linarith
  have hfac : ∀ i : Fin (r + 1),
      (#(Fintype.piFinset fun _ : Fin n ↦
          if i.val = 0 then Ioo (-(H₁ : ℤ)) (H₁ : ℤ) else Ioo (-(H₂ : ℤ)) (H₂ : ℤ)) : ℝ) ≤
        if i.val = 0 then (2 * (H₁ : ℝ)) ^ n else (6 * X) ^ n := fun i ↦ by
    by_cases hi : i.val = 0
    · simp only [hi, ↓reduceIte]; exact hB₁
    · simp only [hi, ↓reduceIte]; exact hB₂
  refine (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _) (fun i _ ↦ hfac i)).trans_eq ?_
  rw [Fin.prod_univ_succ]
  simp only [Fin.val_zero, ↓reduceIte, Fin.val_succ, Nat.succ_ne_zero, prod_const, card_univ,
    Fintype.card_fin]

/-- Iterated asymmetric Weyl differencing with an explicit uniform constant depending only on
`n` and `r`. -/
theorem norm_sum_intBox_pow_weyl_iter {n : ℕ} (r : ℕ) :
    ∃ C > 0, ∀ {A B : Fin n → ℤ} {X : ℝ}, 1 ≤ X →
      (∀ i, -X ≤ (A i : ℝ) ∧ (B i : ℝ) ≤ X) →
      ∀ {q H₁ : ℕ}, 1 ≤ H₁ → (q : ℝ) * (H₁ : ℝ) ≤ X →
      ∀ (φ : (Fin n → ℤ) → UnitAddCircle),
        ‖∑ x ∈ CircleMethod.intBoxFinset n A B, UnitAddCircle.stdExp (φ x)‖ ^ (2 ^ (r + 1)) ≤
          C * X ^ (n * (2 ^ (r + 1) - (r + 1))) * ((H₁ : ℝ) ^ n)⁻¹ *
            ∑ h ∈ weylDiffBox (n := n) H₁ (2 * ⌊X⌋₊ + 1) r,
              ‖∑ x ∈ CircleMethod.intBoxFinset n
                  (iterBox A B (weylScaledList q h)).1 (iterBox A B (weylScaledList q h)).2,
                UnitAddCircle.stdExp (fwdDiffList (weylScaledList q h) φ x)‖ := by
  induction r with
  | zero =>
    refine ⟨(5 : ℝ) ^ n, by positivity, fun {A B X} hX hAB {q H₁} hH₁ hqH₁ φ ↦ ?_⟩
    have hbase := norm_sum_intBox_sq_le_vdc_shift hX hAB hH₁ hqH₁ φ
    have hpow : (2 : ℕ) ^ (0 + 1) = 2 := rfl
    have hexp : n * (2 ^ (0 + 1) - (0 + 1)) = n := by omega
    rw [hexp, hpow]
    let e : (Fin n → ℤ) ≃ (Fin 1 → Fin n → ℤ) :=
      { toFun := fun v _ ↦ v
        invFun := fun h ↦ h 0
        left_inv := fun _ ↦ rfl
        right_inv := fun h ↦ by ext i a; rw [Fin.eq_zero i] }
    have he_app : ∀ v, e v = fun _ ↦ v := fun _ ↦ rfl
    have hbox : weylDiffBox (n := n) H₁ (2 * ⌊X⌋₊ + 1) 0 =
        (Fintype.piFinset (fun _ : Fin n ↦ Ioo (-(H₁ : ℤ)) (H₁ : ℤ))).map e.toEmbedding := by
      ext h
      simp only [weylDiffBox, Fintype.mem_piFinset, mem_map, Equiv.toEmbedding_apply, he_app]
      constructor
      · intro hh
        refine ⟨h 0, fun a ↦ by simpa using hh 0 a, by ext i a; rw [Fin.eq_zero i]⟩
      · rintro ⟨v, hv, rfl⟩ i a
        rw [Fin.eq_zero i]; simpa using hv a
    rw [hbox, sum_map]
    refine hbase.trans_eq ?_
    rw [mul_pow]
    congr 1
    refine sum_congr rfl fun v _ ↦ ?_
    rw [Equiv.toEmbedding_apply, he_app]
    simp only [weylScaledList, iterBox, fwdDiffList_cons, fwdDiffList_nil]
  | succ r ih =>
    obtain ⟨C, hC, hih⟩ := ih
    let C' : ℝ := C ^ 2 * (2 : ℝ) ^ n * ((6 : ℝ) ^ n) ^ r
    refine ⟨C', by positivity, fun {A B X} hX hAB {q H₁} hH₁ hqH₁ φ ↦ ?_⟩
    let H₂ : ℕ := 2 * ⌊X⌋₊ + 1
    have hsq := pow_le_pow_left₀ (by positivity) (hih hX hAB hH₁ hqH₁ φ) 2
    rw [← pow_mul, show 2 ^ (r + 1) * 2 = 2 ^ (r + 2) by ring] at hsq
    let Sbox := weylDiffBox (n := n) H₁ H₂ r
    have hcs := sq_sum_le_card_mul_sum_sq (s := Sbox) (f := fun h ↦
      ‖∑ x ∈ CircleMethod.intBoxFinset n
          (iterBox A B (weylScaledList q h)).1 (iterBox A B (weylScaledList q h)).2,
        UnitAddCircle.stdExp (fwdDiffList (weylScaledList q h) φ x)‖)
    have hweyl : ∀ h ∈ Sbox,
        ‖∑ x ∈ CircleMethod.intBoxFinset n
            (iterBox A B (weylScaledList q h)).1 (iterBox A B (weylScaledList q h)).2,
          UnitAddCircle.stdExp (fwdDiffList (weylScaledList q h) φ x)‖ ^ 2 ≤
        ∑ h' ∈ Fintype.piFinset (fun _ : Fin n ↦ Ioo (-(H₂ : ℤ)) (H₂ : ℤ)),
          ‖∑ x ∈ CircleMethod.intBoxFinset n
              (shiftedBox (iterBox A B (weylScaledList q h)).1
                (iterBox A B (weylScaledList q h)).2 h').1
              (shiftedBox (iterBox A B (weylScaledList q h)).1
                (iterBox A B (weylScaledList q h)).2 h').2,
            UnitAddCircle.stdExp (fwdDiff h' (fwdDiffList (weylScaledList q h) φ) x)‖ :=
      fun h _ ↦ norm_sum_intBox_sq_le_weyl (by linarith) (iterBox_bounds hAB _) _
    have hsum_eq : (∑ h ∈ Sbox,
          ∑ h' ∈ Fintype.piFinset (fun _ : Fin n ↦ Ioo (-(H₂ : ℤ)) (H₂ : ℤ)),
            ‖∑ x ∈ CircleMethod.intBoxFinset n
                (shiftedBox (iterBox A B (weylScaledList q h)).1
                  (iterBox A B (weylScaledList q h)).2 h').1
                (shiftedBox (iterBox A B (weylScaledList q h)).1
                  (iterBox A B (weylScaledList q h)).2 h').2,
              UnitAddCircle.stdExp (fwdDiff h' (fwdDiffList (weylScaledList q h) φ) x)‖) =
        ∑ h ∈ weylDiffBox (n := n) H₁ H₂ (r + 1),
          ‖∑ x ∈ CircleMethod.intBoxFinset n
              (iterBox A B (weylScaledList q h)).1 (iterBox A B (weylScaledList q h)).2,
            UnitAddCircle.stdExp (fwdDiffList (weylScaledList q h) φ x)‖ := by
      let e : ((Fin (r + 1) → Fin n → ℤ) × (Fin n → ℤ)) ≃ (Fin (r + 2) → Fin n → ℤ) :=
        { toFun := fun p ↦ Fin.snoc p.1 p.2
          invFun := fun h ↦ (fun i ↦ h (Fin.castSucc i), h (Fin.last (r + 1)))
          left_inv := fun ⟨h, h'⟩ ↦ by ext i a <;> simp
          right_inv := fun h ↦ by
            ext k a
            refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp }
      have he_app : ∀ p, e p = Fin.snoc p.1 p.2 := fun _ ↦ rfl
      have hbox : weylDiffBox (n := n) H₁ H₂ (r + 1) =
          (Sbox ×ˢ Fintype.piFinset (fun _ : Fin n ↦ Ioo (-(H₂ : ℤ)) (H₂ : ℤ))).map
            e.toEmbedding := by
        ext h
        simp only [weylDiffBox, Sbox, Fintype.mem_piFinset, mem_map, mem_product,
          Equiv.toEmbedding_apply, he_app]
        constructor
        · intro hh
          refine ⟨(fun i ↦ h (Fin.castSucc i), h (Fin.last (r + 1))),
            ⟨fun i a ↦ hh (Fin.castSucc i) a, fun a ↦ by simpa using hh (Fin.last (r + 1)) a⟩,
            e.right_inv h⟩
        · rintro ⟨⟨h₁, h'⟩, ⟨hh₁, hh'⟩, rfl⟩ k a
          refine Fin.lastCases ?_ (fun i ↦ ?_) k
          · simpa using hh' a
          · simpa using hh₁ i a
      rw [hbox, sum_map, sum_product]
      refine sum_congr rfl fun h _ ↦ sum_congr rfl fun h' _ ↦ ?_
      rw [Equiv.toEmbedding_apply, he_app]
      simp only [weylScaledList, Fin.snoc_last, Fin.snoc_castSucc, iterBox]
      have hperm : (h' :: weylScaledList q h).Perm (weylScaledList q h ++ [h']) :=
        (List.perm_append_singleton h' _).symm
      congr 1
      refine sum_congr rfl fun x _ ↦ ?_
      rw [fwdDiffList_perm hperm, fwdDiffList_append, fwdDiffList_cons, fwdDiffList_nil]
    have hcard_S := card_weylDiffBox_le (n := n) hX hH₁ r
    have hsum_le : (∑ h ∈ Sbox,
          ‖∑ x ∈ CircleMethod.intBoxFinset n
              (iterBox A B (weylScaledList q h)).1 (iterBox A B (weylScaledList q h)).2,
            UnitAddCircle.stdExp (fwdDiffList (weylScaledList q h) φ x)‖) ^ 2 ≤
        (2 * (H₁ : ℝ)) ^ n * ((6 * X) ^ n) ^ r *
          ∑ h ∈ weylDiffBox (n := n) H₁ H₂ (r + 1),
            ‖∑ x ∈ CircleMethod.intBoxFinset n
                (iterBox A B (weylScaledList q h)).1 (iterBox A B (weylScaledList q h)).2,
              UnitAddCircle.stdExp (fwdDiffList (weylScaledList q h) φ x)‖ := by
      refine hcs.trans ?_
      rw [← hsum_eq]
      exact mul_le_mul hcard_S (sum_le_sum hweyl) (sum_nonneg fun _ _ ↦ sq_nonneg _)
        (by positivity)
    have hpow_X : (X ^ (n * (2 ^ (r + 1) - (r + 1)))) ^ 2 * (X ^ n) ^ r =
        X ^ (n * (2 ^ (r + 2) - (r + 2))) := by
      rw [← pow_mul, ← pow_mul, ← pow_add]
      congr 1
      have hge : r + 1 ≤ 2 ^ (r + 1) := by
        have := Nat.lt_two_pow_self (n := r + 1); omega
      have hge2 : r + 2 ≤ 2 ^ (r + 2) := by
        have := Nat.lt_two_pow_self (n := r + 2); omega
      have h2 : (2 : ℤ) ^ (r + 2) = 2 * (2 : ℤ) ^ (r + 1) := by ring
      zify [hge, hge2]; rw [h2]; ring
    have hH₁_pos : 0 < (H₁ : ℝ) ^ n := by positivity
    calc
      ‖∑ x ∈ CircleMethod.intBoxFinset n A B, UnitAddCircle.stdExp (φ x)‖ ^ (2 ^ (r + 2)) ≤
          (C * X ^ (n * (2 ^ (r + 1) - (r + 1))) * ((H₁ : ℝ) ^ n)⁻¹) ^ 2 *
            (∑ h ∈ Sbox,
              ‖∑ x ∈ CircleMethod.intBoxFinset n
                  (iterBox A B (weylScaledList q h)).1 (iterBox A B (weylScaledList q h)).2,
                UnitAddCircle.stdExp (fwdDiffList (weylScaledList q h) φ x)‖) ^ 2 := by
        simpa only [mul_pow] using hsq
      _ ≤ (C * X ^ (n * (2 ^ (r + 1) - (r + 1))) * ((H₁ : ℝ) ^ n)⁻¹) ^ 2 *
            ((2 * (H₁ : ℝ)) ^ n * ((6 * X) ^ n) ^ r *
              ∑ h ∈ weylDiffBox (n := n) H₁ H₂ (r + 1),
                ‖∑ x ∈ CircleMethod.intBoxFinset n
                    (iterBox A B (weylScaledList q h)).1 (iterBox A B (weylScaledList q h)).2,
                  UnitAddCircle.stdExp (fwdDiffList (weylScaledList q h) φ x)‖) :=
        mul_le_mul_of_nonneg_left hsum_le (sq_nonneg _)
      _ = C' * X ^ (n * (2 ^ (r + 2) - (r + 2))) * ((H₁ : ℝ) ^ n)⁻¹ *
            ∑ h ∈ weylDiffBox (n := n) H₁ H₂ (r + 1),
              ‖∑ x ∈ CircleMethod.intBoxFinset n
                  (iterBox A B (weylScaledList q h)).1 (iterBox A B (weylScaledList q h)).2,
                UnitAddCircle.stdExp (fwdDiffList (weylScaledList q h) φ x)‖ := by
        dsimp [C']
        rw [← hpow_X]
        simp only [mul_pow, inv_pow]
        field_simp [hH₁_pos.ne']

private lemma dvd_eval_add_zsmul {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℕ)
    (y v : Fin n → ℤ) :
    (q : ℤ) ∣ MvPolynomial.eval (y + (q : ℤ) • v) F - MvPolynomial.eval y F := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd, Int.cast_sub, sub_eq_zero]
  have hev : ∀ z : Fin n → ℤ, ((MvPolynomial.eval z F : ℤ) : ZMod q) =
      MvPolynomial.eval₂ (Int.castRingHom (ZMod q)) (fun i ↦ (z i : ZMod q)) F := fun z ↦ by
    change (Int.castRingHom (ZMod q)) (MvPolynomial.eval₂ (RingHom.id ℤ) z F) = _
    rw [MvPolynomial.hom_eval₂]
    rfl
  rw [hev, hev]
  congr 1
  funext i
  simp

private lemma dvd_fwdDiffList_zsmul {n : ℕ} (F : MvPolynomial (Fin n) ℤ) (q : ℕ)
    (v : Fin n → ℤ) (vs : List (Fin n → ℤ)) (x : Fin n → ℤ) :
    (q : ℤ) ∣ fwdDiffList ((q : ℤ) • v :: vs) (fun y ↦ MvPolynomial.eval y F) x := by
  induction vs generalizing x with
  | nil =>
    simp only [fwdDiffList_cons, fwdDiffList_nil, fwdDiff_def]
    exact dvd_eval_add_zsmul F q x v
  | cons w ws ih =>
    have hperm : ((q : ℤ) • v :: w :: ws).Perm (((q : ℤ) • v :: ws) ++ [w]) :=
      (List.Perm.cons _ (List.perm_append_singleton w ws).symm)
    rw [fwdDiffList_perm hperm, fwdDiffList_append, fwdDiffList_cons, fwdDiffList_nil,
      fwdDiff_def]
    exact dvd_sub (ih (x + w)) (ih x)

/-- Phase-removal and linear exponential sum bound for each differenced inner sum. -/
theorem norm_innerSum_le_prod_expSumCap {n k d : ℕ} (hn : 1 ≤ n) (hd : 2 ≤ d) (_hdk : d < k)
    {F G : MvPolynomial (Fin n) ℤ} (hF : F.IsHomogeneous k) (hG : G.IsHomogeneous d) :
    ∃ C > 0, ∀ {X θ : ℝ}, 1 ≤ X → 0 < θ → θ ≤ 1 →
      ∀ {A' B' : Fin n → ℤ}, (∀ i, -X ≤ (A' i : ℝ) ∧ (B' i : ℝ) ≤ X) →
      ∀ {a : ℤ} {q : ℕ}, 1 ≤ q → (q : ℝ) ≤ X ^ θ →
      ∀ (α : UnitAddCircle × UnitAddCircle) (γ : ℝ), (γ : UnitAddCircle) = α.2 →
        ‖α.1 - (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle)‖ ≤ (q : ℝ)⁻¹ * X ^ (-(k : ℝ) + θ) →
      ∀ (h : Fin (d - 1) → Fin n → ℤ),
        (∀ i b, |(h i b : ℝ)| ≤ if i.val = 0 then X ^ (1 - θ) else 3 * X) →
        ‖∑ x ∈ CircleMethod.intBoxFinset n A' B',
          UnitAddCircle.stdExp (fwdDiffList (List.ofFn (scaledTuple q h))
            (fun y ↦ MvPolynomial.eval y F • α.1 + MvPolynomial.eval y G • α.2) x)‖ ≤
          C * ∏ j : Fin n, Real.expSumCap (3 * X)
            ((q : ℝ) *
              (fwdDiffList (List.ofFn h ++ [Pi.single j 1])
                (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ) := by
  have hbound_s : ∀ s : ℕ, ∃ C_s > 0, ∀ (vs : List (Fin n → ℤ)) (B : (Fin n → ℤ) → ℝ)
      (R : ℝ) (x : Fin n → ℤ), vs.length = (d - 1) + s → 0 ≤ R →
      (∀ v ∈ vs, 0 ≤ B v ∧ B v ≤ R ∧ ∀ j, |(v j : ℝ)| ≤ B v) →
      (∀ j, |(x j : ℝ)| ≤ R) →
      |((fwdDiffList vs (fun y ↦ MvPolynomial.eval y F) x : ℤ) : ℝ)| ≤
        C_s * (vs.map B).prod * R ^ (k - ((d - 1) + s)) := fun s ↦ by
    by_cases hle : (d - 1) + s ≤ k
    · exact exists_fwdDiffList_eval_bound hF ((d - 1) + s) hle
    · refine ⟨1, one_pos, fun vs B R x hlen hR hB _ ↦ ?_⟩
      rw [fwdDiffList_eval_eq_zero_of_gt hF vs (by omega) x, Int.cast_zero, abs_zero]
      have hprod : 0 ≤ (vs.map B).prod :=
        List.prod_nonneg fun r hr ↦ by
          rcases List.mem_map.mp hr with ⟨v, hv, rfl⟩; exact (hB v hv).1
      positivity
  choose C_F hC_F_pos hC_F using hbound_s
  let C_Fmax : ℝ := ∑ s ∈ range (n + 1), C_F s
  have hC_Fmax_pos : 0 < C_Fmax := by
    have h0 : 0 ∈ range (n + 1) := mem_range.mpr (by omega)
    exact (hC_F_pos 0).trans_le (single_le_sum (fun s _ ↦ (hC_F_pos s).le) h0)
  let A_F : ℝ := C_Fmax * (3 : ℝ) ^ k
  have hA_F_nonneg : 0 ≤ A_F := by positivity
  let C_abel : ℝ := (3 : ℝ) ^ n * (expDiffConst n (max 1 A_F) * max 1 A_F)
  refine ⟨C_abel, by
    have h1 : 1 ≤ expDiffConst n (max 1 A_F) := one_le_expDiffConst n (le_max_left _ _)
    have h2 : 1 ≤ max 1 A_F := le_max_left _ _
    positivity, ?_⟩
  intro X θ hX _hθ0 _hθ1 A' B' hAB' a q hq hqX α γ hγ hα1 h hh
  by_cases hnonempty : ∀ i : Fin n, A' i ≤ B' i
  · obtain ⟨β₁, hβ₁_eq, hβ₁_abs⟩ :=
      exists_real_lift_unitAddCircle (α.1 - (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle))
    have hβ₁_le : |β₁| ≤ (q : ℝ)⁻¹ * X ^ (-(k : ℝ) + θ) := hβ₁_abs ▸ hα1
    have hα1_eq : α.1 = (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) + (β₁ : UnitAddCircle) := by
      rw [hβ₁_eq]; abel
    have hF_dvd : ∀ x : Fin n → ℤ,
        (q : ℤ) ∣ fwdDiffList (List.ofFn (scaledTuple q h))
          (fun y ↦ MvPolynomial.eval y F) x := by
      intro x
      let i0 : Fin (d - 1) := ⟨0, by omega⟩
      have hmem : (q : ℤ) • h i0 ∈ List.ofFn (scaledTuple q h) := by
        rw [List.mem_ofFn]
        exact ⟨i0, by simp [scaledTuple, i0]⟩
      have hperm : (List.ofFn (scaledTuple q h)).Perm
          ((q : ℤ) • h i0 :: (List.ofFn (scaledTuple q h)).erase ((q : ℤ) • h i0)) :=
        List.perm_cons_erase hmem
      rw [fwdDiffList_perm hperm]
      exact dvd_fwdDiffList_zsmul F q (h i0) _ x
    let ψ : (Fin n → ℤ) → ℝ := fun x ↦
      β₁ * ((fwdDiffList (List.ofFn (scaledTuple q h))
        (fun y ↦ MvPolynomial.eval y F) x : ℤ) : ℝ)
    let c₀ : UnitAddCircle :=
      fwdDiffList (List.ofFn (scaledTuple q h)) (fun y ↦ MvPolynomial.eval y G) 0 • α.2
    let slope : Fin n → ℝ := fun j ↦
      (q : ℝ) *
        (fwdDiffList (List.ofFn h ++ [Pi.single j 1])
          (fun y ↦ MvPolynomial.eval y G) 0 : ℤ) * γ
    have hphi_G : ∀ j : Fin n,
        polyMultilinearForm G
          (Fin.snoc (scaledTuple q h) (Pi.single j 1) ∘
            finCongr (show d = (d - 1) + 1 by omega)) =
        (q : ℤ) * fwdDiffList (List.ofFn h ++ [Pi.single j 1])
          (fun y ↦ MvPolynomial.eval y G) 0 := fun j ↦ by
      let z0 : Fin d := ⟨0, by omega⟩
      have hupd : (Fin.snoc (scaledTuple q h) (Pi.single j 1) ∘
          finCongr (show d = (d - 1) + 1 by omega)) =
          Function.update
            (Fin.snoc h (Pi.single j 1) ∘ finCongr (show d = (d - 1) + 1 by omega))
            z0
            ((q : ℤ) • (Fin.snoc h (Pi.single j 1) ∘
              finCongr (show d = (d - 1) + 1 by omega)) z0) := by
        ext i b
        by_cases hi0 : i = z0
        · subst hi0
          simp only [Function.comp_apply, Function.update_self, zsmul_eq_mul]
          have hfin : (finCongr (show d = (d - 1) + 1 by omega) z0) =
              Fin.castSucc ⟨0, by omega⟩ := by ext; simp [z0]
          rw [hfin, Fin.snoc_castSucc, Fin.snoc_castSucc]
          simp [scaledTuple]
        · rw [Function.update_of_ne hi0]
          simp only [Function.comp_apply]
          have hne0 : i.val ≠ 0 := fun hc ↦ hi0 (Fin.ext hc)
          by_cases hil : i.val < d - 1
          · have hfin : (finCongr (show d = (d - 1) + 1 by omega) i) =
                Fin.castSucc ⟨i.val, hil⟩ := by ext; simp
            rw [hfin, Fin.snoc_castSucc, Fin.snoc_castSucc]
            simp [scaledTuple, hne0]
          · have hfin : (finCongr (show d = (d - 1) + 1 by omega) i) = Fin.last (d - 1) := by
              ext; simp; omega
            rw [hfin, Fin.snoc_last, Fin.snoc_last]
      rw [hupd, polyMultilinearForm_update_smul hG, Function.update_eq_self,
        polyMultilinearForm_def, list_ofFn_snoc_finCongr (by omega : 1 ≤ d)]
      rfl
    have hterm_eq : ∀ x : Fin n → ℤ,
        UnitAddCircle.stdExp (fwdDiffList (List.ofFn (scaledTuple q h))
          (fun y ↦ MvPolynomial.eval y F • α.1 + MvPolynomial.eval y G • α.2) x) =
        UnitAddCircle.stdExp c₀ *
          (CircleMethod.stdExp (ψ x) * ∏ j : Fin n, CircleMethod.stdExp (slope j * (x j : ℝ))) :=
      fun x ↦ by
        rw [fwdDiffList_add]
        let smul1 : ℤ →+ UnitAddCircle :=
          { toFun := fun m ↦ m • α.1
            map_zero' := zero_zsmul α.1
            map_add' := fun m₁ m₂ ↦ add_zsmul α.1 m₁ m₂ }
        let smul2 : ℤ →+ UnitAddCircle :=
          { toFun := fun m ↦ m • α.2
            map_zero' := zero_zsmul α.2
            map_add' := fun m₁ m₂ ↦ add_zsmul α.2 m₁ m₂ }
        have hF_lin : fwdDiffList (List.ofFn (scaledTuple q h))
            (fun y ↦ MvPolynomial.eval y F • α.1) x =
            fwdDiffList (List.ofFn (scaledTuple q h)) (fun y ↦ MvPolynomial.eval y F) x • α.1 :=
          fwdDiffList_map smul1 _ _ _
        have hG_lin : fwdDiffList (List.ofFn (scaledTuple q h))
            (fun y ↦ MvPolynomial.eval y G • α.2) x =
            fwdDiffList (List.ofFn (scaledTuple q h)) (fun y ↦ MvPolynomial.eval y G) x • α.2 :=
          fwdDiffList_map smul2 _ _ _
        rw [hF_lin, hG_lin, hα1_eq, smul_add]
        obtain ⟨m, hm⟩ := hF_dvd x
        have haq0 : fwdDiffList (List.ofFn (scaledTuple q h)) (fun y ↦ MvPolynomial.eval y F) x •
            (((a : ℝ) / (q : ℝ) : ℝ) : UnitAddCircle) = 0 := by
          rw [hm, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
          have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have hrat : (((q : ℤ) * m : ℤ) : ℝ) * ((a : ℝ) / (q : ℝ)) = ((m * a : ℤ) : ℝ) := by
            push_cast; field_simp [hq0]
          rw [hrat]
          exact norm_eq_zero.mp (by
            rw [← Real.distInt_eq_norm_unitAddCircle, Real.distInt_eq_zero_iff]
            exact ⟨m * a, rfl⟩)
        rw [haq0, zero_add]
        have hF_exp : UnitAddCircle.stdExp
            (fwdDiffList (List.ofFn (scaledTuple q h)) (fun y ↦ MvPolynomial.eval y F) x •
              (β₁ : UnitAddCircle)) = CircleMethod.stdExp (ψ x) := by
          rw [← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, UnitAddCircle.stdExp_coe]
          congr 1; dsimp [ψ]; ring
        have hG_exp : UnitAddCircle.stdExp
            (fwdDiffList (List.ofFn (scaledTuple q h)) (fun y ↦ MvPolynomial.eval y G) x • α.2) =
            UnitAddCircle.stdExp c₀ *
              ∏ j : Fin n, CircleMethod.stdExp (slope j * (x j : ℝ)) := by
          rw [fwdDiffList_eval_homog_deg_sub_one (by omega : 1 ≤ d) hG (scaledTuple q h) x,
            add_smul, UnitAddCircle.stdExp_add, mul_comm]
          congr 1
          rw [sum_smul]
          have hsum_exp : ∀ (s : Finset (Fin n)) (u : Fin n → UnitAddCircle),
              UnitAddCircle.stdExp (∑ j ∈ s, u j) = ∏ j ∈ s, UnitAddCircle.stdExp (u j) := by
            intro s u
            induction s using Finset.induction_on with
            | empty => simp
            | @insert j s hj ih =>
              rw [sum_insert hj, prod_insert hj, UnitAddCircle.stdExp_add, ih]
          rw [hsum_exp]
          refine prod_congr rfl fun j _ ↦ ?_
          rw [hphi_G j, ← hγ, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul, UnitAddCircle.stdExp_coe]
          congr 1; dsimp [slope]; push_cast; ring
        rw [UnitAddCircle.stdExp_add, hF_exp, hG_exp]
        ring
    simp_rw [hterm_eq, ← mul_sum, norm_mul, UnitAddCircle.norm_stdExp, one_mul]
    let N_box : ℕ := 2 * ⌊X⌋₊ + 1
    have hP_bound : ∀ j : Fin n, ∀ u ∈ Icc (A' j) (B' j),
        ‖∑ t ∈ Icc (A' j) u, CircleMethod.stdExp (slope j * (t : ℝ))‖ ≤
          Real.expSumCap (3 * X) (slope j) := fun j u hu ↦ by
      have hIcc : Icc (A' j) u = Ico (A' j) (u + 1) := by
        ext t; simp only [mem_Icc, mem_Ico]; omega
      rw [hIcc]
      have hfl : (⌊X⌋₊ : ℤ) = ⌊X⌋ := Int.natCast_floor_eq_floor (by linarith)
      have hA_lo : -(⌊X⌋ : ℤ) ≤ A' j := by
        rw [neg_le, Int.le_floor, Int.cast_neg, neg_le]; exact (hAB' j).1
      have hu_hi : u ≤ ⌊X⌋ :=
        Int.le_floor.mpr ((Int.cast_le.mpr (mem_Icc.mp hu).2).trans (hAB' j).2)
      have hwid : (u + 1) - A' j ≤ (N_box : ℤ) := by dsimp [N_box]; omega
      have hlin := CircleMethod.norm_sum_Ico_stdExp_linear_le_linearExpBound hwid (slope j) 0
      simp only [add_zero] at hlin
      refine hlin.trans ((Real.linearExpBound_le_expSumCap N_box (slope j)).trans ?_)
      refine Real.expSumCap_mono_left ?_ _
      have hfl_le : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le (by linarith)
      dsimp [N_box]; push_cast; linarith
    have habel := norm_sum_intBoxFinset_mul_prod_le hnonempty
      (fun x ↦ CircleMethod.stdExp (ψ x))
      (fun j t ↦ CircleMethod.stdExp (slope j * (t : ℝ)))
      (fun j ↦ Real.expSumCap (3 * X) (slope j))
      (fun j ↦ Real.expSumCap_nonneg (by linarith) _) hP_bound
    refine habel.trans ?_
    rw [mul_comm C_abel]
    refine mul_le_mul_of_nonneg_left ?_
      (prod_nonneg fun j _ ↦ Real.expSumCap_nonneg (by linarith) _)
    have hψ_bound : ∀ S : Finset (Fin n), ∀ x ∈ edgeBox A' B' S,
        ‖coordDiff S (fun y ↦ CircleMethod.stdExp (ψ y)) x‖ ≤
          expDiffConst n (max 1 A_F) * max 1 A_F * X ^ (-(#S : ℝ)) := fun S x hx ↦ by
      refine norm_coordDiff_stdExp_le S ψ x hA_F_nonneg hX ?_
      intro T _ _ U _ _
      have hT_card : #T ≤ n := by simpa using card_le_univ T
      let vs := List.ofFn (scaledTuple q h) ++ (T.toList.map fun j ↦ Pi.single j (1 : ℤ))
      have hco : coordDiff T ψ (x + indVec U) =
          β₁ * ((fwdDiffList vs (fun y ↦ MvPolynomial.eval y F) (x + indVec U) : ℤ) : ℝ) := by
        rw [coordDiff_eq_fwdDiffList]
        have hmul : fwdDiffList (T.toList.map fun j ↦ Pi.single j (1 : ℤ)) ψ (x + indVec U) =
            β₁ * fwdDiffList (T.toList.map fun j ↦ Pi.single j (1 : ℤ))
              (fun z ↦ ((fwdDiffList (List.ofFn (scaledTuple q h))
                (fun y ↦ MvPolynomial.eval y F) z : ℤ) : ℝ)) (x + indVec U) :=
          fwdDiffList_mul_left _ β₁ _ _
        rw [hmul]
        congr 1
        have hcast := fwdDiffList_map (Int.castAddHom ℝ)
          (T.toList.map fun j ↦ Pi.single j (1 : ℤ))
          (fun z ↦ fwdDiffList (List.ofFn (scaledTuple q h)) (fun y ↦ MvPolynomial.eval y F) z)
          (x + indVec U)
        dsimp only [vs]
        rw [fwdDiffList_append]
        exact hcast
      rw [hco, abs_mul]
      have hvs_len : vs.length = (d - 1) + #T := by simp [vs]
      let Bv : (Fin n → ℤ) → ℝ := fun v ↦
        Finset.univ.sup' ⟨⟨0, hn⟩, mem_univ _⟩ (fun b ↦ |(v b : ℝ)|)
      have hBv_spec : ∀ v : Fin n → ℤ, 0 ≤ Bv v ∧ ∀ b, |(v b : ℝ)| ≤ Bv v := fun v ↦ by
        refine ⟨(abs_nonneg _).trans (le_sup' (fun b ↦ |(v b : ℝ)|) (mem_univ ⟨0, hn⟩)),
          fun b ↦ le_sup' (fun b ↦ |(v b : ℝ)|) (mem_univ b)⟩
      have hBv_le : ∀ (v : Fin n → ℤ) (b : ℝ), (∀ c, |(v c : ℝ)| ≤ b) → Bv v ≤ b :=
        fun v b hb ↦ sup'_le _ _ fun c _ ↦ hb c
      let j0 : Fin (d - 1) := ⟨0, by omega⟩
      have hBv_q0 : Bv ((q : ℤ) • h j0) ≤ (q : ℝ) * X ^ (1 - θ) := by
        refine hBv_le _ _ fun b ↦ ?_
        simp only [Pi.smul_apply, zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, abs_mul,
          Nat.abs_cast]
        have h0 := hh j0 b
        simp only [j0, ↓reduceIte] at h0
        exact mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg q)
      have hqX1 : (q : ℝ) * X ^ (1 - θ) ≤ 3 * X := by
        have hXpos : 0 < X := by linarith
        have h1 : (q : ℝ) * X ^ (1 - θ) ≤ X ^ θ * X ^ (1 - θ) :=
          mul_le_mul_of_nonneg_right hqX (by positivity)
        rw [← Real.rpow_add hXpos, show θ + (1 - θ) = 1 by ring, Real.rpow_one] at h1
        linarith
      have hBv_mem : ∀ v ∈ vs, 0 ≤ Bv v ∧ Bv v ≤ 3 * X ∧ ∀ b, |(v b : ℝ)| ≤ Bv v :=
        fun v hv ↦ by
          refine ⟨(hBv_spec v).1, ?_, (hBv_spec v).2⟩
          rw [List.mem_append] at hv
          rcases hv with hv1 | hv2
          · rcases List.mem_ofFn.mp hv1 with ⟨i, rfl⟩
            by_cases hi0 : i = j0
            · subst hi0
              simpa [scaledTuple, j0] using hBv_q0.trans hqX1
            · have hne0 : i.val ≠ 0 := fun hc ↦ hi0 (Fin.ext hc)
              refine hBv_le _ _ fun b ↦ ?_
              have hhi := hh i b
              simp only [scaledTuple, hne0, ↓reduceIte] at hhi ⊢
              exact hhi
          · rcases List.mem_map.mp hv2 with ⟨j, _, rfl⟩
            refine (hBv_le _ 1 fun b ↦ ?_).trans (by linarith)
            by_cases hbj : b = j
            · subst hbj; simp
            · simp [Pi.single_eq_of_ne hbj]
      have hx_bound : ∀ b : Fin n, |((x + indVec U) b : ℝ)| ≤ 3 * X := fun b ↦ by
        have hxB := CircleMethod.mem_intBoxFinset_iff.mp (edgeBox_subset_intBox hnonempty S hx) b
        have hx_abs : |(x b : ℝ)| ≤ X := abs_le.mpr
          ⟨(hAB' b).1.trans (Int.cast_le.mpr hxB.1), (Int.cast_le.mpr hxB.2).trans (hAB' b).2⟩
        have hind : |(indVec U b : ℝ)| ≤ 1 := by
          rw [indVec_apply]; split_ifs <;> norm_num
        simp only [Pi.add_apply, Int.cast_add]
        exact (abs_add_le _ _).trans (by linarith)
      have hF_eval := hC_F #T vs Bv (3 * X) (x + indVec U) hvs_len (by linarith) hBv_mem hx_bound
      have hprod_Bv : (vs.map Bv).prod ≤ (3 : ℝ) ^ (d - 2) * (q : ℝ) * X ^ ((d - 1 : ℝ) - θ) := by
        rw [List.map_append, List.prod_append]
        have hpart2 : ((T.toList.map fun j ↦ Pi.single j (1 : ℤ)).map Bv).prod ≤ 1 := by
          rw [List.map_map]
          have hle1 : ∀ r ∈ T.toList.map (Bv ∘ fun j ↦ Pi.single j (1 : ℤ)), 0 ≤ r ∧ r ≤ 1 :=
            fun r hr ↦ by
              rcases List.mem_map.mp hr with ⟨j, _, rfl⟩
              refine ⟨(hBv_spec _).1, hBv_le _ 1 fun b ↦ ?_⟩
              by_cases hbj : b = j <;> simp [hbj]
          have hgen : ∀ l : List ℝ, (∀ r ∈ l, 0 ≤ r ∧ r ≤ 1) → l.prod ≤ 1 := by
            intro l
            induction l with
            | nil => intro _; simp
            | cons r l ihl =>
              intro hl
              rw [List.prod_cons]
              have hr := hl r List.mem_cons_self
              have hlp := ihl fun y hy ↦ hl y (List.mem_cons_of_mem r hy)
              nlinarith
          exact hgen _ hle1
        have hpart1 : ((List.ofFn (scaledTuple q h)).map Bv).prod ≤
            (3 : ℝ) ^ (d - 2) * (q : ℝ) * X ^ ((d - 1 : ℝ) - θ) := by
          rw [List.map_ofFn, List.prod_ofFn]
          have hprod_fin : (∏ i : Fin (d - 1), Bv (scaledTuple q h i)) ≤
              ((q : ℝ) * X ^ (1 - θ)) * (3 * X) ^ (d - 2) := by
            rw [← mul_prod_erase Finset.univ _ (mem_univ j0)]
            have h0 : Bv (scaledTuple q h j0) ≤ (q : ℝ) * X ^ (1 - θ) := by
              simpa [scaledTuple, j0] using hBv_q0
            have hrest : ∏ i ∈ Finset.univ.erase j0, Bv (scaledTuple q h i) ≤
                (3 * X) ^ (d - 2) := by
              have hterm : ∀ i ∈ Finset.univ.erase j0, Bv (scaledTuple q h i) ≤ 3 * X :=
                fun i hi ↦ by
                  have hine : i.val ≠ 0 := fun hc ↦ (mem_erase.mp hi).1 (Fin.ext hc)
                  refine hBv_le _ _ fun b ↦ ?_
                  have hhi := hh i b
                  simp only [scaledTuple, hine, ↓reduceIte] at hhi ⊢
                  exact hhi
              refine (Finset.prod_le_prod₀ (fun i _ ↦ (hBv_spec _).1) hterm).trans_eq ?_
              rw [prod_const, card_erase_of_mem (mem_univ j0), card_univ, Fintype.card_fin]
              rfl
            exact mul_le_mul h0 hrest (prod_nonneg fun _ _ ↦ (hBv_spec _).1) (by positivity)
          refine hprod_fin.trans_eq ?_
          have hXpos : 0 < X := by linarith
          rw [mul_pow, ← Real.rpow_natCast X (d - 2)]
          have hexp : X ^ (1 - θ) * X ^ ((d - 2 : ℕ) : ℝ) = X ^ ((d - 1 : ℝ) - θ) := by
            rw [← Real.rpow_add hXpos]
            congr 1
            have : ((d - 2 : ℕ) : ℝ) = (d : ℝ) - 2 := by
              rw [Nat.cast_sub (by omega : 2 ≤ d)]; norm_num
            linarith
          calc (q : ℝ) * X ^ (1 - θ) * ((3 : ℝ) ^ (d - 2) * X ^ ((d - 2 : ℕ) : ℝ))
              = (3 : ℝ) ^ (d - 2) * (q : ℝ) * (X ^ (1 - θ) * X ^ ((d - 2 : ℕ) : ℝ)) := by ring
            _ = (3 : ℝ) ^ (d - 2) * (q : ℝ) * X ^ ((d - 1 : ℝ) - θ) := by rw [hexp]
        have h2nn : 0 ≤ ((T.toList.map fun j ↦ Pi.single j (1 : ℤ)).map Bv).prod :=
          List.prod_nonneg fun r hr ↦ by
            rcases List.mem_map.mp hr with ⟨v, _, rfl⟩; exact (hBv_spec v).1
        calc ((List.ofFn (scaledTuple q h)).map Bv).prod *
              ((T.toList.map fun j ↦ Pi.single j (1 : ℤ)).map Bv).prod
            ≤ ((3 : ℝ) ^ (d - 2) * (q : ℝ) * X ^ ((d - 1 : ℝ) - θ)) * 1 :=
              mul_le_mul hpart1 hpart2 h2nn (by positivity)
          _ = (3 : ℝ) ^ (d - 2) * (q : ℝ) * X ^ ((d - 1 : ℝ) - θ) := mul_one _
      by_cases hgt : k < (d - 1) + #T
      · rw [fwdDiffList_eval_eq_zero_of_gt hF vs (by omega) _, Int.cast_zero, abs_zero, mul_zero]
        positivity
      · have hle_k : (d - 1) + #T ≤ k := not_lt.mp hgt
        have hCF_le : C_F #T ≤ C_Fmax :=
          single_le_sum (fun s _ ↦ (hC_F_pos s).le) (mem_range.mpr (by omega))
        have hXpos : 0 < X := by linarith
        have hqpos : (0 : ℝ) < q := by positivity
        have hF_step :
            |((fwdDiffList vs (fun y ↦ MvPolynomial.eval y F) (x + indVec U) : ℤ) : ℝ)| ≤
            C_Fmax * (3 : ℝ) ^ k * (q : ℝ) * X ^ ((k : ℝ) - (#T : ℝ) - θ) := by
          refine hF_eval.trans ?_
          have h1 : C_F #T * (vs.map Bv).prod * (3 * X) ^ (k - ((d - 1) + #T)) ≤
              C_Fmax * ((3 : ℝ) ^ (d - 2) * (q : ℝ) * X ^ ((d - 1 : ℝ) - θ)) *
                (3 * X) ^ (k - ((d - 1) + #T)) := by
            have hprod_nn : 0 ≤ (vs.map Bv).prod :=
              List.prod_nonneg fun r hr ↦ by
                rcases List.mem_map.mp hr with ⟨v, _, rfl⟩; exact (hBv_spec v).1
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul hCF_le hprod_Bv hprod_nn (by positivity)) (by positivity)
          refine h1.trans ?_
          rw [mul_pow, ← Real.rpow_natCast X (k - ((d - 1) + #T))]
          have hexp : X ^ ((d - 1 : ℝ) - θ) * X ^ ((k - ((d - 1) + #T) : ℕ) : ℝ) =
              X ^ ((k : ℝ) - (#T : ℝ) - θ) := by
            rw [← Real.rpow_add hXpos]
            congr 1
            rw [Nat.cast_sub hle_k, Nat.cast_add, Nat.cast_sub (by omega : 1 ≤ d)]
            norm_num; ring
          have h3pow : (3 : ℝ) ^ (d - 2) * (3 : ℝ) ^ (k - ((d - 1) + #T)) ≤ (3 : ℝ) ^ k := by
            rw [← pow_add]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
          calc C_Fmax * ((3 : ℝ) ^ (d - 2) * (q : ℝ) * X ^ ((d - 1 : ℝ) - θ)) *
                ((3 : ℝ) ^ (k - ((d - 1) + #T)) * X ^ ((k - ((d - 1) + #T) : ℕ) : ℝ))
              = C_Fmax * ((3 : ℝ) ^ (d - 2) * (3 : ℝ) ^ (k - ((d - 1) + #T))) * (q : ℝ) *
                  (X ^ ((d - 1 : ℝ) - θ) * X ^ ((k - ((d - 1) + #T) : ℕ) : ℝ)) := by ring
            _ = C_Fmax * ((3 : ℝ) ^ (d - 2) * (3 : ℝ) ^ (k - ((d - 1) + #T))) * (q : ℝ) *
                  X ^ ((k : ℝ) - (#T : ℝ) - θ) := by rw [hexp]
            _ ≤ C_Fmax * (3 : ℝ) ^ k * (q : ℝ) * X ^ ((k : ℝ) - (#T : ℝ) - θ) := by
                exact mul_le_mul_of_nonneg_right
                  (mul_le_mul_of_nonneg_right
                    (mul_le_mul_of_nonneg_left h3pow (by positivity)) (by positivity))
                  (by positivity)
        have hmul := mul_le_mul hβ₁_le hF_step (abs_nonneg _) (by positivity)
        refine hmul.trans_eq ?_
        have hexp2 : X ^ (-(k : ℝ) + θ) * X ^ ((k : ℝ) - (#T : ℝ) - θ) = X ^ (-(#T : ℝ)) := by
          rw [← Real.rpow_add hXpos]; congr 1; ring
        calc (q : ℝ)⁻¹ * X ^ (-(k : ℝ) + θ) *
              (C_Fmax * (3 : ℝ) ^ k * (q : ℝ) * X ^ ((k : ℝ) - (#T : ℝ) - θ))
            = A_F * ((q : ℝ)⁻¹ * (q : ℝ)) *
                (X ^ (-(k : ℝ) + θ) * X ^ ((k : ℝ) - (#T : ℝ) - θ)) := by dsimp [A_F]; ring
          _ = A_F * X ^ (-(#T : ℝ)) := by rw [inv_mul_cancel₀ hqpos.ne', mul_one, hexp2]
    have hsum_S : ∀ S : Finset (Fin n),
        ∑ x ∈ edgeBox A' B' S, ‖coordDiff S (fun y ↦ CircleMethod.stdExp (ψ y)) x‖ ≤
          (2 : ℝ) ^ #S * (expDiffConst n (max 1 A_F) * max 1 A_F) := fun S ↦ by
      have hXpos : 0 < X := by linarith
      calc
        ∑ x ∈ edgeBox A' B' S, ‖coordDiff S (fun y ↦ CircleMethod.stdExp (ψ y)) x‖ ≤
            ∑ _x ∈ edgeBox A' B' S,
              expDiffConst n (max 1 A_F) * max 1 A_F * X ^ (-(#S : ℝ)) :=
          sum_le_sum (hψ_bound S)
        _ = (#(edgeBox A' B' S) : ℝ) *
              (expDiffConst n (max 1 A_F) * max 1 A_F * X ^ (-(#S : ℝ))) := by
          rw [sum_const, nsmul_eq_mul]
        _ ≤ (2 * X) ^ #S * (expDiffConst n (max 1 A_F) * max 1 A_F * X ^ (-(#S : ℝ))) := by
          have h1 : 1 ≤ expDiffConst n (max 1 A_F) := one_le_expDiffConst n (le_max_left _ _)
          have h2 : 1 ≤ max 1 A_F := le_max_left _ _
          exact mul_le_mul_of_nonneg_right (card_edgeBox_le (by linarith) hAB' S) (by positivity)
        _ = (2 : ℝ) ^ #S * (expDiffConst n (max 1 A_F) * max 1 A_F) := by
          rw [mul_pow, ← Real.rpow_natCast X #S]
          have hcan : X ^ (#S : ℝ) * X ^ (-(#S : ℝ)) = 1 := by
            rw [← Real.rpow_add hXpos, add_neg_cancel, Real.rpow_zero]
          calc (2 : ℝ) ^ #S * X ^ (#S : ℝ) *
                (expDiffConst n (max 1 A_F) * max 1 A_F * X ^ (-(#S : ℝ)))
              = (2 : ℝ) ^ #S * (expDiffConst n (max 1 A_F) * max 1 A_F) *
                  (X ^ (#S : ℝ) * X ^ (-(#S : ℝ))) := by ring
            _ = (2 : ℝ) ^ #S * (expDiffConst n (max 1 A_F) * max 1 A_F) := by rw [hcan, mul_one]
    calc
      ∑ S : Finset (Fin n), ∑ x ∈ edgeBox A' B' S,
          ‖coordDiff S (fun y ↦ CircleMethod.stdExp (ψ y)) x‖ ≤
          ∑ S : Finset (Fin n), (2 : ℝ) ^ #S * (expDiffConst n (max 1 A_F) * max 1 A_F) :=
        sum_le_sum fun S _ ↦ hsum_S S
      _ = (∑ S : Finset (Fin n), (2 : ℝ) ^ #S) * (expDiffConst n (max 1 A_F) * max 1 A_F) := by
        rw [← sum_mul]
      _ = C_abel := by
        have hbin : (∑ S : Finset (Fin n), (2 : ℝ) ^ #S) = (3 : ℝ) ^ n := by
          have h1 := Finset.sum_powerset_apply_card (x := (Finset.univ : Finset (Fin n)))
            (f := fun k ↦ (2 : ℝ) ^ k)
          rw [powerset_univ, card_univ, Fintype.card_fin] at h1
          rw [h1]
          have h2 := add_pow (2 : ℝ) 1 n
          norm_num at h2
          rw [h2]
          refine sum_congr rfl fun k _ ↦ ?_
          rw [nsmul_eq_mul, mul_comm]
        rw [hbin]
  · push Not at hnonempty
    rcases hnonempty with ⟨i₀, hi₀⟩
    have hemp : CircleMethod.intBoxFinset n A' B' = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro x hx
      have := (CircleMethod.mem_intBoxFinset_iff.mp hx) i₀
      omega
    rw [hemp, sum_empty, norm_zero]
    have h1 : 1 ≤ expDiffConst n (max 1 A_F) := one_le_expDiffConst n (le_max_left _ _)
    have h2 : 1 ≤ max 1 A_F := le_max_left _ _
    exact mul_nonneg (by positivity)
      (prod_nonneg fun j _ ↦ Real.expSumCap_nonneg (by linarith) _)

end PaperLib.NumberTheory.Analytic.DifferingDegreeForms
