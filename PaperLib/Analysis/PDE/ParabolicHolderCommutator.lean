/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Analysis.PDE.Parabolic.Holder.Bilinear
public import TauCeti.Analysis.PDE.Parabolic.Holder.Operator

/-!
# Parabolic Hölder Multiplication, Partial Derivatives, and Heat Commutators

This module provides algebraic and differential operator infrastructure on scalar and
Banach-valued parabolic Hölder spaces `ParabolicC2HolderSpace` and `HolderSpace` over closed
space-time slabs `E × [a, b]` (`a < b`, `0 ≤ α ≤ 1`), proved unconditionally under standard Lean
axioms.

## Main definitions

* `PaperLib.Analysis.PDE.mulHolderL`: pointwise multiplication by a scalar `HolderSpace` field as a
  continuous linear map on `HolderSpace α X ℝ`.
* `PaperLib.Analysis.PDE.partialDerivHolderL`: coordinate spatial partial derivative
  `u ↦ ∂ᵢ u` from `ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab` to `HolderSpace α`.
* `PaperLib.Analysis.PDE.laplacianHolderL`: Euclidean spatial Laplacian `u ↦ Δ u` from
  `ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab` to `HolderSpace α`.
* `PaperLib.Analysis.PDE.heatCommutatorL`: commutator `[∂ₜ - Δ, χ]` mapping
  `u ↦ -2 ∑ᵢ (∂ᵢ χ)(∂ᵢ u) - (Δ χ) u` in `HolderSpace α`.

## Main results

* `PaperLib.Analysis.PDE.eval_finset_sum_parabolicC2`: pointwise evaluation of finite sums in
  `ParabolicC2HolderSpace`.
* `PaperLib.Analysis.PDE.norm_mulParabolicC2_le`: operator-norm bound `‖M_χ‖ ≤ 1200 * ‖χ‖` on
  `ParabolicC2HolderSpace α E ℝ hab`.
* `PaperLib.Analysis.PDE.norm_mulHolderL_apply_le` and `PaperLib.Analysis.PDE.norm_mulHolderL_le`:
  pointwise and operator-norm multiplication estimates in `HolderSpace`.
* `PaperLib.Analysis.PDE.norm_partialDerivHolderL_apply_le` and
  `PaperLib.Analysis.PDE.norm_laplacianHolderL_apply_le`: operator-norm bounds for `∂ᵢ` and `Δ`.
* `PaperLib.Analysis.PDE.norm_heatCommutatorL_apply_le`: lower-order `HolderSpace` estimate
  `‖heatCommutatorL hα χ u‖ ≤ 48 * n * ‖χ‖ * (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖)`.
* `PaperLib.Analysis.PDE.heat_mul_eq_mul_heat_add_heatCommutatorL`: exact Leibniz identity for
  `(∂ₜ - Δ + Λ) (χ * u)` when `timeDerivL χ = 0`.

## References

* G. M. Lieberman, *Second Order Parabolic Differential Equations*, World Scientific, 1996,
  Ch. IV (DOI `10.1142/3302`).
* O. A. Ladyženskaja, V. A. Solonnikov, and N. N. Ural′ceva, *Linear and Quasi-linear Equations
  of Parabolic Type*, Translations of Mathematical Monographs 23, AMS, 1968, Ch. IV
  (DOI `10.1090/mmono/023`).
* A. Lunardi, *Analytic Semigroups and Optimal Regularity in Parabolic Problems*, Birkhäuser,
  1995, Ch. 4–5 (DOI `10.1007/978-3-0348-0557-5`).
-/

public section
noncomputable section

namespace PaperLib.Analysis.PDE

open Set TauCeti ParabolicSpaceTime ParabolicC2HolderSpace
open scoped NNReal

/-! ### Finite sums, multiplication bounds, and spatial slab maps -/

section SlabAndMultiplication

/-- Evaluation of a finite sum in `ParabolicC2HolderSpace` at a slab point. -/
theorem eval_finset_sum_parabolicC2 {ι : Type*} {α : ℝ≥0} {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {a b : ℝ} {hab : a < b} (s : Finset ι)
    (u : ι → ParabolicC2HolderSpace α E F hab) (p : slab (E := E) a b) :
    (∑ i ∈ s, u i) p = ∑ i ∈ s, u i p := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.sum_insert hj, ParabolicC2HolderSpace.add_apply, ih]

/-- Operator-norm bound for pointwise multiplication by `χ` on `ParabolicC2HolderSpace`. -/
theorem norm_mulParabolicC2_le {α : ℝ≥0} (hα : α ≤ 1) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ} {hab : a < b}
    (χ : ParabolicC2HolderSpace α E ℝ hab) :
    ‖(ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ hα χ‖ ≤ 1200 * ‖χ‖ := by
  have hB : ‖(ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ (E := E) (hab := hab) hα‖ ≤
      1200 * ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ :=
    ContinuousLinearMap.norm_compParabolicC2Holder₂_le _ hα
  have hmul : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun x y ↦ by simp
  have hstep := ((ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂
        (E := E) (hab := hab) hα).le_opNorm χ
  exact hstep.trans (mul_le_mul_of_nonneg_right (hB.trans (by linarith)) (norm_nonneg χ))

/-- Pointwise multiplication by a fixed `HolderSpace` scalar field `a`, as a continuous linear map
on `HolderSpace α X ℝ`. -/
def mulHolderL {α : ℝ≥0} {X : Type*} [MetricSpace X] (a : HolderSpace α X ℝ) :
    HolderSpace α X ℝ →L[ℝ] HolderSpace α X ℝ :=
  (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compHolder₂ a

/-- Pointwise evaluation of the multiplication operator `mulHolderL a`. -/
@[simp]
theorem mulHolderL_apply {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (a f : HolderSpace α X ℝ) (x : X) :
    mulHolderL a f x = a x * f x := by
  simp [mulHolderL]

/-- Norm bound `‖mulHolderL a f‖ ≤ ‖a‖ * ‖f‖` on `HolderSpace`. -/
theorem norm_mulHolderL_apply_le {α : ℝ≥0} {X : Type*} [MetricSpace X]
    (a f : HolderSpace α X ℝ) :
    ‖mulHolderL a f‖ ≤ ‖a‖ * ‖f‖ := by
  have hmul : ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound₂ _ zero_le_one fun x y ↦ by simp
  have h := (ContinuousLinearMap.lsmul ℝ ℝ :
    ℝ →L[ℝ] ℝ →L[ℝ] ℝ).norm_compHolder₂_apply_le a f
  calc ‖mulHolderL a f‖
      ≤ ‖(ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ)‖ * ‖a‖ * ‖f‖ := h
    _ ≤ 1 * ‖a‖ * ‖f‖ := by gcongr
    _ = ‖a‖ * ‖f‖ := by ring

/-- Operator-norm bound `‖mulHolderL a‖ ≤ ‖a‖` on `HolderSpace`. -/
theorem norm_mulHolderL_le {α : ℝ≥0} {X : Type*} [MetricSpace X] (a : HolderSpace α X ℝ) :
    ‖mulHolderL a‖ ≤ ‖a‖ :=
  ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg a) (norm_mulHolderL_apply_le a)

end SlabAndMultiplication

/-! ### Partial derivatives, Euclidean Laplacian, and heat commutator -/

section HeatCommutator

private lemma norm_euclideanSingle_one {n : ℕ} (i : Fin n) :
    ‖EuclideanSpace.single i (1 : ℝ)‖ = 1 := by
  simp

/-- The `i`-th spatial partial derivative `u ↦ ∂ᵢ u` as a continuous linear map from
`ParabolicC2HolderSpace α` into `HolderSpace α`. -/
def partialDerivHolderL {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b} (i : Fin n) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab →L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
  ((ContinuousLinearMap.id ℝ
      ((EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) →L[ℝ] ℝ)).compHolder₂
    (HolderSpace.const
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))))).comp
    (spatialFDerivHolderL hα)

/-- Pointwise evaluation of `partialDerivHolderL hα i` as the `i`-th directional derivative. -/
@[simp]
theorem partialDerivHolderL_apply {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    (i : Fin n) (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    partialDerivHolderL hα i u p = spatialFDerivL u p (EuclideanSpace.single i 1) := by
  simp [partialDerivHolderL]

/-- Norm bound `‖partialDerivHolderL hα i u‖ ≤ ‖spatialFDerivHolderL hα u‖`. -/
theorem norm_partialDerivHolderL_apply_le {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    (i : Fin n) (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ‖partialDerivHolderL hα i u‖ ≤ ‖spatialFDerivHolderL hα u‖ := by
  have h1 := ContinuousLinearMap.norm_id_compHolder₂_apply_le
    (HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) a b)
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))))
    (spatialFDerivHolderL hα u)
  have h2 : ‖ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ))‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun L ↦ ?_
    simpa [norm_euclideanSingle_one] using L.le_opNorm (EuclideanSpace.single i (1 : ℝ))
  have h3 : ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) a b)
      (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))‖ ≤ 1 :=
    (HolderSpace.norm_const_le _).trans h2
  calc ‖partialDerivHolderL hα i u‖
      ≤ ‖HolderSpace.const (α := α) (X := slab (E := EuclideanSpace ℝ (Fin n)) a b)
          (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single i (1 : ℝ)))‖ *
          ‖spatialFDerivHolderL hα u‖ := h1
    _ ≤ 1 * ‖spatialFDerivHolderL hα u‖ :=
      mul_le_mul_of_nonneg_right h3 (norm_nonneg _)
    _ = ‖spatialFDerivHolderL hα u‖ := one_mul _

/-- The Euclidean spatial Laplacian `u ↦ Δ u = ∑ᵢ ∂ᵢ∂ᵢ u` as a continuous linear map
from `ParabolicC2HolderSpace α` into `HolderSpace α`. -/
def laplacianHolderL {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b} :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab →L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
  spatialOperatorL hα
    (euclideanSecondOrderCoeff
      (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j))) 0 0

/-- Pointwise evaluation of `laplacianHolderL hα` as the trace of the spatial Hessian. -/
@[simp]
theorem laplacianHolderL_apply {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    laplacianHolderL hα u p =
      ∑ i : Fin n, spatialSecondFDerivL u p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) := by
  simp [laplacianHolderL, Matrix.one_apply]

/-- Norm bound `‖laplacianHolderL hα u‖ ≤ n * ‖u‖` on `ParabolicC2HolderSpace`. -/
theorem norm_laplacianHolderL_apply_le {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ‖laplacianHolderL hα u‖ ≤ (n : ℝ) * ‖u‖ := by
  let a1 : Fin n → Fin n → HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
    fun i j ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)
  have h1 := norm_spatialOperatorL_apply_le (A := euclideanSecondOrderCoeff a1)
    (B := 0) (C := 0) hα u
  simp only [norm_zero, zero_mul, add_zero] at h1
  have hA : ‖euclideanSecondOrderCoeff a1‖ ≤ (n : ℝ) := by
    refine (norm_euclideanSecondOrderCoeff_le a1).trans ?_
    calc ∑ i : Fin n, ∑ j : Fin n, ‖a1 i j‖
        ≤ ∑ _i : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Finset.sum_eq_single i]
          · exact (HolderSpace.norm_const_le _).trans (by simp)
          · intro j _ hji
            have h0 : a1 i j = 0 := by
              ext p; simp [a1, Matrix.one_apply_ne (Ne.symm hji)]
            rw [h0, norm_zero]
          · intro hi; exact (hi (Finset.mem_univ i)).elim
      _ = (n : ℝ) := by simp
  change ‖spatialOperatorL hα (euclideanSecondOrderCoeff a1) 0 0 u‖ ≤ (n : ℝ) * ‖u‖
  exact h1.trans (mul_le_mul hA (norm_spatialSecondFDerivL_le u) (norm_nonneg _) (by positivity))

/-- First- and zeroth-order commutator `[∂ₜ - Δ, χ]` for a time-independent cutoff `χ`,
mapping `u ↦ -2 ∑ᵢ (∂ᵢ χ)(∂ᵢ u) - (Δ χ) u` in `HolderSpace α`. -/
def heatCommutatorL {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    (χ : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab →L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) a b) ℝ :=
  -((2 : ℝ) • ∑ i : Fin n,
      (mulHolderL (partialDerivHolderL hα i χ)).comp (partialDerivHolderL hα i)) -
  (mulHolderL (laplacianHolderL hα χ)).comp (valueHolderL hα)

/-- Pointwise formula for the heat commutator `heatCommutatorL hα χ u`. -/
@[simp]
theorem heatCommutatorL_apply {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    heatCommutatorL hα χ u p =
      -(2 * ∑ i : Fin n,
          spatialFDerivL χ p (EuclideanSpace.single i 1) *
            spatialFDerivL u p (EuclideanSpace.single i 1)) -
        (∑ i : Fin n, spatialSecondFDerivL χ p
          (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) * u p := by
  simp only [heatCommutatorL, _root_.sub_apply, _root_.neg_apply, _root_.smul_apply,
    ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
    HolderSpace.sub_apply, HolderSpace.neg_apply, HolderSpace.smul_apply,
    HolderSpace.sum_apply, mulHolderL_apply, partialDerivHolderL_apply,
    laplacianHolderL_apply, valueHolderL_apply, smul_eq_mul]

/-- Lower-order `HolderSpace` norm bound on `heatCommutatorL hα χ u` in terms of `‖u‖` and
`‖D_x u‖`. -/
theorem norm_heatCommutatorL_apply_le {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1) {a b : ℝ} {hab : a < b}
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab) :
    ‖heatCommutatorL hα χ u‖ ≤
      48 * (n : ℝ) * ‖χ‖ *
        (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) := by
  have hχ1 : ‖spatialFDerivHolderL hα χ‖ ≤ 24 * ‖χ‖ := by
    have h := norm_valueHolderL_add_norm_spatialFDerivHolderL_le_mul hα χ
    linarith [norm_nonneg (valueHolderL hα χ)]
  have h1 : ‖(2 : ℝ) • ∑ i : Fin n,
      mulHolderL (partialDerivHolderL hα i χ) (partialDerivHolderL hα i u)‖ ≤
      48 * (n : ℝ) * ‖χ‖ * ‖spatialFDerivHolderL hα u‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    have hsum : ‖∑ i : Fin n,
        mulHolderL (partialDerivHolderL hα i χ) (partialDerivHolderL hα i u)‖ ≤
        (n : ℝ) * (24 * ‖χ‖ * ‖spatialFDerivHolderL hα u‖) := by
      refine (norm_sum_le _ _).trans ?_
      calc ∑ i : Fin n,
            ‖mulHolderL (partialDerivHolderL hα i χ) (partialDerivHolderL hα i u)‖
          ≤ ∑ _i : Fin n, (24 * ‖χ‖ * ‖spatialFDerivHolderL hα u‖) := by
            refine Finset.sum_le_sum fun i _ ↦ (norm_mulHolderL_apply_le _ _).trans ?_
            exact mul_le_mul ((norm_partialDerivHolderL_apply_le hα i χ).trans hχ1)
              (norm_partialDerivHolderL_apply_le hα i u) (norm_nonneg _) (by positivity)
        _ = (n : ℝ) * (24 * ‖χ‖ * ‖spatialFDerivHolderL hα u‖) := by simp
    linarith
  have h2 : ‖mulHolderL (laplacianHolderL hα χ) (valueHolderL hα u)‖ ≤
      (n : ℝ) * ‖χ‖ * ‖valueHolderL hα u‖ :=
    (norm_mulHolderL_apply_le _ _).trans
      (mul_le_mul_of_nonneg_right (norm_laplacianHolderL_apply_le hα χ) (norm_nonneg _))
  have hsub : heatCommutatorL hα χ u =
      -((2 : ℝ) • ∑ i : Fin n,
          mulHolderL (partialDerivHolderL hα i χ) (partialDerivHolderL hα i u)) -
      mulHolderL (laplacianHolderL hα χ) (valueHolderL hα u) := by
    ext p
    simp [heatCommutatorL, HolderSpace.sum_apply]
  rw [hsub]
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hterm_nn : 0 ≤ (n : ℝ) * ‖χ‖ * ‖valueHolderL hα u‖ := by positivity
  calc ‖-((2 : ℝ) • ∑ i : Fin n,
          mulHolderL (partialDerivHolderL hα i χ) (partialDerivHolderL hα i u)) -
        mulHolderL (laplacianHolderL hα χ) (valueHolderL hα u)‖
      ≤ ‖(2 : ℝ) • ∑ i : Fin n,
          mulHolderL (partialDerivHolderL hα i χ) (partialDerivHolderL hα i u)‖ +
        ‖mulHolderL (laplacianHolderL hα χ) (valueHolderL hα u)‖ := by
        simpa [norm_neg] using norm_sub_le
          (-((2 : ℝ) • ∑ i : Fin n,
            mulHolderL (partialDerivHolderL hα i χ) (partialDerivHolderL hα i u)))
          (mulHolderL (laplacianHolderL hα χ) (valueHolderL hα u))
    _ ≤ 48 * (n : ℝ) * ‖χ‖ * ‖spatialFDerivHolderL hα u‖ +
        (n : ℝ) * ‖χ‖ * ‖valueHolderL hα u‖ := add_le_add h1 h2
    _ ≤ 48 * (n : ℝ) * ‖χ‖ *
        (‖valueHolderL hα u‖ + ‖spatialFDerivHolderL hα u‖) := by
        linarith

/-- Exact Leibniz identity for `(∂ₜ - Δ + Λ) (χ * u)` when `∂ₜ χ = 0`. -/
theorem heat_mul_eq_mul_heat_add_heatCommutatorL {n : ℕ} {α : ℝ≥0} (hα : α ≤ 1)
    {a b : ℝ} {hab : a < b}
    (χ u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ hab)
    (hχ_t : timeDerivL χ = 0) (Λ : ℝ) (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    euclideanParabolicOperatorL hα
        (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) 0
        (HolderSpace.const (-Λ))
        ((ContinuousLinearMap.lsmul ℝ ℝ :
          ℝ →L[ℝ] ℝ →L[ℝ] ℝ).compParabolicC2Holder₂ hα χ u) p =
      χ p * euclideanParabolicOperatorL hα
        (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j)) 0
        (HolderSpace.const (-Λ)) u p +
      heatCommutatorL hα χ u p := by
  simp only [euclideanParabolicOperatorL_apply, HolderSpace.const_apply, Pi.zero_apply,
    HolderSpace.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    ContinuousLinearMap.timeDerivL_compParabolicC2Holder₂,
    ContinuousLinearMap.spatialSecondFDerivL_compParabolicC2Holder₂,
    ContinuousLinearMap.compParabolicC2Holder₂_apply, ContinuousLinearMap.lsmul_apply,
    smul_eq_mul, hχ_t, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte, heatCommutatorL_apply]
  have hsum : ∑ i : Fin n, (χ p * spatialSecondFDerivL u p
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      spatialFDerivL χ p (EuclideanSpace.single i 1) *
        spatialFDerivL u p (EuclideanSpace.single i 1) +
      (spatialFDerivL χ p (EuclideanSpace.single i 1) *
        spatialFDerivL u p (EuclideanSpace.single i 1) +
      spatialSecondFDerivL χ p (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) * u p)) =
      χ p * ∑ i : Fin n, spatialSecondFDerivL u p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) +
      2 * ∑ i : Fin n, spatialFDerivL χ p (EuclideanSpace.single i 1) *
        spatialFDerivL u p (EuclideanSpace.single i 1) +
      (∑ i : Fin n, spatialSecondFDerivL χ p
        (EuclideanSpace.single i 1) (EuclideanSpace.single i 1)) * u p := by
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hsum]
  ring

end HeatCommutator

/-! ### Non-vacuity witness -/

example :
    let χ : ParabolicC2HolderSpace (1 / 2 : ℝ≥0) (EuclideanSpace ℝ (Fin 2)) ℝ
        (by norm_num : (0 : ℝ) < 1) := ParabolicC2HolderSpace.const 1
    heatCommutatorL (by norm_num : (1 / 2 : ℝ≥0) ≤ 1) χ = 0 := by
  intro χ
  ext u p
  simp [χ, ParabolicC2HolderSpace.spatialFDerivL_const,
    ParabolicC2HolderSpace.spatialSecondFDerivL_const]

end PaperLib.Analysis.PDE
