/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.MoreauDecomposition
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.Minimax.EnvelopeSmoothness
public import PaperLib.Optimization.Minimax.SaddleOperator
public import PaperLib.Optimization.Nonconvex.WeaklyConvex
public import PaperLib.Optimization.NonsmoothOptimization.WeakConvexity

import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Weakly Convex Primal Minimax Envelopes and Moreau Stationarity

Joint smoothness on product domains `X × C`, the Fréchet gradient-norm to Lipschitz constant
bridge in real inner product spaces, attainment, weak convexity, and global Lipschitzness of the
constrained minimax primal envelope `minimaxEnvelope C F`, and proximal-point / Moreau-envelope
stationarity and optimality-gap bounds for continuous weakly convex functions on real Hilbert
spaces.

## Main declarations

* `Optimization.IsJointSmoothOn`, `Optimization.isJointSmoothOn_def`,
  `Optimization.isJointSmoothOn_iff`, `Optimization.isJointSmoothOn_univ_iff_hasLipschitzGrad`,
  and accessors `IsJointSmoothOn.nonneg`, `IsJointSmoothOn.norm_grad_sub_sq_le`,
  `IsJointSmoothOn.norm_fst_sub_sq_le`, `IsJointSmoothOn.norm_snd_sub_sq_le`,
  `IsJointSmoothOn.hasFDerivAt_fst`, `IsJointSmoothOn.hasFDerivAt_snd`,
  `IsJointSmoothOn.hasLipschitzGrad_fst`, `IsJointSmoothOn.isLipschitzGradOn_snd`,
  `IsJointSmoothOn.continuousOn_snd`, `IsJointSmoothOn.of_hasLipschitzGrad`:
  joint `L`-smoothness of `F : X → Y → ℝ` on `X × C` with respect to the `ℓ₂`-product norm.
* `Optimization.lipschitzWith_of_norm_grad_le`, `Optimization.norm_grad_le_of_lipschitzWith`:
  equivalence between uniform gradient-norm bounds and global Lipschitzness.
* `Optimization.bddAbove_image_of_isCompact`,
  `Optimization.exists_isMaxOn_minimaxEnvelope_of_isCompact`,
  `Optimization.isWeaklyConvex_minimaxEnvelope`,
  `Optimization.isWeaklyConvex_minimaxEnvelope_of_isJointSmoothOn`,
  `Optimization.lipschitzWith_minimaxEnvelope`:
  attainment, `L`-weak convexity, and global `G`-Lipschitzness of `minimaxEnvelope C F`.
* `Optimization.norm_proximalMap_sub_eq_mul_norm_gradient_moreauEnvelope`,
  `Optimization.norm_proximalMap_sub_le_mul_norm_gradient_moreauEnvelope`,
  `Optimization.infDist_clarkeGradSet_proximalMap_le_norm_gradient_moreauEnvelope`,
  `Optimization.exists_mem_clarkeGradSet_proximalMap_norm_le`,
  `Optimization.moreauEnvelope_le_self_of_isWeaklyConvex`,
  `Optimization.le_moreauEnvelope_of_forall_le`,
  `Optimization.bddBelow_range_moreauEnvelope_of_isWeaklyConvex`,
  `Optimization.sInf_range_le_sInf_range_moreauEnvelope`,
  `Optimization.moreauEnvelope_gap_le_primal_gap`:
  Moreau-envelope stationarity and optimality-gap bounds for continuous weakly convex functions.
* `Optimization.weaklyConvexPrimal_bilinear_witness`,
  `Optimization.not_isJointSmoothOn_bilinear_of_lt`:
  concrete non-vacuity and sharpness witnesses for the bilinear minimax objective on
  `ℝ × [-1, 1]`.
-/

public section

noncomputable section

open Filter Metric Set Topology
open scoped InnerProductSpace NNReal Gradient

namespace Optimization

/-! ### Private `WithLp 2` norm and slice-derivative helpers -/

section Helpers

private lemma norm_withLp_fst_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (z : WithLp 2 (X × Y)) :
    ‖(WithLp.ofLp z).1‖ ≤ ‖z‖ := by
  have hnorm : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 z
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖(WithLp.ofLp z).2‖]) (norm_nonneg z)

private lemma norm_withLp_snd_le {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (z : WithLp 2 (X × Y)) :
    ‖(WithLp.ofLp z).2‖ ≤ ‖z‖ := by
  have hnorm : ‖z‖ ^ 2 = ‖(WithLp.ofLp z).1‖ ^ 2 + ‖(WithLp.ofLp z).2‖ ^ 2 :=
    WithLp.prod_norm_sq_eq_of_L2 z
  exact le_of_sq_le_sq (by linarith [sq_nonneg ‖(WithLp.ofLp z).1‖]) (norm_nonneg z)

private lemma norm_withLp_sub_zero_left {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (x : X) (v₁ v₂ : Y) :
    ‖WithLp.toLp 2 (x, v₁) - WithLp.toLp 2 (x, v₂)‖ = ‖v₁ - v₂‖ := by
  have hsq : ‖WithLp.toLp 2 (x, v₁) - WithLp.toLp 2 (x, v₂)‖ ^ 2 = ‖v₁ - v₂‖ ^ 2 := by
    simpa [sub_self] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x, v₁) - WithLp.toLp 2 (x, v₂))
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma norm_withLp_sub_zero_right {X Y : Type*}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (x₁ x₂ : X) (v : Y) :
    ‖WithLp.toLp 2 (x₁, v) - WithLp.toLp 2 (x₂, v)‖ = ‖x₁ - x₂‖ := by
  have hsq : ‖WithLp.toLp 2 (x₁, v) - WithLp.toLp 2 (x₂, v)‖ ^ 2 = ‖x₁ - x₂‖ ^ 2 := by
    simpa [sub_self] using
      WithLp.prod_norm_sq_eq_of_L2 (WithLp.toLp 2 (x₁, v) - WithLp.toLp 2 (x₂, v))
  exact le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
    (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))

private lemma hasFDerivAt_fst_slice_of_withLp {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y} (x : X) (v : Y)
    (hz : HasFDerivAt
      (fun q : WithLp 2 (X × Y) ↦ F (WithLp.ofLp q).1 (WithLp.ofLp q).2)
      (innerSL ℝ (WithLp.toLp 2 (Gx x v, Gy x v))) (WithLp.toLp 2 (x, v))) :
    HasFDerivAt (fun x' : X ↦ F x' v) (innerSL ℝ (Gx x v)) x := by
  let ι : X →L[ℝ] WithLp 2 (X × Y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inl ℝ X Y)
  have hadd : (fun x' : X ↦ WithLp.toLp 2 (x', v)) = fun x' ↦ ι x' + WithLp.toLp 2 (0, v) := by
    funext x'; apply (WithLp.equiv 2 (X × Y)).injective; simp [ι]
  have hpath : HasFDerivAt (fun x' : X ↦ WithLp.toLp 2 (x', v)) ι x :=
    hadd ▸ ι.hasFDerivAt.add_const _
  refine (hz.comp x hpath).congr_fderiv ?_
  ext u; simp [ι, WithLp.prod_inner_apply]

private lemma hasFDerivAt_snd_slice_of_withLp {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y} (x : X) (v : Y)
    (hz : HasFDerivAt
      (fun q : WithLp 2 (X × Y) ↦ F (WithLp.ofLp q).1 (WithLp.ofLp q).2)
      (innerSL ℝ (WithLp.toLp 2 (Gx x v, Gy x v))) (WithLp.toLp 2 (x, v))) :
    HasFDerivAt (F x) (innerSL ℝ (Gy x v)) v := by
  let ι : Y →L[ℝ] WithLp 2 (X × Y) :=
    (WithLp.prodContinuousLinearEquiv 2 ℝ X Y).symm.toContinuousLinearMap.comp
      (ContinuousLinearMap.inr ℝ X Y)
  have hadd : (fun v' : Y ↦ WithLp.toLp 2 (x, v')) = fun v' ↦ ι v' + WithLp.toLp 2 (x, 0) := by
    funext v'; apply (WithLp.equiv 2 (X × Y)).injective; simp [ι]
  have hpath : HasFDerivAt (fun v' : Y ↦ WithLp.toLp 2 (x, v')) ι v :=
    hadd ▸ ι.hasFDerivAt.add_const _
  refine (hz.comp v hpath).congr_fderiv ?_
  ext u; simp [ι, WithLp.prod_inner_apply]

end Helpers

/-! ### 1. Joint smoothness on `X × C` -/

section JointSmooth

variable {X Y : Type*}
  [NormedAddCommGroup X] [InnerProductSpace ℝ X]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]

/-- Joint `L`-smoothness of `F : X → Y → ℝ` with partial gradients `(Gx, Gy)` on `X × C`
equipped with the `ℓ₂`-product norm on `WithLp 2 (X × Y)`. -/
def IsJointSmoothOn (L : ℝ) (C : Set Y)
    (F : X → Y → ℝ) (Gx : X → Y → X) (Gy : X → Y → Y) : Prop :=
  PaperLib.Optimization.IsLipschitzGradOn L
    (fun z : WithLp 2 (X × Y) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
    (fun z ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
      Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2))
    (prodSetLp Set.univ C)

/-- Definitional unfolding of `Optimization.IsJointSmoothOn`. -/
theorem isJointSmoothOn_def (L : ℝ) (C : Set Y)
    (F : X → Y → ℝ) (Gx : X → Y → X) (Gy : X → Y → Y) :
    IsJointSmoothOn L C F Gx Gy =
      PaperLib.Optimization.IsLipschitzGradOn L
        (fun z : WithLp 2 (X × Y) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
        (fun z ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
          Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2))
        (prodSetLp Set.univ C) := by rfl

/-- Characterization of `Optimization.IsJointSmoothOn` via nonnegativity of `L`, joint Fréchet
differentiability on `X × C`, and `L`-Lipschitzness of the joint gradient in the `ℓ₂`-product
norm. -/
@[simp]
theorem isJointSmoothOn_iff {L : ℝ} {C : Set Y}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y} :
    IsJointSmoothOn L C F Gx Gy ↔
      0 ≤ L ∧
        (∀ z : WithLp 2 (X × Y), (WithLp.ofLp z).2 ∈ C →
          HasFDerivAt (fun w : WithLp 2 (X × Y) ↦ F (WithLp.ofLp w).1 (WithLp.ofLp w).2)
            (innerSL ℝ (WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
              Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2))) z) ∧
        ∀ z₁ : WithLp 2 (X × Y), (WithLp.ofLp z₁).2 ∈ C →
          ∀ z₂ : WithLp 2 (X × Y), (WithLp.ofLp z₂).2 ∈ C →
            ‖WithLp.toLp 2 (Gx (WithLp.ofLp z₁).1 (WithLp.ofLp z₁).2,
                Gy (WithLp.ofLp z₁).1 (WithLp.ofLp z₁).2) -
              WithLp.toLp 2 (Gx (WithLp.ofLp z₂).1 (WithLp.ofLp z₂).2,
                Gy (WithLp.ofLp z₂).1 (WithLp.ofLp z₂).2)‖ ≤
              L * ‖z₁ - z₂‖ := by
  rw [isJointSmoothOn_def, PaperLib.Optimization.isLipschitzGradOn_iff]
  simp [mem_prodSetLp_iff]

/-- Joint `L`-smoothness on `X × Set.univ` coincides with global `TauCeti.HasLipschitzGrad` on
`WithLp 2 (X × Y)`. -/
theorem isJointSmoothOn_univ_iff_hasLipschitzGrad {L : ℝ}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y} :
    IsJointSmoothOn L Set.univ F Gx Gy ↔
      TauCeti.HasLipschitzGrad L
        (fun z : WithLp 2 (X × Y) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
        (fun z ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
          Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2)) := by
  have huniv : prodSetLp (Set.univ : Set X) (Set.univ : Set Y) = Set.univ := by
    ext z; simp [mem_prodSetLp_iff]
  rw [isJointSmoothOn_def, huniv, PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad]

namespace IsJointSmoothOn

/-- The joint smoothness constant `L` is nonnegative. -/
theorem nonneg {L : ℝ} {C : Set Y} {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (h : IsJointSmoothOn L C F Gx Gy) : 0 ≤ L :=
  (isJointSmoothOn_def L C F Gx Gy ▸ h).nonneg

/-- Squared `ℓ₂`-product Lipschitz bound for the joint gradient `(Gx, Gy)` on `X × C`. -/
theorem norm_grad_sub_sq_le {L : ℝ} {C : Set Y}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (h : IsJointSmoothOn L C F Gx Gy) {x₁ x₂ : X} {y₁ y₂ : Y}
    (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C) :
    ‖Gx x₁ y₁ - Gx x₂ y₂‖ ^ 2 + ‖Gy x₁ y₁ - Gy x₂ y₂‖ ^ 2 ≤
      L ^ 2 * ‖x₁ - x₂‖ ^ 2 + L ^ 2 * ‖y₁ - y₂‖ ^ 2 := by
  have hlip := (isJointSmoothOn_def L C F Gx Gy ▸ h).lipschitz
    (x := WithLp.toLp 2 (x₁, y₁)) (y := WithLp.toLp 2 (x₂, y₂))
    ((mem_prodSetLp_iff).2 ⟨trivial, hy₁⟩) ((mem_prodSetLp_iff).2 ⟨trivial, hy₂⟩)
  have hsq :
      ‖WithLp.toLp 2 (Gx x₁ y₁, Gy x₁ y₁) - WithLp.toLp 2 (Gx x₂ y₂, Gy x₂ y₂)‖ ^ 2 ≤
        (L * ‖WithLp.toLp 2 (x₁, y₁) - WithLp.toLp 2 (x₂, y₂)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hlip 2
  rw [WithLp.prod_norm_sq_eq_of_L2, mul_pow, WithLp.prod_norm_sq_eq_of_L2] at hsq
  simpa [mul_add] using hsq

/-- Squared Lipschitz bound for the primal partial gradient `Gx` on `X × C`. -/
theorem norm_fst_sub_sq_le {L : ℝ} {C : Set Y}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (h : IsJointSmoothOn L C F Gx Gy) {x₁ x₂ : X} {y₁ y₂ : Y}
    (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C) :
    ‖Gx x₁ y₁ - Gx x₂ y₂‖ ^ 2 ≤ L ^ 2 * ‖x₁ - x₂‖ ^ 2 + L ^ 2 * ‖y₁ - y₂‖ ^ 2 :=
  le_trans (le_add_of_nonneg_right (sq_nonneg _)) (h.norm_grad_sub_sq_le hy₁ hy₂)

/-- Squared Lipschitz bound for the dual partial gradient `Gy` on `X × C`. -/
theorem norm_snd_sub_sq_le {L : ℝ} {C : Set Y}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (h : IsJointSmoothOn L C F Gx Gy) {x₁ x₂ : X} {y₁ y₂ : Y}
    (hy₁ : y₁ ∈ C) (hy₂ : y₂ ∈ C) :
    ‖Gy x₁ y₁ - Gy x₂ y₂‖ ^ 2 ≤ L ^ 2 * ‖x₁ - x₂‖ ^ 2 + L ^ 2 * ‖y₁ - y₂‖ ^ 2 :=
  le_trans (le_add_of_nonneg_left (sq_nonneg _)) (h.norm_grad_sub_sq_le hy₁ hy₂)

/-- Primal partial Fréchet differentiability of `x' ↦ F x' y` for every `y ∈ C`. -/
theorem hasFDerivAt_fst {L : ℝ} {C : Set Y}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (h : IsJointSmoothOn L C F Gx Gy) (x : X) {y : Y} (hy : y ∈ C) :
    HasFDerivAt (fun x' : X ↦ F x' y) (innerSL ℝ (Gx x y)) x :=
  hasFDerivAt_fst_slice_of_withLp x y <|
    (isJointSmoothOn_def L C F Gx Gy ▸ h).hasFDerivAt (x := WithLp.toLp 2 (x, y))
      ((mem_prodSetLp_iff).2 ⟨trivial, hy⟩)

/-- Dual partial Fréchet differentiability of `F x` at every `y ∈ C`. -/
theorem hasFDerivAt_snd {L : ℝ} {C : Set Y}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (h : IsJointSmoothOn L C F Gx Gy) (x : X) {y : Y} (hy : y ∈ C) :
    HasFDerivAt (F x) (innerSL ℝ (Gy x y)) y :=
  hasFDerivAt_snd_slice_of_withLp x y <|
    (isJointSmoothOn_def L C F Gx Gy ▸ h).hasFDerivAt (x := WithLp.toLp 2 (x, y))
      ((mem_prodSetLp_iff).2 ⟨trivial, hy⟩)

/-- For every `y ∈ C`, the primal slice `x ↦ F x y` has a globally `L`-Lipschitz gradient
`x ↦ Gx x y`. -/
theorem hasLipschitzGrad_fst {L : ℝ} {C : Set Y}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (h : IsJointSmoothOn L C F Gx Gy) {y : Y} (hy : y ∈ C) :
    TauCeti.HasLipschitzGrad L (fun x ↦ F x y) (fun x ↦ Gx x y) := by
  refine (TauCeti.hasLipschitzGrad_iff).2 ⟨h.nonneg, fun x ↦ h.hasFDerivAt_fst x hy, ?_⟩
  intro x₁ x₂
  have hlip := (isJointSmoothOn_def L C F Gx Gy ▸ h).lipschitz
    (x := WithLp.toLp 2 (x₁, y)) (y := WithLp.toLp 2 (x₂, y))
    ((mem_prodSetLp_iff).2 ⟨trivial, hy⟩) ((mem_prodSetLp_iff).2 ⟨trivial, hy⟩)
  have hfst := norm_withLp_fst_le
    (WithLp.toLp 2 (Gx x₁ y, Gy x₁ y) - WithLp.toLp 2 (Gx x₂ y, Gy x₂ y))
  have hres := hfst.trans hlip
  rwa [norm_withLp_sub_zero_right] at hres

/-- For every `x : X`, the dual slice `F x` has an `L`-Lipschitz gradient `Gy x` on `C`. -/
theorem isLipschitzGradOn_snd {L : ℝ} {C : Set Y}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (h : IsJointSmoothOn L C F Gx Gy) (x : X) :
    PaperLib.Optimization.IsLipschitzGradOn L (F x) (Gy x) C := by
  refine (PaperLib.Optimization.isLipschitzGradOn_iff).2
    ⟨h.nonneg, fun y hy ↦ h.hasFDerivAt_snd x hy, ?_⟩
  intro y₁ hy₁ y₂ hy₂
  have hlip := (isJointSmoothOn_def L C F Gx Gy ▸ h).lipschitz
    (x := WithLp.toLp 2 (x, y₁)) (y := WithLp.toLp 2 (x, y₂))
    ((mem_prodSetLp_iff).2 ⟨trivial, hy₁⟩) ((mem_prodSetLp_iff).2 ⟨trivial, hy₂⟩)
  have hsnd := norm_withLp_snd_le
    (WithLp.toLp 2 (Gx x y₁, Gy x y₁) - WithLp.toLp 2 (Gx x y₂, Gy x y₂))
  have hres := hsnd.trans hlip
  rwa [norm_withLp_sub_zero_left] at hres

/-- For every `x : X`, the dual slice `F x` is continuous on `C`. -/
theorem continuousOn_snd {L : ℝ} {C : Set Y}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (h : IsJointSmoothOn L C F Gx Gy) (x : X) :
    ContinuousOn (F x) C :=
  (h.isLipschitzGradOn_snd x).continuousOn

/-- Restrict global `TauCeti.HasLipschitzGrad` on `WithLp 2 (X × Y)` to `IsJointSmoothOn` on any
subset `C : Set Y`. -/
theorem of_hasLipschitzGrad {L : ℝ} {C : Set Y}
    {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (h : TauCeti.HasLipschitzGrad L
      (fun z : WithLp 2 (X × Y) ↦ F (WithLp.ofLp z).1 (WithLp.ofLp z).2)
      (fun z ↦ WithLp.toLp 2 (Gx (WithLp.ofLp z).1 (WithLp.ofLp z).2,
        Gy (WithLp.ofLp z).1 (WithLp.ofLp z).2))) :
    IsJointSmoothOn L C F Gx Gy := by
  rw [isJointSmoothOn_def]
  exact ((PaperLib.Optimization.isLipschitzGradOn_univ_iff_hasLipschitzGrad).2 h).subset
    (subset_univ _)

end IsJointSmoothOn

end JointSmooth

/-! ### 2. Gradient-norm ↔ Lipschitz bridge -/

section GradientLipschitz

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A Fréchet differentiable function on a real inner product space whose gradient field has norm
uniformly bounded by `G ≥ 0` is globally `G`-Lipschitz. -/
theorem lipschitzWith_of_norm_grad_le {G : ℝ} {f : E → ℝ} {g : E → E}
    (hG : 0 ≤ G)
    (hgrad : ∀ x : E, HasFDerivAt f (innerSL ℝ (g x)) x)
    (hnorm : ∀ x : E, ‖g x‖ ≤ G) :
    LipschitzWith (Real.toNNReal G) f := by
  refine lipschitzOnWith_univ.1 (Convex.lipschitzOnWith_of_nnNorm_hasFDerivWithin_le
    (fun x _ ↦ (hgrad x).hasFDerivWithinAt) (fun x _ ↦ ?_) convex_univ)
  change ‖innerSL ℝ (g x)‖ ≤ (Real.toNNReal G : ℝ)
  rw [innerSL_apply_norm, Real.coe_toNNReal G hG]
  exact hnorm x

/-- At any point where a globally `G`-Lipschitz function has Fréchet derivative `innerSL ℝ g`,
the gradient norm satisfies `‖g‖ ≤ G`. -/
theorem norm_grad_le_of_lipschitzWith {G : ℝ≥0} {f : E → ℝ} {g : E} {x : E}
    (hlip : LipschitzWith G f) (hgrad : HasFDerivAt f (innerSL ℝ g) x) :
    ‖g‖ ≤ (G : ℝ) := by
  by_cases hg : g = 0
  · subst hg; simp
  have hpath : HasDerivAt (fun t : ℝ ↦ f (x + t • g)) (‖g‖ ^ 2) 0 := by
    have hline : HasDerivAt (fun t : ℝ ↦ x + t • g) g 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const g).const_add x
    have hgrad0 : HasFDerivAt f (innerSL ℝ g) (x + (0 : ℝ) • g) := by
      simpa using hgrad
    have hcomp := hgrad0.comp_hasDerivAt 0 hline
    simpa [Function.comp_def, real_inner_self_eq_norm_sq] using hcomp
  have htend : Tendsto (fun t : ℝ ↦ (f (x + t • g) - f x) / t) (𝓝[>] 0) (𝓝 (‖g‖ ^ 2)) := by
    have hslope := hpath.tendsto_slope_zero_right
    simpa [slope_def_field, smul_eq_mul, div_eq_inv_mul] using hslope
  have hle_ev : ∀ᶠ t : ℝ in 𝓝[>] 0, (f (x + t • g) - f x) / t ≤ (G : ℝ) * ‖g‖ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have hdist := hlip.dist_le_mul (x + t • g) x
    rw [Real.dist_eq, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg htpos.le]
      at hdist
    have hsub : f (x + t • g) - f x ≤ (G : ℝ) * (t * ‖g‖) :=
      (le_abs_self _).trans hdist
    rw [div_le_iff₀ htpos]
    linarith
  have hsq : ‖g‖ ^ 2 ≤ (G : ℝ) * ‖g‖ := le_of_tendsto htend hle_ev
  have hgpos : 0 < ‖g‖ := norm_pos_iff.2 hg
  nlinarith

end GradientLipschitz

/-! ### 3. Primal minimax envelope: attainment, weak convexity, and Lipschitzness -/

section PrimalEnvelope

/-- If `C` is compact and `F x` is continuous on `C`, then `(F x) '' C` is bounded above. -/
theorem bddAbove_image_of_isCompact {X Y : Type*} [TopologicalSpace Y]
    {C : Set Y} {F : X → Y → ℝ} {x : X}
    (hCcomp : IsCompact C) (hcont : ContinuousOn (F x) C) :
    BddAbove ((F x) '' C) :=
  (hCcomp.image_of_continuousOn hcont).bddAbove

/-- Attainment of the constrained minimax envelope `minimaxEnvelope C F x` on a nonempty compact
set `C` when `F x` is continuous on `C`. -/
theorem exists_isMaxOn_minimaxEnvelope_of_isCompact {X Y : Type*} [TopologicalSpace Y]
    {C : Set Y} {F : X → Y → ℝ} {x : X}
    (hCne : C.Nonempty) (hCcomp : IsCompact C) (hcont : ContinuousOn (F x) C) :
    ∃ yStar ∈ C, IsMaxOn (F x) C yStar ∧ minimaxEnvelope C F x = F x yStar := by
  obtain ⟨yStar, hyStar, hmax⟩ := hCcomp.exists_isMaxOn hCne hcont
  exact ⟨yStar, hyStar, hmax, minimaxEnvelope_eq_of_isMaxOn hyStar hmax⟩

/-- **Weak convexity of the minimax primal envelope**: if `C` is nonempty, `(F x) '' C` is
bounded above for every `x`, and each primal slice `x ↦ F x y` (`y ∈ C`) has an `L`-Lipschitz
gradient on a real Hilbert space `X`, then `minimaxEnvelope C F` is `L`-weakly convex. -/
theorem isWeaklyConvex_minimaxEnvelope {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    {L : ℝ} {C : Set Y} {F : X → Y → ℝ} {Gx : X → Y → X}
    (hCne : C.Nonempty)
    (hbdd : ∀ x : X, BddAbove ((F x) '' C))
    (hsmooth : ∀ y ∈ C, TauCeti.HasLipschitzGrad L (fun x ↦ F x y) (fun x ↦ Gx x y)) :
    NonsmoothOptimization.IsWeaklyConvex L (minimaxEnvelope C F) := by
  have : Nonempty C := hCne.to_subtype
  have hwc_slice : ∀ y : C,
      NonsmoothOptimization.IsWeaklyConvexOn L Set.univ (fun x ↦ F x y.1) := by
    intro y
    have hy := hsmooth y.1 y.2
    have hgrad : ∀ x : X, HasGradientAt (fun x' ↦ F x' y.1) (Gx x y.1) x := fun x ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.2 (hy.hasFDerivAt x)
    exact (NonsmoothOptimization.isWeaklyConvex_of_lipschitz_grad
      hgrad hy.lipschitz).isWeaklyConvexOn convex_univ
  have hbd_range : ∀ x ∈ (Set.univ : Set X), BddAbove (Set.range fun y : C ↦ F x y.1) := by
    intro x _
    have hrange : (Set.range fun y : C ↦ F x y.1) = (F x) '' C := by
      ext r; simp
    rw [hrange]
    exact hbdd x
  have hsup : NonsmoothOptimization.IsWeaklyConvexOn L Set.univ
      (fun x ↦ ⨆ y : C, F x y.1) :=
    NonsmoothOptimization.IsWeaklyConvexOn.iSup convex_univ hwc_slice hbd_range
  have heq : minimaxEnvelope C F = fun x ↦ ⨆ y : C, F x y.1 := by
    funext x
    rw [minimaxEnvelope_def, ← sSup_range]
    congr 1
    ext r; simp
  rw [heq, NonsmoothOptimization.isWeaklyConvex_iff]
  exact (NonsmoothOptimization.isWeaklyConvexOn_iff).1 hsup

/-- **Weak convexity of the minimax primal envelope under joint smoothness**: if `C` is nonempty
and compact and `F` is jointly `L`-smooth on `X × C`, then `minimaxEnvelope C F` is `L`-weakly
convex. -/
theorem isWeaklyConvex_minimaxEnvelope_of_isJointSmoothOn {X Y : Type*}
    [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    {L : ℝ} {C : Set Y} {F : X → Y → ℝ} {Gx : X → Y → X} {Gy : X → Y → Y}
    (hCne : C.Nonempty) (hCcomp : IsCompact C)
    (hF : IsJointSmoothOn L C F Gx Gy) :
    NonsmoothOptimization.IsWeaklyConvex L (minimaxEnvelope C F) :=
  isWeaklyConvex_minimaxEnvelope hCne
    (fun x ↦ bddAbove_image_of_isCompact hCcomp (hF.continuousOn_snd x))
    (fun _ hy ↦ hF.hasLipschitzGrad_fst hy)

/-- **Global Lipschitzness of the minimax primal envelope**: if `C` is nonempty, `(F x) '' C` is
bounded above for every `x`, and each primal slice `x ↦ F x y` (`y ∈ C`) is `G`-Lipschitz, then
`minimaxEnvelope C F` is `G`-Lipschitz. -/
theorem lipschitzWith_minimaxEnvelope {X Y : Type*} [PseudoMetricSpace X]
    {G : ℝ≥0} {C : Set Y} {F : X → Y → ℝ}
    (hCne : C.Nonempty)
    (hbdd : ∀ x : X, BddAbove ((F x) '' C))
    (hlip : ∀ y ∈ C, LipschitzWith G (fun x ↦ F x y)) :
    LipschitzWith G (minimaxEnvelope C F) := by
  refine LipschitzWith.of_dist_le_mul fun x₁ x₂ ↦ ?_
  have hle : ∀ a b : X,
      minimaxEnvelope C F a - minimaxEnvelope C F b ≤ (G : ℝ) * dist a b := by
    intro a b
    rw [minimaxEnvelope_def, minimaxEnvelope_def, sub_le_iff_le_add']
    refine csSup_le (hCne.image _) ?_
    rintro _ ⟨y, hy, rfl⟩
    have hxy := (hlip y hy).dist_le_mul a b
    rw [Real.dist_eq] at hxy
    have hsub : F a y - F b y ≤ (G : ℝ) * dist a b := (le_abs_self _).trans hxy
    have hmem : F b y ≤ sSup ((F b) '' C) := le_csSup (hbdd b) ⟨y, hy, rfl⟩
    linarith
  rw [Real.dist_eq, abs_sub_le_iff]
  exact ⟨hle x₁ x₂, by simpa [dist_comm] using hle x₂ x₁⟩

end PrimalEnvelope

/-! ### 4. Weakly convex Moreau envelope stationarity and gap inequalities -/

section MoreauStationarity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Exact proximal-step identity: the distance from `x` to its proximal point equals `γ` times the
norm of the Moreau envelope gradient at `x`. -/
theorem norm_proximalMap_sub_eq_mul_norm_gradient_moreauEnvelope
    {ρ : ℝ} {Φ : E → ℝ} {γ : ℝ≥0}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ Φ) (hcont : Continuous Φ)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : E) :
    ‖TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x - x‖ =
      (γ : ℝ) * ‖∇ (TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ) x‖ := by
  rw [NonsmoothOptimization.gradient_moreauEnvelope_of_isWeaklyConvex hf hcont hγ hργ x,
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 γ.coe_nonneg), norm_sub_rev]
  have hγpos : (0 : ℝ) < (γ : ℝ) := hγ
  field_simp [hγpos.ne']

/-- Proximal-step upper bound by `γ` times the Moreau envelope gradient norm. -/
theorem norm_proximalMap_sub_le_mul_norm_gradient_moreauEnvelope
    {ρ : ℝ} {Φ : E → ℝ} {γ : ℝ≥0}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ Φ) (hcont : Continuous Φ)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : E) :
    ‖TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x - x‖ ≤
      (γ : ℝ) * ‖∇ (TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ) x‖ :=
  (norm_proximalMap_sub_eq_mul_norm_gradient_moreauEnvelope hf hcont hγ hργ x).le

/-- The minimum norm of a Clarke subgradient of `Φ` at the proximal point `prox_{γΦ}(x)` is at
most the norm of the Moreau envelope gradient at `x`. -/
theorem infDist_clarkeGradSet_proximalMap_le_norm_gradient_moreauEnvelope
    {ρ : ℝ} {Φ : E → ℝ} {γ : ℝ≥0}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ Φ) (hcont : Continuous Φ)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : E) :
    Metric.infDist 0
      (NonsmoothOptimization.clarkeGradSet Φ
        (TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x)) ≤
      ‖∇ (TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ) x‖ := by
  have hmul := NonsmoothOptimization.mul_infDist_clarkeGradSet_proximalMap_le hf hcont hγ hργ x
  have hstep := norm_proximalMap_sub_eq_mul_norm_gradient_moreauEnvelope hf hcont hγ hργ x
  rw [norm_sub_rev] at hstep
  have hγpos : (0 : ℝ) < (γ : ℝ) := hγ
  nlinarith

/-- There exists a Clarke subgradient `v ∈ ∂_C Φ(prox_{γΦ}(x))` whose norm is bounded by the
Moreau envelope gradient norm at `x`. -/
theorem exists_mem_clarkeGradSet_proximalMap_norm_le
    {ρ : ℝ} {Φ : E → ℝ} {γ : ℝ≥0}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ Φ) (hcont : Continuous Φ)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : E) :
    ∃ v ∈ NonsmoothOptimization.clarkeGradSet Φ
        (TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x),
      ‖v‖ ≤ ‖∇ (TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ) x‖ := by
  refine ⟨(γ : ℝ)⁻¹ • (x - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x),
    NonsmoothOptimization.smul_sub_proximalMap_mem_clarkeGradSet hf hcont hγ hργ x, ?_⟩
  rw [NonsmoothOptimization.gradient_moreauEnvelope_of_isWeaklyConvex hf hcont hγ hργ x]

/-- Pointwise dominance: the Moreau envelope of a continuous weakly convex function never exceeds
the original function. -/
theorem moreauEnvelope_le_self_of_isWeaklyConvex
    {ρ : ℝ} {Φ : E → ℝ} {γ : ℝ≥0}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ Φ) (hcont : Continuous Φ)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ)) (x : E) :
    TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ x ≤ Φ x := by
  simpa using NonsmoothOptimization.moreauEnvelope_le_of_isWeaklyConvex hf hcont hγ hργ x x

/-- Any global lower bound `c` for `Φ` is also a global lower bound for its Moreau envelope. -/
theorem le_moreauEnvelope_of_forall_le
    {ρ : ℝ} {Φ : E → ℝ} {γ : ℝ≥0} {c : ℝ}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ Φ) (hcont : Continuous Φ)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (hc : ∀ z : E, c ≤ Φ z) (x : E) :
    c ≤ TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ x := by
  rw [NonsmoothOptimization.moreauEnvelope_eq_of_isWeaklyConvex hf hcont hγ hργ x]
  have hnonneg :
      0 ≤ ‖x - TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x‖ ^ 2 / (2 * (γ : ℝ)) :=
    div_nonneg (sq_nonneg _) (by positivity)
  linarith [hc (TauCeti.proximalMap (fun z ↦ (Φ z : EReal)) γ x)]

/-- If `Φ` is bounded below, then its Moreau envelope is also bounded below. -/
theorem bddBelow_range_moreauEnvelope_of_isWeaklyConvex
    {ρ : ℝ} {Φ : E → ℝ} {γ : ℝ≥0}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ Φ) (hcont : Continuous Φ)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (hbdd : BddBelow (Set.range Φ)) :
    BddBelow (Set.range (TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ)) := by
  obtain ⟨c, hc⟩ := hbdd
  refine ⟨c, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact le_moreauEnvelope_of_forall_le hf hcont hγ hργ (fun z ↦ hc ⟨z, rfl⟩) x

/-- The global infimum of `Φ` is at most the global infimum of its Moreau envelope. -/
theorem sInf_range_le_sInf_range_moreauEnvelope
    {ρ : ℝ} {Φ : E → ℝ} {γ : ℝ≥0}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ Φ) (hcont : Continuous Φ)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (hbdd : BddBelow (Set.range Φ)) :
    sInf (Set.range Φ) ≤
      sInf (Set.range (TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ)) := by
  refine le_csInf (Set.range_nonempty _) ?_
  rintro _ ⟨x, rfl⟩
  exact le_moreauEnvelope_of_forall_le hf hcont hγ hργ (fun z ↦ csInf_le hbdd ⟨z, rfl⟩) x

/-- **Moreau optimality-gap bound**: for any continuous weakly convex function bounded below, the
optimality gap of its Moreau envelope at `x₀` is at most the primal optimality gap of `Φ` at
`x₀`. -/
theorem moreauEnvelope_gap_le_primal_gap
    {ρ : ℝ} {Φ : E → ℝ} {γ : ℝ≥0}
    (hf : NonsmoothOptimization.IsWeaklyConvex ρ Φ) (hcont : Continuous Φ)
    (hγ : 0 < γ) (hργ : 0 < 1 - ρ * (γ : ℝ))
    (hbdd : BddBelow (Set.range Φ)) (x₀ : E) :
    TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ x₀ -
        sInf (Set.range (TauCeti.moreauEnvelope (fun z ↦ (Φ z : EReal)) γ)) ≤
      Φ x₀ - sInf (Set.range Φ) := by
  have hle := moreauEnvelope_le_self_of_isWeaklyConvex hf hcont hγ hργ x₀
  have hinf := sInf_range_le_sInf_range_moreauEnvelope hf hcont hγ hργ hbdd
  linarith

end MoreauStationarity

/-! ### 5. Non-vacuity and sharpness witnesses -/

section Witnesses

/-- Concrete non-vacuity witness on `ℝ × [-1, 1]` for the bilinear minimax objective
`F x y = x * y`: `F` is jointly `1`-smooth on `ℝ × [-1, 1]`, its constrained primal envelope is
`x ↦ |x|` (which is nonsmooth at `0`), and `minimaxEnvelope C F` is `1`-weakly convex and
`1`-Lipschitz. -/
theorem weaklyConvexPrimal_bilinear_witness :
    let C : Set ℝ := Set.Icc (-1 : ℝ) 1
    let F : ℝ → ℝ → ℝ := fun x y ↦ x * y
    let Gx : ℝ → ℝ → ℝ := fun _ y ↦ y
    let Gy : ℝ → ℝ → ℝ := fun x _ ↦ x
    IsJointSmoothOn 1 C F Gx Gy ∧
      (∀ x : ℝ, minimaxEnvelope C F x = |x|) ∧
      NonsmoothOptimization.IsWeaklyConvex 1 (minimaxEnvelope C F) ∧
      LipschitzWith 1 (minimaxEnvelope C F) ∧
      ¬ DifferentiableAt ℝ (minimaxEnvelope C F) 0 := by
  intro C F Gx Gy
  have hCne : C.Nonempty := ⟨0, by norm_num [C]⟩
  have hCcomp : IsCompact C := isCompact_Icc
  have hsmooth : IsJointSmoothOn 1 C F Gx Gy := by
    rw [isJointSmoothOn_iff]
    refine ⟨by norm_num, fun z _ ↦ ?_, fun z₁ _ z₂ _ ↦ ?_⟩
    · have hf1 : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp w).1)
          ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap) z :=
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).hasFDerivAt
      have hf2 : HasFDerivAt (fun w : WithLp 2 (ℝ × ℝ) ↦ (WithLp.ofLp w).2)
          ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
            (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap) z :=
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp
          (WithLp.prodContinuousLinearEquiv 2 ℝ ℝ ℝ).toContinuousLinearMap).hasFDerivAt
      refine (hf1.mul hf2).congr_fderiv ?_
      ext u
      simp [Gx, Gy, WithLp.prod_inner_apply]
      ring
    · have hsq :
          ‖WithLp.toLp 2 ((WithLp.ofLp z₁).2, (WithLp.ofLp z₁).1) -
            WithLp.toLp 2 ((WithLp.ofLp z₂).2, (WithLp.ofLp z₂).1)‖ ^ 2 =
            ‖z₁ - z₂‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2]
        change ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2 +
            ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ ^ 2 =
          ‖(WithLp.ofLp z₁).1 - (WithLp.ofLp z₂).1‖ ^ 2 +
            ‖(WithLp.ofLp z₁).2 - (WithLp.ofLp z₂).2‖ ^ 2
        ring
      have hnorm :
          ‖WithLp.toLp 2 ((WithLp.ofLp z₁).2, (WithLp.ofLp z₁).1) -
            WithLp.toLp 2 ((WithLp.ofLp z₂).2, (WithLp.ofLp z₂).1)‖ = ‖z₁ - z₂‖ :=
        le_antisymm (le_of_sq_le_sq hsq.le (norm_nonneg _))
          (le_of_sq_le_sq hsq.symm.le (norm_nonneg _))
      simpa [Gx, Gy, one_mul] using hnorm.le
  have henv : ∀ x : ℝ, minimaxEnvelope C F x = |x| := by
    intro x
    by_cases hx : 0 ≤ x
    · have hmax : IsMaxOn (F x) C 1 := by
        intro y hy
        dsimp [F]
        nlinarith [hy.2]
      rw [minimaxEnvelope_eq_of_isMaxOn (by norm_num [C]) hmax, abs_of_nonneg hx]
      simp [F]
    · have hmax : IsMaxOn (F x) C (-1) := by
        intro y hy
        dsimp [F]
        nlinarith [hy.1]
      rw [minimaxEnvelope_eq_of_isMaxOn (by norm_num [C]) hmax, abs_of_neg (not_le.1 hx)]
      simp [F]
  have hwc : NonsmoothOptimization.IsWeaklyConvex 1 (minimaxEnvelope C F) :=
    isWeaklyConvex_minimaxEnvelope_of_isJointSmoothOn hCne hCcomp hsmooth
  have hlip : LipschitzWith 1 (minimaxEnvelope C F) := by
    have hslice : ∀ y ∈ C, LipschitzWith 1 (fun x : ℝ ↦ F x y) := by
      intro y hy
      have h1 : LipschitzWith (Real.toNNReal 1) (fun x : ℝ ↦ F x y) :=
        lipschitzWith_of_norm_grad_le (G := 1) (by norm_num)
          (fun x ↦ hsmooth.hasFDerivAt_fst x hy)
          (fun _ ↦ by
            simpa [C, Gx, Real.norm_eq_abs, abs_le] using hy)
      simpa using h1
    exact lipschitzWith_minimaxEnvelope hCne
      (fun x ↦ bddAbove_image_of_isCompact hCcomp (hsmooth.continuousOn_snd x)) hslice
  have hnotdiff : ¬ DifferentiableAt ℝ (minimaxEnvelope C F) 0 := by
    have hfun : minimaxEnvelope C F = abs := funext henv
    rw [hfun]
    exact not_differentiableAt_abs_zero
  exact ⟨hsmooth, henv, hwc, hlip, hnotdiff⟩

/-- Sharpness witness: the bilinear objective `F x y = x * y` on `ℝ × [-1, 1]` fails
`IsJointSmoothOn L` for every `L < 1`. -/
theorem not_isJointSmoothOn_bilinear_of_lt {L : ℝ} (hL : L < 1) :
    ¬ IsJointSmoothOn L (Set.Icc (-1 : ℝ) 1) (fun x y : ℝ ↦ x * y)
        (fun _ y ↦ y) (fun x _ ↦ x) := by
  intro h
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := by norm_num
  have hbound := h.norm_snd_sub_sq_le (x₁ := 1) (x₂ := 0) h0 h0
  simp only [sub_zero, norm_one, one_pow, norm_zero, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero, add_zero, mul_one] at hbound
  have hL0 : 0 ≤ L := h.nonneg
  nlinarith

end Witnesses

end Optimization
