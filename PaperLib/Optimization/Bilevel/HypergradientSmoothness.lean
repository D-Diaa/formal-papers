/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.Convex.WeightedInverse
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import TauCeti.Analysis.InnerProductSpace.Coercive

/-!
# Smooth Bilevel Hypergradients and Lipschitz Regularity

Smoothness and Lipschitz stability theory for bilevel hypergradients on real Hilbert spaces `E`
and `F` equipped with `WithLp 2 (E × F)` product geometry and `PiLp 2` stacked multi-task
geometry.

Building directly on `PaperLib.Optimization.Convex.WeightedInverse`
(`TauCeti.norm_ringInverse_le_of_coercive`, `TauCeti.lipschitz_argMin_of_strongConvexOn`,
`TauCeti.hasGradientAt_comp_implicit_of_coercive_selfAdjoint`, and `TauCeti.HasLipschitzGrad`),
this module defines the adjoint implicit hypergradient and proves quantitative `L`-smoothness of
the reduced bilevel objective `x ↦ f x (yStar x)` under lower-level strong convexity and
second-order Lipschitz smoothness.

## Main declarations

* `Optimization.Bilevel.hypergradAux`, `Optimization.Bilevel.hypergradAuxPoint`,
  `Optimization.Bilevel.hypergradient`, `Optimization.Bilevel.zStarLipschitzConst`,
  `Optimization.Bilevel.hypergradientLipschitzConst` (with `_def`, `@[simp]` `_apply`, and
  nonnegativity lemmas).
* `Optimization.Bilevel.prodL2_norm_eq_sqrt`, `Optimization.Bilevel.norm_fst_le_prodL2`,
  `Optimization.Bilevel.norm_snd_le_prodL2`, `Optimization.Bilevel.norm_prodL2_pair_sub_le`,
  `Optimization.Bilevel.lipschitz_comp_pair_of_prodL2`,
  `Optimization.Bilevel.opNorm_comp_fst_le_of_lipschitz`,
  `Optimization.Bilevel.opNorm_comp_snd_le_of_lipschitz`,
  `Optimization.Bilevel.opNorm_fst_snd_le_of_fderiv`,
  `Optimization.Bilevel.opNorm_fst_le_opNorm_add_comp`,
  `Optimization.Bilevel.opNorm_snd_le_opNorm_add_comp`,
  `Optimization.Bilevel.lipschitz_fst_snd_of_jacobian_lipschitz`: `WithLp 2` product norm and
  partial-derivative operator-norm bridges.
* `Optimization.Bilevel.norm_hypergradAux_le`,
  `Optimization.Bilevel.lipschitz_yStar_of_strongConvexOn`,
  `Optimization.Bilevel.lipschitz_hypergradAux`,
  `Optimization.Bilevel.lipschitz_hypergradAuxPoint`,
  `Optimization.Bilevel.auxPointLipschitzConst_le_hypergradientLipschitzConst`,
  `Optimization.Bilevel.lipschitz_hypergradient`,
  `Optimization.Bilevel.lipschitz_stacked_hypergradAuxPoint`,
  `Optimization.Bilevel.lipschitz_stacked_hypergradAuxPoint_mul_sqrt_card`,
  `Optimization.Bilevel.hasLipschitzGrad_hypergradient`: Lipschitz stability and `L`-smoothness of
  bilevel hypergradients and stacked `PiLp 2` hypergradient estimators.
-/

public section

noncomputable section

open Filter Metric Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace RealInnerProductSpace BigOperators

namespace Optimization.Bilevel

/-! ### Section 1: Hypergradient Definitions and Lipschitz Constants -/

section Definitions

/-- Adjoint linear-system auxiliary vector `z*(x) = H(x, y*(x))⁻¹ ∇_y f(x, y*(x))` for the
implicit bilevel hypergradient. -/
@[expose] def hypergradAux {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (gy_f : E → F → F) (H : E → F → (F →L[ℝ] F)) (yStar : E → F) (x : E) : F :=
  Ring.inverse (H x (yStar x)) (gy_f x (yStar x))

/-- Unapplied definitional unfolding of `Optimization.Bilevel.hypergradAux`. -/
theorem hypergradAux_def {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (gy_f : E → F → F) (H : E → F → (F →L[ℝ] F)) (yStar : E → F) :
    hypergradAux gy_f H yStar = fun x ↦ Ring.inverse (H x (yStar x)) (gy_f x (yStar x)) :=
  rfl

@[simp, grind =]
theorem hypergradAux_apply {E F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (gy_f : E → F → F) (H : E → F → (F →L[ℝ] F)) (yStar : E → F) (x : E) :
    hypergradAux gy_f H yStar x = Ring.inverse (H x (yStar x)) (gy_f x (yStar x)) :=
  rfl

/-- Parameterized surrogate hypergradient `∇_x f(x, y*(x)) - K(x, y*(x))† z` evaluated at an
arbitrary adjoint vector `z : F`. -/
@[expose] def hypergradAuxPoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (gx_f : E → F → E) (K : E → F → (E →L[ℝ] F)) (yStar : E → F) (z : F) (x : E) : E :=
  gx_f x (yStar x) - (K x (yStar x)).adjoint z

/-- Unapplied definitional unfolding of `Optimization.Bilevel.hypergradAuxPoint`. -/
theorem hypergradAuxPoint_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (gx_f : E → F → E) (K : E → F → (E →L[ℝ] F)) (yStar : E → F) (z : F) :
    hypergradAuxPoint gx_f K yStar z =
      fun x ↦ gx_f x (yStar x) - (K x (yStar x)).adjoint z :=
  rfl

@[simp, grind =]
theorem hypergradAuxPoint_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (gx_f : E → F → E) (K : E → F → (E →L[ℝ] F)) (yStar : E → F) (z : F) (x : E) :
    hypergradAuxPoint gx_f K yStar z x = gx_f x (yStar x) - (K x (yStar x)).adjoint z :=
  rfl

/-- Exact bilevel hypergradient `∇_x f(x, y*(x)) - K(x, y*(x))† (H(x, y*(x))⁻¹ ∇_y f(x, y*(x)))`
formed by evaluating `hypergradAuxPoint` at `z = hypergradAux gy_f H yStar x`. -/
@[expose] def hypergradient {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (gx_f : E → F → E) (gy_f : E → F → F) (K : E → F → (E →L[ℝ] F))
    (H : E → F → (F →L[ℝ] F)) (yStar : E → F) (x : E) : E :=
  hypergradAuxPoint gx_f K yStar (hypergradAux gy_f H yStar x) x

/-- Unapplied definitional unfolding of `Optimization.Bilevel.hypergradient`. -/
theorem hypergradient_def {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (gx_f : E → F → E) (gy_f : E → F → F) (K : E → F → (E →L[ℝ] F))
    (H : E → F → (F →L[ℝ] F)) (yStar : E → F) :
    hypergradient gx_f gy_f K H yStar =
      fun x ↦ hypergradAuxPoint gx_f K yStar (hypergradAux gy_f H yStar x) x :=
  rfl

@[simp, grind =]
theorem hypergradient_apply {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (gx_f : E → F → E) (gy_f : E → F → F) (K : E → F → (E →L[ℝ] F))
    (H : E → F → (F →L[ℝ] F)) (yStar : E → F) (x : E) :
    hypergradient gx_f gy_f K H yStar x =
      hypergradAuxPoint gx_f K yStar (hypergradAux gy_f H yStar x) x :=
  rfl

/-- Expanded formula for `Optimization.Bilevel.hypergradient` in terms of `Ring.inverse` and
`ContinuousLinearMap.adjoint`. -/
theorem hypergradient_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    (gx_f : E → F → E) (gy_f : E → F → F) (K : E → F → (E →L[ℝ] F))
    (H : E → F → (F →L[ℝ] F)) (yStar : E → F) (x : E) :
    hypergradient gx_f gy_f K H yStar x =
      gx_f x (yStar x) -
        (K x (yStar x)).adjoint (Ring.inverse (H x (yStar x)) (gy_f x (yStar x))) :=
  rfl

/-- Lipschitz constant `√(1 + Ly^2) * (Lf1 / μg + Lf0 * Lg2 / μg^2)` for the auxiliary adjoint
solution map `hypergradAux`. -/
@[expose] def zStarLipschitzConst (Lf0 Lf1 Lg2 μg Ly : ℝ) : ℝ :=
  Real.sqrt (1 + Ly ^ 2) * (Lf1 / μg + Lf0 * Lg2 / μg ^ 2)

/-- Definitional unfolding of `Optimization.Bilevel.zStarLipschitzConst`. -/
theorem zStarLipschitzConst_def (Lf0 Lf1 Lg2 μg Ly : ℝ) :
    zStarLipschitzConst Lf0 Lf1 Lg2 μg Ly =
      Real.sqrt (1 + Ly ^ 2) * (Lf1 / μg + Lf0 * Lg2 / μg ^ 2) :=
  rfl

/-- Nonnegativity of `Optimization.Bilevel.zStarLipschitzConst` under nonnegative regularity
constants and nonnegative `μg`. -/
theorem zStarLipschitzConst_nonneg {Lf0 Lf1 Lg2 μg : ℝ} (Ly : ℝ)
    (hLf0 : 0 ≤ Lf0) (hLf1 : 0 ≤ Lf1) (hLg2 : 0 ≤ Lg2) (hμg : 0 ≤ μg) :
    0 ≤ zStarLipschitzConst Lf0 Lf1 Lg2 μg Ly := by
  rw [zStarLipschitzConst_def]
  positivity

/-- Lipschitz constant for the bilevel hypergradient under `μg`-strong convexity of the
lower-level objective, `Lf0`-bounded `∇_y f`, `Lf1`-Lipschitz `∇ f`, `Lg1`-Lipschitz `∇_y g`, and
`Lg2`-Lipschitz second derivatives `(K, H)`. -/
@[expose] def hypergradientLipschitzConst (Lf0 Lf1 Lg1 Lg2 μg : ℝ) : ℝ :=
  Lf1 + (2 * Lf1 * Lg1 + Lg2 * Lf0) / μg +
    (2 * Lg1 * Lf0 * Lg2 + Lg1 ^ 2 * Lf1) / μg ^ 2 + Lg2 * Lg1 ^ 2 * Lf0 / μg ^ 3

/-- Definitional unfolding of `Optimization.Bilevel.hypergradientLipschitzConst`. -/
theorem hypergradientLipschitzConst_def (Lf0 Lf1 Lg1 Lg2 μg : ℝ) :
    hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg =
      Lf1 + (2 * Lf1 * Lg1 + Lg2 * Lf0) / μg +
        (2 * Lg1 * Lf0 * Lg2 + Lg1 ^ 2 * Lf1) / μg ^ 2 + Lg2 * Lg1 ^ 2 * Lf0 / μg ^ 3 :=
  rfl

/-- Nonnegativity of `Optimization.Bilevel.hypergradientLipschitzConst` under nonnegative
regularity constants and `0 ≤ μg`. -/
theorem hypergradientLipschitzConst_nonneg {Lf0 Lf1 Lg1 Lg2 μg : ℝ}
    (hLf0 : 0 ≤ Lf0) (hLf1 : 0 ≤ Lf1) (hLg1 : 0 ≤ Lg1) (hLg2 : 0 ≤ Lg2) (hμg : 0 ≤ μg) :
    0 ≤ hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg := by
  rw [hypergradientLipschitzConst_def]
  positivity

end Definitions

/-! ### Section 2: `WithLp 2` Product Norm and Partial-Derivative Operator-Norm Helpers -/

section ProdL2Helpers

/-- Exact Euclidean `L²` norm formula on `WithLp.toLp 2 (x, y)` in `WithLp 2 (E × F)`. -/
theorem prodL2_norm_eq_sqrt {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (x : E) (y : F) :
    ‖WithLp.toLp 2 (x, y)‖ = Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simpa using WithLp.prod_norm_eq_of_L2 (WithLp.toLp 2 (x, y))

/-- First-coordinate norm domination for `WithLp.toLp 2 (x, y)`. -/
theorem norm_fst_le_prodL2 {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (x : E) (y : F) :
    ‖x‖ ≤ ‖WithLp.toLp 2 (x, y)‖ := by
  rw [prodL2_norm_eq_sqrt]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg ‖y‖))

/-- Second-coordinate norm domination for `WithLp.toLp 2 (x, y)`. -/
theorem norm_snd_le_prodL2 {E F : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    (x : E) (y : F) :
    ‖y‖ ≤ ‖WithLp.toLp 2 (x, y)‖ := by
  rw [prodL2_norm_eq_sqrt]
  exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_left (sq_nonneg ‖x‖))

/-- Graph-difference bound in `WithLp 2 (E × F)` along an `Ly`-Lipschitz map `yStar : E → F`:
`‖WithLp.toLp 2 (x₁ - x₂, yStar x₁ - yStar x₂)‖ ≤ √(1 + Ly^2) * ‖x₁ - x₂‖`. -/
theorem norm_prodL2_pair_sub_le {E F : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]
    {yStar : E → F} {Ly : ℝ} (hy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ Ly * ‖x₁ - x₂‖)
    (x₁ x₂ : E) :
    ‖WithLp.toLp 2 (x₁ - x₂, yStar x₁ - yStar x₂)‖ ≤ Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖ := by
  rw [prodL2_norm_eq_sqrt]
  have hsub : ‖yStar x₁ - yStar x₂‖ ≤ Ly * ‖x₁ - x₂‖ := hy x₁ x₂
  have hnn : 0 ≤ Ly * ‖x₁ - x₂‖ := (norm_nonneg _).trans hsub
  have hsq : ‖yStar x₁ - yStar x₂‖ ^ 2 ≤ (Ly * ‖x₁ - x₂‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) hnn).2 hsub
  calc
    Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖yStar x₁ - yStar x₂‖ ^ 2)
        ≤ Real.sqrt (‖x₁ - x₂‖ ^ 2 + (Ly * ‖x₁ - x₂‖) ^ 2) := Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt ((1 + Ly ^ 2) * ‖x₁ - x₂‖ ^ 2) := by ring_nf
    _ = Real.sqrt (1 + Ly ^ 2) * Real.sqrt (‖x₁ - x₂‖ ^ 2) := Real.sqrt_mul (by positivity) _
    _ = Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖ := by rw [Real.sqrt_sq (norm_nonneg _)]

/-- Composition of an `L`-Lipschitz map on `WithLp 2 (E × F)` with an `Ly`-Lipschitz curve
`x ↦ (x, yStar x)` is `(L * √(1 + Ly^2))`-Lipschitz. -/
theorem lipschitz_comp_pair_of_prodL2 {E F G : Type*}
    [SeminormedAddCommGroup E] [SeminormedAddCommGroup F] [SeminormedAddCommGroup G]
    {φ : E → F → G} {yStar : E → F} {L Ly : ℝ} (hL : 0 ≤ L)
    (hφ : ∀ x₁ y₁ x₂ y₂, ‖φ x₁ y₁ - φ x₂ y₂‖ ≤ L * ‖WithLp.toLp 2 (x₁ - x₂, y₁ - y₂)‖)
    (hy : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ Ly * ‖x₁ - x₂‖) (x₁ x₂ : E) :
    ‖φ x₁ (yStar x₁) - φ x₂ (yStar x₂)‖ ≤ (L * Real.sqrt (1 + Ly ^ 2)) * ‖x₁ - x₂‖ := by
  calc
    ‖φ x₁ (yStar x₁) - φ x₂ (yStar x₂)‖
        ≤ L * ‖WithLp.toLp 2 (x₁ - x₂, yStar x₁ - yStar x₂)‖ :=
          hφ x₁ (yStar x₁) x₂ (yStar x₂)
    _ ≤ L * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖) :=
          mul_le_mul_of_nonneg_left (norm_prodL2_pair_sub_le hy x₁ x₂) hL
    _ = (L * Real.sqrt (1 + Ly ^ 2)) * ‖x₁ - x₂‖ := by ring

/-- First partial derivative operator-norm bound: if `(x, y) ↦ φ x y` has Fréchet derivative
`A ∘L fst + B ∘L snd` at `(x, y)` and is `L`-Lipschitz in the `WithLp 2` product norm (`0 ≤ L`),
then `‖A‖ ≤ L`. -/
theorem opNorm_comp_fst_le_of_lipschitz {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E → F → G} {A : E →L[ℝ] G} {B : F →L[ℝ] G} {x : E} {y : F} {L : ℝ} (hL : 0 ≤ L)
    (hfd : HasFDerivAt (fun p : E × F ↦ φ p.1 p.2)
      (A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)) (x, y))
    (hlip : ∀ x₁ y₁ x₂ y₂, ‖φ x₁ y₁ - φ x₂ y₂‖ ≤ L * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :
    ‖A‖ ≤ L := by
  have hslice : HasFDerivAt (fun u : E ↦ φ u y) A x := by
    have hc := hfd.comp x (hasFDerivAt_prodMk_left (𝕜 := ℝ) x y)
    refine hc.congr_fderiv ?_
    ext v
    simp
  refine hslice.le_of_lip' hL (Eventually.of_forall fun u ↦ ?_)
  have h := hlip u y x y
  simpa [Real.sqrt_sq (norm_nonneg _)] using h

/-- Second partial derivative operator-norm bound: if `(x, y) ↦ φ x y` has Fréchet derivative
`A ∘L fst + B ∘L snd` at `(x, y)` and is `L`-Lipschitz in the `WithLp 2` product norm (`0 ≤ L`),
then `‖B‖ ≤ L`. -/
theorem opNorm_comp_snd_le_of_lipschitz {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E → F → G} {A : E →L[ℝ] G} {B : F →L[ℝ] G} {x : E} {y : F} {L : ℝ} (hL : 0 ≤ L)
    (hfd : HasFDerivAt (fun p : E × F ↦ φ p.1 p.2)
      (A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)) (x, y))
    (hlip : ∀ x₁ y₁ x₂ y₂, ‖φ x₁ y₁ - φ x₂ y₂‖ ≤ L * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :
    ‖B‖ ≤ L := by
  have hslice : HasFDerivAt (fun v : F ↦ φ x v) B y := by
    have hc := hfd.comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    refine hc.congr_fderiv ?_
    ext w
    simp
  refine hslice.le_of_lip' hL (Eventually.of_forall fun v ↦ ?_)
  have h := hlip x v x y
  simpa [Real.sqrt_sq (norm_nonneg _)] using h

/-- Combined operator-norm bound `‖A‖ ≤ L ∧ ‖B‖ ≤ L` for partial Fréchet derivatives of an
`L`-Lipschitz bivariate map. -/
theorem opNorm_fst_snd_le_of_fderiv {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {φ : E → F → G} {A : E →L[ℝ] G} {B : F →L[ℝ] G} {x : E} {y : F} {L : ℝ} (hL : 0 ≤ L)
    (hfd : HasFDerivAt (fun p : E × F ↦ φ p.1 p.2)
      (A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)) (x, y))
    (hlip : ∀ x₁ y₁ x₂ y₂, ‖φ x₁ y₁ - φ x₂ y₂‖ ≤ L * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :
    ‖A‖ ≤ L ∧ ‖B‖ ≤ L :=
  ⟨opNorm_comp_fst_le_of_lipschitz hL hfd hlip, opNorm_comp_snd_le_of_lipschitz hL hfd hlip⟩

/-- First-component operator norm domination `‖A‖ ≤ ‖A ∘L fst + B ∘L snd‖` on `E × F`. -/
theorem opNorm_fst_le_opNorm_add_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] G) (B : F →L[ℝ] G) :
    ‖A‖ ≤ ‖A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun u ↦ ?_
  calc
    ‖A u‖ = ‖(A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)) (u, (0 : F))‖ := by simp
    _ ≤ ‖A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)‖ * ‖(u, (0 : F))‖ :=
          (A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)).le_opNorm (u, (0 : F))
    _ = ‖A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)‖ * ‖u‖ := by
          rw [Prod.norm_mk, norm_zero, max_eq_left (norm_nonneg u)]

/-- Second-component operator norm domination `‖B‖ ≤ ‖A ∘L fst + B ∘L snd‖` on `E × F`. -/
theorem opNorm_snd_le_opNorm_add_comp {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    (A : E →L[ℝ] G) (B : F →L[ℝ] G) :
    ‖B‖ ≤ ‖A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  calc
    ‖B v‖ = ‖(A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)) ((0 : E), v)‖ := by simp
    _ ≤ ‖A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)‖ * ‖((0 : E), v)‖ :=
          (A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)).le_opNorm ((0 : E), v)
    _ = ‖A.comp (.fst ℝ E F) + B.comp (.snd ℝ E F)‖ * ‖v‖ := by
          rw [Prod.norm_mk, norm_zero, max_eq_right (norm_nonneg v)]

/-- Componentwise Lipschitz extraction from joint Jacobian Lipschitzness: if
`(x, y) ↦ K x y ∘L fst + H x y ∘L snd` is `Lg2`-Lipschitz in the `WithLp 2` product norm, then
both `K` and `H` are individually `Lg2`-Lipschitz. -/
theorem lipschitz_fst_snd_of_jacobian_lipschitz {E F G : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {K : E → F → (E →L[ℝ] G)} {H : E → F → (F →L[ℝ] G)} {Lg2 : ℝ}
    (hJ : ∀ x₁ y₁ x₂ y₂,
      ‖(K x₁ y₁).comp (.fst ℝ E F) + (H x₁ y₁).comp (.snd ℝ E F) -
          ((K x₂ y₂).comp (.fst ℝ E F) + (H x₂ y₂).comp (.snd ℝ E F))‖ ≤
        Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :
    (∀ x₁ y₁ x₂ y₂, ‖K x₁ y₁ - K x₂ y₂‖ ≤ Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) ∧
      (∀ x₁ y₁ x₂ y₂, ‖H x₁ y₁ - H x₂ y₂‖ ≤ Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) := by
  have hsplit : ∀ x₁ y₁ x₂ y₂,
      (K x₁ y₁ - K x₂ y₂).comp (.fst ℝ E F) + (H x₁ y₁ - H x₂ y₂).comp (.snd ℝ E F) =
        (K x₁ y₁).comp (.fst ℝ E F) + (H x₁ y₁).comp (.snd ℝ E F) -
          ((K x₂ y₂).comp (.fst ℝ E F) + (H x₂ y₂).comp (.snd ℝ E F)) := fun x₁ y₁ x₂ y₂ ↦ by
    apply ContinuousLinearMap.ext
    rintro ⟨u, v⟩
    simp
    abel
  refine ⟨fun x₁ y₁ x₂ y₂ ↦ ?_, fun x₁ y₁ x₂ y₂ ↦ ?_⟩
  · calc
      ‖K x₁ y₁ - K x₂ y₂‖
          ≤ ‖(K x₁ y₁ - K x₂ y₂).comp (.fst ℝ E F) + (H x₁ y₁ - H x₂ y₂).comp (.snd ℝ E F)‖ :=
            opNorm_fst_le_opNorm_add_comp _ _
      _ = ‖(K x₁ y₁).comp (.fst ℝ E F) + (H x₁ y₁).comp (.snd ℝ E F) -
            ((K x₂ y₂).comp (.fst ℝ E F) + (H x₂ y₂).comp (.snd ℝ E F))‖ := by rw [hsplit]
      _ ≤ Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := hJ x₁ y₁ x₂ y₂
  · calc
      ‖H x₁ y₁ - H x₂ y₂‖
          ≤ ‖(K x₁ y₁ - K x₂ y₂).comp (.fst ℝ E F) + (H x₁ y₁ - H x₂ y₂).comp (.snd ℝ E F)‖ :=
            opNorm_snd_le_opNorm_add_comp _ _
      _ = ‖(K x₁ y₁).comp (.fst ℝ E F) + (H x₁ y₁).comp (.snd ℝ E F) -
            ((K x₂ y₂).comp (.fst ℝ E F) + (H x₂ y₂).comp (.snd ℝ E F))‖ := by rw [hsplit]
      _ ≤ Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := hJ x₁ y₁ x₂ y₂

end ProdL2Helpers

/-! ### Section 3: Auxiliary Bounds and Minimizer Lipschitz Stability -/

section AuxBounds

/-- Norm bound `‖hypergradAux gy_f H yStar x‖ ≤ Lf0 / μg` under `μg`-coercivity of
`H x (yStar x)` (`0 < μg`) and `‖gy_f x (yStar x)‖ ≤ Lf0`. -/
theorem norm_hypergradAux_le {E F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {gy_f : E → F → F} {H : E → F → (F →L[ℝ] F)} {yStar : E → F} {x : E} {Lf0 μg : ℝ}
    (hμg : 0 < μg) (hcoer : ∀ v : F, μg * ‖v‖ ^ 2 ≤ ⟪H x (yStar x) v, v⟫_ℝ)
    (hgy_f : ‖gy_f x (yStar x)‖ ≤ Lf0) :
    ‖hypergradAux gy_f H yStar x‖ ≤ Lf0 / μg := by
  rw [hypergradAux_apply]
  have hinv : ‖Ring.inverse (H x (yStar x))‖ ≤ μg⁻¹ :=
    TauCeti.norm_ringInverse_le_of_coercive (H x (yStar x)) hμg hcoer
  calc
    ‖Ring.inverse (H x (yStar x)) (gy_f x (yStar x))‖
        ≤ ‖Ring.inverse (H x (yStar x))‖ * ‖gy_f x (yStar x)‖ :=
          ContinuousLinearMap.le_opNorm _ _
    _ ≤ μg⁻¹ * Lf0 :=
          mul_le_mul hinv hgy_f (norm_nonneg _) (inv_nonneg.mpr hμg.le)
    _ = Lf0 / μg := by rw [div_eq_mul_inv, mul_comm]

/-- Global `(Lg1 / μg)`-Lipschitz stability of the lower-level minimizer map `yStar` under
uniform `μg`-strong convexity in `y` (`0 < μg`) and joint `Lg1`-Lipschitzness of `∇_y g` in the
`WithLp 2` product norm. -/
theorem lipschitz_yStar_of_strongConvexOn {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : E → F → ℝ} {gy_g : E → F → F} {yStar : E → F} {μg Lg1 : ℝ}
    (hμg : 0 < μg) (hconv : ∀ x, StrongConvexOn univ μg (g x))
    (hgy : ∀ x y, HasGradientAt (g x) (gy_g x y) y)
    (hmin : ∀ x, IsMinOn (g x) univ (yStar x))
    (hlip : ∀ x₁ y₁ x₂ y₂,
      ‖gy_g x₁ y₁ - gy_g x₂ y₂‖ ≤ Lg1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (x₁ x₂ : E) :
    ‖yStar x₁ - yStar x₂‖ ≤ (Lg1 / μg) * ‖x₁ - x₂‖ := by
  refine TauCeti.lipschitz_argMin_of_strongConvexOn hμg hconv hgy (fun a b y ↦ ?_) hmin x₁ x₂
  have h := hlip a y b y
  simpa [Real.sqrt_sq (norm_nonneg _)] using h

/-- Quantitative Lipschitz continuity of `hypergradAux` with constant
`zStarLipschitzConst Lf0 Lf1 Lg2 μg Ly`. -/
theorem lipschitz_hypergradAux {E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {gy_f : E → F → F} {H : E → F → (F →L[ℝ] F)} {yStar : E → F}
    {Lf0 Lf1 Lg2 μg Ly : ℝ}
    (hμg : 0 < μg) (hLf1 : 0 ≤ Lf1) (hLg2 : 0 ≤ Lg2)
    (hcoer : ∀ x, ∀ v : F, μg * ‖v‖ ^ 2 ≤ ⟪H x (yStar x) v, v⟫_ℝ)
    (hyStar : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ Ly * ‖x₁ - x₂‖)
    (hgy_f_bd : ∀ x, ‖gy_f x (yStar x)‖ ≤ Lf0)
    (hgy_f_lip : ∀ x₁ y₁ x₂ y₂,
      ‖gy_f x₁ y₁ - gy_f x₂ y₂‖ ≤ Lf1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hH_lip : ∀ x₁ y₁ x₂ y₂,
      ‖H x₁ y₁ - H x₂ y₂‖ ≤ Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (x₁ x₂ : E) :
    ‖hypergradAux gy_f H yStar x₁ - hypergradAux gy_f H yStar x₂‖ ≤
      zStarLipschitzConst Lf0 Lf1 Lg2 μg Ly * ‖x₁ - x₂‖ := by
  rw [hypergradAux_apply, hypergradAux_apply, zStarLipschitzConst_def]
  set H₁ := H x₁ (yStar x₁)
  set H₂ := H x₂ (yStar x₂)
  set b₁ := gy_f x₁ (yStar x₁)
  set b₂ := gy_f x₂ (yStar x₂)
  have hu₁ : IsUnit H₁ := ContinuousLinearMap.isUnit_of_coercive H₁ hμg (by simpa using hcoer x₁)
  have hu₂ : IsUnit H₂ := ContinuousLinearMap.isUnit_of_coercive H₂ hμg (by simpa using hcoer x₂)
  have hinv₁ : ‖Ring.inverse H₁‖ ≤ μg⁻¹ :=
    TauCeti.norm_ringInverse_le_of_coercive H₁ hμg (hcoer x₁)
  have hinv₂ : ‖Ring.inverse H₂‖ ≤ μg⁻¹ :=
    TauCeti.norm_ringInverse_le_of_coercive H₂ hμg (hcoer x₂)
  have hsplit : Ring.inverse H₁ b₁ - Ring.inverse H₂ b₂ =
      Ring.inverse H₁ (b₁ - b₂) + (Ring.inverse H₁ - Ring.inverse H₂) b₂ := by
    rw [map_sub, sub_apply]
    abel
  have hinv_sub : (Ring.inverse H₁ - Ring.inverse H₂) b₂ =
      Ring.inverse H₁ ((H₂ - H₁) (Ring.inverse H₂ b₂)) := by
    rw [Ring.inverse_sub_inverse (iff_of_true hu₁ hu₂)]
    simp only [mul_apply_eq_comp]
  have hb_pair : ‖b₁ - b₂‖ ≤ Lf1 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖) := by
    have h1 := hgy_f_lip x₁ (yStar x₁) x₂ (yStar x₂)
    rw [← prodL2_norm_eq_sqrt] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_prodL2_pair_sub_le hyStar x₁ x₂) hLf1)
  have hH_pair : ‖H₂ - H₁‖ ≤ Lg2 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖) := by
    rw [norm_sub_rev]
    have h1 := hH_lip x₁ (yStar x₁) x₂ (yStar x₂)
    rw [← prodL2_norm_eq_sqrt] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_prodL2_pair_sub_le hyStar x₁ x₂) hLg2)
  have hLf0 : 0 ≤ Lf0 := (norm_nonneg b₂).trans (hgy_f_bd x₂)
  have hterm1 : ‖Ring.inverse H₁ (b₁ - b₂)‖ ≤
      μg⁻¹ * (Lf1 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖)) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hinv₁ hb_pair (norm_nonneg _) (inv_nonneg.mpr hμg.le))
  have hterm2 : ‖Ring.inverse H₁ ((H₂ - H₁) (Ring.inverse H₂ b₂))‖ ≤
      μg⁻¹ * (Lg2 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖) * (μg⁻¹ * Lf0)) := by
    have h_inner : ‖Ring.inverse H₂ b₂‖ ≤ μg⁻¹ * Lf0 :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hinv₂ (hgy_f_bd x₂) (norm_nonneg _) (inv_nonneg.mpr hμg.le))
    have h_mid : ‖(H₂ - H₁) (Ring.inverse H₂ b₂)‖ ≤
        Lg2 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖) * (μg⁻¹ * Lf0) :=
      (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul hH_pair h_inner (norm_nonneg _) (by positivity))
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hinv₁ h_mid (norm_nonneg _) (inv_nonneg.mpr hμg.le))
  rw [hsplit, hinv_sub]
  calc
    ‖Ring.inverse H₁ (b₁ - b₂) + Ring.inverse H₁ ((H₂ - H₁) (Ring.inverse H₂ b₂))‖
        ≤ ‖Ring.inverse H₁ (b₁ - b₂)‖ + ‖Ring.inverse H₁ ((H₂ - H₁) (Ring.inverse H₂ b₂))‖ :=
          norm_add_le _ _
    _ ≤ μg⁻¹ * (Lf1 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖)) +
          μg⁻¹ * (Lg2 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖) * (μg⁻¹ * Lf0)) :=
          add_le_add hterm1 hterm2
    _ = Real.sqrt (1 + Ly ^ 2) * (Lf1 / μg + Lf0 * Lg2 / μg ^ 2) * ‖x₁ - x₂‖ := by
          have hne : μg ≠ 0 := hμg.ne'
          field_simp

/-- Lipschitz continuity of the surrogate hypergradient `x ↦ hypergradAuxPoint gx_f K yStar
(zStar x) x` with explicit constant `√(1 + Ly^2) * (Lf1 + Lg2 * Mz) + Lg1 * Lz`. -/
theorem lipschitz_hypergradAuxPoint {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {gx_f : E → F → E} {K : E → F → (E →L[ℝ] F)} {yStar zStar : E → F}
    {Lf1 Lg1 Lg2 Ly Mz Lz : ℝ}
    (hLf1 : 0 ≤ Lf1) (hLg2 : 0 ≤ Lg2)
    (hyStar : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ Ly * ‖x₁ - x₂‖)
    (hz_lip : ∀ x₁ x₂, ‖zStar x₁ - zStar x₂‖ ≤ Lz * ‖x₁ - x₂‖)
    (hz_bd : ∀ x, ‖zStar x‖ ≤ Mz)
    (hK_bd : ∀ x, ‖K x (yStar x)‖ ≤ Lg1)
    (hgx_f_lip : ∀ x₁ y₁ x₂ y₂,
      ‖gx_f x₁ y₁ - gx_f x₂ y₂‖ ≤ Lf1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hK_lip : ∀ x₁ y₁ x₂ y₂,
      ‖K x₁ y₁ - K x₂ y₂‖ ≤ Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (x₁ x₂ : E) :
    ‖hypergradAuxPoint gx_f K yStar (zStar x₁) x₁ -
        hypergradAuxPoint gx_f K yStar (zStar x₂) x₂‖ ≤
      (Real.sqrt (1 + Ly ^ 2) * (Lf1 + Lg2 * Mz) + Lg1 * Lz) * ‖x₁ - x₂‖ := by
  rw [hypergradAuxPoint_apply, hypergradAuxPoint_apply]
  set K₁ := K x₁ (yStar x₁)
  set K₂ := K x₂ (yStar x₂)
  have hsplit : (gx_f x₁ (yStar x₁) - K₁.adjoint (zStar x₁)) -
        (gx_f x₂ (yStar x₂) - K₂.adjoint (zStar x₂)) =
      (gx_f x₁ (yStar x₁) - gx_f x₂ (yStar x₂)) -
        (K₁.adjoint (zStar x₁ - zStar x₂) + (K₁ - K₂).adjoint (zStar x₂)) := by
    rw [map_sub, map_sub, sub_apply]
    abel
  have hgx : ‖gx_f x₁ (yStar x₁) - gx_f x₂ (yStar x₂)‖ ≤
      Lf1 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖) := by
    have h1 := hgx_f_lip x₁ (yStar x₁) x₂ (yStar x₂)
    rw [← prodL2_norm_eq_sqrt] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_prodL2_pair_sub_le hyStar x₁ x₂) hLf1)
  have hK : ‖K₁ - K₂‖ ≤ Lg2 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖) := by
    have h1 := hK_lip x₁ (yStar x₁) x₂ (yStar x₂)
    rw [← prodL2_norm_eq_sqrt] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (norm_prodL2_pair_sub_le hyStar x₁ x₂) hLg2)
  have hLg1 : 0 ≤ Lg1 := (norm_nonneg K₁).trans (hK_bd x₁)
  have hadj1 : ‖K₁.adjoint (zStar x₁ - zStar x₂)‖ ≤ Lg1 * (Lz * ‖x₁ - x₂‖) := by
    have hnorm : ‖K₁.adjoint‖ ≤ Lg1 := by
      simpa only [LinearIsometryEquiv.norm_map] using hK_bd x₁
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hnorm (hz_lip x₁ x₂) (norm_nonneg _) hLg1)
  have hadj2 : ‖(K₁ - K₂).adjoint (zStar x₂)‖ ≤
      Lg2 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖) * Mz := by
    have hnorm : ‖(K₁ - K₂).adjoint‖ ≤ Lg2 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖) := by
      simpa only [LinearIsometryEquiv.norm_map] using hK
    exact (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul hnorm (hz_bd x₂) (norm_nonneg _) (by positivity))
  rw [hsplit]
  calc
    ‖(gx_f x₁ (yStar x₁) - gx_f x₂ (yStar x₂)) -
        (K₁.adjoint (zStar x₁ - zStar x₂) + (K₁ - K₂).adjoint (zStar x₂))‖
        ≤ ‖gx_f x₁ (yStar x₁) - gx_f x₂ (yStar x₂)‖ +
            ‖K₁.adjoint (zStar x₁ - zStar x₂) + (K₁ - K₂).adjoint (zStar x₂)‖ :=
          norm_sub_le _ _
    _ ≤ ‖gx_f x₁ (yStar x₁) - gx_f x₂ (yStar x₂)‖ +
          (‖K₁.adjoint (zStar x₁ - zStar x₂)‖ + ‖(K₁ - K₂).adjoint (zStar x₂)‖) :=
          add_le_add le_rfl (norm_add_le _ _)
    _ ≤ Lf1 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖) +
          (Lg1 * (Lz * ‖x₁ - x₂‖) + Lg2 * (Real.sqrt (1 + Ly ^ 2) * ‖x₁ - x₂‖) * Mz) :=
          add_le_add hgx (add_le_add hadj1 hadj2)
    _ = (Real.sqrt (1 + Ly ^ 2) * (Lf1 + Lg2 * Mz) + Lg1 * Lz) * ‖x₁ - x₂‖ := by ring

/-- Algebraic comparison reducing the surrogate Lipschitz constant at `Ly = Lg1 / μg`,
`Mz = Lf0 / μg`, and `Lz = zStarLipschitzConst Lf0 Lf1 Lg2 μg (Lg1 / μg)` to
`hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg` via `√(1 + t^2) ≤ 1 + t` (`0 ≤ t`). -/
theorem auxPointLipschitzConst_le_hypergradientLipschitzConst
    {Lf0 Lf1 Lg1 Lg2 μg : ℝ}
    (hLf0 : 0 ≤ Lf0) (hLf1 : 0 ≤ Lf1) (hLg1 : 0 ≤ Lg1) (hLg2 : 0 ≤ Lg2) (hμg : 0 < μg) :
    Real.sqrt (1 + (Lg1 / μg) ^ 2) * (Lf1 + Lg2 * (Lf0 / μg)) +
        Lg1 * zStarLipschitzConst Lf0 Lf1 Lg2 μg (Lg1 / μg) ≤
      hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg := by
  rw [zStarLipschitzConst_def, hypergradientLipschitzConst_def]
  have ht : 0 ≤ Lg1 / μg := div_nonneg hLg1 hμg.le
  have hsqrt : Real.sqrt (1 + (Lg1 / μg) ^ 2) ≤ 1 + Lg1 / μg := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hfac_nonneg : 0 ≤ Lf1 + Lg2 * (Lf0 / μg) + Lg1 * (Lf1 / μg + Lf0 * Lg2 / μg ^ 2) := by
    positivity
  have hcomb :
      Real.sqrt (1 + (Lg1 / μg) ^ 2) * (Lf1 + Lg2 * (Lf0 / μg)) +
          Lg1 * (Real.sqrt (1 + (Lg1 / μg) ^ 2) * (Lf1 / μg + Lf0 * Lg2 / μg ^ 2)) =
        Real.sqrt (1 + (Lg1 / μg) ^ 2) *
          (Lf1 + Lg2 * (Lf0 / μg) + Lg1 * (Lf1 / μg + Lf0 * Lg2 / μg ^ 2)) := by
    ring
  have hexp :
      (1 + Lg1 / μg) * (Lf1 + Lg2 * (Lf0 / μg) + Lg1 * (Lf1 / μg + Lf0 * Lg2 / μg ^ 2)) =
        Lf1 + (2 * Lf1 * Lg1 + Lg2 * Lf0) / μg +
          (2 * Lg1 * Lf0 * Lg2 + Lg1 ^ 2 * Lf1) / μg ^ 2 + Lg2 * Lg1 ^ 2 * Lf0 / μg ^ 3 := by
    have hne : μg ≠ 0 := hμg.ne'
    field_simp
    ring
  calc
    Real.sqrt (1 + (Lg1 / μg) ^ 2) * (Lf1 + Lg2 * (Lf0 / μg)) +
        Lg1 * (Real.sqrt (1 + (Lg1 / μg) ^ 2) * (Lf1 / μg + Lf0 * Lg2 / μg ^ 2))
        = Real.sqrt (1 + (Lg1 / μg) ^ 2) *
            (Lf1 + Lg2 * (Lf0 / μg) + Lg1 * (Lf1 / μg + Lf0 * Lg2 / μg ^ 2)) := hcomb
    _ ≤ (1 + Lg1 / μg) *
          (Lf1 + Lg2 * (Lf0 / μg) + Lg1 * (Lf1 / μg + Lf0 * Lg2 / μg ^ 2)) :=
          mul_le_mul_of_nonneg_right hsqrt hfac_nonneg
    _ = Lf1 + (2 * Lf1 * Lg1 + Lg2 * Lf0) / μg +
          (2 * Lg1 * Lf0 * Lg2 + Lg1 ^ 2 * Lf1) / μg ^ 2 + Lg2 * Lg1 ^ 2 * Lf0 / μg ^ 3 := hexp

end AuxBounds

/-! ### Section 4: Main Hypergradient Lipschitz, Stacked `PiLp 2`, and `L`-Smoothness Theorems -/

section MainTheorems

/-- **Main bilevel hypergradient Lipschitz theorem**: combining `norm_hypergradAux_le`,
`lipschitz_hypergradAux`, and `lipschitz_hypergradAuxPoint`, the exact hypergradient is globally
`hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg`-Lipschitz. -/
theorem lipschitz_hypergradient {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {gx_f : E → F → E} {gy_f : E → F → F} {K : E → F → (E →L[ℝ] F)}
    {H : E → F → (F →L[ℝ] F)} {yStar : E → F} {Lf0 Lf1 Lg1 Lg2 μg : ℝ}
    (hμg : 0 < μg) (hLf0 : 0 ≤ Lf0) (hLf1 : 0 ≤ Lf1) (hLg1 : 0 ≤ Lg1) (hLg2 : 0 ≤ Lg2)
    (hcoer : ∀ x, ∀ v : F, μg * ‖v‖ ^ 2 ≤ ⟪H x (yStar x) v, v⟫_ℝ)
    (hyStar : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ (Lg1 / μg) * ‖x₁ - x₂‖)
    (hgy_f_bd : ∀ x, ‖gy_f x (yStar x)‖ ≤ Lf0)
    (hK_bd : ∀ x, ‖K x (yStar x)‖ ≤ Lg1)
    (hgx_f_lip : ∀ x₁ y₁ x₂ y₂,
      ‖gx_f x₁ y₁ - gx_f x₂ y₂‖ ≤ Lf1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hgy_f_lip : ∀ x₁ y₁ x₂ y₂,
      ‖gy_f x₁ y₁ - gy_f x₂ y₂‖ ≤ Lf1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hK_lip : ∀ x₁ y₁ x₂ y₂,
      ‖K x₁ y₁ - K x₂ y₂‖ ≤ Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hH_lip : ∀ x₁ y₁ x₂ y₂,
      ‖H x₁ y₁ - H x₂ y₂‖ ≤ Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (x₁ x₂ : E) :
    ‖hypergradient gx_f gy_f K H yStar x₁ - hypergradient gx_f gy_f K H yStar x₂‖ ≤
      hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg * ‖x₁ - x₂‖ := by
  have hz_bd : ∀ x, ‖hypergradAux gy_f H yStar x‖ ≤ Lf0 / μg := fun x ↦
    norm_hypergradAux_le hμg (hcoer x) (hgy_f_bd x)
  have hz_lip : ∀ a b, ‖hypergradAux gy_f H yStar a - hypergradAux gy_f H yStar b‖ ≤
      zStarLipschitzConst Lf0 Lf1 Lg2 μg (Lg1 / μg) * ‖a - b‖ :=
    lipschitz_hypergradAux hμg hLf1 hLg2 hcoer hyStar hgy_f_bd hgy_f_lip hH_lip
  have haux := lipschitz_hypergradAuxPoint hLf1 hLg2 hyStar hz_lip hz_bd hK_bd
    hgx_f_lip hK_lip x₁ x₂
  have hconst := auxPointLipschitzConst_le_hypergradientLipschitzConst hLf0 hLf1 hLg1 hLg2 hμg
  rw [hypergradient_apply, hypergradient_apply]
  exact haux.trans (mul_le_mul_of_nonneg_right hconst (norm_nonneg _))

/-- Exact norm of a constant difference in `PiLp 2 (fun _ : ι ↦ E)`:
`‖(WithLp.toLp 2 fun _ : ι ↦ x₁) - (WithLp.toLp 2 fun _ : ι ↦ x₂)‖ = √(card ι) * ‖x₁ - x₂‖`. -/
theorem norm_piLp_const_sub_eq {E : Type*} {ι : Type*} [Fintype ι] [SeminormedAddCommGroup E]
    (x₁ x₂ : E) :
    ‖(WithLp.toLp 2 fun _ : ι ↦ x₁) - (WithLp.toLp 2 fun _ : ι ↦ x₂)‖ =
      Real.sqrt (Fintype.card ι) * ‖x₁ - x₂‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp only [PiLp.sub_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (norm_nonneg _)]

/-- **Stacked `PiLp 2` hypergradient Lipschitz bound**: for `[Fintype ι]`, stacking
`i ↦ hypergradAuxPoint (gx_f i) (K i) yStar (zStar x) x` into `PiLp 2 (fun _ : ι ↦ E)` yields a
Lipschitz map relative to the diagonal `PiLp 2` embedding `x ↦ WithLp.toLp 2 (fun _ : ι ↦ x)`
with constant `hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg`. -/
theorem lipschitz_stacked_hypergradAuxPoint {E F : Type*} {ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {gx_f : ι → E → F → E} {K : ι → E → F → (E →L[ℝ] F)}
    {yStar zStar : E → F} {Lf0 Lf1 Lg1 Lg2 μg : ℝ}
    (hLf0 : 0 ≤ Lf0) (hLf1 : 0 ≤ Lf1) (hLg1 : 0 ≤ Lg1) (hLg2 : 0 ≤ Lg2) (hμg : 0 < μg)
    (hyStar : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ (Lg1 / μg) * ‖x₁ - x₂‖)
    (hz_lip : ∀ x₁ x₂, ‖zStar x₁ - zStar x₂‖ ≤
      zStarLipschitzConst Lf0 Lf1 Lg2 μg (Lg1 / μg) * ‖x₁ - x₂‖)
    (hz_bd : ∀ x, ‖zStar x‖ ≤ Lf0 / μg)
    (hK_bd : ∀ i x, ‖K i x (yStar x)‖ ≤ Lg1)
    (hgx_f_lip : ∀ i x₁ y₁ x₂ y₂,
      ‖gx_f i x₁ y₁ - gx_f i x₂ y₂‖ ≤ Lf1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hK_lip : ∀ i x₁ y₁ x₂ y₂,
      ‖K i x₁ y₁ - K i x₂ y₂‖ ≤ Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (x₁ x₂ : E) :
    ‖(WithLp.toLp 2 fun i : ι ↦ hypergradAuxPoint (gx_f i) (K i) yStar (zStar x₁) x₁) -
        (WithLp.toLp 2 fun i : ι ↦ hypergradAuxPoint (gx_f i) (K i) yStar (zStar x₂) x₂)‖ ≤
      hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg *
        ‖(WithLp.toLp 2 fun _ : ι ↦ x₁) - (WithLp.toLp 2 fun _ : ι ↦ x₂)‖ := by
  set L := hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg
  have hL0 : 0 ≤ L := hypergradientLipschitzConst_nonneg hLf0 hLf1 hLg1 hLg2 hμg.le
  have hconst := auxPointLipschitzConst_le_hypergradientLipschitzConst hLf0 hLf1 hLg1 hLg2 hμg
  have hcoord : ∀ i : ι,
      ‖hypergradAuxPoint (gx_f i) (K i) yStar (zStar x₁) x₁ -
          hypergradAuxPoint (gx_f i) (K i) yStar (zStar x₂) x₂‖ ≤ L * ‖x₁ - x₂‖ := fun i ↦ by
    have haux := lipschitz_hypergradAuxPoint hLf1 hLg2 hyStar hz_lip hz_bd (hK_bd i)
      (hgx_f_lip i) (hK_lip i) x₁ x₂
    exact haux.trans (mul_le_mul_of_nonneg_right hconst (norm_nonneg _))
  have hsq :
      ‖(WithLp.toLp 2 fun i : ι ↦ hypergradAuxPoint (gx_f i) (K i) yStar (zStar x₁) x₁) -
          (WithLp.toLp 2 fun i : ι ↦ hypergradAuxPoint (gx_f i) (K i) yStar (zStar x₂) x₂)‖ ^ 2 ≤
        (L * ‖(WithLp.toLp 2 fun _ : ι ↦ x₁) - (WithLp.toLp 2 fun _ : ι ↦ x₂)‖) ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2, mul_pow, PiLp.norm_sq_eq_of_L2]
    simp only [PiLp.sub_apply, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← mul_pow]
    exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _))).2 (hcoord i)
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL0 (norm_nonneg _))).1 hsq

/-- Euclidean-norm form of `Optimization.Bilevel.lipschitz_stacked_hypergradAuxPoint` with factor
`√(Fintype.card ι) * hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg`. -/
theorem lipschitz_stacked_hypergradAuxPoint_mul_sqrt_card {E F : Type*} {ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {gx_f : ι → E → F → E} {K : ι → E → F → (E →L[ℝ] F)}
    {yStar zStar : E → F} {Lf0 Lf1 Lg1 Lg2 μg : ℝ}
    (hLf0 : 0 ≤ Lf0) (hLf1 : 0 ≤ Lf1) (hLg1 : 0 ≤ Lg1) (hLg2 : 0 ≤ Lg2) (hμg : 0 < μg)
    (hyStar : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ (Lg1 / μg) * ‖x₁ - x₂‖)
    (hz_lip : ∀ x₁ x₂, ‖zStar x₁ - zStar x₂‖ ≤
      zStarLipschitzConst Lf0 Lf1 Lg2 μg (Lg1 / μg) * ‖x₁ - x₂‖)
    (hz_bd : ∀ x, ‖zStar x‖ ≤ Lf0 / μg)
    (hK_bd : ∀ i x, ‖K i x (yStar x)‖ ≤ Lg1)
    (hgx_f_lip : ∀ i x₁ y₁ x₂ y₂,
      ‖gx_f i x₁ y₁ - gx_f i x₂ y₂‖ ≤ Lf1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hK_lip : ∀ i x₁ y₁ x₂ y₂,
      ‖K i x₁ y₁ - K i x₂ y₂‖ ≤ Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (x₁ x₂ : E) :
    ‖(WithLp.toLp 2 fun i : ι ↦ hypergradAuxPoint (gx_f i) (K i) yStar (zStar x₁) x₁) -
        (WithLp.toLp 2 fun i : ι ↦ hypergradAuxPoint (gx_f i) (K i) yStar (zStar x₂) x₂)‖ ≤
      Real.sqrt (Fintype.card ι) *
        hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg * ‖x₁ - x₂‖ := by
  have h := lipschitz_stacked_hypergradAuxPoint (ι := ι) hLf0 hLf1 hLg1 hLg2 hμg
    hyStar hz_lip hz_bd hK_bd hgx_f_lip hK_lip x₁ x₂
  rw [norm_piLp_const_sub_eq] at h
  linarith

private lemma coercive_hessian_of_strongConvexOn {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : F → ℝ} {gy : F → F} {H : F →L[ℝ] F} {y : F} {μg : ℝ}
    (hg_conv : StrongConvexOn univ μg g) (hg_grad : ∀ z, HasGradientAt g (gy z) z)
    (hH : HasFDerivAt gy H y) (v : F) :
    μg * ‖v‖ ^ 2 ≤ ⟪H v, v⟫_ℝ := by
  have hpath : HasDerivAt (fun t : ℝ ↦ y + t • v) v 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add y
  have hH0 : HasFDerivAt gy H (y + (0 : ℝ) • v) := by simpa using hH
  have hcomp : HasDerivAt (fun t : ℝ ↦ gy (y + t • v)) (H v) 0 := hH0.comp_hasDerivAt 0 hpath
  have htend : Tendsto (fun t : ℝ ↦ t⁻¹ • (gy (y + t • v) - gy y)) (𝓝[>] 0) (𝓝 (H v)) := by
    have h0 := hcomp.tendsto_slope_zero_right
    simpa only [zero_smul, add_zero, zero_add] using h0
  have hinner_tend :
      Tendsto (fun t : ℝ ↦ ⟪t⁻¹ • (gy (y + t • v) - gy y), v⟫_ℝ) (𝓝[>] 0) (𝓝 ⟪H v, v⟫_ℝ) :=
    (htend.inner tendsto_const_nhds)
  have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, μg * ‖v‖ ^ 2 ≤ ⟪t⁻¹ • (gy (y + t • v) - gy y), v⟫_ℝ := by
    filter_upwards [self_mem_nhdsWithin] with t ht
    have htpos : 0 < t := ht
    have hmono := TauCeti.mul_norm_sq_le_inner_grad_sub_of_strongConvexOn
      hg_conv (fun z ↦ hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg_grad z)) (y + t • v) y
    have hsub : (y + t • v) - y = t • v := by abel
    rw [hsub, norm_smul, Real.norm_of_nonneg htpos.le, mul_pow, real_inner_smul_right] at hmono
    have hmul : t * (μg * ‖v‖ ^ 2) ≤ ⟪gy (y + t • v) - gy y, v⟫_ℝ := by
      refine le_of_mul_le_mul_left ?_ htpos
      calc
        t * (t * (μg * ‖v‖ ^ 2)) = μg * (t ^ 2 * ‖v‖ ^ 2) := by ring
        _ ≤ t * ⟪gy (y + t • v) - gy y, v⟫_ℝ := hmono
    have hdiv := mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr htpos.le)
    rw [← mul_assoc, inv_mul_cancel₀ htpos.ne', one_mul, ← real_inner_smul_left] at hdiv
    exact hdiv
  exact ge_of_tendsto hinner_tend hev

private lemma adjoint_hessian_eq_self {F : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {g : F → ℝ} {gy : F → F} {H : F →L[ℝ] F} {y : F}
    (hg_grad : ∀ z, HasGradientAt g (gy z) z) (hH : HasFDerivAt gy H y) :
    H.adjoint = H := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro v w
  have hf : ∀ z, HasFDerivAt g (innerSL ℝ (gy z)) z := fun z ↦
    (hasGradientAt_iff_hasFDerivAt_innerSL.mp (hg_grad z))
  have hx : HasFDerivAt (fun z ↦ innerSL ℝ (gy z)) ((innerSL ℝ).comp H) y :=
    (innerSL ℝ).hasFDerivAt.comp y hH
  have hsym := second_derivative_symmetric hf hx v w
  simp only [ContinuousLinearMap.comp_apply, innerSL_apply_apply] at hsym
  rw [hsym, real_inner_comm]

/-- **Smoothness (`TauCeti.HasLipschitzGrad`) of the reduced bilevel objective**
`x ↦ f x (yStar x)` with gradient `hypergradient gx_f gy_f K H yStar` and Lipschitz constant
`hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg`. Combines
`TauCeti.hasGradientAt_comp_implicit_of_coercive_selfAdjoint`,
`lipschitz_yStar_of_strongConvexOn`, partial-derivative operator-norm bounds, second-derivative
symmetry/coercivity, and `lipschitz_hypergradient`. -/
theorem hasLipschitzGrad_hypergradient {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F] [CompleteSpace F]
    {f : E → F → ℝ} {gx_f : E → F → E} {gy_f : E → F → F}
    {g : E → F → ℝ} {gy_g : E → F → F}
    {K : E → F → (E →L[ℝ] F)} {H : E → F → (F →L[ℝ] F)}
    {yStar : E → F} {Lf0 Lf1 Lg1 Lg2 μg : ℝ}
    (hμg : 0 < μg) (hLf0 : 0 ≤ Lf0) (hLf1 : 0 ≤ Lf1) (hLg1 : 0 ≤ Lg1) (hLg2 : 0 ≤ Lg2)
    (hg_conv : ∀ x, StrongConvexOn univ μg (g x))
    (hg_grad : ∀ x y, HasGradientAt (g x) (gy_g x y) y)
    (hmin : ∀ x, IsMinOn (g x) univ (yStar x))
    (hf_fd : ∀ x y, HasFDerivAt (fun p : E × F ↦ f p.1 p.2)
      ((innerSL ℝ (gx_f x y)).comp (.fst ℝ E F) +
        (innerSL ℝ (gy_f x y)).comp (.snd ℝ E F)) (x, y))
    (hgy_g_fd : ∀ x y, HasFDerivAt (fun p : E × F ↦ gy_g p.1 p.2)
      ((K x y).comp (.fst ℝ E F) + (H x y).comp (.snd ℝ E F)) (x, y))
    (hgy_f_bd : ∀ x, ‖gy_f x (yStar x)‖ ≤ Lf0)
    (hgx_f_lip : ∀ x₁ y₁ x₂ y₂,
      ‖gx_f x₁ y₁ - gx_f x₂ y₂‖ ≤ Lf1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hgy_f_lip : ∀ x₁ y₁ x₂ y₂,
      ‖gy_f x₁ y₁ - gy_f x₂ y₂‖ ≤ Lf1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hgy_g_lip : ∀ x₁ y₁ x₂ y₂,
      ‖gy_g x₁ y₁ - gy_g x₂ y₂‖ ≤ Lg1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hK_lip : ∀ x₁ y₁ x₂ y₂,
      ‖K x₁ y₁ - K x₂ y₂‖ ≤ Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2))
    (hH_lip : ∀ x₁ y₁ x₂ y₂,
      ‖H x₁ y₁ - H x₂ y₂‖ ≤ Lg2 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) :
    TauCeti.HasLipschitzGrad (hypergradientLipschitzConst Lf0 Lf1 Lg1 Lg2 μg)
      (fun x ↦ f x (yStar x)) (hypergradient gx_f gy_f K H yStar) := by
  have hyStar : ∀ x₁ x₂, ‖yStar x₁ - yStar x₂‖ ≤ (Lg1 / μg) * ‖x₁ - x₂‖ :=
    lipschitz_yStar_of_strongConvexOn hμg hg_conv hg_grad hmin hgy_g_lip
  have hH_slice : ∀ x y, HasFDerivAt (gy_g x) (H x y) y := fun x y ↦ by
    have hc := (hgy_g_fd x y).comp y (hasFDerivAt_prodMk_right (𝕜 := ℝ) x y)
    refine hc.congr_fderiv ?_
    ext w
    simp
  have hcoer : ∀ x, ∀ v : F, μg * ‖v‖ ^ 2 ≤ ⟪H x (yStar x) v, v⟫_ℝ := fun x v ↦
    coercive_hessian_of_strongConvexOn (hg_conv x) (hg_grad x) (hH_slice x (yStar x)) v
  have hsa : ∀ x, (H x (yStar x)).adjoint = H x (yStar x) := fun x ↦
    adjoint_hessian_eq_self (hg_grad x) (hH_slice x (yStar x))
  have hzero : ∀ x, gy_g x (yStar x) = 0 := fun x ↦
    (isMinOn_iff_gradient_eq_zero_of_convexOn ((hg_conv x).convexOn fun _ ↦ by positivity)
      (hg_grad x) (yStar x)).mp (hmin x)
  have hK_bd : ∀ x, ‖K x (yStar x)‖ ≤ Lg1 := fun x ↦
    opNorm_comp_fst_le_of_lipschitz hLg1 (hgy_g_fd x (yStar x)) hgy_g_lip
  refine ⟨hypergradientLipschitzConst_nonneg hLf0 hLf1 hLg1 hLg2 hμg.le, fun x₀ ↦ ?_,
    lipschitz_hypergradient hμg hLf0 hLf1 hLg1 hLg2 hcoer hyStar hgy_f_bd hK_bd
      hgx_f_lip hgy_f_lip hK_lip hH_lip⟩
  have hlocLip : ∃ C ≥ 0, ∀ᶠ x in 𝓝 x₀, ‖yStar x - yStar x₀‖ ≤ C * ‖x - x₀‖ :=
    ⟨Lg1 / μg, div_nonneg hLg1 hμg.le, Eventually.of_forall fun x ↦ hyStar x x₀⟩
  have hgrad := TauCeti.hasGradientAt_comp_implicit_of_coercive_selfAdjoint
    (gy := fun p : E × F ↦ gy_g p.1 p.2) (f := fun p : E × F ↦ f p.1 p.2)
    hμg (hcoer x₀) (hsa x₀) (Eventually.of_forall hzero) hlocLip
    (hgy_g_fd x₀ (yStar x₀)) (hf_fd x₀ (yStar x₀))
  rw [← hypergradient_eq] at hgrad
  exact hasGradientAt_iff_hasFDerivAt_innerSL.mp hgrad

end MainTheorems

/-! ### Section 5: Nontrivial `ℝ` Witness -/

section Witness

/-- Concrete nontrivial witness on `E = ℝ, F = ℝ` with `f x y = (1 / 2) * x^2 + sin y` and
`g x y = y^2 + cos y + x * y`, satisfying `μg = 1 > 0`, `Lf0 = 1 > 0`, `Lf1 = 1 > 0`,
`Lg1 = 4 > 0`, `Lg2 = 1 > 0`, exact evaluation `yStar 0 = 0`, `hypergradAux ... 0 = 1`,
`hypergradient ... 0 = -1`, the `hypergradAux` bound `‖hypergradAux ... x‖ ≤ 1`, and
`TauCeti.HasLipschitzGrad (hypergradientLipschitzConst 1 1 4 1 1) ...`. -/
private theorem hypergradient_smoothness_witness :
    let f : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x ^ 2 + Real.sin y
    let g : ℝ → ℝ → ℝ := fun x y ↦ y ^ 2 + Real.cos y + x * y
    let gx_f : ℝ → ℝ → ℝ := fun x _ ↦ x
    let gy_f : ℝ → ℝ → ℝ := fun _ y ↦ Real.cos y
    let K : ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
    let H : ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun _ y ↦ (2 - Real.cos y) • ContinuousLinearMap.id ℝ ℝ
    (0 : ℝ) < 1 ∧ (0 : ℝ) < 4 ∧
      ∃ yStar : ℝ → ℝ,
        (∀ x, IsMinOn (g x) univ (yStar x)) ∧
        yStar 0 = 0 ∧
        hypergradAux gy_f H yStar 0 = 1 ∧
        hypergradient gx_f gy_f K H yStar 0 = -1 ∧
        (∀ x, ‖hypergradAux gy_f H yStar x‖ ≤ 1 / 1) ∧
        TauCeti.HasLipschitzGrad (hypergradientLipschitzConst 1 1 4 1 1)
          (fun x ↦ f x (yStar x)) (hypergradient gx_f gy_f K H yStar) := by
  dsimp only
  set f : ℝ → ℝ → ℝ := fun x y ↦ (1 / 2 : ℝ) * x ^ 2 + Real.sin y
  set g : ℝ → ℝ → ℝ := fun x y ↦ y ^ 2 + Real.cos y + x * y
  set gx_f : ℝ → ℝ → ℝ := fun x _ ↦ x
  set gy_f : ℝ → ℝ → ℝ := fun _ y ↦ Real.cos y
  set gy_g : ℝ → ℝ → ℝ := fun x y ↦ 2 * y - Real.sin y + x
  set K : ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun _ _ ↦ ContinuousLinearMap.id ℝ ℝ
  set H : ℝ → ℝ → (ℝ →L[ℝ] ℝ) := fun _ y ↦ (2 - Real.cos y) • ContinuousLinearMap.id ℝ ℝ
  have hg_grad : ∀ x y, HasGradientAt (g x) (gy_g x y) y := fun x y ↦ by
    refine HasDerivAt.hasGradientAt' ?_
    have h1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * y) y := by
      simpa using HasDerivAt.fun_pow (hasDerivAt_id' y) 2
    have h2 : HasDerivAt (fun t : ℝ ↦ Real.cos t) (-Real.sin y) y := by
      simpa using (hasDerivAt_id' y).cos
    have h3 : HasDerivAt (fun t : ℝ ↦ x * t) x y := by
      simpa using (hasDerivAt_id' y).const_mul x
    convert (h1.add h2).add h3 using 1
  have hg_conv : ∀ x, StrongConvexOn univ 1 (g x) := fun x ↦ by
    rw [strongConvexOn_iff_inner_sub_le_of_hasGradientAt convex_univ (fun y _ ↦ hg_grad x y)]
    intro y₁ _ y₂ _
    have hsin : |Real.sin y₂ - Real.sin y₁| ≤ |y₂ - y₁| := Real.abs_sin_sub_sin_le y₂ y₁
    have hmul : (Real.sin y₂ - Real.sin y₁) * (y₂ - y₁) ≤ (y₂ - y₁) ^ 2 := by
      have h1 : (Real.sin y₂ - Real.sin y₁) * (y₂ - y₁) ≤
          |Real.sin y₂ - Real.sin y₁| * |y₂ - y₁| :=
        le_abs_self _ |>.trans (by rw [abs_mul])
      have h2 : |Real.sin y₂ - Real.sin y₁| * |y₂ - y₁| ≤ |y₂ - y₁| * |y₂ - y₁| :=
        mul_le_mul_of_nonneg_right hsin (abs_nonneg _)
      have h3 : |y₂ - y₁| * |y₂ - y₁| = (y₂ - y₁) ^ 2 := by rw [← sq, sq_abs]
      linarith
    simp only [gy_g, Real.inner_apply, Real.norm_eq_abs, sq_abs]
    nlinarith
  have huniq : ∀ x, ∃! y, IsMinOn (g x) univ y := fun x ↦
    existsUnique_isMinOn_of_strongConvexOn zero_lt_one (hg_conv x)
  let yStar : ℝ → ℝ := fun x ↦ (huniq x).choose
  have hmin : ∀ x, IsMinOn (g x) univ (yStar x) := fun x ↦ (huniq x).choose_spec.1
  have hy0 : yStar 0 = 0 := by
    have hm0 : IsMinOn (g 0) univ (0 : ℝ) := by
      rw [isMinOn_iff_gradient_eq_zero_of_convexOn ((hg_conv 0).convexOn fun _ ↦ by positivity)
        (hg_grad 0) 0]
      simp [gy_g]
    exact ((huniq 0).choose_spec.2 0 hm0).symm
  have hf_fd : ∀ x y, HasFDerivAt (fun p : ℝ × ℝ ↦ f p.1 p.2)
      ((innerSL ℝ (gx_f x y)).comp (.fst ℝ ℝ ℝ) +
        (innerSL ℝ (gy_f x y)).comp (.snd ℝ ℝ ℝ)) (x, y) := fun x y ↦ by
    have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ (1 / 2 : ℝ) * p.1 ^ 2)
        ((innerSL ℝ (gx_f x y)).comp (.fst ℝ ℝ ℝ)) (x, y) := by
      have hd : HasDerivAt (fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2) x x := by
        convert ((hasDerivAt_id' x).fun_pow 2).const_mul (1 / 2 : ℝ) using 1
        simp
      have hc := hd.hasFDerivAt.comp (x, y) (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
      refine hc.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp [gx_f, mul_comm]
    have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ Real.sin p.2)
        ((innerSL ℝ (gy_f x y)).comp (.snd ℝ ℝ ℝ)) (x, y) := by
      have hd : HasDerivAt Real.sin (Real.cos y) y := by simpa using (hasDerivAt_id' y).sin
      have hc := hd.hasFDerivAt.comp (x, y) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      refine hc.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp [gy_f]
    exact hfst.add hsnd
  have hgy_g_fd : ∀ x y, HasFDerivAt (fun p : ℝ × ℝ ↦ gy_g p.1 p.2)
      ((K x y).comp (.fst ℝ ℝ ℝ) + (H x y).comp (.snd ℝ ℝ ℝ)) (x, y) := fun x y ↦ by
    have hfst : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) ((K x y).comp (.fst ℝ ℝ ℝ)) (x, y) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have hsnd : HasFDerivAt (fun p : ℝ × ℝ ↦ 2 * p.2 - Real.sin p.2)
        ((H x y).comp (.snd ℝ ℝ ℝ)) (x, y) := by
      have hd : HasDerivAt (fun t : ℝ ↦ 2 * t - Real.sin t) (2 - Real.cos y) y := by
        have h1 : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 y := by
          simpa using (hasDerivAt_id' y).const_mul 2
        have h2 : HasDerivAt Real.sin (Real.cos y) y := by simpa using (hasDerivAt_id' y).sin
        exact h1.sub h2
      have hc := hd.hasFDerivAt.comp (x, y) (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt
      refine hc.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      rintro ⟨u, v⟩
      simp [H, mul_comm]
    exact (hsnd.add hfst).congr_fderiv (add_comm _ _)
  have hgy_f_bd : ∀ x, ‖gy_f x (yStar x)‖ ≤ 1 := fun x ↦ by
    simpa [gy_f, Real.norm_eq_abs] using Real.abs_cos_le_one (yStar x)
  have hgx_f_lip : ∀ x₁ y₁ x₂ y₂,
      ‖gx_f x₁ y₁ - gx_f x₂ y₂‖ ≤ 1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
    fun x₁ y₁ x₂ y₂ ↦ by
      rw [one_mul]
      simpa only [gx_f, prodL2_norm_eq_sqrt] using norm_fst_le_prodL2 (x₁ - x₂) (y₁ - y₂)
  have hgy_f_lip : ∀ x₁ y₁ x₂ y₂,
      ‖gy_f x₁ y₁ - gy_f x₂ y₂‖ ≤ 1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
    fun x₁ y₁ x₂ y₂ ↦ by
      rw [one_mul]
      have hcos : ‖Real.cos y₁ - Real.cos y₂‖ ≤ ‖y₁ - y₂‖ := Real.abs_cos_sub_cos_le y₁ y₂
      have hsnd : ‖y₁ - y₂‖ ≤ Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
        simpa only [prodL2_norm_eq_sqrt] using norm_snd_le_prodL2 (x₁ - x₂) (y₁ - y₂)
      exact hcos.trans hsnd
  have hgy_g_lip : ∀ x₁ y₁ x₂ y₂,
      ‖gy_g x₁ y₁ - gy_g x₂ y₂‖ ≤ 4 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
    fun x₁ y₁ x₂ y₂ ↦ by
      have hdiff : gy_g x₁ y₁ - gy_g x₂ y₂ =
          (x₁ - x₂) + 2 * (y₁ - y₂) - (Real.sin y₁ - Real.sin y₂) := by
        simp only [gy_g]; ring
      have htri : |gy_g x₁ y₁ - gy_g x₂ y₂| ≤ |x₁ - x₂| + 3 * |y₁ - y₂| := by
        rw [hdiff]
        have hsin := Real.abs_sin_sub_sin_le y₁ y₂
        have h1 : |(x₁ - x₂) + 2 * (y₁ - y₂) - (Real.sin y₁ - Real.sin y₂)| ≤
            |(x₁ - x₂) + 2 * (y₁ - y₂)| + |Real.sin y₁ - Real.sin y₂| := by
          simpa only [sub_eq_add_neg, abs_neg] using
            abs_add_le ((x₁ - x₂) + 2 * (y₁ - y₂)) (-(Real.sin y₁ - Real.sin y₂))
        have h2 : |(x₁ - x₂) + 2 * (y₁ - y₂)| ≤ |x₁ - x₂| + 2 * |y₁ - y₂| := by
          calc |(x₁ - x₂) + 2 * (y₁ - y₂)| ≤ |x₁ - x₂| + |2 * (y₁ - y₂)| := abs_add_le _ _
          _ = |x₁ - x₂| + 2 * |y₁ - y₂| := by
                rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        linarith
      have hsq : (|x₁ - x₂| + 3 * |y₁ - y₂|) ^ 2 ≤ 16 * ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
        have hxsq : |x₁ - x₂| ^ 2 = (x₁ - x₂) ^ 2 := sq_abs _
        have hysq : |y₁ - y₂| ^ 2 = (y₁ - y₂) ^ 2 := sq_abs _
        nlinarith [sq_nonneg (3 * |x₁ - x₂| - |y₁ - y₂|)]
      rw [Real.norm_eq_abs]
      refine htri.trans ?_
      rw [← Real.sqrt_sq (by positivity : 0 ≤ |x₁ - x₂| + 3 * |y₁ - y₂|)]
      calc
        Real.sqrt ((|x₁ - x₂| + 3 * |y₁ - y₂|) ^ 2)
            ≤ Real.sqrt (4 ^ 2 * (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2)) := by
              refine Real.sqrt_le_sqrt ?_
              simpa [Real.norm_eq_abs, sq_abs] using by linarith
        _ = 4 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
              rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  have hK_lip : ∀ x₁ y₁ x₂ y₂,
      ‖K x₁ y₁ - K x₂ y₂‖ ≤ 1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := fun _ _ _ _ ↦ by
    simp only [K, sub_self, norm_zero, one_mul]
    positivity
  have hH_lip : ∀ x₁ y₁ x₂ y₂,
      ‖H x₁ y₁ - H x₂ y₂‖ ≤ 1 * Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) :=
    fun x₁ y₁ x₂ y₂ ↦ by
      have hsub : H x₁ y₁ - H x₂ y₂ =
          (Real.cos y₂ - Real.cos y₁) • ContinuousLinearMap.id ℝ ℝ := by
        apply ContinuousLinearMap.ext
        intro v
        simp [H]
        ring
      rw [hsub, norm_smul, ContinuousLinearMap.norm_id, mul_one, Real.norm_eq_abs, one_mul]
      have hcos : |Real.cos y₂ - Real.cos y₁| ≤ |y₁ - y₂| := by
        rw [abs_sub_comm]
        exact Real.abs_cos_sub_cos_le y₁ y₂
      have hsnd : ‖y₁ - y₂‖ ≤ Real.sqrt (‖x₁ - x₂‖ ^ 2 + ‖y₁ - y₂‖ ^ 2) := by
        simpa only [prodL2_norm_eq_sqrt] using norm_snd_le_prodL2 (x₁ - x₂) (y₁ - y₂)
      simpa only [Real.norm_eq_abs] using hcos.trans hsnd
  have hcoer0 : ∀ v : ℝ, (1 : ℝ) * ‖v‖ ^ 2 ≤ ⟪H 0 (yStar 0) v, v⟫_ℝ := fun v ↦ by
    simp [H, hy0, Real.norm_eq_abs, sq_abs]
    nlinarith
  have haux0 : hypergradAux gy_f H yStar 0 = 1 := by
    rw [hypergradAux_apply, hy0]
    have hH0 : H 0 0 = 1 := by
      apply ContinuousLinearMap.ext
      intro v
      simp [H]
      norm_num
    simp [hH0, gy_f]
  have hgrad0 : hypergradient gx_f gy_f K H yStar 0 = -1 := by
    rw [hypergradient_apply, hypergradAuxPoint_apply, haux0, hy0]
    have hKadj : (K 0 0).adjoint = ContinuousLinearMap.id ℝ ℝ := by
      simp [K, ContinuousLinearMap.adjoint_id]
    simp [gx_f, hKadj]
  have haux_bd : ∀ x, ‖hypergradAux gy_f H yStar x‖ ≤ 1 / 1 := fun x ↦ by
    have hH_slice : HasFDerivAt (gy_g x) (H x (yStar x)) (yStar x) := by
      have hc := (hgy_g_fd x (yStar x)).comp (yStar x)
        (hasFDerivAt_prodMk_right (𝕜 := ℝ) x (yStar x))
      refine hc.congr_fderiv ?_
      apply ContinuousLinearMap.ext
      intro w
      simp
    have hcoer := coercive_hessian_of_strongConvexOn (hg_conv x) (hg_grad x) hH_slice
    exact norm_hypergradAux_le zero_lt_one hcoer (hgy_f_bd x)
  have hsmooth := hasLipschitzGrad_hypergradient (f := f) (gx_f := gx_f) (gy_f := gy_f)
    (g := g) (gy_g := gy_g) (K := K) (H := H) (yStar := yStar)
    zero_lt_one zero_le_one zero_le_one (by norm_num) zero_le_one
    hg_conv hg_grad hmin hf_fd hgy_g_fd hgy_f_bd hgx_f_lip hgy_f_lip hgy_g_lip hK_lip hH_lip
  exact ⟨zero_lt_one, by norm_num, yStar, hmin, hy0, haux0, hgrad0, haux_bd, hsmooth⟩

end Witness

end Optimization.Bilevel

end
