module

public import PaperLib.Geometry.Discrete.PolynomialPartitionCore.SurfaceNonFlatness

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Rolle
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.MvPolynomial.Jacobian

/-!
# Implicit Surface Hessian, Discriminant, and Pseudo-Remainder Identities

This module defines the tangential quadratic discriminant `twoLineDiscriminant` and the
symmetric quadratic-divides-cubic pseudo-remainder `quadDivCubicRem`, and establishes the
algebraic, coordinate-swap, and implicit-graph Hessian formulas used in the asymptotic ruling
analysis of real algebraic surfaces:
1. `twoLineDiscriminant` and `quadDivCubicRem` with `_def`, `@[simp, grind =]` evaluation/component
   APIs, and total-degree bounds.
2. `quadratic_cubic_root_identity`: exact elimination identity showing that when `q₂ ≠ 0`, common
   roots of `Q₂` and `quadDivCubicRem` force `Q₃(1, λ) = 0`.
3. `eval_tangentForms_swap01`: coordinate-swap symmetry between `0 ↔ 1`.
4. `implicit_graph_fderiv_and_quad_formulas` and `not_forall_varphi_xx_yy_zero`: explicit
   Hessian relations on a local `C⁴` implicit graph `x₂ = φ(x₀, x₁)`.
-/

public section

namespace PaperLib.PlanarIncidence.PolynomialPartitionCore

open Finset Filter Metric Set
open scoped ContDiff Topology

private lemma hasDerivAt_fin2 {f₀ f₁ : ℝ → ℝ} {d₀ d₁ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s]) ![d₀, d₁] t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s j ↦ ![f₀, f₁] j s)
      (ContinuousLinearMap.pi ![ContinuousLinearMap.toSpanSingleton ℝ d₀,
        ContinuousLinearMap.toSpanSingleton ℝ d₁]) t :=
    hasFDerivAt_pi.mpr fun j ↦ by
      fin_cases j
      · simpa using h₀.hasFDerivAt
      · simpa using h₁.hasFDerivAt
  convert hpi using 1
  · ext s j; fin_cases j <;> rfl
  · ext x; fin_cases x <;> simp

private lemma hasDerivAt_fin3 {f₀ f₁ f₂ : ℝ → ℝ} {d₀ d₁ d₂ t : ℝ}
    (h₀ : HasDerivAt f₀ d₀ t) (h₁ : HasDerivAt f₁ d₁ t) (h₂ : HasDerivAt f₂ d₂ t) :
    HasDerivAt (fun s ↦ ![f₀ s, f₁ s, f₂ s]) ![d₀, d₁, d₂] t := by
  rw [hasDerivAt_iff_hasFDerivAt]
  have hpi : HasFDerivAt (fun s j ↦ ![f₀, f₁, f₂] j s)
      (ContinuousLinearMap.pi ![ContinuousLinearMap.toSpanSingleton ℝ d₀,
        ContinuousLinearMap.toSpanSingleton ℝ d₁,
        ContinuousLinearMap.toSpanSingleton ℝ d₂]) t :=
    hasFDerivAt_pi.mpr fun j ↦ by
      fin_cases j
      · simpa using h₀.hasFDerivAt
      · simpa using h₁.hasFDerivAt
      · simpa using h₂.hasFDerivAt
  convert hpi using 1
  · ext s j; fin_cases j <;> rfl
  · ext x; fin_cases x <;> simp

/-- The discriminant `B₂² - 4 A₂ C₂` of the tangential quadratic form `tangentQuadForm P`. -/
noncomputable def twoLineDiscriminant {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 3) R) : MvPolynomial (Fin 3) R :=
  tangentQuadForm P 1 ^ 2 - 4 * tangentQuadForm P 0 * tangentQuadForm P 2

/-- Definitional expansion of `twoLineDiscriminant`. -/
theorem twoLineDiscriminant_def {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    twoLineDiscriminant P =
      tangentQuadForm P 1 ^ 2 - 4 * tangentQuadForm P 0 * tangentQuadForm P 2 := by
  unfold twoLineDiscriminant; rfl

/-- Evaluation of `twoLineDiscriminant` at `x`. -/
@[simp, grind =]
theorem eval_twoLineDiscriminant {R : Type*} [CommRing R] (x : Fin 3 → R)
    (P : MvPolynomial (Fin 3) R) :
    MvPolynomial.eval x (twoLineDiscriminant P) =
      MvPolynomial.eval x (tangentQuadForm P 1) ^ 2 -
        4 * MvPolynomial.eval x (tangentQuadForm P 0) *
          MvPolynomial.eval x (tangentQuadForm P 2) := by
  rw [twoLineDiscriminant_def]
  simp only [map_sub, map_pow, map_mul, map_ofNat]

/-- Total degree bound for `twoLineDiscriminant`. -/
theorem totalDegree_twoLineDiscriminant_le {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 3) R) :
    (twoLineDiscriminant P).totalDegree ≤ 6 * P.totalDegree := by
  rw [twoLineDiscriminant_def]
  refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
  · refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    have h1 := totalDegree_tangentQuadForm_le P 1
    omega
  · refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    refine le_trans (add_le_add (MvPolynomial.totalDegree_mul _ _)
      (totalDegree_tangentQuadForm_le P 2)) ?_
    have h4 : ((4 : MvPolynomial (Fin 3) R)).totalDegree = 0 := by
      rw [← map_ofNat MvPolynomial.C 4, MvPolynomial.totalDegree_C]
    have h0 := totalDegree_tangentQuadForm_le P 0
    have h2 := totalDegree_tangentQuadForm_le P 2
    rw [h4, zero_add] at *
    omega

/-- Two symmetric bidegree-`(2, 1)` pseudo-remainder conditions encoding `Q₂ ∣ Q₃` for the
tangential quadratic and cubic forms of `P`. -/
noncomputable def quadDivCubicRem {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 3) R) : Fin 2 → MvPolynomial (Fin 3) R :=
  let q := tangentQuadForm P
  let c := tangentCubicForm P
  ![(q 1 ^ 2 - q 0 * q 2 + q 2 ^ 2) * c 0 - q 0 * q 1 * c 1 +
      (q 0 ^ 2 - q 0 * q 2) * c 2 + q 0 * q 1 * c 3,
    q 1 * q 2 * c 0 + (q 2 ^ 2 - q 0 * q 2) * c 1 - q 1 * q 2 * c 2 +
      (q 0 ^ 2 + q 1 ^ 2 - q 0 * q 2) * c 3]

/-- Definitional expansion of `quadDivCubicRem`. -/
theorem quadDivCubicRem_def {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    quadDivCubicRem P =
      ![(tangentQuadForm P 1 ^ 2 - tangentQuadForm P 0 * tangentQuadForm P 2 +
          tangentQuadForm P 2 ^ 2) * tangentCubicForm P 0 -
          tangentQuadForm P 0 * tangentQuadForm P 1 * tangentCubicForm P 1 +
          (tangentQuadForm P 0 ^ 2 - tangentQuadForm P 0 * tangentQuadForm P 2) *
            tangentCubicForm P 2 +
          tangentQuadForm P 0 * tangentQuadForm P 1 * tangentCubicForm P 3,
        tangentQuadForm P 1 * tangentQuadForm P 2 * tangentCubicForm P 0 +
          (tangentQuadForm P 2 ^ 2 - tangentQuadForm P 0 * tangentQuadForm P 2) *
            tangentCubicForm P 1 -
          tangentQuadForm P 1 * tangentQuadForm P 2 * tangentCubicForm P 2 +
          (tangentQuadForm P 0 ^ 2 + tangentQuadForm P 1 ^ 2 -
            tangentQuadForm P 0 * tangentQuadForm P 2) * tangentCubicForm P 3] := by
  unfold quadDivCubicRem; rfl

/-- Zeroth component of `quadDivCubicRem`. -/
@[simp, grind =]
theorem quadDivCubicRem_zero {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    quadDivCubicRem P 0 =
      (tangentQuadForm P 1 ^ 2 - tangentQuadForm P 0 * tangentQuadForm P 2 +
          tangentQuadForm P 2 ^ 2) * tangentCubicForm P 0 -
        tangentQuadForm P 0 * tangentQuadForm P 1 * tangentCubicForm P 1 +
        (tangentQuadForm P 0 ^ 2 - tangentQuadForm P 0 * tangentQuadForm P 2) *
          tangentCubicForm P 2 +
        tangentQuadForm P 0 * tangentQuadForm P 1 * tangentCubicForm P 3 := by
  rw [quadDivCubicRem_def]; rfl

/-- First component of `quadDivCubicRem`. -/
@[simp, grind =]
theorem quadDivCubicRem_one {R : Type*} [CommRing R] (P : MvPolynomial (Fin 3) R) :
    quadDivCubicRem P 1 =
      tangentQuadForm P 1 * tangentQuadForm P 2 * tangentCubicForm P 0 +
        (tangentQuadForm P 2 ^ 2 - tangentQuadForm P 0 * tangentQuadForm P 2) *
          tangentCubicForm P 1 -
        tangentQuadForm P 1 * tangentQuadForm P 2 * tangentCubicForm P 2 +
        (tangentQuadForm P 0 ^ 2 + tangentQuadForm P 1 ^ 2 -
          tangentQuadForm P 0 * tangentQuadForm P 2) * tangentCubicForm P 3 := by
  rw [quadDivCubicRem_def]; rfl

/-- Total degree bound for `quadDivCubicRem`. -/
theorem totalDegree_quadDivCubicRem_le {R : Type*} [CommRing R]
    (P : MvPolynomial (Fin 3) R) (k : Fin 2) :
    (quadDivCubicRem P k).totalDegree ≤ 10 * P.totalDegree := by
  have hq (i : Fin 3) : (tangentQuadForm P i).totalDegree ≤ 3 * P.totalDegree :=
    totalDegree_tangentQuadForm_le P i
  have hc (j : Fin 4) : (tangentCubicForm P j).totalDegree ≤ 4 * P.totalDegree :=
    totalDegree_tangentCubicForm_le P j
  have hq2 (i j : Fin 3) :
      (tangentQuadForm P i * tangentQuadForm P j).totalDegree ≤ 6 * P.totalDegree :=
    (MvPolynomial.totalDegree_mul _ _).trans (by have := hq i; have := hq j; omega)
  have hqp (i : Fin 3) : (tangentQuadForm P i ^ 2).totalDegree ≤ 6 * P.totalDegree :=
    (MvPolynomial.totalDegree_pow _ _).trans (by have := hq i; omega)
  have hterm (A : MvPolynomial (Fin 3) R) (hA : A.totalDegree ≤ 6 * P.totalDegree) (j : Fin 4) :
      (A * tangentCubicForm P j).totalDegree ≤ 10 * P.totalDegree :=
    (MvPolynomial.totalDegree_mul _ _).trans (by have := hc j; omega)
  fin_cases k
  · dsimp; rw [quadDivCubicRem_zero]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hterm _ (hq2 0 1) 3))
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hterm _ (hq2 0 1) 1))
      refine hterm _ ((MvPolynomial.totalDegree_add _ _).trans (max_le ?_ (hqp 2))) 0
      exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (hqp 1) (hq2 0 2))
    · exact hterm _ ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hqp 0) (hq2 0 2))) 2
  · dsimp; rw [quadDivCubicRem_one]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ?_)
    · refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hterm _ (hq2 1 2) 2))
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le (hterm _ (hq2 1 2) 0) ?_)
      exact hterm _ ((MvPolynomial.totalDegree_sub _ _).trans (max_le (hqp 2) (hq2 0 2))) 1
    · refine hterm _ ((MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ (hq2 0 2))) 3
      exact (MvPolynomial.totalDegree_add _ _).trans (max_le (hqp 0) (hqp 1))

/-- Whenever `eval x (pderiv 2 P) = 0`, `twoLineDiscriminant P` vanishes at `x`. -/
theorem eval_twoLineDiscriminant_eq_zero_of_pderiv_two_eq_zero
    {P : MvPolynomial (Fin 3) ℝ} {x : Fin 3 → ℝ}
    (hp2 : MvPolynomial.eval x (MvPolynomial.pderiv 2 P) = 0) :
    MvPolynomial.eval x (twoLineDiscriminant P) = 0 := by
  rw [eval_twoLineDiscriminant, tangentQuadForm_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Fin.sum_univ_three,
    tanVecOne_def, tanVecTwo_def, map_add, map_mul, map_neg, hp2, zero_mul, mul_zero,
    zero_add, add_zero]
  ring

/-- Algebraic elimination lemma: if `q₂ ≠ 0`, `q₀ + q₁ l + q₂ l² = 0`, and both pseudo-remainder
expressions vanish, then `c₀ + c₁ l + c₂ l² + c₃ l³ = 0`. -/
theorem quadratic_cubic_root_identity (q₀ q₁ q₂ c₀ c₁ c₂ c₃ l : ℝ)
    (hq : q₀ + q₁ * l + q₂ * l ^ 2 = 0)
    (he0 : (q₁ ^ 2 - q₀ * q₂ + q₂ ^ 2) * c₀ - q₀ * q₁ * c₁ +
      (q₀ ^ 2 - q₀ * q₂) * c₂ + q₀ * q₁ * c₃ = 0)
    (he1 : q₁ * q₂ * c₀ + (q₂ ^ 2 - q₀ * q₂) * c₁ - q₁ * q₂ * c₂ +
      (q₀ ^ 2 + q₁ ^ 2 - q₀ * q₂) * c₃ = 0)
    (hq2 : q₂ ≠ 0) :
    c₀ + c₁ * l + c₂ * l ^ 2 + c₃ * l ^ 3 = 0 := by
  by_cases hl : l = 0
  · subst hl
    have hq0 : q₀ = 0 := by simpa using hq
    rw [hq0] at he0
    have h12 : q₁ ^ 2 + q₂ ^ 2 ≠ 0 := fun h ↦ hq2 (by nlinarith [sq_nonneg q₁, sq_nonneg q₂])
    have hc0 : (q₁ ^ 2 + q₂ ^ 2) * c₀ = 0 := by linear_combination he0
    simpa using (mul_eq_zero.mp hc0).resolve_left h12
  · have hpos : 0 < q₂ ^ 2 * l ^ 2 + q₀ ^ 2 := by positivity
    have hid : l ^ 2 * (((q₁ ^ 2 - q₀ * q₂ + q₂ ^ 2) * c₀ - q₀ * q₁ * c₁ +
          (q₀ ^ 2 - q₀ * q₂) * c₂ + q₀ * q₁ * c₃) +
        (q₁ * q₂ * c₀ + (q₂ ^ 2 - q₀ * q₂) * c₁ - q₁ * q₂ * c₂ +
          (q₀ ^ 2 + q₁ ^ 2 - q₀ * q₂) * c₃) * l) -
        (q₂ ^ 2 * l ^ 2 + q₀ ^ 2) * (c₀ + c₁ * l + c₂ * l ^ 2 + c₃ * l ^ 3) =
        (q₀ + q₁ * l + q₂ * l ^ 2) *
          ((q₁ * l - q₀) * c₀ - q₀ * l * c₁ - q₂ * l ^ 2 * c₂ +
            (q₁ * l ^ 2 - q₂ * l ^ 3) * c₃) := by ring
    rw [hq, he0, he1, zero_mul, add_zero, mul_zero, zero_sub, zero_mul, neg_eq_zero] at hid
    exact (mul_eq_zero.mp hid).resolve_left hpos.ne'

/-- Coordinate-swap `0 ↔ 1` symmetry of `tangentQuadForm` and `tangentCubicForm`. -/
theorem eval_tangentForms_swap01 (P : MvPolynomial (Fin 3) ℝ) (x : Fin 3 → ℝ) :
    let σ := Equiv.swap (0 : Fin 3) 1
    let P' := MvPolynomial.rename σ P
    let y := x ∘ σ
    (MvPolynomial.eval y (tangentQuadForm P' 0) = MvPolynomial.eval x (tangentQuadForm P 2) ∧
      MvPolynomial.eval y (tangentQuadForm P' 1) = MvPolynomial.eval x (tangentQuadForm P 1) ∧
      MvPolynomial.eval y (tangentQuadForm P' 2) = MvPolynomial.eval x (tangentQuadForm P 0)) ∧
    (MvPolynomial.eval y (tangentCubicForm P' 0) = MvPolynomial.eval x (tangentCubicForm P 3) ∧
      MvPolynomial.eval y (tangentCubicForm P' 1) = MvPolynomial.eval x (tangentCubicForm P 2) ∧
      MvPolynomial.eval y (tangentCubicForm P' 2) = MvPolynomial.eval x (tangentCubicForm P 1) ∧
      MvPolynomial.eval y (tangentCubicForm P' 3) =
        MvPolynomial.eval x (tangentCubicForm P 0)) := by
  intro σ P' y
  have hcomp : y ∘ σ = x := by ext i; simp [y, σ]
  have hp1 (i : Fin 3) : MvPolynomial.eval y (MvPolynomial.pderiv i P') =
      MvPolynomial.eval x (MvPolynomial.pderiv (σ i) P) := by
    have h1 := MvPolynomial.pderiv_rename σ.injective (σ i) P
    rw [show σ (σ i) = i by simp [σ]] at h1
    rw [h1, MvPolynomial.eval_rename, hcomp]
  have hp2 (i j : Fin 3) :
      MvPolynomial.eval y (MvPolynomial.pderiv i (MvPolynomial.pderiv j P')) =
        MvPolynomial.eval x (MvPolynomial.pderiv (σ i) (MvPolynomial.pderiv (σ j) P)) := by
    have h1 := MvPolynomial.pderiv_rename σ.injective (σ j) P
    have h2 := MvPolynomial.pderiv_rename σ.injective (σ i) (MvPolynomial.pderiv (σ j) P)
    rw [show σ (σ j) = j by simp [σ]] at h1
    rw [show σ (σ i) = i by simp [σ]] at h2
    rw [← h1] at h2
    rw [h2, MvPolynomial.eval_rename, hcomp]
  have hp3 (i j k : Fin 3) :
      MvPolynomial.eval y
          (MvPolynomial.pderiv i (MvPolynomial.pderiv j (MvPolynomial.pderiv k P'))) =
        MvPolynomial.eval x
          (MvPolynomial.pderiv (σ i)
            (MvPolynomial.pderiv (σ j) (MvPolynomial.pderiv (σ k) P))) := by
    have h1 := MvPolynomial.pderiv_rename σ.injective (σ k) P
    have h2 := MvPolynomial.pderiv_rename σ.injective (σ j) (MvPolynomial.pderiv (σ k) P)
    have h3 := MvPolynomial.pderiv_rename σ.injective (σ i)
      (MvPolynomial.pderiv (σ j) (MvPolynomial.pderiv (σ k) P))
    rw [show σ (σ k) = k by simp [σ]] at h1
    rw [show σ (σ j) = j by simp [σ]] at h2
    rw [show σ (σ i) = i by simp [σ]] at h3
    rw [← h1] at h2; rw [← h2] at h3
    rw [h3, MvPolynomial.eval_rename, hcomp]
  have hσ0 : σ 0 = 1 := rfl
  have hσ1 : σ 1 = 0 := rfl
  have hσ2 : σ 2 = 2 := rfl
  have hq_ev (w₁ w₂ : ℝ) :
      MvPolynomial.eval y (tangentQuadForm P' 0) * w₁ ^ 2 +
        MvPolynomial.eval y (tangentQuadForm P' 1) * w₁ * w₂ +
        MvPolynomial.eval y (tangentQuadForm P' 2) * w₂ ^ 2 =
      MvPolynomial.eval x (tangentQuadForm P 0) * w₂ ^ 2 +
        MvPolynomial.eval x (tangentQuadForm P 1) * w₂ * w₁ +
        MvPolynomial.eval x (tangentQuadForm P 2) * w₁ ^ 2 := by
    rw [eval_tangentQuadForm, eval_tangentQuadForm]
    simp only [dirDeriv_def, map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
      zero_add, map_mul, MvPolynomial.eval_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tanVecOne_def, tanVecTwo_def]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_neg, map_zero, hp1, hp2, hσ0, hσ1, hσ2]
    ring
  have hc_ev (w₁ w₂ : ℝ) :
      MvPolynomial.eval y (tangentCubicForm P' 0) * w₁ ^ 3 +
        MvPolynomial.eval y (tangentCubicForm P' 1) * w₁ ^ 2 * w₂ +
        MvPolynomial.eval y (tangentCubicForm P' 2) * w₁ * w₂ ^ 2 +
        MvPolynomial.eval y (tangentCubicForm P' 3) * w₂ ^ 3 =
      MvPolynomial.eval x (tangentCubicForm P 0) * w₂ ^ 3 +
        MvPolynomial.eval x (tangentCubicForm P 1) * w₂ ^ 2 * w₁ +
        MvPolynomial.eval x (tangentCubicForm P 2) * w₂ * w₁ ^ 2 +
        MvPolynomial.eval x (tangentCubicForm P 3) * w₁ ^ 3 := by
    rw [eval_tangentCubicForm, eval_tangentCubicForm]
    simp only [dirDeriv_def, map_sum, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C, zero_mul,
      zero_add, map_mul, MvPolynomial.eval_C, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      tanVecOne_def, tanVecTwo_def]
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      map_neg, map_zero, hp1, hp3, hσ0, hσ1, hσ2]
    ring
  have h10 := hq_ev 1 0; have h01 := hq_ev 0 1; have h11 := hq_ev 1 1
  have hc10 := hc_ev 1 0; have hc01 := hc_ev 0 1
  have hc11 := hc_ev 1 1; have hc1m := hc_ev 1 (-1)
  refine ⟨⟨by linarith, by linarith, by linarith⟩,
    ⟨by linarith, by linarith, by linarith, by linarith⟩⟩

/-- Polynomial evaluation `x ↦ eval x P` is `Cⁿ` for all `n : ℕ∞ω`. -/
theorem mvPoly_contDiff_eval (P : MvPolynomial (Fin 3) ℝ) (n : ℕ∞ω) :
    ContDiff ℝ n (fun x : Fin 3 → ℝ ↦ MvPolynomial.eval x P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | mul_X p i hp =>
    have hxi : ContDiff ℝ n (fun x : Fin 3 → ℝ ↦ x i) :=
      contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) i
    have heq : (fun x : Fin 3 → ℝ ↦ MvPolynomial.eval x (p * MvPolynomial.X i)) =
        fun x ↦ MvPolynomial.eval x p * x i := by ext x; simp
    rw [heq]; exact hp.mul hxi

/-- Local uniqueness of the implicit surface graph: near `![u₁ 0, u₁ 1, φ u₁]`, every zero of `P`
satisfies `x 2 = φ ![x 0, x 1]`. -/
theorem implicit_graph_uniqueness_near {P : MvPolynomial (Fin 3) ℝ}
    {u₁ : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ_cont : ContinuousOn φ (Metric.ball u₁ r))
    (hφP : ∀ u ∈ Metric.ball u₁ r, MvPolynomial.eval ![u 0, u 1, φ u] P = 0)
    (hφp2 : ∀ u ∈ Metric.ball u₁ r,
      MvPolynomial.eval ![u 0, u 1, φ u] (MvPolynomial.pderiv 2 P) ≠ 0) :
    ∀ᶠ x in 𝓝 (![u₁ 0, u₁ 1, φ u₁] : Fin 3 → ℝ),
      MvPolynomial.eval x P = 0 → x 2 = φ ![x 0, x 1] := by
  let x₁ : Fin 3 → ℝ := ![u₁ 0, u₁ 1, φ u₁]
  have hp2_ne : MvPolynomial.eval x₁ (MvPolynomial.pderiv 2 P) ≠ 0 := by
    simpa [x₁] using hφp2 u₁ (Metric.mem_ball_self hr)
  have hp2_nhds : ∀ᶠ x in 𝓝 x₁, MvPolynomial.eval x (MvPolynomial.pderiv 2 P) ≠ 0 :=
    ((mvPoly_contDiff_eval (MvPolynomial.pderiv 2 P) 0).continuous.continuousAt).eventually_ne
      hp2_ne
  obtain ⟨δ, hδ, hδ_ball⟩ := Metric.eventually_nhds_iff_ball.mp hp2_nhds
  let η := min r δ
  have hη : 0 < η := lt_min hr hδ
  have hφ_at : ContinuousAt φ u₁ := hφ_cont.continuousAt (Metric.ball_mem_nhds u₁ hr)
  have hbox_φ : ∀ᶠ x in 𝓝 x₁, |φ ![x 0, x 1] - x₁ 2| < η := by
    have hmap : ContinuousAt (fun x : Fin 3 → ℝ ↦ ![x 0, x 1]) x₁ :=
      continuousAt_pi.mpr fun j ↦ by fin_cases j <;> exact (continuous_apply _).continuousAt
    have hx1_eq : (fun x : Fin 3 → ℝ ↦ ![x 0, x 1]) x₁ = u₁ := by
      ext j; fin_cases j <;> simp [x₁]
    have hlim : ContinuousAt (fun x : Fin 3 → ℝ ↦ φ ![x 0, x 1]) x₁ := hφ_at.comp_of_eq hmap hx1_eq
    have hx2_eq : φ ![x₁ 0, x₁ 1] - x₁ 2 = 0 := by
      rw [show (![x₁ 0, x₁ 1] : Fin 2 → ℝ) = u₁ from hx1_eq]; simp [x₁]
    have hlim_sub : Tendsto (fun x : Fin 3 → ℝ ↦ φ ![x 0, x 1] - x₁ 2) (𝓝 x₁) (𝓝 0) := by
      simpa [hx2_eq] using hlim.sub_const (x₁ 2)
    exact (hlim_sub.eventually (Metric.ball_mem_nhds 0 hη)).mono fun x hx ↦ by
      simpa [Real.dist_eq] using hx
  have hball_x : ∀ᶠ x in 𝓝 x₁, x ∈ Metric.ball x₁ η := Metric.ball_mem_nhds x₁ hη
  filter_upwards [hball_x, hbox_φ] with x hx hφx hxP
  have hu_mem : ![x 0, x 1] ∈ Metric.ball u₁ r := by
    rw [Metric.mem_ball, dist_pi_lt_iff hr]
    intro j
    rw [Metric.mem_ball, dist_pi_lt_iff hη] at hx
    fin_cases j <;> exact (hx _).trans_le (min_le_left _ _)
  by_contra hne
  let a := min (x 2) (φ ![x 0, x 1])
  let b := max (x 2) (φ ![x 0, x 1])
  have hab : a < b := lt_of_le_of_ne (min_le_max) (by
    rcases le_total (x 2) (φ ![x 0, x 1]) with h | h
    · simpa [a, b, min_eq_left h, max_eq_right h] using hne
    · simpa [a, b, min_eq_right h, max_eq_left h] using Ne.symm hne)
  let g : ℝ → ℝ := fun t ↦ MvPolynomial.eval ![x 0, x 1, t] P
  have hg_cont : ContinuousOn g (Icc a b) := by
    refine ((mvPoly_contDiff_eval P 0).continuous.comp ?_).continuousOn
    refine continuous_pi fun j ↦ ?_
    fin_cases j <;> [exact continuous_const; exact continuous_const; exact continuous_id]
  have hφ_z : MvPolynomial.eval ![x 0, x 1, φ ![x 0, x 1]] P = 0 := by
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one] using hφP ![x 0, x 1] hu_mem
  have hg_ab : g a = g b := by
    rcases le_total (x 2) (φ ![x 0, x 1]) with h | h
    · simp only [g, a, b, min_eq_left h, max_eq_right h]
      rw [show ![x 0, x 1, x 2] = x by ext j; fin_cases j <;> rfl, hxP, hφ_z]
    · simp only [g, a, b, min_eq_right h, max_eq_left h]
      rw [hφ_z, show ![x 0, x 1, x 2] = x by ext j; fin_cases j <;> rfl, hxP]
  obtain ⟨ξ, hξ_mem, hξ_deriv⟩ := exists_hasDerivAt_eq_zero hab hg_cont hg_ab
    (f' := fun t ↦ MvPolynomial.eval ![x 0, x 1, t] (MvPolynomial.pderiv 2 P)) fun t _ ↦ by
      have hγ : HasDerivAt (fun s : ℝ ↦ (![x 0, x 1, s] : Fin 3 → ℝ)) ![0, 0, 1] t :=
        hasDerivAt_fin3 (hasDerivAt_const t (x 0)) (hasDerivAt_const t (x 1)) (hasDerivAt_id t)
      refine ((MvPolynomial.hasFDerivAt_eval P ![x 0, x 1, t]).comp_hasDerivAt t hγ).congr_deriv ?_
      simp [Fin.sum_univ_three]
  have hξ_ball : ![x 0, x 1, ξ] ∈ Metric.ball x₁ δ := by
    rw [Metric.mem_ball, dist_pi_lt_iff hδ]
    rw [Metric.mem_ball, dist_pi_lt_iff hη] at hx
    intro j
    fin_cases j
    · exact (hx 0).trans_le (min_le_right _ _)
    · exact (hx 1).trans_le (min_le_right _ _)
    · have h2 : |x 2 - x₁ 2| < η := hx 2
      have hξ1 : a < ξ := hξ_mem.1
      have hξ2 : ξ < b := hξ_mem.2
      dsimp only [a, b] at hξ1 hξ2
      simp only [Real.dist_eq] at h2 hφx ⊢
      have hm1 : |x 2 - x₁ 2| < δ := h2.trans_le (min_le_right _ _)
      have hm2 : |φ ![x 0, x 1] - x₁ 2| < δ := hφx.trans_le (min_le_right _ _)
      rw [abs_sub_lt_iff] at hm1 hm2 ⊢
      have hmax : max (x 2) (φ ![x 0, x 1]) < x₁ 2 + δ :=
        max_lt (by linarith) (by linarith)
      have hmin : x₁ 2 - δ < min (x 2) (φ ![x 0, x 1]) :=
        lt_min (by linarith) (by linarith)
      change ξ - x₁ 2 < δ ∧ x₁ 2 - ξ < δ
      exact ⟨by linarith, by linarith⟩
  exact hδ_ball _ hξ_ball hξ_deriv

/-- Explicit formulas relating first and second derivatives of an implicit graph `x₂ = φ(x₀, x₁)`
to `tangentQuadForm P` and `twoLineDiscriminant P`. -/
theorem implicit_graph_fderiv_and_quad_formulas {P : MvPolynomial (Fin 3) ℝ}
    {u₀ : Fin 2 → ℝ} {r : ℝ} (_hr : 0 < r) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ_cd : ContDiffOn ℝ 4 φ (Metric.ball u₀ r))
    (hφP : ∀ u ∈ Metric.ball u₀ r, MvPolynomial.eval ![u 0, u 1, φ u] P = 0)
    (hφp2 : ∀ u ∈ Metric.ball u₀ r,
      MvPolynomial.eval ![u 0, u 1, φ u] (MvPolynomial.pderiv 2 P) ≠ 0) :
    ∀ u ∈ Metric.ball u₀ r,
      let x : Fin 3 → ℝ := ![u 0, u 1, φ u]
      let g₀ := MvPolynomial.eval x (MvPolynomial.pderiv 0 P)
      let g₁ := MvPolynomial.eval x (MvPolynomial.pderiv 1 P)
      let g₂ := MvPolynomial.eval x (MvPolynomial.pderiv 2 P)
      let φ_x := fderiv ℝ φ u ![1, 0]
      let φ_y := fderiv ℝ φ u ![0, 1]
      let φ_xx := fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![1, 0]
      let φ_xy := fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![0, 1]
      let φ_yy := fderiv ℝ (fderiv ℝ φ) u ![0, 1] ![0, 1]
      (φ_x = -g₀ / g₂ ∧ φ_y = -g₁ / g₂) ∧
      (MvPolynomial.eval x (tangentQuadForm P 0) = -g₂ ^ 3 * φ_xx ∧
       MvPolynomial.eval x (tangentQuadForm P 1) = -2 * g₂ ^ 3 * φ_xy ∧
       MvPolynomial.eval x (tangentQuadForm P 2) = -g₂ ^ 3 * φ_yy ∧
       MvPolynomial.eval x (twoLineDiscriminant P) = 4 * g₂ ^ 6 * (φ_xy ^ 2 - φ_xx * φ_yy)) := by
  intro u hu x g₀ g₁ g₂ φ_x φ_y φ_xx φ_xy φ_yy
  have hg₂ : g₂ ≠ 0 := hφp2 u hu
  have hφ_cd_u : ContDiffAt ℝ 4 φ u := (hφ_cd u hu).contDiffAt (Metric.isOpen_ball.mem_nhds hu)
  have hfd_cd : ContDiffAt ℝ 3 (fderiv ℝ φ) u := hφ_cd_u.fderiv_right (m := 3) (by norm_num)
  have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) u := hfd_cd.differentiableAt (by simp)
  have hsymm : fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![0, 1] =
      fderiv ℝ (fderiv ℝ φ) u ![0, 1] ![1, 0] :=
    (hφ_cd_u.isSymmSndFDerivAt (by norm_num)).eq ![1, 0] ![0, 1]
  have hdir (h : Fin 2 → ℝ) :
      (h 0 * g₀ + h 1 * g₁ + fderiv ℝ φ u h * g₂ = 0) ∧
      (fderiv ℝ (fderiv ℝ φ) u h h * g₂ +
        ∑ i : Fin 3, ∑ j : Fin 3,
          ![h 0, h 1, fderiv ℝ φ u h] i * ![h 0, h 1, fderiv ℝ φ u h] j *
            MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) = 0) := by
    let γ (t : ℝ) : Fin 2 → ℝ := u + t • h
    let c (t : ℝ) : Fin 3 → ℝ := ![γ t 0, γ t 1, φ (γ t)]
    let c' (t : ℝ) : Fin 3 → ℝ := ![h 0, h 1, fderiv ℝ φ (γ t) h]
    have hγ_mem : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ∈ Metric.ball u₀ r := by
      have hcγ : ContinuousAt γ 0 :=
        continuousAt_const.add ((continuous_id.continuousAt).smul continuousAt_const)
      have h0 : γ 0 ∈ Metric.ball u₀ r := by simpa [γ] using hu
      exact hcγ.tendsto.eventually (Metric.isOpen_ball.mem_nhds h0)
    have hγ_der (t : ℝ) : HasDerivAt γ h t := by
      simpa [γ] using (hasDerivAt_id t |>.smul_const h).const_add u
    have hc_der : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt c (c' t) t := by
      filter_upwards [hγ_mem] with t ht
      have hφ_t : ContDiffAt ℝ 4 φ (γ t) :=
        (hφ_cd (γ t) ht).contDiffAt (Metric.isOpen_ball.mem_nhds ht)
      have hφ_comp : HasDerivAt (fun s ↦ φ (γ s)) (fderiv ℝ φ (γ t) h) t :=
        (hφ_t.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t (hγ_der t)
      convert hasDerivAt_fin3 (((hasDerivAt_id' t).mul_const (h 0)).const_add (u 0))
        (((hasDerivAt_id' t).mul_const (h 1)).const_add (u 1)) hφ_comp using 1
      ext j; fin_cases j <;> simp [c']
    have hg₁_ev : ∀ᶠ t in 𝓝 (0 : ℝ),
        (∑ i : Fin 3, c' t i * MvPolynomial.eval (c t) (MvPolynomial.pderiv i P)) = 0 := by
      have hcP_ev : ∀ᶠ t in 𝓝 (0 : ℝ), MvPolynomial.eval (c t) P = 0 := by
        filter_upwards [hγ_mem] with t ht; exact hφP (γ t) ht
      filter_upwards [hc_der, hcP_ev.eventually_nhds] with t ht hP_nhds
      have hd_eval : HasDerivAt (fun s ↦ MvPolynomial.eval (c s) P)
          (∑ i : Fin 3, c' t i * MvPolynomial.eval (c t) (MvPolynomial.pderiv i P)) t := by
        refine ((MvPolynomial.hasFDerivAt_eval P (c t)).comp_hasDerivAt t ht).congr_deriv ?_
        rw [sum_apply]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
      exact (HasDerivAt.deriv hd_eval).symm.trans
        (by rw [Filter.EventuallyEq.deriv_eq hP_nhds]; simp)
    have htan : (∑ i : Fin 3, c' 0 i * MvPolynomial.eval (c 0) (MvPolynomial.pderiv i P)) = 0 :=
      hg₁_ev.self_of_nhds
    have htan' : h 0 * g₀ + h 1 * g₁ + fderiv ℝ φ u h * g₂ = 0 := by
      simpa [c, γ, c', x, g₀, g₁, g₂, Fin.sum_univ_three] using htan
    have hγ0_eq : γ 0 = u := by simp [γ]
    have hc'2_der : HasDerivAt (fun t ↦ c' t 2) (fderiv ℝ (fderiv ℝ φ) u h h) 0 := by
      have hfd' : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) u) (γ 0) := by
        rw [hγ0_eq]; exact hfd_diff.hasFDerivAt
      have h1 : HasDerivAt (fun t ↦ fderiv ℝ φ (γ t)) (fderiv ℝ (fderiv ℝ φ) u h) 0 :=
        hfd'.comp_hasDerivAt 0 (hγ_der 0)
      exact (ContinuousLinearMap.apply ℝ ℝ h).hasFDerivAt.comp_hasDerivAt 0 h1
    have hc'i_der (i : Fin 3) : HasDerivAt (fun t ↦ c' t i)
        (![0, 0, fderiv ℝ (fderiv ℝ φ) u h h] i) 0 := by
      fin_cases i
      · simpa [c'] using hasDerivAt_const (0 : ℝ) (h 0)
      · simpa [c'] using hasDerivAt_const (0 : ℝ) (h 1)
      · simpa using hc'2_der
    have hpeval_der (i : Fin 3) : HasDerivAt
        (fun t ↦ MvPolynomial.eval (c t) (MvPolynomial.pderiv i P))
        (∑ j : Fin 3, c' 0 j * MvPolynomial.eval (c 0)
          (MvPolynomial.pderiv j (MvPolynomial.pderiv i P))) 0 := by
      refine ((MvPolynomial.hasFDerivAt_eval (MvPolynomial.pderiv i P) (c 0)).comp_hasDerivAt
        0 hc_der.self_of_nhds).congr_deriv ?_
      rw [sum_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, mul_comm]
    have hg₁_der : HasDerivAt
        (fun t ↦ ∑ i : Fin 3, c' t i * MvPolynomial.eval (c t) (MvPolynomial.pderiv i P))
        (fderiv ℝ (fderiv ℝ φ) u h h * MvPolynomial.eval (c 0) (MvPolynomial.pderiv 2 P) +
          ∑ i : Fin 3, ∑ j : Fin 3, c' 0 i * c' 0 j *
            MvPolynomial.eval (c 0) (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))) 0 := by
      have h0 := (hc'i_der 0).mul (hpeval_der 0)
      have h1 := (hc'i_der 1).mul (hpeval_der 1)
      have h2 := (hc'i_der 2).mul (hpeval_der 2)
      have hsum_fn : (fun t ↦ ∑ i : Fin 3,
          c' t i * MvPolynomial.eval (c t) (MvPolynomial.pderiv i P)) =
          fun t ↦ (c' t 0 * MvPolynomial.eval (c t) (MvPolynomial.pderiv 0 P) +
            c' t 1 * MvPolynomial.eval (c t) (MvPolynomial.pderiv 1 P)) +
            c' t 2 * MvPolynomial.eval (c t) (MvPolynomial.pderiv 2 P) := by
        ext t; simp [Fin.sum_univ_three, add_assoc]
      rw [hsum_fn]
      convert (h0.add h1).add h2 using 1
      have hpc (i j : Fin 3) :
          MvPolynomial.eval (c 0) (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) =
          MvPolynomial.eval (c 0) (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) := by
        rw [MvPolynomial.pderiv_comm]
      simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        zero_mul, zero_add, hpc 1 0, hpc 2 0, hpc 2 1]
      ring
    have hsum_zero : fderiv ℝ (fderiv ℝ φ) u h h * g₂ +
        ∑ i : Fin 3, ∑ j : Fin 3, c' 0 i * c' 0 j *
          MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) = 0 := by
      have hc0 : c 0 = x := by simp [c, γ, x]
      rw [hc0] at hg₁_der
      exact (HasDerivAt.deriv hg₁_der).symm.trans
        (by rw [Filter.EventuallyEq.deriv_eq hg₁_ev, deriv_const])
    exact ⟨htan', by simpa [c', γ] using hsum_zero⟩
  have hd10 := hdir ![1, 0]
  have hd01 := hdir ![0, 1]
  have hφx : φ_x = -g₀ / g₂ := eq_div_of_mul_eq hg₂ (by
    have h1 := hd10.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero] at h1
    change φ_x * g₂ = -g₀; linarith)
  have hφy : φ_y = -g₁ / g₂ := eq_div_of_mul_eq hg₂ (by
    have h1 := hd01.1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add] at h1
    change φ_y * g₂ = -g₁; linarith)
  have hquad_rel (w₁ w₂ : ℝ) :
      g₂ ^ 3 * (w₁ ^ 2 * φ_xx + 2 * w₁ * w₂ * φ_xy + w₂ ^ 2 * φ_yy) +
        (MvPolynomial.eval x (tangentQuadForm P 0) * w₁ ^ 2 +
          MvPolynomial.eval x (tangentQuadForm P 1) * w₁ * w₂ +
          MvPolynomial.eval x (tangentQuadForm P 2) * w₂ ^ 2) = 0 := by
    let h : Fin 2 → ℝ := ![w₁, w₂]
    have hdh := (hdir h).2
    have hfh : fderiv ℝ φ u h = w₁ * φ_x + w₂ * φ_y := by
      have heq : h = w₁ • ![1, 0] + w₂ • ![0, 1] := by ext j; fin_cases j <;> simp [h]
      rw [heq, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
    have h2h : fderiv ℝ (fderiv ℝ φ) u h h =
      w₁ ^ 2 * φ_xx + 2 * w₁ * w₂ * φ_xy + w₂ ^ 2 * φ_yy := by
      have heq : h = w₁ • ![1, 0] + w₂ • ![0, 1] := by ext j; fin_cases j <;> simp [h]
      rw [heq]
      simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, φ_xx, φ_xy, φ_yy, hsymm]
      ring
    have hvec : ![h 0, h 1, fderiv ℝ φ u h] =
        (1 / g₂) • (w₁ • (fun i ↦ MvPolynomial.eval x (tanVecOne P i)) +
          w₂ • (fun i ↦ MvPolynomial.eval x (tanVecTwo P i))) := by
      ext j
      simp only [h, hfh, hφx, hφy, Pi.smul_apply, Pi.add_apply, smul_eq_mul, tanVecOne_def,
        tanVecTwo_def, Matrix.cons_val_zero, Matrix.cons_val_one]
      fin_cases j
      · dsimp; simp only [map_zero]; field_simp [hg₂]; ring
      · dsimp; simp only [map_zero]; field_simp [hg₂]; ring
      · dsimp; simp only [map_neg]; field_simp [hg₂]; ring
    have hqform : MvPolynomial.eval x (tangentQuadForm P 0) * w₁ ^ 2 +
          MvPolynomial.eval x (tangentQuadForm P 1) * w₁ * w₂ +
          MvPolynomial.eval x (tangentQuadForm P 2) * w₂ ^ 2 =
        g₂ ^ 2 * ∑ i : Fin 3, ∑ j : Fin 3,
          ![h 0, h 1, fderiv ℝ φ u h] i * ![h 0, h 1, fderiv ℝ φ u h] j *
            MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) := by
      rw [eval_tangentQuadForm, hvec]
      have hpc (i j : Fin 3) :
          MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j P)) =
          MvPolynomial.eval x (MvPolynomial.pderiv j (MvPolynomial.pderiv i P)) := by
        rw [MvPolynomial.pderiv_comm]
      simp only [dirDeriv_def, map_add, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_C,
        zero_mul, zero_add, map_mul, map_zero, MvPolynomial.eval_C, Pi.smul_apply, Pi.add_apply,
        smul_eq_mul, Fin.sum_univ_three, hpc 1 0, hpc 2 0, hpc 2 1]
      field_simp [hg₂]; ring
    calc g₂ ^ 3 * (w₁ ^ 2 * φ_xx + 2 * w₁ * w₂ * φ_xy + w₂ ^ 2 * φ_yy) +
          (MvPolynomial.eval x (tangentQuadForm P 0) * w₁ ^ 2 +
            MvPolynomial.eval x (tangentQuadForm P 1) * w₁ * w₂ +
            MvPolynomial.eval x (tangentQuadForm P 2) * w₂ ^ 2)
        = g₂ ^ 2 * (fderiv ℝ (fderiv ℝ φ) u h h * g₂ +
            ∑ i : Fin 3, ∑ j : Fin 3,
              ![h 0, h 1, fderiv ℝ φ u h] i * ![h 0, h 1, fderiv ℝ φ u h] j *
                MvPolynomial.eval x (MvPolynomial.pderiv i (MvPolynomial.pderiv j P))) := by
          rw [h2h, hqform]; ring
      _ = 0 := by rw [hdh, mul_zero]
  have hr10 := hquad_rel 1 0
  have hr01 := hquad_rel 0 1
  have hr11 := hquad_rel 1 1
  have hq0 : MvPolynomial.eval x (tangentQuadForm P 0) = -g₂ ^ 3 * φ_xx := by linarith
  have hq2 : MvPolynomial.eval x (tangentQuadForm P 2) = -g₂ ^ 3 * φ_yy := by linarith
  have hq1 : MvPolynomial.eval x (tangentQuadForm P 1) = -2 * g₂ ^ 3 * φ_xy := by linarith
  refine ⟨⟨hφx, hφy⟩, hq0, hq1, hq2, ?_⟩
  rw [eval_twoLineDiscriminant, hq0, hq1, hq2]; ring

/-- On an irreducible surface of degree `≥ 3`, `φ_xx` and `φ_yy` cannot both vanish identically
on any open ball around `u₀`. -/
theorem not_forall_varphi_xx_yy_zero {P : MvPolynomial (Fin 3) ℝ}
    (hP : Irreducible P) (hdeg : 3 ≤ P.totalDegree)
    {u₀ : Fin 2 → ℝ} {r : ℝ} (hr : 0 < r) {φ : (Fin 2 → ℝ) → ℝ}
    (hφ_cd : ContDiffOn ℝ 4 φ (Metric.ball u₀ r))
    (hφP : ∀ u ∈ Metric.ball u₀ r, MvPolynomial.eval ![u 0, u 1, φ u] P = 0)
    (hφp2 : ∀ u ∈ Metric.ball u₀ r,
      MvPolynomial.eval ![u 0, u 1, φ u] (MvPolynomial.pderiv 2 P) ≠ 0) :
    ¬ (∀ u ∈ Metric.ball u₀ r,
      fderiv ℝ (fderiv ℝ φ) u ![1, 0] ![1, 0] = 0 ∧
      fderiv ℝ (fderiv ℝ φ) u ![0, 1] ![0, 1] = 0) := by
  intro hall
  have hline_const_x (y : ℝ) (hy : y ∈ Ioo (u₀ 1 - r) (u₀ 1 + r)) :
      ∃ a b : ℝ, ∀ t ∈ Ioo (u₀ 0 - r) (u₀ 0 + r), φ ![t, y] = a + b * (t - u₀ 0) := by
    let g : ℝ → ℝ := fun t ↦ φ ![t, y]
    let g1 : ℝ → ℝ := fun t ↦ fderiv ℝ φ ![t, y] ![1, 0]
    have hmem (t : ℝ) (ht : t ∈ Ioo (u₀ 0 - r) (u₀ 0 + r)) : ![t, y] ∈ Metric.ball u₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro j; fin_cases j <;> [simpa [Real.dist_eq, abs_sub_lt_iff] using
        ⟨by linarith [ht.2], by linarith [ht.1]⟩;
        simpa [Real.dist_eq, abs_sub_lt_iff] using ⟨by linarith [hy.2], by linarith [hy.1]⟩]
    have hg1_cd (t : ℝ) (ht : t ∈ Ioo (u₀ 0 - r) (u₀ 0 + r)) :
        HasDerivAt g (g1 t) t ∧ HasDerivAt g1 0 t := by
      have hcd : ContDiffAt ℝ 4 φ ![t, y] :=
        (hφ_cd ![t, y] (hmem t ht)).contDiffAt (Metric.isOpen_ball.mem_nhds (hmem t ht))
      have hγ : HasDerivAt (fun s : ℝ ↦ (![s, y] : Fin 2 → ℝ)) ![1, 0] t :=
        hasDerivAt_fin2 (hasDerivAt_id t) (hasDerivAt_const t y)
      have hg_d := (hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hγ
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) ![t, y] :=
        (hcd.fderiv_right (m := 3) (by norm_num)).differentiableAt (by simp)
      have hg1_d := (ContinuousLinearMap.apply ℝ ℝ ![1, 0]).hasFDerivAt.comp_hasDerivAt t
        (hfd_diff.hasFDerivAt.comp_hasDerivAt t hγ)
      have hxx : fderiv ℝ (fderiv ℝ φ) ![t, y] ![1, 0] ![1, 0] = 0 := (hall ![t, y] (hmem t ht)).1
      refine ⟨hg_d, ?_⟩
      convert hxx ▸ hg1_d using 1
      rfl
    have hg1_eq : ∀ t ∈ Ioo (u₀ 0 - r) (u₀ 0 + r), g1 t = g1 (u₀ 0) := fun t ht ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hg1_cd s hs).2.differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hg1_cd s hs).2.deriv) ht ⟨by linarith [hr], by linarith [hr]⟩
    refine ⟨g (u₀ 0), g1 (u₀ 0), fun t ht ↦ ?_⟩
    have hdiff : ∀ s ∈ Ioo (u₀ 0 - r) (u₀ 0 + r),
        HasDerivAt (fun x ↦ g x - g1 (u₀ 0) * (x - u₀ 0)) 0 s := fun s hs ↦ by
      have hid : HasDerivAt (fun x : ℝ ↦ x - u₀ 0) 1 s := (hasDerivAt_id s).sub_const (u₀ 0)
      have hd := (hg1_cd s hs).1.sub (hid.const_mul (g1 (u₀ 0)))
      refine hd.congr_deriv ?_
      rw [hg1_eq s hs]; ring
    have heq : (fun x ↦ g x - g1 (u₀ 0) * (x - u₀ 0)) t =
        (fun x ↦ g x - g1 (u₀ 0) * (x - u₀ 0)) (u₀ 0) :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs ↦ (hdiff s hs).differentiableAt.differentiableWithinAt)
        (fun s hs ↦ (hdiff s hs).deriv) ht ⟨by linarith [hr], by linarith [hr]⟩
    dsimp only at heq; linarith
  have hline_const_y (x : ℝ) (hx : x ∈ Ioo (u₀ 0 - r) (u₀ 0 + r)) :
      ∃ a b : ℝ, ∀ s ∈ Ioo (u₀ 1 - r) (u₀ 1 + r), φ ![x, s] = a + b * (s - u₀ 1) := by
    let g : ℝ → ℝ := fun s ↦ φ ![x, s]
    let g1 : ℝ → ℝ := fun s ↦ fderiv ℝ φ ![x, s] ![0, 1]
    have hmem (s : ℝ) (hs : s ∈ Ioo (u₀ 1 - r) (u₀ 1 + r)) : ![x, s] ∈ Metric.ball u₀ r := by
      rw [Metric.mem_ball, dist_pi_lt_iff hr]
      intro j; fin_cases j <;> [simpa [Real.dist_eq, abs_sub_lt_iff] using
        ⟨by linarith [hx.2], by linarith [hx.1]⟩;
        simpa [Real.dist_eq, abs_sub_lt_iff] using ⟨by linarith [hs.2], by linarith [hs.1]⟩]
    have hg1_cd (s : ℝ) (hs : s ∈ Ioo (u₀ 1 - r) (u₀ 1 + r)) :
        HasDerivAt g (g1 s) s ∧ HasDerivAt g1 0 s := by
      have hcd : ContDiffAt ℝ 4 φ ![x, s] :=
        (hφ_cd ![x, s] (hmem s hs)).contDiffAt (Metric.isOpen_ball.mem_nhds (hmem s hs))
      have hγ : HasDerivAt (fun t : ℝ ↦ (![x, t] : Fin 2 → ℝ)) ![0, 1] s :=
        hasDerivAt_fin2 (hasDerivAt_const s x) (hasDerivAt_id s)
      have hg_d := (hcd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt s hγ
      have hfd_diff : DifferentiableAt ℝ (fderiv ℝ φ) ![x, s] :=
        (hcd.fderiv_right (m := 3) (by norm_num)).differentiableAt (by simp)
      have hg1_d := (ContinuousLinearMap.apply ℝ ℝ ![0, 1]).hasFDerivAt.comp_hasDerivAt s
        (hfd_diff.hasFDerivAt.comp_hasDerivAt s hγ)
      have hyy : fderiv ℝ (fderiv ℝ φ) ![x, s] ![0, 1] ![0, 1] = 0 := (hall ![x, s] (hmem s hs)).2
      refine ⟨hg_d, ?_⟩
      convert hyy ▸ hg1_d using 1
      rfl
    have hg1_eq : ∀ s ∈ Ioo (u₀ 1 - r) (u₀ 1 + r), g1 s = g1 (u₀ 1) := fun s hs ↦
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht ↦ (hg1_cd t ht).2.differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hg1_cd t ht).2.deriv) hs ⟨by linarith [hr], by linarith [hr]⟩
    refine ⟨g (u₀ 1), g1 (u₀ 1), fun s hs ↦ ?_⟩
    have hdiff : ∀ t ∈ Ioo (u₀ 1 - r) (u₀ 1 + r),
        HasDerivAt (fun y ↦ g y - g1 (u₀ 1) * (y - u₀ 1)) 0 t := fun t ht ↦ by
      have hid : HasDerivAt (fun y : ℝ ↦ y - u₀ 1) 1 t := (hasDerivAt_id t).sub_const (u₀ 1)
      have hd := (hg1_cd t ht).1.sub (hid.const_mul (g1 (u₀ 1)))
      refine hd.congr_deriv ?_
      rw [hg1_eq t ht]; ring
    have heq : (fun y ↦ g y - g1 (u₀ 1) * (y - u₀ 1)) s =
        (fun y ↦ g y - g1 (u₀ 1) * (y - u₀ 1)) (u₀ 1) :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun t ht ↦ (hdiff t ht).differentiableAt.differentiableWithinAt)
        (fun t ht ↦ (hdiff t ht).deriv) hs ⟨by linarith [hr], by linarith [hr]⟩
    dsimp only at heq; linarith
  obtain ⟨a₀, b₀, hy0⟩ := hline_const_y (u₀ 0) ⟨by linarith, by linarith⟩
  obtain ⟨a₁, b₁, hy1⟩ := hline_const_y (u₀ 0 + r / 2) ⟨by linarith, by linarith⟩
  let Q : MvPolynomial (Fin 3) ℝ :=
    MvPolynomial.X 2 -
      (MvPolynomial.C a₀ + MvPolynomial.C b₀ * (MvPolynomial.X 1 - MvPolynomial.C (u₀ 1)) +
        (MvPolynomial.X 0 - MvPolynomial.C (u₀ 0)) * MvPolynomial.C (2 / r) *
          ((MvPolynomial.C a₁ + MvPolynomial.C b₁ * (MvPolynomial.X 1 - MvPolynomial.C (u₀ 1))) -
            (MvPolynomial.C a₀ + MvPolynomial.C b₀ * (MvPolynomial.X 1 - MvPolynomial.C (u₀ 1)))))
  have hQ_ball : ∀ u ∈ Metric.ball u₀ r, MvPolynomial.eval ![u 0, u 1, φ u] Q = 0 := by
    intro u hu
    rw [Metric.mem_ball, dist_pi_lt_iff hr] at hu
    have hu0 : u 0 ∈ Ioo (u₀ 0 - r) (u₀ 0 + r) := by
      have h := hu 0; simp only [Real.dist_eq, abs_sub_lt_iff] at h
      exact ⟨by linarith, by linarith⟩
    have hu1 : u 1 ∈ Ioo (u₀ 1 - r) (u₀ 1 + r) := by
      have h := hu 1; simp only [Real.dist_eq, abs_sub_lt_iff] at h
      exact ⟨by linarith, by linarith⟩
    obtain ⟨α, β, hαβ⟩ := hline_const_x (u 1) hu1
    have h0 := hαβ (u₀ 0) ⟨by linarith, by linarith⟩
    have h1 := hαβ (u₀ 0 + r / 2) ⟨by linarith, by linarith⟩
    have ht := hαβ (u 0) hu0
    have hφ0 := hy0 (u 1) hu1
    have hφ1 := hy1 (u 1) hu1
    have hα_eq : α = a₀ + b₀ * (u 1 - u₀ 1) := by linarith
    have hβ_eq : β = 2 / r * ((a₁ + b₁ * (u 1 - u₀ 1)) - (a₀ + b₀ * (u 1 - u₀ 1))) := by
      have : r / 2 * β = (a₁ + b₁ * (u 1 - u₀ 1)) - (a₀ + b₀ * (u 1 - u₀ 1)) := by linarith
      field_simp [hr.ne']; linarith
    have hφ_eq : φ u = φ ![u 0, u 1] := congrArg φ (by ext j; fin_cases j <;> rfl)
    simp only [Q, map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hφ_eq, ht, hα_eq, hβ_eq]; ring
  have hQ_ev : ∀ᶠ x in 𝓝 (![u₀ 0, u₀ 1, φ u₀] : Fin 3 → ℝ),
      MvPolynomial.eval x P = 0 → MvPolynomial.eval x Q = 0 := by
    have huniq := implicit_graph_uniqueness_near hr hφ_cd.continuousOn hφP hφp2
    have hmap : ContinuousAt (fun x : Fin 3 → ℝ ↦ ![x 0, x 1]) ![u₀ 0, u₀ 1, φ u₀] :=
      continuousAt_pi.mpr fun j ↦ by fin_cases j <;> exact (continuous_apply _).continuousAt
    have h0 : (![u₀ 0, u₀ 1] : Fin 2 → ℝ) ∈ Metric.ball u₀ r := by
      simpa [show (![u₀ 0, u₀ 1] : Fin 2 → ℝ) = u₀ by ext j; fin_cases j <;> rfl] using
        (Metric.mem_ball_self hr : u₀ ∈ Metric.ball u₀ r)
    have hball_u : ∀ᶠ x in 𝓝 (![u₀ 0, u₀ 1, φ u₀] : Fin 3 → ℝ),
        ![x 0, x 1] ∈ Metric.ball u₀ r :=
      hmap.tendsto.eventually (Metric.isOpen_ball.mem_nhds h0)
    filter_upwards [huniq, hball_u] with x hxu hu_mem hxP
    have hx_eq : x = ![x 0, x 1, φ ![x 0, x 1]] := by
      ext j; fin_cases j <;> [rfl; rfl; exact hxu hxP]
    rw [hx_eq]; exact hQ_ball ![x 0, x 1] hu_mem
  have hx₀_mem : u₀ ∈ Metric.ball u₀ r := Metric.mem_ball_self hr
  obtain ⟨R, hR⟩ := dvd_of_eventually_zero_on_zeroLocus hP (hφP u₀ hx₀_mem)
    ⟨2, hφp2 u₀ hx₀_mem⟩ hQ_ev
  have hQ_ne : Q ≠ 0 := fun h0 ↦ by
    have hv0 := congrArg (MvPolynomial.eval 0) h0
    have hv1 := congrArg (MvPolynomial.eval ![0, 0, 1]) h0
    simp only [Q, map_zero, map_sub, map_add, map_mul, MvPolynomial.eval_X, MvPolynomial.eval_C,
      Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hv0 hv1
    linarith
  have hQ_deg : Q.totalDegree ≤ 2 := by
    let t1 : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.C a₀ + MvPolynomial.C b₀ * (MvPolynomial.X 1 - MvPolynomial.C (u₀ 1))
    let t2 : MvPolynomial (Fin 3) ℝ :=
      MvPolynomial.C a₁ + MvPolynomial.C b₁ * (MvPolynomial.X 1 - MvPolynomial.C (u₀ 1))
    have ht_deg (a b : ℝ) :
        (MvPolynomial.C a + MvPolynomial.C b * (MvPolynomial.X 1 - MvPolynomial.C (u₀ 1) :
          MvPolynomial (Fin 3) ℝ)).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp)
        ((MvPolynomial.totalDegree_mul _ _).trans (by
          have h1 : (MvPolynomial.X 1 - MvPolynomial.C (u₀ 1) :
              MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
            (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
          simp [h1])))
    have hx_deg : ((MvPolynomial.X 0 - MvPolynomial.C (u₀ 0)) * MvPolynomial.C (2 / r) :
        MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
      (MvPolynomial.totalDegree_mul _ _).trans (by
        have h0 : (MvPolynomial.X 0 - MvPolynomial.C (u₀ 0) :
            MvPolynomial (Fin 3) ℝ).totalDegree ≤ 1 :=
          (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) (by simp))
        simp [h0])
    have hr_deg : (t1 + (MvPolynomial.X 0 - MvPolynomial.C (u₀ 0)) * MvPolynomial.C (2 / r) *
        (t2 - t1) : MvPolynomial (Fin 3) ℝ).totalDegree ≤ 2 := by
      refine (MvPolynomial.totalDegree_add _ _).trans (max_le ((ht_deg a₀ b₀).trans (by omega)) ?_)
      have hd : (t2 - t1).totalDegree ≤ 1 :=
        (MvPolynomial.totalDegree_sub _ _).trans (max_le (ht_deg a₁ b₁) (ht_deg a₀ b₀))
      exact (MvPolynomial.totalDegree_mul _ _).trans ((add_le_add hx_deg hd).trans (by norm_num))
    dsimp only [t1, t2] at hr_deg
    exact (MvPolynomial.totalDegree_sub _ _).trans (max_le (by simp) hr_deg)
  have hd := congrArg MvPolynomial.totalDegree hR
  rw [MvPolynomial.totalDegree_mul_of_isDomain hP.ne_zero (right_ne_zero_of_mul (hR ▸ hQ_ne))] at hd
  omega

end PaperLib.PlanarIncidence.PolynomialPartitionCore
