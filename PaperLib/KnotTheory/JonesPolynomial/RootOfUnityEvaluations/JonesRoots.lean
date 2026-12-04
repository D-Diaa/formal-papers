/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.KnotTheory.JonesPolynomial.RootOfUnityEvaluations.JonesLinking
public import Mathlib.Analysis.Complex.Norm
public import TauCeti.Algebra.Polynomial.Laurent.Derivative
public import TauCeti.KnotTheory.Markov.Conway

import Mathlib.Algebra.MonoidAlgebra.Defs
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Ring.Parity
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Analysis.Real.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Polynomial.Laurent.Coeff
import TauCeti.KnotTheory.Markov.Skein

/-!
# Special Root-of-Unity Evaluations of the Jones Polynomial

This module builds directly on precompiled `TauCeti` braid, Markov-braid, Laurent-polynomial, and
Conway-polynomial carriers (via `JonesLinking`). It establishes the classical root-of-unity
evaluations of the Jones polynomial on closed Markov braids, relating its values and derivatives at
special roots of unity (`1`, `-1`, `I`, and primitive cube and sixth roots) to link component
counts, total linking numbers, knot determinants via the Seifert matrix, divisibility of
`W_β(t) - 1` by `(t - 1)^2 * (t^2 + t + 1)`, and second-derivative congruences modulo `6`, `12`,
`24`, and `48`. Concrete witnesses are included for the positive Hopf link and right-handed
trefoil. All results are proved under standard Lean axioms.
-/

public section

namespace KnotTheory.BMWTangleJonesRoots

open TauCeti LaurentPolynomial
open scoped Matrix

/-! ### Section 1: Special Values at `1`, `-1`, `I`, Cube and Sixth Roots, and Derivative at `1` -/

/-- Skein relation for `braidJones` evaluated at any unit `u : Rˣ`. -/
theorem eval₂_braidJones_skein {R : Type*} [CommRing R] (u : Rˣ) {n : ℕ}
    (c : BraidGroup (n + 1)) (i : Fin n) :
    ((u⁻¹ ^ 2 : Rˣ) : R) * eval₂ (Int.castRingHom R) u
        (braidJones ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩) -
      (((u⁻¹ ^ 2)⁻¹ : Rˣ) : R) * eval₂ (Int.castRingHom R) u
        (braidJones ⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩) =
    ((u : R) - ((u⁻¹ : Rˣ) : R)) * eval₂ (Int.castRingHom R) u (braidJones ⟨n, c⟩) := by
  have h := congrArg (eval₂ (Int.castRingHom R) u) (braidJones_skein 1 c i)
  have hm2 : (((u ^ (-2 : ℤ) : Rˣ) : R)) = ((u⁻¹ ^ 2 : Rˣ) : R) := by
    rw [zpow_neg, zpow_ofNat, inv_pow]
  have hp2 : (((u ^ (2 : ℤ) : Rˣ) : R)) = (((u⁻¹ ^ 2)⁻¹ : Rˣ) : R) := by
    rw [zpow_ofNat, inv_pow, inv_inv]
  simpa only [one_mul, map_sub, map_mul, eval₂_T, hm2, hp2, zpow_one, zpow_neg_one] using h

private theorem pow_componentCount_strandIncl {R : Type*} [CommRing R] (a : R) {n : ℕ}
    (b : BraidGroup (n + 1)) :
    a ^ (MarkovBraid.componentCount ⟨n + 1, BraidGroup.strandIncl b⟩ - 1) =
      a * a ^ (MarkovBraid.componentCount ⟨n, b⟩ - 1) := by
  rw [componentCount_strandIncl]; have hpos := componentCount_pos ⟨n, b⟩
  rw [show MarkovBraid.componentCount ⟨n, b⟩ + 1 - 1 =
    (MarkovBraid.componentCount ⟨n, b⟩ - 1) + 1 by omega, pow_succ']

/-- At `T = 1`, the Jones polynomial evaluates to `(-2) ^ (c - 1)`. -/
@[simp]
theorem eval₂_one_braidJones (R : Type*) [CommRing R] (β : MarkovBraid) :
    eval₂ (Int.castRingHom R) 1 (braidJones β) = (-2 : R) ^ (β.componentCount - 1) :=
  congrFun (MarkovBraid.eq_of_skein (M := R) (1 : Rˣ) 0 (-2 : R)
    (F := fun γ ↦ eval₂ (Int.castRingHom R) 1 (braidJones γ))
    (G := fun γ ↦ (-2 : R) ^ (γ.componentCount - 1))
    (fun _ _ h ↦ congrArg _ (braidJones_eq_of_markovEquiv h))
    (fun _ _ h ↦ by rw [h.componentCount_eq])
    (fun _ c i ↦ by simpa using eval₂_braidJones_skein (R := R) 1 c i)
    (fun _ c i ↦ by simp [componentCount_sigma_mul_eq_inv])
    (fun _ b ↦ by
      rw [braidJones_strandIncl, map_mul, map_neg, map_add, eval₂_T, eval₂_T]
      simp only [zpow_one, zpow_neg_one, inv_one, Units.val_one, smul_eq_mul]; ring)
    (fun _ b ↦ by simpa [smul_eq_mul] using pow_componentCount_strandIncl (-2 : R) b)
    (by simp)) β

/-- At `T = -1`, the Jones polynomial evaluates to `2 ^ (c - 1)`. -/
@[simp]
theorem eval₂_neg_one_braidJones (R : Type*) [CommRing R] (β : MarkovBraid) :
    eval₂ (Int.castRingHom R) (-1) (braidJones β) = (2 : R) ^ (β.componentCount - 1) :=
  congrFun (MarkovBraid.eq_of_skein (M := R) (1 : Rˣ) 0 (2 : R)
    (F := fun γ ↦ eval₂ (Int.castRingHom R) (-1) (braidJones γ))
    (G := fun γ ↦ (2 : R) ^ (γ.componentCount - 1))
    (fun _ _ h ↦ congrArg _ (braidJones_eq_of_markovEquiv h))
    (fun _ _ h ↦ by rw [h.componentCount_eq])
    (fun _ c i ↦ by
      have h := eval₂_braidJones_skein (R := R) (-1) c i
      simp only [inv_neg, inv_one, neg_sq, one_pow, Units.val_one, Units.val_neg, sub_self,
        zero_mul] at h
      simpa using h)
    (fun _ c i ↦ by simp [componentCount_sigma_mul_eq_inv])
    (fun _ b ↦ by
      rw [braidJones_strandIncl, map_mul, map_neg, map_add, eval₂_T, eval₂_T]
      simp only [zpow_one, zpow_neg_one, inv_neg, inv_one, Units.val_neg, Units.val_one,
        smul_eq_mul]; ring)
    (fun _ b ↦ by simpa [smul_eq_mul] using pow_componentCount_strandIncl (2 : R) b)
    (by simp)) β

/-- First derivative of `braidJones β` at `T = 1`: `0` for knots and `-6 * (-2)^(c-2) * lk(β)`
for multi-component links. -/
theorem eval₂_one_derivative_braidJones (β : MarkovBraid) :
    eval₂ (Int.castRingHom ℤ) 1 (derivative (braidJones β)) =
      if β.componentCount = 1 then 0
      else -6 * (-2 : ℤ) ^ (β.componentCount - 2) * braidTotalLinking β := by
  let F : MarkovBraid → ℤ := fun γ ↦ eval₂ (Int.castRingHom ℤ) 1 (derivative (braidJones γ))
  let G : MarkovBraid → ℤ := fun γ ↦
    if γ.componentCount = 1 then 0
    else -6 * (-2 : ℤ) ^ (γ.componentCount - 2) * braidTotalLinking γ
  have heq := MarkovBraid.eq_of_skein (M := ℤ) (1 : ℤˣ) 0 (-2 : ℤ)
    (F := fun γ ↦ F γ - G γ) (G := fun _ ↦ 0)
    (fun _ _ h ↦ by
      simp only [F, G, braidJones_eq_of_markovEquiv h, h.componentCount_eq,
        braidTotalLinking_eq_of_markovEquiv h])
    (fun _ _ _ ↦ rfl)
    (fun n c i ↦ by
      simp only [Units.val_one, inv_one, one_smul, zero_smul]
      set bp : MarkovBraid := ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩
      set bm : MarkovBraid := ⟨n, (BraidGroup.sigma (n := n + 1) i)⁻¹ * c⟩
      set b0 : MarkovBraid := ⟨n, c⟩
      have hsk := congrArg (fun p ↦ eval₂ (Int.castRingHom ℤ) 1 (derivative p))
        (braidJones_skein 1 c i)
      simp only [one_mul, map_sub, derivative_mul, derivative_T, map_add, map_mul, eval₂_T,
        one_zpow, Units.val_one, eval₂_one_braidJones, map_intCast, Int.cast_id] at hsk
      have hF : F bp - F bm =
          2 * (-2 : ℤ) ^ (bp.componentCount - 1) +
          2 * (-2 : ℤ) ^ (bm.componentCount - 1) +
          2 * (-2 : ℤ) ^ (b0.componentCount - 1) := by
        dsimp only [F, bp, bm, b0]; linear_combination hsk
      have hce := componentCount_sigma_mul_eq_inv c i
      have hcc := componentCount_sigma_mul_cases c i
      have hlk := braidTotalLinking_crossing_change c i
      have hpos := componentCount_pos b0; have hpos' := componentCount_pos bp
      by_cases hsc : (BraidGroup.permHom (n + 1) bp.braid).SameCycle
          (BraidGroup.strand (n := n + 1) i) (BraidGroup.strandSucc (n := n + 1) i)
      · simp only [bp, hsc, ↓reduceIte] at hcc hlk
        have hF0 : F bp - F bm = 0 := by
          rw [hF, ← hce, show b0.componentCount = bp.componentCount + 1 from hcc,
            show bp.componentCount + 1 - 1 = (bp.componentCount - 1) + 1 by omega,
            pow_succ']; ring
        have hG0 : G bp - G bm = 0 := by
          dsimp only [G]; rw [← hce]; split_ifs
          · ring
          · have hlk0 : braidTotalLinking bp = braidTotalLinking bm := by linarith
            rw [hlk0]; ring
        linarith
      · simp only [bp, hsc, ↓reduceIte] at hcc hlk
        set k := b0.componentCount; have hk2 : k + 1 ≠ 1 := by omega
        have hFval : F bp - F bm = -6 * (-2 : ℤ) ^ (k - 1) := by
          rw [hF, ← hce, show bp.componentCount = k + 1 from hcc,
            show k + 1 - 1 = (k - 1) + 1 by omega, pow_succ']; ring
        have hGval : G bp - G bm = -6 * (-2 : ℤ) ^ (k - 1) := by
          dsimp only [G]; rw [← hce, show bp.componentCount = k + 1 from hcc]
          simp only [hk2, ↓reduceIte, show k + 1 - 2 = k - 1 by omega]
          linear_combination -6 * (-2 : ℤ) ^ (k - 1) * hlk
        linarith)
    (fun _ _ _ ↦ by simp)
    (fun n b ↦ by
      simp only [smul_eq_mul]
      have hF : F ⟨n + 1, BraidGroup.strandIncl b⟩ = -2 * F ⟨n, b⟩ := by
        dsimp only [F]; rw [braidJones_strandIncl, derivative_mul, map_add, map_mul, map_mul]
        have hd : eval₂ (Int.castRingHom ℤ) 1 (derivative (-(T 1 + T (-1)) : ℤ[T;T⁻¹])) = 0 := by
          simp [derivative_T]
        have hv : eval₂ (Int.castRingHom ℤ) 1 (-(T 1 + T (-1)) : ℤ[T;T⁻¹]) = -2 := by simp
        rw [hd, hv]; ring
      have hG : G ⟨n + 1, BraidGroup.strandIncl b⟩ = -2 * G ⟨n, b⟩ := by
        dsimp only [G]; rw [componentCount_strandIncl, braidTotalLinking_strandIncl]
        have hpos := componentCount_pos ⟨n, b⟩
        by_cases h1 : MarkovBraid.componentCount ⟨n, b⟩ = 1
        · rw [h1, braidTotalLinking_eq_zero_of_componentCount_eq_one h1]; simp
        · have h2 : MarkovBraid.componentCount ⟨n, b⟩ + 1 ≠ 1 := by omega
          simp only [h1, h2, ↓reduceIte]
          rw [show MarkovBraid.componentCount ⟨n, b⟩ + 1 - 2 =
            (MarkovBraid.componentCount ⟨n, b⟩ - 2) + 1 by omega, pow_succ']; ring
      linarith)
    (fun _ _ ↦ by simp) (by simp [F, G])
  exact sub_eq_zero.mp (congrFun heq β)

/-- Evaluation of `braidJones` at a square root of `-1` equals the Conway polynomial at `-2 * u`. -/
theorem eval₂_sq_neg_one_braidJones {R : Type*} [CommRing R] (u : Rˣ) (hu : (u : R) ^ 2 = -1)
    (β : MarkovBraid) :
    eval₂ (Int.castRingHom R) u (braidJones β) =
      Polynomial.eval₂ (Int.castRingHom R) (-2 * (u : R)) β.conwayPolynomial := by
  have huinv : ((u⁻¹ : Rˣ) : R) = -(u : R) := by
    have hmul : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
    have h2 : (u : R) * (((u⁻¹ : Rˣ) : R) + (u : R)) = 0 := by linear_combination hmul + hu
    have := congrArg (((u⁻¹ : Rˣ) : R) * ·) h2
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at this; linear_combination this
  have hval1 : ((u⁻¹ ^ 2 : Rˣ) : R) = -1 := by rw [Units.val_pow_eq_pow_val, huinv, neg_sq, hu]
  have hval2 : (((u⁻¹ ^ 2)⁻¹ : Rˣ) : R) = -1 := by
    rw [inv_pow, inv_inv, Units.val_pow_eq_pow_val, hu]
  exact congrFun (MarkovBraid.eq_of_skein (M := R) (1 : Rˣ) (-2 * (u : R)) 0
    (F := fun γ ↦ eval₂ (Int.castRingHom R) u (braidJones γ))
    (G := fun γ ↦ Polynomial.eval₂ (Int.castRingHom R) (-2 * (u : R)) γ.conwayPolynomial)
    (fun _ _ h ↦ congrArg _ (braidJones_eq_of_markovEquiv h))
    (fun _ _ h ↦ congrArg _ h.conwayPolynomial_eq)
    (fun _ c i ↦ by
      have h := eval₂_braidJones_skein u c i; rw [hval1, hval2, huinv] at h
      simp only [Units.val_one, inv_one, smul_eq_mul, one_mul]; linear_combination -h)
    (fun _ c i ↦ by
      have h := congrArg (Polynomial.eval₂ (Int.castRingHom R) (-2 * (u : R)))
        (MarkovBraid.conwayPolynomial_skein 1 c i)
      simpa only [one_mul, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_X,
        Units.val_one, inv_one, smul_eq_mul] using h)
    (fun _ b ↦ by
      rw [braidJones_strandIncl, map_mul, map_neg, map_add, eval₂_T, eval₂_T]; simp [huinv])
    (fun _ _ ↦ by rw [MarkovBraid.conwayPolynomial_strandIncl, Polynomial.eval₂_zero, zero_smul])
    (by simp [MarkovBraid.conwayPolynomial_one])) β

/-- Unit `Complex.I` in `ℂˣ`. -/
@[expose] noncomputable def unitI : ℂˣ := Units.mk0 Complex.I Complex.I_ne_zero

theorem unitI_def : unitI = Units.mk0 Complex.I Complex.I_ne_zero := rfl

@[simp]
theorem val_unitI : (unitI : ℂ) = Complex.I := rfl

theorem val_unitI_inv : ((unitI⁻¹ : ℂˣ) : ℂ) = -Complex.I := by
  apply mul_left_cancel₀ Complex.I_ne_zero
  have hmul : (unitI : ℂ) * ((unitI⁻¹ : ℂˣ) : ℂ) = 1 := unitI.mul_inv
  rw [val_unitI] at hmul; rw [hmul, mul_neg, Complex.I_mul_I, neg_neg]

/-- At `T = I` (`t = -1`), the modulus of `braidJones` equals `|(w.seifertMatrix + Vᵀ).det|`. -/
theorem norm_eval₂_I_braidJones_eq_det {n : ℕ} (w : BraidWord (n + 1))
    (hw : ∀ i : Fin n, ∃ x ∈ w, x.1 = i) :
    ‖eval₂ (Int.castRingHom ℂ) unitI (braidJones ⟨n, w.toBraid⟩)‖ =
      ((w.seifertMatrix + w.seifertMatrixᵀ).det.natAbs : ℝ) := by
  rw [eval₂_sq_neg_one_braidJones unitI (by simp [unitI]), MarkovBraid.conwayPolynomial_mk,
    BraidWord.conwayPolynomial_of_forall w hw]
  have hcon := Matrix.eval₂_conwayPolynomial w.seifertMatrix (Int.castRingHom ℂ) unitI
  have hsub : ((unitI⁻¹ : ℂˣ) : ℂ) - (unitI : ℂ) = -2 * Complex.I := by
    rw [val_unitI_inv, val_unitI]; ring
  rw [hsub] at hcon; rw [val_unitI, hcon]
  have hmat : (unitI : ℂ) • w.seifertMatrix.map (Int.castRingHom ℂ) -
      ((unitI⁻¹ : ℂˣ) : ℂ) • (w.seifertMatrix.map (Int.castRingHom ℂ))ᵀ =
      Complex.I • (w.seifertMatrix + w.seifertMatrixᵀ).map (Int.castRingHom ℂ) := by
    ext a b; rw [Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply, Matrix.transpose_apply,
      Matrix.map_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.map_apply, Matrix.add_apply,
      val_unitI, val_unitI_inv]; simp; ring
  rw [hmat, Matrix.det_smul, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  have hdet : ((w.seifertMatrix + w.seifertMatrixᵀ).map (Int.castRingHom ℂ)).det =
      ((w.seifertMatrix + w.seifertMatrixᵀ).det : ℂ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℂ) (w.seifertMatrix + w.seifertMatrixᵀ)).symm
  rw [hdet, Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]; simp

/-- At `u ^ 2 + u + 1 = 0`, the Jones polynomial evaluates to `1`. -/
theorem eval₂_cubeRoot_braidJones {R : Type*} [CommRing R] (u : Rˣ)
    (hu : (u : R) ^ 2 + (u : R) + 1 = 0) (β : MarkovBraid) :
    eval₂ (Int.castRingHom R) u (braidJones β) = 1 := by
  have hu3 : (u : R) ^ 3 = 1 := by linear_combination ((u : R) - 1) * hu
  have huinv : ((u⁻¹ : Rˣ) : R) = (u : R) ^ 2 := by
    have hmul : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
    have h2 : (u : R) * (((u⁻¹ : Rˣ) : R) - (u : R) ^ 2) = 0 := by linear_combination hmul - hu3
    have := congrArg (((u⁻¹ : Rˣ) : R) * ·) h2
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at this; linear_combination this
  have hdel : -((u : R) + ((u⁻¹ : Rˣ) : R)) = 1 := by rw [huinv]; linear_combination -hu
  have hinv2 : (((u⁻¹ ^ 2 : Rˣ) : R)) = (u : R) := by
    rw [Units.val_pow_eq_pow_val, huinv]; linear_combination ((u : R) ^ 2 - (u : R)) * hu
  exact congrFun (MarkovBraid.eq_of_skein (M := R) (u⁻¹ ^ 2) ((u : R) - ((u⁻¹ : Rˣ) : R)) 1
    (F := fun γ ↦ eval₂ (Int.castRingHom R) u (braidJones γ)) (G := fun _ ↦ (1 : R))
    (fun _ _ h ↦ congrArg _ (braidJones_eq_of_markovEquiv h)) (fun _ _ _ ↦ rfl)
    (fun _ c i ↦ by simpa [smul_eq_mul] using eval₂_braidJones_skein u c i)
    (fun _ _ _ ↦ by
      have hval2 : ((((u⁻¹ ^ 2)⁻¹ : Rˣ) : R)) = ((u⁻¹ : Rˣ) : R) := by
        rw [inv_pow, inv_inv, Units.val_pow_eq_pow_val, huinv]
      simp only [smul_eq_mul, mul_one, hinv2, hval2])
    (fun _ b ↦ by
      rw [braidJones_strandIncl, map_mul, map_neg, map_add, eval₂_T, eval₂_T]
      simp only [zpow_one, zpow_neg_one, hdel, one_mul, one_smul])
    (fun _ _ ↦ by simp) (by simp)) β

/-- At `u ^ 2 - u + 1 = 0`, the Jones polynomial evaluates to `(-1) ^ (c - 1)`. -/
theorem eval₂_sixthRoot_braidJones {R : Type*} [CommRing R] (u : Rˣ)
    (hu : (u : R) ^ 2 - (u : R) + 1 = 0) (β : MarkovBraid) :
    eval₂ (Int.castRingHom R) u (braidJones β) = (-1 : R) ^ (β.componentCount - 1) := by
  have hu3 : (u : R) ^ 3 = -1 := by linear_combination ((u : R) + 1) * hu
  have huinv : ((u⁻¹ : Rˣ) : R) = -((u : R) ^ 2) := by
    have hmul : (u : R) * ((u⁻¹ : Rˣ) : R) = 1 := u.mul_inv
    have h2 : (u : R) * (((u⁻¹ : Rˣ) : R) + (u : R) ^ 2) = 0 := by linear_combination hmul + hu3
    have := congrArg (((u⁻¹ : Rˣ) : R) * ·) h2
    simp only [← mul_assoc, Units.inv_mul, one_mul, mul_zero] at this; linear_combination this
  have hsum : (u : R) + ((u⁻¹ : Rˣ) : R) = 1 := by rw [huinv]; linear_combination -hu
  exact congrFun (MarkovBraid.eq_of_skein (M := R) (u⁻¹ ^ 2) ((u : R) - ((u⁻¹ : Rˣ) : R)) (-1)
    (F := fun γ ↦ eval₂ (Int.castRingHom R) u (braidJones γ))
    (G := fun γ ↦ (-1 : R) ^ (γ.componentCount - 1))
    (fun _ _ h ↦ congrArg _ (braidJones_eq_of_markovEquiv h))
    (fun _ _ h ↦ by rw [h.componentCount_eq])
    (fun _ c i ↦ by simpa [smul_eq_mul] using eval₂_braidJones_skein u c i)
    (fun n c i ↦ by
      have hce := componentCount_sigma_mul_eq_inv c i
      have hcc := componentCount_sigma_mul_cases c i
      have hpos := componentCount_pos ⟨n, c⟩
      have hpos' := componentCount_pos ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩
      have hpar : (-1 : R) ^ (MarkovBraid.componentCount ⟨n, c⟩ - 1) =
          -((-1 : R) ^ (MarkovBraid.componentCount ⟨n, BraidGroup.sigma (n :=
            n + 1) i * c⟩ - 1)) := by
        split_ifs at hcc
        · rw [hcc, show MarkovBraid.componentCount ⟨n, BraidGroup.sigma (n :=
          n + 1) i * c⟩ + 1 - 1 =
            (MarkovBraid.componentCount ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ - 1) + 1 by omega,
            pow_succ']; ring
        · rw [hcc, show MarkovBraid.componentCount ⟨n, c⟩ + 1 - 1 =
            (MarkovBraid.componentCount ⟨n, c⟩ - 1) + 1 by omega, pow_succ']; ring
      have hval1 : (((u⁻¹ ^ 2 : Rˣ) : R)) = ((u⁻¹ : Rˣ) : R) ^ 2 := Units.val_pow_eq_pow_val _ _
      have hval2 : ((((u⁻¹ ^ 2)⁻¹ : Rˣ) : R)) = (u : R) ^ 2 := by
        rw [inv_pow, inv_inv, Units.val_pow_eq_pow_val]
      have hsq : ((u⁻¹ : Rˣ) : R) ^ 2 - (u : R) ^ 2 = -((u : R) - ((u⁻¹ : Rˣ) : R)) := by
        linear_combination (((u⁻¹ : Rˣ) : R) - (u : R)) * hsum
      simp only [smul_eq_mul, ← hce, hpar, hval1, hval2]
      linear_combination
        (-1 : R) ^ (MarkovBraid.componentCount ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ - 1) * hsq)
    (fun _ b ↦ by
      rw [braidJones_strandIncl, map_mul, map_neg, map_add, eval₂_T, eval₂_T]
      simp only [zpow_one, zpow_neg_one, hsum, smul_eq_mul])
    (fun _ b ↦ by simpa [smul_eq_mul] using pow_componentCount_strandIncl (-1 : R) b)
    (by simp)) β

/-- Combined summary of the classical Jones polynomial evaluations at `1`, `-1`, `I` (Conway
polynomial and determinant), cube and sixth roots of unity, and first derivative at `1`. -/
theorem jonesEval_atOne_negOne_linkingDet_simp (β : MarkovBraid) :
    eval₂ (Int.castRingHom ℤ) 1 (braidJones β) = (-2 : ℤ) ^ (β.componentCount - 1) ∧
    eval₂ (Int.castRingHom ℤ) (-1) (braidJones β) = (2 : ℤ) ^ (β.componentCount - 1) ∧
    eval₂ (Int.castRingHom ℤ) 1 (derivative (braidJones β)) =
      (if β.componentCount = 1 then 0
        else -6 * (-2 : ℤ) ^ (β.componentCount - 2) * braidTotalLinking β) ∧
    eval₂ (Int.castRingHom ℂ) unitI (braidJones β) =
      Polynomial.eval₂ (Int.castRingHom ℂ) (-2 * Complex.I) β.conwayPolynomial ∧
    (∀ w : BraidWord (β.predStrands + 1), w.toBraid = β.braid →
      (∀ i : Fin β.predStrands, ∃ x ∈ w, x.1 = i) →
      ‖eval₂ (Int.castRingHom ℂ) unitI (braidJones β)‖ =
        ((w.seifertMatrix + w.seifertMatrixᵀ).det.natAbs : ℝ)) ∧
    (∀ {R : Type*} [CommRing R] (u : Rˣ), (u : R) ^ 2 + (u : R) + 1 = 0 →
      eval₂ (Int.castRingHom R) u (braidJones β) = 1) ∧
    (∀ {R : Type*} [CommRing R] (u : Rˣ), (u : R) ^ 2 - (u : R) + 1 = 0 →
      eval₂ (Int.castRingHom R) u (braidJones β) = (-1 : R) ^ (β.componentCount - 1)) := by
  refine ⟨eval₂_one_braidJones ℤ β, eval₂_neg_one_braidJones ℤ β,
    eval₂_one_derivative_braidJones β,
    by simpa [unitI] using eval₂_sq_neg_one_braidJones unitI (by simp [unitI]) β, ?_,
    fun {R} _ u hu ↦ eval₂_cubeRoot_braidJones (R := R) u hu β,
    fun {R} _ u hu ↦ eval₂_sixthRoot_braidJones (R := R) u hu β⟩
  intro w hw hall
  rw [show braidJones β = braidJones ⟨β.predStrands, w.toBraid⟩ from
    congrArg braidJones (by cases β; simp only at hw; simp [hw])]
  exact norm_eval₂_I_braidJones_eq_det w hall

/-! ### Section 2: Exponent Parity, Knot Divisibility, and Second-Derivative Congruences -/

/-- Exponent parity of `braidJones`: rescaling `T ↦ -T` multiplies `braidJones β` by
`(-1) ^ (c - 1)`. -/
theorem rescale_neg_one_braidJones (β : MarkovBraid) :
    rescale ℤ (-1) (braidJones β) =
      (-1 : ℤ) ^ (β.componentCount - 1) • braidJones β := by
  let x : (ℤ[T;T⁻¹])ˣ := (isUnit_T (R := ℤ) (-2)).unit
  have hx : (x : ℤ[T;T⁻¹]) = T (-2) := rfl
  have hxinv : ((x⁻¹ : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T 2 := val_unit_T_inv (-2)
  exact congrFun (MarkovBraid.eq_of_skein (M := ℤ[T;T⁻¹]) x (T (-1) - T 1) (T 1 + T (-1))
    (F := fun γ ↦ rescale ℤ (-1) (braidJones γ))
    (G := fun γ ↦ (-1 : ℤ) ^ (γ.componentCount - 1) • braidJones γ)
    (fun _ _ h ↦ congrArg _ (braidJones_eq_of_markovEquiv h))
    (fun _ _ h ↦ by rw [h.componentCount_eq, braidJones_eq_of_markovEquiv h])
    (fun n c i ↦ by
      have h := congrArg (rescale ℤ (-1)) (braidJones_skein 1 c i)
      have hm2 : rescale ℤ (-1) (T (-2)) = T (-2) := by rw [rescale_T]; simp
      have hp2 : rescale ℤ (-1) (T 2) = T 2 := by rw [rescale_T]; simp
      have hp1 : rescale ℤ (-1) (T 1) = -T 1 := by rw [rescale_T]; simp
      have hm1 : rescale ℤ (-1) (T (-1)) = -T (-1) := by rw [rescale_T]; simp
      simp only [one_mul, map_sub, map_mul, hm2, hp2, hp1, hm1] at h
      simp only [smul_eq_mul, hx, hxinv]; linear_combination h)
    (fun n c i ↦ by
      have hce := componentCount_sigma_mul_eq_inv c i
      have hcc := componentCount_sigma_mul_cases c i
      have hpos := componentCount_pos ⟨n, c⟩
      have hpos' := componentCount_pos ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩
      have hpar : (-1 : ℤ) ^ (MarkovBraid.componentCount ⟨n, c⟩ - 1) =
          -((-1 : ℤ) ^ (MarkovBraid.componentCount ⟨n, BraidGroup.sigma (n :=
            n + 1) i * c⟩ - 1)) := by
        split_ifs at hcc
        · rw [hcc, show MarkovBraid.componentCount ⟨n, BraidGroup.sigma (n :=
          n + 1) i * c⟩ + 1 - 1 =
            (MarkovBraid.componentCount ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ - 1) + 1 by omega,
            pow_succ']; ring
        · rw [hcc, show MarkovBraid.componentCount ⟨n, c⟩ + 1 - 1 =
            (MarkovBraid.componentCount ⟨n, c⟩ - 1) + 1 by omega, pow_succ']; ring
      have h := congrArg (((-1 : ℤ) ^ (MarkovBraid.componentCount
        ⟨n, BraidGroup.sigma (n := n + 1) i * c⟩ - 1) : ℤ[T;T⁻¹]) * ·) (braidJones_skein 1 c i)
      simp only [one_mul, smul_eq_mul, hx, hxinv, zsmul_eq_mul, Int.cast_pow, Int.cast_neg,
        Int.cast_one, ← hce, hpar] at h ⊢
      linear_combination h)
    (fun _ b ↦ by
      have hp1 : rescale ℤ (-1) (T 1) = -T 1 := by rw [rescale_T]; simp
      have hm1 : rescale ℤ (-1) (T (-1)) = -T (-1) := by rw [rescale_T]; simp
      rw [braidJones_strandIncl, map_mul, map_neg, map_add, hp1, hm1]
      simp only [smul_eq_mul]; ring)
    (fun _ b ↦ by
      rw [braidJones_strandIncl, pow_componentCount_strandIncl (-1 : ℤ) b]
      simp only [smul_eq_mul, zsmul_eq_mul, Int.cast_mul, Int.cast_neg, Int.cast_one]; ring)
    (by simp)) β

/-- Halving of exponents on an even-supported Laurent polynomial: `jonesHalf (W(T^2)) = W(T)`. -/
@[expose] noncomputable def jonesHalf (p : ℤ[T;T⁻¹]) : ℤ[T;T⁻¹] :=
  ∑ k ∈ p.coeff.support, if Even k then C (p.coeff k) * T (k / 2) else 0

theorem jonesHalf_def (p : ℤ[T;T⁻¹]) :
    jonesHalf p = ∑ k ∈ p.coeff.support, if Even k then C (p.coeff k) * T (k / 2) else 0 := rfl

private theorem laurent_eq_sum_support (p : ℤ[T;T⁻¹]) :
    p = ∑ k ∈ p.coeff.support, C (p.coeff k) * T k := by
  conv_lhs => rw [← AddMonoidAlgebra.sum_coeff_single p]
  simp_rw [Finsupp.sum, single_eq_C_mul_T]

private theorem coeff_rescale_neg_one (q : ℤ[T;T⁻¹]) (k : ℤ) :
    (rescale ℤ (-1) q).coeff k = (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) * q.coeff k := by
  induction q using LaurentPolynomial.induction_on' with
  | C_mul_T n a =>
    have h1 : (T n : ℤ[T;T⁻¹]).coeff k = (1 : ℤ[T;T⁻¹]).coeff (k - n) := by
      simpa using coeff_T_mul n (1 : ℤ[T;T⁻¹]) k
    rw [map_mul, rescale_C, rescale_T, ← mul_assoc, ← map_mul, coeff_C_mul, coeff_C_mul, h1,
      coeff_one]
    split_ifs with hkn
    · have hk : k = n := by omega
      subst hk; ring
    · ring
  | add q₁ q₂ ih₁ ih₂ =>
    have hadd : ∀ x y : ℤ[T;T⁻¹], (x + y).coeff k = x.coeff k + y.coeff k := fun x y ↦ by
      rw [AddMonoidAlgebra.coeff_add]; rfl
    rw [map_add, hadd, hadd, ih₁, ih₂, mul_add]

theorem eval₂_jonesHalf_sq {R : Type*} [CommRing R] (u : Rˣ) {p : ℤ[T;T⁻¹]}
    (hp : rescale ℤ (-1) p = p) :
    eval₂ (Int.castRingHom R) (u ^ 2) (jonesHalf p) = eval₂ (Int.castRingHom R) u p := by
  have hodd : ∀ k : ℤ, ¬Even k → p.coeff k = 0 := fun k hk ↦ by
    have h1 := congrArg (fun q : ℤ[T;T⁻¹] ↦ q.coeff k) hp
    rw [coeff_rescale_neg_one] at h1
    have hm : (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) = -1 := by
      rcases Int.not_even_iff_odd.mp hk with ⟨m, rfl⟩
      rw [zpow_add, zpow_mul]; simp
    rw [hm] at h1; omega
  conv_rhs => rw [laurent_eq_sum_support p]
  rw [jonesHalf_def]; simp only [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases he : Even k
  · rcases he with ⟨m, rfl⟩
    have hm : (m + m) / 2 = m := by omega
    rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨m, rfl⟩ h, map_mul, map_mul, eval₂_C, eval₂_C, eval₂_T,
      eval₂_T, hm]
    have hpow : (u ^ 2) ^ m = u ^ (m + m) := by rw [← zpow_natCast, ← zpow_mul]; congr 1; omega
    rw [hpow]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h he, map_zero, hodd k he, map_zero, zero_mul, map_zero]

private theorem eval₂_comp_eval₂_sq {R : Type*} [CommRing R] (u : Rˣ) (q : ℤ[T;T⁻¹]) :
    eval₂ (Int.castRingHom R) u (eval₂ C (genericUnit ℤ ^ 2) q) =
      eval₂ (Int.castRingHom R) (u ^ 2) q := by
  rw [hom_eval₂, show (eval₂ (Int.castRingHom R) u).comp C = Int.castRingHom R from
      RingHom.ext_int _ _,
    show Units.map (eval₂ (Int.castRingHom R) u : ℤ[T;T⁻¹] →* R) (genericUnit ℤ ^ 2) = u ^ 2 by
      ext; simp [genericUnit_val]]

/-- Evaluating `jonesHalf p` at `T^2` recovers `p` whenever `rescale ℤ (-1) p = p`. -/
theorem eval₂_sq_jonesHalf_self {p : ℤ[T;T⁻¹]} (hp : rescale ℤ (-1) p = p) :
    eval₂ C (genericUnit ℤ ^ 2) (jonesHalf p) = p := by
  have h := eval₂_jonesHalf_sq (R := ℤ[T;T⁻¹]) (genericUnit ℤ) hp
  rw [show Int.castRingHom ℤ[T;T⁻¹] = C from RingHom.ext_int _ _] at h
  have hid : ∀ q : ℤ[T;T⁻¹], eval₂ C (genericUnit ℤ) q = q := fun q ↦ by
    induction q using LaurentPolynomial.induction_on' with
    | C_mul_T n a => rw [map_mul, eval₂_C, eval₂_T, genericUnit_zpow_val]
    | add q₁ q₂ ih₁ ih₂ => rw [map_add, ih₁, ih₂]
  exact h.trans (hid p)

private theorem derivative_eval₂_sq (q : ℤ[T;T⁻¹]) :
    derivative (eval₂ C (genericUnit ℤ ^ 2) q) =
      2 * T 1 * eval₂ C (genericUnit ℤ ^ 2) (derivative q) := by
  have hT2 : ∀ n : ℤ, (((genericUnit ℤ ^ 2) ^ n : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (2 * n) := fun n ↦
    by rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, genericUnit_zpow_val]
  induction q using LaurentPolynomial.induction_on' with
  | C_mul_T n a =>
    rw [map_mul, eval₂_C, eval₂_T, hT2, derivative_C_mul_T, derivative_C_mul_T, map_mul, map_mul,
      eval₂_T, hT2, eval₂_C]
    simp only [Int.cast_id, map_mul, map_ofNat]
    linear_combination C a * C n * 2 *
      (show (T 1 * T (2 * (n - 1)) : ℤ[T;T⁻¹]) = T (2 * n - 1) by
        rw [← T_add]; congr 1; omega).symm
  | add q₁ q₂ ih₁ ih₂ => simp only [map_add, ih₁, ih₂]; ring

private theorem eval₂_one_derivative_jonesHalf {β : MarkovBraid}
    (hβ : β.componentCount = 1) :
    eval₂ (Int.castRingHom ℤ) 1 (derivative (jonesHalf (braidJones β))) = 0 := by
  have hev : rescale ℤ (-1) (braidJones β) = braidJones β := by
    simpa [hβ] using rescale_neg_one_braidJones β
  have hd := congrArg (eval₂ (Int.castRingHom ℤ) 1) (derivative_eval₂_sq (jonesHalf (braidJones β)))
  rw [eval₂_sq_jonesHalf_self hev, eval₂_one_derivative_braidJones,
    ite_eq_left_iff.mpr fun h ↦ absurd hβ h] at hd
  simp only [map_mul, map_ofNat, eval₂_T, one_zpow, Units.val_one, eval₂_comp_eval₂_sq,
    one_pow] at hd
  omega

/-- For any knot `β`, `W_β(t) - 1` is divisible by `(t - 1) ^ 2 * (t ^ 2 + t + 1)` in `ℤ[T;T⁻¹]`. -/
theorem knot_jonesHalf_sub_one_dvd {β : MarkovBraid} (hβ : β.componentCount = 1) :
    ∃ g : ℤ[T;T⁻¹], jonesHalf (braidJones β) - 1 = (T 1 - 1) ^ 2 * (T 2 + T 1 + 1) * g := by
  have hev : rescale ℤ (-1) (braidJones β) = braidJones β := by
    simpa [hβ] using rescale_neg_one_braidJones β
  set W := jonesHalf (braidJones β); set P := W - 1
  have hW1 : eval₂ (Int.castRingHom ℤ) 1 W = 1 := by
    have h := eval₂_jonesHalf_sq (R := ℤ) 1 hev
    rw [one_pow, eval₂_one_braidJones, hβ] at h; simpa [W] using h
  have hW'1 : eval₂ (Int.castRingHom ℤ) 1 (derivative W) = 0 :=
    eval₂_one_derivative_jonesHalf hβ
  let N : ℕ := P.coeff.support.sup Int.natAbs
  let q : Polynomial ℤ :=
    ∑ k ∈ P.coeff.support, Polynomial.C (P.coeff k) * Polynomial.X ^ (k + N).toNat
  have hq : Polynomial.toLaurent q = T (N : ℤ) * P := by
    conv_rhs => rw [laurent_eq_sum_support P, Finset.mul_sum]
    simp only [q, map_sum, map_mul, Polynomial.toLaurent_C, map_pow, Polynomial.toLaurent_X, T_pow]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hle : -(N : ℤ) ≤ k := by have := Finset.le_sup (f := Int.natAbs) hk; omega
    have hmul : T ((N : ℤ) + k) = T (N : ℤ) * T k := T_add (R := ℤ) (N : ℤ) k
    rw [show ((k + N).toNat : ℤ) * (1 : ℤ) = (N : ℤ) + k by omega, hmul]; ring
  have hP0 : eval₂ (Int.castRingHom ℤ) 1 P = 0 := by
    change eval₂ (Int.castRingHom ℤ) 1 (W - 1) = 0; rw [map_sub, map_one, hW1, sub_self]
  have hP'0 : eval₂ (Int.castRingHom ℤ) 1 (derivative P) = 0 := by
    change eval₂ (Int.castRingHom ℤ) 1 (derivative (W - 1)) = 0
    rw [map_sub, derivative_one, sub_zero, hW'1]
  have hid : Int.castRingHom ℤ = RingHom.id ℤ := Int.castRingHom_int
  have hq1 : q.eval 1 = 0 := by
    have h := LaurentPolynomial.eval₂_toLaurent (Int.castRingHom ℤ) (1 : ℤˣ) q
    rw [hq, map_mul, eval₂_T, one_zpow, Units.val_one, one_mul, hP0, hid] at h
    exact h.symm
  obtain ⟨q₁, hq₁⟩ := Polynomial.dvd_iff_isRoot.mpr hq1
  have hq'1 : q.derivative.eval 1 = 0 := by
    have h := LaurentPolynomial.eval₂_toLaurent (Int.castRingHom ℤ) (1 : ℤˣ) q.derivative
    rw [← derivative_toLaurent, hq, derivative_mul, derivative_T] at h
    simp only [map_add, map_mul, map_intCast, eval₂_T, one_zpow, Units.val_one] at h
    rw [hP0, hP'0, hid] at h
    simpa [Polynomial.eval₂_id] using h.symm
  have hq₁1 : q₁.eval 1 = 0 := by
    have hd := congrArg (fun f : Polynomial ℤ ↦ f.derivative.eval 1) hq₁
    simp only [Polynomial.derivative_mul, Polynomial.derivative_sub, Polynomial.derivative_X,
      Polynomial.derivative_C, sub_zero, one_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_self, zero_mul, add_zero,
      hq'1] at hd
    exact hd.symm
  obtain ⟨q₂, hq₂⟩ := Polynomial.dvd_iff_isRoot.mpr hq₁1
  let m : Polynomial ℤ := Polynomial.X ^ 2 + (Polynomial.X + 1)
  have hlt :
      (Polynomial.X + (1 : Polynomial ℤ)).degree < (Polynomial.X ^ 2 : Polynomial ℤ).degree :=
    lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt (by simp [Polynomial.degree_X]) (by simp))
  have hdegm : m.degree = 2 := by
    dsimp only [m]; rw [Polynomial.degree_add_eq_left_of_degree_lt hlt]; simp
  have hm_monic : m.Monic := by
    dsimp only [m]; rw [Polynomial.Monic, Polynomial.leadingCoeff_add_of_degree_lt' hlt]
    exact Polynomial.leadingCoeff_X_pow 2
  let r : Polynomial ℤ := q₂ %ₘ m
  have hdiv : q₂ = m * (q₂ /ₘ m) + r := by
    have := Polynomial.modByMonic_add_div q₂ m; linear_combination this.symm
  have hr_deg : r.degree < 2 := hdegm ▸ Polynomial.degree_modByMonic_lt q₂ hm_monic
  let ω : ℂ := ⟨-1 / 2, Real.sqrt 3 / 2⟩
  have hsqrt3_pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hω_ne : ω ≠ 0 := fun h0 ↦ by
    have him := congrArg Complex.im h0; simp only [ω, Complex.zero_im] at him; linarith
  have hω_eq : ω ^ 2 + ω + 1 = 0 := Complex.ext
    (by simp only [sq, Complex.add_re, Complex.mul_re, Complex.one_re, Complex.zero_re, ω]
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 3 by norm_num)])
    (by simp only [sq, Complex.add_im, Complex.mul_im, Complex.one_im, Complex.zero_im, ω]; ring)
  let uω : ℂˣ := Units.mk0 ω hω_ne
  have hu2_eq : ((uω ^ 2 : ℂˣ) : ℂ) ^ 2 + ((uω ^ 2 : ℂˣ) : ℂ) + 1 = 0 := by
    simp only [Units.val_pow_eq_pow_val, uω, Units.val_mk0]
    linear_combination (ω ^ 2 - ω + 1) * hω_eq
  have hWω : eval₂ (Int.castRingHom ℂ) uω W = 1 := by
    have hsq : (uω ^ 2) ^ 2 = uω := by
      ext; simp only [Units.val_pow_eq_pow_val, uω, Units.val_mk0]
      linear_combination (ω ^ 2 - ω) * hω_eq
    rw [← hsq, eval₂_jonesHalf_sq (R := ℂ) (uω ^ 2) hev]
    exact eval₂_cubeRoot_braidJones (uω ^ 2) hu2_eq β
  have hrω : Polynomial.eval₂ (Int.castRingHom ℂ) ω r = 0 := by
    have hqω : Polynomial.eval₂ (Int.castRingHom ℂ) ω q = 0 := by
      have h := LaurentPolynomial.eval₂_toLaurent (Int.castRingHom ℂ) uω q
      rw [hq, map_mul, map_sub, map_one, hWω, sub_self, mul_zero] at h; simpa [uω] using h.symm
    rw [hq₁, hq₂, hdiv] at hqω
    have hmω : Polynomial.eval₂ (Int.castRingHom ℂ) ω m = 0 := by
      simp only [m, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
        Polynomial.eval₂_one]
      linear_combination hω_eq
    have hsub_ne : (ω - 1) ^ 2 ≠ 0 := pow_ne_zero 2 fun h0 ↦ by
      have him := congrArg Complex.im h0
      simp only [Complex.sub_im, Complex.one_im, Complex.zero_im, sub_zero, ω] at him; linarith
    simp only [Polynomial.eval₂_mul, Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_X,
      hmω, zero_mul, zero_add] at hqω
    have hc1 : Polynomial.eval₂ (Int.castRingHom ℂ) ω (Polynomial.C (1 : ℤ)) = 1 := by simp
    rw [hc1] at hqω
    exact (mul_eq_zero.mp (by linear_combination hqω :
      (ω - 1) ^ 2 * Polynomial.eval₂ (Int.castRingHom ℂ) ω r = 0)).resolve_left hsub_ne
  have hr_zero : r = 0 := by
    have hr_eq : r = Polynomial.C (r.coeff 0) + Polynomial.C (r.coeff 1) * Polynomial.X := by
      ext k; match k with
      | 0 => simp [Polynomial.coeff_X_zero]
      | 1 => rw [Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul_X]; simp
      | k + 2 =>
        have hk : r.degree < (k + 2 : ℕ) := lt_of_lt_of_le hr_deg (by norm_cast; omega)
        rw [Polynomial.coeff_eq_zero_of_degree_lt hk, Polynomial.coeff_add,
          Polynomial.coeff_C_succ, zero_add, Polynomial.coeff_C_mul_X,
          ite_eq_right_iff.mpr (by omega)]
    rw [hr_eq, Polynomial.eval₂_add, Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_C,
      Polynomial.eval₂_X] at hrω; simp only [eq_intCast] at hrω
    have hc1 : r.coeff 1 = 0 := by
      have him := congrArg Complex.im hrω
      simp only [Complex.add_im, Complex.intCast_im, Complex.mul_im, Complex.intCast_re,
        zero_mul, zero_add, add_zero, Complex.zero_im, ω] at him
      exact Int.cast_eq_zero.mp ((mul_eq_zero.mp him).resolve_right (by linarith))
    have hc0 : r.coeff 0 = 0 := by
      rw [hc1, Int.cast_zero, zero_mul, add_zero] at hrω; exact Int.cast_eq_zero.mp hrω
    rw [hr_eq, hc0, hc1]; simp
  refine ⟨T (-(N : ℤ)) * Polynomial.toLaurent (q₂ /ₘ m), ?_⟩
  have hq₂' : q₂ = m * (q₂ /ₘ m) := by linear_combination hdiv + hr_zero
  have hmL : Polynomial.toLaurent m = T 2 + T 1 + 1 := by
    simp only [m, map_add, map_pow, Polynomial.toLaurent_X, map_one, T_pow]; ring_nf
  have hx1 : Polynomial.toLaurent (Polynomial.X - Polynomial.C (1 : ℤ)) = T 1 - 1 := by
    simp [Polynomial.toLaurent_X]
  have hfac : Polynomial.toLaurent q =
      (T 1 - 1) ^ 2 * (T 2 + T 1 + 1) * Polynomial.toLaurent (q₂ /ₘ m) := by
    have hq' : q = (Polynomial.X - Polynomial.C 1) * ((Polynomial.X - Polynomial.C 1) *
        (m * (q₂ /ₘ m))) := by rw [hq₁, hq₂]; congr 2
    rw [hq', map_mul, map_mul, map_mul, hx1, hmL]; ring
  have h1 := congrArg (T (-(N : ℤ)) * ·) hq
  rw [← mul_assoc, ← T_add, neg_add_cancel, T_zero, one_mul, hfac] at h1
  linear_combination h1.symm

private theorem eval₂_I_sub_eval₂_one_factor (f : ℤ[T;T⁻¹]) :
    ∃ a b : ℤ,
      eval₂ (Int.castRingHom ℂ) unitI f - (eval₂ (Int.castRingHom ℤ) 1 f : ℂ) =
        (Complex.I - 1) * ((a : ℂ) + (b : ℂ) * Complex.I) := by
  induction f using LaurentPolynomial.induction_on' with
  | C_mul_T n c =>
    have hpow : ∀ m : ℤ, ∃ p q : ℤ, ((unitI ^ m : ℂˣ) : ℂ) - 1 =
        (Complex.I - 1) * ((p : ℂ) + (q : ℂ) * Complex.I) := fun m ↦ by
      induction m using Int.induction_on with
      | zero => exact ⟨0, 0, by simp⟩
      | succ k ih =>
        obtain ⟨p, q, h⟩ := ih; refine ⟨1 - q, p, ?_⟩
        rw [zpow_add_one, Units.val_mul, val_unitI]; push_cast
        have h' : (unitI : ℂ) ^ (k : ℤ) =
            1 + (Complex.I - 1) * ((p : ℂ) + (q : ℂ) * Complex.I) := by
          rw [← Units.val_zpow_eq_zpow_val]; linear_combination h
        rw [h']; linear_combination (q : ℂ) * (Complex.I - 1) * Complex.I_sq
      | pred k ih =>
        obtain ⟨p, q, h⟩ := ih; refine ⟨q, 1 - p, ?_⟩
        rw [zpow_sub_one, Units.val_mul, val_unitI_inv]; push_cast
        have h' : (unitI : ℂ) ^ (-(k : ℤ) : ℤ) =
            1 + (Complex.I - 1) * ((p : ℂ) + (q : ℂ) * Complex.I) := by
          rw [← Units.val_zpow_eq_zpow_val]; linear_combination h
        rw [h']; linear_combination -((q : ℂ) * (Complex.I - 1) + 1) * Complex.I_sq
    obtain ⟨p, q, hpq⟩ := hpow n; refine ⟨c * p, c * q, ?_⟩
    rw [map_mul, eval₂_C, eval₂_T, map_mul, eval₂_C, eval₂_T, one_zpow, Units.val_one, mul_one,
      eq_intCast, Int.castRingHom_int, RingHom.id_apply]
    simp only [Int.cast_mul]; linear_combination (c : ℂ) * hpq
  | add f₁ f₂ ih₁ ih₂ =>
    obtain ⟨a₁, b₁, h₁⟩ := ih₁; obtain ⟨a₂, b₂, h₂⟩ := ih₂
    refine ⟨a₁ + a₂, b₁ + b₂, ?_⟩; simp only [map_add, Int.cast_add]; linear_combination h₁ + h₂

/-- For every knot `β`, `6 ∣ W''_β(1)` and `24 ∣ V''_β(1)`; moreover, whenever `W_β(i) ∈ {1, -1}`,
`W_β(i) = 1 ↔ 12 ∣ W''_β(1) ↔ 48 ∣ V''_β(1)`. -/
theorem knot_secondDeriv_congruences {β : MarkovBraid} (hβ : β.componentCount = 1) :
    (6 : ℤ) ∣ eval₂ (Int.castRingHom ℤ) 1 (derivative (derivative (jonesHalf (braidJones β)))) ∧
    (24 : ℤ) ∣ eval₂ (Int.castRingHom ℤ) 1 (derivative (derivative (braidJones β))) ∧
    (eval₂ (Int.castRingHom ℂ) unitI (jonesHalf (braidJones β)) = 1 ∨
      eval₂ (Int.castRingHom ℂ) unitI (jonesHalf (braidJones β)) = -1 →
      (eval₂ (Int.castRingHom ℂ) unitI (jonesHalf (braidJones β)) = 1 ↔
        (12 : ℤ) ∣ eval₂ (Int.castRingHom ℤ) 1
          (derivative (derivative (jonesHalf (braidJones β))))) ∧
      ((12 : ℤ) ∣ eval₂ (Int.castRingHom ℤ) 1
          (derivative (derivative (jonesHalf (braidJones β)))) ↔
        (48 : ℤ) ∣ eval₂ (Int.castRingHom ℤ) 1 (derivative (derivative (braidJones β))))) := by
  have hev : rescale ℤ (-1) (braidJones β) = braidJones β := by
    simpa [hβ] using rescale_neg_one_braidJones β
  obtain ⟨g, hg⟩ := knot_jonesHalf_sub_one_dvd hβ; set W := jonesHalf (braidJones β)
  have hW'' : eval₂ (Int.castRingHom ℤ) 1 (derivative (derivative W)) =
      6 * eval₂ (Int.castRingHom ℤ) 1 g := by
    have hd1 : derivative W = 2 * (T 1 - 1) * (T 2 + T 1 + 1) * g +
        (T 1 - 1) ^ 2 * (2 * T 1 + 1) * g + (T 1 - 1) ^ 2 * (T 2 + T 1 + 1) * derivative g := by
      rw [show W = 1 + (T 1 - 1) ^ 2 * (T 2 + T 1 + 1) * g by linear_combination hg]
      simp only [map_add, derivative_one, zero_add, sq, derivative_mul, map_sub, derivative_T,
        sub_self, T_zero]
      ring_nf
    rw [hd1]
    simp only [map_add, derivative_mul, map_sub, derivative_one, derivative_T, map_mul, map_ofNat,
      eval₂_T, one_zpow, Units.val_one, map_one, map_zero, sq]
    norm_num
  have hV'' : eval₂ (Int.castRingHom ℤ) 1 (derivative (derivative (braidJones β))) =
      4 * eval₂ (Int.castRingHom ℤ) 1 (derivative (derivative W)) := by
    have hW'1 := eval₂_one_derivative_jonesHalf hβ
    have h1 := congrArg derivative (derivative_eval₂_sq W)
    rw [eval₂_sq_jonesHalf_self hev, derivative_mul, derivative_eval₂_sq (derivative W)] at h1
    have h2 := congrArg (eval₂ (Int.castRingHom ℤ) 1) h1
    have hd2 : derivative (2 * T 1 : ℤ[T;T⁻¹]) = 2 * T 0 := by
      rw [show (2 : ℤ[T;T⁻¹]) = C 2 from rfl, derivative_C_mul_T]; simp
    rw [hd2] at h2
    simp only [map_add, map_mul, map_ofNat, eval₂_T, one_zpow, Units.val_one,
      eval₂_comp_eval₂_sq, one_pow] at h2
    rw [hW'1] at h2; linear_combination h2
  refine ⟨⟨eval₂ (Int.castRingHom ℤ) 1 g, hW''⟩,
    ⟨eval₂ (Int.castRingHom ℤ) 1 g, by omega⟩, fun hor ↦ ?_⟩
  have hWI : eval₂ (Int.castRingHom ℂ) unitI W - 1 = 2 * eval₂ (Int.castRingHom ℂ) unitI g := by
    have h := congrArg (eval₂ (Int.castRingHom ℂ) unitI) hg
    simp only [map_sub, map_mul, map_pow, map_add, map_one, eval₂_T, zpow_ofNat,
      Units.val_pow_eq_pow_val, val_unitI] at h
    linear_combination h + (Complex.I ^ 2 - Complex.I - 1) * eval₂ (Int.castRingHom ℂ) unitI g *
      Complex.I_sq
  obtain ⟨a, b, hab⟩ := eval₂_I_sub_eval₂_one_factor g
  have hre : (eval₂ (Int.castRingHom ℂ) unitI g).re - (eval₂ (Int.castRingHom ℂ) unitI g).im -
      (eval₂ (Int.castRingHom ℤ) 1 g : ℝ) = -2 * (a : ℝ) := by
    have hmul := congrArg (fun z : ℂ ↦ ((Complex.I + 1) * z).re) hab
    simp only [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.one_im, Complex.intCast_re, Complex.intCast_im,
      Complex.add_im, Complex.sub_im, Complex.mul_im] at hmul; linarith
  refine ⟨?_, by rw [hV'']; constructor <;> rintro ⟨k, hk⟩ <;> exact ⟨k, by omega⟩⟩
  rw [hW'']; constructor
  · intro h1; rw [h1, sub_self] at hWI
    have hg0 : eval₂ (Int.castRingHom ℂ) unitI g = 0 :=
      (mul_eq_zero.mp hWI.symm).resolve_left (by norm_num)
    rw [hg0, Complex.zero_re, Complex.zero_im] at hre
    have hg1 : eval₂ (Int.castRingHom ℤ) 1 g = 2 * a :=
      Int.cast_injective (α := ℝ) (by push_cast; linarith)
    exact ⟨a, by omega⟩
  · rintro ⟨k, hk⟩; rcases hor with h1 | hm1
    · exact h1
    · exfalso; rw [hm1] at hWI
      have hgm1 : eval₂ (Int.castRingHom ℂ) unitI g = -1 := by
        have h2 : eval₂ (Int.castRingHom ℂ) unitI g + 1 = 0 :=
          (mul_eq_zero.mp (by linear_combination -hWI :
            (2 : ℂ) * (eval₂ (Int.castRingHom ℂ) unitI g + 1) = 0)).resolve_left (by norm_num)
        linear_combination h2
      rw [hgm1, Complex.neg_re, Complex.one_re, Complex.neg_im, Complex.one_im] at hre
      have hg1 : eval₂ (Int.castRingHom ℤ) 1 g = 2 * a - 1 :=
        Int.cast_injective (α := ℝ) (by push_cast; linarith)
      omega

/-! ### Section 3: Concrete Witnesses (Hopf Link and Right-Handed Trefoil) -/

/-- The positive Hopf link `⟨1, σ₀²⟩` has 2 link components. -/
theorem componentCount_hopfLink :
    (⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩ : MarkovBraid).componentCount = 2 := by
  rw [componentCount_eq_orbitCount, map_pow, BraidGroup.permHom_sigma,
    show BraidGroup.transposition (n := 2) 0 ^ 2 =
      BraidGroup.transposition 0 * BraidGroup.transposition 0 from sq _,
    BraidGroup.transposition_mul_self, orbitCount_one, Nat.card_eq_fintype_card, Fintype.card_fin]

/-- The Jones polynomial of the positive Hopf link `⟨1, σ₀²⟩` is `-(T + T⁵)`. -/
theorem braidJones_hopfLink :
    braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩ = -(T 1 + T 5) := by
  have hsk := braidJones_skein (n := 1) 1 (BraidGroup.sigma (n := 2) 0) 0
  simp only [one_mul, inv_mul_cancel, ← sq] at hsk
  have h10 : braidJones ⟨1, (1 : BraidGroup 2)⟩ = -(T 1 + T (-1)) := by
    simpa using braidJones_strandIncl (1 : BraidGroup 1)
  rw [h10, braidJones_sigma_zero] at hsk
  have hmul := congrArg (T 2 * ·) hsk
  have h1 : T 2 * (T (-2) * braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩) =
      braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩ := by
    rw [← mul_assoc, ← T_add]; simp
  have h2 : (T 2 * (T 2 * -(T 1 + T (-1))) : ℤ[T;T⁻¹]) = -(T 5 + T 3) := by
    rw [show (T 2 * (T 2 * -(T 1 + T (-1))) : ℤ[T;T⁻¹]) =
        -(T 2 * T 2 * T 1 + T 2 * T 2 * T (-1)) by ring]
    simp only [← T_add]; norm_num
  have h3 : (T 2 * ((T 1 - T (-1)) * (1 : ℤ[T;T⁻¹])) : ℤ[T;T⁻¹]) = T 3 - T 1 := by
    rw [show (T 2 * ((T 1 - T (-1)) * (1 : ℤ[T;T⁻¹])) : ℤ[T;T⁻¹]) =
        T 2 * T 1 - T 2 * T (-1) by ring,
      ← T_add, ← T_add]
    norm_num
  rw [mul_sub, h1, h2, h3] at hmul; linear_combination hmul

/-- First derivative of the Hopf link Jones polynomial at `T = 1` equals `-6`. -/
theorem eval₂_one_derivative_braidJones_hopfLink :
    eval₂ (Int.castRingHom ℤ) 1
      (derivative (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 2⟩)) = -6 := by
  rw [eval₂_one_derivative_braidJones, componentCount_hopfLink, braidTotalLinking_hopfLink]
  norm_num

/-- The right-handed trefoil `⟨1, σ₀³⟩` has 1 link component. -/
theorem componentCount_trefoil :
    (⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ : MarkovBraid).componentCount = 1 := by
  rw [componentCount_eq_orbitCount]; apply orbitCount_eq_one_of_forall_sameCycle
  have h0 : BraidGroup.strand (n := 2) 0 = 0 := Fin.ext (by simp [BraidGroup.val_strand])
  have h1 : BraidGroup.strandSucc (n := 2) 0 = 1 := Fin.ext (by simp [BraidGroup.val_strandSucc])
  have hperm : BraidGroup.permHom 2 (BraidGroup.sigma (n := 2) 0 ^ 3) = Equiv.swap 0 1 := by
    rw [map_pow, BraidGroup.permHom_sigma, BraidGroup.transposition_eq_swap, h0, h1, pow_succ, sq,
      Equiv.swap_mul_self, one_mul]
  rw [hperm]; intro a b
  match a, b with
  | ⟨0, _⟩, ⟨0, _⟩ => exact ⟨0, rfl⟩
  | ⟨0, _⟩, ⟨1, _⟩ => exact ⟨1, rfl⟩
  | ⟨1, _⟩, ⟨0, _⟩ => exact ⟨1, rfl⟩
  | ⟨1, _⟩, ⟨1, _⟩ => exact ⟨0, rfl⟩

/-- The right-handed trefoil `⟨1, σ₀³⟩` has total linking number `0`. -/
theorem braidTotalLinking_trefoil :
    braidTotalLinking ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ = 0 :=
  braidTotalLinking_eq_zero_of_componentCount_eq_one componentCount_trefoil

/-- The Jones polynomial of the right-handed trefoil `⟨1, σ₀³⟩` is `T 2 + T 6 - T 8`. -/
theorem braidJones_trefoil :
    braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ = T 2 + T 6 - T 8 := by
  have hsk := braidJones_skein (n := 1) 1 (BraidGroup.sigma (n := 2) 0 ^ 2) 0
  have hp3 : BraidGroup.sigma (n := 2) 0 * BraidGroup.sigma (n := 2) 0 ^ 2 =
      BraidGroup.sigma (n := 2) 0 ^ 3 := by rw [← pow_succ']
  have hm1 : 1 * (BraidGroup.sigma (n := 2) 0)⁻¹ * BraidGroup.sigma (n := 2) 0 ^ 2 =
      BraidGroup.sigma (n := 2) 0 := by rw [one_mul, sq, ← mul_assoc, inv_mul_cancel, one_mul]
  rw [one_mul, hp3, hm1, one_mul, braidJones_hopfLink, braidJones_sigma_zero] at hsk
  have hmul := congrArg (T 2 * ·) hsk
  have h1 : T 2 * (T (-2) * braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩) =
      braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ := by
    rw [← mul_assoc, ← T_add]; simp
  have h2 : T 2 * (T 2 * (1 : ℤ[T;T⁻¹])) = T 4 := by rw [mul_one, ← T_add]; norm_num
  have h3 : (T 2 * ((T 1 - T (-1)) * -(T 1 + T 5)) : ℤ[T;T⁻¹]) = -(T 4 + T 8 - T 2 - T 6) := by
    rw [show (T 2 * ((T 1 - T (-1)) * -(T 1 + T 5)) : ℤ[T;T⁻¹]) =
        -(T 2 * T 1 * T 1 + T 2 * T 1 * T 5 - T 2 * T (-1) * T 1 - T 2 * T (-1) * T 5) by ring]
    simp only [← T_add]; ring_nf
  rw [mul_sub, h1, h2, h3] at hmul; linear_combination hmul

/-- The half-exponent compressed Jones polynomial of the right-handed trefoil is `T + T³ - T⁴`. -/
theorem jonesHalf_braidJones_trefoil :
    jonesHalf (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩) = T 1 + T 3 - T 4 := by
  have hev : rescale ℤ (-1) (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩) =
      braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩ := by
    have h := rescale_neg_one_braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩
    rwa [componentCount_trefoil, Nat.sub_self, pow_zero, one_smul] at h
  apply eval₂_C_injective_of_val_eq_T (u := genericUnit ℤ ^ 2) (k := 2)
    (by rw [Units.val_pow_eq_pow_val, genericUnit_val, sq, ← T_add]; rfl) (by decide)
  rw [eval₂_sq_jonesHalf_self hev, braidJones_trefoil]
  have hpow : ∀ n : ℤ,
      (((genericUnit ℤ ^ 2) ^ n : (ℤ[T;T⁻¹])ˣ) : ℤ[T;T⁻¹]) = T (2 * n) := fun n ↦ by
    rw [← zpow_natCast, ← zpow_mul, Nat.cast_ofNat, genericUnit_zpow_val]
  simp only [map_sub, map_add, eval₂_T, hpow]; ring_nf

/-- Second derivative of `W_trefoil(t)` at `t = 1` equals `-6`. -/
theorem eval₂_one_secondDeriv_jonesHalf_trefoil :
    eval₂ (Int.castRingHom ℤ) 1
      (derivative (derivative (jonesHalf (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩)))) =
      -6 := by
  rw [jonesHalf_braidJones_trefoil, map_sub, map_add, derivative_T, derivative_T, derivative_T]
  have hd : derivative (((1 : ℤ) : ℤ[T;T⁻¹]) * T (1 - 1) + ((3 : ℤ) : ℤ[T;T⁻¹]) * T (3 - 1) -
      ((4 : ℤ) : ℤ[T;T⁻¹]) * T (4 - 1)) = C 6 * T 1 - C 12 * T 2 := by
    rw [show (((1 : ℤ) : ℤ[T;T⁻¹]) * T (1 - 1) + ((3 : ℤ) : ℤ[T;T⁻¹]) * T (3 - 1) -
        ((4 : ℤ) : ℤ[T;T⁻¹]) * T (4 - 1)) =
        1 + C 3 * T 2 - C 4 * T 3 by simp]
    rw [map_sub, map_add, derivative_one, zero_add, derivative_C_mul_T, derivative_C_mul_T]
    norm_num
  rw [hd]
  simp only [map_sub, map_mul, eval₂_C, eval₂_T, one_zpow, Units.val_one, mul_one,
    Int.castRingHom_int, RingHom.id_apply]
  norm_num

/-- Second derivative of `V_trefoil(T)` at `T = 1` equals `-24`. -/
theorem eval₂_one_secondDeriv_braidJones_trefoil :
    eval₂ (Int.castRingHom ℤ) 1
      (derivative (derivative (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩))) = -24 := by
  rw [braidJones_trefoil, map_sub, map_add, derivative_T, derivative_T, derivative_T]
  have hd : derivative (((2 : ℤ) : ℤ[T;T⁻¹]) * T (2 - 1) + ((6 : ℤ) : ℤ[T;T⁻¹]) * T (6 - 1) -
      ((8 : ℤ) : ℤ[T;T⁻¹]) * T (8 - 1)) = C 2 + C 30 * T 4 - C 56 * T 6 := by
    rw [show (((2 : ℤ) : ℤ[T;T⁻¹]) * T (2 - 1) + ((6 : ℤ) : ℤ[T;T⁻¹]) * T (6 - 1) -
        ((8 : ℤ) : ℤ[T;T⁻¹]) * T (8 - 1)) =
        C 2 * T 1 + C 6 * T 5 - C 8 * T 7 by simp]
    rw [map_sub, map_add, derivative_C_mul_T, derivative_C_mul_T, derivative_C_mul_T]
    norm_num
  rw [hd]
  simp only [map_sub, map_add, map_mul, eval₂_C, eval₂_T, one_zpow, Units.val_one, mul_one,
    Int.castRingHom_int, RingHom.id_apply]
  norm_num

/-- For the right-handed trefoil, `W_trefoil(i) = -1` (reflecting Arf invariant `1`). -/
theorem eval₂_I_jonesHalf_trefoil :
    eval₂ (Int.castRingHom ℂ) unitI
      (jonesHalf (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩)) = -1 := by
  rw [jonesHalf_braidJones_trefoil]
  simp only [map_sub, map_add, eval₂_T, zpow_ofNat, Units.val_pow_eq_pow_val, val_unitI]
  linear_combination (-Complex.I ^ 2 + Complex.I + 1) * Complex.I_sq

/-- At `T = I`, the right-handed trefoil Jones polynomial has modulus `3` (its knot determinant). -/
theorem norm_eval₂_I_braidJones_trefoil :
    ‖eval₂ (Int.castRingHom ℂ) unitI (braidJones ⟨1, BraidGroup.sigma (n := 2) 0 ^ 3⟩)‖ = 3 := by
  rw [eval₂_sq_neg_one_braidJones unitI (by simp [unitI]),
    MarkovBraid.conwayPolynomial_sigma_pow_three]
  simp only [Polynomial.eval₂_add, Polynomial.eval₂_one, Polynomial.eval₂_pow, Polynomial.eval₂_X]
  have hz : (1 : ℂ) + (-2 * (unitI : ℂ)) ^ 2 = (-3 : ℂ) := by
    rw [val_unitI]; linear_combination 4 * Complex.I_sq
  rw [hz, norm_neg, Complex.norm_ofNat]

end KnotTheory.BMWTangleJonesRoots
