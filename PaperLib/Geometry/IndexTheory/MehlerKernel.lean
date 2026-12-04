/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.IndexTheory.MehlerAlgebra
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Mul

/-!
# Algebraic Mehler PDE, Top-Degree Hirzebruch Evaluation, and Radial Transport Integral

Proves that the Mehler generating polynomial `mehlerM k Ω` satisfies the exact Getzler model
transport PDE `t ∂_t M + E M + t H_0 M = 0`, deduces the transport recurrence
`(E + j) M_j = -H_0 M_{j - 1}`, evaluates `topExteriorCoeff (4 * k) (2^{-4k} tr(M_{2k}(0)))`
in terms of the Hirzebruch `L`-genus form, and proves the real-variable radial transport integral
for arbitrary `ℝ`-linear readouts.

## Main declarations

- `TauCeti.mehlerQ_pde`, `TauCeti.mehlerM_pde`: the scalar and matrix Mehler PDEs.
- `TauCeti.mehlerCoeff_zero`, `TauCeti.mehlerCoeff_recurrence`: initial value and transport
  recurrence for `mehlerCoeff k Ω j`.
- `TauCeti.mehlerCoeff_top_eval_zero`: top-degree evaluation of `mehlerCoeff k Ω (2 * k)` at `0`.
- `TauCeti.evalVec`, `TauCeti.contDiff_comp_evalVec`, `TauCeti.hasFDerivAt_comp_evalVec`,
  `TauCeti.radial_integral_mehlerCoeff`: real-variable evaluation and radial transport integral.
-/

public section

noncomputable section

open Finset Module Polynomial
open scoped ContDiff Matrix

namespace TauCeti

open PaperLib

/-! ### 1. Quadratic-form helpers and the scalar/matrix Mehler PDEs -/

section MehlerPDE

private lemma polyCovDeriv_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (Ω : Matrix (Fin n) (Fin n) R) (a : Fin n) (f : Polynomial (MvPolynomial (Fin n) R)) :
    polyCovDeriv Ω a f = liftPolyDeriv (mvPderiv n R a) f +
      Polynomial.C
        ((1 / 4 : ℝ) • ∑ b : Fin n, MvPolynomial.C (Ω a b) * MvPolynomial.X b) * f :=
  rfl

private lemma polyOscOp_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (Ω : Matrix (Fin n) (Fin n) R) (f : Polynomial (MvPolynomial (Fin n) R)) :
    polyOscOp Ω f = -∑ a : Fin n, polyCovDeriv Ω a (polyCovDeriv Ω a f) :=
  rfl

private lemma polyGetzlerModelOp_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    [Algebra ℚ R] (Ω : Matrix (Fin n) (Fin n) R)
    (M : Matrix (Finset (Fin n)) (Finset (Fin n)) (Polynomial (MvPolynomial (Fin n) R))) :
    polyGetzlerModelOp Ω M =
      M.map (polyOscOp Ω) + ((cliffQuadMat Ω).map (Polynomial.C.comp MvPolynomial.C)) * M :=
  rfl

private lemma mehlerARed_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    mehlerARed k Ω =
      ∑ j ∈ Finset.Icc 1 k,
        ((PowerSeries.coeff (2 * j) (hirzebruchLSeries ℚ) : ℚ) : ℝ) •
          ((Polynomial.X : Polynomial R) ^ (2 * j - 1) •
            (((1 / 2 : ℝ) • Ω) ^ (2 * j)).map Polynomial.C) :=
  rfl

private lemma mehlerLogJ_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    mehlerLogJ k Ω =
      ∑ j ∈ Finset.Icc 1 k,
        ((PowerSeries.coeff (2 * j)
          (PowerSeries.logOf (PowerSeries.rescale 2 (aHatSeries ℚ))) : ℚ) : ℝ) •
          (Polynomial.X ^ (2 * j) *
            Polynomial.C ((1 / 2 : ℝ) • Matrix.trace (((1 / 2 : ℝ) • Ω) ^ (2 * j)))) :=
  rfl

private lemma mehlerPhi_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    mehlerPhi k Ω =
      (1 / 4 : ℝ) • ∑ a : Fin n, ∑ b : Fin n,
        (mehlerARed k Ω a b).map MvPolynomial.C *
          Polynomial.C (MvPolynomial.X a * MvPolynomial.X b) :=
  rfl

private lemma mehlerLogU_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    mehlerLogU k Ω = (mehlerLogJ k Ω).map MvPolynomial.C - mehlerPhi k Ω :=
  rfl

private lemma mehlerQ_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    mehlerQ k Ω = IsNilpotent.exp (mehlerLogU k Ω) :=
  rfl

private lemma mehlerE_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    mehlerE k Ω =
      ∑ d ∈ Finset.range (2 * k + 1),
        ((d.factorial : ℝ)⁻¹) • ((Polynomial.X : Polynomial R) ^ d •
          ((-cliffQuadMat Ω) ^ d).map Polynomial.C) :=
  rfl

private lemma mehlerM_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) :
    mehlerM k Ω = mehlerQ k Ω • (mehlerE k Ω).map (Polynomial.map MvPolynomial.C) :=
  rfl

private lemma mehlerCoeff_eq {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (k : ℕ) (Ω : Matrix (Fin n) (Fin n) R) (j : ℕ) :
    mehlerCoeff k Ω j = (mehlerM k Ω).map fun p ↦ p.coeff j :=
  rfl

private def quadForm {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (M : Matrix (Fin n) (Fin n) (Polynomial R)) : Polynomial (MvPolynomial (Fin n) R) :=
  (1 / 4 : ℝ) • ∑ p : Fin n, ∑ q : Fin n,
    (M p q).map MvPolynomial.C * Polynomial.C (MvPolynomial.X p * MvPolynomial.X q)

private lemma quadForm_zero {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] :
    quadForm (0 : Matrix (Fin n) (Fin n) (Polynomial R)) = 0 := by
  simp [quadForm]

private lemma quadForm_add {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (M N : Matrix (Fin n) (Fin n) (Polynomial R)) :
    quadForm (M + N) = quadForm M + quadForm N := by
  simp only [quadForm, ← smul_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ by rw [Matrix.add_apply, Polynomial.map_add, add_mul]

private lemma quadForm_sub {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (M N : Matrix (Fin n) (Fin n) (Polynomial R)) :
    quadForm (M - N) = quadForm M - quadForm N := by
  simp only [quadForm, ← smul_sub]
  congr 1
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ by rw [Matrix.sub_apply, Polynomial.map_sub, sub_mul]

private lemma quadForm_neg {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (M : Matrix (Fin n) (Fin n) (Polynomial R)) :
    quadForm (-M) = -quadForm M := by
  rw [← zero_sub, quadForm_sub, quadForm_zero, zero_sub]

private lemma quadForm_smul {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (r : Polynomial R) (M : Matrix (Fin n) (Fin n) (Polynomial R)) :
    quadForm (r • M) = r.map MvPolynomial.C * quadForm M := by
  simp only [quadForm, mul_smul_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Matrix.smul_apply, smul_eq_mul, Polynomial.map_mul, mul_assoc]

private lemma quadForm_eq_zero_of_skew {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (M : Matrix (Fin n) (Fin n) (Polynomial R)) (hM : Mᵀ = -M) :
    quadForm M = 0 := by
  have h1 : quadForm M = -quadForm M := by
    rw [← quadForm_neg, ← hM]
    dsimp only [quadForm]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
    rw [Matrix.transpose_apply, mul_comm (MvPolynomial.X q)]
  have h2 : (2 : ℝ) • quadForm M = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h1
  have := congrArg ((1 / 2 : ℝ) • ·) h2
  rw [smul_smul, smul_zero] at this
  simpa using this

private lemma deriv_quadForm {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (M : Matrix (Fin n) (Fin n) (Polynomial R)) :
    Polynomial.derivative (quadForm M) = quadForm (M.map Polynomial.derivative) := by
  dsimp only [quadForm]
  rw [Polynomial.derivative_smul, map_sum]
  congr 1
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Polynomial.derivative_mul, Polynomial.derivative_C, mul_zero, add_zero,
    Polynomial.derivative_map, Matrix.map_apply]

private lemma bilinear_sum_eq_quadForm {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (M N : Matrix (Fin n) (Fin n) (Polynomial R)) :
    ∑ a : Fin n,
      ((1 / 2 : ℝ) • ∑ p : Fin n,
        (M a p).map MvPolynomial.C * Polynomial.C (MvPolynomial.X p)) *
      ((1 / 2 : ℝ) • ∑ q : Fin n,
        (N a q).map MvPolynomial.C * Polynomial.C (MvPolynomial.X q)) =
      quadForm (Mᵀ * N) := by
  simp_rw [smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [← Finset.smul_sum]
  dsimp only [quadForm]
  rw [show (1 / 2 : ℝ) * (1 / 2 : ℝ) = (1 / 4 : ℝ) by norm_num]
  congr 1
  trans (∑ a : Fin n, ∑ p : Fin n, ∑ q : Fin n,
      ((M a p).map MvPolynomial.C * (N a q).map MvPolynomial.C) *
        Polynomial.C (MvPolynomial.X p * MvPolynomial.X q))
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [map_mul]; ring
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← Finset.sum_mul, Matrix.mul_apply, Polynomial.map_sum]
    congr 1
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Matrix.transpose_apply, Polynomial.map_mul]

private lemma poly_X_mul_eq_zero_iff {S : Type*} [Semiring S] {p : Polynomial S} :
    Polynomial.X * p = 0 ↔ p = 0 := by
  constructor
  · intro h
    ext m
    have := congrArg (fun q : Polynomial S ↦ q.coeff (m + 1)) h
    simpa using this
  · rintro rfl; exact mul_zero _

private lemma liftPolyDeriv_real_smul {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    [Algebra ℚ R] (D : Derivation ℚ (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R))
    (hC : ∀ r : R, D (MvPolynomial.C r) = 0) (c : ℝ)
    (p : Polynomial (MvPolynomial (Fin n) R)) :
    liftPolyDeriv D (c • p) = c • liftPolyDeriv D p := by
  ext m
  rw [coeff_liftPolyDeriv, AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply,
    Algebra.smul_def, Algebra.smul_def, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
    show algebraMap ℝ (MvPolynomial (Fin n) R) c = MvPolynomial.C (algebraMap ℝ R c) from rfl,
    hC, mul_zero, add_zero, coeff_liftPolyDeriv]

private lemma mehlerQ_pde_gen {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (Ω : Matrix (Fin n) (Fin n) R) (hskew : Ωᵀ = -Ω)
    (A Ared : Matrix (Fin n) (Fin n) (Polynomial R))
    (logJ : Polynomial R) (u Q : Polynomial (MvPolynomial (Fin n) R))
    (hAred_symm : Aredᵀ = Ared)
    (hcomm : (((1 / 2 : ℝ) • Ω).map Polynomial.C) * Ared =
      Ared * (((1 / 2 : ℝ) • Ω).map Polynomial.C))
    (hX_Ared : (Polynomial.X : Polynomial R) • Ared = A - 1)
    (hRiccati : (Polynomial.X : Polynomial R) • A.map Polynomial.derivative =
      A - A ^ 2 + ((Polynomial.X : Polynomial R) ^ 2) •
        (((1 / 2 : ℝ) • Ω) ^ 2).map Polynomial.C)
    (hLogJ : Polynomial.X * Polynomial.derivative logJ =
      -((1 / 2 : ℝ) • (Polynomial.X * Matrix.trace Ared)))
    (hu_eq : u = logJ.map MvPolynomial.C - quadForm Ared)
    (hQ_dt : polyDeriv (MvPolynomial (Fin n) R) Q = polyDeriv (MvPolynomial (Fin n) R) u * Q)
    (hQ_da : ∀ a : Fin n, liftPolyDeriv (mvPderiv n R a) Q =
      liftPolyDeriv (mvPderiv n R a) u * Q)
    (hQ_eu : liftPolyDeriv (mvEulerOp n R) Q = liftPolyDeriv (mvEulerOp n R) u * Q) :
    Polynomial.X * polyDeriv (MvPolynomial (Fin n) R) Q +
      liftPolyDeriv (mvEulerOp n R) Q +
      Polynomial.X * polyOscOp Ω Q = 0 := by
  let S := MvPolynomial (Fin n) R
  let B : Matrix (Fin n) (Fin n) R := (1 / 2 : ℝ) • Ω
  let BC : Matrix (Fin n) (Fin n) (Polynomial R) := B.map Polynomial.C
  let Φ : Polynomial S := quadForm Ared
  have hB_skew : Bᵀ = -B := by rw [Matrix.transpose_smul, hskew, smul_neg]
  have hBC_skew : BCᵀ = -BC := by
    rw [← Matrix.transpose_map, hB_skew,
      Matrix.map_neg Polynomial.C (fun a ↦ map_neg Polynomial.C a)]
  have hda_C : ∀ (a : Fin n) (r : R), mvPderiv n R a (MvPolynomial.C r) = 0 := fun a r ↦ by
    rw [mvPderiv_apply, MvPolynomial.pderiv_C]
  have heu_C : ∀ r : R, mvEulerOp n R (MvPolynomial.C r) = 0 := fun r ↦ mvEulerOp_C n R r
  have hda_Cmap : ∀ (a : Fin n) (p : Polynomial R),
      liftPolyDeriv (mvPderiv n R a) (p.map MvPolynomial.C) = 0 := fun a p ↦ by
    ext m; rw [coeff_liftPolyDeriv, Polynomial.coeff_map, mvPderiv_apply, MvPolynomial.pderiv_C,
      Polynomial.coeff_zero]
  have heu_Cmap : ∀ p : Polynomial R,
      liftPolyDeriv (mvEulerOp n R) (p.map MvPolynomial.C) = 0 := fun p ↦ by
    ext m; rw [coeff_liftPolyDeriv, Polynomial.coeff_map, mvEulerOp_C, Polynomial.coeff_zero]
  have hda_u : ∀ a : Fin n,
      liftPolyDeriv (mvPderiv n R a) u =
        -((1 / 2 : ℝ) • ∑ b : Fin n,
          (Ared a b).map MvPolynomial.C * Polynomial.C (MvPolynomial.X b)) := by
    intro a
    rw [hu_eq, map_sub, hda_Cmap, zero_sub, quadForm,
      liftPolyDeriv_real_smul _ (hda_C a), map_sum]
    congr 1
    have hinner : ∀ i : Fin n,
        liftPolyDeriv (mvPderiv n R a)
          (∑ j : Fin n, (Ared i j).map MvPolynomial.C *
            Polynomial.C (MvPolynomial.X i * MvPolynomial.X j)) =
          ∑ j : Fin n, (Ared i j).map MvPolynomial.C *
            Polynomial.C (MvPolynomial.pderiv a (MvPolynomial.X i * MvPolynomial.X j)) := by
      intro i; rw [map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hda_Cmap, mul_zero, add_zero,
        liftPolyDeriv_C, mvPderiv_apply]
    simp_rw [hinner, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, map_add, mul_add,
      Finset.sum_add_distrib]
    have h1 : (∑ i : Fin n, ∑ j : Fin n,
        (Ared i j).map MvPolynomial.C *
          Polynomial.C (MvPolynomial.X i * (Pi.single (M := fun _ : Fin n ↦ S) a 1 j))) =
        ∑ b : Fin n, (Ared a b).map MvPolynomial.C * Polynomial.C (MvPolynomial.X b) := by
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Pi.single_apply, mul_ite, mul_one, mul_zero, apply_ite Polynomial.C, map_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsym : Ared b a = Ared a b := by
        simpa [Matrix.transpose_apply] using congrFun (congrFun hAred_symm a) b
      rw [hsym]
    have h2 : (∑ i : Fin n, ∑ j : Fin n,
        (Ared i j).map MvPolynomial.C *
          Polynomial.C ((Pi.single (M := fun _ : Fin n ↦ S) a 1 i) * MvPolynomial.X j)) =
        ∑ b : Fin n, (Ared a b).map MvPolynomial.C * Polynomial.C (MvPolynomial.X b) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ ↦ ?_
      simp only [Pi.single_apply, ite_mul, one_mul, zero_mul, apply_ite Polynomial.C, map_zero,
        mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [h1, h2, ← two_smul ℝ, smul_smul]; norm_num
  have hda2_u : ∀ a : Fin n,
      liftPolyDeriv (mvPderiv n R a) (liftPolyDeriv (mvPderiv n R a) u) =
        -((1 / 2 : ℝ) • (Ared a a).map MvPolynomial.C) := by
    intro a
    rw [hda_u, map_neg, liftPolyDeriv_real_smul _ (hda_C a), map_sum]
    congr 2
    have hterm : ∀ b : Fin n,
        liftPolyDeriv (mvPderiv n R a)
          ((Ared a b).map MvPolynomial.C * Polynomial.C (MvPolynomial.X b)) =
          if b = a then (Ared a a).map MvPolynomial.C else 0 := fun b ↦ by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hda_Cmap, mul_zero, add_zero,
        liftPolyDeriv_C, mvPderiv_apply, MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs with h
      · subst h; rw [map_one, mul_one]
      · rw [map_zero, mul_zero]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  have heu_u : liftPolyDeriv (mvEulerOp n R) u = -((2 : ℝ) • Φ) := by
    rw [hu_eq, map_sub, heu_Cmap, zero_sub]
    congr 1
    dsimp only [Φ, quadForm]
    rw [liftPolyDeriv_real_smul _ heu_C, map_sum, smul_comm (2 : ℝ)]
    congr 1; rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, heu_Cmap, mul_zero, add_zero,
      liftPolyDeriv_C, mvEulerOp_X_mul_X, map_mul, map_ofNat, ← mul_assoc,
      mul_comm _ (2 : Polynomial S), mul_assoc, Algebra.smul_def, map_ofNat]
  let Lvec : Fin n → Polynomial S := fun a ↦
    (1 / 2 : ℝ) • ∑ b : Fin n, (BC a b).map MvPolynomial.C * Polynomial.C (MvPolynomial.X b)
  have hLvec_eq : ∀ a : Fin n,
      Polynomial.C ((1 / 4 : ℝ) • ∑ b : Fin n, MvPolynomial.C (Ω a b) * MvPolynomial.X b) =
        Lvec a := fun a ↦ by
    dsimp only [Lvec, BC, B]
    rw [Algebra.smul_def, map_mul, map_sum,
      show Polynomial.C (algebraMap ℝ S (1 / 4)) = algebraMap ℝ (Polynomial S) (1 / 4) from rfl,
      ← Algebra.smul_def]
    have hterm : ∀ b : Fin n,
        Polynomial.C (MvPolynomial.C (Ω a b) * MvPolynomial.X b) =
          (2 : ℝ) • (((((1 / 2 : ℝ) • Ω).map Polynomial.C) a b).map MvPolynomial.C *
            Polynomial.C (MvPolynomial.X b)) := fun b ↦ by
      rw [Matrix.map_apply, Matrix.smul_apply, Polynomial.map_C,
        show MvPolynomial.C ((1 / 2 : ℝ) • Ω a b) = (1 / 2 : ℝ) • MvPolynomial.C (Ω a b) by
          simp [Algebra.smul_def],
        show Polynomial.C ((1 / 2 : ℝ) • MvPolynomial.C (Ω a b)) =
          (1 / 2 : ℝ) • Polynomial.C (MvPolynomial.C (Ω a b)) by simp [Algebra.smul_def],
        smul_mul_assoc, smul_smul, show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, one_smul, map_mul]
    simp_rw [hterm, ← Finset.smul_sum, smul_smul]; norm_num
  have hda_Lvec : ∀ a : Fin n, liftPolyDeriv (mvPderiv n R a) (Lvec a) = 0 := by
    intro a
    have hdiag : B a a = 0 := by
      have h := congrFun (congrFun hB_skew a) a
      simp only [Matrix.transpose_apply, Matrix.neg_apply] at h
      have h2 : (2 : ℝ) • B a a = 0 := by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr h
      have := congrArg ((1 / 2 : ℝ) • ·) h2
      rw [smul_smul, smul_zero] at this; simpa using this
    dsimp only [Lvec]
    rw [liftPolyDeriv_real_smul _ (hda_C a), map_sum]
    have hzero : ∑ b : Fin n,
        liftPolyDeriv (mvPderiv n R a)
          ((BC a b).map MvPolynomial.C * Polynomial.C (MvPolynomial.X b)) = 0 := by
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, hda_Cmap, mul_zero, add_zero,
        liftPolyDeriv_C, mvPderiv_apply, MvPolynomial.pderiv_X, Pi.single_apply]
      split_ifs with h
      · subst h
        dsimp only [BC]
        rw [Matrix.map_apply, hdiag, map_zero, Polynomial.map_zero, zero_mul]
      · rw [map_zero, mul_zero]
    rw [hzero, smul_zero]
  have hD2_Q : ∀ a : Fin n,
      polyCovDeriv Ω a (polyCovDeriv Ω a Q) =
        (liftPolyDeriv (mvPderiv n R a) (liftPolyDeriv (mvPderiv n R a) u) +
          (liftPolyDeriv (mvPderiv n R a) u) ^ 2 +
          (2 : Polynomial S) * Lvec a * liftPolyDeriv (mvPderiv n R a) u +
          (Lvec a) ^ 2) * Q := fun a ↦ by
    rw [polyCovDeriv_eq, polyCovDeriv_eq, hLvec_eq a, hQ_da a, ← add_mul,
      Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, hda_Lvec a, add_zero, hQ_da a]
    ring
  have hcross : ∑ a : Fin n, Lvec a * liftPolyDeriv (mvPderiv n R a) u = 0 := by
    have hskew_prod : (BCᵀ * Ared)ᵀ = -(BCᵀ * Ared) := by
      rw [Matrix.transpose_mul, Matrix.transpose_transpose, hAred_symm, hBC_skew,
        Matrix.neg_mul, neg_neg, hcomm]
    simp_rw [hda_u, mul_neg]
    rw [Finset.sum_neg_distrib, bilinear_sum_eq_quadForm BC Ared,
      quadForm_eq_zero_of_skew (BCᵀ * Ared) hskew_prod, neg_zero]
  have hda_u_sq : ∑ a : Fin n, (liftPolyDeriv (mvPderiv n R a) u) ^ 2 =
      quadForm (Ared ^ 2) := by
    simp_rw [hda_u, neg_sq, sq]
    rw [bilinear_sum_eq_quadForm Ared Ared, hAred_symm]
  have hLvec_sq : ∑ a : Fin n, (Lvec a) ^ 2 = -quadForm ((B ^ 2).map Polynomial.C) := by
    simp_rw [sq]
    rw [bilinear_sum_eq_quadForm BC BC, hBC_skew, Matrix.neg_mul, quadForm_neg,
      Matrix.map_mul (f := Polynomial.C)]
  have htr_da2 : ∑ a : Fin n,
      liftPolyDeriv (mvPderiv n R a) (liftPolyDeriv (mvPderiv n R a) u) =
      -((1 / 2 : ℝ) • (Matrix.trace Ared).map MvPolynomial.C) := by
    simp_rw [hda2_u]
    rw [Finset.sum_neg_distrib, ← Finset.smul_sum, Matrix.trace, Polynomial.map_sum]
    rfl
  have hosc_Q : polyOscOp Ω Q =
      ((1 / 2 : ℝ) • (Matrix.trace Ared).map MvPolynomial.C -
        quadForm (Ared ^ 2) + quadForm ((B ^ 2).map Polynomial.C)) * Q := by
    rw [polyOscOp_eq]
    simp_rw [hD2_Q]
    rw [← Finset.sum_mul, ← neg_mul]
    congr 1
    simp only [Finset.sum_add_distrib, htr_da2, hda_u_sq, hLvec_sq]
    have h2c : ∑ a : Fin n,
        (2 : Polynomial S) * Lvec a * liftPolyDeriv (mvPderiv n R a) u = 0 := by
      simp_rw [mul_assoc]; rw [← Finset.mul_sum, hcross, mul_zero]
    rw [h2c, add_zero]; abel
  rw [hQ_dt, hQ_eu, hosc_Q, ← mul_assoc, ← mul_assoc, ← add_mul, ← add_mul]
  suffices hfac : Polynomial.X * polyDeriv S u +
      liftPolyDeriv (mvEulerOp n R) u +
      Polynomial.X * ((1 / 2 : ℝ) • (Matrix.trace Ared).map MvPolynomial.C -
        quadForm (Ared ^ 2) + quadForm ((B ^ 2).map Polynomial.C)) = 0 by
    rw [hfac, zero_mul]
  refine poly_X_mul_eq_zero_iff.mp ?_
  have htrace_part : Polynomial.X * polyDeriv S (logJ.map MvPolynomial.C) +
      Polynomial.X * ((1 / 2 : ℝ) • (Matrix.trace Ared).map MvPolynomial.C) = 0 := by
    have hmap := congrArg (Polynomial.map (MvPolynomial.C (σ := Fin n))) hLogJ
    simp only [Polynomial.map_mul, Polynomial.map_X, Polynomial.map_neg] at hmap
    have hsm : Polynomial.map (MvPolynomial.C (σ := Fin n))
        ((1 / 2 : ℝ) • (Polynomial.X * Matrix.trace Ared)) =
        Polynomial.X * ((1 / 2 : ℝ) • (Matrix.trace Ared).map MvPolynomial.C) := by
      rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm, Polynomial.map_mul,
        Polynomial.map_mul, Polynomial.map_X]
      congr 2
      change Polynomial.map MvPolynomial.C (Polynomial.C (algebraMap ℝ R (1 / 2))) =
        Polynomial.C (MvPolynomial.C (algebraMap ℝ R (1 / 2)))
      exact Polynomial.map_C _
    rw [polyDeriv_apply, Polynomial.derivative_map, hmap, hsm, neg_add_cancel]
  have hXPhi : Polynomial.X * Φ = quadForm (A - 1) := by
    dsimp only [Φ]
    rw [← hX_Ared, quadForm_smul, Polynomial.map_X]
  have hX2_dPhi : Polynomial.X * (Polynomial.X * polyDeriv S Φ) =
      quadForm ((Polynomial.X : Polynomial R) • A.map Polynomial.derivative - (A - 1)) := by
    have hd_XPhi : Polynomial.derivative (Polynomial.X * Φ) =
        Φ + Polynomial.X * Polynomial.derivative Φ := by
      rw [Polynomial.derivative_mul, Polynomial.derivative_X, one_mul]
    have hd_A1 : (A - 1).map Polynomial.derivative = A.map Polynomial.derivative := by
      apply Matrix.ext; intro p q
      simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.one_apply, Polynomial.derivative_sub]
      split_ifs <;> simp
    have hmul := congrArg (Polynomial.X * ·) hd_XPhi
    rw [hXPhi, deriv_quadForm, hd_A1, mul_add, hXPhi] at hmul
    rw [show Polynomial.X * quadForm (A.map Polynomial.derivative) =
        quadForm ((Polynomial.X : Polynomial R) • A.map Polynomial.derivative) by
      rw [quadForm_smul, Polynomial.map_X]] at hmul
    rw [polyDeriv_apply, quadForm_sub]
    linear_combination -hmul
  have hX_eu : Polynomial.X * liftPolyDeriv (mvEulerOp n R) u =
      quadForm (-((2 : Polynomial R) • (A - 1))) := by
    rw [heu_u, mul_neg, mul_smul_comm, hXPhi, quadForm_neg, quadForm_smul, Polynomial.map_ofNat,
      two_smul, two_mul]
  have hX2_Ared2 : Polynomial.X * (Polynomial.X * quadForm (Ared ^ 2)) =
      quadForm ((A - 1) ^ 2) := by
    rw [← mul_assoc, ← sq, ← Polynomial.map_X (f := MvPolynomial.C), ← Polynomial.map_pow,
      ← quadForm_smul]
    congr 1
    rw [← hX_Ared, sq, sq, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  have hX2_B2 : Polynomial.X * (Polynomial.X * quadForm ((B ^ 2).map Polynomial.C)) =
      quadForm (((Polynomial.X : Polynomial R) ^ 2) • (B ^ 2).map Polynomial.C) := by
    rw [← mul_assoc, ← sq, ← Polynomial.map_X (f := MvPolynomial.C), ← Polynomial.map_pow,
      ← quadForm_smul]
  have hsplit_dt : polyDeriv S u = polyDeriv S (logJ.map MvPolynomial.C) - polyDeriv S Φ := by
    rw [hu_eq, map_sub]
  have hcomb : Polynomial.X * (Polynomial.X * polyDeriv S u +
      liftPolyDeriv (mvEulerOp n R) u +
      Polynomial.X * ((1 / 2 : ℝ) • (Matrix.trace Ared).map MvPolynomial.C -
        quadForm (Ared ^ 2) + quadForm ((B ^ 2).map Polynomial.C))) =
      Polynomial.X * (Polynomial.X * polyDeriv S (logJ.map MvPolynomial.C) +
        Polynomial.X * ((1 / 2 : ℝ) • (Matrix.trace Ared).map MvPolynomial.C)) -
      Polynomial.X * (Polynomial.X * polyDeriv S Φ) +
      Polynomial.X * liftPolyDeriv (mvEulerOp n R) u -
      Polynomial.X * (Polynomial.X * quadForm (Ared ^ 2)) +
      Polynomial.X * (Polynomial.X * quadForm ((B ^ 2).map Polynomial.C)) := by
    rw [hsplit_dt]; ring
  rw [hcomb, htrace_part, mul_zero, zero_sub, hX2_dPhi, hX_eu, hX2_Ared2, hX2_B2, ← quadForm_neg,
    ← quadForm_add, ← quadForm_sub, ← quadForm_add]
  have hmat_zero : -((Polynomial.X : Polynomial R) • A.map Polynomial.derivative - (A - 1)) +
      -((2 : Polynomial R) • (A - 1)) - (A - 1) ^ 2 +
      ((Polynomial.X : Polynomial R) ^ 2) • (B ^ 2).map Polynomial.C = 0 := by
    rw [hRiccati]
    have h2 : (2 : Polynomial R) • (A - 1) = (A - 1) + (A - 1) := two_smul _ _
    have hsq : (A - 1) ^ 2 = A ^ 2 - A - A + 1 := by
      rw [sq, sub_mul, mul_sub, mul_sub, one_mul, mul_one, mul_one, ← sq]; abel
    rw [h2, hsq]; abel
  rw [hmat_zero, quadForm_zero]

private lemma comm_half_mehlerARed_gen {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (k : ℕ) (B : Matrix (Fin n) (Fin n) R) :
    let BC : Matrix (Fin n) (Fin n) (Polynomial R) := B.map Polynomial.C
    let Ared : Matrix (Fin n) (Fin n) (Polynomial R) :=
      ∑ j ∈ Finset.Icc 1 k,
        ((PowerSeries.coeff (2 * j) (hirzebruchLSeries ℚ) : ℚ) : ℝ) •
          ((Polynomial.X : Polynomial R) ^ (2 * j - 1) • (B ^ (2 * j)).map Polynomial.C)
    BC * Ared = Ared * BC := by
  intro BC Ared
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  congr 2
  have hpow : ∀ m : ℕ, (B ^ m).map Polynomial.C = BC ^ m := fun m ↦ by
    induction m with
    | zero => exact Matrix.map_one Polynomial.C (map_zero _) (map_one _)
    | succ r ih => rw [pow_succ, pow_succ, ← ih]; exact Matrix.map_mul (f := Polynomial.C)
  rw [hpow (2 * j), ← pow_succ', ← pow_succ]

private lemma mehlerQ_deriv_t (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    polyDeriv _ (mehlerQ k Ω) = polyDeriv _ (mehlerLogU k Ω) * mehlerQ k Ω := by
  have hu4 : PolyMvMemGe 4 (mehlerLogU k Ω) := mehlerLogU_mem_ge_four k Ω hdeg
  rw [mehlerQ_eq]
  exact derivation_exp_of_pow_zero (polyDeriv _)
    (mehlerLogU_pow_eq_zero_of_gt k (k + 1) Ω hdeg (by omega))
    (polyMvMemGe_eq_zero (by omega)
      (polyMvMemGe_mul (polyMvMemGe_pow hu4 k) (polyMvMemGe_polyDeriv hu4)))

private lemma mehlerQ_deriv_pderiv (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ))
    (a : Fin (4 * k)) :
    liftPolyDeriv (mvPderiv (4 * k) (EvenExterior (4 * k)) a) (mehlerQ k Ω) =
      liftPolyDeriv (mvPderiv (4 * k) (EvenExterior (4 * k)) a) (mehlerLogU k Ω) *
        mehlerQ k Ω := by
  have hu4 : PolyMvMemGe 4 (mehlerLogU k Ω) := mehlerLogU_mem_ge_four k Ω hdeg
  rw [mehlerQ_eq]
  exact derivation_exp_of_pow_zero (liftPolyDeriv (mvPderiv (4 * k) (EvenExterior (4 * k)) a))
    (mehlerLogU_pow_eq_zero_of_gt k (k + 1) Ω hdeg (by omega))
    (polyMvMemGe_eq_zero (by omega)
      (polyMvMemGe_mul (polyMvMemGe_pow hu4 k) (polyMvMemGe_polyPderiv a hu4)))

private lemma mehlerQ_deriv_euler (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    liftPolyDeriv (mvEulerOp (4 * k) (EvenExterior (4 * k))) (mehlerQ k Ω) =
      liftPolyDeriv (mvEulerOp (4 * k) (EvenExterior (4 * k))) (mehlerLogU k Ω) *
        mehlerQ k Ω := by
  have hu4 : PolyMvMemGe 4 (mehlerLogU k Ω) := mehlerLogU_mem_ge_four k Ω hdeg
  rw [mehlerQ_eq]
  exact derivation_exp_of_pow_zero (liftPolyDeriv (mvEulerOp (4 * k) (EvenExterior (4 * k))))
    (mehlerLogU_pow_eq_zero_of_gt k (k + 1) Ω hdeg (by omega))
    (polyMvMemGe_eq_zero (by omega)
      (polyMvMemGe_mul (polyMvMemGe_pow hu4 k) (polyMvMemGe_polyEuler hu4)))

private lemma mehlerPhi_eq_quadForm (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) :
    mehlerPhi k Ω = quadForm (mehlerARed k Ω) :=
  mehlerPhi_eq k Ω

private lemma mehlerLogU_eq_sub_quadForm (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) :
    mehlerLogU k Ω =
      (mehlerLogJ k Ω).map MvPolynomial.C - quadForm (mehlerARed k Ω) := by
  rw [mehlerLogU_eq, mehlerPhi_eq_quadForm]

/-- **Scalar Mehler PDE**:
`t ∂_t Q + E Q + t H_osc Q = 0` in `Polynomial (MvPolynomial (Fin (4 * k)) (EvenExterior (4 * k)))`.
-/
theorem mehlerQ_pde (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) (hskew : Ωᵀ = -Ω)
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    Polynomial.X * polyDeriv _ (mehlerQ k Ω) +
      liftPolyDeriv (mvEulerOp (4 * k) (EvenExterior (4 * k))) (mehlerQ k Ω) +
      Polynomial.X * polyOscOp Ω (mehlerQ k Ω) = 0 := by
  have hcomm : (((1 / 2 : ℝ) • Ω).map Polynomial.C) * mehlerARed k Ω =
      mehlerARed k Ω * (((1 / 2 : ℝ) • Ω).map Polynomial.C) := by
    rw [mehlerARed_eq]
    exact comm_half_mehlerARed_gen k ((1 / 2 : ℝ) • Ω)
  have hric : ∀ m, 2 * k < m → ((1 / 2 : ℝ) • Ω) ^ m = 0 := fun m hm ↦
    halfCurvature_pow_eq_zero_of_gt Ω hdeg (by omega)
  exact mehlerQ_pde_gen Ω hskew (mehlerA k Ω) (mehlerARed k Ω) (mehlerLogJ k Ω)
    (mehlerLogU k Ω) (mehlerQ k Ω) (mehlerARed_transpose k Ω hskew) hcomm
    (X_smul_mehlerARed k Ω) (mehlerA_riccati k Ω hric) (X_mul_deriv_mehlerLogJ k Ω)
    (mehlerLogU_eq_sub_quadForm k Ω) (mehlerQ_deriv_t k Ω hdeg)
    (mehlerQ_deriv_pderiv k Ω hdeg) (mehlerQ_deriv_euler k Ω hdeg)

private lemma mehlerM_pde_gen {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] [Algebra ℚ R]
    (Ω : Matrix (Fin n) (Fin n) R)
    (Q : Polynomial (MvPolynomial (Fin n) R))
    (E0 : Matrix (Finset (Fin n)) (Finset (Fin n)) (Polynomial R))
    (hQ : Polynomial.X * polyDeriv (MvPolynomial (Fin n) R) Q +
      liftPolyDeriv (mvEulerOp n R) Q + Polynomial.X * polyOscOp Ω Q = 0)
    (hE : E0.map Polynomial.derivative = (-cliffQuadMat Ω).map Polynomial.C * E0)
    (I J : Finset (Fin n)) :
    let E : Matrix (Finset (Fin n)) (Finset (Fin n)) (Polynomial (MvPolynomial (Fin n) R)) :=
      E0.map (Polynomial.map MvPolynomial.C)
    let M : Matrix (Finset (Fin n)) (Finset (Fin n)) (Polynomial (MvPolynomial (Fin n) R)) :=
      Q • E
    Polynomial.X * polyDeriv (MvPolynomial (Fin n) R) (M I J) +
      liftPolyDeriv (mvEulerOp n R) (M I J) +
      Polynomial.X * polyGetzlerModelOp Ω M I J = 0 := by
  intro E M
  let S := MvPolynomial (Fin n) R
  let fCC : R →+* Polynomial S := (Polynomial.C : S →+* Polynomial S).comp MvPolynomial.C
  have hE_pderiv : ∀ (a : Fin n) (I₁ J₁),
      liftPolyDeriv (mvPderiv n R a) (E I₁ J₁) = 0 := fun a I₁ J₁ ↦ by
    ext m
    rw [coeff_liftPolyDeriv]
    dsimp only [E]
    rw [Matrix.map_apply, Polynomial.coeff_map, mvPderiv_apply, MvPolynomial.pderiv_C,
      Polynomial.coeff_zero]
  have hE_euler : ∀ I₁ J₁, liftPolyDeriv (mvEulerOp n R) (E I₁ J₁) = 0 := fun I₁ J₁ ↦ by
    ext m
    rw [coeff_liftPolyDeriv]
    dsimp only [E]
    rw [Matrix.map_apply, Polynomial.coeff_map, mvEulerOp_C, Polynomial.coeff_zero]
  have hE_cov : ∀ a f I₁ J₁,
      polyCovDeriv Ω a (f * E I₁ J₁) = polyCovDeriv Ω a f * E I₁ J₁ := fun a f I₁ J₁ ↦ by
    rw [polyCovDeriv_eq, polyCovDeriv_eq, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hE_pderiv a I₁ J₁, mul_zero, zero_add, mul_comm (E I₁ J₁), ← mul_assoc, ← add_mul]
  have hE_osc : polyOscOp Ω (M I J) = polyOscOp Ω Q * E I J := by
    dsimp only [M]
    rw [Matrix.smul_apply, smul_eq_mul, polyOscOp_eq, polyOscOp_eq]
    simp_rw [hE_cov]
    rw [← Finset.sum_mul, neg_mul]
  have hE_dt : polyDeriv S (E I J) = -((cliffQuadMat Ω).map fCC * E) I J := by
    dsimp only [E]
    rw [polyDeriv_apply, Matrix.map_apply, Polynomial.derivative_map]
    have h1 := congrFun (congrFun hE I) J
    rw [Matrix.map_apply] at h1
    rw [h1, Matrix.mul_apply, Polynomial.map_sum, Matrix.mul_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun K _ ↦ ?_
    rw [Polynomial.map_mul, Matrix.map_apply, Matrix.neg_apply, map_neg,
      Polynomial.map_neg, Polynomial.map_C, neg_mul, Matrix.map_apply, Matrix.map_apply]
    rfl
  have hM_dt : polyDeriv S (M I J) =
      polyDeriv S Q * E I J - ((cliffQuadMat Ω).map fCC * M) I J := by
    dsimp only [M]
    rw [Matrix.smul_apply, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hE_dt, Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul]
    ring
  have hM_eu : liftPolyDeriv (mvEulerOp n R) (M I J) =
      liftPolyDeriv (mvEulerOp n R) Q * E I J := by
    dsimp only [M]
    rw [Matrix.smul_apply, smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      hE_euler, mul_zero, zero_add, mul_comm]
  have hM_H0 : polyGetzlerModelOp Ω M I J =
      polyOscOp Ω Q * E I J + ((cliffQuadMat Ω).map fCC * M) I J := by
    rw [polyGetzlerModelOp_eq, Matrix.add_apply, Matrix.map_apply, hE_osc]
  rw [hM_dt, hM_eu, hM_H0]
  linear_combination hQ * E I J

/-- **Full matrix Mehler PDE**:
`t ∂_t M + E M + t H_0 M = 0` entrywise for `M = mehlerM k Ω`. -/
theorem mehlerM_pde (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) (hskew : Ωᵀ = -Ω)
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ))
    (I J : Finset (Fin (4 * k))) :
    Polynomial.X * polyDeriv _ (mehlerM k Ω I J) +
      liftPolyDeriv (mvEulerOp (4 * k) (EvenExterior (4 * k))) (mehlerM k Ω I J) +
      Polynomial.X * polyGetzlerModelOp Ω (mehlerM k Ω) I J = 0 := by
  rw [mehlerM_eq]
  exact mehlerM_pde_gen Ω (mehlerQ k Ω) (mehlerE k Ω) (mehlerQ_pde k Ω hskew hdeg)
    (deriv_mehlerE k Ω (cliffQuadMat_pow_eq_zero_of_gt Ω hdeg (by omega))) I J

/-- At `j = 0`, `(mehlerQ k Ω).coeff 0 = 1`. -/
theorem mehlerQ_coeff_zero (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    (mehlerQ k Ω).coeff 0 = 1 := by
  have hu0 : (mehlerLogU k Ω).coeff 0 = 0 := by
    rw [mehlerLogU_eq, Polynomial.coeff_sub, Polynomial.coeff_map, mehlerLogJ_eq,
      Polynomial.finsetSum_coeff, Finset.sum_eq_zero, map_zero, zero_sub, neg_eq_zero]
    · rw [mehlerPhi_eq, AddMonoidAlgebra.coeff_smul_apply, Polynomial.finsetSum_coeff,
        Finset.sum_eq_zero, smul_zero]
      intro a _
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_zero]
      intro b _
      rw [Polynomial.coeff_mul_C, Polynomial.coeff_map, mehlerARed_eq, Matrix.sum_apply,
        Polynomial.finsetSum_coeff, Finset.sum_eq_zero, map_zero, zero_mul]
      intro j hj
      have ⟨h1, _⟩ := Finset.mem_Icc.mp hj
      rw [Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.map_apply,
        AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow_mul']
      simp only [show ¬(2 * j - 1 ≤ 0) by omega, ↓reduceIte, smul_zero]
    · intro j hj
      have ⟨h1, _⟩ := Finset.mem_Icc.mp hj
      rw [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow_mul']
      simp only [show ¬(2 * j ≤ 0) by omega, ↓reduceIte, smul_zero]
  rw [mehlerQ_eq, IsNilpotent.exp_eq_sum (mehlerLogU_pow_eq_zero_of_gt k (k + 1) Ω hdeg (by omega)),
    Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  have hrest : ∑ m ∈ Finset.range k,
      ((((m + 1).factorial : ℚ)⁻¹) • (mehlerLogU k Ω) ^ (m + 1)).coeff 0 = 0 := by
    refine Finset.sum_eq_zero fun m _ ↦ ?_
    rw [AddMonoidAlgebra.coeff_smul_apply, pow_succ, Polynomial.mul_coeff_zero, hu0, mul_zero,
      smul_zero]
  rw [hrest, zero_add]; simp

/-- At `j = 0`, `mehlerCoeff k Ω 0 = 1`. -/
theorem mehlerCoeff_zero (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    mehlerCoeff k Ω 0 = 1 := by
  have hQ0 : (mehlerQ k Ω).coeff 0 = 1 := mehlerQ_coeff_zero k Ω hdeg
  have hE0 : (mehlerE k Ω).map (fun p ↦ p.coeff 0) = 1 := by
    apply Matrix.ext; intro I J
    rw [Matrix.map_apply, mehlerE_eq, Matrix.sum_apply, Polynomial.finsetSum_coeff,
      Finset.sum_range_succ']
    have hrest : ∑ d ∈ Finset.range (2 * k),
        ((((d + 1).factorial : ℝ)⁻¹ •
          ((Polynomial.X : Polynomial (EvenExterior (4 * k))) ^ (d + 1) •
            ((-cliffQuadMat Ω) ^ (d + 1)).map Polynomial.C)) I J).coeff 0 = 0 := by
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      simp [Matrix.smul_apply]
    rw [hrest, zero_add]; simp [Matrix.one_apply]; split_ifs <;> simp
  apply Matrix.ext; intro I J
  rw [mehlerCoeff_eq, Matrix.map_apply, mehlerM_eq, Matrix.smul_apply, smul_eq_mul,
    Polynomial.mul_coeff_zero, hQ0, one_mul, Matrix.map_apply, Polynomial.coeff_map]
  have := congrFun (congrFun hE0 I) J
  rw [Matrix.map_apply] at this
  rw [this, Matrix.one_apply, Matrix.one_apply]
  split_ifs <;> simp

private lemma mul_natCast_add_one_eq_smul {R : Type*} [CommRing R] [Algebra ℝ R]
    (q : R) (m : ℕ) : q * ((m : R) + 1) = ((m + 1 : ℕ) : ℝ) • q := by
  rw [← Nat.cast_add_one, mul_comm, ← nsmul_eq_mul, Nat.cast_smul_eq_nsmul]

/-- **Mehler coefficient transport recurrence**: for `j ≥ 1`,
`(E + j) M_j = -H_0 M_{j - 1}`. -/
theorem mehlerCoeff_recurrence (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) (hskew : Ωᵀ = -Ω)
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ))
    {j : ℕ} (hj : 1 ≤ j) :
    (mehlerCoeff k Ω j).map (mvEulerOp (4 * k) (EvenExterior (4 * k))) +
      (j : ℝ) • mehlerCoeff k Ω j =
      -getzlerModelOp Ω (mehlerCoeff k Ω (j - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  apply Matrix.ext; intro I J
  have h := congrArg (fun p ↦ p.coeff (m + 1)) (mehlerM_pde k Ω hskew hdeg I J)
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, polyDeriv_apply,
    Polynomial.coeff_derivative, coeff_liftPolyDeriv, coeff_polyGetzlerModelOp,
    Polynomial.coeff_zero] at h
  simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.neg_apply,
    Nat.add_sub_cancel, mehlerCoeff_eq]
  rw [mul_natCast_add_one_eq_smul] at h
  exact eq_neg_of_add_eq_zero_left (by rw [add_comm _ (((m + 1 : ℕ) : ℝ) • _)]; exact h)

/-- **Scalar Mehler coefficient transport recurrence**: for `j ≥ 1`,
`(E + j) Q_j = -H_osc Q_{j - 1}`. -/
theorem mehlerQ_coeff_recurrence (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) (hskew : Ωᵀ = -Ω)
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ))
    {j : ℕ} (hj : 1 ≤ j) :
    mvEulerOp (4 * k) (EvenExterior (4 * k)) ((mehlerQ k Ω).coeff j) +
      (j : ℝ) • (mehlerQ k Ω).coeff j =
      -oscOp Ω ((mehlerQ k Ω).coeff (j - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
  have h := congrArg (fun p ↦ p.coeff (m + 1)) (mehlerQ_pde k Ω hskew hdeg)
  simp only [Polynomial.coeff_add, Polynomial.coeff_X_mul, polyDeriv_apply,
    Polynomial.coeff_derivative, coeff_liftPolyDeriv, coeff_polyOscOp,
    Polynomial.coeff_zero] at h
  rw [mul_natCast_add_one_eq_smul] at h
  exact eq_neg_of_add_eq_zero_left
    (by rw [add_comm _ (((m + 1 : ℕ) : ℝ) • _)]; simpa [Nat.add_sub_cancel] using h)

private lemma ev0_real_smul {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R] (c : ℝ)
    (p : Polynomial (MvPolynomial (Fin n) R)) :
    Polynomial.mapRingHom MvPolynomial.constantCoeff (c • p) =
      c • Polynomial.mapRingHom MvPolynomial.constantCoeff p := by
  ext m
  simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, AddMonoidAlgebra.coeff_smul_apply,
    MvPolynomial.constantCoeff_smul]

private lemma rat_smul_eq_real_smul_evenExterior {n : ℕ} (q : ℚ) (x : EvenExterior n) :
    q • x = (q : ℝ) • x := by
  apply Subtype.ext
  rw [Algebra.smul_def, Algebra.smul_def, Subalgebra.coe_mul, Subalgebra.coe_mul,
    coe_evenExterior_algebraMap_rat]
  rfl

private lemma evenExterior_coe_sum {n : ℕ} {ι : Type*} (s : Finset ι) (f : ι → EvenExterior n) :
    ((∑ x ∈ s, f x : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) =
      ∑ x ∈ s, ((f x : EvenExterior n) : ExteriorAlgebra ℝ (Fin n → ℝ)) :=
  map_sum (EvenExterior n).val f s

private lemma trace_poly_exp_coeff_gen {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (N : ℕ) (A : Matrix (Finset (Fin n)) (Finset (Fin n)) R) (b : ℕ) (hb : b ≤ N) :
    Matrix.trace
        ((∑ d ∈ Finset.range (N + 1),
          ((d.factorial : ℝ)⁻¹ •
            ((Polynomial.X : Polynomial R) ^ d • (A ^ d).map Polynomial.C))).map
          fun p ↦ p.coeff b) =
      ((b.factorial : ℝ)⁻¹) • Matrix.trace (A ^ b) := by
  rw [Matrix.trace, Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun S₁ _ ↦ ?_
  rw [Matrix.map_apply, Matrix.sum_apply, Polynomial.finsetSum_coeff, Finset.sum_eq_single b]
  · simp [Matrix.smul_apply]
  · intro d _ hne
    simp only [Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, AddMonoidAlgebra.coeff_smul_apply,
      Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
    split_ifs with h1 h2
    · exfalso; exact hne (by omega)
    · simp
    · simp
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))

private lemma trace_coeff_smul_map_C_gen {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (d : ℕ) (c : ℝ)
    (Q : Polynomial (MvPolynomial (Fin n) R))
    (E : Matrix (Finset (Fin n)) (Finset (Fin n)) (Polynomial R)) :
    c • Matrix.trace (((Q • E.map (Polynomial.map (MvPolynomial.C (σ := Fin n)))).map
        fun p ↦ p.coeff d).map MvPolynomial.constantCoeff) =
      ∑ x ∈ Finset.antidiagonal d,
        (Polynomial.mapRingHom MvPolynomial.constantCoeff Q).coeff x.1 *
          (c • Matrix.trace (E.map fun p ↦ p.coeff x.2)) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Finset.smul_sum]
  have hdiag : ∀ S₁ : Finset (Fin n),
      MvPolynomial.constantCoeff
        (((Q • E.map (Polynomial.map (MvPolynomial.C (σ := Fin n)))) S₁ S₁).coeff d) =
      ∑ x ∈ Finset.antidiagonal d,
        (Polynomial.mapRingHom MvPolynomial.constantCoeff Q).coeff x.1 *
          (E S₁ S₁).coeff x.2 := fun S₁ ↦ by
    rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, Polynomial.coeff_mul, map_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [map_mul, Polynomial.coeff_map, Polynomial.coe_mapRingHom, Polynomial.coeff_map,
      MvPolynomial.constantCoeff_C]
  simp_rw [Matrix.map_apply, hdiag, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  rw [Finset.smul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S₁ _ ↦ by rw [Matrix.map_apply, mul_smul_comm]

private lemma ev0_quadForm_eq_zero {n : ℕ} {R : Type*} [CommRing R] [Algebra ℝ R]
    (M : Matrix (Fin n) (Fin n) (Polynomial R)) :
    Polynomial.mapRingHom MvPolynomial.constantCoeff (quadForm M) = 0 := by
  dsimp only [quadForm]
  rw [ev0_real_smul, map_sum]
  suffices h : ∑ p : Fin n, Polynomial.mapRingHom MvPolynomial.constantCoeff
      (∑ q : Fin n, (M p q).map MvPolynomial.C *
        Polynomial.C (MvPolynomial.X p * MvPolynomial.X q)) = 0 by rw [h, smul_zero]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [map_mul, show Polynomial.mapRingHom MvPolynomial.constantCoeff
      (Polynomial.C (MvPolynomial.X p * MvPolynomial.X q) : Polynomial (MvPolynomial (Fin n) R)) =
      0 by ext m; simp, mul_zero]

private lemma ev0_map_C_eq {n : ℕ} {R : Type*} [CommRing R] (p : Polynomial R) :
    Polynomial.mapRingHom (MvPolynomial.constantCoeff (σ := Fin n))
      (p.map MvPolynomial.C) = p := by
  ext m; simp

private lemma mul_smul_gen {R : Type*} [CommRing R] [Algebra ℝ R] (a b : ℝ) (x : R) :
    (a * b) • x = a • (b • x) :=
  mul_smul a b x

private lemma ev0_mehlerQ_eq (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    Polynomial.mapRingHom MvPolynomial.constantCoeff (mehlerQ k Ω) =
      ∑ m ∈ Finset.range (k + 1), ((m.factorial : ℝ)⁻¹) • (mehlerLogJ k Ω) ^ m := by
  let ev0 : Polynomial (MvPolynomial (Fin (4 * k)) (EvenExterior (4 * k))) →+*
      Polynomial (EvenExterior (4 * k)) := Polynomial.mapRingHom MvPolynomial.constantCoeff
  rw [mehlerQ_eq, IsNilpotent.exp_eq_sum (mehlerLogU_pow_eq_zero_of_gt k (k + 1) Ω hdeg (by omega)),
    map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsm : ev0 ((((m.factorial : ℚ)⁻¹) • (mehlerLogU k Ω) ^ m)) =
      ((m.factorial : ℝ)⁻¹) • (ev0 (mehlerLogU k Ω)) ^ m := by
    have hq : (((m.factorial : ℚ)⁻¹) : ℚ) • (mehlerLogU k Ω) ^ m =
        (((m.factorial : ℝ)⁻¹) : ℝ) • (mehlerLogU k Ω) ^ m := by
      ext1; ext1 d
      rw [AddMonoidAlgebra.coeff_smul_apply, AddMonoidAlgebra.coeff_smul_apply]
      apply MvPolynomial.ext; intro s
      rw [MvPolynomial.coeff_smul, MvPolynomial.coeff_smul, rat_smul_eq_real_smul_evenExterior]
      simp only [Rat.cast_inv, Rat.cast_natCast]
    rw [hq, ev0_real_smul, map_pow]
  rw [hsm, mehlerLogU_eq_sub_quadForm, map_sub, ev0_map_C_eq, ev0_quadForm_eq_zero, sub_zero]

private lemma mehlerLogJ_coeff_mem (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ))
    (d : ℕ) :
    (((mehlerLogJ k Ω).coeff d : EvenExterior (4 * k)) :
      ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^(2 * d) (Fin (4 * k) → ℝ) := by
  rw [mehlerLogJ_eq, Polynomial.finsetSum_coeff, evenExterior_coe_sum]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  simp only [AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_X_pow_mul', Polynomial.coeff_C]
  split_ifs with h1 h2
  · have hdeq : d = 2 * j := by omega
    subst hdeq
    simp only [SetLike.val_smul]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    exact trace_matrix_pow_mem_exteriorPower ((1 / 2 : ℝ) • Ω)
      (fun p q ↦ Submodule.smul_mem _ _ (hdeg p q)) (2 * j)
  · simp only [smul_zero, ZeroMemClass.coe_zero]; exact Submodule.zero_mem _
  · simp only [smul_zero, ZeroMemClass.coe_zero]; exact Submodule.zero_mem _

private lemma mehlerLogJ_pow_coeff_mem (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ))
    (m d : ℕ) :
    ((((mehlerLogJ k Ω) ^ m).coeff d : EvenExterior (4 * k)) :
      ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^(2 * d) (Fin (4 * k) → ℝ) := by
  induction m generalizing d with
  | zero =>
    rw [pow_zero, Polynomial.coeff_one]
    split_ifs with hd
    · subst hd; simp only [mul_zero, OneMemClass.coe_one]; exact SetLike.GradedOne.one_mem
    · exact Submodule.zero_mem _
  | succ m ih =>
    rw [pow_succ, Polynomial.coeff_mul, evenExterior_coe_sum]
    refine Submodule.sum_mem _ fun x hx ↦ ?_
    rw [← Finset.mem_antidiagonal.mp hx, mul_add, Subalgebra.coe_mul]
    exact SetLike.GradedMul.mul_mem (ih x.1) (mehlerLogJ_coeff_mem k Ω hdeg x.2)

private lemma ev0_mehlerQ_coeff_mem (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ))
    (d : ℕ) :
    (((Polynomial.mapRingHom MvPolynomial.constantCoeff (mehlerQ k Ω)).coeff d :
      EvenExterior (4 * k)) :
      ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^(2 * d) (Fin (4 * k) → ℝ) := by
  rw [ev0_mehlerQ_eq k Ω hdeg, Polynomial.finsetSum_coeff, evenExterior_coe_sum]
  refine Submodule.sum_mem _ fun m _ ↦ ?_
  rw [AddMonoidAlgebra.coeff_smul_apply, SetLike.val_smul]
  exact Submodule.smul_mem _ _ (mehlerLogJ_pow_coeff_mem k Ω hdeg m d)

private lemma ev0_mehlerQ_sum_eq_genusExpForm (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    ∑ d ∈ Finset.range (2 * k + 1),
      (Polynomial.mapRingHom MvPolynomial.constantCoeff (mehlerQ k Ω)).coeff d =
      genusExpForm k (PowerSeries.rescale 2 (aHatSeries ℚ)) Ω := by
  let Q0 := Polynomial.mapRingHom MvPolynomial.constantCoeff (mehlerQ k Ω)
  have hev1 : Polynomial.eval 1 Q0 =
      genusExpForm k (PowerSeries.rescale 2 (aHatSeries ℚ)) Ω := by
    dsimp only [Q0]
    rw [ev0_mehlerQ_eq k Ω hdeg, ← Polynomial.coe_evalRingHom, map_sum, genusExpForm_def]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.coe_evalRingHom, Polynomial.eval_smul, Polynomial.eval_pow]
    congr 2
    rw [mehlerLogJ_eq, genusLogSum_def, ← Polynomial.coe_evalRingHom, map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [Polynomial.coe_evalRingHom]; simp [Polynomial.eval_smul]
  rw [← hev1, Polynomial.eval_eq_sum_range' (n := 2 * k + 1)]
  · simp [Q0]
  · by_cases h0 : Q0 = 0
    · simp [h0]
    · by_contra hle
      push Not at hle
      exact Polynomial.leadingCoeff_ne_zero.mpr h0
        (Subtype.ext (eq_zero_of_mem_exteriorPower_gt (by omega)
          (ev0_mehlerQ_coeff_mem k Ω hdeg Q0.natDegree)))

private lemma sum_mul_sum_gen {R : Type*} [CommRing R] (N : ℕ) (f g : ℕ → R) :
    (∑ a ∈ Finset.range N, f a) * (∑ b ∈ Finset.range N, g b) =
      ∑ a ∈ Finset.range N, ∑ b ∈ Finset.range N, f a * g b := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ ↦ Finset.mul_sum _ _ _

/-- **Top-degree evaluation of `mehlerCoeff k Ω (2 * k)` at `x = 0`**:
`((-1)^k / π^{2k}) · topExteriorCoeff (4 * k) (2^{-4k} tr(M_{2k}(0)))`
equals `topExteriorCoeff (4 * k) (chernWeilGenusForm k (hirzebruchLSeries ℚ) Ω)`. -/
theorem mehlerCoeff_top_eval_zero (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) (hskew : Ωᵀ = -Ω)
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    ((-1 : ℝ) ^ k / Real.pi ^ (2 * k)) *
      topExteriorCoeff (4 * k)
        ((((2 : ℝ) ^ (-(4 * k : ℤ)) •
          Matrix.trace ((mehlerCoeff k Ω (2 * k)).map MvPolynomial.constantCoeff) :
          EvenExterior (4 * k)) : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))) =
      topExteriorCoeff (4 * k)
        (chernWeilGenusForm k (hirzebruchLSeries ℚ)
          (Ω.map (EvenExterior (4 * k)).val)) := by
  rw [← topExteriorCoeff_mehler_mul_clifford_eq_hirzebruchL k Ω hskew hdeg]
  congr 1
  let Q0 := Polynomial.mapRingHom MvPolynomial.constantCoeff (mehlerQ k Ω)
  let eTerm : ℕ → EvenExterior (4 * k) := fun b ↦
    ((2 : ℝ) ^ (-(4 * k : ℤ))) • (((b.factorial : ℝ)⁻¹) • Matrix.trace ((-cliffQuadMat Ω) ^ b))
  have heTerm_deg : ∀ b : ℕ,
      ((eTerm b : EvenExterior (4 * k)) : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈
        ⋀[ℝ]^(2 * b) (Fin (4 * k) → ℝ) := fun b ↦ by
    dsimp only [eTerm]
    simp only [SetLike.val_smul]
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    rw [Matrix.trace]
    simp only [Matrix.diag_apply]
    rw [evenExterior_coe_sum]
    exact Submodule.sum_mem _ fun S₁ _ ↦ neg_cliffQuadMat_pow_mem_exteriorPower Ω hdeg b S₁ S₁
  have hE_coeff : ∀ b ≤ 2 * k,
      ((2 : ℝ) ^ (-(4 * k : ℤ))) • Matrix.trace ((mehlerE k Ω).map fun p ↦ p.coeff b) =
        eTerm b := fun b hb ↦ by
    dsimp only [eTerm]
    congr 1
    rw [mehlerE_eq]
    exact trace_poly_exp_coeff_gen (2 * k) (-cliffQuadMat Ω) b hb
  have hlhs_eq : ((2 : ℝ) ^ (-(4 * k : ℤ))) •
      Matrix.trace ((mehlerCoeff k Ω (2 * k)).map MvPolynomial.constantCoeff) =
      ∑ x ∈ Finset.antidiagonal (2 * k), Q0.coeff x.1 * eTerm x.2 := by
    rw [mehlerCoeff_eq, mehlerM_eq,
      trace_coeff_smul_map_C_gen (2 * k) ((2 : ℝ) ^ (-(4 * k : ℤ))) (mehlerQ k Ω) (mehlerE k Ω)]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hx2 : x.2 ≤ 2 * k := by have := Finset.mem_antidiagonal.mp hx; omega
    rw [hE_coeff x.2 hx2]
  rw [hlhs_eq, ← ev0_mehlerQ_sum_eq_genusExpForm k Ω hdeg, cliffordExpTraceForm_def]
  have heTerm_eq : ∑ d ∈ Finset.range (2 * k + 1),
      ((2 : ℝ) ^ (-(4 * k : ℤ)) * (d.factorial : ℝ)⁻¹) • Matrix.trace ((-cliffQuadMat Ω) ^ d) =
      ∑ b ∈ Finset.range (2 * k + 1), eTerm b :=
    Finset.sum_congr rfl fun d _ ↦ mul_smul_gen _ _ _
  rw [heTerm_eq, sum_mul_sum_gen (2 * k + 1) (fun a ↦ Q0.coeff a) eTerm,
    evenExterior_coe_sum, evenExterior_coe_sum, map_sum, map_sum]
  have hrhs_inner : ∀ a ∈ Finset.range (2 * k + 1),
      topExteriorCoeff (4 * k)
        (((∑ b ∈ Finset.range (2 * k + 1), Q0.coeff a * eTerm b :
          EvenExterior (4 * k)) : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))) =
      ∑ b ∈ Finset.range (2 * k + 1),
        topExteriorCoeff (4 * k)
          (((Q0.coeff a * eTerm b : EvenExterior (4 * k)) :
            ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))) := fun a _ ↦ by
    rw [evenExterior_coe_sum, map_sum]
  rw [Finset.sum_congr rfl hrhs_inner, ← Finset.sum_product']
  refine Finset.sum_subset ?_ ?_
  · intro x hx
    have hsum := Finset.mem_antidiagonal.mp hx
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega), Finset.mem_range.mpr (by omega)⟩
  · intro x _ hnot
    have hne : x.1 + x.2 ≠ 2 * k := fun h ↦ hnot (Finset.mem_antidiagonal.mpr h)
    have hmem : (((Q0.coeff x.1 * eTerm x.2 : EvenExterior (4 * k)) :
        ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))) ∈ ⋀[ℝ]^(2 * (x.1 + x.2)) (Fin (4 * k) → ℝ) := by
      rw [Subalgebra.coe_mul, mul_add]
      exact SetLike.GradedMul.mul_mem (ev0_mehlerQ_coeff_mem k Ω hdeg x.1) (heTerm_deg x.2)
    exact topExteriorCoeff_eq_zero_of_mem_exteriorPower_ne (by omega) hmem

/-- **Top-degree evaluation of `(mehlerQ k Ω).coeff (2 * k)` at `x = 0`**:
`((-1)^k / (2π)^{2k}) · topExteriorCoeff (4 * k) (Q_{2k}(0))`
equals `topExteriorCoeff (4 * k) (chernWeilGenusForm k (aHatSeries ℚ) Ω)`. -/
theorem mehlerQ_top_eval_zero (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k)))
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ)) :
    ((-1 : ℝ) ^ k / (2 * Real.pi) ^ (2 * k)) *
      topExteriorCoeff (4 * k)
        (((MvPolynomial.constantCoeff ((mehlerQ k Ω).coeff (2 * k)) :
          EvenExterior (4 * k)) : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))) =
      topExteriorCoeff (4 * k)
        (chernWeilGenusForm k (aHatSeries ℚ)
          (Ω.map (EvenExterior (4 * k)).val)) := by
  let Q0 := Polynomial.mapRingHom MvPolynomial.constantCoeff (mehlerQ k Ω)
  have hQ0_sum : topExteriorCoeff (4 * k)
      (((MvPolynomial.constantCoeff ((mehlerQ k Ω).coeff (2 * k)) :
        EvenExterior (4 * k)) : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))) =
      topExteriorCoeff (4 * k)
        (((genusExpForm k (PowerSeries.rescale 2 (aHatSeries ℚ)) Ω :
          EvenExterior (4 * k)) : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ))) := by
    rw [← ev0_mehlerQ_sum_eq_genusExpForm k Ω hdeg, evenExterior_coe_sum, map_sum,
      Finset.sum_eq_single (2 * k)]
    · simp [Polynomial.coe_mapRingHom, Polynomial.coeff_map]
    · intro d _ hne
      exact topExteriorCoeff_eq_zero_of_mem_exteriorPower_ne (by omega)
        (ev0_mehlerQ_coeff_mem k Ω hdeg d)
    · intro hnot
      exact absurd (Finset.mem_range.mpr (by omega)) hnot
  rw [hQ0_sum]
  let f := (EvenExterior (4 * k)).val
  let A : ℕ → ExteriorAlgebra ℝ (Fin (4 * k) → ℝ) := fun j ↦
    ((PowerSeries.coeff (2 * j) (PowerSeries.logOf (PowerSeries.rescale 2 (aHatSeries ℚ))) :
      ℚ) : ℝ) • ((1 / 2 : ℝ) • f (Matrix.trace (((1 / 2 : ℝ) • Ω) ^ (2 * j))))
  have hA_deg : ∀ j ∈ Finset.Icc 1 k, A j ∈ ⋀[ℝ]^(4 * j) (Fin (4 * k) → ℝ) := by
    intro j _
    refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
    have htr := trace_matrix_pow_mem_exteriorPower ((1 / 2 : ℝ) • Ω)
      (fun p q ↦ Submodule.smul_mem _ _ (hdeg p q)) (2 * j)
    simpa [f, show 2 * (2 * j) = 4 * j by omega] using htr
  have hcoe_exp : ((genusExpForm k (PowerSeries.rescale 2 (aHatSeries ℚ)) Ω :
      EvenExterior (4 * k)) : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) =
      ∑ m ∈ Finset.range (k + 1), ((m.factorial : ℝ)⁻¹) •
        (∑ j ∈ Finset.Icc 1 k, A j) ^ m := by
    change f (genusExpForm k (PowerSeries.rescale 2 (aHatSeries ℚ)) Ω) = _
    rw [genusExpForm_def, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [map_smul, map_pow, genusLogSum_def, map_sum]
    congr 2
  have hscale := topExteriorCoeff_exp_scale_homogeneous k (-1 / (2 * Real.pi) ^ 2) A hA_deg
  have hs_pow : (-1 / (2 * Real.pi) ^ 2) ^ k = (-1 : ℝ) ^ k / (2 * Real.pi) ^ (2 * k) := by
    rw [div_pow, ← pow_mul]
  rw [hcoe_exp, ← hs_pow, ← hscale]
  congr 1
  rw [chernWeilGenusForm_def]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  congr 2
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hsmul_pow : ∀ r : ℕ, ((1 / 2 : ℝ) • Ω) ^ r = ((1 / 2 : ℝ) ^ r) • Ω ^ r := fun r ↦ by
    induction r with
    | zero => simp
    | succ r ih => rw [pow_succ, pow_succ, ih, Matrix.smul_mul, Matrix.mul_smul, smul_smul]; rfl
  have hpow_map : (Ω ^ (2 * j)).map f = (Ω.map f) ^ (2 * j) := by
    have hgen : ∀ r : ℕ, (Ω ^ r).map f = (Ω.map f) ^ r := fun r ↦ by
      induction r with
      | zero => simp [Matrix.map_one]
      | succ r ih => rw [pow_succ, pow_succ, ← ih]; exact Matrix.map_mul (f := f.toRingHom)
    exact hgen (2 * j)
  have htr_map : f (Matrix.trace (((1 / 2 : ℝ) • Ω) ^ (2 * j))) =
      ((1 / 2 : ℝ) ^ (2 * j)) • Matrix.trace ((Ω.map f) ^ (2 * j)) := by
    rw [hsmul_pow, Matrix.trace_smul, map_smul]
    congr 1
    rw [← hpow_map, Matrix.trace, Matrix.trace, map_sum]
    rfl
  have hresc :
      PowerSeries.coeff (2 * j) (PowerSeries.logOf (PowerSeries.rescale 2 (aHatSeries ℚ))) =
      (2 : ℚ) ^ (2 * j) * PowerSeries.coeff (2 * j) (PowerSeries.logOf (aHatSeries ℚ)) := by
    rw [logOf_rescale (2 : ℚ) (constantCoeff_aHatSeries ℚ), PowerSeries.coeff_rescale]
  dsimp only [A]
  rw [htr_map, hresc, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, smul_smul, smul_smul, smul_smul,
    smul_smul]
  congr 1
  rw [div_pow, ← pow_mul, one_div_pow]
  field_simp [Real.pi_ne_zero]

end MehlerPDE

/-! ### 2. Real-variable evaluation, derivatives, and radial transport integral -/

section RealEvaluationAndRadialIntegral

/-- Evaluation of a polynomial over `EvenExterior n` at a real vector `x : Fin n → ℝ`. -/
def evalVec {n : ℕ} (x : Fin n → ℝ) :
    MvPolynomial (Fin n) (EvenExterior n) →ₐ[EvenExterior n] EvenExterior n :=
  MvPolynomial.aeval fun i ↦ algebraMap ℝ (EvenExterior n) (x i)

/-- Definitional unfolding of `TauCeti.evalVec`. -/
theorem evalVec_def {n : ℕ} (x : Fin n → ℝ) :
    evalVec x = MvPolynomial.aeval (fun i ↦ algebraMap ℝ (EvenExterior n) (x i)) := by rfl

theorem evalVec_C {n : ℕ} (x : Fin n → ℝ) (r : EvenExterior n) :
    evalVec x (MvPolynomial.C r) = r := by
  simp [evalVec_def]

@[simp]
theorem evalVec_X {n : ℕ} (x : Fin n → ℝ) (i : Fin n) :
    evalVec x (MvPolynomial.X i) = algebraMap ℝ (EvenExterior n) (x i) := by
  simp [evalVec_def]

@[simp]
theorem evalVec_zero {n : ℕ} (p : MvPolynomial (Fin n) (EvenExterior n)) :
    evalVec (0 : Fin n → ℝ) p = MvPolynomial.constantCoeff p := by
  induction p using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp => simp

/-- Expansion of `L (evalVec x p)` as a finite sum of real monomials in `x` weighted by `L`. -/
theorem linearMap_comp_evalVec_eq_sum {n : ℕ} {V : Type*} [AddCommGroup V] [Module ℝ V]
    (L : EvenExterior n →ₗ[ℝ] V) (p : MvPolynomial (Fin n) (EvenExterior n)) (x : Fin n → ℝ) :
    L (evalVec x p) =
      ∑ m ∈ p.support, (∏ i : Fin n, (x i) ^ (m i)) • L (p.coeff m) := by
  have hev : evalVec x p =
      ∑ m ∈ p.support, (∏ i : Fin n, (x i) ^ (m i)) • p.coeff m := by
    rw [evalVec_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Algebra.smul_def, mul_comm, map_prod,
      map_pow]
  rw [hev, map_sum]
  exact Finset.sum_congr rfl fun m _ ↦ map_smul L _ _

/-- For any `ℝ`-linear readout `L` into a normed space `V`, `x ↦ L (evalVec x p)` is smooth. -/
theorem contDiff_comp_evalVec {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EvenExterior n →ₗ[ℝ] V) (p : MvPolynomial (Fin n) (EvenExterior n)) :
    ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ L (evalVec x p)) := by
  have hfn : (fun x : Fin n → ℝ ↦ L (evalVec x p)) =
      fun x ↦ ∑ m ∈ p.support, (∏ i : Fin n, (x i) ^ (m i)) • L (p.coeff m) :=
    funext (linearMap_comp_evalVec_eq_sum L p)
  rw [hfn]
  refine ContDiff.sum fun m _ ↦ ContDiff.smul ?_ contDiff_const
  exact contDiff_prod fun i _ ↦ (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) i).pow (m i)

/-- Directional derivative of `x ↦ L (evalVec x p)` along the `a`-th coordinate equals
`L (evalVec x (MvPolynomial.pderiv a p))`. -/
theorem hasDerivAt_comp_evalVec_single {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EvenExterior n →ₗ[ℝ] V) (p : MvPolynomial (Fin n) (EvenExterior n))
    (x : Fin n → ℝ) (a : Fin n) :
    HasDerivAt (fun t : ℝ ↦ L (evalVec (x + t • Pi.single (M := fun _ : Fin n ↦ ℝ) a 1) p))
      (L (evalVec x (MvPolynomial.pderiv a p))) 0 := by
  let ea : Fin n → ℝ := Pi.single a (1 : ℝ)
  have hmon : ∀ (m : Fin n →₀ ℕ) (r : EvenExterior n),
      HasDerivAt (fun t : ℝ ↦ L (evalVec (x + t • ea) (MvPolynomial.monomial m r)))
        (L (evalVec x (MvPolynomial.pderiv a (MvPolynomial.monomial m r)))) 0 := by
    intro m r
    have hval : (fun t : ℝ ↦ L (evalVec (x + t • ea) (MvPolynomial.monomial m r))) =
        fun t : ℝ ↦ ((x a + t) ^ (m a) * ∏ i ∈ Finset.univ.erase a, (x i) ^ (m i)) • L r := by
      ext t
      have hpt : evalVec (x + t • ea) (MvPolynomial.monomial m r) =
          (∏ i : Fin n, (x i + t * ea i) ^ (m i)) • r := by
        rw [evalVec_def, MvPolynomial.aeval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Algebra.algebraMap_self,
          RingHom.id_apply, Algebra.smul_def (∏ i : Fin n, (x i + t * ea i) ^ (m i)) r,
          mul_comm r, map_prod]
        congr 1
        refine Finset.prod_congr rfl fun i _ ↦ by
          simp only [map_pow, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      rw [hpt, map_smul]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a)]
      simp only [ea, Pi.single_eq_same, mul_one]
      congr 1
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), mul_zero, add_zero]
    rw [hval]
    have hder_pow : HasDerivAt (fun t : ℝ ↦ (x a + t) ^ (m a))
        ((m a : ℝ) * (x a + 0) ^ (m a - 1) * 1) 0 := by
      have hlin : HasDerivAt (fun t : ℝ ↦ x a + t) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add (x a)
      exact hlin.pow (m a)
    have hder_mul := (hder_pow.mul_const (∏ i ∈ Finset.univ.erase a, (x i) ^ (m i))).smul_const
      (L r)
    refine hder_mul.congr_deriv ?_
    rw [MvPolynomial.pderiv_monomial, add_zero, mul_one]
    have hev_pd : evalVec x (MvPolynomial.monomial (m - Finsupp.single a 1) (r * (m a : _))) =
        ((m a : ℝ) * (x a) ^ (m a - 1) * ∏ i ∈ Finset.univ.erase a, (x i) ^ (m i)) • r := by
      by_cases hma : m a = 0
      · simp [hma]
      · rw [evalVec_def, MvPolynomial.aeval_monomial,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Algebra.algebraMap_self,
          RingHom.id_apply]
        have hprod : ∏ i : Fin n,
            algebraMap ℝ (EvenExterior n) (x i) ^ ((m - Finsupp.single a 1 : Fin n →₀ ℕ) i) =
            algebraMap ℝ (EvenExterior n)
              ((x a) ^ (m a - 1) * ∏ i ∈ Finset.univ.erase a, (x i) ^ (m i)) := by
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a), map_mul, map_pow,
            map_prod]
          congr 1
          · simp
          · refine Finset.prod_congr rfl fun i hi ↦ ?_
            have hne : a ≠ i := (Finset.ne_of_mem_erase hi).symm
            simp only [Finsupp.tsub_apply, Finsupp.single_apply, hne, ↓reduceIte,
              Nat.sub_zero, map_pow]
        rw [hprod, Algebra.smul_def, mul_assoc ((m a : ℝ)),
          map_mul (algebraMap ℝ (EvenExterior n)) (m a : ℝ), map_natCast]
        ring
    rw [hev_pd, map_smul]
  rw [p.as_sum]
  have hsum_fn : (fun t : ℝ ↦ L (evalVec (x + t • ea)
      (∑ m ∈ p.support, MvPolynomial.monomial m (p.coeff m)))) =
      fun t ↦ ∑ m ∈ p.support,
        L (evalVec (x + t • ea) (MvPolynomial.monomial m (p.coeff m))) := by
    ext t; rw [map_sum, map_sum]
  rw [hsum_fn, map_sum, map_sum, map_sum]
  exact HasDerivAt.fun_sum fun m _ ↦ hmon m (p.coeff m)

/-- Total Fréchet derivative of `x ↦ L (evalVec x p)` at `x`. -/
theorem hasFDerivAt_comp_evalVec {n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (L : EvenExterior n →ₗ[ℝ] V) (p : MvPolynomial (Fin n) (EvenExterior n)) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ L (evalVec y p))
      (∑ a : Fin n, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) a).smulRight
        (L (evalVec x (MvPolynomial.pderiv a p)))) x := by
  have hdiff : DifferentiableAt ℝ (fun y : Fin n → ℝ ↦ L (evalVec y p)) x :=
    (contDiff_comp_evalVec L p).differentiable (by simp) x
  have hf := hdiff.hasFDerivAt
  refine hf.congr_fderiv ?_
  ext v
  have hv : v = ∑ a : Fin n, (v a) • Pi.single (M := fun _ : Fin n ↦ ℝ) a 1 := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  rw [map_sum, sum_apply]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [map_smul, ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply]
  congr 1
  have hcurve : HasDerivAt (fun t : ℝ ↦ x + t • Pi.single (M := fun _ : Fin n ↦ ℝ) a 1)
      (Pi.single (M := fun _ : Fin n ↦ ℝ) a 1) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      (Pi.single (M := fun _ : Fin n ↦ ℝ) a 1)).const_add x
  have hf0 : HasFDerivAt (fun y : Fin n → ℝ ↦ L (evalVec y p))
      (fderiv ℝ (fun y : Fin n → ℝ ↦ L (evalVec y p)) x)
      (x + (0 : ℝ) • Pi.single (M := fun _ : Fin n ↦ ℝ) a 1) := by
    simpa only [zero_smul, add_zero] using hf
  have hcomp := hf0.comp_hasDerivAt 0 hcurve
  exact hcomp.unique (hasDerivAt_comp_evalVec_single L p x a)

private lemma evalVec_real_smul {n : ℕ} (x : Fin n → ℝ) (c : ℝ)
    (p : MvPolynomial (Fin n) (EvenExterior n)) :
    evalVec x (c • p) = c • evalVec x p := by
  rw [Algebra.smul_def, Algebra.smul_def,
    show algebraMap ℝ (MvPolynomial (Fin n) (EvenExterior n)) c =
      MvPolynomial.C (algebraMap ℝ (EvenExterior n) c) from rfl,
    map_mul, evalVec_C]

/-- Radial derivative identity: for `j ≥ 1`,
`d/ds (s^j • L (evalVec (s • x) p)) = s^(j - 1) • L (evalVec (s • x) (E p + j • p))`. -/
theorem hasDerivAt_pow_smul_comp_evalVec {n : ℕ} {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (L : EvenExterior n →ₗ[ℝ] V)
    (p : MvPolynomial (Fin n) (EvenExterior n)) (x : Fin n → ℝ) {j : ℕ} (hj : 1 ≤ j) (s : ℝ) :
    HasDerivAt (fun r : ℝ ↦ (r ^ j) • L (evalVec (r • x) p))
      ((s ^ (j - 1)) • L (evalVec (s • x)
        (mvEulerOp n (EvenExterior n) p + (j : ℝ) • p))) s := by
  have hcurve : HasDerivAt (fun r : ℝ ↦ r • x) x s := by
    simpa using (hasDerivAt_id s).smul_const x
  have hcomp := (hasFDerivAt_comp_evalVec L p (s • x)).comp_hasDerivAt s hcurve
  have hprod := (hasDerivAt_pow j s).smul hcomp
  refine hprod.congr_deriv ?_
  rw [sum_apply, map_add, map_add, evalVec_real_smul, map_smul,
    mvEulerOp_apply, map_sum, map_sum, smul_add, Finset.smul_sum, Finset.smul_sum]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.proj_apply,
      map_mul, evalVec_X, Pi.smul_apply, smul_eq_mul, ← Algebra.smul_def, map_smul,
      smul_smul, smul_smul]
    congr 1
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hj
    simp only [Nat.add_sub_cancel, pow_succ]
    ring
  · rw [smul_smul]
    dsimp only [Function.comp_apply]
    congr 1
    ring

/-- **Radial transport integral for `mehlerCoeff`**: for any `ℝ`-linear readout `L` on
`Matrix (Finset (Fin (4 * k))) (Finset (Fin (4 * k))) (EvenExterior (4 * k))` into a complete
normed space `V`, and any `j ≥ 1`,
`L (M_j(x)) = -∫_0^1 s^{j-1} L ((H_0 M_{j-1})(s x)) ds`. -/
theorem radial_integral_mehlerCoeff {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) (hskew : Ωᵀ = -Ω)
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ))
    (L : Matrix (Finset (Fin (4 * k))) (Finset (Fin (4 * k))) (EvenExterior (4 * k)) →ₗ[ℝ] V)
    (x : Fin (4 * k) → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    L ((mehlerCoeff k Ω j).map (evalVec x)) =
      -∫ s in (0 : ℝ)..1,
        (s ^ (j - 1)) • L ((getzlerModelOp Ω (mehlerCoeff k Ω (j - 1))).map (evalVec (s • x))) := by
  let eMat (I J : Finset (Fin (4 * k))) :
      EvenExterior (4 * k) →ₗ[ℝ]
        Matrix (Finset (Fin (4 * k))) (Finset (Fin (4 * k))) (EvenExterior (4 * k)) :=
    { toFun := fun r ↦ Matrix.single I J r
      map_add' := fun a b ↦ by
        apply Matrix.ext; intro i j
        simp only [Matrix.single, Matrix.add_apply, Matrix.of_apply]
        split_ifs <;> simp
      map_smul' := fun c a ↦ by
        apply Matrix.ext; intro i j
        simp only [Matrix.single, Matrix.smul_apply, Matrix.of_apply, RingHom.id_apply]
        split_ifs <;> simp }
  have hdecomp : ∀ M : Matrix (Finset (Fin (4 * k))) (Finset (Fin (4 * k))) (EvenExterior (4 * k)),
      L M = ∑ I : Finset (Fin (4 * k)), ∑ J : Finset (Fin (4 * k)),
        (L.comp (eMat I J)) (M I J) := by
    intro M
    have hM : M = ∑ I : Finset (Fin (4 * k)), ∑ J : Finset (Fin (4 * k)),
        eMat I J (M I J) := by
      apply Matrix.ext; intro i j
      simp only [eMat, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply, Matrix.single,
        Matrix.of_apply]
      rw [Finset.sum_eq_single i]
      · simp only [true_and, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      · intro c _ hne; exact Finset.sum_eq_zero fun c₁ _ ↦ by simp [hne]
      · intro h; exact absurd (Finset.mem_univ i) h
    conv_lhs => rw [hM]
    simp [map_sum]
  let F : ℝ → V := fun s ↦ (s ^ j) • L ((mehlerCoeff k Ω j).map (evalVec (s • x)))
  let F' : ℝ → V := fun s ↦
    -((s ^ (j - 1)) • L ((getzlerModelOp Ω (mehlerCoeff k Ω (j - 1))).map (evalVec (s • x))))
  have hderiv : ∀ s : ℝ, HasDerivAt F (F' s) s := by
    intro s
    have hF : F = fun r ↦ ∑ I : Finset (Fin (4 * k)), ∑ J : Finset (Fin (4 * k)),
        (r ^ j) • (L.comp (eMat I J)) (evalVec (r • x) (mehlerCoeff k Ω j I J)) := by
      ext r; dsimp only [F]
      rw [hdecomp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun J _ ↦ by simp
    rw [hF]
    have hsum := HasDerivAt.fun_sum fun I (_ : I ∈ Finset.univ) ↦
      HasDerivAt.fun_sum fun J (_ : J ∈ Finset.univ) ↦
        hasDerivAt_pow_smul_comp_evalVec (L.comp (eMat I J)) (mehlerCoeff k Ω j I J) x hj s
    refine hsum.congr_deriv ?_
    dsimp only [F']
    rw [hdecomp, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun I _ ↦ ?_
    rw [Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun J _ ↦ ?_
    have hrec := congrFun (congrFun (mehlerCoeff_recurrence k Ω hskew hdeg hj) I) J
    simp only [Matrix.add_apply, Matrix.map_apply, Matrix.smul_apply, Matrix.neg_apply] at hrec
    rw [hrec, map_neg, map_neg, smul_neg]
    rfl
  have hcont : Continuous F' := by
    have hF' : F' = fun s ↦ -(∑ I : Finset (Fin (4 * k)), ∑ J : Finset (Fin (4 * k)),
        (s ^ (j - 1)) • (L.comp (eMat I J))
          (evalVec (s • x) (getzlerModelOp Ω (mehlerCoeff k Ω (j - 1)) I J))) := by
      ext s; dsimp only [F']
      rw [hdecomp, Finset.smul_sum]; congr 1
      refine Finset.sum_congr rfl fun I _ ↦ ?_
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun J _ ↦ by simp
    rw [hF']
    refine (ContDiff.neg (𝕜 := ℝ) (n := ∞)
      (ContDiff.sum fun I _ ↦ ContDiff.sum fun J _ ↦ ?_)).continuous
    exact (contDiff_id.pow (j - 1)).smul
      ((contDiff_comp_evalVec (L.comp (eMat I J)) _).comp
        (contDiff_id.smul contDiff_const))
  have hint : IntervalIntegrable F' MeasureTheory.volume (0 : ℝ) 1 :=
    hcont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint
  have hF0 : F 0 = 0 := by dsimp only [F]; rw [zero_pow (by omega), zero_smul]
  have hF1 : F 1 = L ((mehlerCoeff k Ω j).map (evalVec x)) := by
    dsimp only [F]; rw [one_pow, one_smul, one_smul]
  rw [hF1, hF0, sub_zero] at hftc
  rw [← hftc, show F' = fun s ↦ -((s ^ (j - 1)) •
      L ((getzlerModelOp Ω (mehlerCoeff k Ω (j - 1))).map (evalVec (s • x)))) from rfl,
    intervalIntegral.integral_neg]

/-- **Scalar radial transport integral for `mehlerQ`**: for any `ℝ`-linear readout `L` on
`EvenExterior (4 * k)` into a complete normed space `V`, and any `j ≥ 1`,
`L (Q_j(x)) = -∫_0^1 s^{j-1} L ((H_osc Q_{j-1})(s x)) ds`. -/
theorem radial_integral_mehlerQ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [CompleteSpace V] (k : ℕ)
    (Ω : Matrix (Fin (4 * k)) (Fin (4 * k)) (EvenExterior (4 * k))) (hskew : Ωᵀ = -Ω)
    (hdeg : ∀ p q, (Ω p q : ExteriorAlgebra ℝ (Fin (4 * k) → ℝ)) ∈ ⋀[ℝ]^2 (Fin (4 * k) → ℝ))
    (L : EvenExterior (4 * k) →ₗ[ℝ] V) (x : Fin (4 * k) → ℝ) {j : ℕ} (hj : 1 ≤ j) :
    L (evalVec x ((mehlerQ k Ω).coeff j)) =
      -∫ s in (0 : ℝ)..1,
        (s ^ (j - 1)) • L (evalVec (s • x) (oscOp Ω ((mehlerQ k Ω).coeff (j - 1)))) := by
  let F : ℝ → V := fun s ↦ (s ^ j) • L (evalVec (s • x) ((mehlerQ k Ω).coeff j))
  let F' : ℝ → V := fun s ↦
    -((s ^ (j - 1)) • L (evalVec (s • x) (oscOp Ω ((mehlerQ k Ω).coeff (j - 1)))))
  have hderiv : ∀ s : ℝ, HasDerivAt F (F' s) s := by
    intro s
    refine (hasDerivAt_pow_smul_comp_evalVec L ((mehlerQ k Ω).coeff j) x hj s).congr_deriv ?_
    dsimp only [F']
    rw [mehlerQ_coeff_recurrence k Ω hskew hdeg hj, map_neg, map_neg, smul_neg]
  have hcont : Continuous F' := by
    refine (ContDiff.neg (𝕜 := ℝ) (n := ∞) ?_).continuous
    exact (contDiff_id.pow (j - 1)).smul
      ((contDiff_comp_evalVec L _).comp (contDiff_id.smul contDiff_const))
  have hint : IntervalIntegrable F' MeasureTheory.volume (0 : ℝ) 1 :=
    hcont.intervalIntegrable 0 1
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ ↦ hderiv s) hint
  have hF0 : F 0 = 0 := by dsimp only [F]; rw [zero_pow (by omega), zero_smul]
  have hF1 : F 1 = L (evalVec x ((mehlerQ k Ω).coeff j)) := by
    dsimp only [F]; rw [one_pow, one_smul, one_smul]
  rw [hF1, hF0, sub_zero] at hftc
  rw [← hftc, show F' = fun s ↦ -((s ^ (j - 1)) •
      L (evalVec (s • x) (oscOp Ω ((mehlerQ k Ω).coeff (j - 1))))) from rfl,
    intervalIntegral.integral_neg]

end RealEvaluationAndRadialIntegral

end TauCeti
