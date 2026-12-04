/-
Copyright (c) 2026 Google LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Formal Papers Contributors
-/
module

public import PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
public import PaperLib.Algebra.KTheory.GarlandSiegel.KazhdanFactorGap
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialLinear
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.MeasureTheory.Group.ModularCharacter

/-!
# Matrix Exponential, Unimodular Haar Measure, and Frobenius Mollifiers

This module builds on `CartanCurvatureBound` and `KazhdanFactorGap` (under standard Lean axioms)
to construct the matrix exponential on `SL(N, 𝕜)` (`𝕜 = ℝ` or `ℂ`), unimodular Haar integration
for `3 ≤ N`, smooth symmetric `K`-conjugation-invariant Frobenius mollifiers, approximate-identity
convergence, and the Cartan orthonormal basis expansion on `𝔰𝔩(N, 𝕜)`.

## Main declarations

- `slExp`, `slExp_val`, `slExp_zero`, `slExp_add`, `slExp_neg`, `slExp_conj`, `cont_slExp`,
  `unitary_slExp`: matrix exponential on `SL(N, 𝕜)` and its algebraic and topological laws.
- `modular_sl_one`, `right_inv_sl`, `inv_haar_sl`, `integral_right_sl`, `integral_inv_sl`:
  unimodularity of `SL(N, 𝕜)` (`3 ≤ N`).
- `frobMat`, `bumpMat`, `bump_int_tendsto`, `convOp`, `mollOp`: symmetric `K`-conjugation-invariant
  smooth Frobenius mollifiers and convolution operators.
- `cartan_decomp`, `cartan_parseval`: Cartan orthonormal expansion and Frobenius Parseval identity
  for trace-free matrices.
- `ground_lie_moll`: concrete ground witness at `N = 3`.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Operator NNReal
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SymLie
open scoped PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis.SkewLie
open PaperLib.Algebra.KTheory.GarlandSiegel.BochnerCocycleSmooth
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanSpaceBasis
open PaperLib.Algebra.KTheory.GarlandSiegel.CartanCurvatureBound
open PaperLib.Algebra.KTheory.GarlandSiegel.MautnerBlockRoot

namespace PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier

/-! ### 1. Matrix Exponential in `SL(N, 𝕜)` and Unimodular Haar Measure -/

/-- Local compactness of `SL(N, 𝕜)` as a closed subgroup of `Matrix (Fin N) (Fin N) 𝕜`
(`\label{def:gs-slm-exp}`). -/
scoped instance slLocallyCompact {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    LocallyCompactSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜) := by
  have _ : LocallyCompactSpace (Matrix (Fin N) (Fin N) 𝕜) :=
    inferInstanceAs (LocallyCompactSpace (Fin N → Fin N → 𝕜))
  exact Matrix.SpecialLinearGroup.isClosedEmbedding_val.locallyCompactSpace

/-- Matrix exponential of a trace-zero matrix `Y` as an element of `SL(N, 𝕜)`
(`\label{def:gs-slm-exp}`). -/
@[expose]
def slExp {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) :
    Matrix.SpecialLinearGroup (Fin N) 𝕜 :=
  ⟨NormedSpace.exp Y,
    Matrix.det_exp_eq_one_of_mem_sl Y (LieAlgebra.SpecialLinear.mem_sl_iff.mpr hY)⟩

/-- Underlying matrix of `slExp` (`\label{def:gs-slm-exp}`). -/
@[scoped simp]
theorem slExp_val {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) :
    (slExp Y hY).1 = NormedSpace.exp Y :=
  rfl

/-- Exponential of the zero matrix is the identity (`\label{def:gs-slm-exp}`). -/
theorem slExp_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    slExp (0 : Matrix (Fin N) (Fin N) 𝕜) (Matrix.trace_zero (Fin N) 𝕜) = 1 := by
  ext i j
  rw [slExp_val, NormedSpace.exp_zero, Matrix.SpecialLinearGroup.coe_one]

/-- One-parameter subgroup law `slExp ((s + t) • Y) = slExp (s • Y) * slExp (t • Y)`
(`\label{def:gs-slm-exp}`). -/
theorem slExp_add {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) (s t : ℝ) :
    slExp ((s + t) • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) =
      slExp (s • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) *
        slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero]) := by
  have hexp : NormedSpace.exp ((s + t) • Y) =
      NormedSpace.exp (s • Y) * NormedSpace.exp (t • Y) := by
    rw [add_smul]
    exact NormedSpace.exp_add_of_commute
      (Commute.smul_right (Commute.smul_left (Commute.refl Y) s) t)
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, slExp_val, slExp_val]
  exact congrFun (congrFun hexp i) j

/-- Inverse law `(slExp Y)⁻¹ = slExp (-Y)` (`\label{def:gs-slm-exp}`). -/
theorem slExp_neg {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) :
    (slExp Y hY)⁻¹ = slExp (-Y) (by rw [Matrix.trace_neg, hY, neg_zero]) := by
  refine inv_eq_of_mul_eq_one_right ?_
  have h1 := slExp_add Y hY 1 (-1)
  have h0 : (1 + -1 : ℝ) • Y = 0 := by simp
  have h1Y : (1 : ℝ) • Y = Y := one_smul ℝ Y
  have hmY : (-1 : ℝ) • Y = -Y := neg_one_smul ℝ Y
  ext i j
  have hval := congrFun (congrFun (congrArg Subtype.val h1) i) j
  rw [Matrix.SpecialLinearGroup.coe_mul, slExp_val, slExp_val, slExp_val, h0, h1Y, hmY,
    NormedSpace.exp_zero] at hval
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_one, slExp_val, slExp_val]
  exact hval.symm

/-- Adjoint conjugation law `g * slExp Y * g⁻¹ = slExp (g Y g⁻¹)`
(`\label{def:gs-slm-exp}`). -/
theorem slExp_conj {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜)
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) :
    g * slExp Y hY * g⁻¹ =
      slExp (g.1 * Y * g⁻¹.1) (by
        have hmul : g⁻¹.1 * g.1 = 1 := by
          rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
            Matrix.SpecialLinearGroup.coe_one]
        rw [Matrix.trace_mul_comm (g.1 * Y) g⁻¹.1, ← Matrix.mul_assoc, hmul,
          Matrix.one_mul, hY]) := by
  let U : (Matrix (Fin N) (Fin N) 𝕜)ˣ :=
    { val := g.1
      inv := g⁻¹.1
      val_inv := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
          Matrix.SpecialLinearGroup.coe_one]
      inv_val := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.SpecialLinearGroup.coe_one] }
  ext i j
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, slExp_val, slExp_val]
  exact congrFun (congrFun (Matrix.exp_units_conj U Y).symm i) j

/-- Continuity of the one-parameter subgroup `t ↦ slExp (t • Y)`
(`\label{def:gs-slm-exp}`). -/
theorem cont_slExp {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (Y : Matrix (Fin N) (Fin N) 𝕜) (hY : Y.trace = 0) :
    Continuous (fun t : ℝ ↦
      slExp (t • Y) (by rw [Matrix.trace_smul, hY, smul_zero])) := by
  refine continuous_induced_rng.mpr ?_
  change Continuous (fun t : ℝ ↦ NormedSpace.exp (t • Y))
  exact (TauCeti.contDiff_exp_smul Y).continuous

/-- Exponential of a skew-Hermitian traceless matrix is unitary
(`\label{def:gs-slm-exp}`). -/
theorem unitary_slExp {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (A : SkewLie 𝕜 N) :
    (slExp A.val A.tr).1ᴴ * (slExp A.val A.tr).1 = 1 := by
  have h1 : (slExp A.val A.tr).1ᴴ = (slExp A.val A.tr)⁻¹.1 := by
    have h := congrArg Subtype.val (slExp_neg A.val A.tr)
    rw [slExp_val] at h
    rw [slExp_val, ← Matrix.exp_conjTranspose, A.skew, ← h]
  rw [h1, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
    Matrix.SpecialLinearGroup.coe_one]

/-- Modular character of `SL(N, 𝕜)` is identically `1` for `3 ≤ N`
(`\label{def:gs-slm-exp}`). -/
theorem modular_sl_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    Measure.modularCharacter g = 1 := by
  let φ : Matrix.SpecialLinearGroup (Fin N) 𝕜 →* Multiplicative ℝ :=
    { toFun := fun x ↦ Multiplicative.ofAdd (Real.log (Measure.modularCharacter x : ℝ))
      map_one' := by
        rw [map_one, NNReal.coe_one, Real.log_one]
        rfl
      map_mul' := fun x y ↦ by
        have hx : (Measure.modularCharacter x : ℝ) ≠ 0 :=
          left_ne_zero_of_mul_eq_one (TauCeti.modularCharacter_mul_inv x)
        have hy : (Measure.modularCharacter y : ℝ) ≠ 0 :=
          left_ne_zero_of_mul_eq_one (TauCeti.modularCharacter_mul_inv y)
        change Multiplicative.ofAdd _ = Multiplicative.ofAdd _ * Multiplicative.ofAdd _
        rw [← ofAdd_add, map_mul, NNReal.coe_mul, Real.log_mul hx hy] }
  have h0 : Real.log (Measure.modularCharacter g : ℝ) = 0 :=
    congrArg Multiplicative.toAdd (hom_trivial_sl hN φ g)
  have hpos : 0 < (Measure.modularCharacter g : ℝ) :=
    lt_of_le_of_ne (NNReal.coe_nonneg _)
      (left_ne_zero_of_mul_eq_one (TauCeti.modularCharacter_mul_inv g)).symm
  have h1 : (Measure.modularCharacter g : ℝ) = 1 := by
    rw [← Real.exp_log hpos, h0, Real.exp_zero]
  exact NNReal.coe_injective h1

/-- Right multiplication invariance of Borel Haar measure on `SL(N, 𝕜)` (`3 ≤ N`)
(`\label{def:gs-slm-exp}`). -/
theorem right_inv_sl {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure] :
    μ.IsMulRightInvariant := by
  have hwd : (μ.withDensity fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (Measure.modularCharacter x : ℝ≥0∞)) = μ := by
    have hfun : (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
        (Measure.modularCharacter x : ℝ≥0∞)) = 1 := by
      funext x
      rw [modular_sl_one hN x, ENNReal.coe_one, Pi.one_apply]
    rw [hfun, withDensity_one]
  rw [← hwd]
  exact Measure.isMulRightInvariant_withDensity_modularCharacter μ

/-- Inversion invariance of Borel Haar measure on `SL(N, 𝕜)` (`3 ≤ N`)
(`\label{def:gs-slm-exp}`). -/
theorem inv_haar_sl {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure] :
    μ.inv = μ := by
  rw [Measure.inv_eq_withDensity_modularCharacter μ]
  have hfun : (fun x : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      (Measure.modularCharacter x : ℝ≥0∞)) = 1 := by
    funext x
    rw [modular_sl_one hN x, ENNReal.coe_one, Pi.one_apply]
  rw [hfun, withDensity_one]

/-- Right-translation invariance of compactly supported Haar integrals on `SL(N, 𝕜)` (`3 ≤ N`)
(`\label{def:gs-slm-exp}`). -/
theorem integral_right_sl {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Matrix.SpecialLinearGroup (Fin N) 𝕜 → E}
    (hf : Continuous f) (hfc : HasCompactSupport f)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    ∫ x, f (x * g) ∂μ = ∫ x, f x ∂μ := by
  rw [TauCeti.integral_mul_right_eq_modularCharacter_smul hf hfc g, modular_sl_one hN g,
    NNReal.coe_one, one_smul]

/-- Inversion invariance of compactly supported Haar integrals on `SL(N, 𝕜)` (`3 ≤ N`)
(`\label{def:gs-slm-exp}`). -/
theorem integral_inv_sl {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : Matrix.SpecialLinearGroup (Fin N) 𝕜 → E}
    (hf : Continuous f) (hfc : HasCompactSupport f) :
    ∫ x, f x⁻¹ ∂μ = ∫ x, f x ∂μ := by
  rw [TauCeti.integral_inv_eq_integral_modularCharacter_smul hf hfc]
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [modular_sl_one hN x, NNReal.coe_one, one_smul]

/-! ### 2. Polynomial Frobenius Distance, Smooth Mollifiers, and Convolution Operators -/

/-- Symmetric polynomial Frobenius squared distance from the identity on `Matrix (Fin N) (Fin N) 𝕜`
(`\label{def:gs-slm-moll}`). -/
@[expose]
def frobMat {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (A : Matrix (Fin N) (Fin N) 𝕜) : ℝ :=
  (∑ i : Fin N, ∑ j : Fin N, ‖A i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2) +
  (∑ i : Fin N, ∑ j : Fin N, ‖A.adjugate i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2)

/-- `frobMat` vanishes at the identity matrix (`\label{def:gs-slm-moll}`). -/
@[scoped simp]
theorem frobMat_one {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    frobMat (1 : Matrix (Fin N) (Fin N) 𝕜) = 0 := by
  simp [frobMat, Matrix.adjugate_one]

/-- `frobMat` is nonnegative (`\label{def:gs-slm-moll}`). -/
theorem frobMat_nonneg {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (A : Matrix (Fin N) (Fin N) 𝕜) :
    0 ≤ frobMat A := by
  unfold frobMat
  positivity

/-- Inversion invariance of `frobMat` on `SL(N, 𝕜)` (`\label{def:gs-slm-moll}`). -/
theorem frobMat_inv {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    frobMat g⁻¹.1 = frobMat g.1 := by
  have h1 : g⁻¹.1 = g.1.adjugate := Matrix.SpecialLinearGroup.coe_inv g
  have h2 : g⁻¹.1.adjugate = g.1 := by
    rw [← Matrix.SpecialLinearGroup.coe_inv g⁻¹, inv_inv]
  dsimp only [frobMat]
  rw [h2, h1, add_comm]

/-- Unitary conjugation invariance of `frobMat` on `SL(N, 𝕜)` (`\label{def:gs-slm-moll}`). -/
theorem frobMat_conj {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    frobMat (k.1 * g.1 * k.1ᴴ) = frobMat g.1 := by
  have hk_mul : k.1 * k.1ᴴ = 1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hk
  have hk_inv : k⁻¹.1 = k.1ᴴ := by
    have h2 : k.1ᴴ = k⁻¹.1 := by
      calc k.1ᴴ = k.1ᴴ * 1 := (Matrix.mul_one _).symm
        _ = k.1ᴴ * (k.1 * k⁻¹.1) := by
              rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
                Matrix.SpecialLinearGroup.coe_one]
        _ = (k.1ᴴ * k.1) * k⁻¹.1 := (Matrix.mul_assoc _ _ _).symm
        _ = k⁻¹.1 := by rw [hk, Matrix.one_mul]
    exact h2.symm
  have hsum_conj : ∀ B : Matrix (Fin N) (Fin N) 𝕜,
      (∑ i : Fin N, ∑ j : Fin N, ‖(k.1 * B * k.1ᴴ) i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2) =
      ∑ i : Fin N, ∑ j : Fin N, ‖B i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2 := fun B ↦ by
    have hdiff : k.1 * B * k.1ᴴ - 1 = k.1 * (B - 1) * k.1ᴴ := by
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hk_mul]
    have hl : (∑ i : Fin N, ∑ j : Fin N,
        ‖(k.1 * B * k.1ᴴ) i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2) =
        RCLike.re ((k.1 * (B - 1) * k.1ᴴ)ᴴ * (k.1 * (B - 1) * k.1ᴴ)).trace := by
      rw [← hdiff, re_trace_star]
      rfl
    have hr : (∑ i : Fin N, ∑ j : Fin N, ‖B i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2) =
        RCLike.re ((B - 1)ᴴ * (B - 1)).trace := by
      rw [re_trace_star]
      rfl
    rw [hl, hr]
    congr 1
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    have hprod : k.1 * ((B - 1)ᴴ * k.1ᴴ) * (k.1 * (B - 1) * k.1ᴴ) =
        k.1 * ((B - 1)ᴴ * (B - 1)) * k.1ᴴ := by
      calc k.1 * ((B - 1)ᴴ * k.1ᴴ) * (k.1 * (B - 1) * k.1ᴴ)
          = k.1 * (B - 1)ᴴ * (k.1ᴴ * k.1) * (B - 1) * k.1ᴴ := by simp only [Matrix.mul_assoc]
        _ = k.1 * ((B - 1)ᴴ * (B - 1)) * k.1ᴴ := by
            rw [hk, Matrix.mul_one]
            simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_comm (k.1 * ((B - 1)ᴴ * (B - 1))) k.1ᴴ, ← Matrix.mul_assoc, hk,
      Matrix.one_mul]
  have hadj : (k.1 * g.1 * k.1ᴴ).adjugate = k.1 * g.1.adjugate * k.1ᴴ := by
    have hkg : (k * g * k⁻¹).1 = k.1 * g.1 * k.1ᴴ := by
      rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hk_inv]
    rw [← hkg, ← Matrix.SpecialLinearGroup.coe_inv, mul_inv_rev, mul_inv_rev, inv_inv,
      Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hk_inv,
      Matrix.SpecialLinearGroup.coe_inv]
    simp only [Matrix.mul_assoc]
  dsimp only [frobMat]
  rw [hadj, hsum_conj g.1, hsum_conj g.1.adjugate]

private theorem contDiff_entry {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (i j : Fin N) :
    ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A i j) := by
  let L : Matrix (Fin N) (Fin N) 𝕜 →ₗ[ℝ] 𝕜 :=
    { toFun := fun A ↦ A i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have hcont : Continuous L := (continuous_apply j).comp (continuous_apply i)
  exact (ContinuousLinearMap.mk L hcont).contDiff

/-- Smoothness (`C^∞`) of `frobMat` on all of `Matrix (Fin N) (Fin N) 𝕜`
(`\label{def:gs-slm-moll}`). -/
theorem contDiff_frobMat {𝕜 : Type} [RCLike 𝕜] {N : ℕ} :
    ContDiff ℝ (⊤ : ℕ∞) (frobMat (𝕜 := 𝕜) (N := N)) := by
  have hnorm_sq : ContDiff ℝ (⊤ : ℕ∞) (fun z : 𝕜 ↦ ‖z‖ ^ 2) := by
    have hfun : (fun z : 𝕜 ↦ ‖z‖ ^ 2) = fun z ↦ RCLike.re z ^ 2 + RCLike.im z ^ 2 :=
      funext fun z ↦ by
        rw [← RCLike.normSq_eq_def', RCLike.normSq_apply]
        ring
    rw [hfun]
    exact ((RCLike.reCLM (K := 𝕜)).contDiff.pow 2).add ((RCLike.imCLM (K := 𝕜)).contDiff.pow 2)
  have hadj_cd : ∀ i j : Fin N,
      ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.adjugate i j) := fun i j ↦ by
    have hfun : (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦ A.adjugate i j) =
        fun A ↦ ∑ σ : Equiv.Perm (Fin N),
          (Equiv.Perm.sign σ : ℤ) • ∏ k : Fin N,
            (if σ k = j then (Pi.single i (1 : 𝕜) : Fin N → 𝕜) k else A (σ k) k) := by
      funext A
      rw [Matrix.adjugate_apply, Matrix.det_apply]
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      congr 1
      refine Finset.prod_congr rfl fun k _ ↦ ?_
      by_cases hkj : σ k = j
      · rw [hkj, Matrix.updateRow_self]
        simp
      · simp [hkj]
    rw [hfun]
    refine ContDiff.sum fun σ _ ↦ ?_
    have hz : ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦
        ((Equiv.Perm.sign σ : ℤ) : 𝕜) *
          ∏ k : Fin N, (if σ k = j then (Pi.single i (1 : 𝕜) : Fin N → 𝕜) k else A (σ k) k)) := by
      have hprod : ∀ s : Finset (Fin N), ContDiff ℝ (⊤ : ℕ∞) (fun A : Matrix (Fin N) (Fin N) 𝕜 ↦
          ∏ k ∈ s, (if σ k = j then (Pi.single i (1 : 𝕜) : Fin N → 𝕜) k else A (σ k) k)) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
            simp only [Finset.prod_empty]
            exact contDiff_const
        | insert k s hk ih =>
            simp_rw [Finset.prod_insert hk]
            refine ContDiff.mul ?_ ih
            by_cases hkj : σ k = j
            · simp only [hkj, ↓reduceIte]
              exact contDiff_const
            · simp only [hkj, ↓reduceIte]
              exact contDiff_entry (σ k) k
      exact contDiff_const.mul (hprod Finset.univ)
    simpa only [zsmul_eq_mul] using hz
  refine (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_).add
    (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
  · exact hnorm_sq.comp ((contDiff_entry i j).sub contDiff_const)
  · exact hnorm_sq.comp ((hadj_cd i j).sub contDiff_const)

/-- Sublevel sets `{g ∈ SL(N, 𝕜) | frobMat g ≤ R}` are compact
(`\label{def:gs-slm-moll}`). -/
theorem compact_frobMat_le {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (R : ℝ) :
    IsCompact { g : Matrix.SpecialLinearGroup (Fin N) 𝕜 | frobMat g.1 ≤ R } := by
  have hclosed_sl : IsClosed { A : Matrix (Fin N) (Fin N) 𝕜 | A.det = 1 } :=
    isClosed_eq continuous_id.matrix_det continuous_const
  have hemb : Topology.IsClosedEmbedding
      (Subtype.val : Matrix.SpecialLinearGroup (Fin N) 𝕜 → Matrix (Fin N) (Fin N) 𝕜) :=
    hclosed_sl.isClosedEmbedding_subtypeVal
  have hclosed_set : IsClosed { A : Matrix (Fin N) (Fin N) 𝕜 | frobMat A ≤ R } :=
    isClosed_le contDiff_frobMat.continuous continuous_const
  let B : Set (Matrix (Fin N) (Fin N) 𝕜) :=
    Set.univ.pi fun _ ↦ Set.univ.pi fun _ ↦ Metric.closedBall (0 : 𝕜) (1 + Real.sqrt (max R 0))
  have hB_comp : IsCompact B :=
    isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall 0 _
  have hsub : { A : Matrix (Fin N) (Fin N) 𝕜 | frobMat A ≤ R } ⊆ B := fun A hA i _ j _ ↦ by
    rw [Metric.mem_closedBall, dist_zero_right]
    have hterm : ‖A i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2 ≤ frobMat A := by
      have h1 : ‖A i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2 ≤
          ∑ b : Fin N, ‖A i b - (1 : Matrix (Fin N) (Fin N) 𝕜) i b‖ ^ 2 :=
        Finset.single_le_sum (f := fun b : Fin N ↦ ‖A i b - (1 : Matrix (Fin N) (Fin N) 𝕜) i b‖ ^ 2)
          (fun b _ ↦ sq_nonneg _) (Finset.mem_univ j)
      have h2 : (∑ b : Fin N, ‖A i b - (1 : Matrix (Fin N) (Fin N) 𝕜) i b‖ ^ 2) ≤
          ∑ a : Fin N, ∑ b : Fin N, ‖A a b - (1 : Matrix (Fin N) (Fin N) 𝕜) a b‖ ^ 2 :=
        Finset.single_le_sum
          (f := fun a : Fin N ↦ ∑ b : Fin N, ‖A a b - (1 : Matrix (Fin N) (Fin N) 𝕜) a b‖ ^ 2)
          (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have h3 : (0 : ℝ) ≤ ∑ a : Fin N, ∑ b : Fin N,
          ‖A.adjugate a b - (1 : Matrix (Fin N) (Fin N) 𝕜) a b‖ ^ 2 :=
        Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
      unfold frobMat
      linarith
    have hsq : ‖A i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ Real.sqrt (max R 0) := by
      rw [← Real.sqrt_sq (norm_nonneg _)]
      exact Real.sqrt_le_sqrt (hterm.trans (hA.trans (le_max_left R 0)))
    have hone : ‖(1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ≤ 1 := by
      by_cases hij : i = j
      · subst hij
        simp
      · simp [hij]
    calc ‖A i j‖ = ‖(A i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j) +
            (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ := by abel_nf
      _ ≤ ‖A i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ +
            ‖(1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ := norm_add_le _ _
      _ ≤ 1 + Real.sqrt (max R 0) := by linarith
  exact hemb.isCompact_preimage (hB_comp.of_isClosed_subset hclosed_set hsub)

private theorem rawBump_integral_pos {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {r : ℝ} (hr : 0 < r) :
    0 < ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      Real.smoothTransition (2 - 2 * frobMat g.1 / r) ∂μ := by
  have hcont : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      Real.smoothTransition (2 - 2 * frobMat g.1 / r)) :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).continuous.comp
      (continuous_const.sub ((continuous_const.mul (contDiff_frobMat.continuous.comp
        continuous_subtype_val)).div_const r))
  have hsupp : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      Real.smoothTransition (2 - 2 * frobMat g.1 / r)) := by
    refine HasCompactSupport.of_support_subset_isCompact (compact_frobMat_le r) fun g hg ↦ ?_
    by_contra hgt
    have hge : r < frobMat g.1 := lt_of_not_ge hgt
    have hle : 2 - 2 * frobMat g.1 / r ≤ 0 := by
      have h1 : 1 < frobMat g.1 / r := (one_lt_div hr).mpr hge
      rw [mul_div_assoc]
      linarith
    exact hg (Real.smoothTransition.zero_of_nonpos hle)
  have hnn : 0 ≤ fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      Real.smoothTransition (2 - 2 * frobMat g.1 / r) := fun _ ↦
    Real.smoothTransition.nonneg _
  have hne :
      Real.smoothTransition (2 - 2 * frobMat (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜).1 / r) ≠
      0 := by
    change Real.smoothTransition (2 - 2 * frobMat (1 : Matrix (Fin N) (Fin N) 𝕜) / r) ≠ 0
    rw [frobMat_one, mul_zero, zero_div, sub_zero,
      Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  exact hcont.integral_pos_of_hasCompactSupport_nonneg_ne_zero hsupp hnn hne

/-- Normalized smooth symmetric `K`-conjugation-invariant Frobenius mollifier kernel `bumpMat μ r`
on `Matrix (Fin N) (Fin N) 𝕜` (`\label{def:gs-slm-moll}`). -/
@[expose]
def bumpMat {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) (r : ℝ)
    (A : Matrix (Fin N) (Fin N) 𝕜) : ℝ :=
  (∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      Real.smoothTransition (2 - 2 * frobMat g.1 / r) ∂μ)⁻¹ *
    Real.smoothTransition (2 - 2 * frobMat A / r)

/-- Smoothness (`C^∞`) of `bumpMat μ r` on `Matrix (Fin N) (Fin N) 𝕜`
(`\label{def:gs-slm-moll}`). -/
theorem contDiff_bumpMat {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (bumpMat μ r) := by
  unfold bumpMat
  refine contDiff_const.mul ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ?_)
  exact contDiff_const.sub ((contDiff_const.mul contDiff_frobMat).div_const r)

/-- Nonnegativity of `bumpMat μ r` (`\label{def:gs-slm-moll}`). -/
theorem bumpMat_nonneg {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {r : ℝ} (hr : 0 < r) (A : Matrix (Fin N) (Fin N) 𝕜) :
    0 ≤ bumpMat μ r A :=
  mul_nonneg (inv_nonneg.mpr (rawBump_integral_pos μ hr).le) (Real.smoothTransition.nonneg _)

/-- Vanishing of `bumpMat μ r` outside `{frobMat A < r}` (`\label{def:gs-slm-moll}`). -/
theorem bumpMat_zero {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (r : ℝ) (hr : 0 < r) {A : Matrix (Fin N) (Fin N) 𝕜} (hA : r ≤ frobMat A) :
    bumpMat μ r A = 0 := by
  unfold bumpMat
  have hle : 2 - 2 * frobMat A / r ≤ 0 := by
    have h1 : 1 ≤ frobMat A / r := (one_le_div hr).mpr hA
    rw [mul_div_assoc]
    linarith
  rw [Real.smoothTransition.zero_of_nonpos hle, mul_zero]

/-- Compact support of `bumpMat μ r` on `SL(N, 𝕜)` (`\label{def:gs-slm-moll}`). -/
theorem compact_bumpMat {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) {r : ℝ} (hr : 0 < r) :
    HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ bumpMat μ r g.1) := by
  refine HasCompactSupport.of_support_subset_isCompact (compact_frobMat_le r) fun g hg ↦ ?_
  by_contra hgt
  exact hg (bumpMat_zero μ r hr (le_of_not_ge hgt))

/-- Unit integral of `bumpMat μ r` (`\label{def:gs-slm-moll}`). -/
theorem integral_bumpMat {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {r : ℝ} (hr : 0 < r) :
    ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, bumpMat μ r g.1 ∂μ = 1 := by
  unfold bumpMat
  rw [integral_const_mul, inv_mul_cancel₀ (rawBump_integral_pos μ hr).ne']

/-- Symmetry of `bumpMat μ r` under inversion (`\label{def:gs-slm-moll}`). -/
theorem bumpMat_inv {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) (r : ℝ)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    bumpMat μ r g⁻¹.1 = bumpMat μ r g.1 := by
  unfold bumpMat
  rw [frobMat_inv]

/-- Unitary conjugation invariance of `bumpMat μ r` (`\label{def:gs-slm-moll}`). -/
theorem bumpMat_conj {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) (r : ℝ)
    (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1)
    (g : Matrix.SpecialLinearGroup (Fin N) 𝕜) :
    bumpMat μ r (k.1 * g.1 * k.1ᴴ) = bumpMat μ r g.1 := by
  unfold bumpMat
  rw [frobMat_conj k hk g]

/-- Approximate-identity convergence `∫ bumpMat μ r g • F g dμ → F 1` as `r → 0⁺` for every
continuous `F : SL(N, 𝕜) → E` (`\label{prop:gs-slm-approx}`). -/
theorem bump_int_tendsto {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {F : Matrix.SpecialLinearGroup (Fin N) 𝕜 → E} (hF : Continuous F) :
    Tendsto (fun r : ℝ ↦ ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
        bumpMat μ r g.1 • F g ∂μ) (𝓝[>] 0) (𝓝 (F 1)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hmem : F ⁻¹' Metric.ball (F 1) (ε / 2) ∈
      𝓝 (1 : Matrix.SpecialLinearGroup (Fin N) 𝕜) :=
    hF.continuousAt (Metric.ball_mem_nhds (F 1) (half_pos hε))
  obtain ⟨V, hUsub, hVopen, hV1⟩ := mem_nhds_iff.mp hmem
  have hind : Topology.IsInducing
      (Subtype.val : Matrix.SpecialLinearGroup (Fin N) 𝕜 → Matrix (Fin N) (Fin N) 𝕜) :=
    Matrix.SpecialLinearGroup.isClosedEmbedding_val.isInducing
  obtain ⟨U, hUopen, rfl⟩ := hind.isOpen_iff.mp hVopen
  have hUopen' : IsOpen U := hUopen
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hUopen' 1 hV1
  let δ : ℝ := δ₀ / ((N : ℝ) + 1)
  have hδ_pos : 0 < δ := div_pos hδ₀_pos (by positivity)
  have hδ_sub : ∀ A : Matrix (Fin N) (Fin N) 𝕜,
      (∀ i j, ‖A i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ < δ) → A ∈ U := fun A hA ↦ by
    refine hδ₀_sub ?_
    rw [Metric.mem_ball, dist_eq_norm, Matrix.linfty_opNorm_def]
    have hrow : ∀ i : Fin N, ∑ j : Fin N, ‖(A - 1) i j‖ ≤ (N : ℝ) * δ := fun i ↦ by
      calc ∑ j : Fin N, ‖(A - 1) i j‖
          ≤ ∑ _j : Fin N, δ := Finset.sum_le_sum fun j _ ↦ (hA i j).le
        _ = (N : ℝ) * δ := by simp
    have hsup : ((Finset.univ.sup fun i : Fin N ↦ ∑ j : Fin N, ‖(A - 1) i j‖₊ : ℝ≥0) : ℝ) ≤
        (N : ℝ) * δ := by
      have hle : (Finset.univ.sup fun i : Fin N ↦ ∑ j : Fin N, ‖(A - 1) i j‖₊) ≤
          Real.toNNReal ((N : ℝ) * δ) := by
        refine Finset.sup_le fun i _ ↦ ?_
        rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ (by positivity)]
        exact hrow i
      exact (NNReal.coe_le_coe.mpr hle).trans_eq (Real.coe_toNNReal _ (by positivity))
    have hlt : (N : ℝ) * δ < δ₀ := by
      dsimp only [δ]
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith
    exact hsup.trans_lt hlt
  refine Filter.mem_of_superset (Ioo_mem_nhdsGT (mul_pos (half_pos hδ_pos) (half_pos hδ_pos))) ?_
  intro r ⟨hr_pos, hr_lt⟩
  change dist (∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, bumpMat μ r g.1 • F g ∂μ) (F 1) < ε
  rw [dist_eq_norm]
  have hcont_b : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ bumpMat μ r g.1) :=
    (contDiff_bumpMat μ r).continuous.comp continuous_subtype_val
  have hsupp_b := compact_bumpMat μ hr_pos
  have hF1 : F 1 = ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, bumpMat μ r g.1 • F 1 ∂μ := by
    rw [integral_smul_const, integral_bumpMat μ hr_pos, one_smul]
  have hint1 : Integrable (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      bumpMat μ r g.1 • F g) μ :=
    (hcont_b.smul hF).integrable_of_hasCompactSupport hsupp_b.smul_right
  have hint2 : Integrable (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      bumpMat μ r g.1 • F 1) μ :=
    (hcont_b.smul continuous_const).integrable_of_hasCompactSupport hsupp_b.smul_right
  have hdiff : (∫ g, bumpMat μ r g.1 • F g ∂μ) - F 1 =
      ∫ g, bumpMat μ r g.1 • (F g - F 1) ∂μ := by
    conv_lhs =>
      rhs
      rw [hF1]
    rw [← integral_sub hint1 hint2]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    rw [smul_sub]
  rw [hdiff]
  have hbound : ∀ g : Matrix.SpecialLinearGroup (Fin N) 𝕜,
      ‖bumpMat μ r g.1 • (F g - F 1)‖ ≤ bumpMat μ r g.1 * (ε / 2) := fun g ↦ by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (bumpMat_nonneg μ hr_pos g.1)]
    by_cases hfr : r ≤ frobMat g.1
    · rw [bumpMat_zero μ r hr_pos hfr, zero_mul, zero_mul]
    · have hlt : frobMat g.1 < r := lt_of_not_ge hfr
      have hmemU : g.1 ∈ U := hδ_sub g.1 fun i j ↦ by
        have hsq : ‖g.1 i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2 ≤ frobMat g.1 := by
          have h1 : ‖g.1 i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2 ≤
              ∑ b : Fin N, ‖g.1 i b - (1 : Matrix (Fin N) (Fin N) 𝕜) i b‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun b : Fin N ↦ ‖g.1 i b - (1 : Matrix (Fin N) (Fin N) 𝕜) i b‖ ^ 2)
              (fun b _ ↦ sq_nonneg _) (Finset.mem_univ j)
          have h2 : (∑ b : Fin N, ‖g.1 i b - (1 : Matrix (Fin N) (Fin N) 𝕜) i b‖ ^ 2) ≤
              ∑ a : Fin N, ∑ b : Fin N, ‖g.1 a b - (1 : Matrix (Fin N) (Fin N) 𝕜) a b‖ ^ 2 :=
            Finset.single_le_sum
              (f := fun a : Fin N ↦
                ∑ b : Fin N, ‖g.1 a b - (1 : Matrix (Fin N) (Fin N) 𝕜) a b‖ ^ 2)
              (fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
              (Finset.mem_univ i)
          have h3 : (0 : ℝ) ≤ ∑ a : Fin N, ∑ b : Fin N,
              ‖g.1.adjugate a b - (1 : Matrix (Fin N) (Fin N) 𝕜) a b‖ ^ 2 :=
            Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
          unfold frobMat
          linarith
        have hsq2 : ‖g.1 i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ ^ 2 < (δ / 2) ^ 2 := by
          rw [sq (δ / 2)]
          exact hsq.trans_lt (hlt.trans hr_lt)
        have hlt2 : ‖g.1 i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j‖ < δ / 2 := by
          nlinarith [hsq2, norm_nonneg (g.1 i j - (1 : Matrix (Fin N) (Fin N) 𝕜) i j)]
        linarith
      have hball : ‖F g - F 1‖ < ε / 2 := by
        simpa [Metric.mem_ball, dist_eq_norm] using hUsub hmemU
      exact mul_le_mul_of_nonneg_left hball.le (bumpMat_nonneg μ hr_pos g.1)
  have hint_b : Integrable (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      bumpMat μ r g.1 * (ε / 2)) μ :=
    (hcont_b.mul continuous_const).integrable_of_hasCompactSupport hsupp_b.mul_right
  have hle : ‖∫ g, bumpMat μ r g.1 • (F g - F 1) ∂μ‖ ≤
      ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, bumpMat μ r g.1 * (ε / 2) ∂μ :=
    norm_integral_le_of_norm_le hint_b (.of_forall hbound)
  rw [integral_mul_const, integral_bumpMat μ hr_pos, one_mul] at hle
  linarith

/-- Representation convolution operator `convOp μ ρ f v = ∫ f(g) • ρ(g) v dμ(g)`
(`\label{def:gs-slm-moll}`). -/
@[expose]
def convOp {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (f : Matrix (Fin N) (Fin N) 𝕜 → ℝ) (v : W) : W :=
  ∫ g, f g.1 • ρ g v ∂μ

/-- Evaluation formula for `convOp` (`\label{def:gs-slm-moll}`). -/
theorem convOp_def {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (f : Matrix (Fin N) (Fin N) 𝕜 → ℝ) (v : W) :
    convOp μ ρ f v = ∫ g, f g.1 • ρ g v ∂μ :=
  rfl

/-- Smooth Frobenius mollifier `mollOp μ ρ r v = convOp μ ρ (bumpMat μ r) v`
(`\label{def:gs-slm-moll}`). -/
@[expose]
def mollOp {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (r : ℝ) (v : W) : W :=
  convOp μ ρ (bumpMat μ r) v

/-- Evaluation formula for `mollOp` (`\label{def:gs-slm-moll}`). -/
theorem mollOp_def {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (r : ℝ) (v : W) :
    mollOp μ ρ r v = convOp μ ρ (bumpMat μ r) v :=
  rfl

/-- Integrability of the convolution integrand for continuous compactly supported kernels
(`\label{def:gs-slm-moll}`). -/
theorem integrable_conv {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ}
    (hf : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1))
    (hfc : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1))
    (v : W) :
    Integrable (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1 • ρ g v) μ :=
  (hf.smul (hsc.continuous_apply v)).integrable_of_hasCompactSupport hfc.smul_right

/-- Additivity of `convOp` in the vector argument (`\label{def:gs-slm-moll}`). -/
theorem convOp_add {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {f : Matrix (Fin N) (Fin N) 𝕜 → ℝ}
    (hf : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1))
    (hfc : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1))
    (v w : W) :
    convOp μ ρ f (v + w) = convOp μ ρ f v + convOp μ ρ f w := by
  unfold convOp
  simp_rw [map_add, smul_add]
  exact integral_add (integrable_conv μ hsc hf hfc v) (integrable_conv μ hsc hf hfc w)

/-- Scalar homogeneity of `convOp` in the vector argument (`\label{def:gs-slm-moll}`). -/
theorem convOp_smul {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    (ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W)
    (f : Matrix (Fin N) (Fin N) 𝕜 → ℝ) (c : ℝ) (v : W) :
    convOp μ ρ f (c • v) = c • convOp μ ρ f v := by
  unfold convOp
  simp_rw [map_smul, smul_comm (f _) c]
  exact integral_smul c _

/-- Operator norm bound for `convOp` on unitary representations
(`\label{def:gs-slm-moll}`). -/
theorem convOp_norm_le {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜))
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary)
    (f : Matrix (Fin N) (Fin N) 𝕜 → ℝ) (v : W) :
    ‖convOp μ ρ f v‖ ≤ (∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, |f g.1| ∂μ) * ‖v‖ := by
  unfold convOp
  have h1 := norm_integral_le_integral_norm
    (f := fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ f g.1 • ρ g v) (μ := μ)
  have h2 : (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ ‖f g.1 • ρ g v‖) =
      fun g ↦ |f g.1| * ‖v‖ := funext fun g ↦ by
    rw [norm_smul, Real.norm_eq_abs, hunit.norm_map g v]
  rw [h2, integral_mul_const] at h1
  exact h1

/-- Contraction bound `‖mollOp μ ρ r v‖ ≤ ‖v‖` (`\label{def:gs-slm-moll}`). -/
theorem mollOp_norm_le {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) {r : ℝ} (hr : 0 < r) (v : W) :
    ‖mollOp μ ρ r v‖ ≤ ‖v‖ := by
  have h := convOp_norm_le μ hunit (bumpMat μ r) v
  have habs : (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ |bumpMat μ r g.1|) =
      fun g ↦ bumpMat μ r g.1 := funext fun g ↦ abs_of_nonneg (bumpMat_nonneg μ hr g.1)
  rw [habs, integral_bumpMat μ hr, one_mul] at h
  exact h

/-- Self-adjointness of `mollOp μ ρ r` for `3 ≤ N` (`\label{def:gs-slm-moll}`). -/
theorem mollOp_adj {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hunit : ρ.IsUnitary) (hsc : ρ.IsJointlyContinuous)
    {r : ℝ} (hr : 0 < r) (v w : W) :
    inner ℝ (mollOp μ ρ r v) w = inner ℝ v (mollOp μ ρ r w) := by
  have hcont : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ bumpMat μ r g.1) :=
    (contDiff_bumpMat μ r).continuous.comp continuous_subtype_val
  have hsupp := compact_bumpMat μ hr
  have hint_v := integrable_conv μ hsc hcont hsupp v
  have hint_w := integrable_conv μ hsc hcont hsupp w
  have hL : inner ℝ (mollOp μ ρ r v) w =
      ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, bumpMat μ r g.1 * inner ℝ (ρ g v) w ∂μ := by
    rw [real_inner_comm]
    change innerSL ℝ w (∫ g, bumpMat μ r g.1 • ρ g v ∂μ) = _
    rw [← (innerSL ℝ w).integral_comp_comm hint_v]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    change inner ℝ w (bumpMat μ r g.1 • ρ g v) = _
    rw [real_inner_comm, inner_smul_left, conj_trivial]
  have hR : inner ℝ v (mollOp μ ρ r w) =
      ∫ g : Matrix.SpecialLinearGroup (Fin N) 𝕜, bumpMat μ r g.1 * inner ℝ v (ρ g w) ∂μ := by
    change innerSL ℝ v (∫ g, bumpMat μ r g.1 • ρ g w ∂μ) = _
    rw [← (innerSL ℝ v).integral_comp_comm hint_w]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    change inner ℝ v (bumpMat μ r g.1 • ρ g w) = _
    rw [inner_smul_right]
  rw [hL, hR]
  have hcont_f : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      bumpMat μ r g.1 * inner ℝ v (ρ g w)) :=
    hcont.mul (continuous_const.inner (hsc.continuous_apply w))
  have hsupp_f : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      bumpMat μ r g.1 * inner ℝ v (ρ g w)) := hsupp.mul_right
  rw [← integral_inv_sl hN μ hcont_f hsupp_f]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [bumpMat_inv, hunit.inner_map_left]

/-- Unitary commutation `ρ k (mollOp μ ρ r v) = mollOp μ ρ r (ρ k v)` (`3 ≤ N`)
(`\label{def:gs-slm-moll}`). -/
theorem mollOp_comm_unit {𝕜 : Type} [RCLike 𝕜] {N : ℕ} (hN : 3 ≤ N)
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous)
    {r : ℝ} (hr : 0 < r)
    (k : Matrix.SpecialLinearGroup (Fin N) 𝕜) (hk : k.1ᴴ * k.1 = 1) (v : W) :
    ρ k (mollOp μ ρ r v) = mollOp μ ρ r (ρ k v) := by
  have hcont : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ bumpMat μ r g.1) :=
    (contDiff_bumpMat μ r).continuous.comp continuous_subtype_val
  have hsupp := compact_bumpMat μ hr
  have hk_inv : k⁻¹.1 = k.1ᴴ := by
    calc k⁻¹.1 = 1 * k⁻¹.1 := (Matrix.one_mul _).symm
      _ = (k.1ᴴ * k.1) * k⁻¹.1 := by rw [hk]
      _ = k.1ᴴ * (k.1 * k⁻¹.1) := Matrix.mul_assoc _ _ _
      _ = k.1ᴴ := by
            rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel,
              Matrix.SpecialLinearGroup.coe_one, Matrix.mul_one]
  unfold mollOp convOp
  rw [← (ρ k).integral_comp_comm (integrable_conv μ hsc hcont hsupp v)]
  have hstep1 : (∫ g, ρ k (bumpMat μ r g.1 • ρ g v) ∂μ) =
      ∫ g, bumpMat μ r (k⁻¹ * g).1 • ρ g v ∂μ := by
    have hmul := integral_mul_left_eq_self
      (f := fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦ bumpMat μ r (k⁻¹ * g).1 • ρ g v)
      (μ := μ) k
    rw [← hmul]
    refine integral_congr_ae (.of_forall fun g ↦ ?_)
    dsimp only
    rw [map_smul, ← rep_mul_apply, inv_mul_cancel_left]
  rw [hstep1]
  have hcont_g : Continuous (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      bumpMat μ r (k⁻¹ * g).1 • ρ g v) :=
    (hcont.comp (continuous_const.mul continuous_id)).smul (hsc.continuous_apply v)
  have hsupp_g : HasCompactSupport (fun g : Matrix.SpecialLinearGroup (Fin N) 𝕜 ↦
      bumpMat μ r (k⁻¹ * g).1 • ρ g v) :=
    (hsupp.comp_homeomorph (Homeomorph.mulLeft k⁻¹)).smul_right
  rw [← integral_right_sl hN μ hcont_g hsupp_g k]
  refine integral_congr_ae (.of_forall fun g ↦ ?_)
  dsimp only
  rw [rep_mul_apply]
  congr 1
  have hconj : (k⁻¹ * (g * k)).1 = k.1ᴴ * g.1 * k.1 := by
    rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_mul, hk_inv,
      Matrix.mul_assoc]
  have hk_star : k⁻¹.1ᴴ * k⁻¹.1 = 1 := by
    rw [hk_inv, Matrix.conjTranspose_conjTranspose]
    exact (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hk
  have h1 := bumpMat_conj μ r k⁻¹ hk_star g
  have h2 : k⁻¹.1 * g.1 * k⁻¹.1ᴴ = (k⁻¹ * (g * k)).1 := by
    rw [hconj, hk_inv, Matrix.conjTranspose_conjTranspose]
  rw [← h2, h1]

/-- Strong convergence `mollOp μ ρ r v → v` as `r → 0⁺` (`\label{prop:gs-slm-approx}`). -/
theorem mollOp_tendsto {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    [MeasurableSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    [BorelSpace (Matrix.SpecialLinearGroup (Fin N) 𝕜)]
    (μ : Measure (Matrix.SpecialLinearGroup (Fin N) 𝕜)) [μ.IsHaarMeasure]
    {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] [CompleteSpace W]
    {ρ : ContRepresentation ℝ (Matrix.SpecialLinearGroup (Fin N) 𝕜) W}
    (hsc : ρ.IsJointlyContinuous) (v : W) :
    Tendsto (fun r : ℝ ↦ mollOp μ ρ r v) (𝓝[>] 0) (𝓝 v) := by
  simpa only [mollOp, convOp, rep_one_apply] using bump_int_tendsto μ (hsc.continuous_apply v)

/-! ### 3. Cartan Orthonormal Expansion and Ground Realization -/

/-- Orthonormal Cartan expansion of any trace-zero matrix in `symBasis ⊕ skewBasis`
(`\label{prop:gs-slm-approx}`). -/
theorem cartan_decomp {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) 𝕜) (hM : M.trace = 0) :
    M = (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
          RCLike.re (M * (symBasis 𝕜 N a).val).trace • (symBasis 𝕜 N a).val) +
        (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
          (-RCLike.re (M * (skewBasis 𝕜 N r).val).trace) • (skewBasis 𝕜 N r).val) := by
  let Mp : SymLie 𝕜 N :=
    ⟨((1 / 2 : ℝ) : 𝕜) • (M + Mᴴ),
      by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, RCLike.star_def, RCLike.conj_ofReal, add_comm],
      by
        rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose, hM, star_zero,
          add_zero, smul_zero]⟩
  let Mk : SkewLie 𝕜 N :=
    ⟨((1 / 2 : ℝ) : 𝕜) • (M - Mᴴ),
      by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose, RCLike.star_def, RCLike.conj_ofReal,
          ← smul_neg, neg_sub],
      by
        rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, hM, star_zero,
          sub_zero, smul_zero]⟩
  have hsplit : M = Mp.val + Mk.val := by
    dsimp only [Mp, Mk]
    rw [← smul_add, add_add_sub_cancel, ← two_smul 𝕜 M, smul_smul]
    have h2 : ((1 / 2 : ℝ) : 𝕜) * (2 : 𝕜) = 1 := by
      push_cast
      norm_num
    rw [h2, one_smul]
  have hp := congrArg SymLie.val ((symBasis 𝕜 N).sum_repr' Mp)
  have hk := congrArg SkewLie.val ((skewBasis 𝕜 N).sum_repr' Mk)
  have hsumP : ∀ (s : Finset (Fin (Module.finrank ℝ (SymLie 𝕜 N))))
      (f : Fin (Module.finrank ℝ (SymLie 𝕜 N)) → SymLie 𝕜 N),
      (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, SymLie.val_add, ih]
  have hsumK : ∀ (s : Finset (Fin (Module.finrank ℝ (SkewLie 𝕜 N))))
      (f : Fin (Module.finrank ℝ (SkewLie 𝕜 N)) → SkewLie 𝕜 N),
      (∑ r ∈ s, f r).val = ∑ r ∈ s, (f r).val := by
    intro s f
    induction s using Finset.induction_on with
    | empty => simp
    | insert r s hr ih => rw [Finset.sum_insert hr, Finset.sum_insert hr, SkewLie.val_add, ih]
  rw [hsumP] at hp
  rw [hsumK] at hk
  conv_lhs => rw [hsplit, ← hp, ← hk]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [SymLie.val_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    congr 1
    simp only [SymLie.inner_def, Mp]
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
      RCLike.re_ofReal_mul, map_add]
    have hconj : RCLike.re ((symBasis 𝕜 N a).val * Mᴴ).trace =
        RCLike.re ((symBasis 𝕜 N a).val * M).trace := by
      have hs : ((symBasis 𝕜 N a).val * Mᴴ).trace = star ((symBasis 𝕜 N a).val * M).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (symBasis 𝕜 N a).herm.eq,
          Matrix.trace_mul_comm]
      rw [hs, RCLike.star_def, RCLike.conj_re]
    rw [hconj, Matrix.trace_mul_comm]
    ring
  · refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [SkewLie.val_smul, ← RCLike.real_smul_eq_coe_smul (K := 𝕜)]
    congr 1
    simp only [SkewLie.inner_def, Mk]
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
      RCLike.re_ofReal_mul, map_sub]
    have hconj : RCLike.re ((skewBasis 𝕜 N r).val * Mᴴ).trace =
        -RCLike.re ((skewBasis 𝕜 N r).val * M).trace := by
      have hs : ((skewBasis 𝕜 N r).val * Mᴴ).trace =
          -star ((skewBasis 𝕜 N r).val * M).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (skewBasis 𝕜 N r).skew,
          Matrix.mul_neg, Matrix.trace_neg, neg_neg, Matrix.trace_mul_comm]
      rw [hs, map_neg, RCLike.star_def, RCLike.conj_re]
    rw [hconj, Matrix.trace_mul_comm]
    ring

/-- Frobenius Parseval identity in the Cartan orthonormal basis for any trace-zero matrix
(`\label{prop:gs-slm-approx}`). -/
theorem cartan_parseval {𝕜 : Type} [RCLike 𝕜] {N : ℕ}
    (M : Matrix (Fin N) (Fin N) 𝕜) (hM : M.trace = 0) :
    (∑ a : Fin (Module.finrank ℝ (SymLie 𝕜 N)),
        RCLike.re (M * (symBasis 𝕜 N a).val).trace ^ 2) +
    (∑ r : Fin (Module.finrank ℝ (SkewLie 𝕜 N)),
        (-RCLike.re (M * (skewBasis 𝕜 N r).val).trace) ^ 2) =
      RCLike.re (Mᴴ * M).trace := by
  let Mp : SymLie 𝕜 N :=
    ⟨((1 / 2 : ℝ) : 𝕜) • (M + Mᴴ),
      by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_add,
          Matrix.conjTranspose_conjTranspose, RCLike.star_def, RCLike.conj_ofReal, add_comm],
      by
        rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_conjTranspose, hM, star_zero,
          add_zero, smul_zero]⟩
  let Mk : SkewLie 𝕜 N :=
    ⟨((1 / 2 : ℝ) : 𝕜) • (M - Mᴴ),
      by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_conjTranspose, RCLike.star_def, RCLike.conj_ofReal,
          ← smul_neg, neg_sub],
      by
        rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_conjTranspose, hM, star_zero,
          sub_zero, smul_zero]⟩
  have h1 : ∀ a, RCLike.re (M * (symBasis 𝕜 N a).val).trace = inner ℝ (symBasis 𝕜 N a) Mp := by
    intro a
    simp only [SymLie.inner_def, Mp]
    rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul,
      RCLike.re_ofReal_mul, map_add]
    have hconj : RCLike.re ((symBasis 𝕜 N a).val * Mᴴ).trace =
        RCLike.re ((symBasis 𝕜 N a).val * M).trace := by
      have hs : ((symBasis 𝕜 N a).val * Mᴴ).trace = star ((symBasis 𝕜 N a).val * M).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (symBasis 𝕜 N a).herm.eq,
          Matrix.trace_mul_comm]
      rw [hs, RCLike.star_def, RCLike.conj_re]
    rw [hconj, Matrix.trace_mul_comm]
    ring
  have h2 : ∀ r, -RCLike.re (M * (skewBasis 𝕜 N r).val).trace = inner ℝ (skewBasis 𝕜 N r) Mk := by
    intro r
    simp only [SkewLie.inner_def, Mk]
    rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
      RCLike.re_ofReal_mul, map_sub]
    have hconj : RCLike.re ((skewBasis 𝕜 N r).val * Mᴴ).trace =
        -RCLike.re ((skewBasis 𝕜 N r).val * M).trace := by
      have hs : ((skewBasis 𝕜 N r).val * Mᴴ).trace =
          -star ((skewBasis 𝕜 N r).val * M).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, (skewBasis 𝕜 N r).skew,
          Matrix.mul_neg, Matrix.trace_neg, neg_neg, Matrix.trace_mul_comm]
      rw [hs, map_neg, RCLike.star_def, RCLike.conj_re]
    rw [hconj, Matrix.trace_mul_comm]
    ring
  simp_rw [h1, h2]
  have hp : ∑ a, inner ℝ (symBasis 𝕜 N a) Mp ^ 2 = inner ℝ Mp Mp := by
    have h := (symBasis 𝕜 N).sum_inner_mul_inner Mp Mp
    rw [← h]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [real_inner_comm Mp, sq]
  have hk : ∑ r, inner ℝ (skewBasis 𝕜 N r) Mk ^ 2 = inner ℝ Mk Mk := by
    have h := (skewBasis 𝕜 N).sum_inner_mul_inner Mk Mk
    rw [← h]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [real_inner_comm Mk, sq]
  rw [hp, hk, SymLie.inner_def, SkewLie.inner_def]
  have hMp_sq : Mp.val * Mp.val =
      ((1 / 4 : ℝ) : 𝕜) • (M * M + M * Mᴴ + Mᴴ * M + Mᴴ * Mᴴ) := by
    dsimp only [Mp]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.mul_add]
    have hq : ((1 / 2 : ℝ) : 𝕜) * ((1 / 2 : ℝ) : 𝕜) = ((1 / 4 : ℝ) : 𝕜) := by
      push_cast
      norm_num
    rw [hq]
    congr 1
    abel
  have hMk_sq : Mk.val * Mk.val =
      ((1 / 4 : ℝ) : 𝕜) • (M * M - M * Mᴴ - Mᴴ * M + Mᴴ * Mᴴ) := by
    dsimp only [Mk]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.sub_mul, Matrix.mul_sub,
      Matrix.mul_sub]
    have hq : ((1 / 2 : ℝ) : 𝕜) * ((1 / 2 : ℝ) : 𝕜) = ((1 / 4 : ℝ) : 𝕜) := by
      push_cast
      norm_num
    rw [hq]
    congr 1
    abel
  rw [hMp_sq, hMk_sq, ← map_neg, ← map_add, ← Matrix.trace_neg, ← Matrix.trace_add]
  have hcomb : ((1 / 4 : ℝ) : 𝕜) • (M * M + M * Mᴴ + Mᴴ * M + Mᴴ * Mᴴ) +
      -(((1 / 4 : ℝ) : 𝕜) • (M * M - M * Mᴴ - Mᴴ * M + Mᴴ * Mᴴ)) =
      ((1 / 2 : ℝ) : 𝕜) • (M * Mᴴ + Mᴴ * M) := by
    rw [← smul_neg, ← smul_add]
    have heq : (M * M + M * Mᴴ + Mᴴ * M + Mᴴ * Mᴴ) + -(M * M - M * Mᴴ - Mᴴ * M + Mᴴ * Mᴴ) =
        (2 : 𝕜) • (M * Mᴴ + Mᴴ * M) := by
      rw [two_smul]
      abel
    rw [heq, smul_smul]
    have hq : ((1 / 4 : ℝ) : 𝕜) * (2 : 𝕜) = ((1 / 2 : ℝ) : 𝕜) := by
      push_cast
      norm_num
    rw [hq]
  rw [hcomb, Matrix.trace_smul, Matrix.trace_add, Matrix.trace_mul_comm M Mᴴ, smul_eq_mul,
    RCLike.re_ofReal_mul, map_add]
  ring

/-- Ground realization exercising `slExp`, `frobMat`, and `modular_sl_one` at `N = 3`
(`\label{prop:gs-slm-ground}`). -/
theorem ground_lie_moll :
    slExp (0 : Matrix (Fin 3) (Fin 3) ℝ) (Matrix.trace_zero (Fin 3) ℝ) = 1 ∧
    frobMat (1 : Matrix (Fin 3) (Fin 3) ℝ) = 0 ∧
    Measure.modularCharacter (1 : Matrix.SpecialLinearGroup (Fin 3) ℝ) = 1 :=
  ⟨slExp_zero, frobMat_one, modular_sl_one (by norm_num) 1⟩

end PaperLib.Algebra.KTheory.GarlandSiegel.SmoothLieMollifier
