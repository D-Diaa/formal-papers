/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.NumberTheory.ClassFieldHecke.HeckeAnalytic.HeckeCharacterL
public import Mathlib.Analysis.Meromorphic.Basic

import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.NumberTheory.NumberField.Discriminant.Different
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.NumberTheory.LFunctions.DedekindZeta.UnitQuotient
import TauCeti.NumberTheory.LFunctions.Theta.Mellin.Kernel
import TauCeti.NumberTheory.NumberField.CanonicalEmbedding.TraceDual

/-!
# Reciprocal Hecke Gamma Bounds and Dual Mellin Estimates on `Re s = -1/2`

This module provides the archimedean Gamma-ratio and dual-lattice Mellin estimates used to
establish polynomial vertical-strip growth of normalized unitary Hecke `L`-functions:

1. **Reciprocal Hecke Gamma factor**: `invHeckeGammaFactor`, its entirety
   (`differentiable_invHeckeGammaFactor`), and quadratic exponential bound
   (`isBigO_invHeckeGammaFactor_exp_sq`).
2. **Algebraic Gamma-ratio bound on `Re s = -1/2`**
   (`norm_heckeGammaFactor_dual_mul_inv_le_of_re_eq_neg_half`): using only the Gamma recurrence
   and conjugate symmetry (without Stirling), the ratio
   `heckeGammaFactor p (-m) (-v) (1 - s) / heckeGammaFactor p m v s` on `Re s = -1/2` is bounded
   by `C * (|s.im| + 3) ^ [K : ℚ]`.
3. **Dual lattice pullback and unfolding on `Re (1 - s) = 3/2`**
   (`norm_dual_mellin_le_of_re_eq_neg_half`): pulling back the Euclidean dual lattice of `J * 𝔣`
   along `z ↦ N₀⁻¹ • traceToEuclidean K z` reduces the dual Mellin kernel of `secWeightedFEPair`
   to an ideal-lattice Mellin kernel for the dual infinity type `(p, -m, -v)`.

## Main declarations

* `TauCeti.LFunctions.invHeckeGammaFactor`,
  `TauCeti.LFunctions.differentiable_invHeckeGammaFactor`,
  `TauCeti.LFunctions.isBigO_invHeckeGammaFactor_exp_sq`.
* `TauCeti.LFunctions.norm_heckeGammaFactor_dual_mul_inv_le_of_re_eq_neg_half`.
* `TauCeti.LFunctions.secCosetDualWeight`, `TauCeti.LFunctions.secWeightedFEPair`,
  `TauCeti.LFunctions.norm_dual_mellin_le_of_re_eq_neg_half`.
-/

public noncomputable section

open Complex Filter IsDedekindDomain MeasureTheory NumberField NumberField.InfinitePlace
  NumberField.mixedEmbedding NumberField.mixedEmbedding.fundamentalCone NumberField.Units Set
  Submodule TauCeti TauCeti.GlobalNumberFields TauCeti.GlobalNumberFields.HeckeCharacter
  TauCeti.NumberField.mixedEmbedding Topology
open scoped BigOperators ComplexConjugate NumberField Pointwise nonZeroDivisors

namespace TauCeti.LFunctions

attribute [local instance] Classical.propDecidable

variable {K : Type*} [Field K] [NumberField K]

/-! ### Step A: Reciprocal Hecke Gamma factor and algebraic ratio bound on `Re s = -1/2` -/

/-- The reciprocal of `heckeGammaFactor p m v`, an entire function on `ℂ`. -/
def invHeckeGammaFactor
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (s : ℂ) : ℂ :=
  (heckeGammaFactor p m v s)⁻¹

/-- Definitional equation for `invHeckeGammaFactor`. -/
theorem invHeckeGammaFactor_def
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (s : ℂ) :
    invHeckeGammaFactor p m v s = (heckeGammaFactor p m v s)⁻¹ := (rfl)

/-- The reciprocal Hecke Gamma factor is entire on `ℂ`. -/
theorem differentiable_invHeckeGammaFactor
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) :
    Differentiable ℂ (invHeckeGammaFactor p m v) := by
  have hfun : invHeckeGammaFactor p m v =
      fun s ↦ ∏ w : InfinitePlace K,
        (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
          (harmonicPlaceDeg p m w : ℂ)))⁻¹ := by
    funext s
    rw [invHeckeGammaFactor_def, heckeGammaFactor_def, Finset.prod_inv_distrib]
  rw [hfun]
  have hprod : ∀ S : Finset (InfinitePlace K),
      Differentiable ℂ fun s : ℂ ↦ ∏ w ∈ S,
        (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
          (harmonicPlaceDeg p m w : ℂ)))⁻¹ := by
    intro S
    induction S using Finset.induction with
    | empty =>
      simp only [Finset.prod_empty]
      exact differentiable_const 1
    | @insert w T hw ih =>
      have hsplit : (fun s : ℂ ↦ ∏ u ∈ insert w T,
          (Gammaℝ ((mult u : ℂ) * (s - Complex.I * (v u : ℂ)) +
            (harmonicPlaceDeg p m u : ℂ)))⁻¹) =
          fun s ↦ (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
            (harmonicPlaceDeg p m w : ℂ)))⁻¹ *
          ∏ u ∈ T, (Gammaℝ ((mult u : ℂ) * (s - Complex.I * (v u : ℂ)) +
            (harmonicPlaceDeg p m u : ℂ)))⁻¹ :=
        funext fun s ↦ Finset.prod_insert hw
      rw [hsplit]
      have hlin : Differentiable ℂ fun s : ℂ ↦
          (mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ) :=
        ((differentiable_id.sub (differentiable_const _)).const_mul _).add
          (differentiable_const _)
      exact (Complex.differentiable_Gammaℝ_inv.comp hlin).mul ih
  exact hprod Finset.univ

/-- Quadratic exponential upper bound for `invHeckeGammaFactor` on all of `ℂ`. -/
theorem isBigO_invHeckeGammaFactor_exp_sq
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) :
    ∃ B > (0 : ℝ), ∀ s : ℂ,
      ‖invHeckeGammaFactor p m v s‖ ≤ Real.exp (B * (1 + ‖s‖ ^ 2)) := by
  let M : ℝ := ∑ w : InfinitePlace K,
    ((mult w : ℝ) * |v w| + (harmonicPlaceDeg p m w : ℝ))
  have hM : 0 ≤ M := Finset.sum_nonneg fun w _ ↦ by positivity
  let A : ℝ := 2 + (Module.finrank ℚ K : ℝ) + M
  have hA : 2 ≤ A := by
    dsimp only [A]
    have : (0 : ℝ) ≤ Module.finrank ℚ K := Nat.cast_nonneg _
    linarith
  let B : ℝ := 15 * (Fintype.card (InfinitePlace K) : ℝ) * (8 * A ^ 2) + 1
  refine ⟨B, by positivity, fun s ↦ ?_⟩
  rw [invHeckeGammaFactor_def, heckeGammaFactor_def, norm_inv, norm_prod, ← Finset.prod_inv_distrib]
  have hfac (w : InfinitePlace K) :
      ‖(Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
        (harmonicPlaceDeg p m w : ℂ)))⁻¹‖ ≤
        Real.exp (15 * (8 * A ^ 2) * (1 + ‖s‖ ^ 2)) := by
    set ζ : ℂ := (mult w : ℂ) * (s - Complex.I * (v w : ℂ)) + (harmonicPlaceDeg p m w : ℂ)
    have hζ_le : ‖ζ‖ ≤ A * (1 + ‖s‖) := by
      have hm_le : (mult w : ℝ) ≤ (Module.finrank ℚ K : ℝ) := by
        rw [← sum_mult_eq_finrank]
        exact Finset.single_le_sum (fun u _ ↦ Nat.cast_nonneg (α := ℝ) (mult u))
          (Finset.mem_univ w)
      have hc_le : (mult w : ℝ) * |v w| + (harmonicPlaceDeg p m w : ℝ) ≤ M :=
        Finset.single_le_sum
          (f := fun u : InfinitePlace K ↦ (mult u : ℝ) * |v u| + (harmonicPlaceDeg p m u : ℝ))
          (fun u _ ↦ by positivity) (Finset.mem_univ w)
      have h1 : ‖ζ‖ ≤ (mult w : ℝ) * (‖s‖ + |v w|) + (harmonicPlaceDeg p m w : ℝ) := by
        calc ‖ζ‖ ≤ ‖(mult w : ℂ) * (s - Complex.I * (v w : ℂ))‖ +
                ‖(harmonicPlaceDeg p m w : ℂ)‖ := norm_add_le _ _
          _ = (mult w : ℝ) * ‖s - Complex.I * (v w : ℂ)‖ + (harmonicPlaceDeg p m w : ℝ) := by
              rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
          _ ≤ (mult w : ℝ) * (‖s‖ + ‖Complex.I * (v w : ℂ)‖) + (harmonicPlaceDeg p m w : ℝ) := by
              gcongr; exact norm_sub_le _ _
          _ = (mult w : ℝ) * (‖s‖ + |v w|) + (harmonicPlaceDeg p m w : ℝ) := by
              rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
      have h2 : (mult w : ℝ) * (‖s‖ + |v w|) + (harmonicPlaceDeg p m w : ℝ) ≤
          A * (1 + ‖s‖) := by
        have hsn : 0 ≤ ‖s‖ := norm_nonneg s
        dsimp only [A]
        nlinarith
      exact h1.trans h2
    refine (Complex.norm_inv_Gammaℝ_le_exp_mul_log ζ).trans (Real.exp_le_exp.mpr ?_)
    have hlog : Real.log (2 + ‖ζ‖) ≤ 1 + ‖ζ‖ := by
      have hpos : (0 : ℝ) < 2 + ‖ζ‖ := by positivity
      linarith [Real.log_le_sub_one_of_pos hpos]
    have hsq : (1 + ‖ζ‖) * (1 + ‖ζ‖) ≤ (8 * A ^ 2) * (1 + ‖s‖ ^ 2) := by
      have h1 : 1 + ‖ζ‖ ≤ A * (2 + ‖s‖) := by linarith
      have h2 : (2 + ‖s‖) ^ 2 ≤ 8 * (1 + ‖s‖ ^ 2) := by
        nlinarith [sq_nonneg (2 - ‖s‖), norm_nonneg s]
      have h3 : (1 + ‖ζ‖) * (1 + ‖ζ‖) ≤ A ^ 2 * (2 + ‖s‖) ^ 2 := by
        have hnn : 0 ≤ 1 + ‖ζ‖ := by positivity
        nlinarith
      nlinarith [sq_nonneg A]
    have hprod_le : (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖) ≤ (8 * A ^ 2) * (1 + ‖s‖ ^ 2) := by
      calc (1 + ‖ζ‖) * Real.log (2 + ‖ζ‖)
          ≤ (1 + ‖ζ‖) * (1 + ‖ζ‖) := mul_le_mul_of_nonneg_left hlog (by positivity)
        _ ≤ (8 * A ^ 2) * (1 + ‖s‖ ^ 2) := hsq
    nlinarith
  have hprod_le : (∏ w : InfinitePlace K,
      (‖Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
        (harmonicPlaceDeg p m w : ℂ))‖)⁻¹) ≤
      ∏ _w : InfinitePlace K, Real.exp (15 * (8 * A ^ 2) * (1 + ‖s‖ ^ 2)) :=
    Finset.prod_le_prod₀
      (fun w _ ↦ inv_nonneg.mpr (norm_nonneg _))
      (fun w _ ↦ by rw [← norm_inv]; exact hfac w)
  refine hprod_le.trans ?_
  rw [Finset.prod_const, Finset.card_univ, ← Real.exp_nat_mul]
  refine Real.exp_le_exp.mpr ?_
  dsimp only [B]
  nlinarith [sq_nonneg ‖s‖]

omit [NumberField K] in
private theorem harmonicPlaceDeg_neg
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (w : InfinitePlace K) :
    harmonicPlaceDeg p (-m) w = harmonicPlaceDeg p m w := by
  by_cases hw : w.IsReal
  · rw [harmonicPlaceDeg_isReal p (-m) ⟨w, hw⟩, harmonicPlaceDeg_isReal p m ⟨w, hw⟩]
  · have hwc : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.mp hw
    rw [harmonicPlaceDeg_isComplex p (-m) ⟨w, hwc⟩, harmonicPlaceDeg_isComplex p m ⟨w, hwc⟩,
      Pi.neg_apply, Int.natAbs_neg]

private theorem norm_Gammaℝ_dual_mul_inv_le_of_re_eq_neg_half
    (k : ℕ) (hk : k = 1 ∨ k = 2) (d : ℕ) (vw : ℝ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, s.re = -(1 / 2 : ℝ) →
      ‖Gammaℝ ((k : ℂ) * (1 - s + Complex.I * (vw : ℂ)) + (d : ℂ)) *
          (Gammaℝ ((k : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)))⁻¹‖ ≤
        C * (|s.im| + 3) ^ k := by
  set a : ℝ := (|vw| + (d : ℝ) + 3)
  have ha : 3 ≤ a := by
    dsimp only [a]
    linarith [abs_nonneg vw, Nat.cast_nonneg (α := ℝ) d]
  set C : ℝ := Real.pi ^ (-(k : ℝ) / 2) * (2 * a) ^ k
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun s hs ↦ ?_⟩
  set z : ℂ := ((k : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)) / 2
  set w : ℂ := ((k : ℂ) * (1 - s + Complex.I * (vw : ℂ)) + (d : ℂ)) / 2
  have hconj : conj w = z + (k : ℂ) := by
    apply Complex.ext
    · simp only [w, z, Complex.conj_re, Complex.div_ofNat_re, Complex.add_re, Complex.mul_re,
        Complex.sub_re, Complex.natCast_re, Complex.natCast_im, Complex.one_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hs]
      ring
    · simp only [w, z, Complex.conj_im, Complex.div_ofNat_im, Complex.add_im, Complex.mul_im,
        Complex.sub_im, Complex.natCast_re, Complex.natCast_im, Complex.one_im,
        Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  have hGamma_norm : ‖Complex.Gamma w‖ = ‖Complex.Gamma (z + (k : ℂ))‖ := by
    rw [← Complex.norm_conj, ← Complex.Gamma_conj, hconj]
  have hpi_factor :
      ‖(Real.pi : ℂ) ^ (-((k : ℂ) * (1 - s + Complex.I * (vw : ℂ)) + (d : ℂ)) / 2) *
          ((Real.pi : ℂ) ^ (-((k : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)) / 2))⁻¹‖ =
        Real.pi ^ (-(k : ℝ)) := by
    rw [← Complex.cpow_neg, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'),
      Complex.norm_cpow_eq_rpow_re_of_pos Real.pi_pos]
    congr 1
    simp only [Complex.add_re, Complex.neg_re, Complex.div_ofNat_re, Complex.mul_re,
      Complex.sub_re, Complex.natCast_re, Complex.natCast_im, Complex.one_re,
      Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, hs]
    ring
  have hpi_le : Real.pi ^ (-(k : ℝ)) ≤ Real.pi ^ (-(k : ℝ) / 2) :=
    Real.rpow_le_rpow_of_exponent_le (by linarith [Real.two_le_pi])
      (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have hGamma_ratio :
      ‖Complex.Gamma (z + (k : ℂ)) * (Complex.Gamma z)⁻¹‖ ≤ (2 * a) ^ k * (|s.im| + 3) ^ k := by
    have hz_norm : ‖z‖ ≤ a * (|s.im| + 3) := by
      have hre : |z.re| ≤ (k : ℝ) + (d : ℝ) := by
        have hzre : z.re = (-(k : ℝ) / 2 + (d : ℝ)) / 2 := by
          simp only [z, Complex.div_ofNat_re, Complex.add_re, Complex.mul_re, Complex.sub_re,
            Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im, hs]
          ring
        rw [hzre, abs_le]
        constructor <;> linarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) d]
      have him : |z.im| ≤ (k : ℝ) / 2 * (|s.im| + |vw|) := by
        have hzim : z.im = (k : ℝ) / 2 * (s.im - vw) := by
          simp only [z, Complex.div_ofNat_im, Complex.add_im, Complex.mul_im, Complex.sub_im,
            Complex.natCast_re, Complex.natCast_im, Complex.I_re, Complex.I_im,
            Complex.ofReal_re, Complex.ofReal_im]
          ring
        rw [hzim, abs_mul, abs_of_nonneg (by positivity)]
        gcongr
        exact abs_sub _ _
      have hk2 : (k : ℝ) ≤ 2 := by rcases hk with rfl | rfl <;> norm_num
      have hle := Complex.norm_le_abs_re_add_abs_im z
      dsimp only [a]
      nlinarith [abs_nonneg s.im, abs_nonneg vw, Nat.cast_nonneg (α := ℝ) d]
    rcases hk with rfl | rfl
    · rw [Nat.cast_one, pow_one, pow_one, Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z]
      have h1 : ‖Complex.Gamma (z + 1) * (z * (Complex.Gamma (z + 1))⁻¹)‖ ≤ ‖z‖ := by
        by_cases hG : Complex.Gamma (z + 1) = 0
        · rw [hG, zero_mul, norm_zero]; exact norm_nonneg _
        · rw [show Complex.Gamma (z + 1) * (z * (Complex.Gamma (z + 1))⁻¹) =
              z * (Complex.Gamma (z + 1) * (Complex.Gamma (z + 1))⁻¹) by ring,
            mul_inv_cancel₀ hG, mul_one]
      exact h1.trans (by nlinarith [abs_nonneg s.im])
    · rw [Nat.cast_ofNat]
      have hrec : (Complex.Gamma z)⁻¹ = z * (z + 1) * (Complex.Gamma (z + 2))⁻¹ := by
        rw [Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one z,
          Complex.one_div_Gamma_eq_self_mul_one_div_Gamma_add_one (z + 1),
          show z + 1 + 1 = z + 2 by ring]
        ring
      rw [hrec]
      have h1 : ‖Complex.Gamma (z + 2) * (z * (z + 1) * (Complex.Gamma (z + 2))⁻¹)‖ ≤
          ‖z‖ * ‖z + 1‖ := by
        by_cases hG : Complex.Gamma (z + 2) = 0
        · rw [hG, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) (norm_nonneg _)
        · rw [show Complex.Gamma (z + 2) * (z * (z + 1) * (Complex.Gamma (z + 2))⁻¹) =
              (z * (z + 1)) * (Complex.Gamma (z + 2) * (Complex.Gamma (z + 2))⁻¹) by ring,
            mul_inv_cancel₀ hG, mul_one, norm_mul]
      have hz1 : ‖z + 1‖ ≤ 2 * a * (|s.im| + 3) := by
        calc ‖z + 1‖ ≤ ‖z‖ + ‖(1 : ℂ)‖ := norm_add_le _ _
          _ ≤ a * (|s.im| + 3) + 1 := by simp [hz_norm]
          _ ≤ 2 * a * (|s.im| + 3) := by nlinarith [abs_nonneg s.im]
      have hz' : ‖z‖ ≤ 2 * a * (|s.im| + 3) := by nlinarith [abs_nonneg s.im]
      calc ‖Complex.Gamma (z + 2) * (z * (z + 1) * (Complex.Gamma (z + 2))⁻¹)‖
          ≤ ‖z‖ * ‖z + 1‖ := h1
        _ ≤ (2 * a * (|s.im| + 3)) * (2 * a * (|s.im| + 3)) :=
            mul_le_mul hz' hz1 (norm_nonneg _) (by positivity)
        _ = (2 * a) ^ 2 * (|s.im| + 3) ^ 2 := by ring
  rw [Gammaℝ_def, Gammaℝ_def, mul_inv, show
    ((Real.pi : ℂ) ^ (-((k : ℂ) * (1 - s + Complex.I * (vw : ℂ)) + (d : ℂ)) / 2) *
      Complex.Gamma w) *
      (((Real.pi : ℂ) ^ (-((k : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)) / 2))⁻¹ *
        (Complex.Gamma z)⁻¹) =
    ((Real.pi : ℂ) ^ (-((k : ℂ) * (1 - s + Complex.I * (vw : ℂ)) + (d : ℂ)) / 2) *
      ((Real.pi : ℂ) ^ (-((k : ℂ) * (s - Complex.I * (vw : ℂ)) + (d : ℂ)) / 2))⁻¹) *
      (Complex.Gamma w * (Complex.Gamma z)⁻¹) by ring,
    norm_mul, hpi_factor, norm_mul, hGamma_norm, ← norm_mul]
  calc Real.pi ^ (-(k : ℝ)) * ‖Complex.Gamma (z + (k : ℂ)) * (Complex.Gamma z)⁻¹‖
      ≤ Real.pi ^ (-(k : ℝ) / 2) * ((2 * a) ^ k * (|s.im| + 3) ^ k) :=
        mul_le_mul hpi_le hGamma_ratio (norm_nonneg _) (by positivity)
    _ = C * (|s.im| + 3) ^ k := by dsimp only [C]; ring

/-- **Algebraic Gamma-ratio bound on `Re s = -1/2`** (without Stirling): the ratio
`heckeGammaFactor p (-m) (-v) (1 - s) / heckeGammaFactor p m v s` grows at most like
`(|s.im| + 3) ^ [K : ℚ]`. -/
theorem norm_heckeGammaFactor_dual_mul_inv_le_of_re_eq_neg_half
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) :
    ∃ C > (0 : ℝ), ∀ s : ℂ, s.re = -(1 / 2 : ℝ) →
      ‖heckeGammaFactor p (-m) (-v) (1 - s) * (heckeGammaFactor p m v s)⁻¹‖ ≤
        C * (|s.im| + 3) ^ Module.finrank ℚ K := by
  have hplace (w : InfinitePlace K) :
      ∃ Cw > (0 : ℝ), ∀ s : ℂ, s.re = -(1 / 2 : ℝ) →
        ‖Gammaℝ ((mult w : ℂ) * (1 - s + Complex.I * (v w : ℂ)) +
            (harmonicPlaceDeg p m w : ℂ)) *
          (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
            (harmonicPlaceDeg p m w : ℂ)))⁻¹‖ ≤
          Cw * (|s.im| + 3) ^ mult w := by
    have hmult : mult w = 1 ∨ mult w = 2 := by
      rcases InfinitePlace.isReal_or_isComplex w with hw | hw
      · exact Or.inl (by simp [mult, hw])
      · exact Or.inr (by simp [mult, InfinitePlace.not_isReal_iff_isComplex.mpr hw])
    exact norm_Gammaℝ_dual_mul_inv_le_of_re_eq_neg_half (mult w) hmult
      (harmonicPlaceDeg p m w) (v w)
  choose Cw hCw_pos hCw_le using hplace
  refine ⟨∏ w : InfinitePlace K, Cw w, Finset.prod_pos fun w _ ↦ hCw_pos w, fun s hs ↦ ?_⟩
  rw [heckeGammaFactor_def, heckeGammaFactor_def, ← Finset.prod_inv_distrib,
    ← Finset.prod_mul_distrib, norm_prod]
  have hsum_mult : ∑ w : InfinitePlace K, mult w = Module.finrank ℚ K := by
    exact_mod_cast sum_mult_eq_finrank (K := K)
  calc ∏ w : InfinitePlace K,
        ‖Gammaℝ ((mult w : ℂ) * (1 - s - Complex.I * ((-v) w : ℂ)) +
            (harmonicPlaceDeg p (-m) w : ℂ)) *
          (Gammaℝ ((mult w : ℂ) * (s - Complex.I * (v w : ℂ)) +
            (harmonicPlaceDeg p m w : ℂ)))⁻¹‖
      ≤ ∏ w : InfinitePlace K, (Cw w * (|s.im| + 3) ^ mult w) := by
        refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun w _ ↦ ?_
        rw [harmonicPlaceDeg_neg, Pi.neg_apply, Complex.ofReal_neg, mul_neg, sub_neg_eq_add]
        exact hCw_le w s hs
    _ = (∏ w : InfinitePlace K, Cw w) * (|s.im| + 3) ^ Module.finrank ℚ K := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hsum_mult]

/-! ### Step B: Dual lattice pullback and unfolding on `Re (1 - s) = 3/2` -/

private theorem absNorm_pos_nz (J : (Ideal (𝓞 K))⁰) : 0 < Ideal.absNorm (J : Ideal (𝓞 K)) :=
  Nat.pos_of_ne_zero ((Ideal.absNorm_eq_zero_iff (I := (J : Ideal (𝓞 K)))).not.mpr
    (nonZeroDivisors.coe_ne_zero J))

private theorem archChar_mul_dual
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {x : mixedSpace K} (hx : mixedEmbedding.norm x ≠ 0) :
    archChar p m v x * archChar p (-m) (-v) x = 1 := by
  have hpos (w : InfinitePlace K) : 0 < normAtPlace w x :=
    (normAtPlace_nonneg w x).lt_of_ne' (mixedEmbedding.norm_ne_zero_iff.mp hx w)
  have hpoly : harmonicPoly p m x * harmonicPoly p (-m) x =
      ∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^ (2 * harmonicPlaceDeg p m w) := by
    rw [harmonicPoly_def, harmonicPoly_def, InfinitePlace.prod_eq_prod_mul_prod]
    have hreal :
        (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
        (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) =
        ∏ w : {w : InfinitePlace K // w.IsReal},
          (normAtPlace w.1 x : ℂ) ^ (2 * harmonicPlaceDeg p m w.1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [harmonicPlaceDeg_isReal, normAtPlace_apply_of_isReal w.2, Real.norm_eq_abs]
      cases p w
      · simp
      · simp only [↓reduceIte, mul_one, ← sq, ← Complex.ofReal_pow, sq_abs]
    have hcomp :
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          if 0 ≤ m w then (x.2 w) ^ (m w).natAbs else (conj (x.2 w)) ^ (m w).natAbs) *
        (∏ w : {w : InfinitePlace K // w.IsComplex},
          if 0 ≤ (-m) w then (x.2 w) ^ ((-m) w).natAbs
          else (conj (x.2 w)) ^ ((-m) w).natAbs) =
        ∏ w : {w : InfinitePlace K // w.IsComplex},
          (normAtPlace w.1 x : ℂ) ^ (2 * harmonicPlaceDeg p m w.1) := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun w _ ↦ ?_
      rw [harmonicPlaceDeg_isComplex, normAtPlace_apply_of_isComplex w.2, Pi.neg_apply,
        Int.natAbs_neg]
      have hmul_c : x.2 w * conj (x.2 w) = (‖x.2 w‖ : ℂ) ^ 2 := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      rcases lt_trichotomy (m w) 0 with hlt | heq | hgt
      · have h1 : ¬ (0 ≤ m w) := not_le.mpr hlt
        have h2 : 0 ≤ -m w := by omega
        rw [ite_eq_right h1, ite_eq_left h2, ← mul_pow, mul_comm (conj _), hmul_c, ← pow_mul]
      · simp [heq]
      · have h1 : 0 ≤ m w := hgt.le
        have h2 : ¬ (0 ≤ -m w) := by omega
        rw [ite_eq_left h1, ite_eq_right h2, ← mul_pow, hmul_c, ← pow_mul]
    calc ((∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
          (∏ w : {w : InfinitePlace K // w.IsComplex},
            if 0 ≤ m w then (x.2 w) ^ (m w).natAbs else (conj (x.2 w)) ^ (m w).natAbs)) *
         ((∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
          (∏ w : {w : InfinitePlace K // w.IsComplex},
            if 0 ≤ (-m) w then (x.2 w) ^ ((-m) w).natAbs
            else (conj (x.2 w)) ^ ((-m) w).natAbs))
        = ((∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1) *
           (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (x.1 w : ℂ) else 1)) *
          ((∏ w : {w : InfinitePlace K // w.IsComplex},
            if 0 ≤ m w then (x.2 w) ^ (m w).natAbs else (conj (x.2 w)) ^ (m w).natAbs) *
           (∏ w : {w : InfinitePlace K // w.IsComplex},
            if 0 ≤ (-m) w then (x.2 w) ^ ((-m) w).natAbs
            else (conj (x.2 w)) ^ ((-m) w).natAbs)) := by ring
      _ = _ := by rw [hreal, hcomp]
  rw [archChar_def, archChar_def, show
    (harmonicPoly p m x * ∏ w : InfinitePlace K,
      (normAtPlace w x : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) +
        Complex.I * (mult w : ℂ) * (v w : ℂ))) *
    (harmonicPoly p (-m) x * ∏ w : InfinitePlace K,
      (normAtPlace w x : ℂ) ^ (-(harmonicPlaceDeg p (-m) w : ℂ) +
        Complex.I * (mult w : ℂ) * ((-v) w : ℂ))) =
    (harmonicPoly p m x * harmonicPoly p (-m) x) *
    ((∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^ (-(harmonicPlaceDeg p m w : ℂ) +
        Complex.I * (mult w : ℂ) * (v w : ℂ))) *
     (∏ w : InfinitePlace K, (normAtPlace w x : ℂ) ^ (-(harmonicPlaceDeg p (-m) w : ℂ) +
        Complex.I * (mult w : ℂ) * ((-v) w : ℂ)))) by ring,
    hpoly, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  refine Finset.prod_eq_one fun w _ ↦ ?_
  have hw0 : (normAtPlace w x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hpos w).ne'
  rw [harmonicPlaceDeg_neg, Pi.neg_apply, Complex.ofReal_neg, ← Complex.cpow_add _ _ hw0,
    ← Complex.cpow_natCast, ← Complex.cpow_add _ _ hw0]
  have hexp : ((2 * harmonicPlaceDeg p m w : ℕ) : ℂ) +
      ((-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * (v w : ℂ)) +
        (-(harmonicPlaceDeg p m w : ℂ) + Complex.I * (mult w : ℂ) * -(v w : ℂ))) = 0 := by
    push_cast; ring
  rw [hexp, Complex.cpow_zero]

private theorem harmonicPoly_smul_traceToEuclidean
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (r : ℝ) (z : mixedSpace K) :
    harmonicPoly p m (r • traceToEuclidean K z) =
      ((r : ℂ) ^ harmonicDeg p m *
        ∏ w : InfinitePlace K, (mult w : ℂ) ^ harmonicPlaceDeg p m w) *
        harmonicPoly p (-m) z := by
  have hdeg_split := harmonicDeg_eq_sum_add_sum p m
  rw [harmonicPoly_def, harmonicPoly_def, hdeg_split, pow_add, InfinitePlace.prod_eq_prod_mul_prod]
  have hreal :
      (∏ w : {w : InfinitePlace K // w.IsReal},
        if p w then ((r • traceToEuclidean K z).1 w : ℂ) else 1) =
      (r : ℂ) ^ (∑ w : {w : InfinitePlace K // w.IsReal}, if p w then 1 else 0) *
      (∏ w : {w : InfinitePlace K // w.IsReal}, (mult w.1 : ℂ) ^ harmonicPlaceDeg p m w.1) *
      (∏ w : {w : InfinitePlace K // w.IsReal}, if p w then (z.1 w : ℂ) else 1) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Prod.smul_fst, Pi.smul_apply, smul_eq_mul, traceToEuclidean_apply_isReal,
      harmonicPlaceDeg_isReal, mult_isReal]
    cases p w <;> simp
  have hcomp :
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        if 0 ≤ m w then ((r • traceToEuclidean K z).2 w) ^ (m w).natAbs
        else (conj ((r • traceToEuclidean K z).2 w)) ^ (m w).natAbs) =
      (r : ℂ) ^ (∑ w : {w : InfinitePlace K // w.IsComplex}, (m w).natAbs) *
      (∏ w : {w : InfinitePlace K // w.IsComplex}, (mult w.1 : ℂ) ^ harmonicPlaceDeg p m w.1) *
      (∏ w : {w : InfinitePlace K // w.IsComplex},
        if 0 ≤ (-m) w then (z.2 w) ^ ((-m) w).natAbs
        else (conj (z.2 w)) ^ ((-m) w).natAbs) := by
    rw [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [Prod.smul_snd, Pi.smul_apply, Complex.real_smul, traceToEuclidean_apply_isComplex,
      harmonicPlaceDeg_isComplex, mult_isComplex, Pi.neg_apply, Int.natAbs_neg]
    rcases lt_trichotomy (m w) 0 with hlt | heq | hgt
    · have h1 : ¬ (0 ≤ m w) := not_le.mpr hlt
      have h2 : 0 ≤ -m w := by omega
      rw [ite_eq_right h1, ite_eq_left h2, map_mul, map_mul, Complex.conj_ofReal,
        map_ofNat, Complex.conj_conj, mul_pow, mul_pow, mul_assoc]
      push_cast; ring
    · simp [heq]
    · have h1 : 0 ≤ m w := hgt.le
      have h2 : ¬ (0 ≤ -m w) := by omega
      rw [ite_eq_left h1, ite_eq_right h2, mul_pow, mul_pow, mul_assoc]
      push_cast; ring
  rw [hreal, hcomp]
  ring

private theorem archGaussian_smul_traceToEuclidean
    (r : ℝ) (y : realSpace K) (z : mixedSpace K) :
    archGaussian y (r • traceToEuclidean K z) =
      archGaussian ((fun w : InfinitePlace K ↦ (r * (mult w : ℝ)) ^ 2) * y) z := by
  rw [archGaussian_apply, archGaussian_apply]
  congr 3
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  have hnorm : normAtPlace w (r • traceToEuclidean K z) ^ 2 =
      (r * (mult w : ℝ)) ^ 2 * normAtPlace w z ^ 2 := by
    have hsm : normAtPlace w (r • traceToEuclidean K z) =
        |r| * normAtPlace w (traceToEuclidean K z) := by
      rcases InfinitePlace.isReal_or_isComplex w with hw | hw
      · rw [normAtPlace_apply_of_isReal hw, normAtPlace_apply_of_isReal hw,
          Prod.smul_fst, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul]
      · rw [normAtPlace_apply_of_isComplex hw, normAtPlace_apply_of_isComplex hw,
          Prod.smul_snd, Pi.smul_apply, _root_.norm_smul, Real.norm_eq_abs]
    rw [hsm, normAtPlace_traceToEuclidean, mul_pow, mul_pow, sq_abs]
    ring
  rw [hnorm, Pi.mul_apply]
  ring

private theorem exists_dual_ideal_factor (I : (Ideal (𝓞 K))⁰) :
    ∃ (N₀ : ℕ) (J' : (Ideal (𝓞 K))⁰), 0 < N₀ ∧
      FractionalIdeal.dual ℤ ℚ (FractionalIdeal.mk0 K I : FractionalIdeal (𝓞 K)⁰ K) =
        FractionalIdeal.spanSingleton (𝓞 K)⁰ ((N₀ : K)⁻¹) *
          (FractionalIdeal.mk0 K J' : FractionalIdeal (𝓞 K)⁰ K) := by
  have hdiff_ne : differentIdeal ℤ (𝓞 K) ≠ ⊥ := differentIdeal_ne_bot
  let 𝔡 : (Ideal (𝓞 K))⁰ := ⟨differentIdeal ℤ (𝓞 K), mem_nonZeroDivisors_of_ne_zero hdiff_ne⟩
  let 𝔅 : (Ideal (𝓞 K))⁰ := I * 𝔡
  let N₀ : ℕ := Ideal.absNorm (𝔅 : Ideal (𝓞 K))
  have hN₀_pos : 0 < N₀ := absNorm_pos_nz 𝔅
  have hN₀_mem : (N₀ : 𝓞 K) ∈ (𝔅 : Ideal (𝓞 K)) := Ideal.absNorm_mem (𝔅 : Ideal (𝓞 K))
  have hdvd : (𝔅 : Ideal (𝓞 K)) ∣ Ideal.span ({(N₀ : 𝓞 K)} : Set (𝓞 K)) :=
    Ideal.dvd_iff_le.mpr ((Ideal.span_singleton_le_iff_mem _).mpr hN₀_mem)
  obtain ⟨J'₀, hJ'₀⟩ := hdvd
  have hN₀_O : (N₀ : 𝓞 K) ≠ 0 := Nat.cast_ne_zero.mpr hN₀_pos.ne'
  have hJ'₀_ne : J'₀ ≠ ⊥ := by
    intro hb
    rw [hb, Ideal.mul_bot] at hJ'₀
    exact hN₀_O (Ideal.span_singleton_eq_bot.mp hJ'₀)
  let J' : (Ideal (𝓞 K))⁰ := ⟨J'₀, mem_nonZeroDivisors_of_ne_zero hJ'₀_ne⟩
  refine ⟨N₀, J', hN₀_pos, ?_⟩
  have hN₀K : (N₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr hN₀_pos.ne'
  have hspan_eq :
      (FractionalIdeal.spanSingleton (𝓞 K)⁰ (N₀ : K) : FractionalIdeal (𝓞 K)⁰ K) =
        (FractionalIdeal.mk0 K 𝔅 : FractionalIdeal (𝓞 K)⁰ K) *
          (FractionalIdeal.mk0 K J' : FractionalIdeal (𝓞 K)⁰ K) := by
    change FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (N₀ : 𝓞 K)) =
      FractionalIdeal.coeIdeal (𝔅 : Ideal (𝓞 K)) * FractionalIdeal.coeIdeal J'₀
    rw [← FractionalIdeal.coeIdeal_span_singleton, hJ'₀, FractionalIdeal.coeIdeal_mul]
  have hdual_eq :
      FractionalIdeal.dual ℤ ℚ (FractionalIdeal.mk0 K I : FractionalIdeal (𝓞 K)⁰ K) =
        (FractionalIdeal.mk0 K 𝔅 : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
    rw [FractionalIdeal.dual_eq_mul_inv ℤ ℚ (FractionalIdeal.mk0 K I : FractionalIdeal (𝓞 K)⁰ K)]
    have hdiff_coe : (FractionalIdeal.coeIdeal (differentIdeal ℤ (𝓞 K)) :
        FractionalIdeal (𝓞 K)⁰ K) =
        (FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ :=
      coeIdeal_differentIdeal ℤ ℚ K (𝓞 K)
    have hdual1 : FractionalIdeal.dual ℤ ℚ (1 : FractionalIdeal (𝓞 K)⁰ K) =
        (FractionalIdeal.coeIdeal (differentIdeal ℤ (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)⁻¹ := by
      rw [hdiff_coe, inv_inv]
    have h𝔅_coe : (FractionalIdeal.mk0 K 𝔅 : FractionalIdeal (𝓞 K)⁰ K) =
        (FractionalIdeal.mk0 K I : FractionalIdeal (𝓞 K)⁰ K) *
          (FractionalIdeal.coeIdeal (differentIdeal ℤ (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K) := by
      change FractionalIdeal.coeIdeal ((I : Ideal (𝓞 K)) * differentIdeal ℤ (𝓞 K)) =
        FractionalIdeal.coeIdeal (I : Ideal (𝓞 K)) *
          FractionalIdeal.coeIdeal (differentIdeal ℤ (𝓞 K))
      rw [FractionalIdeal.coeIdeal_mul]
    rw [hdual1, h𝔅_coe, mul_inv, mul_comm]
  have h𝔅_ne : (FractionalIdeal.mk0 K 𝔅 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := Units.ne_zero _
  have hspan_inv : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((N₀ : K)⁻¹) *
      FractionalIdeal.spanSingleton (𝓞 K)⁰ (N₀ : K) = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hN₀K, map_one]
  rw [hdual_eq]
  apply mul_right_cancel₀ h𝔅_ne
  rw [inv_mul_cancel₀ h𝔅_ne, mul_assoc,
    mul_comm (FractionalIdeal.mk0 K J' : FractionalIdeal (𝓞 K)⁰ K), ← hspan_eq, hspan_inv]

/-- Coset dual Fourier weight on `M ⧸ L` used to construct the Mellin functional-equation pair. -/
def secCosetDualWeight (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) : ℂ :=
  ∑ q : M ⧸ L.comap M.subtype,
    c q.out * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
      (mixedInner K (q.out : mixedSpace K) ξ : ℂ))

/-- Definitional equation for `secCosetDualWeight`. -/
theorem secCosetDualWeight_def (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) :
    secCosetDualWeight L M c ξ =
      ∑ q : M ⧸ L.comap M.subtype,
        c q.out * Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) ξ : ℂ)) := (rfl)

private theorem norm_secCosetDualWeight_le (L M : Submodule ℤ (mixedSpace K))
    [Fintype (M ⧸ L.comap M.subtype)] (c : M → ℂ) (ξ : mixedSpace K) :
    ‖secCosetDualWeight L M c ξ‖ ≤ ∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖ := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun q _ ↦ ?_)
  rw [norm_mul, Complex.norm_exp,
    show (2 * (Real.pi : ℂ) * Complex.I *
      (mixedInner K (q.out : mixedSpace K) ξ : ℂ)).re = 0 by simp [Complex.mul_re],
    Real.exp_zero, mul_one]

omit [NumberField K] in
private theorem secWeighted_bdd {L M : Submodule ℤ (mixedSpace K)}
    (hLM : L ≤ M) [Finite (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    ∃ B ≥ 0, ∀ x : M, ‖c x‖ ≤ B := by
  let _ : Fintype (M ⧸ L.comap M.subtype) := Fintype.ofFinite _
  refine ⟨∑ q : M ⧸ L.comap M.subtype, ‖c q.out‖,
    Finset.sum_nonneg fun _ _ ↦ norm_nonneg _, fun x ↦ ?_⟩
  set q : M ⧸ L.comap M.subtype := Submodule.Quotient.mk x
  have hdiff : x - q.out ∈ L.comap M.subtype := by
    rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out q).symm
  have heq : c x = c q.out := by
    have hx : x = q.out + ⟨(x - q.out : M).1, hLM hdiff⟩ := Subtype.ext (by simp)
    conv_lhs => rw [hx]; exact hc_per q.out ⟨(x - q.out : M).1, hdiff⟩
  rw [heq]
  exact Finset.single_le_sum (fun i _ ↦ norm_nonneg (c i.out)) (Finset.mem_univ q)

private theorem secWeightedLatticeTheta_inv
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x)
    {y : realSpace K} (hy : ∀ w, 0 < y w) :
    weightedLatticeTheta p m v M c y =
      (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
        ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
          weightedLatticeTheta p m (-v) (mixedDual K L)
            (fun ξ ↦ secCosetDualWeight L M c (ξ : mixedSpace K)) y⁻¹) := by
  let Q := M ⧸ L.comap M.subtype
  obtain ⟨B, -, hB⟩ := secWeighted_bdd hLM hc_per
  let e : Q × L ≃ M :=
    { toFun := fun z ↦ z.1.out + ⟨z.2.1, hLM z.2.2⟩
      invFun := fun x ↦
        (Submodule.Quotient.mk x,
          ⟨(x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out : M).1, by
            have hmem : x - (Submodule.Quotient.mk (p := L.comap M.subtype) x).out ∈
                L.comap M.subtype := by
              rw [← Submodule.Quotient.eq]; exact (Submodule.Quotient.mk_out _).symm
            exact hmem⟩)
      left_inv := fun ⟨q, ℓ⟩ ↦ by
        have hmk : Submodule.Quotient.mk (p := L.comap M.subtype) (q.out + ⟨ℓ.1, hLM ℓ.2⟩) = q := by
          have hℓ0 : Submodule.Quotient.mk (p := L.comap M.subtype) ⟨ℓ.1, hLM ℓ.2⟩ = 0 :=
            (Submodule.Quotient.mk_eq_zero _).mpr ℓ.2
          rw [Submodule.Quotient.mk_add, Submodule.Quotient.mk_out, hℓ0, add_zero]
        exact Prod.ext hmk (Subtype.ext (by simp [hmk]))
      right_inv := fun x ↦ Subtype.ext (by simp) }
  have hsum_M : Summable fun x : M ↦ c x * archGaussianHarmonic p m y (x : mixedSpace K) := by
    have hW : archWeight p m v y ≠ 0 := by
      rw [archWeight_def, Finset.prod_ne_zero_iff]
      intro w _
      exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (hy w).ne'))
    exact ((summable_weighted_archGaussianHarmonic p m v M hB hy).mul_left
      (archWeight p m v y)⁻¹).congr fun x ↦ by field_simp [hW]
  have hsum_QL : Summable fun z : Q × L ↦
      c (e z) * archGaussianHarmonic p m y ((e z : M) : mixedSpace K) :=
    (e.summable_iff).mpr hsum_M
  have htsum_split :
      (∑' x : M, c x * archGaussianHarmonic p m y (x : mixedSpace K)) =
        ∑ q : Q, c q.out *
          ∑' ℓ : L, archGaussianHarmonic p m y ((q.out : mixedSpace K) + (ℓ : mixedSpace K)) := by
    rw [← e.tsum_eq, Summable.tsum_prod' hsum_QL (fun q ↦ hsum_QL.comp_injective
      (fun _ _ h ↦ by simpa using h)), tsum_fintype]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    rw [← tsum_mul_left]
    exact tsum_congr fun ℓ ↦ by simp only [e, Equiv.coe_fn_mk, hc_per, Submodule.coe_add]
  have hy' : ∀ w, 0 < y⁻¹ w := fun w ↦ inv_pos.mpr (hy w)
  have hpois (a : mixedSpace K) :
      (∑' ℓ : L, archGaussianHarmonic p m y (a + (ℓ : mixedSpace K))) =
        (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
          (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
          (archNorm y : ℂ) ^ (-(1 / 2 : ℂ)) *
          ∑' ξ : mixedDual K L,
            Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (mixedInner K a (ξ : mixedSpace K) : ℂ)) *
              archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    have h1 := tsum_eq_tsum_mixedDual_mixedFourier K L (archGaussianHarmonicSchwartz p m y hy) a
    simp only [archGaussianHarmonicSchwartz_apply] at h1
    rw [h1]
    have hf_eq : ⇑(archGaussianHarmonicSchwartz p m y hy) = archGaussianHarmonic p m y :=
      funext fun x ↦ archGaussianHarmonicSchwartz_apply p m y hy x
    rw [hf_eq, show (fun ξ : mixedDual K L ↦
        mixedFourier K (archGaussianHarmonic p m y) (ξ : mixedSpace K) *
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (mixedInner K a (ξ : mixedSpace K) : ℂ))) =
        fun ξ : mixedDual K L ↦
          ((-Complex.I) ^ harmonicDeg p m *
            (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
            (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))) *
            (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
              (mixedInner K a (ξ : mixedSpace K) : ℂ)) *
              archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) from funext fun ξ ↦ by
        rw [mixedFourier_archGaussianHarmonic p m y hy]; ring,
      tsum_mul_left]
    ring
  have hsum_dual (q : Q) :
      Summable fun ξ : mixedDual K L ↦
        c q.out * (Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
          archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) := by
    refine Summable.of_norm_bounded
      ((summable_archGaussianHarmonic p m (mixedDual K L) hy').norm.mul_left ‖c q.out‖) fun ξ ↦ ?_
    rw [norm_mul, norm_mul, Complex.norm_exp,
      show (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)).re = 0 by
        simp [Complex.mul_re], Real.exp_zero, one_mul]
  rw [weightedLatticeTheta_def, weightedLatticeTheta_def, htsum_split]
  simp_rw [hpois]
  set C₀ : ℂ := (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
    (∏ w : InfinitePlace K, ((y w : ℂ) ^ harmonicPlaceDeg p m w)⁻¹) *
    (archNorm y : ℂ) ^ (-(1 / 2 : ℂ))
  have hswap : (∑ q : Q, c q.out * ∑' ξ : mixedDual K L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K)) =
      ∑' ξ : mixedDual K L, secCosetDualWeight L M c (ξ : mixedSpace K) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    simp_rw [← tsum_mul_left]
    rw [← Summable.tsum_finsetSum (fun q _ ↦ hsum_dual q)]
    refine tsum_congr fun ξ ↦ ?_
    rw [secCosetDualWeight_def, Finset.sum_mul]
    exact Finset.sum_congr rfl fun q _ ↦ by ring
  have hpull : (∑ q : Q, c q.out * (C₀ * ∑' ξ : mixedDual K L,
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (mixedInner K (q.out : mixedSpace K) (ξ : mixedSpace K) : ℂ)) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K))) =
      C₀ * ∑' ξ : mixedDual K L, secCosetDualWeight L M c (ξ : mixedSpace K) *
        archGaussianHarmonic p m y⁻¹ (ξ : mixedSpace K) := by
    rw [← hswap, Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ by ring
  rw [hpull, ← archWeight_mul_inv_pow p m v hy]
  dsimp only [C₀]; ring

/-- Weighted Mellin `WeakFEPair` attached to a periodic lattice weight on `M` with sublattice `L`.
-/
def secWeightedFEPair
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    WeakFEPair ℂ :=
  have hc_bdd : ∃ B ≥ 0, ∀ x : M, ‖c x‖ ≤ B := secWeighted_bdd hLM hc_per
  have hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv, neg_zero]
  have hDinv := hD.inv
  { f := weightedMellinKernel p m v D M c
    g := fun u ↦ (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
      weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
        (fun ξ ↦ secCosetDualWeight L M c (ξ : mixedSpace K)) u
    f₀ := weightedMellinConst p m v D M c
    g₀ := weightedDualMellinConst p m v D L M c
    k := 1 / 2
    hk := by norm_num
    ε := 1
    hε := one_ne_zero
    hf_int := (continuousOn_weightedMellinKernel p m v hD.measurableSet hD.isBounded M
      hc_bdd.choose_spec.1 hc_bdd.choose_spec.2).locallyIntegrableOn measurableSet_Ioi
    hg_int := (continuousOn_const.mul (continuousOn_weightedMellinKernel p m (-v)
      hDinv.measurableSet hDinv.isBounded (mixedDual K L)
      (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
      (fun ξ ↦ norm_secCosetDualWeight_le L M c ξ.1))).locallyIntegrableOn measurableSet_Ioi
    hf_top := fun r ↦ isBigO_weightedMellinKernel_sub_const p m v hv hD.measurableSet
      hD.isBounded hD.subset M hc_bdd.choose_spec.1 hc_bdd.choose_spec.2 r
    hg_top := fun r ↦ by
      have hg₀_eq : weightedDualMellinConst p m v D L M c =
          (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
            weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ secCosetDualWeight L M c (ξ : mixedSpace K)) := by
        rw [weightedDualMellinConst_def, weightedMellinConst_def]
        by_cases hdeg : harmonicDeg p m = 0
        · have hinner0 (x : mixedSpace K) : mixedInner K x 0 = 0 := by
            rw [← mixedInnerBilin_apply, map_zero]
          simp only [hdeg, ↓reduceIte, pow_zero, mul_one, secCosetDualWeight,
            ZeroMemClass.coe_zero, hinner0, Complex.ofReal_zero, mul_zero, Complex.exp_zero]
          ring
        · simp [hdeg]
      have hfun : (fun u ↦ (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
            weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ secCosetDualWeight L M c (ξ : mixedSpace K)) u -
            weightedDualMellinConst p m v D L M c) =
          fun u ↦ ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m) *
            (weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ secCosetDualWeight L M c (ξ : mixedSpace K)) u -
            weightedMellinConst p m (-v) D⁻¹ (mixedDual K L)
              (fun ξ ↦ secCosetDualWeight L M c (ξ : mixedSpace K))) :=
        funext fun u ↦ by rw [hg₀_eq, ← mul_sub]
      rw [hfun]
      exact (isBigO_weightedMellinKernel_sub_const p m (-v) hnegv hDinv.measurableSet
        hDinv.isBounded hDinv.subset (mixedDual K L)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
        (fun ξ ↦ norm_secCosetDualWeight_le L M c ξ.1) r).const_mul_left _
    h_feq := fun u hu ↦ by
      rw [one_mul, smul_eq_mul, ← one_div]
      have hpre : surfaceInv K ⁻¹' (Subtype.val ⁻¹' D⁻¹) = Subtype.val ⁻¹' D := by
        ext x; simp
      have hpt (x : normOneSurface K) :
          weightedLatticeTheta p m v M c (surfaceScale (x : realSpace K) (1 / u)) =
            ((u ^ (1 / 2 : ℝ) : ℝ) : ℂ) *
              ((ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
                weightedLatticeTheta p m (-v) (mixedDual K L)
                  (fun ξ ↦ secCosetDualWeight L M c (ξ : mixedSpace K))
                  (surfaceScale (surfaceInv K x : realSpace K) u)) := by
        have hpos := surfaceScale_pos (mem_normOneSurface.mp x.2).1 (one_div_pos.mpr hu)
        rw [secWeightedLatticeTheta_inv p m v hLM hc_per hpos,
          archNorm_surfaceScale_of_mem_normOneSurface x.2 (one_div_pos.mpr hu).le,
          surfaceScale_inv _ (one_div_pos.mpr hu).le, one_div, inv_inv, surfaceInv_apply,
          Complex.ofReal_inv, Complex.inv_cpow_ofReal_nonneg hu.le, ← Complex.cpow_neg,
          neg_neg, Complex.ofReal_cpow hu.le]
        norm_num
      rw [weightedMellinKernel_def, weightedMellinKernel_def,
        integral_congr_ae (Filter.Eventually.of_forall hpt), integral_const_mul,
        integral_const_mul, ← hpre,
        measurePreserving_surfaceInv.setIntegral_preimage_emb (surfaceInv K).measurableEmbedding
          (fun x : normOneSurface K ↦ weightedLatticeTheta p m (-v) (mixedDual K L)
            (fun ξ ↦ secCosetDualWeight L M c (ξ : mixedSpace K)) (surfaceScale x.1 u))]
      ring }

/-- The `f`-component of `secWeightedFEPair` equals `weightedMellinKernel`. -/
@[simp]
theorem secWeightedFEPair_f
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    (secWeightedFEPair p m v hv hD hLM hc_per).f = weightedMellinKernel p m v D M c := by rfl

/-- The `f₀`-component of `secWeightedFEPair` equals `weightedMellinConst`. -/
@[simp]
theorem secWeightedFEPair_f₀
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    (secWeightedFEPair p m v hv hD hLM hc_per).f₀ = weightedMellinConst p m v D M c := by rfl

/-- The `k`-parameter of `secWeightedFEPair` equals `1 / 2`. -/
@[simp]
theorem secWeightedFEPair_k
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    (secWeightedFEPair p m v hv hD hLM hc_per).k = 1 / 2 := by rfl

/-- The `ε`-parameter of `secWeightedFEPair` equals `1`. -/
@[simp]
theorem secWeightedFEPair_ε
    (p : {w : InfinitePlace K // w.IsReal} → Bool)
    (m : {w : InfinitePlace K // w.IsComplex} → ℤ)
    (v : InfinitePlace K → ℝ) (hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    {L M : Submodule ℤ (mixedSpace K)}
    [DiscreteTopology L] [IsZLattice ℝ L] [DiscreteTopology M]
    (hLM : L ≤ M) [Fintype (M ⧸ L.comap M.subtype)]
    {c : M → ℂ} (hc_per : ∀ (x : M) (ℓ : L), c (x + ⟨ℓ.1, hLM ℓ.2⟩) = c x) :
    (secWeightedFEPair p m v hv hD hLM hc_per).ε = 1 := by rfl

/-- Pointwise bound on the dual Mellin transform of `secWeightedFEPair` on `Re s = -1/2`. -/
theorem norm_dual_mellin_le_of_re_eq_neg_half
    {χ : HeckeCharacter K} (hχ : χ.shift = 0) (havg : heckeAvgImShift χ = 0)
    {D : Set (realSpace K)} (hD : IsUnitFundamentalDomain K D)
    (J : (Ideal (𝓞 K))⁰)
    [Fintype (idealLattice K (FractionalIdeal.mk0 K J) ⧸
      (idealLattice K (FractionalIdeal.mk0 K (J * ⟨χ.finiteConductor,
        mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩))).comap
        (idealLattice K (FractionalIdeal.mk0 K J)).subtype)] :
    ∃ C > (0 : ℝ), ∀ s : ℂ, s.re = -(1 / 2 : ℝ) →
      ‖(secWeightedFEPair (heckeRealParity χ) (heckeComplexFreq χ) (heckeImagExp χ)
          (sum_mult_heckeImagExp_eq_zero χ) hD (idealLattice_mul_le J _)
          (finiteCondLatticeWeight_add_mem χ J)).Λ (s / 2)‖ ≤
        C * ‖heckeGammaFactor (heckeRealParity χ) (-heckeComplexFreq χ)
          (-heckeImagExp χ) (1 - s)‖ := by
  set p := heckeRealParity χ
  set m := heckeComplexFreq χ
  set v := heckeImagExp χ
  have hv : ∑ w : InfinitePlace K, (mult w : ℝ) * v w = 0 := sum_mult_heckeImagExp_eq_zero χ
  have hnegv : ∑ w : InfinitePlace K, (mult w : ℝ) * (-v) w = 0 := by
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, hv, neg_zero]
  set 𝔣0 : (Ideal (𝓞 K))⁰ := ⟨χ.finiteConductor,
    mem_nonZeroDivisors_of_ne_zero χ.finiteConductor_ne_bot⟩
  let M : Submodule ℤ (mixedSpace K) := idealLattice K (FractionalIdeal.mk0 K J)
  let L : Submodule ℤ (mixedSpace K) := idealLattice K (FractionalIdeal.mk0 K (J * 𝔣0))
  set P : WeakFEPair ℂ :=
    secWeightedFEPair p m v hv hD (idealLattice_mul_le J 𝔣0) (finiteCondLatticeWeight_add_mem χ J)
  obtain ⟨N₀, J', hN₀_pos, hdual_fac⟩ := exists_dual_ideal_factor (J * 𝔣0)
  have hN₀R_pos : (0 : ℝ) < (N₀ : ℝ) := Nat.cast_pos.mpr hN₀_pos
  have hN₀K_ne : (N₀ : K) ≠ 0 := Nat.cast_ne_zero.mpr hN₀_pos.ne'
  set r : ℝ := (N₀ : ℝ)⁻¹
  have hr_pos : 0 < r := inv_pos.mpr hN₀R_pos
  let Ψ : mixedSpace K ≃L[ℝ] mixedSpace K :=
    (traceToEuclidean K).trans
      (ContinuousLinearEquiv.smulLeft (Units.mk0 r hr_pos.ne'))
  have hΨ_apply (z : mixedSpace K) : Ψ z = r • traceToEuclidean K z := by
    simp [Ψ, Units.smul_def]
  let Idual : (FractionalIdeal (𝓞 K)⁰ K)ˣ :=
    Units.mk0 (FractionalIdeal.dual ℤ ℚ (FractionalIdeal.mk0 K (J * 𝔣0) : FractionalIdeal (𝓞 K)⁰ K))
      (FractionalIdeal.dual_ne_zero ℤ ℚ (Units.ne_zero _))
  have hIdual_eq : (Idual : FractionalIdeal (𝓞 K)⁰ K) =
      FractionalIdeal.dual ℤ ℚ (FractionalIdeal.mk0 K (J * 𝔣0) : FractionalIdeal (𝓞 K)⁰ K) := rfl
  let M' : Submodule ℤ (mixedSpace K) := idealLattice K (FractionalIdeal.mk0 K J')
  have hΨ_mem_iff (z : mixedSpace K) : z ∈ M' ↔ Ψ z ∈ mixedDual K L := by
    rw [mixedDual_idealLattice hIdual_eq]
    simp only [Submodule.mem_map, LinearMap.coe_restrictScalars]
    constructor
    · intro hz
      obtain ⟨x, hx, rfl⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J')).mp hz
      refine ⟨mixedEmbedding K ((N₀ : K)⁻¹ * x), ?_, ?_⟩
      · rw [mem_idealLattice]
        refine ⟨(N₀ : K)⁻¹ * x, ?_, rfl⟩
        rw [SetLike.mem_coe, hIdual_eq, hdual_fac]
        exact FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hx
      · rw [hΨ_apply]
        have hsm : mixedEmbedding K ((N₀ : K)⁻¹ * x) = r • mixedEmbedding K x := by
          rw [map_mul]
          have hN : mixedEmbedding K (N₀ : K)⁻¹ = r • (1 : mixedSpace K) := by
            ext w
            · simp [r, Prod.smul_fst, smul_eq_mul]
            · simp [r, Prod.smul_snd, Complex.real_smul]
          rw [hN, smul_mul_assoc, one_mul]
        rw [hsm, map_smul]; rfl
    · rintro ⟨w, hw, hwz⟩
      obtain ⟨x, hx, rfl⟩ := (mem_idealLattice K Idual).mp hw
      have hx' : (N₀ : K) * x ∈ (FractionalIdeal.mk0 K J' : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [SetLike.mem_coe, hIdual_eq, hdual_fac] at hx
        have h1 : (N₀ : K) * x ∈ FractionalIdeal.spanSingleton (𝓞 K)⁰ (N₀ : K) *
            (FractionalIdeal.spanSingleton (𝓞 K)⁰ ((N₀ : K)⁻¹) *
              (FractionalIdeal.mk0 K J' : FractionalIdeal (𝓞 K)⁰ K)) :=
          FractionalIdeal.mul_mem_mul (FractionalIdeal.mem_spanSingleton_self _ _) hx
        rwa [← mul_assoc, ← map_mul, mul_inv_cancel₀ hN₀K_ne, map_one, one_mul] at h1
      have hsm : mixedEmbedding K ((N₀ : K) * x) = (N₀ : ℝ) • mixedEmbedding K x := by
        rw [map_mul]
        have hN : mixedEmbedding K (N₀ : K) = (N₀ : ℝ) • (1 : mixedSpace K) := by
          ext v'
          · simp [Prod.smul_fst, smul_eq_mul]
          · simp [Prod.smul_snd, Complex.real_smul]
        rw [hN, smul_mul_assoc, one_mul]
      have hz_eq : z = mixedEmbedding K ((N₀ : K) * x) := by
        apply (traceToEuclidean K).injective
        rw [hsm, map_smul]
        have h2 : r • traceToEuclidean K z = traceToEuclidean K (mixedEmbedding K x) := by
          rw [← hΨ_apply]; exact hwz.symm
        have h3 := congrArg ((N₀ : ℝ) • ·) h2
        rw [smul_smul, show (N₀ : ℝ) * r = 1 from mul_inv_cancel₀ hN₀R_pos.ne', one_smul] at h3
        exact h3
      rw [hz_eq, mem_idealLattice]
      exact ⟨(N₀ : K) * x, hx', rfl⟩
  let e_dual : M' ≃ mixedDual K L :=
    { toFun := fun z ↦ ⟨Ψ z.1, (hΨ_mem_iff z.1).mp z.2⟩
      invFun := fun ξ ↦ ⟨Ψ.symm ξ.1, (hΨ_mem_iff _).mpr (by simp)⟩
      left_inv := fun z ↦ Subtype.ext (Ψ.symm_apply_apply z.1)
      right_inv := fun ξ ↦ Subtype.ext (Ψ.apply_symm_apply ξ.1) }
  let c_dual' : M' → ℂ := fun z ↦
    secCosetDualWeight L M (finiteCondLatticeWeight χ J) (Ψ z.1)
  let B_dual : ℝ := (Fintype.card (M ⧸ L.comap M.subtype) : ℝ)
  have hB_dual_nonneg : 0 ≤ B_dual := Nat.cast_nonneg _
  have hc_dual'_bdd (z : M') : ‖c_dual' z‖ ≤ B_dual := by
    refine (norm_secCosetDualWeight_le L M (finiteCondLatticeWeight χ J) (Ψ z.1)).trans ?_
    calc ∑ q : M ⧸ L.comap M.subtype, ‖finiteCondLatticeWeight χ J q.out‖
        ≤ ∑ _q : M ⧸ L.comap M.subtype, (1 : ℝ) :=
          Finset.sum_le_sum fun q _ ↦ norm_finiteCondLatticeWeight_le_one hχ J q.out
      _ = B_dual := by simp [B_dual]
  have hc_dual'_unit (u : (𝓞 K)ˣ) (z : M') :
      c_dual' (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J') z) *
          archChar p (-m) (-v) (u • (z : mixedSpace K)) =
        c_dual' z * archChar p (-m) (-v) (z : mixedSpace K) := by
    have hu_norm : mixedEmbedding.norm (mixedEmbedding K (u : K)) ≠ 0 := by
      rw [mixedEmbedding.norm_unit]; exact one_ne_zero
    have harch_u_mul : archChar p m v (mixedEmbedding K (u : K)) *
        archChar p (-m) (-v) (mixedEmbedding K (u : K)) = 1 :=
      archChar_mul_dual p m v hu_norm
    have hc_u_rel : ∀ q : M,
        finiteCondLatticeWeight χ J (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) q) =
          archChar p m v (mixedEmbedding K (u : K)) * finiteCondLatticeWeight χ J q := by
      intro q
      have h1 := finiteCondLatticeWeight_unit_compat hχ havg J u
        (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) q)
      have hcancel : u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)
          (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) q) = q := by
        apply Subtype.ext
        rw [Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
          smul_inv_smul]
      have hsmul : u • (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) q : mixedSpace K) =
          (q : mixedSpace K) := by
        rw [Units.unitSMulIdealLatticeEquiv_apply, smul_inv_smul]
      rw [hcancel, hsmul] at h1
      by_cases hq0 : q = 0
      · subst hq0
        have huq0 : u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) 0 = 0 := by
          apply Subtype.ext; simp
        rw [huq0]
        by_cases h𝔣 : χ.finiteConductor = ⊤
        · have hsupp : (finiteConductorModulus χ).support = ∅ := by
            ext w'
            simp only [mem_support_finiteConductorModulus_iff, h𝔣, Finset.notMem_empty, iff_false]
            exact fun hdvd ↦ w'.isPrime.ne_top (top_unique (Ideal.le_of_dvd hdvd))
          have huK : ((u : 𝓞 K) : K) ≠ 0 := by exact_mod_cast u.ne_zero
          set uK : Kˣ := Units.mk0 ((u : 𝓞 K) : K) huK
          have hprin : toPrincipalIdeal (𝓞 K) K uK = 1 := by
            rw [toPrincipalIdeal_eq_iff, Units.val_one]
            change FractionalIdeal.spanSingleton (𝓞 K)⁰ (algebraMap (𝓞 K) K (u : 𝓞 K)) = 1
            rw [← FractionalIdeal.coeIdeal_span_singleton, Ideal.span_singleton_eq_top.mpr u.isUnit,
              FractionalIdeal.coeIdeal_top]
          have hu_mem : toPrincipalIdeal (𝓞 K) K uK ∈ idealsPrimeTo (finiteConductorModulus χ) := by
            rw [hprin]; exact Subgroup.one_mem _
          have hu_id := idealCharacter_apply_toPrincipalIdeal_general χ uK hu_mem
          have h1u : (χ.idealCharacter ⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ : ℂ) = 1 := by
            have heq : (⟨toPrincipalIdeal (𝓞 K) K uK, hu_mem⟩ :
                idealsPrimeTo (finiteConductorModulus χ)) = 1 := Subtype.ext hprin
            rw [heq, map_one, Units.val_one]
          have harch1 : archChar p m v (mixedEmbedding K (u : K)) = 1 := by
            change archChar p m v (mixedEmbedding K (uK : K)) = 1
            rw [← prod_infiniteComponent_inv_eq_archChar hχ havg uK]
            rw [hsupp, Finset.prod_empty, inv_one, one_mul] at hu_id
            rw [← hu_id, h1u]
          rw [harch1, one_mul]
        · obtain ⟨v₀, hv₀⟩ : ∃ v₀, v₀ ∈ (finiteConductorModulus χ).support := by
            obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal χ.finiteConductor h𝔣
            have h𝔪_bot : 𝔪 ≠ ⊥ := fun hb ↦ χ.finiteConductor_ne_bot (le_bot_iff.mp (hb ▸ hle))
            exact ⟨⟨𝔪, h𝔪_max.isPrime, h𝔪_bot⟩,
              (mem_support_finiteConductorModulus_iff χ _).mpr (Ideal.dvd_iff_le.mpr hle)⟩
          have h0w : finiteCondLatticeWeight χ J 0 = 0 := by
            have h0eq : mixedEmbedding K ((0 : 𝓞 K) : K) = ((0 : M) : mixedSpace K) := by simp
            rw [finiteCondLatticeWeight_eq χ J 0 h0eq]
            exact finiteCondWeightRing_apply_of_not_coprime χ
              (fun hall ↦ hall v₀ hv₀ v₀.asIdeal.zero_mem)
          rw [h0w, mul_zero]
      · have hq_norm : mixedEmbedding.norm (q : mixedSpace K) ≠ 0 := by
          obtain ⟨b, _, hbq⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J)).mp q.2
          have hb0 : b ≠ 0 := fun h ↦ hq0 (Subtype.ext (by rw [← hbq, h, map_zero]; rfl))
          rw [← hbq, mixedEmbedding.norm_eq_norm]
          exact Rat.cast_ne_zero.mpr (abs_ne_zero.mpr (Algebra.norm_ne_zero_iff.mpr hb0))
        have hq_arch_ne : archChar p m v (q : mixedSpace K) ≠ 0 := by
          rw [← norm_ne_zero_iff, norm_archChar p m v hq_norm]; exact one_ne_zero
        have hq_inv : archChar p m v (u⁻¹ • (q : mixedSpace K)) =
            archChar p m v (mixedEmbedding K ((u⁻¹ : (𝓞 K)ˣ) : K)) *
              archChar p m v (q : mixedSpace K) := by
          rw [unitSMul_smul, archChar_mul]
        have hu_inv_arch : archChar p m v (mixedEmbedding K ((u⁻¹ : (𝓞 K)ˣ) : K)) *
            archChar p m v (mixedEmbedding K (u : K)) = 1 := by
          rw [← archChar_mul, ← map_mul]
          have h1 : (((u⁻¹ : (𝓞 K)ˣ) : K) * ((u : (𝓞 K)ˣ) : K)) = 1 := by
            exact_mod_cast Units.inv_mul u
          rw [h1, map_one, archChar_def, harmonicPoly_def]
          simp
        rw [Units.unitSMulIdealLatticeEquiv_apply, hq_inv] at h1
        have h2 : finiteCondLatticeWeight χ J q =
            finiteCondLatticeWeight χ J
              (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) q) *
              archChar p m v (mixedEmbedding K ((u⁻¹ : (𝓞 K)ˣ) : K)) := by
          apply mul_right_cancel₀ hq_arch_ne
          linear_combination h1
        have h3 := congrArg (archChar p m v (mixedEmbedding K (u : K)) * ·) h2
        rw [h3]
        linear_combination -finiteCondLatticeWeight χ J
          (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) q) * hu_inv_arch
    have hinner_unit (q : M) :
        mixedInner K (q : mixedSpace K) (Ψ (u • (z : mixedSpace K))) =
          mixedInner K (u • (q : mixedSpace K)) (Ψ (z : mixedSpace K)) := by
      obtain ⟨aq, -, haq⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J)).mp q.2
      obtain ⟨az, -, haz⟩ := (mem_idealLattice K (FractionalIdeal.mk0 K J')).mp z.2
      rw [← haq, ← haz, hΨ_apply, hΨ_apply, unitSMul_smul, unitSMul_smul, ← map_mul, ← map_mul,
        ← mixedInnerBilin_apply, ← mixedInnerBilin_apply, map_smul, map_smul,
        mixedInnerBilin_apply, mixedInnerBilin_apply,
        mixedInner_mixedEmbedding_traceToEuclidean, mixedInner_mixedEmbedding_traceToEuclidean]
      congr 1
      have hmul : aq * ((u : K) * az) = (u : K) * aq * az := by ring
      rw [hmul]
    let eQ : (M ⧸ L.comap M.subtype) ≃ (M ⧸ L.comap M.subtype) :=
      { toFun := Quotient.lift (fun x : M ↦ Submodule.Quotient.mk
            (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x)) (fun x y hxy ↦ by
            have hsub : x - y ∈ L.comap M.subtype := (Submodule.quotientRel_def _).mp hxy
            rw [Submodule.Quotient.eq]
            have hdiff : u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x -
                u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y =
                u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (x - y) := by
              apply Subtype.ext
              rw [AddSubgroupClass.coe_sub, Units.unitSMulIdealLatticeEquiv_apply,
                Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
                AddSubgroupClass.coe_sub, unitSMul_smul, unitSMul_smul, unitSMul_smul, mul_sub]
            rw [hdiff, Submodule.mem_comap, Submodule.coe_subtype,
              Units.unitSMulIdealLatticeEquiv_apply]
            exact (Units.unitSMul_mem_idealLattice_iff u
              (FractionalIdeal.mk0 K (J * 𝔣0)) _).mpr hsub)
        invFun := Quotient.lift (fun x : M ↦ Submodule.Quotient.mk
            (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x)) (fun x y hxy ↦ by
            have hsub : x - y ∈ L.comap M.subtype := (Submodule.quotientRel_def _).mp hxy
            rw [Submodule.Quotient.eq]
            have hdiff : u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x -
                u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) y =
                u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (x - y) := by
              apply Subtype.ext
              rw [AddSubgroupClass.coe_sub, Units.unitSMulIdealLatticeEquiv_apply,
                Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
                AddSubgroupClass.coe_sub, unitSMul_smul, unitSMul_smul, unitSMul_smul, mul_sub]
            rw [hdiff, Submodule.mem_comap, Submodule.coe_subtype,
              Units.unitSMulIdealLatticeEquiv_apply]
            exact (Units.unitSMul_mem_idealLattice_iff u⁻¹
              (FractionalIdeal.mk0 K (J * 𝔣0)) _).mpr hsub)
        left_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ by
          change Submodule.Quotient.mk (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)
            (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x)) = Submodule.Quotient.mk x
          congr 1; apply Subtype.ext
          rw [Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
            inv_smul_smul]
        right_inv := fun q ↦ Quotient.inductionOn' q fun x ↦ by
          change Submodule.Quotient.mk (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J)
            (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) x)) = Submodule.Quotient.mk x
          congr 1; apply Subtype.ext
          rw [Units.unitSMulIdealLatticeEquiv_apply, Units.unitSMulIdealLatticeEquiv_apply,
            smul_inv_smul] }
    have hc_dual_scale : c_dual' (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J') z) =
        archChar p m v (mixedEmbedding K (u : K)) * c_dual' z := by
      dsimp only [c_dual']
      rw [Units.unitSMulIdealLatticeEquiv_apply, secCosetDualWeight_def, secCosetDualWeight_def,
        Finset.mul_sum]
      refine Fintype.sum_equiv eQ _ _ fun q ↦ ?_
      have heQ : (eQ q).out - u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) q.out ∈
          L.comap M.subtype := by
        rw [← Submodule.Quotient.eq]
        have h1 : Submodule.Quotient.mk (p := L.comap M.subtype) (eQ q).out = eQ q :=
          Submodule.Quotient.mk_out (eQ q)
        have h2 : eQ q = Submodule.Quotient.mk (p := L.comap M.subtype)
            (u.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) q.out) := by
          have hq : q = Submodule.Quotient.mk (p := L.comap M.subtype) q.out :=
            (Submodule.Quotient.mk_out q).symm
          conv_lhs => rw [hq]
          rfl
        rw [h1, h2]
      have hL_diff : ((eQ q).out : mixedSpace K) - u • (q.out : mixedSpace K) ∈ L := by
        simpa [Units.unitSMulIdealLatticeEquiv_apply] using heQ
      have hL_diff_inv : (q.out : mixedSpace K) -
          (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (eQ q).out : mixedSpace K) ∈
            L := by
        have h := (Units.unitSMul_mem_idealLattice_iff u⁻¹ (FractionalIdeal.mk0 K (J * 𝔣0)) _).mpr
          (L.neg_mem hL_diff)
        have heq : u⁻¹ • -(((eQ q).out : mixedSpace K) - u • (q.out : mixedSpace K)) =
            (q.out : mixedSpace K) -
              (u⁻¹.unitSMulIdealLatticeEquiv
                (FractionalIdeal.mk0 K J) (eQ q).out : mixedSpace K) := by
          rw [Units.unitSMulIdealLatticeEquiv_apply, neg_sub, unitSMul_smul, unitSMul_smul,
            unitSMul_smul, mul_sub, ← mul_assoc, ← map_mul]
          have hinv : ((u⁻¹ : (𝓞 K)ˣ) : K) * ((u : (𝓞 K)ˣ) : K) = 1 := by
            exact_mod_cast Units.inv_mul u
          rw [hinv, map_one, one_mul]
        rwa [heq] at h
      have hc_eq : finiteCondLatticeWeight χ J q.out =
          finiteCondLatticeWeight χ J
            (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (eQ q).out) := by
        have hadd : q.out =
            u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (eQ q).out +
              ⟨(q.out : mixedSpace K) -
                (u⁻¹.unitSMulIdealLatticeEquiv (FractionalIdeal.mk0 K J) (eQ q).out : mixedSpace K),
                idealLattice_mul_le J 𝔣0 hL_diff_inv⟩ := Subtype.ext (by simp)
        conv_lhs => rw [hadd]
        exact finiteCondLatticeWeight_add_mem χ J _ ⟨_, hL_diff_inv⟩
      have hexp_eq : Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
          (mixedInner K (q.out : mixedSpace K) (Ψ (u • (z : mixedSpace K))) : ℂ)) =
          Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
            (mixedInner K ((eQ q).out : mixedSpace K) (Ψ (z : mixedSpace K)) : ℂ)) := by
        have hmem_dual : Ψ (z : mixedSpace K) ∈ mixedDual K L := (hΨ_mem_iff z.1).mp z.2
        obtain ⟨k, hk⟩ := (mem_mixedDual (K := K) (L := L)).mp hmem_dual _ (L.neg_mem hL_diff)
        have hsub_inner : mixedInner K (q.out : mixedSpace K) (Ψ (u • (z : mixedSpace K))) =
            mixedInner K ((eQ q).out : mixedSpace K) (Ψ (z : mixedSpace K)) + (k : ℝ) := by
          rw [hinner_unit q.out]
          have hlin : mixedInner K (u • (q.out : mixedSpace K)) (Ψ (z : mixedSpace K)) -
              mixedInner K ((eQ q).out : mixedSpace K) (Ψ (z : mixedSpace K)) = (k : ℝ) := by
            rw [← mixedInnerBilin_apply, ← mixedInnerBilin_apply, ← LinearMap.sub_apply,
              ← map_sub]
            simpa only [neg_sub, mixedInnerBilin_apply] using hk
          linarith
        rw [hsub_inner, Complex.ofReal_add, mul_add, Complex.exp_add, Complex.ofReal_intCast,
          show 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) by ring,
          Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [hc_eq, hc_u_rel, hexp_eq]
      ring
    rw [hc_dual_scale, unitSMul_smul, archChar_mul]
    calc (archChar p m v (mixedEmbedding K (u : K)) * c_dual' z) *
          (archChar p (-m) (-v) (mixedEmbedding K (u : K)) *
            archChar p (-m) (-v) (z : mixedSpace K))
        = (archChar p m v (mixedEmbedding K (u : K)) *
            archChar p (-m) (-v) (mixedEmbedding K (u : K))) *
          (c_dual' z * archChar p (-m) (-v) (z : mixedSpace K)) := by ring
      _ = c_dual' z * archChar p (-m) (-v) (z : mixedSpace K) := by rw [harch_u_mul, one_mul]
  -- Relate `P.g` and `P.g₀` to `weightedMellinKernel` on `M'` with dual type `(p, -m, -v)`.
  set α : realSpace K := fun w : InfinitePlace K ↦ (r * (mult w : ℝ)) ^ 2
  have hα_pos (w : InfinitePlace K) : 0 < α w :=
    sq_pos_of_pos (mul_pos hr_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mult_ne_zero (w := w)))))
  set A_rad : ℝ := archNorm α
  have hA_rad_pos : 0 < A_rad := archNorm_pos hα_pos
  set c_surf : normOneSurface K := ⟨surfacePart α, surfacePart_mem_normOneSurface hα_pos⟩
  set D' : Set (realSpace K) := (c_surf.1 * ·) '' D⁻¹
  have hD' : IsUnitFundamentalDomain K D' := hD.inv.mul c_surf.2
  set K_poly : ℂ := (r : ℂ) ^ harmonicDeg p m *
    ∏ w : InfinitePlace K, (mult w : ℂ) ^ harmonicPlaceDeg p m w
  have hW_α_ne : archWeight p (-m) (-v) α ≠ 0 := by
    rw [archWeight_def, Finset.prod_ne_zero_iff]
    intro w _
    exact Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr (hα_pos w).ne'))
  set K_dual : ℂ := (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
    K_poly * (archWeight p (-m) (-v) α)⁻¹
  have hW_negm (y : realSpace K) : archWeight p m (-v) y = archWeight p (-m) (-v) y := by
    rw [archWeight_def, archWeight_def]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    rw [harmonicPlaceDeg_neg]
  have hpre_surf : surfaceMul c_surf ⁻¹' (Subtype.val ⁻¹' D') = Subtype.val ⁻¹' D⁻¹ := by
    ext x
    simp only [Set.mem_preimage, surfaceMul_apply, D']
    exact Function.Injective.mem_set_image fun a b hab ↦ funext fun w ↦
      mul_left_cancel₀ ((mem_normOneSurface.mp c_surf.2).1 w).ne' (congrFun hab w)
  have htheta_eq (y : realSpace K) (hy : ∀ w, 0 < y w) :
      (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
          weightedLatticeTheta p m (-v) (mixedDual K L)
            (fun ξ ↦ secCosetDualWeight L M (finiteCondLatticeWeight χ J) (ξ : mixedSpace K)) y =
        K_dual * weightedLatticeTheta p (-m) (-v) M' c_dual' (α * y) := by
    have hW_rel : archWeight p m (-v) y =
        (archWeight p (-m) (-v) α)⁻¹ * archWeight p (-m) (-v) (α * y) := by
      rw [archWeight_mul p (-m) (-v) hα_pos hy, hW_negm, inv_mul_cancel_left₀ hW_α_ne]
    have htsum : (∑' ξ : mixedDual K L,
        secCosetDualWeight L M (finiteCondLatticeWeight χ J) (ξ : mixedSpace K) *
          archGaussianHarmonic p m y (ξ : mixedSpace K)) =
        K_poly * ∑' z : M', c_dual' z *
          archGaussianHarmonic p (-m) (α * y) (z : mixedSpace K) := by
      rw [← e_dual.tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun z ↦ ?_
      change secCosetDualWeight L M (finiteCondLatticeWeight χ J) (Ψ z.1) *
          archGaussianHarmonic p m y (Ψ z.1) =
        K_poly * (c_dual' z * archGaussianHarmonic p (-m) (α * y) z.1)
      dsimp only [c_dual']
      rw [archGaussianHarmonic_apply, archGaussianHarmonic_apply, hΨ_apply,
        harmonicPoly_smul_traceToEuclidean p m r z.1, archGaussian_smul_traceToEuclidean r y z.1]
      dsimp only [K_poly, α]
      ring
    rw [weightedLatticeTheta_def, weightedLatticeTheta_def, htsum, hW_rel]
    dsimp only [K_dual]; ring
  have hkern_eq (u : ℝ) (hu : 0 < u) :
      P.g u = K_dual * weightedMellinKernel p (-m) (-v) D' M' c_dual' (A_rad * u) := by
    change (ZLattice.covolume L : ℂ)⁻¹ * (-Complex.I) ^ harmonicDeg p m *
      weightedMellinKernel p m (-v) D⁻¹ (mixedDual K L)
        (fun ξ ↦ secCosetDualWeight L M (finiteCondLatticeWeight χ J) (ξ : mixedSpace K)) u = _
    rw [weightedMellinKernel_def, weightedMellinKernel_def, ← integral_const_mul,
      ← integral_const_mul,
      ← (measurePreserving_surfaceMul c_surf).setIntegral_preimage_emb
        (surfaceMul c_surf).measurableEmbedding (fun x : normOneSurface K ↦
          K_dual * weightedLatticeTheta p (-m) (-v) M' c_dual'
            (surfaceScale (x : realSpace K) (A_rad * u))), hpre_surf]
    refine setIntegral_congr_fun (measurable_subtype_coe hD.inv.measurableSet) fun x _ ↦ ?_
    have hpos := surfaceScale_pos (mem_normOneSurface.mp x.2).1 hu
    rw [htheta_eq _ hpos]
    congr 2
    ext w
    simp only [Pi.mul_apply, surfaceScale_apply, surfaceMul_apply, c_surf,
      surfacePart_apply α hA_rad_pos.le, Real.mul_rpow hA_rad_pos.le hu.le, A_rad]
    have hApow : (archNorm α) ^ (1 / (Module.finrank ℚ K : ℝ)) ≠ 0 :=
      (Real.rpow_pos_of_pos hA_rad_pos _).ne'
    field_simp [hApow]
  have hconst_eq : P.g₀ = K_dual * weightedMellinConst p (-m) (-v) D' M' c_dual' := by
    change weightedDualMellinConst p m v D L M (finiteCondLatticeWeight χ J) = _
    rw [weightedDualMellinConst_def, weightedMellinConst_def]
    have hdeg_neg : harmonicDeg p (-m) = harmonicDeg p m := by
      rw [harmonicDeg_eq_sum_add_sum, harmonicDeg_eq_sum_add_sum]
      congr 1
      refine Finset.sum_congr rfl fun w _ ↦ by simp
    rw [hdeg_neg]
    by_cases hdeg : harmonicDeg p m = 0
    · rw [ite_eq_left hdeg, ite_eq_left hdeg]
      have hd0 (w : InfinitePlace K) : harmonicPlaceDeg p m w = 0 :=
        harmonicPlaceDeg_eq_zero_of_harmonicDeg_eq_zero hdeg w
      have hK_poly1 : K_poly = 1 := by dsimp only [K_poly]; simp [hdeg, hd0]
      have hc0 : c_dual' 0 = ∑ q : M ⧸ L.comap M.subtype, finiteCondLatticeWeight χ J q.out := by
        dsimp only [c_dual']
        rw [Submodule.coe_zero, map_zero, secCosetDualWeight_def]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        have h0 : mixedInner K (q.out : mixedSpace K) 0 = 0 := by
          rw [← mixedInnerBilin_apply, map_zero]
        simp [h0]
      have hint_eq : (∫ x in Subtype.val ⁻¹' D⁻¹, archWeight p m (-v) (x : realSpace K)
            ∂surfaceHaar K) =
          (archWeight p (-m) (-v) α)⁻¹ *
            ∫ x in Subtype.val ⁻¹' D', archWeight p (-m) (-v) (x : realSpace K)
              ∂surfaceHaar K := by
        rw [← (measurePreserving_surfaceMul c_surf).setIntegral_preimage_emb
          (surfaceMul c_surf).measurableEmbedding (fun x : normOneSurface K ↦
            archWeight p (-m) (-v) (x : realSpace K)), hpre_surf, ← integral_const_mul]
        refine setIntegral_congr_fun (measurable_subtype_coe hD.inv.measurableSet) fun x _ ↦ ?_
        have hx_pos := (mem_normOneSurface.mp x.2).1
        have hsc : surfaceScale (surfaceMul c_surf x : realSpace K) A_rad = α * x.1 := by
          ext w
          simp only [Pi.mul_apply, surfaceScale_apply, surfaceMul_apply, c_surf,
            surfacePart_apply α hA_rad_pos.le, A_rad]
          have hApow : (archNorm α) ^ (1 / (Module.finrank ℚ K : ℝ)) ≠ 0 :=
            (Real.rpow_pos_of_pos hA_rad_pos _).ne'
          field_simp [hApow]
        have hW_sc := archWeight_surfaceScale_of_deg_zero (p := p) (m := -m) (v := -v)
          (by rw [hdeg_neg]; exact hdeg) hnegv (mem_normOneSurface.mp (surfaceMul c_surf x).2).1
          hA_rad_pos
        rw [← hW_sc, hsc, archWeight_mul p (-m) (-v) hα_pos hx_pos, hW_negm,
          inv_mul_cancel_left₀ hW_α_ne]
      rw [hc0, hint_eq]
      dsimp only [K_dual]
      rw [hdeg, pow_zero, hK_poly1]; ring
    · rw [ite_eq_right hdeg, ite_eq_right hdeg, mul_zero]
  have hsum_cone : Summable fun a : idealSet K J' ↦
      (mixedEmbedding.norm a.1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    have hhs := (hasSum_norm_cpow_idealSet J' (s := (3 / 2 : ℂ)) (by norm_num)).summable.norm
    refine hhs.congr fun a ↦ ?_
    rw [Complex.norm_cpow_eq_rpow_re_of_pos (fundamentalCone.norm_pos_of_mem a.2.1)]
    simp
  set S₀ : ℝ := ∑' a : idealSet K J', (mixedEmbedding.norm a.1 : ℝ) ^ (-(3 / 2 : ℝ))
  have hS₀ : 0 ≤ S₀ := tsum_nonneg fun a ↦
    Real.rpow_nonneg (fundamentalCone.norm_pos_of_mem a.2.1).le _
  set C_bd : ℝ := ‖K_dual‖ * A_rad ^ (-(3 / 4 : ℝ)) * (B_dual * S₀) + 1
  refine ⟨C_bd, by positivity, fun s hs ↦ ?_⟩
  have h1s_re : (1 - s).re = 3 / 2 := by
    simp only [Complex.sub_re, Complex.one_re, hs]; norm_num
  have h1s_gt1 : 1 < (1 - s).re := by linarith
  have hfe : P.Λ (s / 2) = P.symm.Λ ((1 - s) / 2) := by
    have h := P.functional_equation ((1 - s) / 2)
    have hk : P.k = 1 / 2 := rfl
    have hε : P.ε = 1 := rfl
    have hsub : (P.k : ℂ) - (1 - s) / 2 = s / 2 := by rw [hk]; push_cast; ring
    rw [hsub, hε, one_smul] at h
    exact h
  have hm_symm : P.symm.Λ ((1 - s) / 2) = mellin (fun u ↦ P.g u - P.g₀) ((1 - s) / 2) := by
    have hlt : P.symm.k < ((1 - s) / 2).re := by
      change (1 / 2 : ℝ) < ((1 - s) / 2).re
      rw [Complex.div_ofNat_re, h1s_re]; norm_num
    exact (P.symm.hasMellin hlt).2.symm
  have hm_shift : mellin (fun u ↦ P.g u - P.g₀) ((1 - s) / 2) =
      K_dual * (A_rad : ℂ) ^ (-((1 - s) / 2)) *
        mellin (fun u ↦ weightedMellinKernel p (-m) (-v) D' M' c_dual' u -
          weightedMellinConst p (-m) (-v) D' M' c_dual') ((1 - s) / 2) := by
    let φ : ℝ → ℂ := fun u ↦ weightedMellinKernel p (-m) (-v) D' M' c_dual' u -
      weightedMellinConst p (-m) (-v) D' M' c_dual'
    have hcongr : mellin (fun u ↦ P.g u - P.g₀) ((1 - s) / 2) =
        mellin (fun u ↦ K_dual • φ (A_rad * u)) ((1 - s) / 2) := by
      rw [mellin, mellin]
      refine setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ ?_
      rw [hkern_eq u hu, hconst_eq, ← mul_sub]
      simp [φ, smul_eq_mul]
    rw [hcongr, mellin_const_smul, mellin_comp_mul_left φ ((1 - s) / 2) hA_rad_pos]
    simp only [smul_eq_mul, φ]; ring
  have hP_goal : ‖P.Λ (s / 2)‖ ≤ C_bd * ‖heckeGammaFactor p (-m) (-v) (1 - s)‖ := by
    rw [hfe, hm_symm, hm_shift,
      mellin_weightedMellinKernel_sub_const p (-m) (-v) hnegv hD' J' hB_dual_nonneg hc_dual'_bdd
        hc_dual'_unit h1s_gt1]
    have htsum_le :
        ‖∑' a : idealSet K J',
            c_dual' ⟨a.1, a.2.2⟩ * archChar p (-m) (-v) a.1 *
              (mixedEmbedding.norm a.1 : ℂ) ^ (-(1 - s))‖ ≤ B_dual * S₀ := by
      rw [show B_dual * S₀ =
          ∑' a : idealSet K J', B_dual * (mixedEmbedding.norm a.1 : ℝ) ^ (-(3 / 2 : ℝ))
        from tsum_mul_left.symm]
      refine tsum_of_norm_bounded (hsum_cone.mul_left B_dual).hasSum fun a ↦ ?_
      have ha_pos : 0 < mixedEmbedding.norm a.1 := fundamentalCone.norm_pos_of_mem a.2.1
      rw [norm_mul, norm_mul, norm_archChar p (-m) (-v) ha_pos.ne', mul_one,
        Complex.norm_cpow_eq_rpow_re_of_pos ha_pos, Complex.neg_re, h1s_re]
      exact mul_le_mul_of_nonneg_right (hc_dual'_bdd ⟨a.1, a.2.2⟩) (Real.rpow_nonneg ha_pos.le _)
    have hArad_norm : ‖(A_rad : ℂ) ^ (-((1 - s) / 2))‖ = A_rad ^ (-(3 / 4 : ℝ)) := by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hA_rad_pos, Complex.neg_re, Complex.div_ofNat_re,
        h1s_re]
      norm_num
    rw [norm_mul (K_dual * _), norm_mul K_dual, norm_mul (heckeGammaFactor _ _ _ _), hArad_norm]
    calc ‖K_dual‖ * A_rad ^ (-(3 / 4 : ℝ)) *
          (‖heckeGammaFactor p (-m) (-v) (1 - s)‖ *
            ‖∑' a : idealSet K J', c_dual' ⟨a.1, a.2.2⟩ * archChar p (-m) (-v) a.1 *
              (mixedEmbedding.norm a.1 : ℂ) ^ (-(1 - s))‖)
        ≤ ‖K_dual‖ * A_rad ^ (-(3 / 4 : ℝ)) *
          (‖heckeGammaFactor p (-m) (-v) (1 - s)‖ * (B_dual * S₀)) := by gcongr
      _ ≤ C_bd * ‖heckeGammaFactor p (-m) (-v) (1 - s)‖ := by
          dsimp only [C_bd]
          nlinarith [norm_nonneg (heckeGammaFactor p (-m) (-v) (1 - s))]
  convert hP_goal using 2
  dsimp only [P]
  congr 1
  congr 1
  exact Subsingleton.elim _ _

end TauCeti.LFunctions
