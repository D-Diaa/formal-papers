/-
Copyright (c) 2026 The FormalPapers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Probability.RandomMatrix.BipartiteWishartClt

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.SpecialFunctions.Gamma.Real
import TauCeti.Analysis.SpecialFunctions.Gamma.SectorialDigamma
import TauCeti.Analysis.SpecialFunctions.Gamma.Stirling.Basic
import TauCeti.Analysis.SpecialFunctions.MultivariateGamma.Basic
import TauCeti.InformationTheory.KullbackLeibler.ChangeOfReference
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic
import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Lebesgue
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Wishart.Agreement
import TauCeti.Probability.Distributions.Wishart.Determinant
import TauCeti.Probability.Distributions.Wishart.Moments
import TauCeti.Probability.Distributions.Wishart.Nonsingular

/-!
# Wishart-to-GOE Total Variation CLT (`n ≫ d³`), Quantitative KL Bound, and Sharpness

This module proves the high-dimensional Wishart-to-GOE total-variation central limit theorem of
Bubeck, Ding, Eldan, and Rácz (2016, Theorem 1) and Jiang and Li (2015, Theorem 1) unconditionally
under standard Lean axioms for the centered `√n`-rescaled Gaussian Wishart law
`PaperLib.ProbabilityTheory.rescaledWishartLaw n d` against
`PaperLib.ProbabilityTheory.unscaledGoeLaw d` when `d ^ 3 / n → 0` (`n ≫ d³`), via an explicit
quantitative Kullback–Leibler divergence bound `KL ≤ 19 * d ^ 3 / n` (for `1 ≤ d` and
`2 * d + 2 ≤ n`) and Pinsker's inequality, together with filter-eventual, diverging-sample, and
`d = 1` corollaries and sharpness theorems at `n = 0` and `(n = 1, d = 2)`.

## Main results

* `PaperLib.ProbabilityTheory.probTvDist_rescaledWishartLaw_unscaledGoeLaw_le`: quantitative
  bound `probTvDist (rescaledWishartLaw n d) (unscaledGoeLaw d) ≤ √(19 * d ^ 3 / (2 * n))` for
  `1 ≤ d` and `2 * d + 2 ≤ n`.
* `PaperLib.ProbabilityTheory.bder_wishart_to_goe_tv_clt`: unconditional proof that
  `probTvDist (rescaledWishartLaw (n m) (d m)) (unscaledGoeLaw (d m)) → 0` whenever
  `1 ≤ d m`, `1 ≤ n m`, and `((d m : ℝ) ^ 3) / (n m : ℝ) → 0`.
* `PaperLib.ProbabilityTheory.wishart_to_goe_tv_clt_eventually`,
  `PaperLib.ProbabilityTheory.wishart_to_goe_tv_clt_of_tendsto_samples`:
  variants relaxing `1 ≤ d m`, `1 ≤ n m` to `Filter.atTop`-eventual conditions.
* `PaperLib.ProbabilityTheory.probTvDist_rescaledWishartLaw_unscaledGoeLaw_fin_one_tendsto`:
  `probTvDist (rescaledWishartLaw n 1) (unscaledGoeLaw 1) → 0` as `n → ∞`.
* `PaperLib.ProbabilityTheory.not_bder_wishart_to_goe_zero_samples`: refutation showing
  `1 ≤ n m` cannot be omitted in `bder_wishart_to_goe_tv_clt`.
* `PaperLib.ProbabilityTheory.probTvDist_rescaledWishartLaw_unscaledGoeLaw_one_two`:
  rank-deficiency separation `probTvDist (rescaledWishartLaw 1 2) (unscaledGoeLaw 2) = 1`.

## References

* S. Bubeck, J. Ding, R. Eldan, and M. Z. Rácz, *Testing for high-dimensional geometry in random
  graphs*, Random Structures & Algorithms **49** (2016), no. 3, 503–532, Theorem 1.
* T. Jiang and D. Li, *Approximation of high-dimensional Wishart matrices*, J. Theor. Probab.
  **28** (2015), no. 3, 804–847, Theorem 1.
-/

public section

noncomputable section

open Filter InformationTheory MeasureTheory PaperLib ProbabilityTheory Real Set
open TauCeti TauCeti.Probability
open scoped ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Symmetric-Subspace Models and Density Formulas -/

private def symOne (d : ℕ) : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  ⟨(1 : Matrix (Fin d) (Fin d) ℝ),
    Matrix.isHermitian_iff_isSelfAdjoint.mp Matrix.isHermitian_one⟩

private def unscaledGoeSym (d : ℕ) :
    Measure (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :=
  (stdGaussian (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))).map (Real.sqrt 2 • ·)

private instance isProbabilityMeasure_unscaledGoeSym (d : ℕ) :
    IsProbabilityMeasure (unscaledGoeSym d) := by
  rw [unscaledGoeSym]
  exact (Measure.isProbabilityMeasure_map_iff (by fun_prop)).mpr inferInstance

private def symGinibre (d : ℕ) (A : Matrix (Fin d) (Fin d) ℝ) :
    selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) :=
  ⟨(Real.sqrt 2)⁻¹ • (A + Aᵀ),
    Matrix.isHermitian_iff_isSelfAdjoint.mp <| by
      rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_smul,
        Matrix.transpose_add, Matrix.transpose_transpose, add_comm]⟩

@[fun_prop]
private lemma measurable_symGinibre (d : ℕ) : Measurable (symGinibre d) := by
  refine Measurable.subtype_mk ?_
  exact measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦
    measurable_const.mul (Matrix.measurable_apply.add Matrix.measurable_apply)

private lemma sym_coe_apply_comm {d : ℕ}
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) (i j : Fin d) :
    (Θ : Matrix (Fin d) (Fin d) ℝ) j i = (Θ : Matrix (Fin d) (Fin d) ℝ) i j := by
  have hH : (Θ : Matrix (Fin d) (Fin d) ℝ)ᵀ = (Θ : Matrix (Fin d) (Fin d) ℝ) := by
    have h := Matrix.isHermitian_iff_isSelfAdjoint.mpr Θ.2
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] at h
    exact h
  simpa [Matrix.transpose_apply] using
    congrArg (fun M : Matrix (Fin d) (Fin d) ℝ ↦ M i j) hH

private lemma inner_symGinibre_eq_sum {d : ℕ}
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) (A : Matrix (Fin d) (Fin d) ℝ) :
    ⟪Θ, symGinibre d A⟫ =
      Real.sqrt 2 * ∑ p : Fin d × Fin d, (Θ : Matrix (Fin d) (Fin d) ℝ) p.1 p.2 * A p.1 p.2 := by
  rw [real_inner_comm, selfAdjoint.inner_eq_trace_mul]
  let M : Matrix (Fin d) (Fin d) ℝ := Θ
  have htr : (M * (symGinibre d A : Matrix (Fin d) (Fin d) ℝ)).trace =
      ∑ i : Fin d, ∑ j : Fin d, M i j * ((Real.sqrt 2)⁻¹ * (A j i + A i j)) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, symGinibre,
      Matrix.smul_apply, Matrix.add_apply, Matrix.transpose_apply, smul_eq_mul]
  have hsum : ∑ i : Fin d, ∑ j : Fin d, M i j * ((Real.sqrt 2)⁻¹ * (A j i + A i j)) =
      (Real.sqrt 2)⁻¹ *
        ((∑ i : Fin d, ∑ j : Fin d, M i j * A i j) +
         (∑ i : Fin d, ∑ j : Fin d, M i j * A j i)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hswap : (∑ i : Fin d, ∑ j : Fin d, M i j * A j i) =
      ∑ i : Fin d, ∑ j : Fin d, M i j * A i j := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp only [M]
    rw [sym_coe_apply_comm Θ i j]
  have h2sqrt : (Real.sqrt 2)⁻¹ * 2 = Real.sqrt 2 := by
    have hs : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    calc (Real.sqrt 2)⁻¹ * 2 = (Real.sqrt 2)⁻¹ * (Real.sqrt 2 * Real.sqrt 2) := by
          rw [Real.mul_self_sqrt zero_le_two]
      _ = Real.sqrt 2 := by rw [← mul_assoc, inv_mul_cancel₀ hs, one_mul]
  change (M * (symGinibre d A : Matrix (Fin d) (Fin d) ℝ)).trace = _
  rw [htr, hsum, hswap, ← two_mul, ← mul_assoc, h2sqrt, Fintype.sum_prod_type]

private lemma norm_sq_symMat_eq_sum_sq {d : ℕ}
    (Θ : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :
    ‖Θ‖ ^ 2 = ∑ p : Fin d × Fin d, ((Θ : Matrix (Fin d) (Fin d) ℝ) p.1 p.2) ^ 2 := by
  rw [selfAdjoint.norm_sq_eq_trace_sq, sq, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sym_coe_apply_comm Θ i j, sq]

private lemma map_symGinibre_ginibreReal_eq_unscaledGoeSym (d : ℕ) :
    (ginibreReal d d).map (symGinibre d) = unscaledGoeSym d := by
  have hprob1 : IsProbabilityMeasure ((ginibreReal d d).map (symGinibre d)) :=
    (Measure.isProbabilityMeasure_map_iff (measurable_symGinibre d).aemeasurable).mpr inferInstance
  refine Measure.ext_of_charFun (funext fun Θ ↦ ?_)
  have hmeas_of : Measurable fun z : Fin d × Fin d → ℝ ↦ Matrix.of fun i j ↦ z (i, j) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
  have h1 : charFun ((ginibreReal d d).map (symGinibre d)) Θ =
      Complex.exp (-(‖Θ‖ : ℂ) ^ 2) := by
    rw [charFun_apply, integral_map (measurable_symGinibre d).aemeasurable
      (by fun_prop), ginibreReal_eq_map_pi d d,
      integral_map hmeas_of.aemeasurable (by fun_prop)]
    have hprod_eq : (fun z : Fin d × Fin d → ℝ ↦
        Complex.exp (⟪Θ, symGinibre d (Matrix.of fun i j ↦ z (i, j))⟫ * Complex.I)) =
        fun z ↦ ∏ p : Fin d × Fin d,
          Complex.exp (((Real.sqrt 2 * (Θ : Matrix (Fin d) (Fin d) ℝ) p.1 p.2) * z p : ℝ) *
            Complex.I) := by
      funext z
      rw [← Complex.exp_sum, inner_symGinibre_eq_sum]
      congr 1
      simp only [Matrix.of_apply, Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum,
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ ↦ by ring
    have hcomm_inner : (fun z : Fin d × Fin d → ℝ ↦
        Complex.exp (⟪symGinibre d (Matrix.of fun i j ↦ z (i, j)), Θ⟫ * Complex.I)) =
        fun z ↦ Complex.exp (⟪Θ, symGinibre d (Matrix.of fun i j ↦ z (i, j))⟫ * Complex.I) := by
      funext z; rw [real_inner_comm]
    rw [hcomm_inner, hprod_eq,
      integral_fintype_prod_eq_prod
        (fun (p : Fin d × Fin d) (x : ℝ) ↦
          Complex.exp (((Real.sqrt 2 * (Θ : Matrix (Fin d) (Fin d) ℝ) p.1 p.2) * x : ℝ) *
            Complex.I))]
    have hcf : ∀ p : Fin d × Fin d,
        ∫ x : ℝ, Complex.exp (((Real.sqrt 2 * (Θ : Matrix (Fin d) (Fin d) ℝ) p.1 p.2) * x : ℝ) *
          Complex.I) ∂gaussianReal 0 1 =
        Complex.exp (-(((Θ : Matrix (Fin d) (Fin d) ℝ) p.1 p.2 : ℂ) ^ 2)) := by
      intro p
      set t : ℝ := (Θ : Matrix (Fin d) (Fin d) ℝ) p.1 p.2
      have h := charFun_gaussianReal (μ := 0) (v := 1) (Real.sqrt 2 * t)
      rw [charFun_apply_real] at h
      have hcongr : (∫ x : ℝ, Complex.exp (((Real.sqrt 2 * t) * x : ℝ) * Complex.I)
          ∂gaussianReal 0 1) =
        ∫ x : ℝ, Complex.exp (((Real.sqrt 2 * t : ℝ) : ℂ) * (x : ℂ) * Complex.I)
          ∂gaussianReal 0 1 := by
        congr 1; funext x; rw [Complex.ofReal_mul]
      rw [hcongr, h]
      congr 1
      simp only [Complex.ofReal_zero, mul_zero, NNReal.coe_one, Complex.ofReal_one,
        one_mul, Complex.ofReal_mul, mul_pow]
      have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast Real.sq_sqrt zero_le_two
      rw [hsq]; ring
    rw [Finset.prod_congr rfl fun p _ ↦ hcf p, ← Complex.exp_sum, Finset.sum_neg_distrib]
    congr 1; congr 1
    rw [← Complex.ofReal_pow, norm_sq_symMat_eq_sum_sq Θ, Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ (Complex.ofReal_pow _ 2).symm
  have h2 : charFun (unscaledGoeSym d) Θ = Complex.exp (-(‖Θ‖ : ℂ) ^ 2) := by
    rw [unscaledGoeSym, charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    have hsm : (∫ x : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
          Complex.exp ((⟪Real.sqrt 2 • x, Θ⟫ : ℝ) * Complex.I)
        ∂stdGaussian (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ))) =
        charFun (stdGaussian (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)))
          (Real.sqrt 2 • Θ) := by
      rw [charFun_apply]
      congr 1; funext x
      rw [real_inner_smul_left, real_inner_smul_right]
    rw [hsm, charFun_stdGaussian]
    congr 1
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), Complex.ofReal_mul, mul_pow]
    have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      exact_mod_cast Real.sq_sqrt zero_le_two
    rw [hsq]
    ring
  rw [h1, h2]

private lemma map_coe_unscaledGoeSym (d : ℕ) :
    (unscaledGoeSym d).map
        (Subtype.val :
          selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ) =
      unscaledGoeLaw d := by
  rw [← map_symGinibre_ginibreReal_eq_unscaledGoeSym,
    Measure.map_map measurable_subtype_coe (measurable_symGinibre d),
    ← (hasLaw_symmetrize_ginibreReal d).map_eq]
  rfl

private def unscaledGoeLogPDF (d : ℕ)
    (H : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : ℝ :=
  -((d : ℝ) * ((d : ℝ) + 3) / 4) * Real.log 2 -
    ((d : ℝ) * ((d : ℝ) + 1) / 4) * Real.log π -
    (1 / 4) * ((H : Matrix (Fin d) (Fin d) ℝ) ^ 2).trace

private lemma unscaledGoeSym_eq_withDensity_exp (d : ℕ) :
    unscaledGoeSym d =
      (symmetricLebesgue d).withDensity fun H ↦
        ENNReal.ofReal (Real.exp (unscaledGoeLogPDF d H)) := by
  have hc : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
  have hfinrank :
      (Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : ℝ) =
        (d : ℝ) * ((d : ℝ) + 1) / 2 := by
    rw [finrank_symmetricMatrix,
      Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_succ_self d)) (by norm_num)]
    push_cast; ring
  rw [unscaledGoeSym,
    map_smul_stdGaussian_eq_withDensity_norm
      (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) hc,
    volume_symmetricMatrix_eq_smul_symmetricLebesgue, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae (ae_of_all _ fun H ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (Real.rpow_nonneg zero_le_two _)]
  congr 1
  rw [Real.sq_sqrt zero_le_two, hfinrank, selfAdjoint.norm_sq_eq_trace_sq]
  have h4π : (2 : ℝ) * π * 2 = 4 * π := by ring
  rw [h4π, Real.rpow_def_of_pos zero_lt_two, Real.rpow_def_of_pos (by positivity : (0 : ℝ) < 4 * π),
    ← Real.exp_add, ← Real.exp_add,
    show (4 : ℝ) * π = (2 : ℝ) ^ (2 : ℕ) * π by norm_num,
    Real.log_mul (by norm_num) Real.pi_pos.ne', Real.log_pow]
  congr 1
  dsimp only [unscaledGoeLogPDF]
  push_cast
  ring

private def symRescaleEquiv (n d : ℕ) (hn : 0 < n) :
    selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ≃ᵐ
      selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) where
  toFun A := (Real.sqrt (n : ℝ))⁻¹ • (A - (n : ℝ) • symOne d)
  invFun H := (n : ℝ) • symOne d + Real.sqrt (n : ℝ) • H
  left_inv A := by
    dsimp only
    have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    rw [smul_smul, mul_inv_cancel₀ hs, one_smul, add_sub_cancel]
  right_inv H := by
    dsimp only
    have hs : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
    rw [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hs, one_smul]
  measurable_toFun := by
    dsimp only [Equiv.coe_fn_mk]
    exact (continuous_const_smul (Real.sqrt (n : ℝ))⁻¹).measurable.comp
      (continuous_sub_right ((n : ℝ) • symOne d)).measurable
  measurable_invFun := by
    dsimp only [Equiv.coe_fn_symm_mk]
    exact (continuous_const_add ((n : ℝ) • symOne d)).measurable.comp
      (continuous_const_smul (Real.sqrt (n : ℝ))).measurable

private def shiftedGoeLogPDF (n d : ℕ)
    (A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : ℝ :=
  -((d : ℝ) * ((d : ℝ) + 1) / 4) * Real.log (n : ℝ) -
    ((d : ℝ) * ((d : ℝ) + 3) / 4) * Real.log 2 -
    ((d : ℝ) * ((d : ℝ) + 1) / 4) * Real.log π -
    (1 / (4 * (n : ℝ))) * (((A : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • 1) ^ 2).trace

private lemma map_symRescaleEquiv_symm_unscaledGoeSym {n d : ℕ} (hn : 0 < n) :
    (unscaledGoeSym d).map (symRescaleEquiv n d hn).symm =
      (symmetricLebesgue d).withDensity fun A ↦
        ENNReal.ofReal (Real.exp (shiftedGoeLogPDF n d A)) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hs_pos : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.mpr hn_pos
  have hfinrank :
      (Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) : ℝ) =
        (d : ℝ) * ((d : ℝ) + 1) / 2 := by
    rw [finrank_symmetricMatrix,
      Nat.cast_div (even_iff_two_dvd.mp (Nat.even_mul_succ_self d)) (by norm_num)]
    push_cast; ring
  have hmap_leb : (symmetricLebesgue d).map (symRescaleEquiv n d hn).symm =
      ENNReal.ofReal
        ((Real.sqrt (n : ℝ) ^
          Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)))⁻¹) •
        symmetricLebesgue d := by
    have hcomp : ((symRescaleEquiv n d hn).symm :
          selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) →
            selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) =
        (fun y ↦ (n : ℝ) • symOne d + y) ∘ (Real.sqrt (n : ℝ) • ·) := by
      funext H; simp [symRescaleEquiv]
    rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop),
      Measure.map_addHaar_smul (μ := symmetricLebesgue d) hs_pos.ne',
      Measure.map_smul _ (by fun_prop),
      (measurePreserving_add_left (symmetricLebesgue d) ((n : ℝ) • symOne d)).map_eq,
      abs_of_pos (inv_pos.mpr (pow_pos hs_pos _))]
  rw [unscaledGoeSym_eq_withDensity_exp, MeasurableEquiv.map_withDensity,
    MeasurableEquiv.symm_symm, hmap_leb, withDensity_smul_measure,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  refine withDensity_congr_ae (ae_of_all _ fun A ↦ ?_)
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (pow_nonneg hs_pos.le _))]
  congr 1
  have hpow : (Real.sqrt (n : ℝ) ^
        Module.finrank ℝ (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)))⁻¹ =
      Real.exp (-((d : ℝ) * ((d : ℝ) + 1) / 4) * Real.log (n : ℝ)) := by
    rw [← Real.rpow_natCast, hfinrank, ← Real.rpow_neg hs_pos.le,
      Real.rpow_def_of_pos hs_pos, Real.log_sqrt hn_pos.le]
    congr 1; ring
  have htr : ((symRescaleEquiv n d hn A : Matrix (Fin d) (Fin d) ℝ) ^ 2).trace =
      (n : ℝ)⁻¹ * (((A : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • 1) ^ 2).trace := by
    have hcoe : (symRescaleEquiv n d hn A : Matrix (Fin d) (Fin d) ℝ) =
        (Real.sqrt (n : ℝ))⁻¹ • ((A : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • 1) := by
      simp [symRescaleEquiv, symOne]
    rw [hcoe, sq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← sq, inv_pow,
      Real.sq_sqrt hn_pos.le, Matrix.trace_smul, smul_eq_mul, sq]
  rw [hpow, ← Real.exp_add]
  congr 1
  dsimp only [unscaledGoeLogPDF, shiftedGoeLogPDF]
  rw [htr]
  field_simp [hn_pos.ne']
  ring

/-! ### 2. Wishart Moments and Logarithmic Determinant Upper Bound -/

private lemma integrable_log_det_nonsingularWishartMeasure {n d : ℕ} (hd : 1 ≤ d)
    (hn : 2 * d + 2 ≤ n) :
    Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det))
      (nonsingularWishartMeasure (n : ℝ) 1) := by
  have hd_pos : 0 < d := hd
  have hn_gt : (d : ℝ) - 1 < (n : ℝ) := by
    have : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : d ≤ n)
    linarith
  have hhalf_pos : -(((n : ℝ) - (d : ℝ) + 1) / 2) < (1 / 2 : ℝ) := by
    have : (2 * d + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hhalf_neg : -(((n : ℝ) - (d : ℝ) + 1) / 2) < (-1 / 2 : ℝ) := by
    have : (2 * d + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hpos_int : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (A : Matrix (Fin d) (Fin d) ℝ).det ^ (1 / 2 : ℝ))
      (nonsingularWishartMeasure (n : ℝ) 1) :=
    (integrable_rpow_det_nonsingularWishartMeasure_iff hd_pos Matrix.PosDef.one hn_gt _).mpr
      hhalf_pos
  have hneg_int : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (A : Matrix (Fin d) (Fin d) ℝ).det ^ (-1 / 2 : ℝ))
      (nonsingularWishartMeasure (n : ℝ) 1) :=
    (integrable_rpow_det_nonsingularWishartMeasure_iff hd_pos Matrix.PosDef.one hn_gt _).mpr
      hhalf_neg
  have hdom : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        2 * ((A : Matrix (Fin d) (Fin d) ℝ).det ^ (1 / 2 : ℝ) +
          (A : Matrix (Fin d) (Fin d) ℝ).det ^ (-1 / 2 : ℝ)))
      (nonsingularWishartMeasure (n : ℝ) 1) :=
    (hpos_int.add hneg_int).const_mul 2
  have hmeas_log : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det) :=
    Real.measurable_log.comp (continuous_id.matrix_det.measurable.comp
      continuous_subtype_val.measurable)
  refine hdom.mono' hmeas_log.aestronglyMeasurable ?_
  filter_upwards [ae_posDef_nonsingularWishartMeasure (n : ℝ)
    (1 : Matrix (Fin d) (Fin d) ℝ)] with A hA
  have ht : 0 < (A : Matrix (Fin d) (Fin d) ℝ).det := hA.det_pos
  rw [Real.norm_eq_abs, abs_le]
  have h1 : Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det) ≤
      2 * (A : Matrix (Fin d) (Fin d) ℝ).det ^ (1 / 2 : ℝ) := by
    have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (1 / 2 : ℝ))
    rw [Real.log_rpow ht] at hl
    linarith
  have h2 : -Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det) ≤
      2 * (A : Matrix (Fin d) (Fin d) ℝ).det ^ (-1 / 2 : ℝ) := by
    have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht (-1 / 2 : ℝ))
    rw [Real.log_rpow ht] at hl
    linarith
  have hp1 : 0 ≤ (A : Matrix (Fin d) (Fin d) ℝ).det ^ (1 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  have hp2 : 0 ≤ (A : Matrix (Fin d) (Fin d) ℝ).det ^ (-1 / 2 : ℝ) := Real.rpow_nonneg ht.le _
  constructor <;> linarith

private lemma tendsto_finset_sum_real {α ι : Type*} {l : Filter α} (s : Finset ι)
    {f : ι → α → ℝ} {a : ι → ℝ} (h : ∀ i ∈ s, Tendsto (f i) l (𝓝 (a i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, a i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

private lemma integral_log_det_nonsingularWishartMeasure_le {n d : ℕ} (hd : 1 ≤ d)
    (hn : 2 * d + 2 ≤ n) :
    ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
        Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det)
      ∂nonsingularWishartMeasure (n : ℝ) 1 ≤
      (d : ℝ) * Real.log 2 + ∑ i : Fin d, Real.digamma (((n : ℝ) - (i.1 : ℝ)) / 2) := by
  have hd_le_n : d ≤ n := by omega
  have hn_gt : (d : ℝ) - 1 < (n : ℝ) := by
    have : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le_n
    linarith
  have hprob : IsProbabilityMeasure (nonsingularWishartMeasure (n : ℝ)
      (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [← wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hd_le_n]
    infer_instance
  have hlog_int := integrable_log_det_nonsingularWishartMeasure hd hn
  let rhs : ℝ → ℝ := fun q ↦
    (d : ℝ) * Real.log 2 +
      ∑ i : Fin d, (Real.log (Real.Gamma (((n : ℝ) - (i.1 : ℝ)) / 2 + q)) -
        Real.log (Real.Gamma (((n : ℝ) - (i.1 : ℝ)) / 2))) / q
  have hbound : ∀ᶠ q : ℝ in 𝓝[>] (0 : ℝ),
      ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
          Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det)
        ∂nonsingularWishartMeasure (n : ℝ) 1 ≤ rhs q := by
    filter_upwards [self_mem_nhdsWithin] with q (hq : 0 < q)
    have hq_dom : -(((n : ℝ) - (d : ℝ) + 1) / 2) < q := by
      have : (2 * d + 2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hrpow_int : Integrable
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          (A : Matrix (Fin d) (Fin d) ℝ).det ^ q)
        (nonsingularWishartMeasure (n : ℝ) 1) :=
      (integrable_rpow_det_nonsingularWishartMeasure_iff hd Matrix.PosDef.one hn_gt q).mpr hq_dom
    set c : ℝ := ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
      (A : Matrix (Fin d) (Fin d) ℝ).det ^ q ∂nonsingularWishartMeasure (n : ℝ) 1
    have hc_eq : c = (2 : ℝ) ^ ((d : ℝ) * q) *
        multivariateGamma d ((n : ℝ) / 2 + q) / multivariateGamma d ((n : ℝ) / 2) := by
      simpa [c] using integral_rpow_det_nonsingularWishartMeasure Matrix.PosDef.one hn_gt hq_dom
    have hmg_pos : 0 < multivariateGamma d ((n : ℝ) / 2) :=
      multivariateGamma_pos (by linarith)
    have hmgq_pos : 0 < multivariateGamma d ((n : ℝ) / 2 + q) :=
      multivariateGamma_pos (by linarith)
    have hc_pos : 0 < c := by rw [hc_eq]; positivity
    have hae_le : ∀ᵐ A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)
        ∂nonsingularWishartMeasure (n : ℝ) 1,
        q * Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det) - Real.log c ≤
          (A : Matrix (Fin d) (Fin d) ℝ).det ^ q / c - 1 := by
      filter_upwards [ae_posDef_nonsingularWishartMeasure (n : ℝ)
        (1 : Matrix (Fin d) (Fin d) ℝ)] with A hA
      have hratio_pos : 0 < (A : Matrix (Fin d) (Fin d) ℝ).det ^ q / c :=
        div_pos (Real.rpow_pos_of_pos hA.det_pos q) hc_pos
      have hl := Real.log_le_sub_one_of_pos hratio_pos
      rw [Real.log_div (Real.rpow_pos_of_pos hA.det_pos q).ne' hc_pos.ne',
        Real.log_rpow hA.det_pos] at hl
      exact hl
    have h1_int : Integrable
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          q * Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det) - Real.log c)
        (nonsingularWishartMeasure (n : ℝ) 1) :=
      (hlog_int.const_mul q).sub (integrable_const _)
    have h2_int : Integrable
        (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
          (A : Matrix (Fin d) (Fin d) ℝ).det ^ q / c - 1)
        (nonsingularWishartMeasure (n : ℝ) 1) :=
      (hrpow_int.div_const c).sub (integrable_const _)
    have hint_le := integral_mono_ae h1_int h2_int hae_le
    rw [integral_sub (hlog_int.const_mul q) (integrable_const _), integral_const_mul,
      integral_const, probReal_univ, smul_eq_mul, one_mul,
      integral_sub (hrpow_int.div_const c) (integrable_const _), integral_div,
      integral_const, probReal_univ, smul_eq_mul, one_mul, div_self hc_pos.ne', sub_self] at hint_le
    have hlogc : Real.log c = (d : ℝ) * q * Real.log 2 +
        ∑ i : Fin d, (Real.log (Real.Gamma (((n : ℝ) - (i.1 : ℝ)) / 2 + q)) -
          Real.log (Real.Gamma (((n : ℝ) - (i.1 : ℝ)) / 2))) := by
      have hratio : multivariateGamma d ((n : ℝ) / 2 + q) / multivariateGamma d ((n : ℝ) / 2) =
          ∏ i : Fin d, Real.Gamma (((n : ℝ) - (i.1 : ℝ)) / 2 + q) /
            Real.Gamma (((n : ℝ) - (i.1 : ℝ)) / 2) := by
        rw [multivariateGamma_div_multivariateGamma]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        congr 2 <;> ring
      rw [hc_eq, mul_div_assoc, Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne'
          (div_pos hmgq_pos hmg_pos).ne',
        Real.log_rpow two_pos, hratio, Real.log_prod]
      · congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hi : (i.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast i.2
        exact Real.log_div (Real.Gamma_pos_of_pos (by linarith)).ne'
          (Real.Gamma_pos_of_pos (by linarith)).ne'
      · intro i _
        have hi : (i.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast i.2
        exact (div_pos (Real.Gamma_pos_of_pos (by linarith))
          (Real.Gamma_pos_of_pos (by linarith))).ne'
    have hdiv : (∫ A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
        Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det)
        ∂nonsingularWishartMeasure (n : ℝ) 1) ≤ Real.log c / q := by
      rw [le_div_iff₀ hq, mul_comm]; linarith
    refine hdiv.trans_eq ?_
    rw [hlogc, add_div, Finset.sum_div]
    dsimp only [rhs]
    congr 1
    field_simp [hq.ne']
  have htend : Tendsto rhs (𝓝[>] (0 : ℝ))
      (𝓝 ((d : ℝ) * Real.log 2 + ∑ i : Fin d, Real.digamma (((n : ℝ) - (i.1 : ℝ)) / 2))) := by
    refine tendsto_const_nhds.add (tendsto_finset_sum_real Finset.univ fun i _ ↦ ?_)
    have hi : (i.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast i.2
    have hreg : ∀ m : ℕ, ((n : ℝ) - (i.1 : ℝ)) / 2 ≠ -(m : ℝ) := fun m ↦ by
      have : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
      linarith
    have hd_gam := (Real.hasDerivAt_log_Gamma hreg).tendsto_slope_zero_right
    refine hd_gam.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with q (_ : 0 < q)
    simp only [Function.comp_apply, smul_eq_mul, div_eq_inv_mul]
  exact ge_of_tendsto htend hbound

private lemma integral_trace_sq_sub_nonsingularWishartMeasure {n d : ℕ} (hd : d ≤ n) :
    ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
        (((A : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • 1) ^ 2).trace
      ∂nonsingularWishartMeasure (n : ℝ) 1 =
      (n : ℝ) * (d : ℝ) * ((d : ℝ) + 1) := by
  have hn_gt : (d : ℝ) - 1 < (n : ℝ) := by
    have : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd
    linarith
  have hprob : IsProbabilityMeasure (nonsingularWishartMeasure (n : ℝ)
      (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [← wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hd]
    infer_instance
  have hmem2 : MemLp (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦ A) 2
      (nonsingularWishartMeasure (n : ℝ) 1) := by
    exact_mod_cast memLp_id_nonsingularWishartMeasure (1 : Matrix (Fin d) (Fin d) ℝ) (n : ℝ) 2
  have hentry_mem2 : ∀ i j : Fin d,
      MemLp (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (A : Matrix (Fin d) (Fin d) ℝ) i j) 2
        (nonsingularWishartMeasure (n : ℝ) 1) := fun i j ↦ by
    let L : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ (A : Matrix (Fin d) (Fin d) ℝ) i j
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl }
    exact L.comp_memLp' hmem2
  have htr_eq : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      (((A : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • 1) ^ 2).trace) =
      fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        ∑ i : Fin d, ∑ j : Fin d,
          ((A : Matrix (Fin d) (Fin d) ℝ) i j -
            (n : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2 := by
    funext A
    simp only [sq, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sym_coe_apply_comm A i j, show (1 : Matrix (Fin d) (Fin d) ℝ) j i =
      (1 : Matrix (Fin d) (Fin d) ℝ) i j by
      by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]]
  have hsq_int : ∀ i j : Fin d,
      Integrable (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        ((A : Matrix (Fin d) (Fin d) ℝ) i j -
          (n : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2)
        (nonsingularWishartMeasure (n : ℝ) 1) := fun i j ↦
    ((hentry_mem2 i j).sub (memLp_const _)).integrable_sq
  rw [htr_eq, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hsq_int i j]
  have hterm : ∀ i j : Fin d,
      ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
          ((A : Matrix (Fin d) (Fin d) ℝ) i j -
            (n : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2
        ∂nonsingularWishartMeasure (n : ℝ) 1 =
      (n : ℝ) * ((1 : Matrix (Fin d) (Fin d) ℝ) i i * (1 : Matrix (Fin d) (Fin d) ℝ) j j +
        (1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) j i) := by
    intro i j
    have hcov := covariance_coe_apply_nonsingularWishartMeasure Matrix.PosDef.one hn_gt i j i j
    have hmean := integral_coe_apply_nonsingularWishartMeasure Matrix.PosDef.one hn_gt i j
    rw [covariance_self (hentry_mem2 i j).aemeasurable,
      variance_eq_integral (hentry_mem2 i j).aemeasurable, hmean] at hcov
    exact hcov
  calc ∑ i : Fin d, ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ), ∑ j : Fin d,
          ((A : Matrix (Fin d) (Fin d) ℝ) i j -
            (n : ℝ) * (1 : Matrix (Fin d) (Fin d) ℝ) i j) ^ 2
        ∂nonsingularWishartMeasure (n : ℝ) 1
      = ∑ i : Fin d, ∑ j : Fin d,
          (n : ℝ) * ((1 : Matrix (Fin d) (Fin d) ℝ) i i * (1 : Matrix (Fin d) (Fin d) ℝ) j j +
            (1 : Matrix (Fin d) (Fin d) ℝ) i j * (1 : Matrix (Fin d) (Fin d) ℝ) j i) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [integral_finsetSum _ fun j _ ↦ hsq_int i j]
        exact Finset.sum_congr rfl fun j _ ↦ hterm i j
    _ = (n : ℝ) * ∑ i : Fin d, ∑ j : Fin d,
          (1 + if i = j then (1 : ℝ) else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        by_cases h : i = j <;> simp [Matrix.one_apply, h, eq_comm]
    _ = (n : ℝ) * (d : ℝ) * ((d : ℝ) + 1) := by
        simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        ring

/-! ### 3. Stirling, Digamma, and Elementary Algebraic Bounds -/

private lemma abs_log_Gamma_sub_stirling_real_le {x : ℝ} (hx : 0 < x) :
    |Real.log (Real.Gamma x) - ((x - 1 / 2) * Real.log x - x + Real.log (2 * π) / 2)| ≤
      2 / x := by
  have h := TauCeti.abs_log_norm_Gamma_sub_stirling_le (s := (x : ℂ)) (δ := π / 2)
    (half_pos Real.pi_pos) (half_lt_self Real.pi_pos)
    (by simp [Complex.arg_ofReal_of_nonneg hx.le, Real.pi_pos.le])
    (Complex.ofReal_ne_zero.mpr hx.ne')
  have hgam : ‖Complex.Gamma (x : ℂ)‖ = Real.Gamma x := by
    rw [Complex.Gamma_ofReal, Complex.norm_real, Real.norm_of_nonneg (Real.Gamma_pos_of_pos hx).le]
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  simpa only [hgam, hnorm, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Real.cos_pi_div_two, one_pow, one_mul] using h

private lemma abs_digamma_sub_log_add_inv_two_mul_real_le {x : ℝ} (hx : 0 < x) :
    |Real.digamma x - Real.log x + (2 * x)⁻¹| ≤ 2 / x ^ 2 := by
  have h := Complex.norm_digamma_sub_log_add_inv_two_mul_le_of_abs_arg_le
    (s := (x : ℂ)) (δ := π / 2) (half_pos Real.pi_pos) (half_lt_self Real.pi_pos)
    (by simp [Complex.arg_ofReal_of_nonneg hx.le, Real.pi_pos.le])
  have hnorm : ‖(x : ℂ)‖ = x := by
    rw [Complex.norm_real, Real.norm_of_nonneg hx.le]
  have hlog : Complex.log (x : ℂ) = (Real.log x : ℂ) := (Complex.ofReal_log hx.le).symm
  have hcast : Complex.digamma (x : ℂ) - Complex.log (x : ℂ) + (2 * (x : ℂ))⁻¹ =
      ((Real.digamma x - Real.log x + (2 * x)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.digamma_ofReal, hlog]
    push_cast
    rfl
  rw [hcast, Complex.norm_real, Real.norm_eq_abs, hnorm, Real.cos_pi_div_two] at h
  simpa using h

private lemma neg_log_one_sub_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu : u ≤ 1 / 2) :
    -Real.log (1 - u) ≤ 2 * u := by
  have h1u : 0 < 1 - u := by linarith
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr h1u)
  rw [Real.log_inv] at h
  have h2 : (1 - u)⁻¹ - 1 ≤ 2 * u := by
    rw [sub_le_iff_le_add, inv_le_iff_one_le_mul₀ h1u]
    nlinarith
  exact h.trans h2

private lemma sum_fin_cast (d : ℕ) :
    ∑ i : Fin d, (i.1 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  induction d with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih]
    push_cast
    ring

private lemma wishart_kl_term_bound {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 2 ≤ n) (i : Fin d) :
    (((n : ℝ) - (d : ℝ) - 1) / 2) * Real.digamma (((n : ℝ) - (i.1 : ℝ)) / 2) -
      Real.log (Real.Gamma (((n : ℝ) - (i.1 : ℝ)) / 2)) ≤
    -((d : ℝ) - (i.1 : ℝ)) / 2 * Real.log (n : ℝ) +
      ((d : ℝ) - 1 - (i.1 : ℝ)) / 2 * Real.log 2 -
      (1 / 2) * Real.log π +
      ((n : ℝ) - (i.1 : ℝ)) / 2 - 1 / 2 +
      19 * (d : ℝ) ^ 2 / (n : ℝ) := by
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hn_ge : 2 * (d : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith
  have hcoeff_pos : 0 < ((n : ℝ) - (d : ℝ) - 1) / 2 := by linarith
  have hi0 : (0 : ℝ) ≤ (i.1 : ℝ) := Nat.cast_nonneg i.1
  have hi_le : (i.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast i.2
  set m : ℝ := (n : ℝ) - (i.1 : ℝ)
  have hm_half : (n : ℝ) / 2 ≤ m := by dsimp only [m]; linarith
  have hm_pos : 0 < m := by linarith
  have hm_ne : m ≠ 0 := hm_pos.ne'
  have hx_pos : 0 < m / 2 := half_pos hm_pos
  have hpsi := (abs_le.mp (abs_digamma_sub_log_add_inv_two_mul_real_le hx_pos)).2
  have hst := (abs_le.mp (abs_log_Gamma_sub_stirling_real_le hx_pos)).1
  have hlog_half : Real.log (m / 2) = Real.log m - Real.log 2 :=
    Real.log_div hm_ne two_ne_zero
  have hlog_2pi : Real.log (2 * π) = Real.log 2 + Real.log π :=
    Real.log_mul two_ne_zero Real.pi_pos.ne'
  have hlog_m : Real.log m = Real.log (n : ℝ) + Real.log (1 - (i.1 : ℝ) / (n : ℝ)) := by
    have hm_eq : m = (n : ℝ) * (1 - (i.1 : ℝ) / (n : ℝ)) := by
      dsimp only [m]; field_simp [hn_pos.ne']
    rw [hm_eq, Real.log_mul hn_pos.ne' (by
      have : (i.1 : ℝ) / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
      linarith)]
  have hpsi_le : Real.digamma (m / 2) ≤
      Real.log m - Real.log 2 - 1 / m + 8 / m ^ 2 := by
    rw [hlog_half] at hpsi
    have h1 : (2 * (m / 2))⁻¹ = 1 / m := by field_simp [hm_ne]
    have h2 : 2 / (m / 2) ^ 2 = 8 / m ^ 2 := by field_simp [hm_ne]; ring
    linarith
  have hst_le : -Real.log (Real.Gamma (m / 2)) ≤
      -((m - 1) / 2) * (Real.log m - Real.log 2) + m / 2 -
        (1 / 2) * Real.log 2 - (1 / 2) * Real.log π + 4 / m := by
    rw [hlog_half, hlog_2pi] at hst
    have h1 : 2 / (m / 2) = 4 / m := by field_simp [hm_ne]; ring
    linarith
  have hcomb : (((n : ℝ) - (d : ℝ) - 1) / 2) * Real.digamma (m / 2) -
      Real.log (Real.Gamma (m / 2)) ≤
      -(((d : ℝ) - (i.1 : ℝ)) / 2) * Real.log m +
        (((d : ℝ) - 1 - (i.1 : ℝ)) / 2) * Real.log 2 -
        (1 / 2) * Real.log π + m / 2 - 1 / 2 +
        (((d : ℝ) + 1 - (i.1 : ℝ)) / (2 * m) +
          (((n : ℝ) - (d : ℝ) - 1) / 2) * (8 / m ^ 2) + 4 / m) := by
    have hmul := mul_le_mul_of_nonneg_left hpsi_le hcoeff_pos.le
    have hfrac : -(((n : ℝ) - (d : ℝ) - 1) / 2) * (1 / m) =
        -(1 / 2) + ((d : ℝ) + 1 - (i.1 : ℝ)) / (2 * m) := by
      have hm_sub : (n : ℝ) - (d : ℝ) - 1 = m - ((d : ℝ) + 1 - (i.1 : ℝ)) := by
        dsimp only [m]; ring
      rw [hm_sub]
      field_simp [hm_ne]
      ring
    have hcoeff_m : ((n : ℝ) - (d : ℝ) - 1) / 2 - (m - 1) / 2 = -(((d : ℝ) - (i.1 : ℝ)) / 2) := by
      dsimp only [m]; ring
    have hcoeff_2 : -(((n : ℝ) - (d : ℝ) - 1) / 2) + (m - 1) / 2 - 1 / 2 =
        ((d : ℝ) - 1 - (i.1 : ℝ)) / 2 := by
      dsimp only [m]; ring
    linarith [hmul, hst_le, hfrac, hcoeff_m, hcoeff_2]
  have hlog_rem : -(((d : ℝ) - (i.1 : ℝ)) / 2) * Real.log (1 - (i.1 : ℝ) / (n : ℝ)) ≤
      (d : ℝ) ^ 2 / (n : ℝ) := by
    have hu_le : (i.1 : ℝ) / (n : ℝ) ≤ 1 / 2 := (div_le_iff₀ hn_pos).mpr (by linarith)
    have hnl := neg_log_one_sub_le_two_mul (div_nonneg hi0 hn_pos.le) hu_le
    have hdi_nn : 0 ≤ ((d : ℝ) - (i.1 : ℝ)) / 2 := div_nonneg (by linarith) zero_le_two
    calc -(((d : ℝ) - (i.1 : ℝ)) / 2) * Real.log (1 - (i.1 : ℝ) / (n : ℝ))
        = (((d : ℝ) - (i.1 : ℝ)) / 2) * (-Real.log (1 - (i.1 : ℝ) / (n : ℝ))) := by ring
      _ ≤ (((d : ℝ) - (i.1 : ℝ)) / 2) * (2 * ((i.1 : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left hnl hdi_nn
      _ = ((d : ℝ) - (i.1 : ℝ)) * (i.1 : ℝ) / (n : ℝ) := by ring
      _ ≤ (d : ℝ) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  have hrem1 : ((d : ℝ) + 1 - (i.1 : ℝ)) / (2 * m) ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) := by
    calc ((d : ℝ) + 1 - (i.1 : ℝ)) / (2 * m)
        ≤ (2 * (d : ℝ)) / (2 * ((n : ℝ) / 2)) :=
          div_le_div₀ (by positivity) (by linarith) (by positivity) (by linarith)
      _ = 2 * (d : ℝ) / (n : ℝ) := by ring
      _ ≤ 2 * (d : ℝ) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  have hrem2 : (((n : ℝ) - (d : ℝ) - 1) / 2) * (8 / m ^ 2) ≤ 8 * (d : ℝ) ^ 2 / (n : ℝ) := by
    have hnm : (n : ℝ) - (d : ℝ) - 1 ≤ m := by dsimp only [m]; linarith
    calc (((n : ℝ) - (d : ℝ) - 1) / 2) * (8 / m ^ 2)
        ≤ (m / 2) * (8 / m ^ 2) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 4 / m := by field_simp [hm_ne]; ring
      _ ≤ 4 / ((n : ℝ) / 2) := div_le_div_of_nonneg_left (by norm_num) (half_pos hn_pos) hm_half
      _ = 8 / (n : ℝ) := by ring
      _ ≤ 8 * (d : ℝ) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  have hrem3 : 4 / m ≤ 8 * (d : ℝ) ^ 2 / (n : ℝ) := by
    calc 4 / m ≤ 4 / ((n : ℝ) / 2) :=
          div_le_div_of_nonneg_left (by norm_num) (half_pos hn_pos) hm_half
      _ = 8 / (n : ℝ) := by ring
      _ ≤ 8 * (d : ℝ) ^ 2 / (n : ℝ) := div_le_div_of_nonneg_right (by nlinarith) hn_pos.le
  rw [hlog_m] at hcomb
  have hexpand : -(((d : ℝ) - (i.1 : ℝ)) / 2) *
        (Real.log (n : ℝ) + Real.log (1 - (i.1 : ℝ) / (n : ℝ))) =
      -((d : ℝ) - (i.1 : ℝ)) / 2 * Real.log (n : ℝ) +
        (-(((d : ℝ) - (i.1 : ℝ)) / 2) * Real.log (1 - (i.1 : ℝ) / (n : ℝ))) := by ring
  rw [hexpand] at hcomb
  have h19 : (d : ℝ) ^ 2 / (n : ℝ) + 2 * (d : ℝ) ^ 2 / (n : ℝ) + 8 * (d : ℝ) ^ 2 / (n : ℝ) +
      8 * (d : ℝ) ^ 2 / (n : ℝ) = 19 * (d : ℝ) ^ 2 / (n : ℝ) := by ring
  linarith [hcomb, hlog_rem, hrem1, hrem2, hrem3, h19]

private lemma wishart_kl_algebra_bound {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 2 ≤ n) :
    (((n : ℝ) - (d : ℝ) - 1) / 2) *
        ((d : ℝ) * Real.log 2 + ∑ i : Fin d, Real.digamma (((n : ℝ) - (i.1 : ℝ)) / 2)) -
      (1 / 2) * ((n : ℝ) * (d : ℝ)) +
      (1 / (4 * (n : ℝ))) * ((n : ℝ) * (d : ℝ) * ((d : ℝ) + 1)) -
      ((n : ℝ) * (d : ℝ) / 2) * Real.log 2 -
      Real.log (multivariateGamma d ((n : ℝ) / 2)) +
      ((d : ℝ) * ((d : ℝ) + 1) / 4) * Real.log (n : ℝ) +
      ((d : ℝ) * ((d : ℝ) + 3) / 4) * Real.log 2 +
      ((d : ℝ) * ((d : ℝ) + 1) / 4) * Real.log π ≤
      19 * (d : ℝ) ^ 3 / (n : ℝ) := by
  have hn_ge : 2 * (d : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn_pos : (0 : ℝ) < (n : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) d]
  have hlog_mg : Real.log (multivariateGamma d ((n : ℝ) / 2)) =
      ((d : ℝ) * ((d : ℝ) - 1) / 4) * Real.log π +
        ∑ i : Fin d, Real.log (Real.Gamma (((n : ℝ) - (i.1 : ℝ)) / 2)) := by
    rw [multivariateGamma_def,
      Real.log_mul (Real.rpow_pos_of_pos Real.pi_pos _).ne'
        (Finset.prod_pos fun i _ ↦ Real.Gamma_pos_of_pos (by
          have hi : (i.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast i.2
          linarith)).ne',
      Real.log_rpow Real.pi_pos, Real.log_prod]
    · congr 1
      refine Finset.sum_congr rfl fun i _ ↦ by congr 2; ring
    · intro i _
      have hi : (i.1 : ℝ) + 1 ≤ (d : ℝ) := by exact_mod_cast i.2
      exact (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsum_le : ∑ i : Fin d,
      ((((n : ℝ) - (d : ℝ) - 1) / 2) * Real.digamma (((n : ℝ) - (i.1 : ℝ)) / 2) -
        Real.log (Real.Gamma (((n : ℝ) - (i.1 : ℝ)) / 2))) ≤
      ∑ i : Fin d,
        (-((d : ℝ) - (i.1 : ℝ)) / 2 * Real.log (n : ℝ) +
          ((d : ℝ) - 1 - (i.1 : ℝ)) / 2 * Real.log 2 -
          (1 / 2) * Real.log π +
          ((n : ℝ) - (i.1 : ℝ)) / 2 - 1 / 2 +
          19 * (d : ℝ) ^ 2 / (n : ℝ)) :=
    Finset.sum_le_sum fun i _ ↦ wishart_kl_term_bound hd hn i
  have hsum_eval : ∑ i : Fin d,
        (-((d : ℝ) - (i.1 : ℝ)) / 2 * Real.log (n : ℝ) +
          ((d : ℝ) - 1 - (i.1 : ℝ)) / 2 * Real.log 2 -
          (1 / 2) * Real.log π +
          ((n : ℝ) - (i.1 : ℝ)) / 2 - 1 / 2 +
          19 * (d : ℝ) ^ 2 / (n : ℝ)) =
      -((d : ℝ) * ((d : ℝ) + 1) / 4) * Real.log (n : ℝ) +
        ((d : ℝ) * ((d : ℝ) - 1) / 4) * Real.log 2 -
        ((d : ℝ) / 2) * Real.log π +
        (n : ℝ) * (d : ℝ) / 2 - (d : ℝ) * ((d : ℝ) - 1) / 4 - (d : ℝ) / 2 +
        19 * (d : ℝ) ^ 3 / (n : ℝ) := by
    have hsplit : ∀ i : Fin d,
        -((d : ℝ) - (i.1 : ℝ)) / 2 * Real.log (n : ℝ) +
          ((d : ℝ) - 1 - (i.1 : ℝ)) / 2 * Real.log 2 -
          (1 / 2) * Real.log π +
          ((n : ℝ) - (i.1 : ℝ)) / 2 - 1 / 2 +
          19 * (d : ℝ) ^ 2 / (n : ℝ) =
        ((-(d : ℝ) / 2 * Real.log (n : ℝ) + ((d : ℝ) - 1) / 2 * Real.log 2 -
            (1 / 2) * Real.log π + (n : ℝ) / 2 - 1 / 2 + 19 * (d : ℝ) ^ 2 / (n : ℝ)) +
          (Real.log (n : ℝ) / 2 - Real.log 2 / 2 - 1 / 2) * (i.1 : ℝ)) := fun i ↦ by ring
    simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.mul_sum, sum_fin_cast]
    ring
  rw [hsum_eval] at hsum_le
  rw [hlog_mg]
  have hsum_lhs : (((n : ℝ) - (d : ℝ) - 1) / 2) *
        (∑ i : Fin d, Real.digamma (((n : ℝ) - (i.1 : ℝ)) / 2)) -
      ∑ i : Fin d, Real.log (Real.Gamma (((n : ℝ) - (i.1 : ℝ)) / 2)) =
      ∑ i : Fin d, ((((n : ℝ) - (d : ℝ) - 1) / 2) * Real.digamma (((n : ℝ) - (i.1 : ℝ)) / 2) -
        Real.log (Real.Gamma (((n : ℝ) - (i.1 : ℝ)) / 2))) := by
    rw [Finset.mul_sum, Finset.sum_sub_distrib]
  have hsimp_n : (1 / (4 * (n : ℝ))) * ((n : ℝ) * (d : ℝ) * ((d : ℝ) + 1)) =
      (d : ℝ) * ((d : ℝ) + 1) / 4 := by
    field_simp [hn_pos.ne']
  rw [hsimp_n]
  linarith [hsum_le, hsum_lhs]

/-! ### 4. Quantitative KL Bound and Unconditional BDER / JL Wishart-to-GOE TV CLT -/

private lemma klDiv_wishart_shiftedGoe_le {n d : ℕ} (hd : 1 ≤ d) (hn : 2 * d + 2 ≤ n) :
    klDiv (nonsingularWishartMeasure (n : ℝ) (1 : Matrix (Fin d) (Fin d) ℝ))
        ((unscaledGoeSym d).map (symRescaleEquiv n d (by omega)).symm) ≠ ∞ ∧
      (klDiv (nonsingularWishartMeasure (n : ℝ) (1 : Matrix (Fin d) (Fin d) ℝ))
        ((unscaledGoeSym d).map (symRescaleEquiv n d (by omega)).symm)).toReal ≤
        19 * (d : ℝ) ^ 3 / (n : ℝ) := by
  have hd_le_n : d ≤ n := by omega
  have hn_pos_nat : 0 < n := by omega
  have hn_gt : (d : ℝ) - 1 < (n : ℝ) := by
    have : (d : ℝ) ≤ (n : ℝ) := by exact_mod_cast hd_le_n
    linarith
  set μW : Measure (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :=
    nonsingularWishartMeasure (n : ℝ) 1
  set μG : Measure (selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) :=
    (unscaledGoeSym d).map (symRescaleEquiv n d hn_pos_nat).symm
  have hprobW : IsProbabilityMeasure μW := by
    dsimp only [μW]
    rw [← wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hd_le_n]
    infer_instance
  have hprobG : IsProbabilityMeasure μG :=
    (Measure.isProbabilityMeasure_map_iff
      (symRescaleEquiv n d hn_pos_nat).symm.measurable.aemeasurable).mpr inferInstance
  have hμW_eq : μW = (symmetricLebesgue d).withDensity (nonsingularWishartPDF (n : ℝ) 1) :=
    nonsingularWishartMeasure_of_posDef Matrix.PosDef.one hn_gt
  have hμG_eq : μG = (symmetricLebesgue d).withDensity fun A ↦
      ENNReal.ofReal (Real.exp (shiftedGoeLogPDF n d A)) :=
    map_symRescaleEquiv_symm_unscaledGoeSym hn_pos_nat
  have hacW : μW ≪ symmetricLebesgue d := by
    rw [hμW_eq]; exact withDensity_absolutelyContinuous _ _
  have hmeas_g : Measurable (shiftedGoeLogPDF n d) := by
    unfold shiftedGoeLogPDF
    have htr : Measurable fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (((A : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • 1) ^ 2).trace := by
      have : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
            (((A : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • 1) ^ 2).trace) =
          fun A ↦ ‖A - (n : ℝ) • symOne d‖ ^ 2 := by
        funext A
        exact (selfAdjoint.norm_sq_eq_trace_sq (A - (n : ℝ) • symOne d)).symm
      rw [this]; fun_prop
    fun_prop
  have hac_leb_G : symmetricLebesgue d ≪ μG := by
    rw [hμG_eq]
    exact absolutelyContinuous_withDensity_ofReal (Real.measurable_exp.comp hmeas_g).aemeasurable
      (ae_of_all _ fun _ ↦ Real.exp_pos _)
  have hacWG : μW ≪ μG := hacW.trans hac_leb_G
  let wLog : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) → ℝ := fun A ↦
    (((n : ℝ) - (d : ℝ) - 1) / 2) * Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det) -
      (1 / 2) * (A : Matrix (Fin d) (Fin d) ℝ).trace -
      ((n : ℝ) * (d : ℝ) / 2) * Real.log 2 -
      Real.log (multivariateGamma d ((n : ℝ) / 2))
  have hllrW : llr μW (symmetricLebesgue d) =ᵐ[μW] wLog := by
    have hrn := hacW.ae_le (rnDeriv_nonsingularWishartMeasure Matrix.PosDef.one hn_gt)
    filter_upwards [hrn, ae_posDef_nonsingularWishartMeasure (n : ℝ)
      (1 : Matrix (Fin d) (Fin d) ℝ)] with A hA_rn hA_pd
    change Real.log ((μW.rnDeriv (symmetricLebesgue d) A).toReal) = wLog A
    dsimp only [μW]
    rw [hA_rn, toReal_nonsingularWishartPDF Matrix.PosDef.one hn_gt,
      nonsingularWishartPDFReal_of_posDef _ _ hA_pd]
    have hinv1 : (1 : Matrix (Fin d) (Fin d) ℝ)⁻¹ = 1 := by
      rw [← Matrix.mul_one (1⁻¹),
        Matrix.nonsing_inv_mul _ (by rw [Matrix.det_one]; exact isUnit_one)]
    simp only [hinv1, Matrix.one_mul, Matrix.det_one, Real.one_rpow, mul_one]
    have hmg_pos : 0 < multivariateGamma d ((n : ℝ) / 2) :=
      multivariateGamma_pos (by linarith)
    rw [Real.log_div (mul_pos (Real.rpow_pos_of_pos hA_pd.det_pos _) (Real.exp_pos _)).ne'
        (mul_pos (Real.rpow_pos_of_pos two_pos _) hmg_pos).ne',
      Real.log_mul (Real.rpow_pos_of_pos hA_pd.det_pos _).ne' (Real.exp_pos _).ne',
      Real.log_mul (Real.rpow_pos_of_pos two_pos _).ne' hmg_pos.ne',
      Real.log_rpow hA_pd.det_pos, Real.log_exp, Real.log_rpow two_pos]
    dsimp only [wLog]
    ring
  have hllrG : llr μG (symmetricLebesgue d) =ᵐ[μW] shiftedGoeLogPDF n d := by
    refine hacW.ae_le ?_
    rw [hμG_eq]
    exact TauCeti.llr_withDensity_exp hmeas_g.aemeasurable
  have hllr : llr μW μG =ᵐ[μW] fun A ↦ wLog A - shiftedGoeLogPDF n d A := by
    filter_upwards [TauCeti.llr_add_llr hacWG hacW, hllrW, hllrG] with A hch h1 h2
    change llr μW μG A + llr μG (symmetricLebesgue d) A = llr μW (symmetricLebesgue d) A at hch
    linarith
  have hlog_int : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det)) μW :=
    integrable_log_det_nonsingularWishartMeasure hd hn
  have htr_int : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (A : Matrix (Fin d) (Fin d) ℝ).trace) μW := by
    have hid := integrable_id_nonsingularWishartMeasure (1 : Matrix (Fin d) (Fin d) ℝ) (n : ℝ)
    let L : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) →L[ℝ] ℝ :=
      LinearMap.toContinuousLinearMap
        { toFun := fun A ↦ (A : Matrix (Fin d) (Fin d) ℝ).trace
          map_add' := fun A B ↦ Matrix.trace_add _ _
          map_smul' := fun c A ↦ Matrix.trace_smul c _ }
    exact L.integrable_comp hid
  have htrsq_int : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        (((A : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • 1) ^ 2).trace) μW := by
    have hmem2 : MemLp (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦ A) 2 μW := by
      exact_mod_cast memLp_id_nonsingularWishartMeasure (1 : Matrix (Fin d) (Fin d) ℝ) (n : ℝ) 2
    have hsq := (hmem2.sub (memLp_const ((n : ℝ) • symOne d))).integrable_norm_pow two_ne_zero
    refine hsq.congr (ae_of_all _ fun A ↦ ?_)
    exact selfAdjoint.norm_sq_eq_trace_sq (A - (n : ℝ) • symOne d)
  set Cconst : ℝ :=
    -((n : ℝ) * (d : ℝ) / 2) * Real.log 2 -
      Real.log (multivariateGamma d ((n : ℝ) / 2)) +
      ((d : ℝ) * ((d : ℝ) + 1) / 4) * Real.log (n : ℝ) +
      ((d : ℝ) * ((d : ℝ) + 3) / 4) * Real.log 2 +
      ((d : ℝ) * ((d : ℝ) + 1) / 4) * Real.log π
  have hdiff_eq : (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        wLog A - shiftedGoeLogPDF n d A) =
      fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        ((((n : ℝ) - (d : ℝ) - 1) / 2) * Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det) -
          (1 / 2) * (A : Matrix (Fin d) (Fin d) ℝ).trace) +
        ((1 / (4 * (n : ℝ))) * (((A : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • 1) ^ 2).trace +
          Cconst) := by
    funext A; dsimp only [wLog, shiftedGoeLogPDF, Cconst]; ring
  have h1_int : Integrable (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      (((n : ℝ) - (d : ℝ) - 1) / 2) * Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det)) μW :=
    hlog_int.const_mul _
  have h2_int : Integrable (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      (1 / 2) * (A : Matrix (Fin d) (Fin d) ℝ).trace) μW :=
    htr_int.const_mul _
  have h3_int : Integrable (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      (1 / (4 * (n : ℝ))) * (((A : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • 1) ^ 2).trace) μW :=
    htrsq_int.const_mul _
  have h12_int : Integrable (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      (((n : ℝ) - (d : ℝ) - 1) / 2) * Real.log ((A : Matrix (Fin d) (Fin d) ℝ).det) -
        (1 / 2) * (A : Matrix (Fin d) (Fin d) ℝ).trace) μW := h1_int.sub h2_int
  have h34_int : Integrable (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
      (1 / (4 * (n : ℝ))) * (((A : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • 1) ^ 2).trace +
        Cconst) μW := h3_int.add (integrable_const _)
  have hint_diff : Integrable
      (fun A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ↦
        wLog A - shiftedGoeLogPDF n d A) μW := by
    rw [hdiff_eq]; exact h12_int.add h34_int
  have hint_llr : Integrable (llr μW μG) μW := (integrable_congr hllr).mpr hint_diff
  refine ⟨klDiv_ne_top hacWG hint_llr, ?_⟩
  rw [toReal_klDiv_of_measure_eq hacWG (by simp), integral_congr_ae hllr, hdiff_eq,
    integral_add h12_int h34_int, integral_sub h1_int h2_int,
    integral_add h3_int (integrable_const _),
    integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hEtr : ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
      (A : Matrix (Fin d) (Fin d) ℝ).trace ∂μW = (n : ℝ) * (d : ℝ) := by
    have h := integral_trace_mul_nonsingularWishartMeasure Matrix.PosDef.one hn_gt (symOne d)
    simpa [μW, symOne, Matrix.trace_one] using h
  have hEtrsq : ∫ A : selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ),
      (((A : Matrix (Fin d) (Fin d) ℝ) - (n : ℝ) • 1) ^ 2).trace ∂μW =
      (n : ℝ) * (d : ℝ) * ((d : ℝ) + 1) :=
    integral_trace_sq_sub_nonsingularWishartMeasure hd_le_n
  have hElog := integral_log_det_nonsingularWishartMeasure_le hd hn
  have hcoeff_nn : 0 ≤ ((n : ℝ) - (d : ℝ) - 1) / 2 := by
    have : 2 * (d : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hmul_log := mul_le_mul_of_nonneg_left hElog hcoeff_nn
  rw [hEtr, hEtrsq]
  have halg := wishart_kl_algebra_bound hd hn
  dsimp only [Cconst]
  linarith [hmul_log, halg]

/-- **Quantitative Wishart-to-GOE Total Variation Bound**: for `1 ≤ d` and `2 * d + 2 ≤ n`,
`probTvDist (rescaledWishartLaw n d) (unscaledGoeLaw d) ≤ √(19 * d ^ 3 / (2 * n))`. -/
theorem probTvDist_rescaledWishartLaw_unscaledGoeLaw_le {n d : ℕ} (hd : 1 ≤ d)
    (hn : 2 * d + 2 ≤ n) :
    probTvDist (rescaledWishartLaw n d) (unscaledGoeLaw d) ≤
      Real.sqrt (19 * (d : ℝ) ^ 3 / (2 * (n : ℝ))) := by
  have hd_le_n : d ≤ n := by omega
  have hn_pos : 0 < n := by omega
  have hprobW : IsProbabilityMeasure
      (nonsingularWishartMeasure (n : ℝ) (1 : Matrix (Fin d) (Fin d) ℝ)) := by
    rw [← wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hd_le_n]
    infer_instance
  let e := symRescaleEquiv n d hn_pos
  have hW_map : rescaledWishartLaw n d =
      ((nonsingularWishartMeasure (n : ℝ) 1).map e).map
        (Subtype.val :
          selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) → Matrix (Fin d) (Fin d) ℝ) := by
    rw [rescaledWishartLaw_eq_map_wishartGramMeasure,
      wishartGramMeasure_eq_nonsingularWishartMeasure Matrix.PosDef.one hd_le_n,
      Measure.map_map measurable_subtype_coe e.measurable]
    congr 1
  have htv_step : probTvDist (rescaledWishartLaw n d) (unscaledGoeLaw d) ≤
      probTvDist (nonsingularWishartMeasure (n : ℝ) 1) ((unscaledGoeSym d).map e.symm) := by
    rw [hW_map, ← map_coe_unscaledGoeSym]
    calc probTvDist (((nonsingularWishartMeasure (n : ℝ) 1).map e).map Subtype.val)
            ((unscaledGoeSym d).map Subtype.val)
        ≤ probTvDist ((nonsingularWishartMeasure (n : ℝ) 1).map e) (unscaledGoeSym d) :=
          probTvDist_map_le _ _ measurable_subtype_coe
      _ = probTvDist (((nonsingularWishartMeasure (n : ℝ) 1).map e).map e.symm)
            ((unscaledGoeSym d).map e.symm) :=
          (probTvDist_map_eq_of_measurableEquiv e.symm _ _).symm
      _ = probTvDist (nonsingularWishartMeasure (n : ℝ) 1) ((unscaledGoeSym d).map e.symm) := by
          rw [Measure.map_map e.symm.measurable e.measurable]
          have hid : (⇑e.symm ∘ ⇑e) = id := funext e.symm_apply_apply
          rw [hid, Measure.map_id]
  have ⟨hfin, hkl⟩ := klDiv_wishart_shiftedGoe_le hd hn
  have hprobG : IsProbabilityMeasure ((unscaledGoeSym d).map e.symm) :=
    (Measure.isProbabilityMeasure_map_iff e.symm.measurable.aemeasurable).mpr inferInstance
  have hpinsk := probTvDist_le_sqrt_half_klDiv hfin
  refine (htv_step.trans hpinsk).trans ?_
  refine Real.sqrt_le_sqrt ?_
  calc (klDiv (nonsingularWishartMeasure (n : ℝ) 1) ((unscaledGoeSym d).map e.symm)).toReal / 2
      ≤ (19 * (d : ℝ) ^ 3 / (n : ℝ)) / 2 := div_le_div_of_nonneg_right hkl zero_le_two
    _ = 19 * (d : ℝ) ^ 3 / (2 * (n : ℝ)) := by ring

/-- **Wishart-to-GOE Total Variation Central Limit Theorem** (S. Bubeck, J. Ding, R. Eldan, and
M. Z. Rácz, *Testing for high-dimensional geometry in random graphs*, Random Structures &
Algorithms **49** (2016), no. 3, 503–532, Theorem 1; T. Jiang and D. Li, *Approximation of
high-dimensional Wishart matrices*, J. Theor. Probab. **28** (2015), no. 3, 804–847, Theorem 1):
for any sequences `d, n : ℕ → ℕ` with `1 ≤ d m`, `1 ≤ n m`, and `((d m : ℝ) ^ 3) / (n m : ℝ) → 0`,
the normalized total variation distance
`probTvDist (rescaledWishartLaw (n m) (d m)) (unscaledGoeLaw (d m))` converges to `0` as `m → ∞`. -/
theorem bder_wishart_to_goe_tv_clt
    (d n : ℕ → ℕ) (hd : ∀ m, 1 ≤ d m) (hn : ∀ m, 1 ≤ n m)
    (hratio : Tendsto (fun m ↦ ((d m : ℝ) ^ 3) / (n m : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun m ↦ probTvDist (rescaledWishartLaw (n m) (d m)) (unscaledGoeLaw (d m)))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun m ↦ Real.sqrt (19 * (d m : ℝ) ^ 3 / (2 * (n m : ℝ)))) atTop (𝓝 0) := by
    have hmul : Tendsto (fun m ↦ (19 / 2 : ℝ) * (((d m : ℝ) ^ 3) / (n m : ℝ))) atTop (𝓝 0) := by
      simpa using hratio.const_mul (19 / 2 : ℝ)
    have hsq := Real.continuous_sqrt.continuousAt.tendsto.comp hmul
    rw [Real.sqrt_zero] at hsq
    refine hsq.congr fun m ↦ ?_
    dsimp only [Function.comp_apply]
    congr 1; ring
  refine squeeze_zero' (Eventually.of_forall fun m ↦ probTvDist_nonneg _ _) ?_ hupper
  have hev : ∀ᶠ m in atTop, ((d m : ℝ) ^ 3) / (n m : ℝ) < 1 / 4 :=
    hratio.eventually (gt_mem_nhds (by norm_num))
  filter_upwards [hev] with m hm
  have hn_pos : (0 : ℝ) < (n m : ℝ) := Nat.cast_pos.mpr (hn m)
  have h4d : 4 * (d m : ℝ) ^ 3 < (n m : ℝ) := by
    have := (div_lt_iff₀ hn_pos).mp hm
    linarith
  have h2d : 2 * d m + 2 ≤ n m := by
    have h4d_nat : 4 * (d m) ^ 3 < n m := by exact_mod_cast h4d
    have hdm : 1 ≤ d m := hd m
    have hcub : 2 * d m + 2 ≤ 4 * (d m) ^ 3 := by
      rcases eq_or_lt_of_le hdm with h1 | h2
      · rw [← h1]; norm_num
      · nlinarith [pow_two (d m), pow_succ (d m) 2]
    omega
  exact probTvDist_rescaledWishartLaw_unscaledGoeLaw_le (hd m) h2d

/-! ### 5. Eventual, Diverging-Sample, and Univariate Corollaries -/

/-- Eventual-dimension and eventual-sample-size corollary of `bder_wishart_to_goe_tv_clt`. -/
theorem wishart_to_goe_tv_clt_eventually
    (d n : ℕ → ℕ) (hd : ∀ᶠ m in atTop, 1 ≤ d m) (hn : ∀ᶠ m in atTop, 1 ≤ n m)
    (hratio : Tendsto (fun m ↦ ((d m : ℝ) ^ 3) / (n m : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun m ↦ probTvDist (rescaledWishartLaw (n m) (d m)) (unscaledGoeLaw (d m)))
      atTop (𝓝 0) := by
  let d' : ℕ → ℕ := fun m ↦ max 1 (d m)
  let n' : ℕ → ℕ := fun m ↦ max 1 (n m)
  have hratio' : Tendsto (fun m ↦ ((d' m : ℝ) ^ 3) / (n' m : ℝ)) atTop (𝓝 0) := by
    refine hratio.congr' ?_
    filter_upwards [hd, hn] with m hm1 hm2
    dsimp only [d', n']
    rw [max_eq_right hm1, max_eq_right hm2]
  have hclt := bder_wishart_to_goe_tv_clt d' n'
    (fun m ↦ le_max_left 1 (d m)) (fun m ↦ le_max_left 1 (n m)) hratio'
  refine hclt.congr' ?_
  filter_upwards [hd, hn] with m hm1 hm2
  have hd' : d' m = d m := max_eq_right hm1
  have hn' : n' m = n m := max_eq_right hm2
  calc probTvDist (rescaledWishartLaw (n' m) (d' m)) (unscaledGoeLaw (d' m))
      = probTvDist (rescaledWishartLaw (n m) (d' m)) (unscaledGoeLaw (d' m)) := by rw [hn']
    _ = probTvDist (rescaledWishartLaw (n m) (d m)) (unscaledGoeLaw (d m)) :=
        congrArg (fun k ↦ probTvDist (rescaledWishartLaw (n m) k) (unscaledGoeLaw k)) hd'

/-- Diverging-sample corollary of `bder_wishart_to_goe_tv_clt`: when `1 ≤ d m`, `n m → ∞`,
and `(d m) ^ 3 / n m → 0`, the Wishart-to-GOE total-variation distance converges to `0`. -/
theorem wishart_to_goe_tv_clt_of_tendsto_samples
    (d n : ℕ → ℕ) (hd : ∀ m, 1 ≤ d m) (hn : Tendsto n atTop atTop)
    (hratio : Tendsto (fun m ↦ ((d m : ℝ) ^ 3) / (n m : ℝ)) atTop (𝓝 0)) :
    Tendsto
      (fun m ↦ probTvDist (rescaledWishartLaw (n m) (d m)) (unscaledGoeLaw (d m)))
      atTop (𝓝 0) :=
  wishart_to_goe_tv_clt_eventually d n (Eventually.of_forall hd)
    (tendsto_atTop.mp hn 1) hratio

/-- **Unconditional `d = 1` Wishart-to-GOE Total Variation CLT**: under standard Lean axioms,
`probTvDist (rescaledWishartLaw n 1) (unscaledGoeLaw 1) → 0` as `n → ∞`. -/
theorem probTvDist_rescaledWishartLaw_unscaledGoeLaw_fin_one_tendsto :
    Tendsto (fun n : ℕ ↦ probTvDist (rescaledWishartLaw n 1) (unscaledGoeLaw 1))
      atTop (𝓝 0) :=
  wishart_to_goe_tv_clt_of_tendsto_samples (fun _ ↦ 1) id (fun _ ↦ le_rfl) tendsto_id <| by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      (tendsto_natCast_atTop_atTop (R := ℝ))

/-! ### 6. Hypothesis-Sharpness Theorems -/

/-- **Sharpness of `1 ≤ n m` (`n = 0`)**: omitting `∀ m, 1 ≤ n m` in
`bder_wishart_to_goe_tv_clt` fails even at constant `d m = 1, n m = 0`. -/
theorem not_bder_wishart_to_goe_zero_samples :
    ¬ ∀ (d n : ℕ → ℕ), (∀ m, 1 ≤ d m) →
      Tendsto (fun m ↦ ((d m : ℝ) ^ 3) / (n m : ℝ)) atTop (𝓝 0) →
      Tendsto
        (fun m ↦ probTvDist (rescaledWishartLaw (n m) (d m)) (unscaledGoeLaw (d m)))
        atTop (𝓝 0) := by
  intro hall
  have hlim := hall (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ le_rfl) (by simp)
  have htv : probTvDist (rescaledWishartLaw 0 1) (unscaledGoeLaw 1) = 1 := by
    have h1 : (rescaledWishartLaw 0 1).real {(0 : Matrix (Fin 1) (Fin 1) ℝ)} = 1 := by
      rw [rescaledWishartLaw_zero_samples, Measure.real,
        Measure.dirac_apply' _ (measurableSet_singleton _)]
      simp
    have h2 : (unscaledGoeLaw 1).real {(0 : Matrix (Fin 1) (Fin 1) ℝ)} = 0 := by
      have hpre : (fun W : Matrix (Fin 1) (Fin 1) ℝ ↦ W 0 0) ⁻¹' {0} =
          {(0 : Matrix (Fin 1) (Fin 1) ℝ)} := by
        ext W
        simp only [Set.mem_preimage, Set.mem_singleton_iff]
        exact ⟨fun h ↦ by ext i j; fin_cases i; fin_cases j; exact h,
          fun h ↦ by simp [h]⟩
      rw [Measure.real, ← hpre,
        ← Measure.map_apply Matrix.measurable_apply (measurableSet_singleton 0),
        map_eval_unscaledGoeLaw_fin_one]
      let _ : NullSingletonClass (gaussianReal 0 2) := nullSingletonClass_gaussianReal two_ne_zero
      rw [measure_singleton, ENNReal.toReal_zero]
    have hge := abs_measureReal_sub_le_probTvDist (rescaledWishartLaw 0 1) (unscaledGoeLaw 1)
      (measurableSet_singleton 0)
    rw [h1, h2, sub_zero, abs_one] at hge
    exact le_antisymm (probTvDist_le_one _ _) hge
  have hconst : (fun _ : ℕ ↦ (1 : ℝ)) =
      fun _ ↦ probTvDist (rescaledWishartLaw 0 1) (unscaledGoeLaw 1) := by
    funext _; exact htv.symm
  rw [← hconst] at hlim
  have h01 : (1 : ℝ) = 0 := tendsto_nhds_unique (tendsto_const_nhds (x := (1 : ℝ))) hlim
  exact one_ne_zero h01

/-- **Rank-deficiency sharpness at `n = 1, d = 2`**: under `rescaledWishartLaw 1 2`,
`W + I_2 = Xᵀ X` has rank `≤ 1` and determinant `0` almost surely, whereas `(W + I_2).det = 0`
has probability `0` under `unscaledGoeLaw 2`, so their normalized total variation distance
is `1`. -/
theorem probTvDist_rescaledWishartLaw_unscaledGoeLaw_one_two :
    probTvDist (rescaledWishartLaw 1 2) (unscaledGoeLaw 2) = 1 := by
  let S : Set (Matrix (Fin 2) (Fin 2) ℝ) := {W | (W + 1).det = 0}
  have hdet_meas : Measurable (fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ (W + 1).det) :=
    (continuous_id.add continuous_const :
      Continuous fun W : Matrix (Fin 2) (Fin 2) ℝ ↦ W + 1).matrix_det.measurable
  have hS_meas : MeasurableSet S := measurableSet_eq_fun hdet_meas measurable_const
  have hmeas_wish : Measurable (fun X : Matrix (Fin 1) (Fin 2) ℝ ↦
      Real.sqrt ((1 : ℕ) : ℝ) •
        ((((1 : ℕ) : ℝ)⁻¹ • (Xᵀ * X)) - (1 : Matrix (Fin 2) (Fin 2) ℝ))) :=
    measurable_pi_iff.mpr fun _ ↦ measurable_pi_iff.mpr fun _ ↦ by
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.transpose_apply,
        smul_eq_mul]
      exact measurable_const.mul ((measurable_const.mul (Finset.measurable_sum _ fun _ _ ↦
        Matrix.measurable_apply.mul Matrix.measurable_apply)).sub measurable_const)
  have hleft : (rescaledWishartLaw 1 2).real S = 1 := by
    rw [rescaledWishartLaw_eq_sqrt_smul zero_lt_one 2, Measure.real,
      Measure.map_apply hmeas_wish hS_meas]
    have hpre : (fun X : Matrix (Fin 1) (Fin 2) ℝ ↦
        Real.sqrt ((1 : ℕ) : ℝ) •
          ((((1 : ℕ) : ℝ)⁻¹ • (Xᵀ * X)) - (1 : Matrix (Fin 2) (Fin 2) ℝ))) ⁻¹' S = Set.univ := by
      ext X
      simp only [Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S,
        Nat.cast_one, Real.sqrt_one, inv_one, one_smul, sub_add_cancel,
        Matrix.det_fin_two, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_one]
      ring
    rw [hpre, measure_univ, ENNReal.toReal_one]
  have hright : (unscaledGoeLaw 2).real S = 0 := by
    rw [Measure.real, unscaledGoeLaw_det_one_add_eq_zero_fin_two, ENNReal.toReal_zero]
  have hge := abs_measureReal_sub_le_probTvDist (rescaledWishartLaw 1 2)
    (unscaledGoeLaw 2) hS_meas
  rw [hleft, hright, sub_zero, abs_one] at hge
  exact le_antisymm (probTvDist_le_one _ _) hge

end PaperLib.ProbabilityTheory
