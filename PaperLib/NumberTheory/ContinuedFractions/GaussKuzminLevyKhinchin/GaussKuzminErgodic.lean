/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.ContinuedFractions.BorelBernstein
public import PaperLib.Algebra.GeneralisedGaussKuzmin.InvariantMeasure
public import PaperLib.Algebra.GeneralisedGaussKuzmin.TransferOperator
public import PaperLib.NumberTheory.ContinuedFractions.GaussKuzminLevyKhinchin.SerretOrbitEquivalence
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.NNReal.Defs
import PaperLib.Algebra.GeneralisedGaussKuzmin.Equidistribution
import PaperLib.Algebra.GeneralisedGaussKuzmin.GaussMap
import PaperLib.Algebra.GeneralisedGaussKuzmin.LipschitzContraction
import PaperLib.NumberTheory.ContinuedFractions.GaussKuzminLevyKhinchin.WirsingContraction
import PaperLib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Real.Basic
import Mathlib.Dynamics.Ergodic.MeasurePreserving
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Gauss Measure Invariance, Kuzmin--Wirsing Decay, Serret Equivalence, and Borel--Bernstein

This module develops four central pillars of the metric and algebraic theory of regular continued
fractions under standard Lean axioms:

1. **Gauss Measure Invariance and Partial-Quotient Law**: invariance of `GenContFract.gaussMeasure`
   under `GenContFract.gaussMap` and all its iterates, explicit integral formula for
   `gaussMeasure.real`, and the Gauss--Kuzmin partial-quotient distribution
   `log₂(1 + 1 / (k(k+2)))`.
2. **Gauss--Kuzmin--Wirsing Contraction and Lebesgue CDF Decay**: geometric `(23 / 24)^n`
   Lipschitz and supremum-norm contraction of `GenContFract.gaussMarkovOp` (and
   `GenContFract.gaussTransferOp`), Wirsing's sharper `(1 / 3)^n` pointwise and `L¹([0, 1])`
   contraction `perronFrobeniusTransfer_wirsingContraction` for `GenContFract.gaussTransferOp` on
   `C¹([0, 1])` densities, and uniform geometric decay of the Lebesgue CDF to
   `GenContFract.gaussCDF`.
3. **Serret's Theorem (`GL₂(ℤ)` Equivalence ↔ Tail Equivalence)**: building on
   `SerretOrbitEquivalence`, `serretTheorem_gl2zOrbit_iff_sameContinuedTail` characterizes
   `GL (Fin 2) ℤ`-equivalence of two irrationals by eventual equality of their partial quotients.
4. **Borel--Bernstein 0--1 Dichotomy**: mutual absolute continuity between `gaussMeasure` and
   Lebesgue measure on `[0, 1)`, and the Borel--Bernstein convergence/divergence 0--1 law under
   both Lebesgue measure and Gauss measure.

## Main results

* `PaperLib.NumberTheory.ContinuedFractions.gaussContinuedFractionMap_preserves_gaussMeas`,
  `PaperLib.NumberTheory.ContinuedFractions.gaussMeasure_partialQuotient_eq`: Gauss measure
  invariance and the Gauss--Kuzmin partial-quotient law.
* `PaperLib.NumberTheory.ContinuedFractions.kuzmin_gaussMarkovOp_sup_decay`,
  `PaperLib.NumberTheory.ContinuedFractions.kuzmin_lebesgue_cdf_uniform_decay`,
  `PaperLib.NumberTheory.ContinuedFractions.perronFrobeniusTransfer_wirsingContraction`:
  Kuzmin `(23 / 24)^n` and Wirsing `(1 / 3)^n` geometric contraction theorems.
* `PaperLib.NumberTheory.ContinuedFractions.serretTheorem_gl2zOrbit_iff_sameContinuedTail`:
  Serret's theorem for regular continued-fraction partial-quotient tails.
* `PaperLib.NumberTheory.ContinuedFractions.borelBernstein_growth_dichotomy`,
  `PaperLib.NumberTheory.ContinuedFractions.borelBernstein_gaussMeasure_dichotomy`:
  Borel--Bernstein 0--1 dichotomy under Lebesgue and Gauss measures.

## References

* E. Wirsing, *On the theorem of Gauss-Kusmin-Lévy and a Frobenius-type theorem for function
  spaces*, Acta Arithmetica 24 (1974), no. 5, 507–528, doi:10.4064/aa-24-5-507-528.
* M. Iosifescu and C. Kraaikamp, *Metrical Theory of Continued Fractions*, Kluwer Academic
  Publishers, 2002, doi:10.1007/978-94-015-9940-5.
* M. Einsiedler and T. Ward, *Ergodic Theory*, Springer, 2010, doi:10.1007/978-0-85729-021-2.
* A. Ya. Khinchin, *Continued Fractions*, Mathematical Association of America, 1963,
  ISBN 978-0-88385-926-1, doi:10.5948/upo9780883859261.

## Tags

continued fractions, Gauss measure, Wirsing contraction, Serret's theorem, Borel-Bernstein
-/

public section

namespace PaperLib.NumberTheory.ContinuedFractions

open MeasureTheory Filter Set NNReal

/-! ## Section 1: Gauss Measure Invariance and Partial-Quotient Law -/

/-- The Gauss continued-fraction map `x ↦ {1 / x}` preserves the Gauss probability measure. -/
theorem gaussContinuedFractionMap_preserves_gaussMeas :
    MeasurePreserving (GenContFract.gaussMap : ℝ → ℝ)
      GenContFract.gaussMeasure GenContFract.gaussMeasure :=
  GenContFract.measurePreserving_gaussMap

/-- Every `n`-fold iterate of the Gauss map preserves the Gauss probability measure. -/
theorem gaussContinuedFractionMap_iterate_preserves_gaussMeas (n : ℕ) :
    MeasurePreserving ((GenContFract.gaussMap : ℝ → ℝ)^[n])
      GenContFract.gaussMeasure GenContFract.gaussMeasure :=
  GenContFract.measurePreserving_iterate_gaussMap n

/-- Integration against `GenContFract.gaussMeasure` reduces to a Lebesgue integral over `[0, 1]`
weighted by `GenContFract.gaussDensity`. -/
theorem gaussMeasure_integral_eq (f : ℝ → ℝ) :
    ∫ x, f x ∂GenContFract.gaussMeasure =
      ∫ x in Icc (0 : ℝ) 1, f x * GenContFract.gaussDensity x := by
  let g : ℝ → ℝ≥0 := fun x ↦ Real.toNNReal (GenContFract.gaussDensity x)
  have hg_meas : Measurable g := GenContFract.measurable_gaussDensity.real_toNNReal
  have hg_eq : (fun x ↦ ENNReal.ofReal (GenContFract.genGaussDensity 1 x)) =
      fun x ↦ (g x : ENNReal) := by
    ext x
    rw [← GenContFract.gaussDensity_def]
    rfl
  rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_def, hg_eq,
    integral_withDensity_eq_integral_smul hg_meas f]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
  have hpos : 0 ≤ GenContFract.gaussDensity x := GenContFract.gaussDensity_nonneg hx.1
  simp [g, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hpos, mul_comm]

/-- Set integration against `GenContFract.gaussMeasure` reduces to a Lebesgue integral over
`s ∩ [0, 1]` weighted by `GenContFract.gaussDensity`. -/
theorem gaussMeasure_setIntegral_eq {s : Set ℝ} (hs : MeasurableSet s) (f : ℝ → ℝ) :
    ∫ x in s, f x ∂GenContFract.gaussMeasure =
      ∫ x in s ∩ Icc (0 : ℝ) 1, f x * GenContFract.gaussDensity x := by
  let g : ℝ → ℝ≥0 := fun x ↦ Real.toNNReal (GenContFract.gaussDensity x)
  have hg_meas : Measurable g := GenContFract.measurable_gaussDensity.real_toNNReal
  have hg_eq : (fun x ↦ ENNReal.ofReal (GenContFract.genGaussDensity 1 x)) =
      fun x ↦ (g x : ENNReal) := by
    ext x
    rw [← GenContFract.gaussDensity_def]
    rfl
  rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_def, hg_eq,
    setIntegral_withDensity_eq_setIntegral_smul hg_meas f hs, Measure.restrict_restrict hs]
  refine setIntegral_congr_fun (hs.inter measurableSet_Icc) fun x hx ↦ ?_
  have hpos : 0 ≤ GenContFract.gaussDensity x := GenContFract.gaussDensity_nonneg hx.2.1
  simp [g, NNReal.smul_def, smul_eq_mul, Real.coe_toNNReal _ hpos, mul_comm]

/-- Explicit integral formula for the real-valued Gauss measure of any measurable set `s`. -/
theorem gaussMeasure_real_eq_integral {s : Set ℝ} (hs : MeasurableSet s) :
    GenContFract.gaussMeasure.real s =
      (Real.log 2)⁻¹ * ∫ x in s ∩ Icc (0 : ℝ) 1, (1 + x)⁻¹ := by
  rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_real_apply zero_lt_one hs]
  have hcongr : EqOn (GenContFract.genGaussDensity 1)
      (fun x ↦ (Real.log 2)⁻¹ * (1 + x)⁻¹) (s ∩ Icc (0 : ℝ) 1) := by
    intro x _
    rw [GenContFract.genGaussDensity_def, GenContFract.genGaussNormConst_one, div_eq_mul_inv]
  rw [setIntegral_congr_fun (hs.inter measurableSet_Icc) hcongr, integral_const_mul]

/-- Base-2 logarithmic formula for the Gauss measure of a subinterval `[a, b] ⊆ [0, 1]`. -/
theorem gaussMeasure_Icc_eq_logb {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    GenContFract.gaussMeasure.real (Icc a b) = Real.logb 2 ((1 + b) / (1 + a)) := by
  rw [GenContFract.gaussMeasure_real_Icc ha hab hb, GenContFract.gaussCDF_eq,
    GenContFract.gaussCDF_eq, Real.logb, Real.log_div (by linarith) (by linarith)]
  ring

/-- Under the Gauss measure, the `n`-th partial quotient `a_{n+1}` equals `k ≥ 1` with probability
`log (1 + 1 / (k * (k + 2))) / log 2`. -/
theorem gaussMeasure_partialQuotient_eq (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    GenContFract.gaussMeasure.real
        {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧
          GenContFract.gaussDigit ((GenContFract.gaussMap : ℝ → ℝ)^[n] y) = (k : ℤ)} =
      Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2 :=
  GenContFract.gaussMeasure_real_gaussDigit_iterate_eq n hk

/-- Base-2 logarithm formulation of the Gauss--Kuzmin partial-quotient law. -/
theorem gaussMeasure_partialQuotient_eq_logb (n : ℕ) {k : ℕ} (hk : 1 ≤ k) :
    GenContFract.gaussMeasure.real
        {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧
          GenContFract.gaussDigit ((GenContFract.gaussMap : ℝ → ℝ)^[n] y) = (k : ℤ)} =
      Real.logb 2 (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) := by
  rw [gaussMeasure_partialQuotient_eq n hk]
  rfl

/-- Integer-indexed form of the Gauss--Kuzmin partial-quotient law for `k : ℤ` with `1 ≤ k`. -/
theorem gaussMeasure_partialQuotient_int_eq (n : ℕ) {k : ℤ} (hk : 1 ≤ k) :
    GenContFract.gaussMeasure.real
        {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧
          GenContFract.gaussDigit ((GenContFract.gaussMap : ℝ → ℝ)^[n] y) = k} =
      Real.log (1 + 1 / ((k : ℝ) * ((k : ℝ) + 2))) / Real.log 2 :=
  GenContFract.gaussMeasure_real_gaussDigit_iterate_eq_int n hk

/-! ## Section 2: Perron--Frobenius / Gauss--Kuzmin--Wirsing Contraction -/

private theorem gaussMarkovOp_iterate_integral_eq (n : ℕ) {u : ℝ → ℝ}
    (hu : ContinuousOn u (Icc (0 : ℝ) 1)) :
    ∫ x, ((GenContFract.gaussMarkovOp)^[n] u) x ∂GenContFract.gaussMeasure =
      ∫ x, u x ∂GenContFract.gaussMeasure := by
  rw [gaussMeasure_integral_eq, gaussMeasure_integral_eq]
  have hker : ∀ g : ℝ → ℝ,
      ∫ x in Icc (0 : ℝ) 1, g x * GenContFract.gaussDensity x =
        (Real.log 2)⁻¹ * ∫ x in Icc (0 : ℝ) 1, g x * GenContFract.genGaussKernel 1 x := by
    intro g
    have hcongr : EqOn (fun x ↦ g x * GenContFract.gaussDensity x)
        (fun x ↦ (Real.log 2)⁻¹ * (g x * GenContFract.genGaussKernel 1 x)) (Icc (0 : ℝ) 1) := by
      intro x _
      dsimp only
      rw [GenContFract.gaussDensity_def, GenContFract.genGaussDensity_def,
        GenContFract.genGaussKernel_def, GenContFract.genGaussNormConst_one, div_eq_mul_inv]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hcongr, integral_const_mul]
  rw [hker, hker]
  congr 1
  induction n with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply', GenContFract.gaussMarkovOp_def]
    have hcont : ContinuousOn ((GenContFract.genGaussMarkovOp 1)^[m] u) (Icc (0 : ℝ) 1) :=
      GenContFract.continuousOn_iterate_genGaussMarkovOp le_rfl m hu
    have hstep := GenContFract.setIntegral_genGaussMarkovOp_mul_kernel_of_continuousOn
      (N := 1) le_rfl hcont
    rw [Nat.cast_one] at hstep
    rw [GenContFract.gaussMarkovOp_def] at ih
    exact hstep.trans ih

/-- Uniform Lipschitz and supremum-norm geometric decay at rate `23 / 24` for iterates of the
Gauss Markov operator `GenContFract.gaussMarkovOp` on Lipschitz observables on `[0, 1]`. -/
theorem kuzmin_gaussMarkovOp_sup_decay (n : ℕ) {K : ℝ≥0} {u : ℝ → ℝ}
    (hu : LipschitzOnWith K u (Icc (0 : ℝ) 1)) :
    LipschitzOnWith ((23 / 24 : ℝ≥0) ^ n * K)
        ((GenContFract.gaussMarkovOp)^[n] u) (Icc (0 : ℝ) 1) ∧
      ∀ x ∈ Icc (0 : ℝ) 1,
        |((GenContFract.gaussMarkovOp)^[n] u) x - ∫ y, u y ∂GenContFract.gaussMeasure| ≤
          (K : ℝ) * (23 / 24 : ℝ) ^ n := by
  have hlip : LipschitzOnWith ((23 / 24 : ℝ≥0) ^ n * K)
      ((GenContFract.gaussMarkovOp)^[n] u) (Icc (0 : ℝ) 1) := by
    rw [GenContFract.gaussMarkovOp_def, ← GenContFract.genKuzminRateNNReal_one]
    exact GenContFract.lipschitzOnWith_iterate_genGaussMarkovOp le_rfl n hu
  refine ⟨hlip, ?_⟩
  set u_n : ℝ → ℝ := (GenContFract.gaussMarkovOp)^[n] u
  have hu_cont : ContinuousOn u (Icc (0 : ℝ) 1) := hu.continuousOn
  have hun_cont : ContinuousOn u_n (Icc (0 : ℝ) 1) := by
    dsimp [u_n]
    rw [GenContFract.gaussMarkovOp_def]
    exact GenContFract.continuousOn_iterate_genGaussMarkovOp le_rfl n hu_cont
  have hne : (Icc (0 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩
  obtain ⟨y_min, hy_min_mem, hy_min⟩ := isCompact_Icc.exists_isMinOn hne hun_cont
  obtain ⟨y_max, hy_max_mem, hy_max⟩ := isCompact_Icc.exists_isMaxOn hne hun_cont
  set I : ℝ := ∫ y, u y ∂GenContFract.gaussMeasure
  have hI_eq : I = ∫ y in Icc (0 : ℝ) 1, u_n y * GenContFract.gaussDensity y := by
    dsimp [I, u_n]
    rw [← gaussMarkovOp_iterate_integral_eq n hu_cont, gaussMeasure_integral_eq]
  have hdens_cont : ContinuousOn GenContFract.gaussDensity (Icc (0 : ℝ) 1) := by
    rw [funext GenContFract.gaussDensity_def]
    exact GenContFract.continuousOn_genGaussDensity_unit zero_lt_one
  have hint_prod : IntegrableOn (fun y ↦ u_n y * GenContFract.gaussDensity y)
      (Icc (0 : ℝ) 1) volume := (hun_cont.mul hdens_cont).integrableOn_Icc
  have hint_dens : IntegrableOn GenContFract.gaussDensity (Icc (0 : ℝ) 1) volume := by
    simpa only [funext GenContFract.gaussDensity_def] using
      GenContFract.integrableOn_genGaussDensity_unit zero_lt_one
  have hmin_le_I : u_n y_min ≤ I := by
    have hle : ∀ y ∈ Icc (0 : ℝ) 1,
        u_n y_min * GenContFract.gaussDensity y ≤ u_n y * GenContFract.gaussDensity y :=
      fun y hy ↦ mul_le_mul_of_nonneg_right (hy_min hy) (GenContFract.gaussDensity_nonneg hy.1)
    have hmono := setIntegral_mono_on (hint_dens.const_mul (u_n y_min)) hint_prod
      measurableSet_Icc hle
    rwa [integral_const_mul, GenContFract.setIntegral_gaussDensity_unit, mul_one, ← hI_eq] at hmono
  have hI_le_max : I ≤ u_n y_max := by
    have hle : ∀ y ∈ Icc (0 : ℝ) 1,
        u_n y * GenContFract.gaussDensity y ≤ u_n y_max * GenContFract.gaussDensity y :=
      fun y hy ↦ mul_le_mul_of_nonneg_right (hy_max hy) (GenContFract.gaussDensity_nonneg hy.1)
    have hmono := setIntegral_mono_on hint_prod (hint_dens.const_mul (u_n y_max))
      measurableSet_Icc hle
    rwa [integral_const_mul, GenContFract.setIntegral_gaussDensity_unit, mul_one, ← hI_eq] at hmono
  have hy₀ : ∃ y₀ ∈ Icc (0 : ℝ) 1, u_n y₀ = I := by
    rcases le_total y_min y_max with hle | hle
    · have hsub : Icc y_min y_max ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hy_min_mem.1 hy_max_mem.2
      obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ :=
        intermediate_value_Icc hle (hun_cont.mono hsub) ⟨hmin_le_I, hI_le_max⟩
      exact ⟨y₀, hsub hy₀_mem, hy₀_eq⟩
    · have hsub : Icc y_max y_min ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc hy_max_mem.1 hy_min_mem.2
      obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ :=
        intermediate_value_Icc' hle (hun_cont.mono hsub) ⟨hmin_le_I, hI_le_max⟩
      exact ⟨y₀, hsub hy₀_mem, hy₀_eq⟩
  obtain ⟨y₀, hy₀_mem, hy₀_eq⟩ := hy₀
  intro x hx
  have hdist := hlip.dist_le_mul x hx y₀ hy₀_mem
  have hxy : dist x y₀ ≤ 1 := by
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [hx.1, hx.2, hy₀_mem.1, hy₀_mem.2]
  calc
    |u_n x - I| = dist (u_n x) (u_n y₀) := by rw [← hy₀_eq, Real.dist_eq]
    _ ≤ (((23 / 24 : ℝ≥0) ^ n * K : ℝ≥0) : ℝ) * dist x y₀ := hdist
    _ ≤ (((23 / 24 : ℝ≥0) ^ n * K : ℝ≥0) : ℝ) * 1 :=
      mul_le_mul_of_nonneg_left hxy (NNReal.coe_nonneg _)
    _ = (K : ℝ) * (23 / 24 : ℝ) ^ n := by
      simp only [NNReal.coe_mul, NNReal.coe_pow]
      norm_num
      ring

/-- Geometric `(23 / 24)^n` supremum decay for the Perron--Frobenius transfer operator
`GenContFract.gaussTransferOp`. -/
theorem kuzmin_gaussTransferOp_sup_decay (n : ℕ) {K : ℝ≥0} {f : ℝ → ℝ}
    (hf : LipschitzOnWith K (fun y ↦ (1 + y) * f y) (Icc (0 : ℝ) 1))
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    |((GenContFract.gaussTransferOp)^[n] f) x -
        (∫ y in Icc (0 : ℝ) 1, f y) * GenContFract.gaussDensity x| ≤
      (23 / 24 : ℝ) ^ n * (K : ℝ) * GenContFract.gaussDensity x := by
  have hbase := GenContFract.abs_iterate_gaussTransferOp_sub_density_le n hf hx
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_lt : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  have hinv : (1 + x)⁻¹ ≤ GenContFract.gaussDensity x := by
    rw [GenContFract.gaussDensity_eq]
    exact inv_anti₀ (mul_pos hlog2_pos (by linarith [hx.1])) (by nlinarith [hx.1])
  have hle : (23 / 24 : ℝ) ^ n * (K : ℝ) / (1 + x) ≤
      (23 / 24 : ℝ) ^ n * (K : ℝ) * GenContFract.gaussDensity x := by
    rw [div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left hinv (by positivity)
  exact hbase.trans hle

/-- Quantitative Gauss--Kuzmin theorem for the Lebesgue cumulative distribution function:
uniform geometric convergence at rate `(23 / 24)^n` to `GenContFract.gaussCDF`. -/
theorem kuzmin_lebesgue_cdf_geometric_decay (n : ℕ) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    |volume.real {y ∈ Icc (0 : ℝ) 1 | (GenContFract.gaussMap : ℝ → ℝ)^[n] y ≤ t} -
        GenContFract.gaussCDF t| ≤
      (23 / 24 : ℝ) ^ n * Real.log (1 + t) := by
  have hmeas_pre : MeasurableSet ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' Iic t) :=
    (GenContFract.measurable_gaussMap.iterate n) measurableSet_Iic
  have hset : {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ (GenContFract.gaussMap : ℝ → ℝ)^[n] y ≤ t} =
      ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' Iic t) ∩ Icc (0 : ℝ) 1 := by
    ext y; simp [and_comm]
  rw [hset, ← measureReal_restrict_apply hmeas_pre, GenContFract.gaussCDF_eq]
  exact GenContFract.abs_volume_preimage_iterate_gaussMap_Iic_sub_gaussCDF_le n ht

/-- Uniform `(log 2) * (23 / 24)^n` bound and uniform convergence of the Lebesgue CDF iterates
to `GenContFract.gaussCDF` on `[0, 1]`. -/
theorem kuzmin_lebesgue_cdf_uniform_decay :
    (∀ (n : ℕ) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
      |volume.real {y ∈ Icc (0 : ℝ) 1 | (GenContFract.gaussMap : ℝ → ℝ)^[n] y ≤ t} -
          GenContFract.gaussCDF t| ≤
        Real.log 2 * (23 / 24 : ℝ) ^ n) ∧
    TendstoUniformlyOn
      (fun n t ↦ volume.real {y ∈ Icc (0 : ℝ) 1 | (GenContFract.gaussMap : ℝ → ℝ)^[n] y ≤ t})
      GenContFract.gaussCDF atTop (Icc (0 : ℝ) 1) := by
  constructor
  · intro n t ht
    have hlog : Real.log (1 + t) ≤ Real.log 2 :=
      Real.log_le_log (by linarith [ht.1]) (by linarith [ht.2])
    calc
      |volume.real {y ∈ Icc (0 : ℝ) 1 | (GenContFract.gaussMap : ℝ → ℝ)^[n] y ≤ t} -
          GenContFract.gaussCDF t|
        ≤ (23 / 24 : ℝ) ^ n * Real.log (1 + t) := kuzmin_lebesgue_cdf_geometric_decay n t ht
      _ = Real.log (1 + t) * (23 / 24 : ℝ) ^ n := mul_comm _ _
      _ ≤ Real.log 2 * (23 / 24 : ℝ) ^ n := mul_le_mul_of_nonneg_right hlog (by positivity)
  · have htend := GenContFract.tendstoUniformlyOn_volume_preimage_iterate_gaussMap_Icc
    rw [Metric.tendstoUniformlyOn_iff] at htend ⊢
    intro ε hε
    filter_upwards [htend ε hε] with n hn t ht
    have hnn : ∀ y ∈ Icc (0 : ℝ) 1, 0 ≤ (GenContFract.gaussMap : ℝ → ℝ)^[n] y := by
      cases n with
      | zero => exact fun _ hy ↦ hy.1
      | succ m =>
        intro y _
        rw [Function.iterate_succ_apply']
        exact GenContFract.gaussMap_nonneg _
    have hset : {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧ (GenContFract.gaussMap : ℝ → ℝ)^[n] y ≤ t} =
        ((GenContFract.gaussMap : ℝ → ℝ)^[n] ⁻¹' Icc 0 t) ∩ Icc (0 : ℝ) 1 := by
      ext y
      simp only [mem_inter_iff, mem_preimage, mem_Icc]
      exact ⟨fun ⟨hy, hle⟩ ↦ ⟨⟨hnn y hy, hle⟩, hy⟩, fun ⟨⟨_, hle⟩, hy⟩ ↦ ⟨hy, hle⟩⟩
    rw [hset, ← measureReal_restrict_apply
      ((GenContFract.measurable_gaussMap.iterate n) measurableSet_Icc), GenContFract.gaussCDF_eq]
    exact hn t ht

/-- **Wirsing `(1 / 3)^n` Contraction for the Perron--Frobenius Transfer Operator**: for any
`C¹([0, 1])` density `f` with continuous derivative `f'` satisfying
`(13 / 10 + t)² |f(t) + (1 + t) f'(t)| ≤ K` on `[0, 1]`, the iterates `(gaussTransferOp)^[n] f`
converge geometrically at rate `(1 / 3)^n` to `(∫_{[0, 1]} f) · gaussDensity` both pointwise on
`[0, 1]` and in total variation / `L¹([0, 1])`. -/
theorem perronFrobeniusTransfer_wirsingContraction (n : ℕ) {f f' : ℝ → ℝ}
    (hf : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt f (f' x) (Icc (0 : ℝ) 1) x)
    (hf' : ContinuousOn f' (Icc (0 : ℝ) 1)) {K : ℝ}
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, (13 / 10 + t) ^ 2 * |f t + (1 + t) * f' t| ≤ K) :
    (∀ x ∈ Icc (0 : ℝ) 1,
        |((GenContFract.gaussTransferOp)^[n] f) x -
            (∫ y in Icc (0 : ℝ) 1, f y) * GenContFract.gaussDensity x| ≤
          (1 / 3 : ℝ) ^ n * (K / (13 / 10 : ℝ) ^ 2) * GenContFract.gaussDensity x) ∧
      ∫ x in Icc (0 : ℝ) 1,
          |((GenContFract.gaussTransferOp)^[n] f) x -
            (∫ y in Icc (0 : ℝ) 1, f y) * GenContFract.gaussDensity x| ≤
        (1 / 3 : ℝ) ^ n * (K / (13 / 10 : ℝ) ^ 2) := by
  have hK' : ∀ t ∈ Icc (0 : ℝ) 1,
      (wirsingWeightShift + t) ^ 2 *
        |f t + (1 + t) * f' t| ≤ K := by
    simpa only [wirsingWeightShift_def] using hK
  have hpw : ∀ x ∈ Icc (0 : ℝ) 1,
      |((GenContFract.gaussTransferOp)^[n] f) x -
          (∫ y in Icc (0 : ℝ) 1, f y) * GenContFract.gaussDensity x| ≤
        (1 / 3 : ℝ) ^ n * (K / (13 / 10 : ℝ) ^ 2) * GenContFract.gaussDensity x := by
    intro x hx
    simpa only [wirsingWeightShift_def] using
      wirsing_gaussTransferOp_iterate_sup_decay n hf hf' hK' hx
  refine ⟨hpw, ?_⟩
  have hf_cont : ContinuousOn f (Icc (0 : ℝ) 1) := fun x hx ↦ (hf x hx).continuousWithinAt
  have hTf_cont : ContinuousOn ((GenContFract.gaussTransferOp)^[n] f) (Icc (0 : ℝ) 1) := by
    rw [GenContFract.gaussTransferOp_def]
    exact GenContFract.continuousOn_iterate_genGaussTransferOp le_rfl n hf_cont
  have hdens_cont : ContinuousOn GenContFract.gaussDensity (Icc (0 : ℝ) 1) := by
    rw [funext GenContFract.gaussDensity_def]
    exact GenContFract.continuousOn_genGaussDensity_unit zero_lt_one
  have hdiff_cont : ContinuousOn
      (fun x : ℝ ↦ |((GenContFract.gaussTransferOp)^[n] f) x -
        (∫ y in Icc (0 : ℝ) 1, f y) * GenContFract.gaussDensity x|) (Icc (0 : ℝ) 1) :=
    (hTf_cont.sub (continuousOn_const.mul hdens_cont)).abs
  have hrhs_int : IntegrableOn
      (fun x : ℝ ↦ (1 / 3 : ℝ) ^ n * (K / (13 / 10 : ℝ) ^ 2) * GenContFract.gaussDensity x)
      (Icc (0 : ℝ) 1) volume :=
    (continuousOn_const.mul hdens_cont).integrableOn_Icc
  have hmono := setIntegral_mono_on hdiff_cont.integrableOn_Icc hrhs_int measurableSet_Icc hpw
  rwa [integral_const_mul, GenContFract.setIntegral_gaussDensity_unit, mul_one] at hmono

/-! ## Section 3: Serret's Theorem (`GL₂(ℤ)` Equivalence ↔ Same Continued-Fraction Tail) -/

/-- **Serret's Theorem**: two irrational real numbers are `GL (Fin 2) ℤ`-equivalent if and only if
their regular continued-fraction partial-quotient sequences have the same eventual tail. -/
theorem serretTheorem_gl2zOrbit_iff_sameContinuedTail {α β : ℝ}
    (hα : Irrational α) (hβ : Irrational β) :
    (∃ M : GL (Fin 2) ℤ, β = gl2zAction (M : Matrix (Fin 2) (Fin 2) ℤ) α) ↔
      ∃ m n : ℕ, ∀ k : ℕ, Dynamics.cfPartQuot α (m + k) = Dynamics.cfPartQuot β (n + k) :=
  (serretTheorem_gl2zOrbit_iff_sameCfIter hα hβ).trans (sameContinuedTail_iff_sameCfIter hα hβ).symm

/-! ## Section 4: Borel--Bernstein 0--1 Dichotomy and Non-Degenerate Witnesses -/

/-- Positive two-sided bounds on `GenContFract.gaussDensity` on `[0, 1]`. -/
theorem gaussDensity_bounds_on_Icc {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    (2 * Real.log 2)⁻¹ ≤ GenContFract.gaussDensity x ∧
      GenContFract.gaussDensity x ≤ (Real.log 2)⁻¹ := by
  rw [GenContFract.gaussDensity_eq]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have h1x_pos : 0 < 1 + x := by linarith [hx.1]
  have h1x_ge : 1 ≤ 1 + x := by linarith [hx.1]
  have h1x_le : 1 + x ≤ 2 := by linarith [hx.2]
  exact ⟨inv_anti₀ (mul_pos hlog2 h1x_pos) (by nlinarith), inv_anti₀ hlog2 (by nlinarith)⟩

private theorem gaussMeasure_absolutelyContinuous_volume_Ico :
    GenContFract.gaussMeasure ≪ volume.restrict (Ico (0 : ℝ) 1) := by
  intro s hs0
  have hs_inter : volume (s ∩ Ico (0 : ℝ) 1) = 0 := by
    rwa [← Measure.restrict_apply₀' measurableSet_Ico.nullMeasurableSet]
  have hs_icc : volume (s ∩ Icc (0 : ℝ) 1) = 0 := by
    have hsub : s ∩ Icc (0 : ℝ) 1 ⊆ (s ∩ Ico (0 : ℝ) 1) ∪ {1} := by
      rintro x ⟨hxs, hx0, hx1⟩
      rcases eq_or_lt_of_le hx1 with rfl | hlt
      · exact Or.inr rfl
      · exact Or.inl ⟨hxs, hx0, hlt⟩
    have hu : volume ((s ∩ Ico (0 : ℝ) 1) ∪ {1}) = 0 := by
      have hle := measure_union_le (μ := volume) (s ∩ Ico (0 : ℝ) 1) ({1} : Set ℝ)
      rw [hs_inter, Real.volume_singleton, zero_add] at hle
      exact le_bot_iff.mp hle
    exact measure_mono_null hsub hu
  rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_def]
  have hdens_le : ∀ x : ℝ, (ENNReal.ofReal (GenContFract.genGaussDensity 1 x)) =
      (ENNReal.ofReal (GenContFract.gaussDensity x)) := fun x ↦ by
    rw [GenContFract.gaussDensity_def]
  simp_rw [hdens_le]
  rw [withDensity_apply' _ s, Measure.restrict_restrict' measurableSet_Icc,
    Measure.restrict_eq_zero.mpr hs_icc, lintegral_zero_measure]

/-- Mutual absolute continuity (null-set equivalence) between `GenContFract.gaussMeasure` and
Lebesgue measure restricted to `[0, 1)`. -/
theorem gaussMeasure_eq_zero_iff_volume_inter_Ico_eq_zero {S : Set ℝ} (hS : MeasurableSet S) :
    GenContFract.gaussMeasure S = 0 ↔ volume (S ∩ Ico (0 : ℝ) 1) = 0 := by
  constructor
  · intro hG
    rw [GenContFract.gaussMeasure_def, GenContFract.genGaussMeasure_def,
      withDensity_apply_eq_zero (GenContFract.measurable_genGaussDensity 1 |>.ennreal_ofReal)] at hG
    have hsub : S ∩ Ico (0 : ℝ) 1 ⊆
        {x : ℝ | ENNReal.ofReal (GenContFract.genGaussDensity 1 x) ≠ 0} ∩ S := by
      rintro x ⟨hxS, hx0, _⟩
      refine ⟨?_, hxS⟩
      rw [Set.mem_ofPred_eq, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact GenContFract.genGaussDensity_pos zero_lt_one hx0
    have hvol0 : volume.restrict (Icc (0 : ℝ) 1) (S ∩ Ico (0 : ℝ) 1) = 0 :=
      le_antisymm ((measure_mono hsub).trans hG.le) bot_le
    rw [Measure.restrict_apply (hS.inter measurableSet_Ico)] at hvol0
    have hinter : (S ∩ Ico (0 : ℝ) 1) ∩ Icc (0 : ℝ) 1 = S ∩ Ico (0 : ℝ) 1 := by
      ext x
      exact ⟨fun ⟨h, _⟩ ↦ h, fun ⟨hxS, hx0, hx1⟩ ↦ ⟨⟨hxS, hx0, hx1⟩, hx0, hx1.le⟩⟩
    rwa [hinter] at hvol0
  · intro hV
    apply gaussMeasure_absolutelyContinuous_volume_Ico
    rwa [Measure.restrict_apply hS]

/-- For measurable subsets of `[0, 1)`, Gauss measure equals `1` if and only if Lebesgue measure
equals `1`. -/
theorem gaussMeasure_eq_one_iff_volume_Ico_eq_one {S : Set ℝ} (hS : MeasurableSet S)
    (hsub : S ⊆ Ico (0 : ℝ) 1) :
    GenContFract.gaussMeasure S = 1 ↔ volume S = 1 := by
  have hIco_gauss : GenContFract.gaussMeasure (Ico (0 : ℝ) 1) = 1 := by
    have hcompl : GenContFract.gaussMeasure (Ico (0 : ℝ) 1)ᶜ = 0 := by
      apply gaussMeasure_absolutelyContinuous_volume_Ico
      rw [Measure.restrict_apply measurableSet_Ico.compl, compl_inter_self, measure_empty]
    have hadd := measure_add_measure_compl (μ := GenContFract.gaussMeasure)
      (measurableSet_Ico (a := (0 : ℝ)) (b := 1))
    rwa [hcompl, add_zero, measure_univ] at hadd
  have hIco_vol : volume (Ico (0 : ℝ) 1) = 1 := by
    rw [Real.volume_Ico, sub_zero, ENNReal.ofReal_one]
  have hdiff_gauss : GenContFract.gaussMeasure (Ico (0 : ℝ) 1 \ S) +
      GenContFract.gaussMeasure S = 1 := by
    rw [← measure_union disjoint_sdiff_self_left hS, sdiff_union_of_subset hsub, hIco_gauss]
  have hdiff_vol : volume (Ico (0 : ℝ) 1 \ S) + volume S = 1 := by
    rw [← measure_union disjoint_sdiff_self_left hS, sdiff_union_of_subset hsub, hIco_vol]
  have hzero_iff : GenContFract.gaussMeasure (Ico (0 : ℝ) 1 \ S) = 0 ↔
      volume (Ico (0 : ℝ) 1 \ S) = 0 := by
    rw [gaussMeasure_eq_zero_iff_volume_inter_Ico_eq_zero (measurableSet_Ico.diff hS),
      inter_eq_left.mpr sdiff_subset]
  constructor
  · intro hG
    have hsum : GenContFract.gaussMeasure (Ico (0 : ℝ) 1 \ S) + 1 = 0 + 1 := by
      simpa [hG] using hdiff_gauss
    have h0 : GenContFract.gaussMeasure (Ico (0 : ℝ) 1 \ S) = 0 :=
      (ENNReal.add_left_inj ENNReal.one_ne_top).mp hsum
    rw [hzero_iff] at h0
    rwa [h0, zero_add] at hdiff_vol
  · intro hV
    have hsum : volume (Ico (0 : ℝ) 1 \ S) + 1 = 0 + 1 := by
      simpa [hV] using hdiff_vol
    have h0 : volume (Ico (0 : ℝ) 1 \ S) = 0 :=
      (ENNReal.add_left_inj ENNReal.one_ne_top).mp hsum
    rw [← hzero_iff] at h0
    rwa [h0, zero_add] at hdiff_gauss

/-- **Borel--Bernstein 0--1 Growth Dichotomy (Lebesgue Measure)**: for any positive growth
function `φ : ℕ → ℝ`, `volume (borelBernsteinSet φ)` is `0` if `∑ 1 / φ n < ∞` and `1` if
`∑ 1 / φ n = ∞`, with the corresponding almost-everywhere `cfDigit` growth behavior on `[0, 1)`. -/
theorem borelBernstein_growth_dichotomy {φ : ℕ → ℝ} (hφ : ∀ n : ℕ, 1 ≤ n → 0 < φ n) :
    (volume (GenContFract.borelBernsteinSet φ) = 0 ∨
        volume (GenContFract.borelBernsteinSet φ) = 1) ∧
      (Summable (fun n : ℕ ↦ 1 / φ n) →
        volume (GenContFract.borelBernsteinSet φ) = 0 ∧
        ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
          Irrational x ∧ ∀ᶠ n in atTop, (GenContFract.cfDigit x n : ℝ) < φ n) ∧
      (¬ Summable (fun n : ℕ ↦ 1 / φ n) →
        volume (GenContFract.borelBernsteinSet φ) = 1 ∧
        ∀ᵐ x ∂volume.restrict (Ico (0 : ℝ) 1),
          Irrational x ∧ ∃ᶠ n in atTop, φ n ≤ (GenContFract.cfDigit x n : ℝ)) :=
  ⟨GenContFract.volume_borelBernsteinSet_dichotomy hφ,
    fun hs ↦ ⟨(GenContFract.volume_borelBernsteinSet_eq_zero_iff hφ).mpr hs,
      GenContFract.ae_eventually_cfDigit_lt_of_summable hφ hs⟩,
    fun hns ↦ ⟨(GenContFract.volume_borelBernsteinSet_eq_one_iff hφ).mpr hns,
      GenContFract.ae_frequently_cfDigit_ge_of_not_summable hφ hns⟩⟩

/-- **Borel--Bernstein 0--1 Dichotomy under Gauss Measure**: the 0--1 law and almost-everywhere
asymptotics for `GenContFract.borelBernsteinSet φ` hold verbatim under
`GenContFract.gaussMeasure`. -/
theorem borelBernstein_gaussMeasure_dichotomy {φ : ℕ → ℝ} (hφ : ∀ n : ℕ, 1 ≤ n → 0 < φ n) :
    (GenContFract.gaussMeasure (GenContFract.borelBernsteinSet φ) = 0 ∨
        GenContFract.gaussMeasure (GenContFract.borelBernsteinSet φ) = 1) ∧
      (GenContFract.gaussMeasure (GenContFract.borelBernsteinSet φ) = 0 ↔
        Summable (fun n : ℕ ↦ 1 / φ n)) ∧
      (GenContFract.gaussMeasure (GenContFract.borelBernsteinSet φ) = 1 ↔
        ¬ Summable (fun n : ℕ ↦ 1 / φ n)) ∧
      (Summable (fun n : ℕ ↦ 1 / φ n) →
        ∀ᵐ x ∂GenContFract.gaussMeasure,
          Irrational x ∧ ∀ᶠ n in atTop, (GenContFract.cfDigit x n : ℝ) < φ n) ∧
      (¬ Summable (fun n : ℕ ↦ 1 / φ n) →
        ∀ᵐ x ∂GenContFract.gaussMeasure,
          Irrational x ∧ ∃ᶠ n in atTop, φ n ≤ (GenContFract.cfDigit x n : ℝ)) := by
  have hmeas := GenContFract.measurableSet_borelBernsteinSet φ
  have hsub := GenContFract.borelBernsteinSet_subset_Ico φ
  have h0_iff : GenContFract.gaussMeasure (GenContFract.borelBernsteinSet φ) = 0 ↔
      Summable (fun n : ℕ ↦ 1 / φ n) := by
    rw [gaussMeasure_eq_zero_iff_volume_inter_Ico_eq_zero hmeas, inter_eq_left.mpr hsub,
      GenContFract.volume_borelBernsteinSet_eq_zero_iff hφ]
  have h1_iff : GenContFract.gaussMeasure (GenContFract.borelBernsteinSet φ) = 1 ↔
      ¬ Summable (fun n : ℕ ↦ 1 / φ n) := by
    rw [gaussMeasure_eq_one_iff_volume_Ico_eq_one hmeas hsub,
      GenContFract.volume_borelBernsteinSet_eq_one_iff hφ]
  refine ⟨?_, h0_iff, h1_iff, ?_, ?_⟩
  · by_cases hs : Summable (fun n : ℕ ↦ 1 / φ n)
    · exact Or.inl (h0_iff.mpr hs)
    · exact Or.inr (h1_iff.mpr hs)
  · intro hs
    rw [ae_iff]
    exact gaussMeasure_absolutelyContinuous_volume_Ico
      (ae_iff.mp (GenContFract.ae_eventually_cfDigit_lt_of_summable hφ hs))
  · intro hns
    rw [ae_iff]
    exact gaussMeasure_absolutelyContinuous_volume_Ico
      (ae_iff.mp (GenContFract.ae_frequently_cfDigit_ge_of_not_summable hφ hns))

/-! ## Concrete Non-Degenerate Witnesses -/

/-- Non-degenerate witness for the Gauss--Kuzmin partial-quotient law at `k = 1` and `k = 2`. -/
private theorem gaussMeasure_partialQuotient_one_witness (n : ℕ) :
    GenContFract.gaussMeasure.real
        {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧
          GenContFract.gaussDigit ((GenContFract.gaussMap : ℝ → ℝ)^[n] y) = (1 : ℤ)} =
        Real.log (4 / 3) / Real.log 2 ∧
      GenContFract.gaussMeasure.real
        {y : ℝ | y ∈ Icc (0 : ℝ) 1 ∧
          GenContFract.gaussDigit ((GenContFract.gaussMap : ℝ → ℝ)^[n] y) = (2 : ℤ)} =
        Real.log (9 / 8) / Real.log 2 ∧
      0 < Real.log (4 / 3) / Real.log 2 ∧
      Real.log (4 / 3) / Real.log 2 < 1 := by
  have h1 := gaussMeasure_partialQuotient_eq n (k := 1) (le_refl 1)
  have h2 := gaussMeasure_partialQuotient_eq n (k := 2) (by decide)
  norm_num at h1 h2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨h1, h2, div_pos (Real.log_pos (by norm_num)) hlog2, ?_⟩
  rw [div_lt_one hlog2]
  exact Real.log_lt_log (by norm_num) (by norm_num)

/-- Non-degenerate witness for Wirsing's `C¹` Perron--Frobenius contraction on the non-constant
probability density `f(x) = 2 x` on `[0, 1]`, demonstrating pointwise and `L¹([0, 1])`
geometric convergence at rate `(1 / 3)^n` toward `gaussDensity` from a non-stationary initial
density (`f(0) = 0 ≠ gaussDensity 0`). -/
private theorem perronFrobeniusTransfer_wirsingContraction_witness (n : ℕ) :
    (∀ x ∈ Icc (0 : ℝ) 1,
        |((GenContFract.gaussTransferOp)^[n] (fun t : ℝ ↦ 2 * t)) x -
            GenContFract.gaussDensity x| ≤
          (1 / 3 : ℝ) ^ n * (3174 / 169 : ℝ) * GenContFract.gaussDensity x) ∧
      (∫ x in Icc (0 : ℝ) 1,
          |((GenContFract.gaussTransferOp)^[n] (fun t : ℝ ↦ 2 * t)) x -
            GenContFract.gaussDensity x| ≤
        (1 / 3 : ℝ) ^ n * (3174 / 169 : ℝ)) ∧
      ((2 : ℝ) * 0 ≠ GenContFract.gaussDensity 0) ∧
      ((1 / 3 : ℝ) < (23 / 24 : ℝ)) := by
  have hf : ∀ x ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (fun t : ℝ ↦ 2 * t) 2 (Icc (0 : ℝ) 1) x := fun x _ ↦
    (((hasDerivAt_id x).const_mul (2 : ℝ)).congr_deriv (mul_one 2)).hasDerivWithinAt
  have hK : ∀ t ∈ Icc (0 : ℝ) 1,
      (13 / 10 + t) ^ 2 * |(2 * t) + (1 + t) * 2| ≤ (1587 / 50 : ℝ) := by
    intro t ht
    have h4t : 0 ≤ 4 * t + 2 := by linarith [ht.1]
    have heq : |(2 * t) + (1 + t) * 2| = 4 * t + 2 := by
      rw [show (2 * t) + (1 + t) * 2 = 4 * t + 2 by ring, abs_of_nonneg h4t]
    rw [heq]
    have h1 : (13 / 10 + t) ^ 2 ≤ (23 / 10 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by linarith [ht.1]) (by linarith [ht.2]) 2
    nlinarith [ht.1, ht.2]
  have hint : ∫ y in Icc (0 : ℝ) 1, (2 * y) = 1 := by
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hderiv : ∀ x ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x :=
      fun x _ ↦ (hasDerivAt_pow 2 x).congr_deriv (by ring)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((continuousOn_const.mul continuousOn_id).intervalIntegrable)]
    norm_num
  have hmain := perronFrobeniusTransfer_wirsingContraction n hf continuousOn_const hK
  have hconst : (1587 / 50 : ℝ) / (13 / 10 : ℝ) ^ 2 = 3174 / 169 := by norm_num
  simp only [hint, one_mul, hconst] at hmain
  have hne : (2 : ℝ) * 0 ≠ GenContFract.gaussDensity 0 := by
    have hpos : 0 < GenContFract.gaussDensity 0 := GenContFract.gaussDensity_pos le_rfl
    linarith
  exact ⟨hmain.1, hmain.2, hne, by norm_num⟩

private theorem three_not_mul_rat_sq (m : ℕ) (hm : m = 1 ∨ m = 2) (r : ℚ) :
    (m : ℚ) * r ^ 2 ≠ 3 := by
  intro hq
  rcases hm with rfl | rfl
  · have hq1 : (3 : ℝ) = (r : ℝ) ^ 2 := by
      have : r ^ 2 = 3 := by simpa only [Nat.cast_one, one_mul] using hq
      exact_mod_cast this.symm
    have hsq : ((|r| : ℚ) : ℝ) = Real.sqrt 3 := by
      rw [hq1, Real.sqrt_sq_eq_abs, Rat.cast_abs]
    exact Real.irrational_sqrt_three ⟨|r|, hsq⟩
  · have hq2 : (6 : ℝ) = ((2 * r : ℚ) : ℝ) ^ 2 := by
      have : (2 * r) ^ 2 = 6 := by
        have h2 : (2 : ℚ) * r ^ 2 = 3 := by simpa only [Nat.cast_ofNat] using hq
        linarith
      exact_mod_cast this.symm
    have hsq : ((|2 * r| : ℚ) : ℝ) = Real.sqrt 6 := by
      rw [hq2, Real.sqrt_sq_eq_abs, Rat.cast_abs]
    exact Real.irrational_sqrt_six ⟨|2 * r|, hsq⟩

private theorem not_rat_add_rat_mul_sqrt_two_eq_sqrt_three :
    ¬ ∃ u v : ℚ, (Real.sqrt 3 : ℝ) = (u : ℝ) + (v : ℝ) * Real.sqrt 2 := by
  rintro ⟨u, v, huv⟩
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : (3 : ℝ) = ((u ^ 2 + 2 * v ^ 2 : ℚ) : ℝ) + ((2 * u * v : ℚ) : ℝ) * Real.sqrt 2 := by
    have h1 := congrArg (· ^ 2) huv
    rw [hs3, add_sq] at h1
    push_cast
    nlinarith [hs2]
  have h2uv : 2 * u * v = 0 := by
    by_contra hne
    have hneR : ((2 * u * v : ℚ) : ℝ) ≠ 0 := Rat.cast_ne_zero.mpr hne
    have hmul : Real.sqrt 2 * ((2 * u * v : ℚ) : ℝ) =
        (((3 : ℚ) - (u ^ 2 + 2 * v ^ 2) : ℚ) : ℝ) := by
      push_cast
      push_cast at hsq
      linarith
    have hrat : Real.sqrt 2 = ((((3 : ℚ) - (u ^ 2 + 2 * v ^ 2)) / (2 * u * v) : ℚ) : ℝ) := by
      rw [Rat.cast_div]
      exact (eq_div_iff hneR).mpr hmul
    exact irrational_sqrt_two.ne_rat _ hrat
  have hq : u ^ 2 + 2 * v ^ 2 = 3 := by
    have hrat_eq : (3 : ℝ) = ((u ^ 2 + 2 * v ^ 2 : ℚ) : ℝ) := by rw [h2uv] at hsq; simpa using hsq
    exact_mod_cast hrat_eq.symm
  rcases mul_eq_zero.mp (by linarith [h2uv] : (2 * u) * v = 0) with hu2 | hv0
  · have hu0 : u = 0 := by linarith
    rw [hu0] at hq
    exact three_not_mul_rat_sq 2 (Or.inr rfl) v (by push_cast; linarith)
  · rw [hv0] at hq
    exact three_not_mul_rat_sq 1 (Or.inl rfl) u (by push_cast; linarith)

/-- Non-degenerate positive and negative witness for Serret's theorem: `√2` is `GL₂(ℤ)`-equivalent
to `(3√2 + 1) / (2√2 + 1)` (with identical continued-fraction tail), whereas `√2` and `√3` are
`GL₂(ℤ)`-inequivalent (and have disjoint continued-fraction tails). -/
private theorem serret_sqrt2_equiv_witness :
    (∃ M : GL (Fin 2) ℤ,
        (3 * Real.sqrt 2 + 1) / (2 * Real.sqrt 2 + 1) =
          gl2zAction (M : Matrix (Fin 2) (Fin 2) ℤ) (Real.sqrt 2)) ∧
      (∃ m n : ℕ, ∀ k : ℕ,
        Dynamics.cfPartQuot (Real.sqrt 2) (m + k) =
          Dynamics.cfPartQuot ((3 * Real.sqrt 2 + 1) / (2 * Real.sqrt 2 + 1)) (n + k)) ∧
      (¬ ∃ M : GL (Fin 2) ℤ,
        Real.sqrt 3 = gl2zAction (M : Matrix (Fin 2) (Fin 2) ℤ) (Real.sqrt 2)) ∧
      (¬ ∃ m n : ℕ, ∀ k : ℕ,
        Dynamics.cfPartQuot (Real.sqrt 2) (m + k) =
          Dynamics.cfPartQuot (Real.sqrt 3) (n + k)) := by
  let A₀ : Matrix (Fin 2) (Fin 2) ℤ := !![3, 1; 2, 1]
  let B₀ : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -2, 3]
  have hAB₀ : A₀ * B₀ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  have hBA₀ : B₀ * A₀ = 1 := by ext i j; fin_cases i <;> fin_cases j <;> decide
  let M₀ : GL (Fin 2) ℤ := ⟨A₀, B₀, hAB₀, hBA₀⟩
  have hM₀_eq : (3 * Real.sqrt 2 + 1) / (2 * Real.sqrt 2 + 1) =
      gl2zAction (M₀ : Matrix (Fin 2) (Fin 2) ℤ) (Real.sqrt 2) := by
    rw [gl2zAction_def]; simp [M₀, A₀]
  have hirr_val : Irrational ((3 * Real.sqrt 2 + 1) / (2 * Real.sqrt 2 + 1)) := by
    rw [hM₀_eq]; exact gl2zAction_irrational M₀ irrational_sqrt_two
  have htail_pos : ∃ m n : ℕ, ∀ k : ℕ,
      Dynamics.cfPartQuot (Real.sqrt 2) (m + k) =
        Dynamics.cfPartQuot ((3 * Real.sqrt 2 + 1) / (2 * Real.sqrt 2 + 1)) (n + k) :=
    (serretTheorem_gl2zOrbit_iff_sameContinuedTail irrational_sqrt_two hirr_val).mp ⟨M₀, hM₀_eq⟩
  have hnot_equiv : ¬ ∃ M : GL (Fin 2) ℤ,
      Real.sqrt 3 = gl2zAction (M : Matrix (Fin 2) (Fin 2) ℤ) (Real.sqrt 2) := by
    rintro ⟨M, hM⟩
    rw [gl2zAction_def] at hM
    set a : ℤ := (M : Matrix (Fin 2) (Fin 2) ℤ) 0 0
    set b : ℤ := (M : Matrix (Fin 2) (Fin 2) ℤ) 0 1
    set c : ℤ := (M : Matrix (Fin 2) (Fin 2) ℤ) 1 0
    set d : ℤ := (M : Matrix (Fin 2) (Fin 2) ℤ) 1 1
    have hden_pos : (c : ℝ) * Real.sqrt 2 + (d : ℝ) ≠ 0 :=
      gl2zAction_denom_ne_zero M irrational_sqrt_two
    have hden_conj : (d : ℚ) ^ 2 - 2 * (c : ℚ) ^ 2 ≠ 0 := by
      intro h0
      have hcd : (d : ℝ) ^ 2 = 2 * (c : ℝ) ^ 2 := by
        have hR : (d : ℝ) ^ 2 - 2 * (c : ℝ) ^ 2 = 0 := by exact_mod_cast h0
        linarith
      by_cases hc0 : c = 0
      · have hd0R : (d : ℝ) ^ 2 = 0 := by simpa [hc0] using hcd
        have hd0 : d = 0 := Int.cast_eq_zero.mp (sq_eq_zero_iff.mp hd0R)
        apply hden_pos; rw [hc0, hd0]; simp
      · have hcR : (c : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hc0
        have hsq : Real.sqrt 2 ^ 2 = ((d : ℝ) / (c : ℝ)) ^ 2 := by
          rw [Real.sq_sqrt (by norm_num), div_pow, hcd]; field_simp [hcR]
        rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with h | h
        · exact irrational_sqrt_two.ne_rat ((d : ℚ) / (c : ℚ)) (by push_cast; exact h)
        · exact irrational_sqrt_two.ne_rat ((-d : ℚ) / (c : ℚ)) (by push_cast; rw [h]; ring)
    have hconj_ne : (d : ℝ) ^ 2 - 2 * (c : ℝ) ^ 2 ≠ 0 := by exact_mod_cast hden_conj
    let u : ℚ := (b * d - 2 * a * c : ℤ) / ((d : ℚ) ^ 2 - 2 * (c : ℚ) ^ 2)
    let v : ℚ := (a * d - b * c : ℤ) / ((d : ℚ) ^ 2 - 2 * (c : ℚ) ^ 2)
    have hsqrt3 : Real.sqrt 3 = (u : ℝ) + (v : ℝ) * Real.sqrt 2 := by
      have hnum : ((a : ℝ) * Real.sqrt 2 + (b : ℝ)) * ((d : ℝ) - (c : ℝ) * Real.sqrt 2) =
          ((b : ℝ) * (d : ℝ) - 2 * (a : ℝ) * (c : ℝ)) +
            ((a : ℝ) * (d : ℝ) - (b : ℝ) * (c : ℝ)) * Real.sqrt 2 := by
        ring_nf; rw [Real.sq_sqrt (by norm_num)]; ring
      have hden : ((c : ℝ) * Real.sqrt 2 + (d : ℝ)) * ((d : ℝ) - (c : ℝ) * Real.sqrt 2) =
          (d : ℝ) ^ 2 - 2 * (c : ℝ) ^ 2 := by
        ring_nf; rw [Real.sq_sqrt (by norm_num)]
      have hdc : (d : ℝ) - (c : ℝ) * Real.sqrt 2 ≠ 0 := by
        intro hz
        have h0 : ((c : ℝ) * Real.sqrt 2 + (d : ℝ)) * ((d : ℝ) - (c : ℝ) * Real.sqrt 2) = 0 := by
          rw [hz, mul_zero]
        rw [hden] at h0; exact hconj_ne h0
      rw [hM]; dsimp [u, v]; push_cast
      rw [← mul_div_mul_right _ _ hdc, hnum, hden]
      ring
    exact not_rat_add_rat_mul_sqrt_two_eq_sqrt_three ⟨u, v, hsqrt3⟩
  have hnot_tail : ¬ ∃ m n : ℕ, ∀ k : ℕ,
      Dynamics.cfPartQuot (Real.sqrt 2) (m + k) = Dynamics.cfPartQuot (Real.sqrt 3) (n + k) :=
    fun h ↦ hnot_equiv ((serretTheorem_gl2zOrbit_iff_sameContinuedTail irrational_sqrt_two
      Real.irrational_sqrt_three).mpr h)
  exact ⟨⟨M₀, hM₀_eq⟩, htail_pos, hnot_equiv, hnot_tail⟩

/-- Non-degenerate witness for the Borel--Bernstein 0--1 dichotomy under both Lebesgue measure and
Gauss measure: divergence for `φ(n) = n`, convergence for `φ(n) = n²`, and golden-ratio
membership separation. -/
private theorem borelBernstein_harmonic_sq_witness :
    volume (GenContFract.borelBernsteinSet (fun n : ℕ ↦ (n : ℝ))) = 1 ∧
      GenContFract.gaussMeasure (GenContFract.borelBernsteinSet (fun n : ℕ ↦ (n : ℝ))) = 1 ∧
      volume (GenContFract.borelBernsteinSet (fun n : ℕ ↦ (n : ℝ) ^ 2)) = 0 ∧
      GenContFract.gaussMeasure (GenContFract.borelBernsteinSet (fun n : ℕ ↦ (n : ℝ) ^ 2)) = 0 ∧
      ((Real.sqrt 5 - 1) / 2 ∈ GenContFract.borelBernsteinSet (fun _ ↦ 1) ∧
        (Real.sqrt 5 - 1) / 2 ∉ GenContFract.borelBernsteinSet (fun n : ℕ ↦ (n : ℝ))) := by
  have h1 := GenContFract.borelBernstein_harmonic_witness
  have h2 := GenContFract.borelBernstein_sq_witness
  have h3 := GenContFract.borelBernstein_golden_ratio_witness
  have hG1 : GenContFract.gaussMeasure
      (GenContFract.borelBernsteinSet (fun n : ℕ ↦ (n : ℝ))) = 1 :=
    (gaussMeasure_eq_one_iff_volume_Ico_eq_one
      (GenContFract.measurableSet_borelBernsteinSet _)
      (GenContFract.borelBernsteinSet_subset_Ico _)).mpr h1.1
  have hG2 : GenContFract.gaussMeasure
      (GenContFract.borelBernsteinSet (fun n : ℕ ↦ (n : ℝ) ^ 2)) = 0 := by
    rw [gaussMeasure_eq_zero_iff_volume_inter_Ico_eq_zero
      (GenContFract.measurableSet_borelBernsteinSet _),
      inter_eq_left.mpr (GenContFract.borelBernsteinSet_subset_Ico _)]
    exact h2.1
  exact ⟨h1.1, hG1, h2.1, hG2, h3⟩

end PaperLib.NumberTheory.ContinuedFractions
