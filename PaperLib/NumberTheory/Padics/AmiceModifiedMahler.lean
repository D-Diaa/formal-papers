/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Transform
public import PaperLib.NumberTheory.Padics.ModifiedMahlerBasis
public import Mathlib.RingTheory.PowerSeries.Binomial

import PaperLib.NumberTheory.Padics.ModifiedMahlerMatrix
import Mathlib.Algebra.CharZero.Infinite
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Algebra
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Multiplicity
import Mathlib.NumberTheory.Padics.PadicNorm
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.NumberTheory.Padics.Distribution.Amice.Product
import TauCeti.NumberTheory.Padics.MahlerBasis.Basic
import TauCeti.NumberTheory.Padics.Measure.ExtendCoefficients.Basic
import TauCeti.NumberTheory.Padics.Measure.Moments
import TauCeti.NumberTheory.Padics.RingHoms

/-!
# Locally Analytic Distributions, Amice Transforms, and Modified Mahler Bases

Bridges `TauCeti`'s locally analytic distributions and Amice power-series transforms on `ℤ_[p]`
with `PaperLib`'s iterated Fermat-quotient and modified Mahler bases and Mazur's regularized
Bernoulli measures, proved under standard Lean axioms:

1. **Dirac distributions & convolution** (`diracDist`, `addMeasureConv`, `distConv`): embeds
   Dirac measures into `LocallyAnalyticDistribution p K`, proves
   `amiceTransform_dirac_eq_geomBinomial` and `amiceTransform_convolution_mul_compat`, and derives
   stage-seminorm submultiplicativity.
2. **Polynomial density & exactness** (`compatibleStageFunctionals_polynomialDense`,
   `polynomialTruncation_mahlerDegree_exact`): proves `(amicePolynomial p h n a).natDegree = n`,
   characterizes `amiceTerm` membership in `polynomialSubmodule` by `n ≤ k`, and establishes
   density of polynomial subspaces for `compatibleStageFunctionals`.
3. **Triangular Mahler transitions & lifts** (`PadicInt.binomialPoly`, `mahlerRationalCoeff`,
   `fermatIterPoly_mahlerExpansion_triangular`): proves Newton Mahler expansions on
   `PadicInt.binomialPoly`, bridges `modifiedMahlerExp`, `mahlerToModifiedEntry`, and
   `modifiedMahlerMap` from `ModifiedMahlerBasis`/`ModifiedMahlerMatrix`, proves unitriangularity
   and `p`-adic unit diagonals, and lifts `modifiedMahlerMap` and `fermatIterMap` to
   `TauCeti.LocallyAnalytic p K K`.
4. **Mazur–Bernoulli witnesses** (`mazurBernoulliSeries`, `mazurBernoulliMeasure`,
   `mazurBernoulliDist`): proves the Amice functional equation, stage seminorm `≤ 1`, constant
   term `(c - 1) / 2`, and explicit `p = 3` non-degeneracy witnesses.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

namespace PaperLib.NumberTheory.AmiceModifiedMahler

open TauCeti

/-! ### 1. Dirac Distributions, Additive Convolution & Amice Transform Compatibility -/

section AdditiveMeasureConvolution

variable {p : ℕ} [Fact p.Prime] {K : Type*} [NontriviallyNormedField K]

/-- Right convolution of `f : C(ℤ_[p], K)` against an additive measure `ν`. -/
noncomputable def addConvolveFun (ν : AbstractMeasure ℤ_[p] K K) (f : C(ℤ_[p], K)) :
    C(ℤ_[p], K) :=
  (AbstractMeasure.convolveFunRight (AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd ν)
    (f.comp ⟨Homeomorph.ofAdd.symm, Homeomorph.ofAdd.symm.continuous⟩)).comp
      ⟨Homeomorph.ofAdd, Homeomorph.ofAdd.continuous⟩

/-- Pointwise formula `(addConvolveFun ν f) x = ν (fun y ↦ f (x + y))`. -/
@[simp]
theorem addConvolveFun_apply (ν : AbstractMeasure ℤ_[p] K K) (f : C(ℤ_[p], K)) (x : ℤ_[p]) :
    addConvolveFun ν f x =
      ν ⟨fun y ↦ f (x + y), f.continuous.comp (continuous_const_add x)⟩ := by
  rw [addConvolveFun, ContinuousMap.comp_apply, AbstractMeasure.convolveFunRight_apply,
    AbstractMeasure.arrowCongrLeft_apply]
  congr 1

@[simp]
theorem addConvolveFun_dirac_zero (f : C(ℤ_[p], K)) :
    addConvolveFun (AbstractMeasure.dirac K 0) f = f := by ext y; simp

/-- Additive convolution of two `K`-valued measures on `ℤ_[p]`, transported from
`D(Multiplicative ℤ_[p], K)` along `Homeomorph.ofAdd`. -/
noncomputable def addMeasureConv (μ ν : AbstractMeasure ℤ_[p] K K) :
    AbstractMeasure ℤ_[p] K K :=
  AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd.symm
    (AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd μ *
      AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd ν)

theorem addMeasureConv_def (μ ν : AbstractMeasure ℤ_[p] K K) :
    addMeasureConv μ ν = AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd.symm
      (AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd μ *
        AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd ν) := by rw [addMeasureConv]

@[simp]
theorem addMeasureConv_apply (μ ν : AbstractMeasure ℤ_[p] K K) (f : C(ℤ_[p], K)) :
    addMeasureConv μ ν f = μ (addConvolveFun ν f) := by
  rw [addMeasureConv_def, AbstractMeasure.arrowCongrLeft_apply, AbstractMeasure.mul_apply,
    AbstractMeasure.arrowCongrLeft_apply, addConvolveFun]

theorem addMeasureConv_apply_eq (μ ν : AbstractMeasure ℤ_[p] K K) (f : C(ℤ_[p], K)) :
    addMeasureConv μ ν f =
      μ ⟨fun x ↦ ν ⟨fun y ↦ f (x + y), f.continuous.comp (continuous_const_add x)⟩,
        (addConvolveFun ν f).continuous.congr (addConvolveFun_apply ν f)⟩ := by
  rw [addMeasureConv_apply]; congr 1; ext x; exact addConvolveFun_apply ν f x

@[simp]
theorem addMeasureConv_dirac_dirac (x y : ℤ_[p]) :
    addMeasureConv (AbstractMeasure.dirac K x) (AbstractMeasure.dirac K y) =
      AbstractMeasure.dirac K (x + y) := by ext f; simp

theorem addMeasureConv_comm (μ ν : AbstractMeasure ℤ_[p] K K) :
    addMeasureConv μ ν = addMeasureConv ν μ := by
  rw [addMeasureConv_def, mul_comm, ← addMeasureConv_def]

theorem addMeasureConv_assoc (μ ν ρ : AbstractMeasure ℤ_[p] K K) :
    addMeasureConv (addMeasureConv μ ν) ρ = addMeasureConv μ (addMeasureConv ν ρ) := by
  simp only [addMeasureConv_def, ← AbstractMeasure.arrowCongrLeft_symm]
  have hsymm : ∀ m : AbstractMeasure (Multiplicative ℤ_[p]) K K,
      AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd
        ((AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd).symm m) = m :=
    fun m ↦ LinearEquiv.apply_symm_apply _ m
  rw [hsymm, hsymm, mul_assoc]

@[simp]
theorem addMeasureConv_dirac_zero (μ : AbstractMeasure ℤ_[p] K K) :
    addMeasureConv μ (AbstractMeasure.dirac K 0) = μ := by ext f; simp

@[simp]
theorem dirac_zero_addMeasureConv (μ : AbstractMeasure ℤ_[p] K K) :
    addMeasureConv (AbstractMeasure.dirac K 0) μ = μ := by
  rw [addMeasureConv_comm, addMeasureConv_dirac_zero]

end AdditiveMeasureConvolution

section DiracAndConvolution

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
  [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

variable (p K) in
/-- The Dirac locally analytic distribution at `x : ℤ_[p]` with values in `K`. -/
noncomputable def diracDist (x : ℤ_[p]) : LocallyAnalyticDistribution p K :=
  LocallyAnalyticDistribution.ofMeasure (AbstractMeasure.dirac K x)

theorem diracDist_def (x : ℤ_[p]) :
    diracDist p K x = LocallyAnalyticDistribution.ofMeasure (AbstractMeasure.dirac K x) := by
  rw [diracDist]

@[simp]
theorem diracDist_apply_eval (x : ℤ_[p]) (f : LocallyAnalytic p K K) :
    (diracDist p K x : Module.Dual K (LocallyAnalytic p K K)) f = LocallyAnalytic.eval K f x := by
  rw [diracDist_def, LocallyAnalyticDistribution.coe_ofMeasure_apply, AbstractMeasure.dirac_apply]

theorem diracDist_apply_mahlerTerm (x : ℤ_[p]) (e : K) (n : ℕ) :
    (diracDist p K x : Module.Dual K (LocallyAnalytic p K K))
        (LocallyAnalytic.mahlerTerm p K e n) = Ring.choose x n • e := by
  rw [diracDist_apply_eval, LocallyAnalytic.eval_mahlerTerm, PadicInt.mahlerTerm_apply,
    mahler_apply]

theorem stage_diracDist (h : ℕ) (x : ℤ_[p]) (c : AnalyticStage p h K) :
    LocallyAnalyticDistribution.stage h (diracDist p K x) c = AnalyticStage.eval K c x := by
  rw [diracDist_def, LocallyAnalyticDistribution.stage_ofMeasure,
    ContinuousLinearMap.comp_apply, AbstractMeasure.coe_toCLMEquiv, AbstractMeasure.dirac_apply]

theorem stage_diracDist_amiceTerm (h n : ℕ) (x : ℤ_[p]) (e : K) :
    LocallyAnalyticDistribution.stage h (diracDist p K x) (AnalyticStage.amiceTerm p h n e) =
      ((n / p ^ h).factorial : K) * e * (Ring.choose x n • (1 : K)) := by
  rw [stage_diracDist, AnalyticStage.eval_amiceTerm, PadicInt.mahlerTerm_apply, mahler_apply,
    ← Nat.cast_smul_eq_nsmul K, smul_eq_mul, Algebra.smul_def, Algebra.smul_def, mul_one]; ring

theorem stageSeminorm_diracDist_le (h : ℕ) (x : ℤ_[p]) :
    LocallyAnalyticDistribution.stageSeminorm h (diracDist p K x) ≤ 1 := by
  rw [LocallyAnalyticDistribution.stageSeminorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
  rw [one_mul, stage_diracDist]
  exact ((AnalyticStage.eval K c).norm_coe_le_norm x).trans (AnalyticStage.norm_eval_le K c)

theorem stageSeminorm_diracDist_eq_one (h : ℕ) (x : ℤ_[p]) :
    LocallyAnalyticDistribution.stageSeminorm h (diracDist p K x) = 1 := by
  refine le_antisymm (stageSeminorm_diracDist_le h x) ?_
  have hev : LocallyAnalyticDistribution.stage h (diracDist p K x)
      (ZeroAtInftyContinuousMap.single (PadicInt.toZModPow h x, 0) (1 : K)) = 1 := by
    rw [stage_diracDist, AnalyticStage.eval_apply]
    simp_rw [show ∀ n : ℕ, ((PadicInt.discHomeomorph p h).symm x).2 ^ n •
        ZeroAtInftyContinuousMap.single (PadicInt.toZModPow h x, 0) (1 : K)
          (PadicInt.toZModPow h x, n) = if n = 0 then (1 : K) else 0 by
      rintro (_ | n) <;> simp [ZeroAtInftyContinuousMap.single_eq_same,
        ZeroAtInftyContinuousMap.single_eq_of_ne], tsum_ite_eq]
  have h1 := (LocallyAnalyticDistribution.stage h (diracDist p K x)).le_opNorm
    (ZeroAtInftyContinuousMap.single (PadicInt.toZModPow h x, 0) (1 : K))
  rw [hev, ZeroAtInftyContinuousMap.norm_single, norm_one, mul_one] at h1
  rwa [LocallyAnalyticDistribution.stageSeminorm_apply]

/-- **Amice transform of a Dirac distribution**: `amiceTransform (diracDist p K x)` equals
`PowerSeries.binomialSeries K x`. -/
@[simp]
theorem amiceTransform_dirac_eq_geomBinomial (x : ℤ_[p]) :
    LocallyAnalyticDistribution.amiceTransform (diracDist p K x) =
      PowerSeries.binomialSeries K x := by
  rw [diracDist_def, LocallyAnalyticDistribution.amiceTransform_ofMeasure,
    AbstractMeasure.amiceTransform_dirac]

theorem coeff_amiceTransform_diracDist (x : ℤ_[p]) (n : ℕ) :
    (LocallyAnalyticDistribution.amiceTransform (diracDist p K x)).coeff n =
      Ring.choose x n • (1 : K) := by
  rw [amiceTransform_dirac_eq_geomBinomial, PowerSeries.binomialSeries_coeff]

theorem amiceTransform_diracDist_natCast (d : ℕ) :
    LocallyAnalyticDistribution.amiceTransform (diracDist p K (d : ℤ_[p])) =
      (1 + PowerSeries.X) ^ d := by
  rw [amiceTransform_dirac_eq_geomBinomial, PowerSeries.binomialSeries_nat]

omit [CompleteSpace K] in
private lemma amiceTransform_a_arrowCongrLeft (μ : AbstractMeasure ℤ_[p] K K) :
    AbstractMeasure.amiceTransformₐ (AbstractMeasure.arrowCongrLeft Homeomorph.ofAdd μ) =
      AbstractMeasure.amiceTransform μ := by
  ext n; rw [AbstractMeasure.coeff_amiceTransformₐ, AbstractMeasure.arrowCongrLeft_apply,
    AbstractMeasure.coeff_amiceTransform]; congr 1

omit [CompleteSpace K] in
/-- The Amice transform sends additive measure convolution to power-series multiplication. -/
@[simp]
theorem amiceTransform_addMeasureConv (μ ν : AbstractMeasure ℤ_[p] K K) :
    AbstractMeasure.amiceTransform (addMeasureConv μ ν) =
      AbstractMeasure.amiceTransform μ * AbstractMeasure.amiceTransform ν := by
  rw [← amiceTransform_a_arrowCongrLeft (addMeasureConv μ ν), addMeasureConv_def,
    ← AbstractMeasure.arrowCongrLeft_symm, LinearEquiv.apply_symm_apply, map_mul,
    amiceTransform_a_arrowCongrLeft, amiceTransform_a_arrowCongrLeft]

theorem amiceTransform_ofMeasure_addMeasureConv (μ ν : AbstractMeasure ℤ_[p] K K) :
    LocallyAnalyticDistribution.amiceTransform
        (LocallyAnalyticDistribution.ofMeasure (addMeasureConv μ ν)) =
      LocallyAnalyticDistribution.amiceTransform (LocallyAnalyticDistribution.ofMeasure μ) *
        LocallyAnalyticDistribution.amiceTransform (LocallyAnalyticDistribution.ofMeasure ν) := by
  simp only [LocallyAnalyticDistribution.amiceTransform_ofMeasure, amiceTransform_addMeasureConv]

section DistConvolution

variable [NormedAlgebra ℚ_[p] K]

/-- Convolution of locally analytic distributions via open-disc Amice transform multiplication. -/
noncomputable def distConv (μ ν : LocallyAnalyticDistribution p K) :
    LocallyAnalyticDistribution p K :=
  LocallyAnalyticDistribution.ofOnOpenDisc p
    ((LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ).mul
      (LocallyAnalyticDistribution.onOpenDisc_amiceTransform ν))

theorem distConv_def (μ ν : LocallyAnalyticDistribution p K) :
    distConv μ ν = LocallyAnalyticDistribution.ofOnOpenDisc p
      ((LocallyAnalyticDistribution.onOpenDisc_amiceTransform μ).mul
        (LocallyAnalyticDistribution.onOpenDisc_amiceTransform ν)) := by rw [distConv]

/-- **Multiplicative compatibility of the Amice transform**:
`amiceTransform (distConv μ ν) = amiceTransform μ * amiceTransform ν`. -/
@[simp]
theorem amiceTransform_convolution_mul_compat (μ ν : LocallyAnalyticDistribution p K) :
    LocallyAnalyticDistribution.amiceTransform (distConv μ ν) =
      LocallyAnalyticDistribution.amiceTransform μ *
        LocallyAnalyticDistribution.amiceTransform ν := by
  rw [distConv_def, LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc]

@[simp]
theorem ofMeasure_addMeasureConv (μ ν : AbstractMeasure ℤ_[p] K K) :
    LocallyAnalyticDistribution.ofMeasure (addMeasureConv μ ν) =
      distConv (LocallyAnalyticDistribution.ofMeasure μ)
        (LocallyAnalyticDistribution.ofMeasure ν) :=
  LocallyAnalyticDistribution.amiceTransform_injective <| by
    rw [amiceTransform_convolution_mul_compat, amiceTransform_ofMeasure_addMeasureConv]

theorem distConv_comm (μ ν : LocallyAnalyticDistribution p K) : distConv μ ν = distConv ν μ :=
  LocallyAnalyticDistribution.amiceTransform_injective <| by
    simp only [amiceTransform_convolution_mul_compat, mul_comm]

theorem distConv_assoc (μ ν ρ : LocallyAnalyticDistribution p K) :
    distConv (distConv μ ν) ρ = distConv μ (distConv ν ρ) :=
  LocallyAnalyticDistribution.amiceTransform_injective <| by
    simp only [amiceTransform_convolution_mul_compat, mul_assoc]

@[simp]
theorem distConv_dirac_zero (μ : LocallyAnalyticDistribution p K) :
    distConv μ (diracDist p K 0) = μ :=
  LocallyAnalyticDistribution.amiceTransform_injective <| by
    rw [amiceTransform_convolution_mul_compat, amiceTransform_dirac_eq_geomBinomial,
      PowerSeries.binomialSeries_zero, mul_one]

@[simp]
theorem dirac_zero_distConv (μ : LocallyAnalyticDistribution p K) :
    distConv (diracDist p K 0) μ = μ := by rw [distConv_comm, distConv_dirac_zero]

@[simp]
theorem distConv_dirac_dirac (x y : ℤ_[p]) :
    distConv (diracDist p K x) (diracDist p K y) = diracDist p K (x + y) :=
  LocallyAnalyticDistribution.amiceTransform_injective <| by
    simp only [amiceTransform_convolution_mul_compat, amiceTransform_dirac_eq_geomBinomial,
      ← PowerSeries.binomialSeries_add]

theorem stageSeminorm_distConv_le (h : ℕ) (μ ν : LocallyAnalyticDistribution p K) :
    LocallyAnalyticDistribution.stageSeminorm h (distConv μ ν) ≤
      LocallyAnalyticDistribution.stageSeminorm h μ *
        LocallyAnalyticDistribution.stageSeminorm h ν := by
  rw [LocallyAnalyticDistribution.stageSeminorm_eq_amiceDualNorm,
    LocallyAnalyticDistribution.stageSeminorm_eq_amiceDualNorm,
    LocallyAnalyticDistribution.stageSeminorm_eq_amiceDualNorm,
    amiceTransform_convolution_mul_compat]
  refine TauCeti.amiceDualNorm_mul_le ?_ ?_
  · simpa only [norm_natCast_eq_norm_padic (p := p)] using
      LocallyAnalyticDistribution.bddAbove_norm_coeff_amiceTransform_mul_norm_factorial μ h
  · simpa only [norm_natCast_eq_norm_padic (p := p)] using
      LocallyAnalyticDistribution.bddAbove_norm_coeff_amiceTransform_mul_norm_factorial ν h

end DistConvolution

end DiracAndConvolution

/-! ### 2. Polynomial Submodules, Density of Compatible Functionals & Exact Truncation -/

section PolynomialDensityAndExactness

variable {p : ℕ} [hp : Fact p.Prime] {K : Type*} [NontriviallyNormedField K]
  [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

theorem stage_tendsto_polynomialTruncation (μ : LocallyAnalyticDistribution p K) (h : ℕ)
    (c : AnalyticStage p h K) :
    Tendsto (fun k ↦ LocallyAnalyticDistribution.stage h μ
        (AnalyticStage.polynomialTruncation K k c))
      atTop (𝓝 (LocallyAnalyticDistribution.stage h μ c)) :=
  (LocallyAnalyticDistribution.stage h μ).continuous.continuousAt.tendsto.comp
    (AnalyticStage.tendsto_polynomialTruncation K c)

omit hp [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [CompleteSpace K] in
theorem compatibleStageFunctional_tendsto_polynomialTruncation
    (f : ∀ h : ℕ, AnalyticStage p h K →L[K] K) (h : ℕ) (c : AnalyticStage p h K) :
    Tendsto (fun k ↦ f h (AnalyticStage.polynomialTruncation K k c)) atTop (𝓝 (f h c)) :=
  (f h).continuous.continuousAt.tendsto.comp (AnalyticStage.tendsto_polynomialTruncation K c)

theorem compatibleStageFunctionals_eq_of_eqOn_polynomialSubmodule
    (f g : LocallyAnalyticDistribution.compatibleStageFunctionals p K)
    (hfg : ∀ (h k : ℕ) (c : AnalyticStage p h K),
      c ∈ AnalyticStage.polynomialSubmodule K k → f.1 h c = g.1 h c) :
    f = g := by
  ext1; funext h; ext1 c
  refine tendsto_nhds_unique (compatibleStageFunctional_tendsto_polynomialTruncation f.1 h c) ?_
  rw [show (fun k ↦ f.1 h (AnalyticStage.polynomialTruncation K k c)) =
      (fun k ↦ g.1 h (AnalyticStage.polynomialTruncation K k c)) from
    funext fun k ↦ hfg h k _ (AnalyticStage.polynomialTruncation_mem K c)]
  exact compatibleStageFunctional_tendsto_polynomialTruncation g.1 h c

theorem compatibleStageFunctionals_eq_of_eqOn_polynomialAddSubgroup
    (f g : LocallyAnalyticDistribution.compatibleStageFunctionals p K)
    (hfg : ∀ (h k : ℕ) (c : AnalyticStage p h K),
      c ∈ AnalyticStage.polynomialAddSubgroup k → f.1 h c = g.1 h c) :
    f = g :=
  compatibleStageFunctionals_eq_of_eqOn_polynomialSubmodule f g fun h k c hc ↦
    hfg h k c ((AnalyticStage.mem_polynomialAddSubgroup c).mpr
      ((AnalyticStage.mem_polynomialSubmodule K c).mp hc))

omit hp [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [CompleteSpace K] in
theorem compatibleStageFunctionals_eq_zero_of_single
    (f : ∀ h : ℕ, AnalyticStage p h K →L[K] K)
    (hf : ∀ (h : ℕ) (a : ZMod (p ^ h)) (n : ℕ),
      f h (ZeroAtInftyContinuousMap.single (a, n) 1) = 0) :
    f = 0 := by
  funext h
  refine ZeroAtInftyContinuousMap.continuousLinearMap_ext_single_one fun ⟨a, n⟩ ↦ ?_
  simpa only [Pi.zero_apply, zero_apply] using hf h a n

theorem ext_polynomialSubmodule {μ ν : LocallyAnalyticDistribution p K}
    (hμν : ∀ (h k : ℕ) (c : AnalyticStage p h K),
      c ∈ AnalyticStage.polynomialSubmodule K k →
        LocallyAnalyticDistribution.stage h μ c = LocallyAnalyticDistribution.stage h ν c) :
    μ = ν := by
  apply LocallyAnalyticDistribution.stagesEquiv.injective
  refine compatibleStageFunctionals_eq_of_eqOn_polynomialSubmodule _ _ fun h k c hc ↦ ?_
  simpa only [LocallyAnalyticDistribution.stagesEquiv_apply] using hμν h k c hc

private lemma poly_C_factorial_mul_amicePolynomial (h n : ℕ) (a : ℤ_[p]) :
    Polynomial.C (n.factorial : ℤ_[p]) * amicePolynomial p h n a =
      Polynomial.C ((n / p ^ h).factorial : ℤ_[p]) *
        ((descPochhammer ℤ_[p] n).comp
          (Polynomial.C a + Polynomial.C ((p : ℤ_[p]) ^ h) * Polynomial.X)) := by
  refine Polynomial.funext fun w ↦ ?_
  simp only [Polynomial.eval_mul, Polynomial.eval_C, eval_amicePolynomial, Polynomial.eval_comp,
    Polynomial.eval_add, Polynomial.eval_X]
  have hchoose := Ring.descPochhammer_eq_factorial_smul_choose (a + (p : ℤ_[p]) ^ h * w) n
  rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, ← Polynomial.eval_map,
    descPochhammer_map, nsmul_eq_mul] at hchoose
  rw [hchoose]; ring

theorem factorial_mul_coeff_amicePolynomial (h n : ℕ) (a : ℤ_[p]) :
    (n.factorial : ℤ_[p]) * (amicePolynomial p h n a).coeff n =
      ((n / p ^ h).factorial : ℤ_[p]) * ((p : ℤ_[p]) ^ h) ^ n := by
  have hp_ne : (p : ℤ_[p]) ^ h ≠ 0 := pow_ne_zero h (Nat.cast_ne_zero.mpr hp.out.ne_zero)
  set Q : Polynomial ℤ_[p] := Polynomial.C a + Polynomial.C ((p : ℤ_[p]) ^ h) * Polynomial.X
  have hQ_deg : Q.natDegree = 1 := by
    dsimp only [Q]; rw [add_comm, Polynomial.natDegree_add_C, Polynomial.natDegree_C_mul hp_ne,
      Polynomial.natDegree_X]
  have hQ_lc : Q.leadingCoeff = (p : ℤ_[p]) ^ h := by
    rw [Polynomial.leadingCoeff, hQ_deg]; dsimp only [Q]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C, one_ne_zero, ↓reduceIte, zero_add,
      Polynomial.coeff_C_mul, Polynomial.coeff_X_one, mul_one]
  have hcomp_deg : ((descPochhammer ℤ_[p] n).comp Q).natDegree = n := by
    rw [Polynomial.natDegree_comp, descPochhammer_natDegree, hQ_deg, mul_one]
  have hcomp_lc : ((descPochhammer ℤ_[p] n).comp Q).leadingCoeff = ((p : ℤ_[p]) ^ h) ^ n := by
    rw [Polynomial.leadingCoeff_comp (by rw [hQ_deg]; exact one_ne_zero),
      (monic_descPochhammer ℤ_[p] n).leadingCoeff, one_mul, descPochhammer_natDegree, hQ_lc]
  have hcoeff := congrArg (fun P : Polynomial ℤ_[p] ↦ P.coeff n)
    (poly_C_factorial_mul_amicePolynomial h n a)
  simp only [Polynomial.coeff_C_mul] at hcoeff
  rw [hcoeff, show ((descPochhammer ℤ_[p] n).comp Q).coeff n =
      ((descPochhammer ℤ_[p] n).comp Q).leadingCoeff by rw [Polynomial.leadingCoeff, hcomp_deg],
    hcomp_lc]

/-- Exact polynomial degree `(amicePolynomial p h n a).natDegree = n`. -/
theorem natDegree_amicePolynomial (h n : ℕ) (a : ℤ_[p]) :
    (amicePolynomial p h n a).natDegree = n := by
  have hnz : (amicePolynomial p h n a).coeff n ≠ 0 := fun h0 ↦ by
    have heq := factorial_mul_coeff_amicePolynomial h n a
    rw [h0, mul_zero] at heq
    exact (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
      (pow_ne_zero _ (pow_ne_zero _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)))) heq.symm
  exact le_antisymm (natDegree_amicePolynomial_le h n a) (Polynomial.le_natDegree_of_ne_zero hnz)

private lemma isSMulRegular_natCast_of_prime {E : Type*} [AddCommMonoid E] [Module ℤ_[p] E]
    (hpE : IsSMulRegular E (p : ℤ_[p])) : ∀ m : ℕ, m ≠ 0 → IsSMulRegular E (m : ℤ_[p])
  | 0, hm => absurd rfl hm
  | m + 1, _ => by
    have hp_prime : p.Prime := Fact.out
    by_cases hd : p ∣ m + 1
    · obtain ⟨q, hq⟩ := hd
      have hq_ne : q ≠ 0 := by rintro rfl; simp at hq
      have : q < m + 1 := by rw [hq]; nlinarith [hp_prime.two_le, Nat.pos_of_ne_zero hq_ne]
      rw [hq, Nat.cast_mul]; exact hpE.mul (isSMulRegular_natCast_of_prime hpE q hq_ne)
    · have hq_unit : IsUnit ((m + 1 : ℕ) : ℤ_[p]) := by
        rw [PadicInt.isUnit_iff]; by_contra hlt
        have hzmod : PadicInt.toZMod ((m + 1 : ℕ) : ℤ_[p]) = 0 :=
          (PadicInt.toZMod_eq_zero_iff_dvd _).mpr
            ((PadicInt.norm_lt_one_iff_dvd _).mp (lt_of_le_of_ne (PadicInt.norm_le_one _) hlt))
        rw [map_natCast, ZMod.natCast_eq_zero_iff] at hzmod; exact hd hzmod
      exact fun x y hxy ↦ by simpa [smul_smul] using congrArg ((↑hq_unit.unit⁻¹ : ℤ_[p]) • ·) hxy
termination_by m => m

theorem amiceTerm_mem_polynomialSubmodule_iff {E : Type*} [NormedAddCommGroup E]
    [Module ℤ_[p] E] (hpE : IsSMulRegular E (p : ℤ_[p]))
    (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E]
    {h n k : ℕ} {e : E} (he : e ≠ 0) :
    AnalyticStage.amiceTerm p h n e ∈ AnalyticStage.polynomialSubmodule S k ↔ n ≤ k := by
  rw [AnalyticStage.mem_polynomialSubmodule]
  refine ⟨fun hmem ↦ ?_, fun hnk a m hm ↦ ?_⟩
  · by_contra hnk
    have hzero : (amicePolynomial p h n (0 : ℤ_[p])).coeff n • e = 0 := by
      simpa [AnalyticStage.amiceTerm_apply] using hmem 0 n (lt_of_not_ge hnk)
    have hM : ((n / p ^ h).factorial * p ^ (h * n) : ℕ) ≠ 0 :=
      Nat.mul_ne_zero (Nat.factorial_ne_zero _) (pow_ne_zero _ hp.out.ne_zero)
    have hsmul : (((n / p ^ h).factorial * p ^ (h * n) : ℕ) : ℤ_[p]) • e = 0 := by
      have hid := factorial_mul_coeff_amicePolynomial h n (0 : ℤ_[p])
      rw [← pow_mul] at hid
      rw [show (((n / p ^ h).factorial * p ^ (h * n) : ℕ) : ℤ_[p]) =
          (n.factorial : ℤ_[p]) * (amicePolynomial p h n (0 : ℤ_[p])).coeff n by
        push_cast; exact hid.symm, mul_smul, hzero, smul_zero]
    exact he (isSMulRegular_natCast_of_prime hpE _ hM (by simpa only [smul_zero] using hsmul))
  · rw [AnalyticStage.amiceTerm_apply, coeff_amicePolynomial_eq_zero _ (lt_of_le_of_lt hnk hm),
      zero_smul]

theorem polynomialTruncation_amiceTerm_eq_self_iff {E : Type*} [NormedAddCommGroup E]
    [Module ℤ_[p] E] (hpE : IsSMulRegular E (p : ℤ_[p]))
    (S : Type*) [Semiring S] [Module S E] [ContinuousConstSMul S E]
    {h n k : ℕ} {e : E} (he : e ≠ 0) :
    AnalyticStage.polynomialTruncation S k (AnalyticStage.amiceTerm p h n e) =
        AnalyticStage.amiceTerm p h n e ↔ n ≤ k := by
  rw [AnalyticStage.polynomialTruncation_eq_self_iff]
  exact amiceTerm_mem_polynomialSubmodule_iff hpE S he

theorem stage_polynomialTruncation_eq_sum (μ : LocallyAnalyticDistribution p K)
    (h k : ℕ) (c : AnalyticStage p h K) :
    LocallyAnalyticDistribution.stage h μ (AnalyticStage.polynomialTruncation K k c) =
      ∑ a : ZMod (p ^ h), ∑ j ∈ Finset.range (k + 1),
        c (a, j) * LocallyAnalyticDistribution.stage h μ
          (ZeroAtInftyContinuousMap.single (a, j) 1) := by
  have : NeZero (p ^ h) := ⟨pow_ne_zero h hp.out.ne_zero⟩
  let s : Finset (ZMod (p ^ h) × ℕ) := Finset.univ ×ˢ Finset.range (k + 1)
  have htrunc : AnalyticStage.polynomialTruncation K k c =
      ∑ i ∈ s, ZeroAtInftyContinuousMap.single i (c i) := by
    ext ⟨a, j⟩; simp only [AnalyticStage.polynomialTruncation_apply,
      ZeroAtInftyContinuousMap.sum_single_apply, s, Finset.mem_product, Finset.mem_univ,
      Finset.mem_range, true_and, Nat.lt_succ_iff]
  rw [htrunc, map_sum, show ∑ i ∈ s, LocallyAnalyticDistribution.stage h μ
      (ZeroAtInftyContinuousMap.single i (c i)) = ∑ i ∈ s, c i *
        LocallyAnalyticDistribution.stage h μ (ZeroAtInftyContinuousMap.single i 1) from
    Finset.sum_congr rfl fun i _ ↦ by
      rw [← ZeroAtInftyContinuousMap.smul_single_one, map_smul, smul_eq_mul],
    Finset.sum_product]

/-- **Exact Mahler degree and truncation characterization**. -/
theorem polynomialTruncation_mahlerDegree_exact
    (hpK : IsSMulRegular K (p : ℤ_[p])) (h n k : ℕ)
    (μ : LocallyAnalyticDistribution p K) (c : AnalyticStage p h K) :
    (AnalyticStage.amiceTerm p h n (1 : K) ∈ AnalyticStage.polynomialSubmodule K k ↔ n ≤ k) ∧
    (AnalyticStage.polynomialTruncation K k (AnalyticStage.amiceTerm p h n (1 : K)) =
        AnalyticStage.amiceTerm p h n (1 : K) ↔ n ≤ k) ∧
    LocallyAnalyticDistribution.stage h μ (AnalyticStage.polynomialTruncation K k c) =
      ∑ a : ZMod (p ^ h), ∑ j ∈ Finset.range (k + 1),
        c (a, j) * LocallyAnalyticDistribution.stage h μ
          (ZeroAtInftyContinuousMap.single (a, j) 1) :=
  ⟨amiceTerm_mem_polynomialSubmodule_iff hpK K one_ne_zero,
   polynomialTruncation_amiceTerm_eq_self_iff hpK K one_ne_zero,
   stage_polynomialTruncation_eq_sum μ h k c⟩

end PolynomialDensityAndExactness

/-- **Density of polynomial subspaces for compatible stage functionals**. -/
theorem compatibleStageFunctionals_polynomialDense
    (p : ℕ) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K]
    [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K] :
    (∀ (f : LocallyAnalyticDistribution.compatibleStageFunctionals p K)
        (h : ℕ) (c : AnalyticStage p h K),
      Tendsto (fun k ↦ f.1 h (AnalyticStage.polynomialTruncation K k c))
        atTop (𝓝 (f.1 h c))) ∧
    (∀ (f g : LocallyAnalyticDistribution.compatibleStageFunctionals p K),
      (∀ (h k : ℕ) (c : AnalyticStage p h K),
        c ∈ AnalyticStage.polynomialSubmodule K k → f.1 h c = g.1 h c) →
      f = g ∧
        LocallyAnalyticDistribution.stagesEquiv.symm f =
          LocallyAnalyticDistribution.stagesEquiv.symm g) ∧
    (∀ (f : ∀ h : ℕ, AnalyticStage p h K →L[K] K),
      f ∈ LocallyAnalyticDistribution.compatibleStageFunctionals p K →
      (∀ (h : ℕ) (a : ZMod (p ^ h)) (n : ℕ),
        f h (ZeroAtInftyContinuousMap.single (a, n) 1) = 0) →
      f = 0) :=
  ⟨fun f h c ↦ compatibleStageFunctional_tendsto_polynomialTruncation f.1 h c,
   fun f g hfg ↦
     ⟨compatibleStageFunctionals_eq_of_eqOn_polynomialSubmodule f g hfg,
      congrArg LocallyAnalyticDistribution.stagesEquiv.symm
        (compatibleStageFunctionals_eq_of_eqOn_polynomialSubmodule f g hfg)⟩,
   fun f _ hzero ↦ compatibleStageFunctionals_eq_zero_of_single f hzero⟩

/-! ### 3. Triangular Mahler–Modified Mahler Transition & Fermat-Iterated Polynomials -/

section MahlerTriangularTransition

/-- Falling-factorial characterization of `PadicInt.binomialPoly` via
`descPochhammer ℚ n / n.factorial`. -/
theorem binomialPoly_eq_descPochhammer (n : ℕ) :
    PadicInt.binomialPoly n = descPochhammer ℚ n * Polynomial.C (n.factorial : ℚ)⁻¹ := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℚ))).mono ?_
  rintro _ ⟨k, rfl⟩
  change (PadicInt.binomialPoly n).eval (k : ℚ) =
    (descPochhammer ℚ n * Polynomial.C (n.factorial : ℚ)⁻¹).eval (k : ℚ)
  rw [PadicInt.binomialPoly_eval_natCast, Polynomial.eval_mul, Polynomial.eval_C,
    ← div_eq_mul_inv, ← Nat.cast_choose_eq_descPochhammer_div]

/-- Polynomial degree `(PadicInt.binomialPoly n).natDegree = n`. -/
theorem binomialPoly_natDegree (n : ℕ) : (PadicInt.binomialPoly n).natDegree = n := by
  rw [binomialPoly_eq_descPochhammer, Polynomial.natDegree_mul_C
    (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))), descPochhammer_natDegree]

/-- Leading coefficient `(PadicInt.binomialPoly n).leadingCoeff = (n.factorial : ℚ)⁻¹`. -/
theorem binomialPoly_leadingCoeff (n : ℕ) :
    (PadicInt.binomialPoly n).leadingCoeff = (n.factorial : ℚ)⁻¹ := by
  rw [binomialPoly_eq_descPochhammer, Polynomial.leadingCoeff_mul,
    (monic_descPochhammer ℚ n).leadingCoeff, one_mul, Polynomial.leadingCoeff_C]

/-- Agreement of `PadicInt.binomialPoly n` evaluated at `x : ℤ_[p]` with `mahler n x`. -/
theorem aeval_binomialPoly_eq_coe_mahler {p : ℕ} [Fact p.Prime] (n : ℕ) (x : ℤ_[p]) :
    Polynomial.aeval (x : ℚ_[p]) (PadicInt.binomialPoly n) = (mahler n x : ℚ_[p]) := by
  have hfact : (n.factorial : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  apply mul_left_cancel₀ hfact
  have hdesc : (descPochhammer ℤ_[p] n).eval x = (n.factorial : ℤ_[p]) * mahler n x := by
    have h := Ring.descPochhammer_eq_factorial_smul_choose x n
    rwa [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, ← Polynomial.eval_map,
      descPochhammer_map, nsmul_eq_mul, ← mahler_apply] at h
  have hcast : algebraMap ℤ_[p] ℚ_[p] ((descPochhammer ℤ_[p] n).eval x) =
      (n.factorial : ℚ_[p]) * algebraMap ℤ_[p] ℚ_[p] (mahler n x) := by
    simpa only [map_mul, map_natCast] using congrArg (algebraMap ℤ_[p] ℚ_[p]) hdesc
  have heval : (descPochhammer ℚ_[p] n).eval (x : ℚ_[p]) =
      algebraMap ℤ_[p] ℚ_[p] ((descPochhammer ℤ_[p] n).eval x) := by
    rw [← descPochhammer_map (algebraMap ℤ_[p] ℚ_[p]) n, Polynomial.eval_map,
      ← PadicInt.algebraMap_apply]
    simpa only [Polynomial.eval₂_id, RingHom.comp_id] using
      (Polynomial.hom_eval₂ (descPochhammer ℤ_[p] n) (RingHom.id ℤ_[p])
        (algebraMap ℤ_[p] ℚ_[p]) x).symm
  rw [binomialPoly_eq_descPochhammer, map_mul, Polynomial.aeval_C, eq_ratCast, Rat.cast_inv,
    Rat.cast_natCast, mul_comm _ ((n.factorial : ℚ_[p])⁻¹), ← mul_assoc, mul_inv_cancel₀ hfact,
    one_mul, Polynomial.aeval_def, ← Polynomial.eval_map, descPochhammer_map, heval, hcast,
    PadicInt.algebraMap_apply]

/-- Legendre-type identification: `PadicInt.modifiedMahlerExp p n = padicValNat p n.factorial`. -/
theorem modifiedMahlerExp_eq_padicValNat_factorial {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    PadicInt.modifiedMahlerExp p n = padicValNat p n.factorial := by
  rw [← PadicInt.factorization_factorial_eq_modifiedMahlerExp hp.out n,
    Nat.factorization_def _ hp.out, Nat.padicValNat_def]

/-- Prime-power modified Mahler polynomials coincide with iterated Fermat-quotient polynomials. -/
theorem modifiedMahlerPoly_primePow_eq_fermatIterPoly {p : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    PadicInt.modifiedMahlerPoly p (p ^ i) = PadicInt.fermatIterPoly p i := by
  have hlt2 : i < 2 ^ i := by
    induction i with | zero => norm_num | succ j ih =>
      calc j + 1 < 2 ^ j + 1 := Nat.succ_lt_succ ih
        _ ≤ 2 ^ j + 2 ^ j := Nat.add_le_add_left Nat.one_le_two_pow _
        _ = 2 ^ (j + 1) := by ring
  rw [PadicInt.modifiedMahlerPoly_eq, Finset.prod_eq_single i]
  · simp [Nat.div_self (pow_pos (by omega : 0 < p) i), Nat.mod_eq_of_lt hp]
  · intro j _ hji; rcases lt_or_gt_of_ne hji with hlt | hgt
    · obtain ⟨d, hd⟩ : ∃ d, i = j + (d + 1) := ⟨i - j - 1, by omega⟩
      rw [hd, pow_add, Nat.mul_div_cancel_left _ (pow_pos (by omega : 0 < p) j),
        pow_succ', Nat.mul_mod_right, pow_zero]
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by omega : 1 < p) hgt), Nat.zero_mod, pow_zero]
  · exact fun hi_not ↦ absurd (Finset.mem_range.mpr
      ((lt_of_lt_of_le hlt2 (Nat.pow_le_pow_left hp i)).trans (Nat.lt_succ_self _))) hi_not

/-- Prime-power modified Mahler continuous maps agree with iterated Fermat-quotient maps. -/
theorem modifiedMahlerMap_primePow_eq_fermatIterMap {p : ℕ} [hp : Fact p.Prime] (i : ℕ) :
    PadicInt.modifiedMahlerMap p (p ^ i) = PadicInt.fermatIterMap p i := by
  ext x; rw [PadicInt.coe_modifiedMahlerMap_eq_aeval, PadicInt.coe_fermatIterMap_eq_aeval,
    modifiedMahlerPoly_primePow_eq_fermatIterPoly hp.out.two_le i]

/-- The `k`-th Newton finite-difference Mahler coefficient of a rational polynomial `P`. -/
noncomputable def mahlerRationalCoeff (P : Polynomial ℚ) (k : ℕ) : ℚ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * P.eval (j : ℚ)

/-- Definitional unfolding of `mahlerRationalCoeff`. -/
theorem mahlerRationalCoeff_def (P : Polynomial ℚ) (k : ℕ) :
    mahlerRationalCoeff P k =
      ∑ j ∈ Finset.range (k + 1), (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * P.eval (j : ℚ) := by
  rw [mahlerRationalCoeff]

private lemma mahlerRationalCoeff_add (P Q : Polynomial ℚ) (k : ℕ) :
    mahlerRationalCoeff (P + Q) k = mahlerRationalCoeff P k + mahlerRationalCoeff Q k := by
  simp only [mahlerRationalCoeff_def, Polynomial.eval_add, mul_add, Finset.sum_add_distrib]

private lemma mahlerRationalCoeff_C_mul (a : ℚ) (P : Polynomial ℚ) (k : ℕ) :
    mahlerRationalCoeff (Polynomial.C a * P) k = a * mahlerRationalCoeff P k := by
  simp only [mahlerRationalCoeff_def, Polynomial.eval_mul, Polynomial.eval_C, mul_left_comm,
    ← Finset.mul_sum]

/-- Biorthogonality of `mahlerRationalCoeff` against `PadicInt.binomialPoly`. -/
@[simp]
theorem mahlerRationalCoeff_binomialPoly (m k : ℕ) :
    mahlerRationalCoeff (PadicInt.binomialPoly m) k = if k = m then 1 else 0 := by
  simp only [mahlerRationalCoeff_def, PadicInt.binomialPoly_eval_natCast]
  rcases lt_trichotomy k m with hkm | rfl | hmk
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hkm.ne]
    exact Finset.sum_eq_zero fun j hj ↦ by
      rw [Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (Nat.lt_succ_iff.mp
        (Finset.mem_range.mp hj)) hkm), Nat.cast_zero, mul_zero]
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.sum_range_succ, Nat.sub_self,
      pow_zero, Nat.choose_self, Nat.cast_one, mul_one, mul_one,
      Finset.sum_eq_zero fun j hj ↦ by
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hj), Nat.cast_zero, mul_zero], zero_add]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmk.ne']
    have hsplit : ∑ j ∈ Finset.range (k + 1),
        (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * (j.choose m : ℚ) =
        ∑ j ∈ Finset.Ico m (k + 1),
          (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * (j.choose m : ℚ) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (k + 1)) (fun j ↦ m ≤ j),
        Finset.sum_eq_zero (s := (Finset.range (k + 1)).filter (fun j ↦ ¬ m ≤ j)) fun j hj ↦ by
          rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge (Finset.mem_filter.mp hj).2),
            Nat.cast_zero, mul_zero], add_zero]
      congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega
    have hbij : ∑ j ∈ Finset.Ico m (k + 1),
        (-1 : ℚ) ^ (k - j) * (k.choose j : ℚ) * (j.choose m : ℚ) =
        (k.choose m : ℚ) * ∑ t ∈ Finset.range (k - m + 1),
          (-1 : ℚ) ^ (k - m - t) * ((k - m).choose t : ℚ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun j _ ↦ j - m)
        (fun j hj ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hj ⊢; omega)
        (fun j₁ hj₁ j₂ hj₂ h ↦ by simp only [Finset.mem_Ico] at hj₁ hj₂; omega)
        (fun t ht ↦ ⟨m + t, by simp only [Finset.mem_range, Finset.mem_Ico] at ht ⊢; omega,
          by omega⟩)
        fun j hj ↦ ?_
      simp only [Finset.mem_Ico] at hj
      have hmul_q : (k.choose j : ℚ) * (j.choose m : ℚ) =
          (k.choose m : ℚ) * ((k - m).choose (j - m) : ℚ) := by exact_mod_cast Nat.choose_mul hj.1
      rw [mul_assoc, hmul_q, show k - j = k - m - (j - m) by omega]; ring
    rw [hsplit, hbij, show ∑ t ∈ Finset.range (k - m + 1),
        (-1 : ℚ) ^ (k - m - t) * ((k - m).choose t : ℚ) = (1 + (-1 : ℚ)) ^ (k - m) by
      rw [add_pow]; exact Finset.sum_congr rfl fun t _ ↦ by rw [one_pow, one_mul, mul_comm],
      add_neg_cancel, zero_pow (by omega : k - m ≠ 0), mul_zero]

private lemma exists_binomialPoly_expansion :
    ∀ d : ℕ, ∀ P : Polynomial ℚ, P.natDegree ≤ d →
      ∃ c : ℕ → ℚ,
        P = ∑ k ∈ Finset.range (d + 1), Polynomial.C (c k) * PadicInt.binomialPoly k := by
  intro d; induction d with
  | zero =>
    intro P hP; exact ⟨fun _ ↦ P.coeff 0, by
      simpa [binomialPoly_eq_descPochhammer 0] using Polynomial.eq_C_of_natDegree_le_zero hP⟩
  | succ d ih =>
    intro P hP
    let a : ℚ := ((d + 1).factorial : ℚ) * P.coeff (d + 1)
    let R : Polynomial ℚ := P - Polynomial.C a * PadicInt.binomialPoly (d + 1)
    have hR_deg : R.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      dsimp only [R]; rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      rcases (Nat.succ_le_of_lt hm).eq_or_lt with h_eq | hgt
      · have hlc : (PadicInt.binomialPoly (d + 1)).coeff (d + 1) = ((d + 1).factorial : ℚ)⁻¹ := by
          have h := binomialPoly_leadingCoeff (d + 1)
          change (PadicInt.binomialPoly (d + 1)).coeff
            (PadicInt.binomialPoly (d + 1)).natDegree = _ at h
          rwa [binomialPoly_natDegree] at h
        have hfact : ((d + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        rw [← h_eq, hlc]; dsimp [a]; rw [mul_right_comm, mul_inv_cancel₀ hfact, one_mul, sub_self]
      · have hm2 : (PadicInt.binomialPoly (d + 1)).natDegree < m :=
          (binomialPoly_natDegree _).symm ▸ hgt
        rw [Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP hgt),
          Polynomial.coeff_eq_zero_of_natDegree_lt hm2, mul_zero, sub_zero]
    obtain ⟨c, hR_eq⟩ := ih R hR_deg
    refine ⟨fun k ↦ if k = d + 1 then a else c k, ?_⟩
    rw [Finset.sum_range_succ]; dsimp only
    rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, show ∑ x ∈ Finset.range (d + 1),
      Polynomial.C (if x = d + 1 then a else c x) * PadicInt.binomialPoly x = R by
      rw [hR_eq]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.mem_range.mp hk).ne]]
    dsimp only [R]; ring

private lemma mahlerRationalCoeff_sum (s : Finset ℕ) (c : ℕ → ℚ) (m : ℕ) :
    mahlerRationalCoeff (∑ k ∈ s, Polynomial.C (c k) * PadicInt.binomialPoly k) m =
      ∑ k ∈ s, c k * mahlerRationalCoeff (PadicInt.binomialPoly k) m := by
  induction s using Finset.induction_on with
  | empty => simp [mahlerRationalCoeff_def]
  | @insert k s hks ihs =>
    rw [Finset.sum_insert hks, mahlerRationalCoeff_add, mahlerRationalCoeff_C_mul, ihs,
      Finset.sum_insert hks]

/-- Newton–Mahler expansion of any rational polynomial `P` of degree `≤ d` in
`PadicInt.binomialPoly`. -/
theorem polynomial_eq_sum_binomialPoly (P : Polynomial ℚ) {d : ℕ} (hd : P.natDegree ≤ d) :
    P = ∑ k ∈ Finset.range (d + 1),
      Polynomial.C (mahlerRationalCoeff P k) * PadicInt.binomialPoly k := by
  obtain ⟨c, hc⟩ := exists_binomialPoly_expansion d P hd
  have hc_eq : ∀ m ∈ Finset.range (d + 1), mahlerRationalCoeff P m = c m := fun m hm ↦ by
    conv_lhs => rw [hc]
    rw [mahlerRationalCoeff_sum, Finset.sum_eq_single m]
    · simp
    · intro k _ hkm; simp [Ne.symm hkm]
    · exact fun hnot ↦ False.elim (hnot hm)
  conv_lhs => rw [hc]
  exact Finset.sum_congr rfl fun k hk ↦ by rw [hc_eq k hk]

/-- Vanishing of `mahlerRationalCoeff P k` for `k > P.natDegree`. -/
theorem mahlerRationalCoeff_eq_zero_of_natDegree_lt (P : Polynomial ℚ) {k : ℕ}
    (hk : P.natDegree < k) : mahlerRationalCoeff P k = 0 := by
  conv_lhs => rw [polynomial_eq_sum_binomialPoly P (le_refl P.natDegree)]
  rw [mahlerRationalCoeff_sum]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmk : m ≠ k := (lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hk).ne
  rw [mahlerRationalCoeff_binomialPoly, ite_eq_right_iff.mpr fun h ↦ absurd h hmk.symm, mul_zero]

/-- Diagonal Newton–Mahler coefficient `mahlerRationalCoeff P P.natDegree = d! * P.leadingCoeff`. -/
theorem mahlerRationalCoeff_natDegree (P : Polynomial ℚ) :
    mahlerRationalCoeff P P.natDegree = (P.natDegree.factorial : ℚ) * P.leadingCoeff := by
  have hcoeff := congrArg (fun Q : Polynomial ℚ ↦ Polynomial.lcoeff ℚ P.natDegree Q)
    (polynomial_eq_sum_binomialPoly P (le_refl P.natDegree))
  simp only [Polynomial.lcoeff_apply, map_sum] at hcoeff
  rw [Finset.sum_eq_single P.natDegree] at hcoeff
  · simp only [Polynomial.coeff_C_mul] at hcoeff
    have hlc : (PadicInt.binomialPoly P.natDegree).coeff P.natDegree =
        (P.natDegree.factorial : ℚ)⁻¹ := by
      have h := binomialPoly_leadingCoeff P.natDegree
      change (PadicInt.binomialPoly P.natDegree).coeff
        (PadicInt.binomialPoly P.natDegree).natDegree = _ at h
      rwa [binomialPoly_natDegree] at h
    have hfact : (P.natDegree.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    change mahlerRationalCoeff P P.natDegree = (P.natDegree.factorial : ℚ) * P.coeff P.natDegree
    rw [hcoeff, hlc]; field_simp
  · intro m hm hne
    have hlt : (PadicInt.binomialPoly m).natDegree < P.natDegree := by
      rw [binomialPoly_natDegree]
      exact lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)) hne
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_eq_zero_of_natDegree_lt hlt, mul_zero]
  · exact fun hnot ↦ False.elim (hnot (Finset.mem_range.mpr (Nat.lt_succ_self _)))

/-- Newton–Mahler expansion of `PadicInt.fermatIterPoly p i` in `PadicInt.binomialPoly`. -/
theorem fermatIterPoly_mahlerExpansion {p : ℕ} (hp : 2 ≤ p) (i : ℕ) :
    PadicInt.fermatIterPoly p i =
      ∑ k ∈ Finset.range (p ^ i + 1),
        Polynomial.C (mahlerRationalCoeff (PadicInt.fermatIterPoly p i) k) *
          PadicInt.binomialPoly k :=
  polynomial_eq_sum_binomialPoly _ (PadicInt.fermatIterPoly_natDegree hp i).le

/-- Newton–Mahler expansion of `PadicInt.modifiedMahlerPoly p n` in `PadicInt.binomialPoly`. -/
theorem modifiedMahlerPoly_mahlerExpansion {p : ℕ} (hp : 2 ≤ p) (n : ℕ) :
    PadicInt.modifiedMahlerPoly p n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (mahlerRationalCoeff (PadicInt.modifiedMahlerPoly p n) k) *
          PadicInt.binomialPoly k :=
  polynomial_eq_sum_binomialPoly _ (PadicInt.modifiedMahlerPoly_natDegree hp n).le

private lemma norm_factorial_mul_inv_pow_padicValNat {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    ‖((n.factorial : ℚ) * ((p : ℚ) ^ padicValNat p n.factorial)⁻¹ : ℚ_[p])‖ = 1 := by
  have hp_ne : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  push_cast
  rw [norm_mul, norm_inv, norm_pow, Padic.norm_natCast_eq_zpow (Nat.factorial_ne_zero n),
    Padic.norm_p, ← zpow_natCast, ← inv_zpow, zpow_neg, inv_inv, ← zpow_neg, ← zpow_add₀ hp_ne,
    neg_add_cancel, zpow_zero]

/-- Unit `p`-adic norm of the diagonal Newton–Mahler coefficient of `modifiedMahlerPoly p n`. -/
theorem norm_mahlerRationalCoeff_modifiedMahlerPoly_diag {p : ℕ} [hp : Fact p.Prime] (n : ℕ) :
    ‖(mahlerRationalCoeff (PadicInt.modifiedMahlerPoly p n) n : ℚ_[p])‖ = 1 := by
  have hdiag := mahlerRationalCoeff_natDegree (PadicInt.modifiedMahlerPoly p n)
  rw [PadicInt.modifiedMahlerPoly_natDegree hp.out.two_le n,
    PadicInt.modifiedMahlerPoly_leadingCoeff hp.out.two_le n,
    modifiedMahlerExp_eq_padicValNat_factorial n] at hdiag
  rw [hdiag]; exact norm_factorial_mul_inv_pow_padicValNat n

/-- Unit `p`-adic norm of the diagonal Newton–Mahler coefficient of `fermatIterPoly p i`. -/
theorem norm_mahlerRationalCoeff_fermatIterPoly_diag {p : ℕ} [hp : Fact p.Prime] (i : ℕ) :
    ‖(mahlerRationalCoeff (PadicInt.fermatIterPoly p i) (p ^ i) : ℚ_[p])‖ = 1 := by
  rw [← modifiedMahlerPoly_primePow_eq_fermatIterPoly hp.out.two_le i]
  exact norm_mahlerRationalCoeff_modifiedMahlerPoly_diag (p ^ i)

/-- **Unitriangular Mahler expansion of Fermat-iterated and modified Mahler polynomials**. -/
theorem fermatIterPoly_mahlerExpansion_triangular {p : ℕ} [hp : Fact p.Prime] (i n : ℕ) :
    (PadicInt.fermatIterPoly p i =
      ∑ k ∈ Finset.range (p ^ i + 1),
        Polynomial.C (mahlerRationalCoeff (PadicInt.fermatIterPoly p i) k) *
          PadicInt.binomialPoly k) ∧
    (∀ k, p ^ i < k → mahlerRationalCoeff (PadicInt.fermatIterPoly p i) k = 0) ∧
    ‖(mahlerRationalCoeff (PadicInt.fermatIterPoly p i) (p ^ i) : ℚ_[p])‖ = 1 ∧
    (PadicInt.modifiedMahlerPoly p n =
      ∑ k ∈ Finset.range (n + 1),
        Polynomial.C (mahlerRationalCoeff (PadicInt.modifiedMahlerPoly p n) k) *
          PadicInt.binomialPoly k) ∧
    (∀ k, n < k → mahlerRationalCoeff (PadicInt.modifiedMahlerPoly p n) k = 0) ∧
    ‖(mahlerRationalCoeff (PadicInt.modifiedMahlerPoly p n) n : ℚ_[p])‖ = 1 :=
  ⟨fermatIterPoly_mahlerExpansion hp.out.two_le i,
   fun _ hk ↦ mahlerRationalCoeff_eq_zero_of_natDegree_lt _
     ((PadicInt.fermatIterPoly_natDegree hp.out.two_le i).symm ▸ hk),
   norm_mahlerRationalCoeff_fermatIterPoly_diag i,
   modifiedMahlerPoly_mahlerExpansion hp.out.two_le n,
   fun _ hk ↦ mahlerRationalCoeff_eq_zero_of_natDegree_lt _
     ((PadicInt.modifiedMahlerPoly_natDegree hp.out.two_le n).symm ▸ hk),
   norm_mahlerRationalCoeff_modifiedMahlerPoly_diag n⟩

/-- Agreement of continuous Mahler coefficients of `modifiedMahlerMap p n` with rational
Newton–Mahler coefficients of `modifiedMahlerPoly p n`. -/
theorem coe_mahlerEquiv_modifiedMahlerMap {p : ℕ} [Fact p.Prime] (n k : ℕ) :
    ((PadicInt.mahlerEquiv ℤ_[p] (PadicInt.modifiedMahlerMap p n) k : ℤ_[p]) : ℚ_[p]) =
      (mahlerRationalCoeff (PadicInt.modifiedMahlerPoly p n) k : ℚ_[p]) := by
  have happly : PadicInt.mahlerEquiv ℤ_[p] (PadicInt.modifiedMahlerMap p n) k =
      (fwdDiff (1 : ℤ_[p]))^[k] (PadicInt.modifiedMahlerMap p n) 0 := by
    rw [PadicInt.mahlerEquiv_apply]
  rw [happly, fwdDiff_iter_eq_sum_shift, PadicInt.coe_sum, mahlerRationalCoeff_def, Rat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [zero_add, nsmul_eq_mul, mul_one, zsmul_eq_mul, PadicInt.coe_mul,
    PadicInt.coe_modifiedMahlerMap_eq_aeval]
  push_cast
  simp only [Polynomial.aeval_def, Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range,
    eq_ratCast, Rat.cast_sum, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]

/-- Upper-triangular vanishing of Mahler coefficients of `modifiedMahlerMap p n` via
`PadicInt.mahlerToModifiedEntry_eq_zero_of_lt`. -/
theorem mahlerEquiv_modifiedMahlerMap_eq_zero_of_lt {p : ℕ} [Fact p.Prime] {n k : ℕ}
    (hk : n < k) :
    PadicInt.mahlerEquiv ℤ_[p] (PadicInt.modifiedMahlerMap p n) k = 0 := by
  simpa only [PadicInt.mahlerEquiv_apply, ← PadicInt.mahlerToModifiedEntry_eq] using
    PadicInt.mahlerToModifiedEntry_eq_zero_of_lt p hk

/-- Diagonal Mahler coefficient of `modifiedMahlerMap p n` is a unit in `ℤ_[p]`, via
`PadicInt.isUnit_mahlerToModifiedEntry_diag`. -/
theorem isUnit_mahlerEquiv_modifiedMahlerMap_diag {p : ℕ} [Fact p.Prime] (n : ℕ) :
    IsUnit (PadicInt.mahlerEquiv ℤ_[p] (PadicInt.modifiedMahlerMap p n) n) := by
  simpa only [PadicInt.mahlerEquiv_apply, ← PadicInt.mahlerToModifiedEntry_eq] using
    PadicInt.isUnit_mahlerToModifiedEntry_diag p n

/-- Diagonal Mahler coefficient of `fermatIterMap p i` is a unit in `ℤ_[p]`. -/
theorem isUnit_mahlerEquiv_fermatIterMap_diag {p : ℕ} [Fact p.Prime] (i : ℕ) :
    IsUnit (PadicInt.mahlerEquiv ℤ_[p] (PadicInt.fermatIterMap p i) (p ^ i)) := by
  rw [← modifiedMahlerMap_primePow_eq_fermatIterMap i]
  exact isUnit_mahlerEquiv_modifiedMahlerMap_diag (p ^ i)

/-- Finite Mahler expansion of `modifiedMahlerMap p n` via
`PadicInt.modifiedMahlerMap_eq_sum_mahler`. -/
theorem modifiedMahlerMap_eq_sum_mahlerTerm {p : ℕ} [Fact p.Prime] (n : ℕ) :
    PadicInt.modifiedMahlerMap p n =
      ∑ k ∈ Finset.range (n + 1),
        PadicInt.mahlerTerm (PadicInt.mahlerEquiv ℤ_[p] (PadicInt.modifiedMahlerMap p n) k) k := by
  conv_lhs => rw [PadicInt.modifiedMahlerMap_eq_sum_mahler p n]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ext x
  simp [PadicInt.mahlerTerm_apply, PadicInt.mahlerEquiv_apply, PadicInt.mahlerToModifiedEntry_eq]
  ring

/-- Finite Mahler expansion of `fermatIterMap p i`. -/
theorem fermatIterMap_eq_sum_mahlerTerm {p : ℕ} [Fact p.Prime] (i : ℕ) :
    PadicInt.fermatIterMap p i =
      ∑ k ∈ Finset.range (p ^ i + 1),
        PadicInt.mahlerTerm (PadicInt.mahlerEquiv ℤ_[p] (PadicInt.fermatIterMap p i) k) k := by
  rw [← modifiedMahlerMap_primePow_eq_fermatIterMap i]
  exact modifiedMahlerMap_eq_sum_mahlerTerm (p ^ i)

section LocallyAnalyticLifts

variable (p) [Fact p.Prime] (K : Type*) [NontriviallyNormedField K] [Algebra ℤ_[p] K]
  [IsBoundedSMul ℤ_[p] K] [IsUltrametricDist K] [CompleteSpace K]

private lemma eval_sum_mahlerTerm (f : C(ℤ_[p], ℤ_[p])) (N : ℕ)
    (hf : f = ∑ k ∈ Finset.range (N + 1),
      PadicInt.mahlerTerm (PadicInt.mahlerEquiv ℤ_[p] f k) k) (x : ℤ_[p]) :
    LocallyAnalytic.eval K (∑ k ∈ Finset.range (N + 1),
      LocallyAnalytic.mahlerTerm p K (PadicInt.mahlerEquiv ℤ_[p] f k • (1 : K)) k) x =
      algebraMap ℤ_[p] K (f x) := by
  rw [map_sum, ContinuousMap.coe_sum, Finset.sum_apply]
  have hev : ∀ k, LocallyAnalytic.eval K (LocallyAnalytic.mahlerTerm p K
      (PadicInt.mahlerEquiv ℤ_[p] f k • (1 : K)) k) x =
      algebraMap ℤ_[p] K (PadicInt.mahlerTerm (PadicInt.mahlerEquiv ℤ_[p] f k) k x) := fun k ↦ by
    rw [LocallyAnalytic.eval_mahlerTerm, PadicInt.mahlerTerm_apply, PadicInt.mahlerTerm_apply,
      smul_smul, smul_eq_mul, mul_comm, Algebra.algebraMap_eq_smul_one]
  simp_rw [hev, ← map_sum, ← Finset.sum_apply, ← ContinuousMap.coe_sum, ← hf]

/-- Lift of `PadicInt.modifiedMahlerMap p n` into `TauCeti.LocallyAnalytic p K K`. -/
noncomputable def modifiedMahlerLocallyAnalytic (n : ℕ) : LocallyAnalytic p K K :=
  ∑ k ∈ Finset.range (n + 1), LocallyAnalytic.mahlerTerm p K
    (PadicInt.mahlerEquiv ℤ_[p] (PadicInt.modifiedMahlerMap p n) k • (1 : K)) k

theorem modifiedMahlerLocallyAnalytic_def (n : ℕ) :
    modifiedMahlerLocallyAnalytic p K n = ∑ k ∈ Finset.range (n + 1), LocallyAnalytic.mahlerTerm p K
      (PadicInt.mahlerEquiv ℤ_[p] (PadicInt.modifiedMahlerMap p n) k • (1 : K)) k := by
  rw [modifiedMahlerLocallyAnalytic]

@[simp]
theorem eval_modifiedMahlerLocallyAnalytic (n : ℕ) (x : ℤ_[p]) :
    LocallyAnalytic.eval K (modifiedMahlerLocallyAnalytic p K n) x =
      algebraMap ℤ_[p] K (PadicInt.modifiedMahlerMap p n x) := by
  rw [modifiedMahlerLocallyAnalytic_def]
  exact eval_sum_mahlerTerm p K _ n (modifiedMahlerMap_eq_sum_mahlerTerm n) x

/-- Lift of `PadicInt.fermatIterMap p i` into `TauCeti.LocallyAnalytic p K K`. -/
noncomputable def fermatIterLocallyAnalytic (i : ℕ) : LocallyAnalytic p K K :=
  ∑ k ∈ Finset.range (p ^ i + 1), LocallyAnalytic.mahlerTerm p K
    (PadicInt.mahlerEquiv ℤ_[p] (PadicInt.fermatIterMap p i) k • (1 : K)) k

theorem fermatIterLocallyAnalytic_def (i : ℕ) :
    fermatIterLocallyAnalytic p K i = ∑ k ∈ Finset.range (p ^ i + 1), LocallyAnalytic.mahlerTerm p K
      (PadicInt.mahlerEquiv ℤ_[p] (PadicInt.fermatIterMap p i) k • (1 : K)) k := by
  rw [fermatIterLocallyAnalytic]

@[simp]
theorem eval_fermatIterLocallyAnalytic (i : ℕ) (x : ℤ_[p]) :
    LocallyAnalytic.eval K (fermatIterLocallyAnalytic p K i) x =
      algebraMap ℤ_[p] K (PadicInt.fermatIterMap p i x) := by
  rw [fermatIterLocallyAnalytic_def]
  exact eval_sum_mahlerTerm p K _ (p ^ i) (fermatIterMap_eq_sum_mahlerTerm i) x

theorem amiceTransform_dual_modifiedMahlerLocallyAnalytic
    (μ : LocallyAnalyticDistribution p K) (n : ℕ) :
    (μ : Module.Dual K (LocallyAnalytic p K K)) (modifiedMahlerLocallyAnalytic p K n) =
      ∑ k ∈ Finset.range (n + 1),
        algebraMap ℤ_[p] K (PadicInt.mahlerEquiv ℤ_[p] (PadicInt.modifiedMahlerMap p n) k) *
          (LocallyAnalyticDistribution.amiceTransform μ).coeff k := by
  rw [modifiedMahlerLocallyAnalytic_def, map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [← Algebra.algebraMap_eq_smul_one,
    show LocallyAnalytic.mahlerTerm p K
        (algebraMap ℤ_[p] K (PadicInt.mahlerEquiv ℤ_[p] (PadicInt.modifiedMahlerMap p n) k)) k =
      algebraMap ℤ_[p] K (PadicInt.mahlerEquiv ℤ_[p] (PadicInt.modifiedMahlerMap p n) k) •
        LocallyAnalytic.mahlerTerm p K (1 : K) k by
      rw [← LocallyAnalytic.mahlerTerm_smul, smul_eq_mul, mul_one],
    map_smul, LocallyAnalyticDistribution.coeff_amiceTransform, smul_eq_mul]

end LocallyAnalyticLifts

end MahlerTriangularTransition

/-! ### 4. Bernoulli–Mazur Measure Amice Series Witnesses & Non-Vacuity -/

section MazurBernoulliWitnesses

variable {p : ℕ} [hp : Fact p.Prime]

/-- Shifted binomial quotient `D_c(X) = ∑ₙ (c choose (n + 1)) Xⁿ ∈ ℤ_[p]⟦X⟧`. -/
noncomputable def mazurBinomialQuotient (c : ℤ_[p]ˣ) : PowerSeries ℤ_[p] :=
  PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 1)

theorem mazurBinomialQuotient_def (c : ℤ_[p]ˣ) :
    mazurBinomialQuotient c = PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 1) := by
  rw [mazurBinomialQuotient]

@[simp]
theorem coeff_mazurBinomialQuotient (c : ℤ_[p]ˣ) (n : ℕ) :
    PowerSeries.coeff n (mazurBinomialQuotient c) = Ring.choose (c : ℤ_[p]) (n + 1) := by
  rw [mazurBinomialQuotient_def, PowerSeries.coeff_mk]

@[simp]
theorem constantCoeff_mazurBinomialQuotient (c : ℤ_[p]ˣ) :
    PowerSeries.constantCoeff (mazurBinomialQuotient c) = (c : ℤ_[p]) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mazurBinomialQuotient, zero_add,
    Ring.choose_one_right]

theorem mul_X_mazurBinomialQuotient (c : ℤ_[p]ˣ) :
    PowerSeries.X * mazurBinomialQuotient c = PowerSeries.binomialSeries ℤ_[p] (c : ℤ_[p]) - 1 := by
  ext (_ | n)
  · simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.binomialSeries_constantCoeff]
  · simp [PowerSeries.coeff_succ_X_mul, PowerSeries.binomialSeries_coeff]

theorem isUnit_mazurBinomialQuotient (c : ℤ_[p]ˣ) : IsUnit (mazurBinomialQuotient c) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, constantCoeff_mazurBinomialQuotient]; exact c.isUnit

/-- Shifted binomial remainder `N_c(X) = ∑ₙ (c choose (n + 2)) Xⁿ ∈ ℤ_[p]⟦X⟧`. -/
noncomputable def mazurBinomialRemainder (c : ℤ_[p]ˣ) : PowerSeries ℤ_[p] :=
  PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 2)

theorem mazurBinomialRemainder_def (c : ℤ_[p]ˣ) :
    mazurBinomialRemainder c = PowerSeries.mk fun n ↦ Ring.choose (c : ℤ_[p]) (n + 2) := by
  rw [mazurBinomialRemainder]

@[simp]
theorem coeff_mazurBinomialRemainder (c : ℤ_[p]ˣ) (n : ℕ) :
    PowerSeries.coeff n (mazurBinomialRemainder c) = Ring.choose (c : ℤ_[p]) (n + 2) := by
  rw [mazurBinomialRemainder_def, PowerSeries.coeff_mk]

theorem mul_X_mazurBinomialRemainder (c : ℤ_[p]ˣ) :
    PowerSeries.X * mazurBinomialRemainder c =
      mazurBinomialQuotient c - PowerSeries.C (c : ℤ_[p]) := by
  ext (_ | n) <;> simp [PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_succ_X_mul]

/-- Mazur's regularized Bernoulli power series `F_c(X) = N_c(X) D_c(X)⁻¹ ∈ ℤ_[p]⟦X⟧`. -/
noncomputable def mazurBernoulliSeries (c : ℤ_[p]ˣ) : PowerSeries ℤ_[p] :=
  mazurBinomialRemainder c * ↑(isUnit_mazurBinomialQuotient c).unit⁻¹

theorem mazurBernoulliSeries_def (c : ℤ_[p]ˣ) :
    mazurBernoulliSeries c =
      mazurBinomialRemainder c * ↑(isUnit_mazurBinomialQuotient c).unit⁻¹ := by
  rw [mazurBernoulliSeries]

theorem mul_binomialSeries_sub_one_mazurBernoulliSeries (c : ℤ_[p]ˣ) :
    PowerSeries.X * (PowerSeries.binomialSeries ℤ_[p] (c : ℤ_[p]) - 1) * mazurBernoulliSeries c =
      PowerSeries.binomialSeries ℤ_[p] (c : ℤ_[p]) - 1 -
        PowerSeries.C (c : ℤ_[p]) * PowerSeries.X := by
  have hq : mazurBinomialQuotient c * mazurBernoulliSeries c = mazurBinomialRemainder c := by
    rw [mazurBernoulliSeries_def, mul_comm (mazurBinomialQuotient c), mul_assoc,
      IsUnit.val_inv_mul, mul_one]
  rw [← mul_X_mazurBinomialQuotient, mul_assoc PowerSeries.X, mul_assoc PowerSeries.X, hq,
    mul_X_mazurBinomialRemainder, mul_sub, mul_X_mazurBinomialQuotient, mul_comm PowerSeries.X]

/-- Mazur's regularized Bernoulli measure `μ_{1, c} ∈ D(ℤ_[p], ℤ_[p])`. -/
noncomputable def mazurBernoulliMeasure (c : ℤ_[p]ˣ) : AbstractMeasure ℤ_[p] ℤ_[p] ℤ_[p] :=
  AbstractMeasure.amiceTransformEquiv.symm (mazurBernoulliSeries c)

theorem mazurBernoulliMeasure_def (c : ℤ_[p]ˣ) :
    mazurBernoulliMeasure c =
      AbstractMeasure.amiceTransformEquiv.symm (mazurBernoulliSeries c) := by
  rw [mazurBernoulliMeasure]

@[simp]
theorem amiceTransform_mazurBernoulliMeasure (c : ℤ_[p]ˣ) :
    (mazurBernoulliMeasure c).amiceTransform = mazurBernoulliSeries c := by
  rw [mazurBernoulliMeasure_def, ← AbstractMeasure.amiceTransformEquiv_apply,
    LinearEquiv.apply_symm_apply]

end MazurBernoulliWitnesses

section

/-- Canonical unit `1 + p ∈ ℤ_[p]ˣ`. -/
noncomputable def oneAddPUnit (p : ℕ) [Fact p.Prime] : ℤ_[p]ˣ :=
  (PadicInt.isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))).unit

theorem oneAddPUnit_def (p : ℕ) [Fact p.Prime] :
    oneAddPUnit p = (PadicInt.isUnit_one_add_of_dvd (dvd_refl (p : ℤ_[p]))).unit := by
  rw [oneAddPUnit]

@[simp]
theorem val_oneAddPUnit (p : ℕ) [Fact p.Prime] : ((oneAddPUnit p : ℤ_[p]ˣ) : ℤ_[p]) = 1 + p :=
  IsUnit.unit_spec _

end

section MazurBernoulliWitnesses

variable {p : ℕ} [hp : Fact p.Prime]
variable (p) (K : Type*) [NontriviallyNormedField K] [Algebra ℤ_[p] K] [IsBoundedSMul ℤ_[p] K]
  [IsUltrametricDist K] [CompleteSpace K]

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma norm_algebraMap_zp_le_one (a : ℤ_[p]) : ‖algebraMap ℤ_[p] K a‖ ≤ 1 := by
  rw [Algebra.algebraMap_eq_smul_one]
  exact (norm_smul_le a (1 : K)).trans (by simpa using PadicInt.norm_le_one a)

omit [IsUltrametricDist K] [CompleteSpace K] in
private lemma continuous_algebraMap_zp : Continuous (algebraMap ℤ_[p] K) :=
  AddMonoidHomClass.continuous_of_bound (algebraMap ℤ_[p] K).toAddMonoidHom 1 fun a ↦ by
    rw [one_mul]; change ‖algebraMap ℤ_[p] K a‖ ≤ ‖a‖
    rw [Algebra.algebraMap_eq_smul_one]; exact (norm_smul_le a (1 : K)).trans (by simp)

omit [IsUltrametricDist K] [CompleteSpace K] in
theorem onOpenDisc_map_mazurBernoulliSeries (c : ℤ_[p]ˣ) :
    (PowerSeries.map (algebraMap ℤ_[p] K) (mazurBernoulliSeries c)).OnOpenDisc 1 :=
  PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨1, by
    rintro _ ⟨n, rfl⟩; dsimp only; rw [PowerSeries.coeff_map]
    exact norm_algebraMap_zp_le_one p K _⟩

/-- Mazur's regularized Bernoulli measure viewed as a `K`-valued locally analytic distribution. -/
noncomputable def mazurBernoulliDist (c : ℤ_[p]ˣ) : LocallyAnalyticDistribution p K :=
  LocallyAnalyticDistribution.ofMeasure (AbstractMeasure.extendCoefficients
    (algebraMap ℤ_[p] K) (norm_algebraMap_zp_le_one p K) (mazurBernoulliMeasure c))

@[simp]
theorem amiceTransform_mazurBernoulliDist (c : ℤ_[p]ˣ) :
    LocallyAnalyticDistribution.amiceTransform (mazurBernoulliDist p K c) =
      PowerSeries.map (algebraMap ℤ_[p] K) (mazurBernoulliSeries c) := by
  rw [mazurBernoulliDist, LocallyAnalyticDistribution.amiceTransform_ofMeasure]
  ext n
  rw [AbstractMeasure.coeff_amiceTransform, PowerSeries.coeff_map,
    ← amiceTransform_mazurBernoulliMeasure c, AbstractMeasure.coeff_amiceTransform]
  have hf : ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], K))) =
      (⟨algebraMap ℤ_[p] K, continuous_algebraMap_zp p K⟩ : C(ℤ_[p], K)).comp
        ((mahler n : C(ℤ_[p], ℤ_[p])) • (1 : C(ℤ_[p], ℤ_[p]))) := by
    ext x; simp [Algebra.algebraMap_eq_smul_one]
  rw [hf, AbstractMeasure.extendCoefficients_apply_comp]

theorem mazurBernoulliDist_def [NormedAlgebra ℚ_[p] K] (c : ℤ_[p]ˣ) :
    mazurBernoulliDist p K c =
      LocallyAnalyticDistribution.ofOnOpenDisc p (onOpenDisc_map_mazurBernoulliSeries p K c) :=
  LocallyAnalyticDistribution.amiceTransform_injective <| by
    rw [amiceTransform_mazurBernoulliDist, LocallyAnalyticDistribution.amiceTransform_ofOnOpenDisc]

theorem stageSeminorm_mazurBernoulliDist_le (h : ℕ) (c : ℤ_[p]ˣ) :
    LocallyAnalyticDistribution.stageSeminorm h (mazurBernoulliDist p K c) ≤ 1 := by
  rw [mazurBernoulliDist]
  exact (LocallyAnalyticDistribution.stageSeminorm_ofMeasure_le _ h).trans
    (AbstractMeasure.norm_toCLMEquiv_extendCoefficients_le _ _ _)

theorem mul_binomialSeries_sub_one_amiceTransform_mazurBernoulliDist (c : ℤ_[p]ˣ) :
    PowerSeries.X * (PowerSeries.binomialSeries K (c : ℤ_[p]) - 1) *
        LocallyAnalyticDistribution.amiceTransform (mazurBernoulliDist p K c) =
      PowerSeries.binomialSeries K (c : ℤ_[p]) - 1 -
        PowerSeries.C (algebraMap ℤ_[p] K (c : ℤ_[p])) * PowerSeries.X := by
  rw [amiceTransform_mazurBernoulliDist]
  have hbin : PowerSeries.map (algebraMap ℤ_[p] K) (PowerSeries.binomialSeries ℤ_[p] (c : ℤ_[p])) =
      PowerSeries.binomialSeries K (c : ℤ_[p]) := by
    ext n; simp [PowerSeries.coeff_map, PowerSeries.binomialSeries_coeff,
      Algebra.algebraMap_eq_smul_one]
  simpa only [map_mul, map_sub, map_one, PowerSeries.map_X, PowerSeries.map_C, hbin] using
    congrArg (PowerSeries.map (algebraMap ℤ_[p] K))
      (mul_binomialSeries_sub_one_mazurBernoulliSeries c)

theorem coeff_zero_amiceTransform_mazurBernoulliDist (c : ℤ_[p]ˣ) :
    (LocallyAnalyticDistribution.amiceTransform (mazurBernoulliDist p ℚ_[p] c)).coeff 0 =
      (((c : ℤ_[p]) : ℚ_[p]) - 1) / 2 := by
  let uinv : PowerSeries ℤ_[p] := ↑(isUnit_mazurBinomialQuotient c).unit⁻¹
  let inv0 : ℤ_[p] := PowerSeries.constantCoeff uinv
  have hq0 : inv0 * (c : ℤ_[p]) = 1 := by
    have hmul := congrArg PowerSeries.constantCoeff
      (IsUnit.val_inv_mul (isUnit_mazurBinomialQuotient c))
    rwa [map_mul, map_one, constantCoeff_mazurBinomialQuotient] at hmul
  have h2 : (2 : ℤ_[p]) * Ring.choose (c : ℤ_[p]) 2 = (c : ℤ_[p]) * ((c : ℤ_[p]) - 1) := by
    have h := Ring.descPochhammer_eq_factorial_smul_choose (c : ℤ_[p]) 2
    rw [← Polynomial.aeval_eq_smeval, Polynomial.aeval_def, ← Polynomial.eval_map,
      descPochhammer_map, descPochhammer_eval_eq_prod_range,
      Finset.prod_range_succ, Finset.prod_range_one] at h
    simpa [Nat.factorial_two, sub_zero, nsmul_eq_mul] using h.symm
  rw [amiceTransform_mazurBernoulliDist, PowerSeries.coeff_map, mazurBernoulliSeries_def,
    PowerSeries.coeff_zero_eq_constantCoeff_apply, map_mul,
    ← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_mazurBinomialRemainder, zero_add]
  have hq0_q := congrArg (algebraMap ℤ_[p] ℚ_[p]) hq0
  have h2_q := congrArg (algebraMap ℤ_[p] ℚ_[p]) h2
  change (algebraMap ℤ_[p] ℚ_[p]) (Ring.choose (c : ℤ_[p]) 2 * inv0) = _
  rw [map_mul]
  simp only [map_mul, map_sub, map_one, map_ofNat, PadicInt.algebraMap_apply] at hq0_q h2_q ⊢
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℚ_[p]) ≠ 0)
  apply mul_left_cancel₀ (PadicInt.coe_ne_zero.mpr c.ne_zero)
  calc ((c : ℤ_[p]) : ℚ_[p]) *
        (2 * (((Ring.choose (c : ℤ_[p]) 2 : ℤ_[p]) : ℚ_[p]) * (inv0 : ℚ_[p])))
      = (2 * ((Ring.choose (c : ℤ_[p]) 2 : ℤ_[p]) : ℚ_[p])) *
          ((inv0 : ℚ_[p]) * ((c : ℤ_[p]) : ℚ_[p])) := by ring
    _ = (((c : ℤ_[p]) : ℚ_[p]) * (((c : ℤ_[p]) : ℚ_[p]) - 1)) * 1 := by rw [h2_q, hq0_q]
    _ = ((c : ℤ_[p]) : ℚ_[p]) * (2 * ((((c : ℤ_[p]) : ℚ_[p]) - 1) / 2)) := by ring

/-- Non-degenerate `p = 3` Mazur–Bernoulli witness at `c = 1 + 3 = 4 ∈ ℤ_[3]ˣ`. -/
private theorem amiceTransform_mazurBernoulliDist_three_oneAddPUnit_witness (h : ℕ) :
    (LocallyAnalyticDistribution.amiceTransform
        (mazurBernoulliDist 3 ℚ_[3] (oneAddPUnit 3))).coeff 0 = (3 : ℚ_[3]) / 2 ∧
      (LocallyAnalyticDistribution.amiceTransform
        (mazurBernoulliDist 3 ℚ_[3] (oneAddPUnit 3))).coeff 0 ≠ 0 ∧
      LocallyAnalyticDistribution.stageSeminorm h
        (mazurBernoulliDist 3 ℚ_[3] (oneAddPUnit 3)) ≤ 1 := by
  have h0 : (LocallyAnalyticDistribution.amiceTransform
      (mazurBernoulliDist 3 ℚ_[3] (oneAddPUnit 3))).coeff 0 = (3 : ℚ_[3]) / 2 := by
    rw [coeff_zero_amiceTransform_mazurBernoulliDist, val_oneAddPUnit, PadicInt.coe_add,
      PadicInt.coe_one, PadicInt.coe_natCast]; norm_num
  exact ⟨h0, by rw [h0]; norm_num, stageSeminorm_mazurBernoulliDist_le 3 ℚ_[3] h _⟩

/-- Non-degenerate `p = 3` Dirac convolution witness. -/
private theorem distConv_dirac_three_witness :
    distConv (diracDist 3 ℚ_[3] 1) (diracDist 3 ℚ_[3] 2) = diracDist 3 ℚ_[3] 3 ∧
      LocallyAnalyticDistribution.amiceTransform (diracDist 3 ℚ_[3] 3) =
        (1 + PowerSeries.X) ^ 3 :=
  ⟨by rw [distConv_dirac_dirac]; norm_num, amiceTransform_diracDist_natCast 3⟩

/-- Non-degenerate `p = 3` Fermat-iterated polynomial witness. -/
private theorem fermatIterPoly_three_one_mahlerExpansion_witness :
    PadicInt.fermatIterPoly 3 1 =
      Polynomial.C 2 * PadicInt.binomialPoly 2 + Polynomial.C 2 * PadicInt.binomialPoly 3 ∧
      ‖(mahlerRationalCoeff (PadicInt.fermatIterPoly 3 1) 3 : ℚ_[3])‖ = 1 ∧
      IsUnit (PadicInt.mahlerEquiv ℤ_[3] (PadicInt.fermatIterMap 3 1) 3) := by
  have hc0 : mahlerRationalCoeff (PadicInt.fermatIterPoly 3 1) 0 = 0 := by
    simp [mahlerRationalCoeff_def, PadicInt.fermatIterPoly_succ, PadicInt.fermatIterPoly_zero]
  have hc1 : mahlerRationalCoeff (PadicInt.fermatIterPoly 3 1) 1 = 0 := by
    simp [mahlerRationalCoeff_def, Finset.sum_range_succ, PadicInt.fermatIterPoly_succ,
      PadicInt.fermatIterPoly_zero]
  have hc2 : mahlerRationalCoeff (PadicInt.fermatIterPoly 3 1) 2 = 2 := by
    simp only [mahlerRationalCoeff_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, PadicInt.fermatIterPoly_succ, PadicInt.fermatIterPoly_zero]; norm_num
  have hc3 : mahlerRationalCoeff (PadicInt.fermatIterPoly 3 1) 3 = 2 := by
    simp only [mahlerRationalCoeff_def, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
      zero_add, PadicInt.fermatIterPoly_succ, PadicInt.fermatIterPoly_zero]; norm_num
  have hpoly : PadicInt.fermatIterPoly 3 1 =
      Polynomial.C 2 * PadicInt.binomialPoly 2 + Polynomial.C 2 * PadicInt.binomialPoly 3 := by
    rw [fermatIterPoly_mahlerExpansion (p := 3) (by decide : 2 ≤ 3) 1, show 3 ^ 1 + 1 = 4 from rfl,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
      hc0, hc1, hc2, hc3]; simp
  exact ⟨hpoly, norm_mahlerRationalCoeff_fermatIterPoly_diag (p := 3) 1,
    isUnit_mahlerEquiv_fermatIterMap_diag (p := 3) 1⟩

end MazurBernoulliWitnesses

end PaperLib.NumberTheory.AmiceModifiedMahler
