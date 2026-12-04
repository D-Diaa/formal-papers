/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.Smoothening
public import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.StrongConvergence
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.BrislawnTrace
import PaperLib.Analysis.OperatorIdeal.TraceableKernel.Sec12_1_1P1.WeightedTrace
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Concrete Diagonal-Trace Examples on the Multiplicative Reals

Concrete diagonal-trace constructions on `Multiplicative ℝ` equipped with transported Lebesgue
measure `MeasureTheory.multLebesgueVolume` and the symmetric interval $D'$-sequence
`MeasureTheory.symmIntervalDPrimeSequence`, illustrating the unweighted Brislawn trace formula,
strictly positive continuous density weights, and discontinuous compactly supported subordinate
Radon measures. All results are proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.MeasureTheory.multUnitIcc`: image of `[0, 1]` inside `Multiplicative ℝ`.
* `PaperLib.MeasureTheory.multUnitIccL2`: indicator vector of `multUnitIcc` in
  `Lp ℂ 2 multLebesgueVolume`.
* `PaperLib.MeasureTheory.multUnitIccKernel`: rank-one `L²` kernel built from `multUnitIccL2`.
* `PaperLib.MeasureTheory.multUnitIccRankOne`: rank-one trace-class integral operator associated to
  `multUnitIccKernel`.
* `PaperLib.MeasureTheory.quadWeight`, `PaperLib.MeasureTheory.quadWeightMeasure`: smooth strictly
  positive quadratic weight `x ↦ 1 + (toAdd x) ^ 2` and its weighted measure on
  `Multiplicative ℝ`.
* `PaperLib.MeasureTheory.unitIccWeight`, `PaperLib.MeasureTheory.unitIccWeightMeasure`:
  discontinuous indicator weight supported on `multUnitIcc` and its subordinate Radon measure.

## Main results

* `PaperLib.MeasureTheory.multUnitIcc_eq_preimage`, `PaperLib.MeasureTheory.mem_multUnitIcc_iff`,
  `PaperLib.MeasureTheory.measurableSet_multUnitIcc`,
  `PaperLib.MeasureTheory.multLebesgueVolume_multUnitIcc`: Borel measurability, coordinate
  preimage characterization, and unit Haar measure of `multUnitIcc`.
* `PaperLib.MeasureTheory.coeFn_multUnitIccL2`, `PaperLib.MeasureTheory.norm_multUnitIccL2`,
  `PaperLib.MeasureTheory.coeFn_multUnitIccKernel`, `PaperLib.MeasureTheory.norm_multUnitIccKernel`,
  `PaperLib.MeasureTheory.multUnitIccRankOne_eq_rankOne`,
  `PaperLib.MeasureTheory.multUnitIccRankOne_nuclearENorm_ne_top`,
  `PaperLib.MeasureTheory.multUnitIccRankOne_operatorTrace`,
  `PaperLib.MeasureTheory.integral_diag_dPrimeSmoothening_multUnitIcc`: unweighted Brislawn
  diagonal-trace identity on `Multiplicative ℝ`.
* `PaperLib.MeasureTheory.continuous_quadWeight`, `PaperLib.MeasureTheory.quadWeight_pos`,
  `PaperLib.MeasureTheory.quadWeightMeasure_multUnitIcc`,
  `PaperLib.MeasureTheory.integral_diag_dPrimeSmoothening_quadWeight`: strictly positive continuous
  quadratic-weight Brislawn diagonal-trace identity on `(Multiplicative ℝ, quadWeightMeasure)`.
* `PaperLib.MeasureTheory.locallyIntegrable_unitIccWeight`,
  `PaperLib.MeasureTheory.unitIccWeight_nonneg`,
  `PaperLib.MeasureTheory.unitIccWeightMeasure_univ`,
  `PaperLib.MeasureTheory.operatorTrace_unitIccWeight`: subordinate Radon measure trace identity
  for the discontinuous indicator weight `unitIccWeight`.

## References

* C. Brislawn, *Kernels of trace class operators* (1988), Proc. Amer. Math. Soc., Vol. 104,
  no. 4, pp. 1181--1190, Theorem 3.1.
* [D. L. Cohn, *Measure Theory*][cohn2013measure] (2013), Second Edition, Springer New York,
  Chapters 5 & 9, doi:10.1007/978-1-4614-6956-8, ISBN 978-1-4614-6955-1.
* [W. Rudin, *Real and Complex Analysis*][rudin1987] (1987), Third Edition, McGraw-Hill Book
  Company, Chapters 2 & 3, ISBN 0-07-100276-6.
* [W. Rudin, *Functional Analysis*][rudin1991] (1991), 2nd ed., McGraw-Hill, New York, Chapter 4,
  ISBN 0-07-054236-8, Zbl 0867.46001.
-/

public section

noncomputable section

open MeasureTheory MeasureTheory.Measure Set
open scoped ENNReal InnerProductSpace

namespace PaperLib.MeasureTheory

section ConcreteExamples

private lemma rankOneSelf_nuclearENorm_ne_top {μ : Measure (Multiplicative ℝ)} [SFinite μ]
    (u : Lp ℂ 2 μ) :
    (hilbertSchmidtIntegralCLM (rankOneKernelL2 u u)).nuclearENorm ≠ ∞ := by
  rw [hilbertSchmidtIntegralCLM_rankOneKernelL2, ContinuousLinearMap.nuclearENorm_rankOne]
  exact ENNReal.mul_ne_top eNorm_ne_top eNorm_ne_top

private lemma operatorTrace_rankOneSelf_indicatorConstLp {μ : Measure (Multiplicative ℝ)}
    [SFinite μ] {S : Set (Multiplicative ℝ)} (hS : MeasurableSet S) (hμS : μ S ≠ ∞) :
    (hilbertSchmidtIntegralCLM
      (rankOneKernelL2 (indicatorConstLp 2 hS hμS (1 : ℂ))
        (indicatorConstLp 2 hS hμS (1 : ℂ)))).operatorTrace = ((μ S).toReal : ℂ) := by
  rw [hilbertSchmidtIntegralCLM_rankOneKernelL2, ContinuousLinearMap.operatorTrace_rankOne,
    L2.inner_def]
  have h1 :
      ∫ x : Multiplicative ℝ,
          ⟪indicatorConstLp 2 hS hμS (1 : ℂ) x, indicatorConstLp 2 hS hμS (1 : ℂ) x⟫_ℂ ∂μ =
        ∫ _ in S, (1 : ℂ) ∂μ := by
    rw [← integral_indicator hS]
    refine integral_congr_ae ?_
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hS) (hμs := hμS)
      (c := (1 : ℂ))] with x hx
    rw [hx]
    by_cases hxS : x ∈ S <;> simp [hxS]
  rw [h1, setIntegral_const, measureReal_def, Complex.real_smul, mul_one]

/-- The image of the unit interval `[0, 1]` inside `Multiplicative ℝ`. -/
@[expose]
def multUnitIcc : Set (Multiplicative ℝ) :=
  Multiplicative.ofAdd '' Icc (0 : ℝ) 1

/-- Coordinate preimage characterization of `PaperLib.MeasureTheory.multUnitIcc`. -/
theorem multUnitIcc_eq_preimage :
    multUnitIcc = Multiplicative.toAdd ⁻¹' Icc (0 : ℝ) 1 := by
  ext x; simp [multUnitIcc, mem_preimage]

/-- Membership characterization of `PaperLib.MeasureTheory.multUnitIcc`. -/
theorem mem_multUnitIcc_iff (x : Multiplicative ℝ) :
    x ∈ multUnitIcc ↔ Multiplicative.toAdd x ∈ Icc (0 : ℝ) 1 := by
  rw [multUnitIcc_eq_preimage, mem_preimage]

/-- `PaperLib.MeasureTheory.multUnitIcc` is Borel measurable in `Multiplicative ℝ`. -/
@[measurability]
theorem measurableSet_multUnitIcc : MeasurableSet multUnitIcc := by
  rw [multUnitIcc_eq_preimage]
  exact continuous_toAdd.measurable measurableSet_Icc

/-- `PaperLib.MeasureTheory.multUnitIcc` has transported Lebesgue measure `1`. -/
theorem multLebesgueVolume_multUnitIcc : multLebesgueVolume multUnitIcc = 1 := by
  rw [multLebesgueVolume_eq_volume, multUnitIcc_eq_preimage]
  change (volume : Measure ℝ) (Icc (0 : ℝ) 1) = 1
  simp

/-- Unit-interval indicator vector in `Lp ℂ 2 multLebesgueVolume` on `Multiplicative ℝ`. -/
@[expose]
def multUnitIccL2 : Lp ℂ 2 multLebesgueVolume :=
  indicatorConstLp 2 measurableSet_multUnitIcc (by simp [multLebesgueVolume_multUnitIcc]) (1 : ℂ)

/-- Almost-everywhere evaluation of `PaperLib.MeasureTheory.multUnitIccL2` as the indicator of
`PaperLib.MeasureTheory.multUnitIcc`. -/
theorem coeFn_multUnitIccL2 :
    (multUnitIccL2 : Multiplicative ℝ → ℂ) =ᵐ[multLebesgueVolume] multUnitIcc.indicator 1 :=
  indicatorConstLp_coeFn

/-- `PaperLib.MeasureTheory.multUnitIccL2` has unit `L²` norm. -/
theorem norm_multUnitIccL2 : ‖multUnitIccL2‖ = 1 := by
  rw [multUnitIccL2, norm_indicatorConstLp (by norm_num) (by norm_num), measureReal_def,
    multLebesgueVolume_multUnitIcc]
  norm_num

/-- Rank-one `L²` kernel on `Multiplicative ℝ × Multiplicative ℝ` built from `multUnitIccL2`. -/
@[expose]
def multUnitIccKernel : Lp ℂ 2 (multLebesgueVolume.prod multLebesgueVolume) :=
  rankOneKernelL2 multUnitIccL2 multUnitIccL2

/-- Almost-everywhere factorization of `PaperLib.MeasureTheory.multUnitIccKernel` as a tensor
product `u x * conj (u y)`. -/
theorem coeFn_multUnitIccKernel :
    (multUnitIccKernel : Multiplicative ℝ × Multiplicative ℝ → ℂ) =ᵐ[
      multLebesgueVolume.prod multLebesgueVolume]
      fun p ↦ multUnitIccL2 p.1 * starRingEnd ℂ (multUnitIccL2 p.2) :=
  coeFn_rankOneKernelL2 multUnitIccL2 multUnitIccL2

/-- `PaperLib.MeasureTheory.multUnitIccKernel` has unit `L²` norm. -/
theorem norm_multUnitIccKernel : ‖multUnitIccKernel‖ = 1 := by
  rw [multUnitIccKernel, norm_rankOneKernelL2, norm_multUnitIccL2, mul_one]

/-- Concrete rank-one trace-class integral operator on `Lp ℂ 2 multLebesgueVolume`. -/
@[expose]
def multUnitIccRankOne :
    Lp ℂ 2 multLebesgueVolume →L[ℂ] Lp ℂ 2 multLebesgueVolume :=
  hilbertSchmidtIntegralCLM multUnitIccKernel

/-- `PaperLib.MeasureTheory.multUnitIccRankOne` coincides with the rank-one projection onto
`PaperLib.MeasureTheory.multUnitIccL2`. -/
theorem multUnitIccRankOne_eq_rankOne :
    multUnitIccRankOne = InnerProductSpace.rankOne ℂ multUnitIccL2 multUnitIccL2 :=
  hilbertSchmidtIntegralCLM_rankOneKernelL2 multUnitIccL2 multUnitIccL2

/-- `PaperLib.MeasureTheory.multUnitIccRankOne` is trace-class (`nuclearENorm ≠ ∞`). -/
theorem multUnitIccRankOne_nuclearENorm_ne_top : multUnitIccRankOne.nuclearENorm ≠ ∞ :=
  rankOneSelf_nuclearENorm_ne_top multUnitIccL2

/-- `PaperLib.MeasureTheory.multUnitIccRankOne` has canonical operator trace `1`. -/
theorem multUnitIccRankOne_operatorTrace : multUnitIccRankOne.operatorTrace = 1 :=
  (operatorTrace_rankOneSelf_indicatorConstLp (μ := multLebesgueVolume)
    measurableSet_multUnitIcc (by rw [multLebesgueVolume_multUnitIcc]; exact ENNReal.one_ne_top)
    ).trans (by rw [multLebesgueVolume_multUnitIcc, ENNReal.toReal_one, Complex.ofReal_one])

/-- **Unweighted Brislawn trace identity on `Multiplicative ℝ`**: the diagonal integral of
`symmIntervalDPrimeSequence.prodSelf.smoothening multUnitIccKernel` equals `1`, matching
`multUnitIccRankOne.operatorTrace = 1`. -/
theorem integral_diag_dPrimeSmoothening_multUnitIcc :
    multUnitIccRankOne.operatorTrace = 1 ∧
    ∫ x : Multiplicative ℝ,
        symmIntervalDPrimeSequence.prodSelf.smoothening
          (multUnitIccKernel : Multiplicative ℝ × Multiplicative ℝ → ℂ) (x, x)
        ∂multLebesgueVolume = 1 := by
  refine ⟨multUnitIccRankOne_operatorTrace, ?_⟩
  rw [← operatorTrace_eq_integral_diag_dPrimeSmoothening symmIntervalDPrimeSequence
    multUnitIccRankOne_nuclearENorm_ne_top rfl, multUnitIccRankOne_operatorTrace]

/-- Smooth, non-constant, strictly positive quadratic weight `x ↦ 1 + (toAdd x)^2` on
`Multiplicative ℝ`. -/
@[expose]
def quadWeight (x : Multiplicative ℝ) : ℝ :=
  1 + (Multiplicative.toAdd x) ^ 2

/-- Weighted measure on `Multiplicative ℝ` with density `PaperLib.MeasureTheory.quadWeight`. -/
@[expose]
def quadWeightMeasure : Measure (Multiplicative ℝ) :=
  multLebesgueVolume.withDensity (fun x ↦ ENNReal.ofReal (quadWeight x))

/-- `PaperLib.MeasureTheory.quadWeightMeasure` is `s`-finite. -/
instance instSFiniteQuadWeightMeasure : SFinite quadWeightMeasure :=
  inferInstanceAs (SFinite (multLebesgueVolume.withDensity fun x ↦ ENNReal.ofReal (quadWeight x)))

/-- `PaperLib.MeasureTheory.quadWeight` is continuous on `Multiplicative ℝ`. -/
@[fun_prop]
theorem continuous_quadWeight : Continuous quadWeight :=
  continuous_const.add (continuous_toAdd.pow 2)

/-- `PaperLib.MeasureTheory.quadWeight` is strictly positive everywhere on `Multiplicative ℝ`. -/
theorem quadWeight_pos (x : Multiplicative ℝ) : 0 < quadWeight x := by
  dsimp only [quadWeight]; positivity

/-- `PaperLib.MeasureTheory.quadWeightMeasure` assigns mass `4 / 3` to `multUnitIcc`. -/
theorem quadWeightMeasure_multUnitIcc :
    quadWeightMeasure multUnitIcc = ENNReal.ofReal (4 / 3) := by
  rw [quadWeightMeasure, withDensity_apply _ measurableSet_multUnitIcc]
  have hint_pos : IntegrableOn quadWeight multUnitIcc multLebesgueVolume :=
    continuous_quadWeight.continuousOn.integrableOn_compact
      (isCompact_Icc.image continuous_ofAdd)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_pos (.of_forall fun x ↦ (quadWeight_pos x).le)]
  congr 1
  rw [multLebesgueVolume_eq_volume, multUnitIcc_eq_preimage]
  change ∫ t in Icc (0 : ℝ) 1, (1 + t ^ 2) ∂volume = 4 / 3
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
    intervalIntegral.integral_add intervalIntegrable_const
      ((continuous_pow 2).intervalIntegrable 0 1)]
  norm_num [intervalIntegral.integral_const, integral_pow]

/-- **Weighted Brislawn trace identity with non-constant strictly positive continuous density**:
on `(Multiplicative ℝ, quadWeightMeasure)`, the rank-one indicator operator on `[0, 1]` has exact
operator trace `4 / 3 ≠ 0`, coinciding with the diagonal integral of its direct
`DPrimeSequence.smoothening` along `symmIntervalDPrimeSequence.prodSelf`. -/
theorem integral_diag_dPrimeSmoothening_quadWeight :
    let u : Lp ℂ 2 quadWeightMeasure :=
      indicatorConstLp 2 measurableSet_multUnitIcc
        (by rw [quadWeightMeasure_multUnitIcc]; exact ENNReal.ofReal_ne_top) (1 : ℂ)
    let K : Lp ℂ 2 (quadWeightMeasure.prod quadWeightMeasure) := rankOneKernelL2 u u
    let T : Lp ℂ 2 quadWeightMeasure →L[ℂ] Lp ℂ 2 quadWeightMeasure := hilbertSchmidtIntegralCLM K
    T.operatorTrace = (4 / 3 : ℂ) ∧
    ∫ x : Multiplicative ℝ,
        symmIntervalDPrimeSequence.prodSelf.smoothening
          (K : Multiplicative ℝ × Multiplicative ℝ → ℂ) (x, x) ∂quadWeightMeasure =
      (4 / 3 : ℂ) := by
  intro u K T
  have hfin : quadWeightMeasure multUnitIcc ≠ ∞ := by
    rw [quadWeightMeasure_multUnitIcc]; exact ENNReal.ofReal_ne_top
  have hT : T.nuclearENorm ≠ ∞ := rankOneSelf_nuclearENorm_ne_top u
  have htr : T.operatorTrace = (4 / 3 : ℂ) := by
    have h := operatorTrace_rankOneSelf_indicatorConstLp measurableSet_multUnitIcc hfin
    rw [quadWeightMeasure_multUnitIcc, ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 4 / 3)] at h
    push_cast at h
    exact h
  refine ⟨htr, ?_⟩
  have hbr :
      T.operatorTrace =
        ∫ x : Multiplicative ℝ,
          symmIntervalDPrimeSequence.prodSelf.smoothening
            (K : Multiplicative ℝ × Multiplicative ℝ → ℂ) (x, x) ∂quadWeightMeasure := by
    dsimp only [quadWeightMeasure] at u K T ⊢
    exact operatorTrace_eq_integral_diag_dPrimeSmoothening_withDensity_of_continuous_pos
      symmIntervalDPrimeSequence continuous_quadWeight quadWeight_pos (T := T) hT (K := K) rfl
  rw [← hbr, htr]

/-- Discontinuous indicator density on `Multiplicative ℝ` supported on `[0, 1]` and vanishing on
its infinite-measure complement. -/
@[expose]
def unitIccWeight (x : Multiplicative ℝ) : ℝ :=
  multUnitIcc.indicator 1 x

/-- Subordinate Radon measure on `Multiplicative ℝ` with discontinuous vanishing density
`PaperLib.MeasureTheory.unitIccWeight`. -/
@[expose]
def unitIccWeightMeasure : Measure (Multiplicative ℝ) :=
  multLebesgueVolume.withDensity (fun x ↦ ENNReal.ofReal (unitIccWeight x))

/-- `PaperLib.MeasureTheory.unitIccWeightMeasure` is `s`-finite. -/
instance instSFiniteUnitIccWeightMeasure : SFinite unitIccWeightMeasure :=
  inferInstanceAs
    (SFinite (multLebesgueVolume.withDensity fun x ↦ ENNReal.ofReal (unitIccWeight x)))

/-- `PaperLib.MeasureTheory.unitIccWeight` is locally integrable with respect to
`multLebesgueVolume`. -/
theorem locallyIntegrable_unitIccWeight :
    LocallyIntegrable unitIccWeight multLebesgueVolume :=
  ((integrableOn_const (hs := by simp [multLebesgueVolume_multUnitIcc])).integrable_indicator
    measurableSet_multUnitIcc).locallyIntegrable

/-- `PaperLib.MeasureTheory.unitIccWeight` is nonnegative everywhere on `Multiplicative ℝ`. -/
theorem unitIccWeight_nonneg (x : Multiplicative ℝ) : 0 ≤ unitIccWeight x := by
  dsimp only [unitIccWeight]
  exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

/-- `PaperLib.MeasureTheory.unitIccWeightMeasure` is a probability measure (`Set.univ` has
measure `1`). -/
theorem unitIccWeightMeasure_univ : unitIccWeightMeasure Set.univ = 1 := by
  rw [unitIccWeightMeasure, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have heq : (fun x ↦ ENNReal.ofReal (unitIccWeight x)) =
      multUnitIcc.indicator (fun _ ↦ (1 : ℝ≥0∞)) := by
    ext x
    dsimp only [unitIccWeight]
    by_cases hx : x ∈ multUnitIcc <;> simp [hx]
  rw [heq, lintegral_indicator measurableSet_multUnitIcc, lintegral_const, one_mul,
    Measure.restrict_apply_univ, multLebesgueVolume_multUnitIcc]

/-- **Subordinate Radon measure trace identity with discontinuous, vanishing density**: on
`(Multiplicative ℝ, unitIccWeightMeasure)`, the constant-`1` kernel operator has trace `1`,
verified by the continuous-kernel trace formula for subordinate Radon measures. -/
theorem operatorTrace_unitIccWeight :
    let u : Lp ℂ 2 unitIccWeightMeasure :=
      indicatorConstLp 2 MeasurableSet.univ
        (by rw [unitIccWeightMeasure_univ]; exact ENNReal.one_ne_top) (1 : ℂ)
    let K : Lp ℂ 2 (unitIccWeightMeasure.prod unitIccWeightMeasure) := rankOneKernelL2 u u
    let T : Lp ℂ 2 unitIccWeightMeasure →L[ℂ] Lp ℂ 2 unitIccWeightMeasure :=
      hilbertSchmidtIntegralCLM K
    T.operatorTrace = 1 ∧
    ∫ _ : Multiplicative ℝ, (1 : ℂ) ∂unitIccWeightMeasure = 1 := by
  intro u K T
  have hfin : unitIccWeightMeasure Set.univ ≠ ∞ := by
    rw [unitIccWeightMeasure_univ]; exact ENNReal.one_ne_top
  have hT : T.nuclearENorm ≠ ∞ := rankOneSelf_nuclearENorm_ne_top u
  have hu_ae : (u : Multiplicative ℝ → ℂ) =ᵐ[unitIccWeightMeasure] fun _ ↦ (1 : ℂ) := by
    filter_upwards [indicatorConstLp_coeFn (p := 2) (μ := unitIccWeightMeasure)
      (hs := MeasurableSet.univ) (hμs := hfin) (c := (1 : ℂ))] with x hx
    rw [hx, Set.indicator_univ]
  have hK_ae : (K : Multiplicative ℝ × Multiplicative ℝ → ℂ) =ᵐ[(unitIccWeightMeasure.prod
      unitIccWeightMeasure)] fun _ ↦ (1 : ℂ) := by
    filter_upwards [coeFn_rankOneKernelL2 u u, quasiMeasurePreserving_fst.ae hu_ae,
      quasiMeasurePreserving_snd.ae hu_ae] with p hp h1 h2
    rw [hp, h1, h2, map_one, mul_one]
  have hint1 : ∫ _ : Multiplicative ℝ, (1 : ℂ) ∂unitIccWeightMeasure = 1 := by
    rw [integral_const, measureReal_def, unitIccWeightMeasure_univ, ENNReal.toReal_one, one_smul]
  have htr : T.operatorTrace = ∫ _ : Multiplicative ℝ, (1 : ℂ) ∂unitIccWeightMeasure :=
    operatorTrace_eq_integral_diag_of_continuous_kernel_withDensity symmIntervalDPrimeSequence
      locallyIntegrable_unitIccWeight (.of_forall unitIccWeight_nonneg) (T := T) hT (K := K) rfl
      continuous_const hK_ae
  exact ⟨htr.trans hint1, hint1⟩

end ConcreteExamples

end PaperLib.MeasureTheory
