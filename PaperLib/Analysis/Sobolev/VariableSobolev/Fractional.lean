/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Sobolev.VariableSobolev.Lebesgue
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Topology.Sets.Opens

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Variable-Exponent Fractional Sobolev Spaces and Local Log-Hölder Trace

For an open subset `Ω ⊆ ℝ^n`, a fractional order `s ∈ (0, 1)`, and a variable exponent
`p : ℝ^n × ℝ^n → ℝ`, the fractional difference quotient of order `s` of a scalar function
`u : ℝ^n → ℝ` is

`fracDiffQuotient s u (x, y) = if x = y then 0 else |u x - u y| / ‖x - y‖ ^ s`.

Integrating against the singular Gagliardo kernel measure

`dμ_{Ω, s}(x, y) = s (1 - s) ‖x - y‖^{-n} 1_{x ≠ y} dx dy` on `Ω × Ω`

defines the variable-exponent fractional Gagliardo modular

`varFracSobolevModular p Ω s u = varLebesgueModular p (fracDiffQuotient s u) μ_{Ω, s}`

and the extended and real-valued Gagliardo--Luxemburg seminorms `eVarFracSobolevSeminorm` and
`varFracSobolevSeminorm`. A function `u : ℝ^n → ℝ` belongs to the variable-exponent fractional
Sobolev space `W^{s, p(·, ·)}(Ω)` (`MemVarFracSobolev p Ω s u`) when `u ∈ L^{p(·, ·)}(Ω)` along
the diagonal exponent `x ↦ p(x, x)` and `eVarFracSobolevSeminorm p Ω s u < ⊤`.

We establish:
* Measurability of fractional difference quotients and the double-integral representation
  `varFracSobolevModular p Ω s u =`
  `ENNReal.ofReal (s * (1 - s)) *`
  `∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal (|u x - u y| ^ p(x, y) / ‖x - y‖ ^ (n + s p(x, y)))`
  for `0 < s < 1`.
* Seminorm homogeneity, subadditivity, vector-space closure of `MemVarFracSobolev p Ω s`,
  two-sided power bounds between `varFracSobolevSeminorm` and `varFracSobolevModular`,
  equivalence of seminorm and modular convergence to zero, modular continuity, and the
  two-exponent upper bound by the constant exponents `pMin` and `pMax`.
* One-sided local log-Hölder oscillation `HasLocalLogHolderModulus p Ω L` in the second
  argument: uniform kernel-exponent comparison
  `L^{-(1 - s)} ≤ ‖x - y‖^{(1 - s)(p(x, y) - p(x, x))} ≤ L^{1 - s}` for `s ∈ [0, 1]`,
  continuity of `y ↦ p(x, y)` at `x`, and almost-everywhere measurability and `[pMin, pMax]`
  bounds of the diagonal trace `x ↦ p(x, x)` via Fubini ball averages.

## Main declarations

* `PaperLib.MeasureTheory.fracDiffQuotient`, `PaperLib.MeasureTheory.fracDiffQuotient_def`,
  `PaperLib.MeasureTheory.fracDiffQuotient_self`,
  `PaperLib.MeasureTheory.fracDiffQuotient_of_ne`,
  `PaperLib.MeasureTheory.aestronglyMeasurable_fracDiffQuotient`: fractional difference quotient
  and its almost-everywhere strong measurability on `Ω × Ω`.
* `PaperLib.MeasureTheory.varFracSobolevKernelMeasure`,
  `PaperLib.MeasureTheory.varFracSobolevKernelMeasure_def`: the singular kernel measure
  `s (1 - s) ‖x - y‖^{-n} 1_{x ≠ y} dx dy` on `Ω × Ω`.
* `PaperLib.MeasureTheory.varFracSobolevModular`,
  `PaperLib.MeasureTheory.varFracSobolevModular_def`,
  `PaperLib.MeasureTheory.varFracSobolevModular_eq_lintegral_lintegral`: variable-exponent
  fractional Sobolev modular and its iterated Lebesgue integral formula.
* `PaperLib.MeasureTheory.eVarFracSobolevSeminorm`,
  `PaperLib.MeasureTheory.eVarFracSobolevSeminorm_def`,
  `PaperLib.MeasureTheory.varFracSobolevSeminorm`,
  `PaperLib.MeasureTheory.varFracSobolevSeminorm_def`,
  `PaperLib.MeasureTheory.MemVarFracSobolev`, `PaperLib.MeasureTheory.memVarFracSobolev_iff`:
  extended and real-valued fractional Gagliardo--Luxemburg seminorms and space membership.
* `PaperLib.MeasureTheory.min_rpow_le_toReal_varFracSobolevModular`,
  `PaperLib.MeasureTheory.toReal_varFracSobolevModular_le_max_rpow`,
  `PaperLib.MeasureTheory.tendsto_varFracSobolevSeminorm_sub_iff_tendsto_varFracSobolevModular_sub`,
  `PaperLib.MeasureTheory.tendsto_toReal_varFracSobolevModular_of_tendsto_sub`,
  `PaperLib.MeasureTheory.varFracSobolevModular_le_add_const`: modular--seminorm comparisons,
  convergence equivalence, modular continuity, and two-exponent domination.
* `PaperLib.MeasureTheory.ballOscillation`, `PaperLib.MeasureTheory.HasLocalLogHolderModulus`,
  `PaperLib.MeasureTheory.rpow_sub_diag_le_of_hasLocalLogHolderModulus`,
  `PaperLib.MeasureTheory.continuousAt_snd_of_hasLocalLogHolderModulus`,
  `PaperLib.MeasureTheory.aemeasurable_diag_of_hasLocalLogHolderModulus`,
  `PaperLib.MeasureTheory.ae_diag_mem_Icc_of_hasLocalLogHolderModulus`,
  `PaperLib.MeasureTheory.hasEssentialExponentBounds_diag_of_hasLocalLogHolderModulus`: local
  log-Hölder modulus and diagonal trace regularity.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal

namespace PaperLib.MeasureTheory

section DiffQuotient

variable {n : ℕ}

/-- The fractional difference quotient of order `s` of a scalar function
`u : EuclideanSpace ℝ (Fin n) → ℝ`, set to `0` on the diagonal `z.1 = z.2` and equal to
`|u z.1 - u z.2| / ‖z.1 - z.2‖ ^ s` off the diagonal. -/
noncomputable def fracDiffQuotient (s : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) : ℝ :=
  if z.1 = z.2 then 0 else |u z.1 - u z.2| / ‖z.1 - z.2‖ ^ s

/-- Unfolding identity for `PaperLib.MeasureTheory.fracDiffQuotient`. -/
theorem fracDiffQuotient_def (s : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    fracDiffQuotient s u z = if z.1 = z.2 then 0 else |u z.1 - u z.2| / ‖z.1 - z.2‖ ^ s := by
  rfl

/-- Diagonal vanishing of `PaperLib.MeasureTheory.fracDiffQuotient`. -/
@[simp]
theorem fracDiffQuotient_self (s : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    fracDiffQuotient s u (x, x) = 0 := by
  exact ite_eq_left_iff.mpr fun _ ↦ by simp

/-- Off-diagonal evaluation of `PaperLib.MeasureTheory.fracDiffQuotient`. -/
theorem fracDiffQuotient_of_ne {s : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)} (hz : z.1 ≠ z.2) :
    fracDiffQuotient s u z = |u z.1 - u z.2| / ‖z.1 - z.2‖ ^ s := by
  exact ite_eq_right_iff.mpr fun h ↦ absurd h hz

/-- Nonnegativity of `PaperLib.MeasureTheory.fracDiffQuotient`. -/
theorem fracDiffQuotient_nonneg (s : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    0 ≤ fracDiffQuotient s u z := by
  unfold fracDiffQuotient
  split_ifs
  · exact le_rfl
  · exact div_nonneg (abs_nonneg _) (Real.rpow_nonneg (norm_nonneg _) _)

/-- Vanishing of `PaperLib.MeasureTheory.fracDiffQuotient` on the zero function. -/
@[simp]
theorem fracDiffQuotient_zero (s : ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    fracDiffQuotient s (0 : EuclideanSpace ℝ (Fin n) → ℝ) z = 0 := by
  unfold fracDiffQuotient
  split_ifs <;> simp

/-- Negation invariance of `PaperLib.MeasureTheory.fracDiffQuotient`. -/
@[simp]
theorem fracDiffQuotient_neg (s : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    fracDiffQuotient s (-u) = fracDiffQuotient s u := by
  ext z
  unfold fracDiffQuotient
  split_ifs
  · rfl
  · simp only [Pi.neg_apply, neg_sub_neg, abs_sub_comm]

/-- Scalar homogeneity of `PaperLib.MeasureTheory.fracDiffQuotient`. -/
theorem fracDiffQuotient_smul (s c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    fracDiffQuotient s (fun x ↦ c * u x) z = |c| * fracDiffQuotient s u z := by
  unfold fracDiffQuotient
  split_ifs
  · simp
  · rw [← mul_sub, abs_mul, mul_div_assoc]

/-- Subadditivity of `PaperLib.MeasureTheory.fracDiffQuotient` under pointwise addition. -/
theorem fracDiffQuotient_add_le (s : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    fracDiffQuotient s (u + v) z ≤ fracDiffQuotient s u z + fracDiffQuotient s v z := by
  unfold fracDiffQuotient
  split_ifs
  · simp
  · rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    have hsplit : (u + v) z.1 - (u + v) z.2 = (u z.1 - u z.2) + (v z.1 - v z.2) := by
      simp only [Pi.add_apply]; ring
    rw [hsplit]
    exact abs_add_le _ _

/-- Reverse-triangle pointwise bound between fractional difference quotients. -/
theorem abs_fracDiffQuotient_sub_le (s : ℝ) (u v : EuclideanSpace ℝ (Fin n) → ℝ)
    (z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    |fracDiffQuotient s u z - fracDiffQuotient s v z| ≤ fracDiffQuotient s (u - v) z := by
  unfold fracDiffQuotient
  split_ifs
  · simp
  · rw [← sub_div, abs_div, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    refine div_le_div_of_nonneg_right ?_ (Real.rpow_nonneg (norm_nonneg _) _)
    have hsplit : (u - v) z.1 - (u - v) z.2 = (u z.1 - u z.2) - (v z.1 - v z.2) := by
      simp only [Pi.sub_apply]; ring
    rw [hsplit]
    exact abs_abs_sub_abs_le_abs_sub _ _

/-- Almost-everywhere strong measurability of `fracDiffQuotient s u` on `Ω × Ω` whenever `u` is
almost-everywhere strongly measurable on `Ω`. -/
theorem aestronglyMeasurable_fracDiffQuotient
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    AEStronglyMeasurable (fracDiffQuotient s u)
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) := by
  have hdiff : AEMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ |u z.1 - u z.2|)
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
    (hu.comp_fst.sub hu.comp_snd).norm.aemeasurable
  have hpow : Measurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ ‖z.1 - z.2‖ ^ s) :=
    ((continuous_fst.sub continuous_snd).norm.measurable).pow_const s
  have hquot : AEMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |u z.1 - u z.2| / ‖z.1 - z.2‖ ^ s)
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :=
    hdiff.div hpow.aemeasurable
  have hdiag : MeasurableSet
      {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | z.1 = z.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  let q₀ := hquot.mk _
  have hite_meas : Measurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        if z.1 = z.2 then (0 : ℝ) else q₀ z) :=
    measurable_const.ite hdiag hquot.measurable_mk
  refine (hite_meas.aemeasurable.congr ?_).aestronglyMeasurable
  filter_upwards [hquot.ae_eq_mk] with z hz
  unfold fracDiffQuotient
  split_ifs
  · rfl
  · exact hz.symm

end DiffQuotient

section KernelMeasureAndModular

variable {n : ℕ}

/-- The singular Gagliardo kernel measure
`s (1 - s) ‖x - y‖^{-n} 1_{x ≠ y} dx dy` on `Ω × Ω` associated with fractional order `s`. -/
noncomputable def varFracSobolevKernelMeasure (n : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
    (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).withDensity
    (fun z ↦ ENNReal.ofReal (s * (1 - s)) *
      if z.1 = z.2 then 0 else ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(n : ℝ))))

/-- Unfolding identity for `PaperLib.MeasureTheory.varFracSobolevKernelMeasure`. -/
theorem varFracSobolevKernelMeasure_def (n : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ) :
    varFracSobolevKernelMeasure n Ω s =
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))).withDensity
        (fun z ↦ ENNReal.ofReal (s * (1 - s)) *
          if z.1 = z.2 then 0 else ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(n : ℝ)))) := by
  rfl

private lemma measurable_varFracSobolevDensity (n : ℕ) (s : ℝ) :
    Measurable (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal (s * (1 - s)) *
        if z.1 = z.2 then 0 else ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(n : ℝ)))) := by
  have hdiag : MeasurableSet
      {z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) | z.1 = z.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hpow : Measurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(n : ℝ)))) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_fst.sub continuous_snd).norm.measurable).pow_const (-(n : ℝ)))
  exact (measurable_const.ite hdiag hpow).const_mul _

/-- Absolute continuity of `varFracSobolevKernelMeasure n Ω s` with respect to the product
Lebesgue measure on `Ω × Ω`. -/
theorem varFracSobolevKernelMeasure_absolutelyContinuous (n : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ) :
    varFracSobolevKernelMeasure n Ω s ≪
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  withDensity_absolutelyContinuous _ _

/-- Almost-everywhere strong measurability of `fracDiffQuotient s u` with respect to
`varFracSobolevKernelMeasure n Ω s`. -/
theorem aestronglyMeasurable_fracDiffQuotient_kernelMeasure
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    AEStronglyMeasurable (fracDiffQuotient s u) (varFracSobolevKernelMeasure n Ω s) :=
  (aestronglyMeasurable_fracDiffQuotient hu).mono_ac
    (varFracSobolevKernelMeasure_absolutelyContinuous n Ω s)

/-- Transfer of essential exponent bounds from the product Lebesgue measure on `Ω × Ω` to
`varFracSobolevKernelMeasure n Ω s`. -/
theorem HasEssentialExponentBounds.varFracSobolevKernelMeasure
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))) (s : ℝ) :
    HasEssentialExponentBounds p pMin pMax (varFracSobolevKernelMeasure n Ω s) := by
  exact hasEssentialExponentBounds_iff.2
    ⟨hp.aemeasurable.mono_ac (varFracSobolevKernelMeasure_absolutelyContinuous n Ω s),
      hp.one_le_lower, hp.lower_le_upper,
      (varFracSobolevKernelMeasure_absolutelyContinuous n Ω s).ae_le hp.ae_mem_Icc⟩

/-- The variable-exponent fractional Gagliardo modular
`ρ_{s, p(·, ·), Ω}(u) =`
`varLebesgueModular p (fracDiffQuotient s u) (varFracSobolevKernelMeasure n Ω s)`. -/
noncomputable def varFracSobolevModular
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  varLebesgueModular p (fracDiffQuotient s u) (varFracSobolevKernelMeasure n Ω s)

/-- Unfolding identity for `PaperLib.MeasureTheory.varFracSobolevModular`. -/
theorem varFracSobolevModular_def
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    varFracSobolevModular p Ω s u =
      varLebesgueModular p (fracDiffQuotient s u) (varFracSobolevKernelMeasure n Ω s) := by
  rfl

/-- Vanishing of `PaperLib.MeasureTheory.varFracSobolevModular` on the zero function under essential
exponent bounds. -/
theorem varFracSobolevModular_zero
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))) (s : ℝ) :
    varFracSobolevModular p Ω s (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
  rw [varFracSobolevModular_def]
  have hzero : fracDiffQuotient s (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
    ext z; simp
  rw [hzero]
  exact varLebesgueModular_zero (hp.varFracSobolevKernelMeasure s)

/-- Negation invariance of `PaperLib.MeasureTheory.varFracSobolevModular`. -/
@[simp]
theorem varFracSobolevModular_neg
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    varFracSobolevModular p Ω s (-u) = varFracSobolevModular p Ω s u := by
  simp [varFracSobolevModular_def]

/-- Almost-everywhere congruence invariance of `PaperLib.MeasureTheory.varFracSobolevModular`. -/
theorem varFracSobolevModular_congr_ae
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v) :
    varFracSobolevModular p Ω s u = varFracSobolevModular p Ω s v := by
  rw [varFracSobolevModular_def, varFracSobolevModular_def]
  refine varLebesgueModular_congr_ae p ?_
  refine (varFracSobolevKernelMeasure_absolutelyContinuous n Ω s).ae_le ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae huv,
    Measure.quasiMeasurePreserving_snd.ae huv] with z hz1 hz2
  simp [fracDiffQuotient, hz1, hz2]

/-- **Iterated Lebesgue integral representation** of `varFracSobolevModular`: for `0 < s < 1`,
essential exponent bounds `1 ≤ pMin ≤ p(x, y) ≤ pMax` almost everywhere on `Ω × Ω`, and
`AEStronglyMeasurable u (volume.restrict Ω)`,
`varFracSobolevModular p Ω s u =`
`ENNReal.ofReal (s * (1 - s)) *`
`∫⁻ x in Ω, ∫⁻ y in Ω, ENNReal.ofReal (|u x - u y| ^ p (x, y) / ‖x - y‖ ^ (n + s * p (x, y)))`. -/
theorem varFracSobolevModular_eq_lintegral_lintegral
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    (_hs0 : 0 < s) (_hs1 : s < 1)
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    varFracSobolevModular p Ω s u =
      ENNReal.ofReal (s * (1 - s)) *
        ∫⁻ x in (Ω : Set (EuclideanSpace ℝ (Fin n))),
          ∫⁻ y in (Ω : Set (EuclideanSpace ℝ (Fin n))),
            ENNReal.ofReal (|u x - u y| ^ p (x, y) / ‖x - y‖ ^ ((n : ℝ) + s * p (x, y))) := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (s * (1 - s)) *
      if z.1 = z.2 then 0 else ENNReal.ofReal (‖z.1 - z.2‖ ^ (-(n : ℝ)))
  have hmeas_g : AEMeasurable
      (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal (‖fracDiffQuotient s u z‖ ^ p z)) (μΩ.prod μΩ) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((aestronglyMeasurable_fracDiffQuotient hu).norm.aemeasurable.pow hp.aemeasurable)
  rw [varFracSobolevModular_def, varLebesgueModular_def, varFracSobolevKernelMeasure_def,
    lintegral_withDensity_eq_lintegral_mul₀ (measurable_varFracSobolevDensity n s).aemeasurable
      hmeas_g]
  let f : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ≥0∞ :=
    fun z ↦ ENNReal.ofReal (|u z.1 - u z.2| ^ p z / ‖z.1 - z.2‖ ^ ((n : ℝ) + s * p z))
  have hae : (fun z ↦ (w * fun z' ↦ ENNReal.ofReal (‖fracDiffQuotient s u z'‖ ^ p z')) z)
      =ᵐ[μΩ.prod μΩ] fun z ↦ ENNReal.ofReal (s * (1 - s)) * f z := by
    filter_upwards [hp.ae_mem_Icc] with z ⟨hp1, _⟩
    dsimp only [Pi.mul_apply, w, f]
    by_cases hzd : z.1 = z.2
    · simp only [hzd, ↓reduceIte, mul_zero, zero_mul, sub_self, norm_zero]
      have hexp_pos : 0 < (n : ℝ) + s * p z := by
        have hp_pos : 0 < p z := zero_lt_one.trans_le (hp.one_le_lower.trans hp1)
        positivity
      rw [Real.zero_rpow hexp_pos.ne', div_zero, ENNReal.ofReal_zero, mul_zero]
    · simp only [hzd, ↓reduceIte, fracDiffQuotient_of_ne hzd, Real.norm_eq_abs]
      have hd_pos : 0 < ‖z.1 - z.2‖ := norm_pos_iff.2 (sub_ne_zero.2 hzd)
      have hquot_nn : 0 ≤ |u z.1 - u z.2| / ‖z.1 - z.2‖ ^ s :=
        div_nonneg (abs_nonneg _) (Real.rpow_nonneg hd_pos.le _)
      rw [abs_of_nonneg hquot_nn, mul_assoc,
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hd_pos.le _)]
      congr 2
      rw [Real.div_rpow (abs_nonneg _) (Real.rpow_nonneg hd_pos.le _),
        ← Real.rpow_mul hd_pos.le, Real.rpow_neg hd_pos.le, inv_mul_eq_div, div_div,
        ← Real.rpow_add hd_pos, add_comm (s * p z) (n : ℝ)]
  have hmeas_f : AEMeasurable f (μΩ.prod μΩ) := by
    have hnum : AEMeasurable
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          |u z.1 - u z.2| ^ p z) (μΩ.prod μΩ) :=
      (hu.comp_fst.sub hu.comp_snd).norm.aemeasurable.pow hp.aemeasurable
    have hden : AEMeasurable
        (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          ‖z.1 - z.2‖ ^ ((n : ℝ) + s * p z)) (μΩ.prod μΩ) :=
      ((continuous_fst.sub continuous_snd).norm.measurable.aemeasurable).pow
        (aemeasurable_const.add (aemeasurable_const.mul hp.aemeasurable))
    exact ENNReal.measurable_ofReal.comp_aemeasurable (hnum.div hden)
  rw [lintegral_congr_ae hae, lintegral_const_mul'' _ hmeas_f, lintegral_prod f hmeas_f]

end KernelMeasureAndModular

section SeminormAndSpace

variable {n : ℕ}

/-- The extended variable-exponent fractional Gagliardo--Luxemburg seminorm
`[u]_{s, p(·, ·), Ω}^* =`
`eVarLuxemburgNorm p (fracDiffQuotient s u) (varFracSobolevKernelMeasure n Ω s)`. -/
noncomputable def eVarFracSobolevSeminorm
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ≥0∞ :=
  eVarLuxemburgNorm p (fracDiffQuotient s u) (varFracSobolevKernelMeasure n Ω s)

/-- Unfolding identity for `PaperLib.MeasureTheory.eVarFracSobolevSeminorm`. -/
theorem eVarFracSobolevSeminorm_def
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    eVarFracSobolevSeminorm p Ω s u =
      eVarLuxemburgNorm p (fracDiffQuotient s u) (varFracSobolevKernelMeasure n Ω s) := by
  rfl

/-- The real-valued variable-exponent fractional Gagliardo--Luxemburg seminorm
`(eVarFracSobolevSeminorm p Ω s u).toReal`. -/
noncomputable def varFracSobolevSeminorm
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (eVarFracSobolevSeminorm p Ω s u).toReal

/-- Unfolding identity for `PaperLib.MeasureTheory.varFracSobolevSeminorm`. -/
theorem varFracSobolevSeminorm_def
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    varFracSobolevSeminorm p Ω s u = (eVarFracSobolevSeminorm p Ω s u).toReal := by
  rfl

/-- Nonnegativity of `PaperLib.MeasureTheory.varFracSobolevSeminorm`. -/
theorem varFracSobolevSeminorm_nonneg
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ varFracSobolevSeminorm p Ω s u :=
  ENNReal.toReal_nonneg

/-- Membership in the variable-exponent fractional Sobolev space `W^{s, p(·, ·)}(Ω)`:
`u` belongs to `L^{p(·, ·)}(Ω)` with respect to the diagonal exponent `x ↦ p (x, x)` and has
finite extended fractional Gagliardo--Luxemburg seminorm. -/
def MemVarFracSobolev
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  MemVarLebesgue (fun x ↦ p (x, x)) u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
    eVarFracSobolevSeminorm p Ω s u < ⊤

/-- Definitional characterization of `PaperLib.MeasureTheory.MemVarFracSobolev`. -/
@[simp, grind =]
theorem memVarFracSobolev_iff
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} :
    MemVarFracSobolev p Ω s u ↔
      MemVarLebesgue (fun x ↦ p (x, x)) u
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
        eVarFracSobolevSeminorm p Ω s u < ⊤ := by
  rfl

/-- Diagonal `L^{p(·, ·)}(Ω)` membership of any function in `MemVarFracSobolev p Ω s`. -/
theorem MemVarFracSobolev.memVarLebesgue_diag
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemVarFracSobolev p Ω s u) :
    MemVarLebesgue (fun x ↦ p (x, x)) u
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  exact hu.1

/-- Almost-everywhere strong measurability on `Ω` of any function in `MemVarFracSobolev p Ω s`. -/
theorem MemVarFracSobolev.aestronglyMeasurable
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemVarFracSobolev p Ω s u) :
    AEStronglyMeasurable u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  exact hu.1.aestronglyMeasurable

/-- Finiteness of the extended fractional Gagliardo--Luxemburg seminorm for any function in
`MemVarFracSobolev p Ω s`. -/
theorem MemVarFracSobolev.eVarFracSobolevSeminorm_lt_top
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemVarFracSobolev p Ω s u) :
    eVarFracSobolevSeminorm p Ω s u < ⊤ := by
  exact hu.2

/-- Variable-exponent Lebesgue membership of the fractional difference quotient on `Ω × Ω`
for any function in `MemVarFracSobolev p Ω s`. -/
theorem MemVarFracSobolev.memVarLebesgue_fracDiffQuotient
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemVarFracSobolev p Ω s u) :
    MemVarLebesgue p (fracDiffQuotient s u) (varFracSobolevKernelMeasure n Ω s) := by
  exact memVarLebesgue_iff.2
    ⟨aestronglyMeasurable_fracDiffQuotient_kernelMeasure hu.aestronglyMeasurable,
      hu.eVarFracSobolevSeminorm_lt_top⟩

/-- Almost-everywhere congruence invariance of `PaperLib.MeasureTheory.eVarFracSobolevSeminorm`. -/
theorem eVarFracSobolevSeminorm_congr_ae
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v) :
    eVarFracSobolevSeminorm p Ω s u = eVarFracSobolevSeminorm p Ω s v := by
  rw [eVarFracSobolevSeminorm_def, eVarFracSobolevSeminorm_def]
  refine eVarLuxemburgNorm_congr_ae p ?_
  refine (varFracSobolevKernelMeasure_absolutelyContinuous n Ω s).ae_le ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae huv,
    Measure.quasiMeasurePreserving_snd.ae huv] with z hz1 hz2
  simp [fracDiffQuotient, hz1, hz2]

/-- Almost-everywhere congruence invariance of `PaperLib.MeasureTheory.varFracSobolevSeminorm`. -/
theorem varFracSobolevSeminorm_congr_ae
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (huv : u =ᵐ[volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))] v) :
    varFracSobolevSeminorm p Ω s u = varFracSobolevSeminorm p Ω s v := by
  simp only [varFracSobolevSeminorm_def, eVarFracSobolevSeminorm_congr_ae p Ω s huv]

/-- Negation invariance of `PaperLib.MeasureTheory.eVarFracSobolevSeminorm`. -/
@[simp]
theorem eVarFracSobolevSeminorm_neg
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    eVarFracSobolevSeminorm p Ω s (-u) = eVarFracSobolevSeminorm p Ω s u := by
  simp [eVarFracSobolevSeminorm_def]

/-- Negation invariance of `PaperLib.MeasureTheory.varFracSobolevSeminorm`. -/
@[simp]
theorem varFracSobolevSeminorm_neg
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (s : ℝ)
    (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    varFracSobolevSeminorm p Ω s (-u) = varFracSobolevSeminorm p Ω s u := by
  simp [varFracSobolevSeminorm_def]

/-- Scalar homogeneity of `PaperLib.MeasureTheory.eVarFracSobolevSeminorm`. -/
theorem eVarFracSobolevSeminorm_smul
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (s c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    eVarFracSobolevSeminorm p Ω s (fun x ↦ c * u x) =
      ENNReal.ofReal |c| * eVarFracSobolevSeminorm p Ω s u := by
  rw [eVarFracSobolevSeminorm_def, eVarFracSobolevSeminorm_def]
  have hnorm : eVarLuxemburgNorm p (fracDiffQuotient s (fun x ↦ c * u x))
      (varFracSobolevKernelMeasure n Ω s) =
      eVarLuxemburgNorm p (fun z ↦ c • fracDiffQuotient s u z)
        (varFracSobolevKernelMeasure n Ω s) := by
    refine eVarLuxemburgNorm_congr_norm_ae p (Eventually.of_forall fun z ↦ ?_)
    rw [fracDiffQuotient_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      Real.norm_eq_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg c) (fracDiffQuotient_nonneg s u z)),
      abs_of_nonneg (fracDiffQuotient_nonneg s u z)]
  rw [hnorm, eVarLuxemburgNorm_smul (hp.varFracSobolevKernelMeasure s) c]

/-- Scalar homogeneity of `PaperLib.MeasureTheory.varFracSobolevSeminorm`. -/
theorem varFracSobolevSeminorm_smul
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (s c : ℝ) (u : EuclideanSpace ℝ (Fin n) → ℝ) :
    varFracSobolevSeminorm p Ω s (fun x ↦ c * u x) =
      |c| * varFracSobolevSeminorm p Ω s u := by
  simp only [varFracSobolevSeminorm_def, eVarFracSobolevSeminorm_smul hp, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (abs_nonneg c)]

/-- Subadditivity of `PaperLib.MeasureTheory.eVarFracSobolevSeminorm`. -/
theorem eVarFracSobolevSeminorm_add_le
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (s : ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hv : AEStronglyMeasurable v (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    eVarFracSobolevSeminorm p Ω s (u + v) ≤
      eVarFracSobolevSeminorm p Ω s u + eVarFracSobolevSeminorm p Ω s v := by
  have hpk := hp.varFracSobolevKernelMeasure s
  have hqu := aestronglyMeasurable_fracDiffQuotient_kernelMeasure (s := s) hu
  have hqv := aestronglyMeasurable_fracDiffQuotient_kernelMeasure (s := s) hv
  rw [eVarFracSobolevSeminorm_def, eVarFracSobolevSeminorm_def, eVarFracSobolevSeminorm_def]
  refine (eVarLuxemburgNorm_mono_ae hpk (Eventually.of_forall fun z ↦ ?_)).trans
    (eVarLuxemburgNorm_add_le hpk hqu hqv)
  rw [Real.norm_eq_abs, abs_of_nonneg (fracDiffQuotient_nonneg s (u + v) z),
    Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (fracDiffQuotient_nonneg s u z) (fracDiffQuotient_nonneg s v z))]
  exact fracDiffQuotient_add_le s u v z

/-- Subadditivity of `PaperLib.MeasureTheory.varFracSobolevSeminorm` on
`MemVarFracSobolev p Ω s`. -/
theorem varFracSobolevSeminorm_add_le
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (s : ℝ) {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemVarFracSobolev p Ω s u) (hv : MemVarFracSobolev p Ω s v) :
    varFracSobolevSeminorm p Ω s (u + v) ≤
      varFracSobolevSeminorm p Ω s u + varFracSobolevSeminorm p Ω s v := by
  simp only [varFracSobolevSeminorm_def]
  rw [← ENNReal.toReal_add hu.eVarFracSobolevSeminorm_lt_top.ne
    hv.eVarFracSobolevSeminorm_lt_top.ne]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.2
      ⟨hu.eVarFracSobolevSeminorm_lt_top.ne, hv.eVarFracSobolevSeminorm_lt_top.ne⟩)
    (eVarFracSobolevSeminorm_add_le hp s hu.aestronglyMeasurable hv.aestronglyMeasurable)

/-- The zero function belongs to `MemVarFracSobolev p Ω s`. -/
theorem memVarFracSobolev_zero
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hpDiag : HasEssentialExponentBounds (fun x ↦ p (x, x)) pMin pMax
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) (s : ℝ) :
    MemVarFracSobolev p Ω s (0 : EuclideanSpace ℝ (Fin n) → ℝ) := by
  refine ⟨memVarLebesgue_zero hpDiag, ?_⟩
  have hsem0 : eVarFracSobolevSeminorm p Ω s 0 = 0 := by
    rw [eVarFracSobolevSeminorm_def]
    have hzero : fracDiffQuotient s (0 : EuclideanSpace ℝ (Fin n) → ℝ) = 0 := by
      ext z; simp
    rw [hzero]
    exact (eVarLuxemburgNorm_eq_zero_iff (hp.varFracSobolevKernelMeasure s)
      aestronglyMeasurable_zero).2 EventuallyEq.rfl
  rw [hsem0]
  exact ENNReal.zero_lt_top

/-- Closure of `MemVarFracSobolev p Ω s` under negation. -/
theorem memVarFracSobolev_neg
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {s : ℝ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemVarFracSobolev p Ω s u) :
    MemVarFracSobolev p Ω s (-u) :=
  ⟨memVarLebesgue_neg hu.memVarLebesgue_diag, by simpa using hu.eVarFracSobolevSeminorm_lt_top⟩

/-- Closure of `MemVarFracSobolev p Ω s` under addition. -/
theorem memVarFracSobolev_add
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hpDiag : HasEssentialExponentBounds (fun x ↦ p (x, x)) pMin pMax
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {s : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemVarFracSobolev p Ω s u) (hv : MemVarFracSobolev p Ω s v) :
    MemVarFracSobolev p Ω s (u + v) :=
  ⟨memVarLebesgue_add hpDiag hu.memVarLebesgue_diag hv.memVarLebesgue_diag,
    (eVarFracSobolevSeminorm_add_le hp s hu.aestronglyMeasurable
      hv.aestronglyMeasurable).trans_lt
      (ENNReal.add_lt_top.2
        ⟨hu.eVarFracSobolevSeminorm_lt_top, hv.eVarFracSobolevSeminorm_lt_top⟩)⟩

/-- Closure of `MemVarFracSobolev p Ω s` under subtraction. -/
theorem memVarFracSobolev_sub
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hpDiag : HasEssentialExponentBounds (fun x ↦ p (x, x)) pMin pMax
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    {s : ℝ} {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemVarFracSobolev p Ω s u) (hv : MemVarFracSobolev p Ω s v) :
    MemVarFracSobolev p Ω s (u - v) := by
  simpa [sub_eq_add_neg] using memVarFracSobolev_add hp hpDiag hu (memVarFracSobolev_neg hv)

/-- Closure of `MemVarFracSobolev p Ω s` under scalar multiplication. -/
theorem memVarFracSobolev_smul
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hpDiag : HasEssentialExponentBounds (fun x ↦ p (x, x)) pMin pMax
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (s c : ℝ) {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemVarFracSobolev p Ω s u) :
    MemVarFracSobolev p Ω s (fun x ↦ c * u x) :=
  ⟨memVarLebesgue_smul hpDiag c hu.memVarLebesgue_diag,
    (eVarFracSobolevSeminorm_smul hp s c u).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu.eVarFracSobolevSeminorm_lt_top)⟩

end SeminormAndSpace

section ModularSeminormComparison

variable {n : ℕ}

/-- **Modular lower bound in terms of the fractional Gagliardo--Luxemburg seminorm**:
`min (ν ^ pMax) (ν ^ pMin) ≤ (varFracSobolevModular p Ω s u).toReal`
where `ν = varFracSobolevSeminorm p Ω s u`. -/
theorem min_rpow_le_toReal_varFracSobolevModular
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    {s : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemVarFracSobolev p Ω s u) :
    min ((varFracSobolevSeminorm p Ω s u) ^ pMax) ((varFracSobolevSeminorm p Ω s u) ^ pMin) ≤
      (varFracSobolevModular p Ω s u).toReal := by
  rw [varFracSobolevSeminorm_def, eVarFracSobolevSeminorm_def, varFracSobolevModular_def,
    ← varLuxemburgNorm_def]
  exact min_rpow_le_toReal_varLebesgueModular
    (hp.varFracSobolevKernelMeasure s) hu.memVarLebesgue_fracDiffQuotient

/-- **Modular upper bound in terms of the fractional Gagliardo--Luxemburg seminorm**:
`(varFracSobolevModular p Ω s u).toReal ≤ max (ν ^ pMax) (ν ^ pMin)`
where `ν = varFracSobolevSeminorm p Ω s u`. -/
theorem toReal_varFracSobolevModular_le_max_rpow
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    {s : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : MemVarFracSobolev p Ω s u) :
    (varFracSobolevModular p Ω s u).toReal ≤
      max ((varFracSobolevSeminorm p Ω s u) ^ pMax) ((varFracSobolevSeminorm p Ω s u) ^ pMin) := by
  rw [varFracSobolevSeminorm_def, eVarFracSobolevSeminorm_def, varFracSobolevModular_def,
    ← varLuxemburgNorm_def]
  exact toReal_varLebesgueModular_le_max_rpow
    (hp.varFracSobolevKernelMeasure s) hu.memVarLebesgue_fracDiffQuotient

/-- **Equivalence of fractional seminorm and modular convergence to zero**:
`varFracSobolevSeminorm p Ω s (fun x ↦ uSeq k x - u x) → 0` iff
`varFracSobolevModular p Ω s (fun x ↦ uSeq k x - u x) → 0`. -/
theorem tendsto_varFracSobolevSeminorm_sub_iff_tendsto_varFracSobolevModular_sub
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    {s : ℝ} {uSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : ∀ k, MemVarFracSobolev p Ω s (fun x ↦ uSeq k x - u x)) :
    Tendsto (fun k ↦ varFracSobolevSeminorm p Ω s (fun x ↦ uSeq k x - u x)) atTop (𝓝 0) ↔
      Tendsto (fun k ↦ varFracSobolevModular p Ω s (fun x ↦ uSeq k x - u x)) atTop (𝓝 0) := by
  have hmem : ∀ k, MemVarLebesgue p
      (fun z ↦ fracDiffQuotient s (fun x ↦ uSeq k x - u x) z -
        (0 : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ) z)
      (varFracSobolevKernelMeasure n Ω s) := fun k ↦ by
    simpa using (hu k).memVarLebesgue_fracDiffQuotient
  simpa [varFracSobolevSeminorm_def, eVarFracSobolevSeminorm_def, varFracSobolevModular_def,
    varLuxemburgNorm_def] using
    tendsto_varLuxemburgNorm_sub_iff_tendsto_varLebesgueModular_sub
      (hp.varFracSobolevKernelMeasure s) hmem

/-- **Continuity of the fractional Gagliardo modular under difference convergence**: if
`u ∈ MemVarFracSobolev p Ω s`, each `uSeq k` is almost-everywhere strongly measurable on `Ω`,
and `varFracSobolevModular p Ω s (fun x ↦ uSeq k x - u x) → 0`, then
`(varFracSobolevModular p Ω s (uSeq k)).toReal → (varFracSobolevModular p Ω s u).toReal`. -/
theorem tendsto_toReal_varFracSobolevModular_of_tendsto_sub
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    {s : ℝ} {uSeq : ℕ → EuclideanSpace ℝ (Fin n) → ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : MemVarFracSobolev p Ω s u)
    (huk : ∀ k, AEStronglyMeasurable (uSeq k)
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))))
    (hdiff : Tendsto (fun k ↦ varFracSobolevModular p Ω s (fun x ↦ uSeq k x - u x))
      atTop (𝓝 0)) :
    Tendsto (fun k ↦ (varFracSobolevModular p Ω s (uSeq k)).toReal) atTop
      (𝓝 (varFracSobolevModular p Ω s u).toReal) := by
  have hpk := hp.varFracSobolevKernelMeasure s
  have hquot_diff : Tendsto
      (fun k ↦ varLebesgueModular p
        (fun z ↦ fracDiffQuotient s (uSeq k) z - fracDiffQuotient s u z)
        (varFracSobolevKernelMeasure n Ω s))
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdiff
      (Eventually.of_forall fun _ ↦ bot_le)
      (Eventually.of_forall fun k ↦ ?_)
    refine varLebesgueModular_mono_ae hpk (Eventually.of_forall fun z ↦ ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (fracDiffQuotient_nonneg s (fun x ↦ uSeq k x - u x) z)]
    exact abs_fracDiffQuotient_sub_le s (uSeq k) u z
  exact tendsto_toReal_varLebesgueModular_of_tendsto_sub hpk hu.memVarLebesgue_fracDiffQuotient
    (fun k ↦ aestronglyMeasurable_fracDiffQuotient_kernelMeasure (huk k)) hquot_diff

/-- **Two-exponent domination for `varFracSobolevModular`**: under essential bounds
`1 ≤ pMin ≤ p(x, y) ≤ pMax` and `AEStronglyMeasurable u (volume.restrict Ω)`,
`varFracSobolevModular p Ω s u` is bounded above by
`varFracSobolevModular (fun _ ↦ pMin) Ω s u + varFracSobolevModular (fun _ ↦ pMax) Ω s u`. -/
theorem varFracSobolevModular_le_add_const
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    {s : ℝ} {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu : AEStronglyMeasurable u (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))) :
    varFracSobolevModular p Ω s u ≤
      varFracSobolevModular (fun _ ↦ pMin) Ω s u +
        varFracSobolevModular (fun _ ↦ pMax) Ω s u :=
  varLebesgueModular_le_add_const (hp.varFracSobolevKernelMeasure s)
    (aestronglyMeasurable_fracDiffQuotient_kernelMeasure hu)

end ModularSeminormComparison

section LogHolderAndDiagonal

variable {n : ℕ}

/-- The oscillation `osc_{B(x, r)}(f) = sup_{y, z ∈ B(x, r)} |f y - f z|` of a scalar function
`f : EuclideanSpace ℝ (Fin n) → ℝ` on the open ball `Metric.ball x r`. -/
noncomputable def ballOscillation (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) : ℝ :=
  sSup ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ |f z.1 - f z.2|) ''
    (Metric.ball x r ×ˢ Metric.ball x r))

/-- Unfolding identity for `PaperLib.MeasureTheory.ballOscillation`. -/
theorem ballOscillation_def (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    ballOscillation f x r =
      sSup ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ |f z.1 - f z.2|) ''
        (Metric.ball x r ×ˢ Metric.ball x r)) := by
  rfl

/-- Nonnegativity of `PaperLib.MeasureTheory.ballOscillation`. -/
theorem ballOscillation_nonneg (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (r : ℝ) :
    0 ≤ ballOscillation f x r := by
  rw [ballOscillation_def]
  rcases le_or_gt r 0 with hr | hr
  · simp [Metric.ball_eq_empty.2 hr]
  · by_cases hbdd : BddAbove
        ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ |f z.1 - f z.2|) ''
          (Metric.ball x r ×ˢ Metric.ball x r))
    · have hmem : (0 : ℝ) ∈
          (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ |f z.1 - f z.2|) ''
            (Metric.ball x r ×ˢ Metric.ball x r) :=
        ⟨(x, x), ⟨Metric.mem_ball_self hr, Metric.mem_ball_self hr⟩, by simp⟩
      exact le_csSup hbdd hmem
    · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Boundedness of pairwise absolute differences on `Metric.ball x r ×ˢ Metric.ball x r` from
order-interval boundedness on `Metric.ball x r`. -/
theorem bddAbove_abs_sub_ball_of_mem_Icc {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} {r a b : ℝ}
    (hf : ∀ y ∈ Metric.ball x r, f y ∈ Set.Icc a b) :
    BddAbove ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ |f z.1 - f z.2|) ''
      (Metric.ball x r ×ˢ Metric.ball x r)) := by
  refine ⟨b - a, ?_⟩
  rintro _ ⟨⟨y₁, y₂⟩, ⟨hy₁, hy₂⟩, rfl⟩
  rw [abs_sub_le_iff]
  constructor <;> linarith [(hf y₁ hy₁).1, (hf y₁ hy₁).2, (hf y₂ hy₂).1, (hf y₂ hy₂).2]

/-- Pointwise oscillation bound `|f y - f z| ≤ ballOscillation f x r` for `y, z ∈ Metric.ball x r`
when pairwise differences on `Metric.ball x r ×ˢ Metric.ball x r` are bounded above. -/
theorem abs_sub_le_ballOscillation {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x y z : EuclideanSpace ℝ (Fin n)} {r : ℝ}
    (hbdd : BddAbove
      ((fun w : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ |f w.1 - f w.2|) ''
        (Metric.ball x r ×ˢ Metric.ball x r)))
    (hy : y ∈ Metric.ball x r) (hz : z ∈ Metric.ball x r) :
    |f y - f z| ≤ ballOscillation f x r :=
  le_csSup hbdd ⟨(y, z), ⟨hy, hz⟩, rfl⟩

/-- One-sided local log-Hölder oscillation condition in the second variable for a bivariate
exponent `p : ℝ^n × ℝ^n → ℝ` on an open set `Ω` with constant `L ≥ 1`:
`r ^ (-osc_{B(x, r)}(p(x, ·))) ≤ L` for every ball `B(x, r) ⊆ Ω` with `0 < r < 1`. -/
def HasLocalLogHolderModulus
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))) (L : ℝ) : Prop :=
  1 ≤ L ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ r : ℝ, 0 < r → r < 1 →
    Metric.ball x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
    r ^ (-ballOscillation (fun y ↦ p (x, y)) x r) ≤ L

/-- Definitional characterization of `PaperLib.MeasureTheory.HasLocalLogHolderModulus`. -/
@[grind =]
theorem hasLocalLogHolderModulus_iff
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {L : ℝ} :
    HasLocalLogHolderModulus p Ω L ↔
      1 ≤ L ∧ ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∀ r : ℝ, 0 < r → r < 1 →
        Metric.ball x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) →
        r ^ (-ballOscillation (fun y ↦ p (x, y)) x r) ≤ L := by
  rfl

private lemma rpow_le_rpow_of_le_one_of_exponent_ge {x y z : ℝ}
    (hx0 : 0 < x) (hx1 : x ≤ 1) (hyz : y ≤ z) :
    x ^ z ≤ x ^ y := by
  have hx_inv : 1 ≤ x⁻¹ := (one_le_inv₀ hx0).2 hx1
  calc x ^ z = x ^ (-(-z)) := by ring_nf
    _ = (x⁻¹) ^ (-z) := by rw [Real.rpow_neg hx0.le, Real.inv_rpow hx0.le]
    _ ≤ (x⁻¹) ^ (-y) := Real.rpow_le_rpow_of_exponent_le hx_inv (neg_le_neg hyz)
    _ = x ^ (-(-y)) := by rw [Real.rpow_neg hx0.le, Real.inv_rpow hx0.le]
    _ = x ^ y := by ring_nf

/-- **Uniform kernel-exponent comparison** under `HasLocalLogHolderModulus p Ω L`: for
`x, y ∈ Ω` with `0 < ‖x - y‖ < r₀ < 1`, `Metric.ball x r₀ ⊆ Ω`, bounded oscillation on
`Metric.ball x r₀`, and `s ∈ [0, 1]`,
`L ^ (-(1 - s)) ≤ ‖x - y‖ ^ ((1 - s) * (p (x, y) - p (x, x))) ≤ L ^ (1 - s)`. -/
theorem rpow_sub_diag_le_of_hasLocalLogHolderModulus
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    (hpL : HasLocalLogHolderModulus p Ω L)
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (_hy : y ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    {r₀ s : ℝ} (hxy_pos : 0 < ‖x - y‖) (hxy_lt : ‖x - y‖ < r₀) (hr₀_lt : r₀ < 1)
    (hball : Metric.ball x r₀ ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : BddAbove
      ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |p (x, z.1) - p (x, z.2)|) '' (Metric.ball x r₀ ×ˢ Metric.ball x r₀)))
    (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    L ^ (-(1 - s)) ≤ ‖x - y‖ ^ ((1 - s) * (p (x, y) - p (x, x))) ∧
      ‖x - y‖ ^ ((1 - s) * (p (x, y) - p (x, x))) ≤ L ^ (1 - s) := by
  have hd_pos : 0 < ‖x - y‖ := hxy_pos
  have hd_le_one : ‖x - y‖ ≤ 1 := hxy_lt.le.trans hr₀_lt.le
  have h1s_nn : 0 ≤ 1 - s := sub_nonneg.2 hs.2
  have hL_pos : 0 < L := zero_lt_one.trans_le hpL.1
  set ω₀ := ballOscillation (fun w ↦ p (x, w)) x r₀
  have hω₀_nn : 0 ≤ ω₀ := ballOscillation_nonneg _ x r₀
  let rSeq : ℕ → ℝ := fun k ↦ ‖x - y‖ + (r₀ - ‖x - y‖) / ((k : ℝ) + 2)
  have hrSeq_gt : ∀ k, ‖x - y‖ < rSeq k := fun k ↦
    lt_add_of_pos_right _ (div_pos (sub_pos.2 hxy_lt) (by positivity))
  have hrSeq_lt : ∀ k, rSeq k < r₀ := fun k ↦ by
    dsimp only [rSeq]
    have hdiv : (r₀ - ‖x - y‖) / ((k : ℝ) + 2) < r₀ - ‖x - y‖ :=
      div_lt_self (sub_pos.2 hxy_lt) (by linarith [Nat.cast_nonneg (α := ℝ) k])
    linarith
  have hrSeq_tend : Tendsto rSeq atTop (𝓝 ‖x - y‖) := by
    have h1 : Tendsto (fun k : ℕ ↦ ‖x - y‖ + (r₀ - ‖x - y‖) * (1 / ((k : ℝ) + 2)))
        atTop (𝓝 (‖x - y‖ + (r₀ - ‖x - y‖) * 0)) := by
      refine tendsto_const_nhds.add (tendsto_const_nhds.mul ?_)
      have hshift :=
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
      refine hshift.congr fun k ↦ ?_
      simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
      ring
    simpa [rSeq, div_eq_mul_inv] using h1
  have hdiv_tend : Tendsto (fun k ↦ rSeq k / ‖x - y‖) atTop (𝓝 1) := by
    simpa [div_self hd_pos.ne'] using hrSeq_tend.div_const ‖x - y‖
  have hratio_lim : Tendsto (fun k ↦ (rSeq k / ‖x - y‖) ^ ((1 - s) * ω₀)) atTop (𝓝 1) := by
    simpa [Function.comp_def, Real.one_rpow] using
      (Real.continuous_rpow_const (mul_nonneg h1s_nn hω₀_nn)).continuousAt.tendsto.comp
        hdiv_tend
  have hball_k : ∀ k, Metric.ball x (rSeq k) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun k ↦
    (Metric.ball_subset_ball (hrSeq_lt k).le).trans hball
  have hbdd_k : ∀ k, BddAbove
      ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |p (x, z.1) - p (x, z.2)|) '' (Metric.ball x (rSeq k) ×ˢ Metric.ball x (rSeq k))) :=
    fun k ↦ hbdd.mono (Set.image_mono (Set.prod_mono (Metric.ball_subset_ball (hrSeq_lt k).le)
      (Metric.ball_subset_ball (hrSeq_lt k).le)))
  have hωk_le_ω₀ : ∀ k, ballOscillation (fun w ↦ p (x, w)) x (rSeq k) ≤ ω₀ := fun k ↦ by
    have hrk_pos : 0 < rSeq k := hd_pos.trans (hrSeq_gt k)
    refine csSup_le ?_ ?_
    · exact ⟨0, ⟨(x, x), ⟨Metric.mem_ball_self hrk_pos, Metric.mem_ball_self hrk_pos⟩, by simp⟩⟩
    · rintro _ ⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, rfl⟩
      exact abs_sub_le_ballOscillation (f := fun w ↦ p (x, w)) hbdd
        (Metric.ball_subset_ball (hrSeq_lt k).le hw₁)
        (Metric.ball_subset_ball (hrSeq_lt k).le hw₂)
  have hdiff_k : ∀ k, |p (x, y) - p (x, x)| ≤
      ballOscillation (fun w ↦ p (x, w)) x (rSeq k) := fun k ↦ by
    have hrk_pos : 0 < rSeq k := hd_pos.trans (hrSeq_gt k)
    have hy_k : y ∈ Metric.ball x (rSeq k) := by
      simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hrSeq_gt k
    exact abs_sub_le_ballOscillation (f := fun w ↦ p (x, w)) (hbdd_k k) hy_k
      (Metric.mem_ball_self hrk_pos)
  have hlogLk : ∀ k,
      (rSeq k) ^ (-ballOscillation (fun w ↦ p (x, w)) x (rSeq k)) ≤ L := fun k ↦
    hpL.2 x hx (rSeq k) (hd_pos.trans (hrSeq_gt k)) ((hrSeq_lt k).trans hr₀_lt) (hball_k k)
  refine ⟨?_, ?_⟩
  · have hlb_seq : ∀ k, L ^ (-(1 - s)) ≤
        (rSeq k / ‖x - y‖) ^ ((1 - s) * ω₀) *
          ‖x - y‖ ^ ((1 - s) * (p (x, y) - p (x, x))) := fun k ↦ by
      have hrk_pos : 0 < rSeq k := hd_pos.trans (hrSeq_gt k)
      set ωk := ballOscillation (fun w ↦ p (x, w)) x (rSeq k)
      have h_1s_le_ωk : (1 - s) * (p (x, y) - p (x, x)) ≤ (1 - s) * ωk :=
        mul_le_mul_of_nonneg_left (abs_le.1 (hdiff_k k)).2 h1s_nn
      have hratio_ge : 1 ≤ rSeq k / ‖x - y‖ := (one_le_div hd_pos).2 (hrSeq_gt k).le
      have hratio_pow : (rSeq k / ‖x - y‖) ^ ((1 - s) * ωk) ≤
          (rSeq k / ‖x - y‖) ^ ((1 - s) * ω₀) :=
        Real.rpow_le_rpow_of_exponent_le hratio_ge
          (mul_le_mul_of_nonneg_left (hωk_le_ω₀ k) h1s_nn)
      have hsplit_lb : (rSeq k) ^ ((1 - s) * ωk) =
          (rSeq k / ‖x - y‖) ^ ((1 - s) * ωk) * ‖x - y‖ ^ ((1 - s) * ωk) := by
        rw [Real.div_rpow hrk_pos.le hd_pos.le,
          div_mul_cancel₀ _ (Real.rpow_pos_of_pos hd_pos _).ne']
      calc L ^ (-(1 - s))
          = (L⁻¹) ^ (1 - s) := by rw [Real.rpow_neg hL_pos.le, Real.inv_rpow hL_pos.le]
        _ ≤ (((rSeq k) ^ (-ωk))⁻¹) ^ (1 - s) :=
            Real.rpow_le_rpow (inv_nonneg.2 hL_pos.le)
              (inv_anti₀ (Real.rpow_pos_of_pos hrk_pos (-ωk)) (hlogLk k)) h1s_nn
        _ = ((rSeq k) ^ ωk) ^ (1 - s) := by rw [← Real.rpow_neg hrk_pos.le, neg_neg]
        _ = (rSeq k) ^ ((1 - s) * ωk) := by rw [← Real.rpow_mul hrk_pos.le, mul_comm ωk]
        _ = (rSeq k / ‖x - y‖) ^ ((1 - s) * ωk) * ‖x - y‖ ^ ((1 - s) * ωk) := hsplit_lb
        _ ≤ (rSeq k / ‖x - y‖) ^ ((1 - s) * ω₀) *
              ‖x - y‖ ^ ((1 - s) * (p (x, y) - p (x, x))) :=
            mul_le_mul hratio_pow
              (rpow_le_rpow_of_le_one_of_exponent_ge hd_pos hd_le_one h_1s_le_ωk)
              (Real.rpow_nonneg hd_pos.le _)
              (Real.rpow_nonneg (zero_le_one.trans hratio_ge) _)
    have hlim_lb : Tendsto
        (fun k ↦ (rSeq k / ‖x - y‖) ^ ((1 - s) * ω₀) *
          ‖x - y‖ ^ ((1 - s) * (p (x, y) - p (x, x))))
        atTop (𝓝 (1 * ‖x - y‖ ^ ((1 - s) * (p (x, y) - p (x, x))))) :=
      hratio_lim.mul tendsto_const_nhds
    have hle := ge_of_tendsto' hlim_lb hlb_seq
    simpa only [one_mul] using hle
  · have hub_seq : ∀ k, ‖x - y‖ ^ ((1 - s) * (p (x, y) - p (x, x))) ≤
        (rSeq k / ‖x - y‖) ^ ((1 - s) * ω₀) * L ^ (1 - s) := fun k ↦ by
      have hrk_pos : 0 < rSeq k := hd_pos.trans (hrSeq_gt k)
      set ωk := ballOscillation (fun w ↦ p (x, w)) x (rSeq k)
      have hneg_ωk_le : -(1 - s) * ωk ≤ (1 - s) * (p (x, y) - p (x, x)) := by
        have := mul_le_mul_of_nonneg_left (abs_le.1 (hdiff_k k)).1 h1s_nn
        linarith
      have hratio_ge : 1 ≤ rSeq k / ‖x - y‖ := (one_le_div hd_pos).2 (hrSeq_gt k).le
      have hratio_pow : (rSeq k / ‖x - y‖) ^ ((1 - s) * ωk) ≤
          (rSeq k / ‖x - y‖) ^ ((1 - s) * ω₀) :=
        Real.rpow_le_rpow_of_exponent_le hratio_ge
          (mul_le_mul_of_nonneg_left (hωk_le_ω₀ k) h1s_nn)
      have hsplit_pow : ‖x - y‖ ^ (-(1 - s) * ωk) =
          (rSeq k / ‖x - y‖) ^ ((1 - s) * ωk) * (rSeq k) ^ (-(1 - s) * ωk) := by
        rw [Real.div_rpow hrk_pos.le hd_pos.le,
          show -(1 - s) * ωk = -((1 - s) * ωk) by ring,
          Real.rpow_neg hd_pos.le, Real.rpow_neg hrk_pos.le]
        field_simp [(Real.rpow_pos_of_pos hd_pos _).ne',
          (Real.rpow_pos_of_pos hrk_pos _).ne']
      calc ‖x - y‖ ^ ((1 - s) * (p (x, y) - p (x, x)))
          ≤ ‖x - y‖ ^ (-(1 - s) * ωk) :=
            rpow_le_rpow_of_le_one_of_exponent_ge hd_pos hd_le_one hneg_ωk_le
        _ = (rSeq k / ‖x - y‖) ^ ((1 - s) * ωk) * (rSeq k) ^ (-(1 - s) * ωk) := hsplit_pow
        _ ≤ (rSeq k / ‖x - y‖) ^ ((1 - s) * ω₀) * L ^ (1 - s) := by
            refine mul_le_mul hratio_pow ?_ (Real.rpow_nonneg hrk_pos.le _)
              (Real.rpow_nonneg (zero_le_one.trans hratio_ge) _)
            calc (rSeq k) ^ (-(1 - s) * ωk)
                = ((rSeq k) ^ (-ωk)) ^ (1 - s) := by
                  rw [← Real.rpow_mul hrk_pos.le, show -ωk * (1 - s) = -(1 - s) * ωk by ring]
              _ ≤ L ^ (1 - s) :=
                  Real.rpow_le_rpow (Real.rpow_pos_of_pos hrk_pos (-ωk)).le (hlogLk k) h1s_nn
    have hlim_ub : Tendsto
        (fun k ↦ (rSeq k / ‖x - y‖) ^ ((1 - s) * ω₀) * L ^ (1 - s))
        atTop (𝓝 (1 * L ^ (1 - s))) :=
      hratio_lim.mul tendsto_const_nhds
    have hle := ge_of_tendsto' hlim_ub hub_seq
    simpa only [one_mul] using hle

private lemma tendsto_ballOscillation_snd_nhdsGT_zero
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    (hpL : HasLocalLogHolderModulus p Ω L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n)))) :
    Tendsto (fun r ↦ ballOscillation (fun y ↦ p (x, y)) x r) (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.1 Ω.isOpen x hx
  set R : ℝ := min δ (1 / 2)
  have hR_pos : 0 < R := lt_min hδ_pos (by norm_num)
  have hR_le_δ : R ≤ δ := min_le_left _ _
  have hR_lt_one : R < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hbound : ∀ᶠ r in 𝓝[>] (0 : ℝ),
      ballOscillation (fun y ↦ p (x, y)) x r ≤ Real.log L / (-Real.log r) := by
    filter_upwards [Ioo_mem_nhdsGT hR_pos] with r ⟨hr0, hrR⟩
    have hr1 : r < 1 := hrR.trans hR_lt_one
    have hball : Metric.ball x r ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) :=
      (Metric.ball_subset_ball (hrR.le.trans hR_le_δ)).trans hδ_sub
    have hpow : r ^ (-ballOscillation (fun y ↦ p (x, y)) x r) ≤ L :=
      hpL.2 x hx r hr0 hr1 hball
    have hlog_pow : Real.log (r ^ (-ballOscillation (fun y ↦ p (x, y)) x r)) ≤ Real.log L :=
      Real.log_le_log (Real.rpow_pos_of_pos hr0 _) hpow
    rw [Real.log_rpow hr0] at hlog_pow
    have hneg_log_pos : 0 < -Real.log r := neg_pos.2 (Real.log_neg hr0 hr1)
    rw [le_div_iff₀ hneg_log_pos]
    linarith
  have hlog_atTop : Tendsto (fun r : ℝ ↦ -Real.log r) (𝓝[>] 0) atTop := by
    have h1 : Tendsto (fun r : ℝ ↦ Real.log r⁻¹) (𝓝[>] 0) atTop :=
      Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
    simpa [Real.log_inv] using h1
  have hzero_ub : Tendsto (fun r : ℝ ↦ Real.log L / (-Real.log r)) (𝓝[>] 0) (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero_ub
    (Eventually.of_forall fun r ↦ ballOscillation_nonneg _ x r) hbound

/-- **Continuity in the second argument on the diagonal** under `HasLocalLogHolderModulus p Ω L`:
for every `x ∈ Ω` around which `y ↦ p (x, y)` has locally bounded oscillation,
`ContinuousAt (fun y ↦ p (x, y)) x`. -/
theorem continuousAt_snd_of_hasLocalLogHolderModulus
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))} {L : ℝ}
    (hpL : HasLocalLogHolderModulus p Ω L)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))))
    (hbdd : ∃ r₀ > 0, BddAbove
      ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |p (x, z.1) - p (x, z.2)|) '' (Metric.ball x r₀ ×ˢ Metric.ball x r₀))) :
    ContinuousAt (fun y ↦ p (x, y)) x := by
  obtain ⟨r₀, hr₀_pos, hbdd₀⟩ := hbdd
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  have htend := tendsto_ballOscillation_snd_nhdsGT_zero hpL hx
  obtain ⟨r, hosc_lt, hr_pos, hr_lt_r₀⟩ :=
    ((Metric.tendsto_nhds.1 htend ε hε).and (Ioo_mem_nhdsGT hr₀_pos)).exists
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (ballOscillation_nonneg _ x r)] at hosc_lt
  have hbdd_r : BddAbove
      ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |p (x, z.1) - p (x, z.2)|) '' (Metric.ball x r ×ˢ Metric.ball x r)) :=
    hbdd₀.mono (Set.image_mono (Set.prod_mono (Metric.ball_subset_ball hr_lt_r₀.le)
      (Metric.ball_subset_ball hr_lt_r₀.le)))
  rw [Metric.eventually_nhds_iff]
  refine ⟨r, hr_pos, fun y hy ↦ ?_⟩
  rw [Real.dist_eq]
  exact (abs_sub_le_ballOscillation hbdd_r hy (Metric.mem_ball_self hr_pos)).trans_lt hosc_lt

private lemma ball_average_tendsto_and_aemeasurable
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax L : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hpL : HasLocalLogHolderModulus p Ω L)
    (hbdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∃ r₀ > 0, BddAbove
      ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |p (x, z.1) - p (x, z.2)|) '' (Metric.ball x r₀ ×ˢ Metric.ball x r₀))) :
    AEMeasurable (fun x ↦ p (x, x)) (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) ∧
      ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
        p (x, x) ∈ Set.Icc pMin pMax := by
  let μΩ := volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))
  let pTrunc : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ :=
    fun z ↦ max pMin (min pMax (p z))
  have hpTrunc_meas : AEMeasurable pTrunc (μΩ.prod μΩ) :=
    aemeasurable_const.sup (aemeasurable_const.inf hp.aemeasurable)
  have hpTrunc_mem : ∀ z, pTrunc z ∈ Set.Icc pMin pMax := fun z ↦
    ⟨le_max_left _ _, max_le hp.lower_le_upper (min_le_left _ _)⟩
  have hpTrunc_eq_ae : pTrunc =ᵐ[μΩ.prod μΩ] p := by
    filter_upwards [hp.ae_mem_Icc] with z ⟨hz1, hz2⟩
    simp [pTrunc, min_eq_right hz2, max_eq_right hz1]
  have hae_slice : ∀ᵐ x ∂μΩ, ∀ᵐ y ∂μΩ, pTrunc (x, y) = p (x, y) :=
    Measure.ae_ae_of_ae_prod hpTrunc_eq_ae
  let rad : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
    if (Ω : Set (EuclideanSpace ℝ (Fin n))) = Set.univ then
      1 / ((k : ℝ) + 2)
    else
      min (Metric.infDist x (Ω : Set (EuclideanSpace ℝ (Fin n)))ᶜ / 2) (1 / ((k : ℝ) + 2))
  have hrad_cont : ∀ k, Continuous (rad k) := fun k ↦ by
    dsimp only [rad]
    split_ifs
    · exact continuous_const
    · exact ((Metric.continuous_infDist_pt _).div_const 2).min continuous_const
  have hrad_pos : ∀ k, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), 0 < rad k x := fun k x hx ↦ by
    dsimp only [rad]
    split_ifs with hΩ
    · positivity
    · have hne : ((Ω : Set (EuclideanSpace ℝ (Fin n)))ᶜ).Nonempty := Set.nonempty_compl.2 hΩ
      have hinf_pos : 0 < Metric.infDist x (Ω : Set (EuclideanSpace ℝ (Fin n)))ᶜ :=
        (Ω.isOpen.isClosed_compl.notMem_iff_infDist_pos hne).1 (Set.notMem_compl_iff.2 hx)
      exact lt_min (half_pos hinf_pos) (by positivity)
  have hrad_le : ∀ k x, rad k x ≤ 1 / ((k : ℝ) + 2) := fun k x ↦ by
    dsimp only [rad]
    split_ifs
    · exact le_rfl
    · exact min_le_right _ _
  have hrad_ball_sub : ∀ k, ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
      Metric.ball x (rad k x) ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := fun k x hx y hy ↦ by
    dsimp only [rad] at hy
    split_ifs at hy with hΩ
    · rw [hΩ]; trivial
    · by_contra hy_not
      have hle_dist : Metric.infDist x (Ω : Set (EuclideanSpace ℝ (Fin n)))ᶜ ≤ dist x y :=
        Metric.infDist_le_dist_of_mem (Set.mem_compl hy_not)
      have hlt_half : dist x y < Metric.infDist x (Ω : Set (EuclideanSpace ℝ (Fin n)))ᶜ / 2 := by
        rw [dist_comm]
        exact (Metric.mem_ball.1 hy).trans_le (min_le_left _ _)
      have hne : ((Ω : Set (EuclideanSpace ℝ (Fin n)))ᶜ).Nonempty := Set.nonempty_compl.2 hΩ
      have hinf_pos : 0 < Metric.infDist x (Ω : Set (EuclideanSpace ℝ (Fin n)))ᶜ :=
        (Ω.isOpen.isClosed_compl.notMem_iff_infDist_pos hne).1 (Set.notMem_compl_iff.2 hx)
      linarith
  let avg : ℕ → EuclideanSpace ℝ (Fin n) → ℝ := fun k x ↦
    (volume.real (Metric.ball x (rad k x)))⁻¹ * ∫ y in Metric.ball x (rad k x), pTrunc (x, y)
  have havg_meas : ∀ k, AEMeasurable (avg k) μΩ := fun k ↦ by
    let Sk : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
      {z | dist z.2 z.1 < rad k z.1}
    have hSk : MeasurableSet Sk :=
      (isOpen_lt (continuous_snd.dist continuous_fst)
        ((hrad_cont k).comp continuous_fst)).measurableSet
    have hnum_meas : AEStronglyMeasurable
        (fun x ↦ ∫ y, Sk.indicator pTrunc (x, y) ∂μΩ) μΩ :=
      (hpTrunc_meas.aestronglyMeasurable.indicator hSk).integral_prod_right'
    have hden_meas : AEStronglyMeasurable
        (fun x ↦ ∫ y, Sk.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂μΩ) μΩ :=
      ((stronglyMeasurable_const (b := (1 : ℝ))).indicator
        hSk).aestronglyMeasurable.integral_prod_right'
    have hnum_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (∫ y, Sk.indicator pTrunc (x, y) ∂μΩ) =
          ∫ y in Metric.ball x (rad k x), pTrunc (x, y) := fun x hx ↦ by
      have hind : (fun y ↦ Sk.indicator pTrunc (x, y)) =
          (Metric.ball x (rad k x)).indicator (fun y ↦ pTrunc (x, y)) := by
        ext y
        simp [Sk, Set.indicator, Metric.mem_ball]
      rw [hind, integral_indicator measurableSet_ball,
        Measure.restrict_restrict_of_subset (hrad_ball_sub k x hx)]
    have hden_eq : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))),
        (∫ y, Sk.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂μΩ) =
          volume.real (Metric.ball x (rad k x)) := fun x hx ↦ by
      have hind : (fun y ↦ Sk.indicator (fun _ ↦ (1 : ℝ)) (x, y)) =
          (Metric.ball x (rad k x)).indicator (fun _ ↦ (1 : ℝ)) := by
        ext y
        simp [Sk, Set.indicator, Metric.mem_ball]
      rw [hind, integral_indicator measurableSet_ball,
        Measure.restrict_restrict_of_subset (hrad_ball_sub k x hx),
        integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ]
      rfl
    have hquot_meas : AEMeasurable
        (fun x ↦ (∫ y, Sk.indicator (fun _ ↦ (1 : ℝ)) (x, y) ∂μΩ)⁻¹ *
          ∫ y, Sk.indicator pTrunc (x, y) ∂μΩ) μΩ :=
      hden_meas.aemeasurable.inv.mul hnum_meas.aemeasurable
    refine hquot_meas.congr ?_
    filter_upwards [ae_restrict_mem Ω.isOpen.measurableSet] with x hx
    simp [avg, hnum_eq x hx, hden_eq x hx]
  let p₀ := hp.aemeasurable.mk p
  have hp₀_meas : Measurable p₀ := hp.aemeasurable.measurable_mk
  have hae_slice_meas : ∀ᵐ x ∂μΩ, ∀ᵐ y ∂μΩ, p (x, y) = p₀ (x, y) :=
    Measure.ae_ae_of_ae_prod hp.aemeasurable.ae_eq_mk
  have hae_good : ∀ᵐ x ∂μΩ,
      x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))) ∧
        (∀ᵐ y ∂μΩ, pTrunc (x, y) = p (x, y)) ∧
        (∀ᵐ y ∂μΩ, p (x, y) = p₀ (x, y)) :=
    (ae_restrict_mem Ω.isOpen.measurableSet).and (hae_slice.and hae_slice_meas)
  have hae_conv_and_mem : ∀ᵐ x ∂μΩ,
      Tendsto (fun k ↦ avg k x) atTop (𝓝 (p (x, x))) ∧
        p (x, x) ∈ Set.Icc pMin pMax := by
    filter_upwards [hae_good] with x ⟨hx, hslice_eq, hslice_p₀⟩
    have hslice_p₀' : (fun y ↦ p₀ (x, y)) =ᵐ[μΩ] (fun y ↦ p (x, y)) :=
      Filter.EventuallyEq.symm hslice_p₀
    have hp_slice_meas : AEStronglyMeasurable (fun y ↦ p (x, y)) μΩ :=
      ((hp₀_meas.comp measurable_prodMk_left).aemeasurable.congr hslice_p₀').aestronglyMeasurable
    have hpTrunc_slice_meas : AEStronglyMeasurable (fun y ↦ pTrunc (x, y)) μΩ :=
      (aemeasurable_const.sup
        (aemeasurable_const.inf hp_slice_meas.aemeasurable)).aestronglyMeasurable
    have hint_pTrunc : ∀ k,
        IntegrableOn (fun y ↦ pTrunc (x, y)) (Metric.ball x (rad k x)) volume := fun k ↦ by
      refine Integrable.mono' (g := fun _ ↦ max |pMin| |pMax|)
        (integrableOn_const measure_ball_lt_top.ne)
        (hpTrunc_slice_meas.mono_measure
          (Measure.restrict_mono (hrad_ball_sub k x hx) le_rfl))
        (Eventually.of_forall fun y ↦ ?_)
      rw [Real.norm_eq_abs, abs_le]
      obtain ⟨h1, h2⟩ := hpTrunc_mem (x, y)
      refine ⟨?_, ?_⟩
      · have : -max |pMin| |pMax| ≤ -|pMin| := neg_le_neg (le_max_left _ _)
        linarith [neg_abs_le pMin]
      · exact h2.trans ((le_abs_self pMax).trans (le_max_right _ _))
    have havg_mem : ∀ k, avg k x ∈ Set.Icc pMin pMax := fun k ↦ by
      set Bk := Metric.ball x (rad k x)
      have hBk_pos : 0 < volume.real Bk :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume x (hrad_pos k x hx)).ne'
          measure_ball_lt_top.ne
      have hint_cMin : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ pMin) Bk volume :=
        integrableOn_const measure_ball_lt_top.ne
      have hint_cMax : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ pMax) Bk volume :=
        integrableOn_const measure_ball_lt_top.ne
      have hlb_int : pMin * volume.real Bk ≤ ∫ y in Bk, pTrunc (x, y) := by
        have h := setIntegral_mono_on hint_cMin (hint_pTrunc k) measurableSet_ball
          fun y _ ↦ (hpTrunc_mem (x, y)).1
        simpa [integral_const, smul_eq_mul, mul_comm] using h
      have hub_int : ∫ y in Bk, pTrunc (x, y) ≤ pMax * volume.real Bk := by
        have h := setIntegral_mono_on (hint_pTrunc k) hint_cMax measurableSet_ball
          fun y _ ↦ (hpTrunc_mem (x, y)).2
        simpa [integral_const, smul_eq_mul, mul_comm] using h
      refine ⟨?_, ?_⟩
      · dsimp only [avg]
        rw [le_inv_mul_iff₀ hBk_pos]
        linarith
      · dsimp only [avg]
        rw [inv_mul_le_iff₀ hBk_pos]
        linarith
    obtain ⟨r₀, hr₀_pos, hbdd₀⟩ := hbdd x hx
    have hrad_tend : Tendsto (fun k ↦ rad k x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
        have hshift :=
          (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
        refine hshift.congr fun k ↦ ?_
        simp only [Function.comp_def, Nat.cast_add, Nat.cast_one]
        ring
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
        (Eventually.of_forall fun k ↦ (hrad_pos k x hx).le)
        (Eventually.of_forall fun k ↦ hrad_le k x)
    have hrad_nhdsGT : Tendsto (fun k ↦ rad k x) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hrad_tend
        (Eventually.of_forall fun k ↦ hrad_pos k x hx)
    have hosc_tend : Tendsto
        (fun k ↦ ballOscillation (fun y ↦ p (x, y)) x (rad k x)) atTop (𝓝 0) :=
      (tendsto_ballOscillation_snd_nhdsGT_zero hpL hx).comp hrad_nhdsGT
    have hev_le_r₀ : ∀ᶠ k in atTop, rad k x ≤ r₀ :=
      hrad_tend.eventually (ge_mem_nhds hr₀_pos)
    have htend_avg : Tendsto (fun k ↦ avg k x) atTop (𝓝 (p (x, x))) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨K₁, hK₁⟩ := Metric.tendsto_atTop.1 hosc_tend ε hε
      obtain ⟨K₂, hK₂⟩ := eventually_atTop.1 hev_le_r₀
      refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
      have hosc_lt : ballOscillation (fun y ↦ p (x, y)) x (rad k x) < ε := by
        have h := hK₁ k (le_of_max_le_left hk)
        rwa [Real.dist_eq, sub_zero, abs_of_nonneg (ballOscillation_nonneg _ x _)] at h
      have hr_le : rad k x ≤ r₀ := hK₂ k (le_of_max_le_right hk)
      set Bk := Metric.ball x (rad k x)
      have hBk_sub : Bk ⊆ (Ω : Set (EuclideanSpace ℝ (Fin n))) := hrad_ball_sub k x hx
      have hBk_pos : 0 < volume.real Bk :=
        ENNReal.toReal_pos (Metric.measure_ball_pos volume x (hrad_pos k x hx)).ne'
          measure_ball_lt_top.ne
      have hbdd_k : BddAbove
          ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            |p (x, z.1) - p (x, z.2)|) '' (Bk ×ˢ Bk)) :=
        hbdd₀.mono (Set.image_mono (Set.prod_mono (Metric.ball_subset_ball hr_le)
          (Metric.ball_subset_ball hr_le)))
      have hae_Bk : ∀ᵐ y ∂(volume.restrict Bk),
          pTrunc (x, y) - p (x, x) = p (x, y) - p (x, x) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hBk_sub hslice_eq] with y hy
        rw [hy]
      have hdiff_eq : avg k x - p (x, x) =
          (volume.real Bk)⁻¹ * ∫ y in Bk, (pTrunc (x, y) - p (x, x)) := by
        have hint_c : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin n) ↦ p (x, x)) Bk volume :=
          integrableOn_const measure_ball_lt_top.ne
        rw [integral_sub (hint_pTrunc k) hint_c, integral_const, smul_eq_mul, mul_sub]
        dsimp only [avg]
        have hcancel :
            (volume.real Bk)⁻¹ * ((volume.restrict Bk).real univ * p (x, x)) = p (x, x) := by
          rw [Measure.real, Measure.real, Measure.restrict_apply_univ, ← mul_assoc,
            inv_mul_cancel₀ (show (volume Bk).toReal ≠ 0 from hBk_pos.ne'), one_mul]
        rw [hcancel]
      have hint_diff_integrable : IntegrableOn (fun y ↦ |p (x, y) - p (x, x)|) Bk volume := by
        refine Integrable.mono'
          (g := fun _ ↦ ballOscillation (fun y ↦ p (x, y)) x (rad k x))
          (integrableOn_const measure_ball_lt_top.ne)
          ((hp_slice_meas.sub aestronglyMeasurable_const).norm.mono_measure
            (Measure.restrict_mono hBk_sub le_rfl)) ?_
        filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
        rw [Real.norm_eq_abs, abs_abs]
        exact abs_sub_le_ballOscillation (f := fun w ↦ p (x, w)) hbdd_k hy
          (Metric.mem_ball_self (hrad_pos k x hx))
      have hint_le : ∫ y in Bk, |p (x, y) - p (x, x)| ≤
          ballOscillation (fun y ↦ p (x, y)) x (rad k x) * volume.real Bk := by
        have hint_osc : IntegrableOn
            (fun _ : EuclideanSpace ℝ (Fin n) ↦ ballOscillation (fun y ↦ p (x, y)) x (rad k x))
            Bk volume :=
          integrableOn_const measure_ball_lt_top.ne
        have h := setIntegral_mono_on hint_diff_integrable hint_osc measurableSet_ball
          fun y hy ↦ abs_sub_le_ballOscillation (f := fun w ↦ p (x, w)) hbdd_k hy
            (Metric.mem_ball_self (hrad_pos k x hx))
        simpa [integral_const, smul_eq_mul, mul_comm] using h
      have hdist_le : dist (avg k x) (p (x, x)) ≤
          ballOscillation (fun y ↦ p (x, y)) x (rad k x) := by
        rw [Real.dist_eq, hdiff_eq, abs_mul,
          abs_of_nonneg (inv_nonneg.2 measureReal_nonneg),
          integral_congr_ae hae_Bk]
        calc (volume.real Bk)⁻¹ * |∫ y in Bk, (p (x, y) - p (x, x))|
            ≤ (volume.real Bk)⁻¹ * ∫ y in Bk, |p (x, y) - p (x, x)| :=
              mul_le_mul_of_nonneg_left (abs_integral_le_integral_abs)
                (inv_nonneg.2 measureReal_nonneg)
          _ ≤ (volume.real Bk)⁻¹ *
                (ballOscillation (fun y ↦ p (x, y)) x (rad k x) * volume.real Bk) :=
              mul_le_mul_of_nonneg_left hint_le (inv_nonneg.2 measureReal_nonneg)
          _ = ballOscillation (fun y ↦ p (x, y)) x (rad k x) := by
              rw [mul_comm (ballOscillation _ _ _), ← mul_assoc,
                inv_mul_cancel₀ hBk_pos.ne', one_mul]
      exact hdist_le.trans_lt hosc_lt
    exact ⟨htend_avg, isClosed_Icc.mem_of_tendsto htend_avg (Eventually.of_forall havg_mem)⟩
  exact ⟨aemeasurable_of_tendsto_metrizable_ae' havg_meas (hae_conv_and_mem.mono fun _ h ↦ h.1),
    hae_conv_and_mem.mono fun _ h ↦ h.2⟩

/-- **Almost-everywhere measurability of the diagonal exponent trace**: if `p` satisfies
essential exponent bounds on `Ω × Ω` and `HasLocalLogHolderModulus p Ω L` with locally bounded
oscillation on balls, then `x ↦ p (x, x)` is `(volume.restrict Ω)`-almost everywhere
measurable. -/
theorem aemeasurable_diag_of_hasLocalLogHolderModulus
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax L : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hpL : HasLocalLogHolderModulus p Ω L)
    (hbdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∃ r₀ > 0, BddAbove
      ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |p (x, z.1) - p (x, z.2)|) '' (Metric.ball x r₀ ×ˢ Metric.ball x r₀))) :
    AEMeasurable (fun x ↦ p (x, x))
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) :=
  (ball_average_tendsto_and_aemeasurable hp hpL hbdd).1

/-- **Almost-everywhere `[pMin, pMax]` bounds for the diagonal exponent trace**: if `p`
satisfies essential exponent bounds `1 ≤ pMin ≤ p(x, y) ≤ pMax` almost everywhere on `Ω × Ω`
and `HasLocalLogHolderModulus p Ω L` with locally bounded oscillation on balls, then
`p (x, x) ∈ Set.Icc pMin pMax` for `(volume.restrict Ω)`-almost every `x`. -/
theorem ae_diag_mem_Icc_of_hasLocalLogHolderModulus
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax L : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hpL : HasLocalLogHolderModulus p Ω L)
    (hbdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∃ r₀ > 0, BddAbove
      ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |p (x, z.1) - p (x, z.2)|) '' (Metric.ball x r₀ ×ˢ Metric.ball x r₀))) :
    ∀ᵐ x ∂(volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))),
      p (x, x) ∈ Set.Icc pMin pMax :=
  (ball_average_tendsto_and_aemeasurable hp hpL hbdd).2

/-- **Essential exponent bounds for the diagonal exponent trace** under
`HasLocalLogHolderModulus p Ω L`: `HasEssentialExponentBounds (fun x ↦ p (x, x)) pMin pMax
(volume.restrict Ω)`. -/
theorem hasEssentialExponentBounds_diag_of_hasLocalLogHolderModulus
    {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → ℝ} {pMin pMax L : ℝ}
    {Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n))}
    (hp : HasEssentialExponentBounds p pMin pMax
      ((volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))).prod
        (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n))))))
    (hpL : HasLocalLogHolderModulus p Ω L)
    (hbdd : ∀ x ∈ (Ω : Set (EuclideanSpace ℝ (Fin n))), ∃ r₀ > 0, BddAbove
      ((fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |p (x, z.1) - p (x, z.2)|) '' (Metric.ball x r₀ ×ˢ Metric.ball x r₀))) :
    HasEssentialExponentBounds (fun x ↦ p (x, x)) pMin pMax
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin n)))) := by
  exact hasEssentialExponentBounds_iff.2
    ⟨aemeasurable_diag_of_hasLocalLogHolderModulus hp hpL hbdd,
      hp.one_le_lower, hp.lower_le_upper,
      ae_diag_mem_Icc_of_hasLocalLogHolderModulus hp hpL hbdd⟩

end LogHolderAndDiagonal

end PaperLib.MeasureTheory
