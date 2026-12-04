/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.InformationTheory.KullbackLeibler.DivergenceBounds
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.EReal.Operations
public import Mathlib.Data.ZMod.Defs
public import Mathlib.MeasureTheory.MeasurableSpace.Instances
public import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Kernel.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Basic

import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Binary Memoryless Symmetric Kernels, Bhattacharyya Parameter, and Polar Minus Transform

Binary-input memoryless symmetric (BMS) channels on an arbitrary measurable output space `Y`
formalized as Markov kernels `Kernel (ZMod 2) Y`, together with their Bhattacharyya parameter
`PaperLib.InformationTheory.bmsKernelZ` defined via Hellinger affinity, the polar minus transform
`PaperLib.InformationTheory.polarMinusKernel`, Arıkan's Proposition 5 Bhattacharyya inequality,
extended-real log-likelihood ratios, and the box-plus pushforward law.

All results are proved under standard Lean axioms.

## Main definitions

* `PaperLib.InformationTheory.IsBMSKernel`: predicate asserting that a binary-input kernel admits a
  measurable involution intertwining `W 0` and `W 1`.
* `PaperLib.InformationTheory.BMSKernel`: bundled BMS Markov kernel on `ZMod 2` into `Y`.
* `PaperLib.InformationTheory.bmsKernelZ`: Bhattacharyya parameter of a binary-input kernel.
* `PaperLib.InformationTheory.polarMinusKernel`, `PaperLib.InformationTheory.polarMinusBMSKernel`:
  polar minus channel transform on raw and bundled BMS kernels.
* `PaperLib.InformationTheory.erealRatioLog`, `PaperLib.InformationTheory.kernelLLR`,
  `PaperLib.InformationTheory.negHalfExpLLR`, `PaperLib.InformationTheory.projLLRExt`:
  extended-real log-ratio, kernel log-likelihood ratio, Markov exponential, and box-plus update.

## Main results

* `PaperLib.InformationTheory.bmsKernelZ_nonneg`, `PaperLib.InformationTheory.bmsKernelZ_le_one`,
  `PaperLib.InformationTheory.bmsKernelZ_eq_integral_of_ac`,
  `PaperLib.InformationTheory.bmsKernelZ_fintype_eq_sum`: bounds and integral/sum formulas for the
  Bhattacharyya parameter.
* `PaperLib.InformationTheory.IsBMSKernel.polarMinusKernel`,
  `PaperLib.InformationTheory.bmsKernelZ_polarMinusKernel_le`: symmetry preservation and Arıkan's
  Proposition 5 inequality `bmsKernelZ (polarMinusKernel W) ≤ 1 - (1 - bmsKernelZ W) ^ 2`.
* `PaperLib.InformationTheory.lintegral_negHalfExpLLR_kernelLLR`,
  `PaperLib.InformationTheory.IsBMSKernel.map_one_kernelLLR`,
  `PaperLib.InformationTheory.map_polarMinusKernel_zero_kernelLLR`: Bhattacharyya LLR integral,
  symmetric LLR sign-flip law, and polar minus LLR box-plus pushforward law.
* `PaperLib.InformationTheory.exists_bmsKernel_bool`,
  `PaperLib.InformationTheory.exists_not_isBMSKernel_bool`: non-degenerate symmetric and asymmetric
  Markov kernel witnesses on `Bool`.

## References

* E. Arıkan, "Channel Polarization: A Method for Constructing Capacity-Achieving Codes for
  Symmetric Binary-Input Memoryless Channels", *IEEE Trans. Inform. Theory* 55 (2009), no. 7,
  3051–3073, `doi:10.1109/tit.2009.2021379`.
* E. Şaşoğlu, E. Telatar, and E. Arıkan, "Polarization for arbitrary discrete memoryless channels",
  *IEEE Information Theory Workshop (ITW)* (2009), `doi:10.1109/itw.2009.5351487`.
* R. G. Gallager, *Information Theory and Reliable Communication*, John Wiley & Sons, New York
  (1968), ISBN 978-0-471-29048-3.

## Tags

binary memoryless symmetric channel, Bhattacharyya parameter, polar coding, log-likelihood ratio
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace PaperLib.InformationTheory

open _root_.InformationTheory

/-! ### BMS kernels and Bhattacharyya parameter -/

/-- A binary-input kernel `W` is BMS if a measurable involution pushes `W 0` forward to `W 1`. -/
def IsBMSKernel {Y : Type*} [MeasurableSpace Y] (W : Kernel (ZMod 2) Y) : Prop :=
  ∃ eqv : Y ≃ᵐ Y, Function.Involutive eqv ∧ (W 0).map eqv = W 1

/-- Definitional equality unfolding `IsBMSKernel`. -/
theorem IsBMSKernel_def {Y : Type*} [MeasurableSpace Y] (W : Kernel (ZMod 2) Y) :
    IsBMSKernel W = ∃ eqv : Y ≃ᵐ Y, Function.Involutive eqv ∧ (W 0).map eqv = W 1 := by rfl

/-- Characterization of `IsBMSKernel` in terms of a measurable involution. -/
theorem IsBMSKernel_iff {Y : Type*} [MeasurableSpace Y] (W : Kernel (ZMod 2) Y) :
    IsBMSKernel W ↔ ∃ eqv : Y ≃ᵐ Y, Function.Involutive eqv ∧ (W 0).map eqv = W 1 := by rfl

/-- Bundled binary memoryless symmetric Markov kernel on `ZMod 2` into `Y`. -/
@[ext]
structure BMSKernel (Y : Type*) [MeasurableSpace Y] where
  /-- Underlying Markov kernel. -/
  toKernel : Kernel (ZMod 2) Y
  /-- Proof that `toKernel` is a Markov kernel. -/
  isMarkovKernel : IsMarkovKernel toKernel
  /-- Measurable involution witnessing channel symmetry. -/
  symmEquiv : Y ≃ᵐ Y
  /-- `symmEquiv` is an involution. -/
  involutive_symmEquiv : Function.Involutive symmEquiv
  /-- Pushing `toKernel 0` forward by `symmEquiv` gives `toKernel 1`. -/
  map_zero_symmEquiv : (toKernel 0).map symmEquiv = toKernel 1

section BMSDefs

variable {Y : Type*} [MeasurableSpace Y]

/-- Coercion from a bundled `BMSKernel` to its underlying kernel function. -/
instance instCoeFunBMSKernel : CoeFun (BMSKernel Y) (fun _ ↦ ZMod 2 → Measure Y) where
  coe W := W.toKernel

/-- Underlying kernel of a `BMSKernel` is a Markov kernel. -/
instance instIsMarkovKernelBMSKernel (W : BMSKernel Y) : IsMarkovKernel W.toKernel :=
  W.isMarkovKernel

/-- Every `BMSKernel` satisfies `IsBMSKernel`. -/
theorem BMSKernel.isBMSKernel (W : BMSKernel Y) : IsBMSKernel W.toKernel :=
  ⟨W.symmEquiv, W.involutive_symmEquiv, W.map_zero_symmEquiv⟩

/-- Pushing `W.toKernel 1` forward by `W.symmEquiv` recovers `W.toKernel 0`. -/
theorem BMSKernel.map_one_symmEquiv (W : BMSKernel Y) :
    (W.toKernel 1).map W.symmEquiv = W.toKernel 0 := by
  rw [← W.map_zero_symmEquiv, Measure.map_map W.symmEquiv.measurable W.symmEquiv.measurable,
    W.involutive_symmEquiv.comp_self, Measure.map_id]

/-- Pushing `W.toKernel x` forward by `W.symmEquiv` yields `W.toKernel (x + 1)`. -/
theorem BMSKernel.map_add_one (W : BMSKernel Y) (x : ZMod 2) :
    (W.toKernel x).map W.symmEquiv = W.toKernel (x + 1) := by
  fin_cases x; exacts [W.map_zero_symmEquiv, W.map_one_symmEquiv]

/-- The Bhattacharyya parameter `bmsKernelZ W` of a binary-input kernel `W`. -/
noncomputable def bmsKernelZ (W : Kernel (ZMod 2) Y) : ℝ := hellingerAffinity (W 0) (W 1)

/-- Definitional equality unfolding `bmsKernelZ` to `hellingerAffinity`. -/
theorem bmsKernelZ_def (W : Kernel (ZMod 2) Y) :
    bmsKernelZ W = hellingerAffinity (W 0) (W 1) := by rfl

/-- The Bhattacharyya parameter of any binary-input kernel is nonnegative. -/
theorem bmsKernelZ_nonneg (W : Kernel (ZMod 2) Y) : 0 ≤ bmsKernelZ W :=
  hellingerAffinity_nonneg (W 0) (W 1)

/-- The Bhattacharyya parameter of any binary-input Markov kernel is at most `1`. -/
theorem bmsKernelZ_le_one (W : Kernel (ZMod 2) Y) [IsMarkovKernel W] : bmsKernelZ W ≤ 1 :=
  hellingerAffinity_le_one (W 0) (W 1)

/-- Dominating-measure representation of `bmsKernelZ W` for any finite kernel `W`. -/
theorem bmsKernelZ_eq_integral_of_ac (W : Kernel (ZMod 2) Y) [IsFiniteKernel W] {ξ : Measure Y}
    [SigmaFinite ξ] (h0 : W 0 ≪ ξ) (h1 : W 1 ≪ ξ) :
    bmsKernelZ W = ∫ y, √(((W 0).rnDeriv ξ y).toReal * ((W 1).rnDeriv ξ y).toReal) ∂ξ :=
  hellingerAffinity_eq_integral_of_ac h0 h1

private lemma ac_count_of_countable {α : Type*} [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) : μ ≪ Measure.count := fun s hs ↦ by
  obtain rfl | ⟨y, hy⟩ := Set.eq_empty_or_nonempty s; · simp
  exact absurd ((Measure.count_singleton y).symm.le.trans
    (measure_mono (Set.singleton_subset_iff.mpr hy))) (not_le.mpr (hs ▸ one_pos))

private lemma rnDeriv_count_apply {α : Type*} [MeasurableSpace α] [Countable α]
    [MeasurableSingletonClass α] (μ : Measure α) (y : α) :
    μ.rnDeriv Measure.count y = μ {y} := by
  have h := Measure.setLIntegral_rnDeriv' (ac_count_of_countable μ) (measurableSet_singleton y)
  rwa [Measure.restrict_singleton, lintegral_smul_measure,
    lintegral_dirac' _ (Measure.measurable_rnDeriv _ _), Measure.count_singleton, one_smul] at h

/-- Closed-form sum for `bmsKernelZ` of a discrete `PMF`-valued channel on a finite space. -/
theorem bmsKernelZ_fintype_eq_sum [Fintype Y] [MeasurableSingletonClass Y]
    (Wd : ZMod 2 → PMF Y) :
    bmsKernelZ (Kernel.ofFunOfCountable fun x ↦ (Wd x).toMeasure) =
      ∑ y : Y, √((Wd 0 y).toReal * (Wd 1 y).toReal) := by
  let W : Kernel (ZMod 2) Y := Kernel.ofFunOfCountable fun x ↦ (Wd x).toMeasure
  have : IsMarkovKernel W := ⟨fun x ↦ inferInstanceAs (IsProbabilityMeasure (Wd x).toMeasure)⟩
  rw [bmsKernelZ_eq_integral_of_ac W (ac_count_of_countable _) (ac_count_of_countable _),
    integral_count]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [rnDeriv_count_apply (W 0) y, rnDeriv_count_apply (W 1) y]
  change √(((Wd 0).toMeasure {y}).toReal * ((Wd 1).toMeasure {y}).toReal) = _
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton y)]

end BMSDefs

/-! ### Polar minus kernel and Arıkan's Bhattacharyya inequality -/

section PolarMinus

variable {Y : Type*} [MeasurableSpace Y]

/-- The polar minus transform `polarMinusKernel W` of a binary-input kernel `W`. -/
noncomputable def polarMinusKernel (W : Kernel (ZMod 2) Y) : Kernel (ZMod 2) (Y × Y) :=
  Kernel.ofFunOfCountable fun s ↦ ((2 : ℝ≥0∞)⁻¹) • ((W 0).prod (W s) + (W 1).prod (W (1 + s)))

/-- Definitional equality unfolding `polarMinusKernel`. -/
theorem polarMinusKernel_def (W : Kernel (ZMod 2) Y) :
    polarMinusKernel W = Kernel.ofFunOfCountable
      fun s ↦ ((2 : ℝ≥0∞)⁻¹) • ((W 0).prod (W s) + (W 1).prod (W (1 + s))) := by rfl

/-- Evaluation of `polarMinusKernel W` at input `s : ZMod 2`. -/
theorem polarMinusKernel_apply (W : Kernel (ZMod 2) Y) (s : ZMod 2) :
    polarMinusKernel W s = ((2 : ℝ≥0∞)⁻¹) • ((W 0).prod (W s) + (W 1).prod (W (1 + s))) := by rfl

/-- Evaluation of `polarMinusKernel W` at input `0`. -/
@[simp] theorem polarMinusKernel_zero (W : Kernel (ZMod 2) Y) :
    polarMinusKernel W 0 = ((2 : ℝ≥0∞)⁻¹) • ((W 0).prod (W 0) + (W 1).prod (W 1)) := by
  simp [polarMinusKernel_apply]

/-- Evaluation of `polarMinusKernel W` at input `1`. -/
@[simp] theorem polarMinusKernel_one (W : Kernel (ZMod 2) Y) :
    polarMinusKernel W 1 = ((2 : ℝ≥0∞)⁻¹) • ((W 0).prod (W 1) + (W 1).prod (W 0)) := by
  simp [polarMinusKernel_apply, show (1 : ZMod 2) + 1 = 0 by decide]

/-- `polarMinusKernel W` is a Markov kernel whenever `W` is a Markov kernel. -/
instance instIsMarkovKernelPolarMinusKernel (W : Kernel (ZMod 2) Y) [IsMarkovKernel W] :
    IsMarkovKernel (polarMinusKernel W) := ⟨fun s ↦ ⟨by
  rw [polarMinusKernel_apply, smul_apply, add_apply, ← Set.univ_prod_univ, Measure.prod_prod,
    Measure.prod_prod, measure_univ, measure_univ, measure_univ, measure_univ, smul_eq_mul,
    mul_one, one_add_one_eq_two, ENNReal.inv_mul_cancel] <;> simp⟩⟩

private lemma map_polarMinus_zero_involution (W : Kernel (ZMod 2) Y) {eqv : Y ≃ᵐ Y}
    (heqv : Function.Involutive eqv) (hmap : (W 0).map eqv = W 1) :
    (polarMinusKernel W 0).map ((MeasurableEquiv.refl Y).prodCongr eqv) = polarMinusKernel W 1 := by
  let eqv₂ : (Y × Y) ≃ᵐ (Y × Y) := (MeasurableEquiv.refl Y).prodCongr eqv
  have hmap1 : (W 1).map eqv = W 0 := by
    rw [← hmap, Measure.map_map eqv.measurable eqv.measurable, heqv.comp_self, Measure.map_id]
  rw [polarMinusKernel_zero, polarMinusKernel_one, Measure.map_smul _ eqv₂.measurable.aemeasurable,
    Measure.map_add _ _ eqv₂.measurable]
  by_cases hs0 : SFinite (W 0)
  · have : SFinite (W 1) := hmap ▸ inferInstance
    change ((2 : ℝ≥0∞)⁻¹) • (((W 0).prod (W 0)).map (Prod.map id eqv) +
        ((W 1).prod (W 1)).map (Prod.map id eqv)) = _
    rw [← Measure.map_prod_map _ _ measurable_id eqv.measurable,
      ← Measure.map_prod_map _ _ measurable_id eqv.measurable, Measure.map_id, Measure.map_id,
      hmap, hmap1]
  · have hs1 : ¬ SFinite (W 1) := fun _ ↦ hs0 (hmap1 ▸ inferInstance)
    simp [Measure.prod_eq_zero_of_not_sfinite hs0, Measure.prod_eq_zero_of_not_sfinite hs1]

/-- The polar minus transform preserves `IsBMSKernel`. -/
theorem IsBMSKernel.polarMinusKernel {W : Kernel (ZMod 2) Y} (hW : IsBMSKernel W) :
    IsBMSKernel (polarMinusKernel W) := by
  rcases hW with ⟨eqv, heqv, hmap⟩
  exact ⟨(MeasurableEquiv.refl Y).prodCongr eqv, fun ⟨_, y₂⟩ ↦ Prod.ext rfl (heqv y₂),
    map_polarMinus_zero_involution W heqv hmap⟩

/-- Polar minus transform on bundled `BMSKernel`. -/
noncomputable def polarMinusBMSKernel (W : BMSKernel Y) : BMSKernel (Y × Y) where
  toKernel := polarMinusKernel W.toKernel
  isMarkovKernel := inferInstance
  symmEquiv := (MeasurableEquiv.refl Y).prodCongr W.symmEquiv
  involutive_symmEquiv := fun ⟨_, y₂⟩ ↦ Prod.ext rfl (W.involutive_symmEquiv y₂)
  map_zero_symmEquiv :=
    map_polarMinus_zero_involution W.toKernel W.involutive_symmEquiv W.map_zero_symmEquiv

/-- Underlying kernel of `polarMinusBMSKernel W` is `polarMinusKernel W.toKernel`. -/
@[simp] theorem polarMinusBMSKernel_toKernel (W : BMSKernel Y) :
    (polarMinusBMSKernel W).toKernel = polarMinusKernel W.toKernel := by rfl

private lemma integrable_sqrt_rnDeriv {α : Type*} [MeasurableSpace α] (μ ν ξ : Measure α)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    Integrable (fun x ↦ √((μ.rnDeriv ξ x).toReal * (ν.rnDeriv ξ x).toReal)) ξ := by
  refine (((Measure.integrable_toReal_rnDeriv (μ := μ)).add
    (Measure.integrable_toReal_rnDeriv (μ := ν))).div_const 2).mono'
    (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  filter_upwards with x; rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsq : 0 ≤ (√((μ.rnDeriv ξ x).toReal) - √((ν.rnDeriv ξ x).toReal)) ^ 2 := sq_nonneg _
  rw [sub_sq, Real.sq_sqrt ENNReal.toReal_nonneg, Real.sq_sqrt ENNReal.toReal_nonneg,
    mul_assoc, ← Real.sqrt_mul ENNReal.toReal_nonneg] at hsq
  simp only [Pi.add_apply]; linarith

private lemma polarMinus_sqrt_ineq {x₁ y₁ x₂ y₂ : ℝ} (hx₁ : 0 ≤ x₁) (hy₁ : 0 ≤ y₁)
    (hx₂ : 0 ≤ x₂) (hy₂ : 0 ≤ y₂) :
    √(((x₁ * x₂ + y₁ * y₂) / 2) * ((x₁ * y₂ + y₁ * x₂) / 2)) ≤
      (1 / 2 : ℝ) * (√(x₁ * y₁) * (x₂ + y₂) + √(x₂ * y₂) * (x₁ + y₁) -
        2 * (√(x₁ * y₁) * √(x₂ * y₂))) := by
  set a₁ := √x₁; set b₁ := √y₁; set a₂ := √x₂; set b₂ := √y₂
  rw [show √(x₁ * y₁) = a₁ * b₁ from Real.sqrt_mul hx₁ _,
    show √(x₂ * y₂) = a₂ * b₂ from Real.sqrt_mul hx₂ _,
    ← Real.sq_sqrt hx₁, ← Real.sq_sqrt hy₁, ← Real.sq_sqrt hx₂, ← Real.sq_sqrt hy₂]
  have hr : 0 ≤ (1 / 2 : ℝ) * (a₁ * b₁ * (a₂ ^ 2 + b₂ ^ 2) + a₂ * b₂ * (a₁ ^ 2 + b₁ ^ 2) -
      2 * (a₁ * b₁ * (a₂ * b₂))) := by
    rw [show a₁ * b₁ * (a₂ ^ 2 + b₂ ^ 2) + a₂ * b₂ * (a₁ ^ 2 + b₁ ^ 2) - 2 * (a₁ * b₁ * (a₂ * b₂)) =
      a₁ * b₁ * (a₂ - b₂) ^ 2 + a₂ * b₂ * (a₁ ^ 2 + b₁ ^ 2) by ring]; positivity
  rw [← Real.sqrt_sq hr]; refine Real.sqrt_le_sqrt ?_
  linarith [show 0 ≤
    (1 / 2 : ℝ) * (a₁ * b₁) * (a₂ * b₂) * (a₁ - b₁) ^ 2 * (a₂ - b₂) ^ 2 by positivity,
    show ((1 / 2 : ℝ) * (a₁ * b₁ * (a₂ ^ 2 + b₂ ^ 2) + a₂ * b₂ * (a₁ ^ 2 + b₁ ^ 2) -
        2 * (a₁ * b₁ * (a₂ * b₂)))) ^ 2 - ((a₁ ^ 2 * a₂ ^ 2 + b₁ ^ 2 * b₂ ^ 2) / 2) *
        ((a₁ ^ 2 * b₂ ^ 2 + b₁ ^ 2 * a₂ ^ 2) / 2) =
      (1 / 2 : ℝ) * (a₁ * b₁) * (a₂ * b₂) * (a₁ - b₁) ^ 2 * (a₂ - b₂) ^ 2 by ring]

private lemma toReal_half_mul_add_mul {a b c d : ℝ≥0∞}
    (ha : a ≠ ∞) (hb : b ≠ ∞) (hc : c ≠ ∞) (hd : d ≠ ∞) :
    ((2 : ℝ≥0∞)⁻¹ * (a * b + c * d)).toReal = (a.toReal * b.toReal + c.toReal * d.toReal) / 2 := by
  simp only [ENNReal.toReal_mul, ENNReal.toReal_add (ENNReal.mul_ne_top ha hb)
    (ENNReal.mul_ne_top hc hd), ENNReal.toReal_inv, ENNReal.toReal_ofNat, inv_mul_eq_div]

private lemma polarMinusKernel_density_specs (W : Kernel (ZMod 2) Y) [IsFiniteKernel W] :
    let ξ := W 0 + W 1; let p₀ := (W 0).rnDeriv ξ; let p₁ := (W 1).rnDeriv ξ
    let q₀ : Y × Y → ℝ≥0∞ := fun z ↦ (2 : ℝ≥0∞)⁻¹ * (p₀ z.1 * p₀ z.2 + p₁ z.1 * p₁ z.2)
    let q₁ : Y × Y → ℝ≥0∞ := fun z ↦ (2 : ℝ≥0∞)⁻¹ * (p₀ z.1 * p₁ z.2 + p₁ z.1 * p₀ z.2)
    polarMinusKernel W 0 ≪ ξ.prod ξ ∧ polarMinusKernel W 1 ≪ ξ.prod ξ ∧
      (polarMinusKernel W 0).rnDeriv (ξ.prod ξ) =ᵐ[ξ.prod ξ] q₀ ∧
      (polarMinusKernel W 1).rnDeriv (ξ.prod ξ) =ᵐ[ξ.prod ξ] q₁ := by
  intro ξ p₀ p₁ q₀ q₁
  have hm0 := Measure.measurable_rnDeriv (W 0) ξ; have hm1 := Measure.measurable_rnDeriv (W 1) ξ
  have hw0 := (Measure.withDensity_rnDeriv_eq (W 0) ξ
    (Measure.AbsolutelyContinuous.rfl.add_right _)).symm
  have hw1 := (Measure.withDensity_rnDeriv_eq (W 1) ξ
    (Measure.AbsolutelyContinuous.rfl.add_right' _)).symm
  have hwd0 : polarMinusKernel W 0 = (ξ.prod ξ).withDensity q₀ := by
    rw [polarMinusKernel_zero]
    conv_lhs => rw [hw0, hw1, prod_withDensity hm0 hm0, prod_withDensity hm1 hm1,
      ← withDensity_add_left (by fun_prop), ← withDensity_smul _ (by fun_prop)]
    rfl
  have hwd1 : polarMinusKernel W 1 = (ξ.prod ξ).withDensity q₁ := by
    rw [polarMinusKernel_one]
    conv_lhs => rw [hw0, hw1, prod_withDensity hm0 hm1, prod_withDensity hm1 hm0,
      ← withDensity_add_left (by fun_prop), ← withDensity_smul _ (by fun_prop)]
    rfl
  exact ⟨hwd0 ▸ withDensity_absolutelyContinuous _ _, hwd1 ▸ withDensity_absolutelyContinuous _ _,
    hwd0 ▸ Measure.rnDeriv_withDensity (ξ.prod ξ) (by fun_prop : Measurable q₀),
    hwd1 ▸ Measure.rnDeriv_withDensity (ξ.prod ξ) (by fun_prop : Measurable q₁)⟩

/-- **Arıkan's Proposition 5**: for any Markov kernel `W : Kernel (ZMod 2) Y`,
`bmsKernelZ (polarMinusKernel W) ≤ 1 - (1 - bmsKernelZ W) ^ 2`. -/
theorem bmsKernelZ_polarMinusKernel_le (W : Kernel (ZMod 2) Y) [IsMarkovKernel W] :
    bmsKernelZ (polarMinusKernel W) ≤ 1 - (1 - bmsKernelZ W) ^ 2 := by
  -- Step 1: Set up Radon--Nikodym densities `p₀, p₁` wrt `ξ = W 0 + W 1` and majorant `rhs`.
  let ξ : Measure Y := W 0 + W 1; let p₀ := (W 0).rnDeriv ξ; let p₁ := (W 1).rnDeriv ξ
  obtain ⟨hpm0_ac, hpm1_ac, hrn0, hrn1⟩ := polarMinusKernel_density_specs W
  have h0ξ : W 0 ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right _
  have h1ξ : W 1 ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' _
  let s : Y → ℝ := fun y ↦ √((p₀ y).toReal * (p₁ y).toReal)
  let t : Y → ℝ := fun y ↦ (p₀ y).toReal + (p₁ y).toReal
  let rhs : Y × Y → ℝ := fun z ↦ (1 / 2 : ℝ) * (s z.1 * t z.2 + s z.2 * t z.1 - 2 * (s z.1 * s z.2))
  have hs_int : Integrable s ξ := integrable_sqrt_rnDeriv (W 0) (W 1) ξ
  have ht_int : Integrable t ξ :=
    (Measure.integrable_toReal_rnDeriv (μ := W 0)).add Measure.integrable_toReal_rnDeriv
  have h21_int : Integrable (fun z : Y × Y ↦ s z.2 * t z.1) (ξ.prod ξ) := by
    simpa only [mul_comm] using ht_int.mul_prod hs_int
  have hsum_int : Integrable (fun z : Y × Y ↦ s z.1 * t z.2 + s z.2 * t z.1) (ξ.prod ξ) :=
    (hs_int.mul_prod ht_int).add h21_int
  have hprod_int : Integrable (fun z : Y × Y ↦ 2 * (s z.1 * s z.2)) (ξ.prod ξ) :=
    (hs_int.mul_prod hs_int).const_mul 2
  -- Step 2: Establish the pointwise `(ξ.prod ξ)`-a.e. upper bound on the Hellinger integrand.
  have hae_le : ∀ᵐ z ∂(ξ.prod ξ),
      √(((polarMinusKernel W 0).rnDeriv (ξ.prod ξ) z).toReal *
        ((polarMinusKernel W 1).rnDeriv (ξ.prod ξ) z).toReal) ≤ rhs z := by
    filter_upwards [hrn0, hrn1,
      Measure.quasiMeasurePreserving_fst.ae (Measure.rnDeriv_ne_top (W 0) ξ),
      Measure.quasiMeasurePreserving_snd.ae (Measure.rnDeriv_ne_top (W 0) ξ),
      Measure.quasiMeasurePreserving_fst.ae (Measure.rnDeriv_ne_top (W 1) ξ),
      Measure.quasiMeasurePreserving_snd.ae (Measure.rnDeriv_ne_top (W 1) ξ)] with
      z hz0 hz1 h1 h2 h3 h4
    rw [hz0, hz1, toReal_half_mul_add_mul h1 h2 h3 h4, toReal_half_mul_add_mul h1 h4 h3 h2]
    exact polarMinus_sqrt_ineq ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  -- Step 3: Evaluate the integral of `rhs` to `2 * Z(W) - Z(W)^2 = 1 - (1 - Z(W))^2` and integrate.
  have hrhs_eq : ∫ z, rhs z ∂(ξ.prod ξ) = 1 - (1 - bmsKernelZ W) ^ 2 := by
    have ht_eq : ∫ y, t y ∂ξ = 2 := by
      dsimp only [t]; rw [integral_add (Measure.integrable_toReal_rnDeriv (μ := W 0))
        (Measure.integrable_toReal_rnDeriv (μ := W 1)), Measure.integral_toReal_rnDeriv h0ξ,
        Measure.integral_toReal_rnDeriv h1ξ, probReal_univ, probReal_univ]; norm_num
    dsimp only [rhs]; rw [integral_const_mul, integral_sub hsum_int hprod_int,
      integral_add (hs_int.mul_prod ht_int) h21_int, integral_const_mul, integral_prod_mul s t,
      show ∫ z, s z.2 * t z.1 ∂(ξ.prod ξ) = ∫ z, t z.1 * s z.2 ∂(ξ.prod ξ) by simp only [mul_comm],
      integral_prod_mul t s, integral_prod_mul s s, (bmsKernelZ_eq_integral_of_ac W h0ξ h1ξ).symm,
      ht_eq]; ring
  rw [bmsKernelZ_eq_integral_of_ac (polarMinusKernel W) hpm0_ac hpm1_ac]
  exact (integral_mono_ae (integrable_sqrt_rnDeriv _ _ _)
    ((hsum_int.sub hprod_int).const_mul (1 / 2 : ℝ)) hae_le).trans_eq hrhs_eq

end PolarMinus

/-! ### Extended-real log-likelihood ratios and Markov exponential -/

/-- Symmetric extended-real logarithm of a ratio `a / b` in `[0, ∞]`. -/
noncomputable def erealRatioLog (a b : ℝ≥0∞) : EReal :=
  if a = 0 then if b = 0 then 0 else ⊥ else if b = 0 then ⊤
  else if a = ⊤ then if b = ⊤ then 0 else ⊤ else if b = ⊤ then ⊥
  else ((Real.log (a.toReal / b.toReal) : ℝ) : EReal)

/-- Definitional equality unfolding `erealRatioLog`. -/
theorem erealRatioLog_def (a b : ℝ≥0∞) :
    erealRatioLog a b = if a = 0 then if b = 0 then 0 else ⊥ else if b = 0 then ⊤
      else if a = ⊤ then if b = ⊤ then 0 else ⊤ else if b = ⊤ then ⊥
      else ((Real.log (a.toReal / b.toReal) : ℝ) : EReal) := by rfl

/-- Evaluation of `erealRatioLog` at `(0, 0)`. -/
@[simp] theorem erealRatioLog_zero_zero : erealRatioLog 0 0 = 0 := by simp [erealRatioLog_def]

/-- Evaluation of `erealRatioLog` at `(⊤, ⊤)`. -/
@[simp] theorem erealRatioLog_top_top : erealRatioLog ⊤ ⊤ = 0 := by simp [erealRatioLog_def]

/-- Evaluation of `erealRatioLog 0 b` for `b ≠ 0`. -/
theorem erealRatioLog_zero_left {b : ℝ≥0∞} (hb : b ≠ 0) :
    erealRatioLog 0 b = ⊥ := by simp [erealRatioLog_def, hb]

/-- Evaluation of `erealRatioLog a 0` for `a ≠ 0`. -/
theorem erealRatioLog_zero_right {a : ℝ≥0∞} (ha : a ≠ 0) :
    erealRatioLog a 0 = ⊤ := by simp [erealRatioLog_def, ha]

/-- Real logarithm formula for `erealRatioLog a b` when `a, b ∈ (0, ∞)`. -/
theorem erealRatioLog_coe_coe {a b : ℝ≥0∞} (ha0 : a ≠ 0) (haT : a ≠ ⊤)
    (hb0 : b ≠ 0) (hbT : b ≠ ⊤) :
    erealRatioLog a b = ((Real.log (a.toReal / b.toReal) : ℝ) : EReal) := by
  simp only [erealRatioLog_def, ha0, haT, hb0, hbT, ↓reduceIte]

/-- Symmetry under swapping arguments: `erealRatioLog b a = -erealRatioLog a b` everywhere. -/
theorem erealRatioLog_swap (a b : ℝ≥0∞) : erealRatioLog b a = -erealRatioLog a b := by
  rcases eq_or_ne a 0 with rfl | ha0
  · rcases eq_or_ne b 0 with rfl | hb0 <;> simp [erealRatioLog, EReal.neg_bot, *]
  rcases eq_or_ne b 0 with rfl | hb0
  · simp [erealRatioLog, ha0, EReal.neg_top]
  rcases eq_or_ne a ⊤ with rfl | haT
  · rcases eq_or_ne b ⊤ with rfl | hbT <;> simp [erealRatioLog, EReal.neg_top, *]
  rcases eq_or_ne b ⊤ with rfl | hbT
  · simp [erealRatioLog, ha0, haT, EReal.neg_bot]
  rw [erealRatioLog_coe_coe hb0 hbT ha0 haT, erealRatioLog_coe_coe ha0 haT hb0 hbT,
    ← EReal.coe_neg, ← Real.log_inv, inv_div]

/-- Positive finite scaling invariance: `erealRatioLog (a * c) (b * c) = erealRatioLog a b`. -/
theorem erealRatioLog_mul_right (a b : ℝ≥0∞) {c : ℝ≥0∞} (hc0 : c ≠ 0) (hcT : c ≠ ⊤) :
    erealRatioLog (a * c) (b * c) = erealRatioLog a b := by
  rcases eq_or_ne a 0 with rfl | ha0; · simp [erealRatioLog_def, hc0]
  rcases eq_or_ne b 0 with rfl | hb0; · simp [erealRatioLog_def, ha0, hc0]
  rcases eq_or_ne a ⊤ with rfl | haT <;> rcases eq_or_ne b ⊤ with rfl | hbT
  · simp [hc0]
  · simp [erealRatioLog_def, hc0, mul_ne_zero hb0 hc0, ENNReal.mul_ne_top hbT hcT, hb0, hbT]
  · simp [erealRatioLog_def, hc0, mul_ne_zero ha0 hc0, ENNReal.mul_ne_top haT hcT, ha0, haT]
  · rw [erealRatioLog_coe_coe (mul_ne_zero ha0 hc0) (ENNReal.mul_ne_top haT hcT)
        (mul_ne_zero hb0 hc0) (ENNReal.mul_ne_top hbT hcT),
      erealRatioLog_coe_coe ha0 haT hb0 hbT, ENNReal.toReal_mul, ENNReal.toReal_mul,
      mul_div_mul_right _ _ (ENNReal.toReal_pos hc0 hcT).ne']

/-- Joint measurability of `erealRatioLog` on `ℝ≥0∞ × ℝ≥0∞`. -/
@[fun_prop] theorem measurable_erealRatioLog :
    Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ ↦ erealRatioLog p.1 p.2) := by
  have hm : Measurable fun p : ℝ≥0∞ × ℝ≥0∞ ↦ ((Real.log (p.1.toReal / p.2.toReal) : ℝ) : EReal) :=
    (Real.measurable_log.comp (measurable_fst.ennreal_toReal.div
      measurable_snd.ennreal_toReal)).coe_real_ereal
  simp only [erealRatioLog_def]
  exact .ite (measurable_fst (measurableSet_singleton _))
    (.ite (measurable_snd (measurableSet_singleton _)) measurable_const measurable_const)
    (.ite (measurable_snd (measurableSet_singleton _)) measurable_const
      (.ite (measurable_fst (measurableSet_singleton _))
        (.ite (measurable_snd (measurableSet_singleton _)) measurable_const measurable_const)
        (.ite (measurable_snd (measurableSet_singleton _)) measurable_const hm)))

/-- Extended-real log-likelihood ratio `kernelLLR W y` of a binary-input kernel `W`. -/
noncomputable def kernelLLR {Y : Type*} [MeasurableSpace Y]
    (W : Kernel (ZMod 2) Y) (y : Y) : EReal :=
  erealRatioLog ((W 0).rnDeriv (W 0 + W 1) y) ((W 1).rnDeriv (W 0 + W 1) y)

/-- Definitional equality unfolding `kernelLLR`. -/
theorem kernelLLR_def {Y : Type*} [MeasurableSpace Y] (W : Kernel (ZMod 2) Y) (y : Y) :
    kernelLLR W y =
      erealRatioLog ((W 0).rnDeriv (W 0 + W 1) y) ((W 1).rnDeriv (W 0 + W 1) y) := by rfl

/-- Measurability of `kernelLLR W` for any binary-input kernel `W`. -/
@[fun_prop] theorem measurable_kernelLLR {Y : Type*} [MeasurableSpace Y]
    (W : Kernel (ZMod 2) Y) : Measurable (kernelLLR W) :=
  measurable_erealRatioLog.comp ((Measure.measurable_rnDeriv _ _).prodMk
    (Measure.measurable_rnDeriv _ _))

/-- Markov exponential `negHalfExpLLR l = exp (-l / 2)` on `EReal`, valued in `ℝ≥0∞`. -/
noncomputable def negHalfExpLLR (l : EReal) : ℝ≥0∞ :=
  EReal.rec ⊤ (fun r ↦ ENNReal.ofReal (Real.exp (-r / 2))) 0 l

/-- Evaluation of `negHalfExpLLR` at `⊥`. -/
@[simp] theorem negHalfExpLLR_bot : negHalfExpLLR ⊥ = ⊤ := by rfl

/-- Evaluation of `negHalfExpLLR` at `⊤`. -/
@[simp] theorem negHalfExpLLR_top : negHalfExpLLR ⊤ = 0 := by rfl

/-- Evaluation of `negHalfExpLLR` at a real coercion `(r : EReal)`. -/
@[simp] theorem negHalfExpLLR_coe (r : ℝ) :
    negHalfExpLLR (r : EReal) = ENNReal.ofReal (Real.exp (-r / 2)) := by rfl

/-- Evaluation of `negHalfExpLLR` at `0`. -/
@[simp] theorem negHalfExpLLR_zero : negHalfExpLLR 0 = 1 := by simpa using negHalfExpLLR_coe 0

/-- Measurability of `negHalfExpLLR` on `EReal`. -/
@[fun_prop] theorem measurable_negHalfExpLLR : Measurable negHalfExpLLR :=
  EReal.measurable_of_measurable_real <| by simp only [negHalfExpLLR_coe]; fun_prop

/-- `negHalfExpLLR` is antitone on `EReal`. -/
theorem antitone_negHalfExpLLR : Antitone negHalfExpLLR := by
  intro a b hab
  cases a using EReal.rec with
  | bot => simp | top => cases b using EReal.rec <;> simp_all
  | coe r₁ => cases b using EReal.rec with
    | bot => simp at hab | top => simp
    | coe r₂ => exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr
        (by linarith [EReal.coe_le_coe_iff.mp hab]))

/-- Lower bound `1 ≤ negHalfExpLLR l` whenever `l ≤ 0`. -/
theorem one_le_negHalfExpLLR_of_nonpos {l : EReal} (hl : l ≤ 0) : 1 ≤ negHalfExpLLR l := by
  simpa only [negHalfExpLLR_zero] using antitone_negHalfExpLLR hl

/-- Multiplicative law `negHalfExpLLR (l₁ + l₂) = negHalfExpLLR l₁ * negHalfExpLLR l₂`. -/
theorem negHalfExpLLR_add {l₁ l₂ : EReal}
    (h1 : l₁ ≠ ⊤ ∨ l₂ ≠ ⊥) (h2 : l₁ ≠ ⊥ ∨ l₂ ≠ ⊤) :
    negHalfExpLLR (l₁ + l₂) = negHalfExpLLR l₁ * negHalfExpLLR l₂ := by
  cases l₁ using EReal.rec with
  | bot => cases l₂ using EReal.rec <;> simp_all [ENNReal.ofReal_eq_zero, Real.exp_pos]
  | top => cases l₂ using EReal.rec <;> simp_all
  | coe r₁ => cases l₂ using EReal.rec with
    | bot => simp [ENNReal.ofReal_eq_zero, Real.exp_pos] | top => simp
    | coe r₂ =>
      rw [← EReal.coe_add, negHalfExpLLR_coe, negHalfExpLLR_coe, negHalfExpLLR_coe,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]; congr 2; ring

/-- Bhattacharyya representation via log-likelihood ratio. -/
theorem lintegral_negHalfExpLLR_kernelLLR {Y : Type*} [MeasurableSpace Y]
    (W : Kernel (ZMod 2) Y) [IsFiniteKernel W] :
    ∫⁻ y, negHalfExpLLR (kernelLLR W y) ∂(W 0) = ENNReal.ofReal (bmsKernelZ W) := by
  let ξ : Measure Y := W 0 + W 1; let p₀ := (W 0).rnDeriv ξ; let p₁ := (W 1).rnDeriv ξ
  have h0ξ : W 0 ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right _
  have h1ξ : W 1 ≪ ξ := Measure.AbsolutelyContinuous.rfl.add_right' _
  rw [← lintegral_rnDeriv_mul h0ξ (f := fun y ↦ negHalfExpLLR (kernelLLR W y))
    (measurable_negHalfExpLLR.comp (measurable_kernelLLR W)).aemeasurable]
  have hae : (fun y ↦ p₀ y * negHalfExpLLR (kernelLLR W y)) =ᵐ[ξ]
      fun y ↦ ENNReal.ofReal (√((p₀ y).toReal * (p₁ y).toReal)) := by
    filter_upwards [Measure.rnDeriv_ne_top (W 0) ξ, Measure.rnDeriv_ne_top (W 1) ξ] with
      y hp0T hp1T
    by_cases hp00 : p₀ y = 0; · simp [p₀, hp00]
    by_cases hp10 : p₁ y = 0
    · rw [kernelLLR_def, show (W 1).rnDeriv (W 0 + W 1) y = 0 from hp10,
        erealRatioLog_zero_right hp00]; simp [p₁, hp10]
    have hp0p := ENNReal.toReal_pos hp00 hp0T; have hp1p := ENNReal.toReal_pos hp10 hp1T
    rw [kernelLLR_def, erealRatioLog_coe_coe hp00 hp0T hp10 hp1T, negHalfExpLLR_coe]
    nth_rw 1 [← ENNReal.ofReal_toReal (show p₀ y ≠ ∞ from hp0T)]
    rw [← ENNReal.ofReal_mul ENNReal.toReal_nonneg]; congr 1
    rw [show -(Real.log ((p₀ y).toReal / (p₁ y).toReal)) / 2 =
        Real.log (√((p₁ y).toReal / (p₀ y).toReal)) by
      rw [Real.log_sqrt (div_nonneg hp1p.le hp0p.le), Real.log_div hp1p.ne' hp0p.ne',
        Real.log_div hp0p.ne' hp1p.ne']; ring,
      Real.exp_log (Real.sqrt_pos.mpr (div_pos hp1p hp0p))]
    nth_rw 1 [← Real.sqrt_sq hp0p.le]
    rw [← Real.sqrt_mul (sq_nonneg _), sq, mul_assoc, mul_div_cancel₀ _ hp0p.ne']
  rw [lintegral_congr_ae hae,
    ← ofReal_integral_eq_lintegral_ofReal (integrable_sqrt_rnDeriv (W 0) (W 1) ξ)
      (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _), ← bmsKernelZ_eq_integral_of_ac W h0ξ h1ξ]

private lemma IsBMSKernel.kernelLLR_comp_ae {Y : Type*} [MeasurableSpace Y]
    {W : Kernel (ZMod 2) Y} [IsFiniteKernel W] {eqv : Y ≃ᵐ Y} (heqv : Function.Involutive eqv)
    (hmap : (W 0).map eqv = W 1) :
    (fun y ↦ kernelLLR W (eqv y)) =ᵐ[W 0] fun y ↦ -kernelLLR W y := by
  let ξ : Measure Y := W 0 + W 1
  have hmap1 : (W 1).map eqv = W 0 := by
    rw [← hmap, Measure.map_map eqv.measurable eqv.measurable, heqv.comp_self, Measure.map_id]
  have hmapξ : ξ.map eqv = ξ := by
    dsimp [ξ]; rw [Measure.map_add _ _ eqv.measurable, hmap, hmap1, add_comm]
  have hrn0 : (fun y ↦ (W 1).rnDeriv ξ (eqv y)) =ᵐ[ξ] (W 0).rnDeriv ξ := by
    simpa only [hmap, hmapξ] using eqv.measurableEmbedding.rnDeriv_map (W 0) ξ
  have hrn1 : (fun y ↦ (W 0).rnDeriv ξ (eqv y)) =ᵐ[ξ] (W 1).rnDeriv ξ := by
    simpa only [hmap1, hmapξ] using eqv.measurableEmbedding.rnDeriv_map (W 1) ξ
  filter_upwards [Measure.AbsolutelyContinuous.rfl.add_right (W 1) hrn0,
    Measure.AbsolutelyContinuous.rfl.add_right (W 1) hrn1] with y hy0 hy1
  rw [kernelLLR_def, hy1, hy0, erealRatioLog_swap, ← kernelLLR_def]

/-- For a BMS finite kernel `W`, pushing `kernelLLR W` forward under `W 1` agrees with pushing
`-kernelLLR W` forward under `W 0`. -/
theorem IsBMSKernel.map_one_kernelLLR {Y : Type*} [MeasurableSpace Y]
    {W : Kernel (ZMod 2) Y} (hW : IsBMSKernel W) [IsFiniteKernel W] :
    (W 1).map (kernelLLR W) = (W 0).map (fun y ↦ -kernelLLR W y) := by
  rcases hW with ⟨eqv, heqv, hmap⟩
  rw [← hmap, Measure.map_map (measurable_kernelLLR W) eqv.measurable]
  exact Measure.map_congr (IsBMSKernel.kernelLLR_comp_ae heqv hmap)

/-! ### Box-plus LLR update and polar minus LLR law -/

private noncomputable def erealTanhHalf (l : EReal) : ℝ :=
  EReal.rec (-1) (fun r ↦ Real.tanh (r / 2)) 1 l

private lemma erealTanhHalf_neg (l : EReal) : erealTanhHalf (-l) = -erealTanhHalf l := by
  cases l using EReal.rec with
  | bot => simp [erealTanhHalf] | top => simp [erealTanhHalf]
  | coe r => change Real.tanh ((-r : ℝ) / 2) = -Real.tanh (r / 2); rw [neg_div, Real.tanh_neg]

private lemma erealTanhHalf_pos_of_pos {l : EReal} (hl : 0 < l) : 0 < erealTanhHalf l := by
  cases l using EReal.rec with
  | bot => simp at hl | top => simp [erealTanhHalf]
  | coe r =>
    change 0 < Real.tanh (r / 2); rw [Real.tanh_eq_sinh_div_cosh]
    exact div_pos (Real.sinh_pos_iff.mpr (by linarith [EReal.coe_lt_coe_iff.mp hl]))
      (Real.cosh_pos _)

private lemma measurable_erealTanhHalf : Measurable erealTanhHalf :=
  EReal.measurable_of_measurable_real <| by
    simp only [erealTanhHalf, EReal.rec_coe, Real.tanh_eq_sinh_div_cosh]
    exact (Real.continuous_sinh.measurable.comp (measurable_id.div_const 2)).div
      (Real.continuous_cosh.measurable.comp (measurable_id.div_const 2))

private noncomputable def erealTwoArtanh (t : ℝ) : EReal :=
  if 1 ≤ t then ⊤ else if t ≤ -1 then ⊥ else ((2 * Real.artanh t : ℝ) : EReal)

private lemma erealTwoArtanh_neg (t : ℝ) : erealTwoArtanh (-t) = -erealTwoArtanh t := by
  by_cases h1 : 1 ≤ t
  · simp [erealTwoArtanh, h1, show -t ≤ -1 by linarith, show ¬ (1 ≤ -t) by linarith]
  by_cases hm1 : t ≤ -1
  · simp [erealTwoArtanh, h1, hm1, show 1 ≤ -t by linarith]
  simp only [erealTwoArtanh, h1, hm1, show ¬ (1 ≤ -t) by linarith, show ¬ (-t ≤ -1) by linarith,
    ↓reduceIte, ← EReal.coe_neg]
  congr 1; rw [Real.artanh, Real.artanh,
    show (1 + -t) / (1 - -t) = ((1 + t) / (1 - t))⁻¹ by rw [inv_div]; ring,
    Real.sqrt_inv, Real.log_inv]; ring

private lemma measurable_erealTwoArtanh : Measurable erealTwoArtanh := by
  have hartanh : Measurable Real.artanh :=
    Real.measurable_log.comp (((continuous_const.add continuous_id).measurable.div
      (continuous_const.sub continuous_id).measurable).sqrt)
  exact .ite measurableSet_Ici measurable_const
    (.ite measurableSet_Iic measurable_const (hartanh.const_mul 2).coe_real_ereal)

/-- Extended-real box-plus update `2 * artanh (tanh (l₁ / 2) * tanh (l₂ / 2))`. -/
noncomputable def projLLRExt (l₁ l₂ : EReal) : EReal :=
  erealTwoArtanh (erealTanhHalf l₁ * erealTanhHalf l₂)

/-- Commutativity of `projLLRExt`. -/
theorem projLLRExt_comm (l₁ l₂ : EReal) : projLLRExt l₁ l₂ = projLLRExt l₂ l₁ := by
  simp only [projLLRExt, mul_comm]

/-- Left negation equivariance of `projLLRExt`. -/
theorem projLLRExt_neg_left (l₁ l₂ : EReal) : projLLRExt (-l₁) l₂ = -projLLRExt l₁ l₂ := by
  simp only [projLLRExt, erealTanhHalf_neg, neg_mul, erealTwoArtanh_neg]

/-- Right negation equivariance of `projLLRExt`. -/
theorem projLLRExt_neg_right (l₁ l₂ : EReal) : projLLRExt l₁ (-l₂) = -projLLRExt l₁ l₂ := by
  rw [projLLRExt_comm, projLLRExt_neg_left, projLLRExt_comm]

/-- Simultaneous negation invariance of `projLLRExt`. -/
theorem projLLRExt_neg_neg (l₁ l₂ : EReal) : projLLRExt (-l₁) (-l₂) = projLLRExt l₁ l₂ := by
  rw [projLLRExt_neg_left, projLLRExt_neg_right, neg_neg]

/-- Strict positivity of `projLLRExt` on strictly positive inputs. -/
theorem projLLRExt_pos_of_pos {l₁ l₂ : EReal} (h₁ : 0 < l₁) (h₂ : 0 < l₂) :
    0 < projLLRExt l₁ l₂ := by
  have ht := mul_pos (erealTanhHalf_pos_of_pos h₁) (erealTanhHalf_pos_of_pos h₂)
  dsimp [projLLRExt, erealTwoArtanh]
  by_cases htop : 1 ≤ erealTanhHalf l₁ * erealTanhHalf l₂
  · simp [htop]
  · simp only [htop, show ¬ (erealTanhHalf l₁ * erealTanhHalf l₂ ≤ -1) by linarith, ↓reduceIte]
    exact EReal.coe_pos.mpr (mul_pos two_pos (Real.artanh_pos ⟨ht, not_le.mp htop⟩))

private lemma projLLRExt_top_left (l : EReal) : projLLRExt ⊤ l = l := by
  cases l using EReal.rec with
  | bot => simp [projLLRExt, erealTanhHalf, erealTwoArtanh]
  | top => simp [projLLRExt, erealTanhHalf, erealTwoArtanh]
  | coe r =>
    have ht : Real.tanh (r / 2) ∈ Ioo (-1) 1 := ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
    simp only [projLLRExt, erealTanhHalf, EReal.rec_top, EReal.rec_coe, one_mul, erealTwoArtanh,
      not_le.mpr ht.2, not_le.mpr ht.1, ↓reduceIte, Real.artanh_tanh, EReal.coe_eq_coe_iff]; ring

private lemma projLLRExt_bot_left (l : EReal) : projLLRExt ⊥ l = -l := by
  rw [← EReal.neg_top, projLLRExt_neg_left, projLLRExt_top_left]

private lemma tanh_half_eq_exp_sub_one_div_add_one (r : ℝ) :
    Real.tanh (r / 2) = (Real.exp r - 1) / (Real.exp r + 1) := by
  have h1 : Real.exp (r / 2) ^ 2 = Real.exp r := by rw [sq, ← Real.exp_add, add_halves]
  rw [Real.tanh_eq, Real.exp_neg]; field_simp [(Real.exp_pos (r / 2)).ne',
    show Real.exp (r / 2) + (Real.exp (r / 2))⁻¹ ≠ 0 by positivity,
    show Real.exp r + 1 ≠ 0 by positivity]; rw [← h1]; ring

/-- Closed-form logarithmic evaluation of `projLLRExt` on finite reals. -/
theorem projLLRExt_coe (r₁ r₂ : ℝ) :
    projLLRExt (r₁ : EReal) (r₂ : EReal) =
      ((Real.log (Real.exp (r₁ + r₂) + 1) - Real.log (Real.exp r₁ + Real.exp r₂) : ℝ) :
        EReal) := by
  have hb (x : ℝ) : -1 < Real.tanh (x / 2) ∧ Real.tanh (x / 2) < 1 :=
    ⟨Real.neg_one_lt_tanh _, Real.tanh_lt_one _⟩
  set t := Real.tanh (r₁ / 2) * Real.tanh (r₂ / 2)
  have ht_lt : t < 1 := by nlinarith [hb r₁, hb r₂]
  have ht_gt : -1 < t := by nlinarith [hb r₁, hb r₂]
  dsimp [projLLRExt, erealTanhHalf, erealTwoArtanh]
  change (if 1 ≤ t then ⊤ else if t ≤ -1 then ⊥ else ((2 * Real.artanh t : ℝ) : EReal)) = _
  simp only [not_le.mpr ht_lt, not_le.mpr ht_gt, ↓reduceIte]; apply congrArg Real.toEReal
  rw [Real.artanh_eq_half_log ⟨ht_gt.le, ht_lt.le⟩, ← mul_assoc, mul_one_div_cancel (by norm_num),
    one_mul]
  have hfrac : (1 + t) / (1 - t) = (Real.exp (r₁ + r₂) + 1) / (Real.exp r₁ + Real.exp r₂) := by
    rw [div_eq_div_iff (sub_ne_zero.mpr ht_lt.ne') (by positivity)]
    dsimp only [t]; rw [tanh_half_eq_exp_sub_one_div_add_one r₁,
      tanh_half_eq_exp_sub_one_div_add_one r₂, Real.exp_add]
    field_simp [show Real.exp r₁ + 1 ≠ 0 by positivity, show Real.exp r₂ + 1 ≠
      0 by positivity]; ring
  rw [hfrac, Real.log_div (by positivity) (by positivity)]; ring

/-- Joint measurability of `projLLRExt` on `EReal × EReal`. -/
@[fun_prop] theorem measurable_projLLRExt :
    Measurable (fun p : EReal × EReal ↦ projLLRExt p.1 p.2) :=
  measurable_erealTwoArtanh.comp ((measurable_erealTanhHalf.comp measurable_fst).mul
    (measurable_erealTanhHalf.comp measurable_snd))

private lemma erealRatioLog_polarMinus_eq_projLLRExt
    {a₁ b₁ a₂ b₂ : ℝ≥0∞} (h1 : a₁ + b₁ = 1) (h2 : a₂ + b₂ = 1) :
    erealRatioLog ((2 : ℝ≥0∞)⁻¹ * (a₁ * a₂ + b₁ * b₂)) ((2 : ℝ≥0∞)⁻¹ * (a₁ * b₂ + b₁ * a₂)) =
      projLLRExt (erealRatioLog a₁ b₁) (erealRatioLog a₂ b₂) := by
  have neT {x y : ℝ≥0∞} (h : x + y = 1) : x ≠ ⊤ := fun hx ↦ by simp [hx] at h
  have ha1T := neT h1; have hb1T := neT (add_comm a₁ b₁ ▸ h1)
  have ha2T := neT h2; have hb2T := neT (add_comm a₂ b₂ ▸ h2)
  rw [mul_comm (2 : ℝ≥0∞)⁻¹, mul_comm (2 : ℝ≥0∞)⁻¹, erealRatioLog_mul_right _ _ (by simp) (by simp)]
  by_cases ha1 : a₁ = 0
  · simp only [ha1, (by simpa [ha1] using h1 : b₁ = 1), zero_mul, one_mul, zero_add,
      erealRatioLog_zero_left one_ne_zero]; rw [projLLRExt_bot_left, erealRatioLog_swap]
  by_cases hb1 : b₁ = 0
  · simp only [hb1, (by simpa [hb1] using h1 : a₁ = 1), one_mul, zero_mul, add_zero,
      erealRatioLog_zero_right one_ne_zero]; rw [projLLRExt_top_left]
  by_cases ha2 : a₂ = 0
  · simp only [ha2, (by simpa [ha2] using h2 : b₂ = 1), mul_zero, mul_one, zero_add, add_zero,
      erealRatioLog_zero_left one_ne_zero]
    rw [projLLRExt_comm, projLLRExt_bot_left, erealRatioLog_swap]
  by_cases hb2 : b₂ = 0
  · simp only [hb2, (by simpa [hb2] using h2 : a₂ = 1), mul_one, mul_zero, add_zero, zero_add,
      erealRatioLog_zero_right one_ne_zero]; rw [projLLRExt_comm, projLLRExt_top_left]
  have ha1p := ENNReal.toReal_pos ha1 ha1T; have hb1p := ENNReal.toReal_pos hb1 hb1T
  have ha2p := ENNReal.toReal_pos ha2 ha2T; have hb2p := ENNReal.toReal_pos hb2 hb2T
  have hnt {x y u v : ℝ≥0∞} (hx : x ≠ ⊤) (hy : y ≠ ⊤) (hu : u ≠ ⊤) (hv : v ≠ ⊤) :
      x * y + u * v ≠ ⊤ :=
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top hx hy, ENNReal.mul_ne_top hu hv⟩
  rw [erealRatioLog_coe_coe (by simp [ha1, ha2]) (hnt ha1T ha2T hb1T hb2T) (by simp [ha1, hb2])
      (hnt ha1T hb2T hb1T ha2T), erealRatioLog_coe_coe ha1 ha1T hb1 hb1T,
    erealRatioLog_coe_coe ha2 ha2T hb2 hb2T, projLLRExt_coe]
  congr 1; simp only [ENNReal.toReal_add (ENNReal.mul_ne_top ha1T ha2T)
    (ENNReal.mul_ne_top hb1T hb2T), ENNReal.toReal_add (ENNReal.mul_ne_top ha1T hb2T)
    (ENNReal.mul_ne_top hb1T ha2T), ENNReal.toReal_mul, Real.exp_add,
    Real.exp_log (div_pos ha1p hb1p), Real.exp_log (div_pos ha2p hb2p)]
  rw [show (a₁.toReal * a₂.toReal + b₁.toReal * b₂.toReal) /
      (a₁.toReal * b₂.toReal + b₁.toReal * a₂.toReal) = ((a₁.toReal / b₁.toReal) *
      (a₂.toReal / b₂.toReal) + 1) / (a₁.toReal / b₁.toReal + a₂.toReal / b₂.toReal) by
      field_simp [hb1p.ne', hb2p.ne'], Real.log_div (by positivity) (by positivity)]

/-- Pushforward law of `kernelLLR (polarMinusKernel W)` under `polarMinusKernel W 0`. -/
theorem map_polarMinusKernel_zero_kernelLLR {Y : Type*} [MeasurableSpace Y]
    (W : Kernel (ZMod 2) Y) [IsMarkovKernel W] (hW : IsBMSKernel W) :
    (polarMinusKernel W 0).map (kernelLLR (polarMinusKernel W)) =
      ((W 0).prod (W 0)).map (fun p ↦ projLLRExt (kernelLLR W p.1) (kernelLLR W p.2)) := by
  -- Step 1: Set up `ξ`-densities and relate `kernelLLR (polarMinusKernel W)` to `projLLRExt` a.e.
  let ξ : Measure Y := W 0 + W 1; let p₀ := (W 0).rnDeriv ξ; let p₁ := (W 1).rnDeriv ξ
  obtain ⟨hν0_ac, hν1_ac, hrn0, hrn1⟩ := polarMinusKernel_density_specs W
  let ν₀ := polarMinusKernel W 0; let ν₁ := polarMinusKernel W 1; let μ₂ := ν₀ + ν₁
  have h0μ2 : ν₀ ≪ μ₂ := Measure.AbsolutelyContinuous.rfl.add_right _
  have h1μ2 : ν₁ ≪ μ₂ := Measure.AbsolutelyContinuous.rfl.add_right' _
  have hsum_ξ : p₀ + p₁ =ᵐ[ξ] (1 : Y → ℝ≥0∞) :=
    (Measure.rnDeriv_add (W 0) (W 1) ξ).symm.trans ξ.rnDeriv_self
  have hae_llr : kernelLLR (polarMinusKernel W) =ᵐ[ν₀]
      fun p ↦ projLLRExt (kernelLLR W p.1) (kernelLLR W p.2) := by
    filter_upwards [hν0_ac (Measure.rnDeriv_mul_rnDeriv h0μ2),
      hν0_ac (Measure.rnDeriv_mul_rnDeriv h1μ2), hν0_ac hrn0, hν0_ac hrn1,
      hν0_ac (Measure.quasiMeasurePreserving_fst.ae hsum_ξ),
      hν0_ac (Measure.quasiMeasurePreserving_snd.ae hsum_ξ),
      h0μ2 (Measure.rnDeriv_pos (hν0_ac.add_left hν1_ac)),
      hν0_ac (Measure.rnDeriv_ne_top μ₂ (ξ.prod ξ))] with z hz0 hz1 hzq0 hzq1 hs1 hs2 hcpos hcnt
    rw [kernelLLR_def, ← erealRatioLog_mul_right _ _ hcpos.ne' hcnt]
    change erealRatioLog ((ν₀.rnDeriv μ₂ * μ₂.rnDeriv (ξ.prod ξ)) z)
      ((ν₁.rnDeriv μ₂ * μ₂.rnDeriv (ξ.prod ξ)) z) = _
    rw [hz0, hz1, hzq0, hzq1]; exact erealRatioLog_polarMinus_eq_projLLRExt hs1 hs2
  -- Step 2: Use BMS involution symmetry so `(W 1).prod (W 1)` and `(W 0).prod (W 0)` agree.
  let F : Y × Y → EReal := fun p ↦ projLLRExt (kernelLLR W p.1) (kernelLLR W p.2)
  rcases hW with ⟨eqv, heqv, hmap⟩
  have hW1_map : ((W 1).prod (W 1)).map F = ((W 0).prod (W 0)).map F := by
    rw [← hmap, Measure.map_prod_map (W 0) (W 0) eqv.measurable eqv.measurable,
      Measure.map_map (by fun_prop) (eqv.measurable.prodMap eqv.measurable)]
    refine Measure.map_congr ?_
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae (IsBMSKernel.kernelLLR_comp_ae heqv hmap),
      Measure.quasiMeasurePreserving_snd.ae (IsBMSKernel.kernelLLR_comp_ae heqv hmap)] with
      p hp1 hp2
    dsimp only [F, Function.comp_apply]
    rw [Prod.map_fst, Prod.map_snd, hp1, hp2, projLLRExt_neg_neg]
  -- Step 3: Average the two symmetric product halves under `ν₀ = polarMinusKernel W 0`.
  rw [Measure.map_congr hae_llr]; dsimp only [ν₀]
  rw [polarMinusKernel_zero, Measure.map_smul _ (by fun_prop), Measure.map_add _ _ (by fun_prop),
    hW1_map, ← two_smul ℝ≥0∞, smul_smul, ENNReal.inv_mul_cancel (by simp) (by simp), one_smul]

/-! ### Non-vacuity witnesses on `Bool` -/

private lemma bernoulli_real_singleton (p : unitInterval) (b : Bool) :
    (bernoulliMeasure true false p).real {b} = if b then (p : ℝ) else 1 - p := by
  cases b
  · exact bernoulliMeasure_real_apply_of_notMem_of_mem p (measurableSet_singleton _) (by simp) rfl
  · exact bernoulliMeasure_real_apply_of_mem_of_notMem p (measurableSet_singleton _) rfl (by simp)

/-- Explicit non-degenerate `BMSKernel Bool` with `0 < bmsKernelZ W.toKernel < 1`. -/
theorem exists_bmsKernel_bool :
    ∃ W : BMSKernel Bool, 0 < bmsKernelZ W.toKernel ∧ bmsKernelZ W.toKernel < 1 := by
  let q : unitInterval := ⟨4⁻¹, by norm_num, by norm_num⟩
  let μ₀ := bernoulliMeasure true false q
  let μ₁ := bernoulliMeasure true false (unitInterval.symm q)
  let K : Kernel (ZMod 2) Bool := Kernel.ofFunOfCountable fun x ↦ if x = 0 then μ₀ else μ₁
  have hM : IsMarkovKernel K := ⟨fun x ↦ by
    change IsProbabilityMeasure (if x = 0 then μ₀ else μ₁); split_ifs <;> infer_instance⟩
  let eqv : Bool ≃ᵐ Bool :=
    ⟨⟨not, not, Bool.not_not, Bool.not_not⟩, fun _ _ ↦ trivial, fun _ _ ↦ trivial⟩
  have hmap : (K 0).map eqv = K 1 := by
    change μ₀.map not = μ₁; rw [map_bernoulliMeasure true false not q]
    simp only [Bool.not_true, Bool.not_false, bernoulliMeasure_def, unitInterval.symm_symm,
      add_comm, μ₁]
  have h0b (b : Bool) : (K 0).real {b} = if b then 1 / 4 else 3 / 4 := by
    change μ₀.real {b} = _; rw [bernoulli_real_singleton]; cases b <;> norm_num [q]
  have h1b (b : Bool) : (K 1).real {b} = if b then 3 / 4 else 1 / 4 := by
    rw [show K 1 = μ₁ by change (if (1 : ZMod 2) = 0 then μ₀ else μ₁) = μ₁; simp,
      bernoulli_real_singleton, unitInterval.coe_symm_eq]; cases b <;> norm_num [q]
  have hval : bmsKernelZ K = √(3 / 16) + √(3 / 16) := by
    rw [bmsKernelZ_eq_integral_of_ac K (ac_count_of_countable _) (ac_count_of_countable _),
      integral_count, Fintype.sum_bool]
    simp only [rnDeriv_count_apply, ← measureReal_def, h0b, h1b]; norm_num
  have hs_pos : 0 < √(3 / 16 : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  have hs_lt : √(3 / 16 : ℝ) < 1 / 2 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  exact ⟨⟨K, hM, eqv, Bool.not_not, hmap⟩, by linarith, by linarith⟩

/-- Explicit asymmetric binary-input Markov kernel on `Bool` (Z-channel) failing `IsBMSKernel`. -/
theorem exists_not_isBMSKernel_bool :
    ∃ W : Kernel (ZMod 2) Bool, IsMarkovKernel W ∧ ¬ IsBMSKernel W := by
  let μ₁ := bernoulliMeasure true false ⟨2⁻¹, by norm_num, by norm_num⟩
  let W : Kernel (ZMod 2) Bool :=
    Kernel.ofFunOfCountable fun x ↦ if x = 0 then Measure.dirac false else μ₁
  have hM : IsMarkovKernel W := ⟨fun x ↦ by
    change IsProbabilityMeasure (if x = 0 then Measure.dirac false else μ₁)
    split_ifs <;> infer_instance⟩
  refine ⟨W, hM, fun ⟨eqv, _, hmap⟩ ↦ ?_⟩
  have hpt := congrArg (fun μ : Measure Bool ↦ μ.real {eqv false}) hmap
  have hlhs : ((W 0).map eqv).real {eqv false} = 1 := by
    change ((Measure.dirac false).map eqv).real {eqv false} = 1
    simp [Measure.map_dirac' eqv.measurable, measureReal_def]
  have hrhs : (W 1).real {eqv false} = 2⁻¹ := by
    rw [show W 1 = μ₁ by change (if (1 : ZMod 2) = 0 then Measure.dirac false else μ₁) = μ₁; simp,
      bernoulli_real_singleton]; cases eqv false <;> norm_num
  rw [hlhs, hrhs] at hpt; norm_num at hpt

end PaperLib.InformationTheory
