/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Units
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.MeasureTheory.Measure.Haar.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import TauCeti.MeasureTheory.Group.TypeTags
public import TauCeti.MeasureTheory.Measure.Haar.MultHaar

import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Algebra.Group.Units

/-!
# Multiplicative Haar measure on the positive real units `ℝ≥0ˣ`

The topological group `ℝ≥0ˣ` of positive real numbers (as units of `ℝ≥0`) is the natural codomain
of the idelic norm on the ideles and idele classes of a global field. Through the exponential
isomorphism `expUnitsEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ`, the standard Lebesgue measure on `ℝ`
pushes forward to the canonical multiplicative Haar measure `posRealMulHaar` (`dt / t`) on `ℝ≥0ˣ`.

Pushing `posRealMulHaar` forward along the real coercion `t ↦ ((t : ℝ≥0) : ℝ)` recovers
`TauCeti.multHaar`. In particular, intervals `[a, b]` with `a ≤ b` in `ℝ≥0ˣ` have measure
`log b - log a`, and `[1, e]` has measure `1`.

## Main definitions

* `MeasureTheory.ModulatedHaar.posRealOfPos`: packages a positive real number as an element of
  `ℝ≥0ˣ`.
* `MeasureTheory.ModulatedHaar.expUnitsEquiv`: the topological group isomorphism
  `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ` given by `Real.exp` and `Real.log`.
* `MeasureTheory.ModulatedHaar.expUnitsHomeomorph`: the underlying homeomorphism `ℝ ≃ₜ ℝ≥0ˣ`.
* `MeasureTheory.ModulatedHaar.posRealMulHaar`: the canonical multiplicative Haar measure `dt / t`
  on `ℝ≥0ˣ`.

## Main results

* `MeasureTheory.ModulatedHaar.instBorelSpacePosRealUnits`: `ℝ≥0ˣ` carries its Borel σ-algebra.
* `MeasureTheory.ModulatedHaar.instIsHaarMeasurePosRealMulHaar`,
  `MeasureTheory.ModulatedHaar.instRegularPosRealMulHaar`,
  `MeasureTheory.ModulatedHaar.instSigmaFinitePosRealMulHaar`,
  `MeasureTheory.ModulatedHaar.instIsInvInvariantPosRealMulHaar`: Haar, regularity, σ-finiteness,
  and inversion-invariance instances for `posRealMulHaar`.
* `MeasureTheory.ModulatedHaar.map_posRealMulHaar_coe`: pushing `posRealMulHaar` forward to `ℝ`
  recovers `TauCeti.multHaar`.
* `MeasureTheory.ModulatedHaar.posRealMulHaar_Icc`,
  `MeasureTheory.ModulatedHaar.posRealMulHaar_Icc_one`,
  `MeasureTheory.ModulatedHaar.posRealMulHaar_Icc_one_expOne`: exact measure formulas on closed
  intervals.
* `MeasureTheory.ModulatedHaar.eq_smul_posRealMulHaar`: uniqueness of left-invariant measures on
  `ℝ≥0ˣ` normalized on `[1, e]`.
* `MeasureTheory.ModulatedHaar.lintegral_posRealMulHaar`,
  `MeasureTheory.ModulatedHaar.integral_posRealMulHaar`: change of variables to additive Lebesgue
  integration on `ℝ`.
-/

public section
noncomputable section

open MeasureTheory Measure Set
open scoped NNReal ENNReal

namespace MeasureTheory.ModulatedHaar

/-! ### Positive real units and the exponential isomorphism -/

/-- Package a positive real number as a unit of `ℝ≥0`. -/
def posRealOfPos {r : ℝ} (hr : 0 < r) : ℝ≥0ˣ :=
  Units.mk0 ⟨r, hr.le⟩ (NNReal.coe_ne_zero.mp hr.ne')

/-- The defining equation of `posRealOfPos`. -/
theorem posRealOfPos_def {r : ℝ} (hr : 0 < r) :
    posRealOfPos hr = Units.mk0 (⟨r, hr.le⟩ : ℝ≥0) (NNReal.coe_ne_zero.mp hr.ne') := by
  rw [posRealOfPos]
  rfl

/-- The underlying real number of `posRealOfPos hr` is `r`. -/
@[simp]
theorem coe_posRealOfPos {r : ℝ} (hr : 0 < r) : ((posRealOfPos hr : ℝ≥0) : ℝ) = r := by
  rw [posRealOfPos]
  rfl

/-- The real value of an element of `ℝ≥0ˣ` is strictly positive. -/
private theorem posReal_coe_pos (t : ℝ≥0ˣ) : 0 < ((t : ℝ≥0) : ℝ) :=
  NNReal.coe_pos.mpr (Units.ne_zero t).bot_lt

/-- The coercion `ℝ≥0ˣ → ℝ` is continuous. -/
@[continuity, fun_prop]
theorem continuous_posReal_coe : Continuous (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
  NNReal.continuous_coe.comp Units.continuous_val

/-- The coercion `ℝ≥0ˣ → ℝ≥0` is a topological embedding. -/
theorem isEmbedding_posReal_val : Topology.IsEmbedding (Units.val : ℝ≥0ˣ → ℝ≥0) := by
  refine Topology.IsEmbedding.mk (Topology.IsInducing.mk ?_) Units.val_injective
  refine le_antisymm ?_ ?_
  · rw [← continuous_iff_le_induced]
    exact Units.continuous_val
  · rw [Units.instTopologicalSpaceUnits, ← continuous_iff_le_induced]
    let _ : TopologicalSpace ℝ≥0ˣ := TopologicalSpace.induced Units.val inferInstance
    have h1 : Continuous (Units.val : ℝ≥0ˣ → ℝ≥0) := continuous_induced_dom
    have h2 : Continuous (fun t : ℝ≥0ˣ ↦ ((t⁻¹ : ℝ≥0ˣ) : ℝ≥0)) := by
      have hfun : (fun t : ℝ≥0ˣ ↦ ((t⁻¹ : ℝ≥0ˣ) : ℝ≥0)) = fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0)⁻¹) := by
        funext t
        exact Units.val_inv_eq_inv_val t
      rw [hfun]
      exact h1.inv₀ fun t ↦ Units.ne_zero t
    exact h1.prodMk (MulOpposite.continuous_op.comp h2)

/-- `ℝ≥0ˣ` is second-countable. -/
instance instSecondCountableTopologyPosRealUnits : SecondCountableTopology ℝ≥0ˣ :=
  isEmbedding_posReal_val.secondCountableTopology

/-- `ℝ≥0ˣ` carries the Borel σ-algebra of its units topology. -/
instance instBorelSpacePosRealUnits : BorelSpace ℝ≥0ˣ where
  measurable_eq := by
    rw [isEmbedding_posReal_val.isInducing.eq_induced, borel_comap]
    exact congrArg (MeasurableSpace.comap Units.val) (BorelSpace.measurable_eq (α := ℝ≥0))

/-- The coercion `ℝ≥0ˣ → ℝ` is measurable. -/
@[fun_prop]
theorem measurable_posReal_coe : Measurable (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) :=
  continuous_posReal_coe.measurable

/-- Order comparison in `ℝ≥0ˣ` coincides with comparison of the underlying real numbers. -/
private theorem posReal_le_iff {a b : ℝ≥0ˣ} : a ≤ b ↔ ((a : ℝ≥0) : ℝ) ≤ ((b : ℝ≥0) : ℝ) :=
  Iff.rfl

/-- Strict order comparison in `ℝ≥0ˣ` coincides with comparison of the underlying real numbers. -/
private theorem posReal_lt_iff {a b : ℝ≥0ˣ} : a < b ↔ ((a : ℝ≥0) : ℝ) < ((b : ℝ≥0) : ℝ) :=
  Iff.rfl

/-- The exponential topological group isomorphism `Multiplicative ℝ ≃ₜ* ℝ≥0ˣ`. -/
def expUnitsEquiv : Multiplicative ℝ ≃ₜ* ℝ≥0ˣ where
  toFun x := posRealOfPos (Real.exp_pos (Multiplicative.toAdd x))
  invFun t := Multiplicative.ofAdd (Real.log ((t : ℝ≥0) : ℝ))
  left_inv x := by
    change Multiplicative.ofAdd
      (Real.log ((posRealOfPos (Real.exp_pos (Multiplicative.toAdd x)) : ℝ≥0) : ℝ)) = x
    rw [coe_posRealOfPos, Real.log_exp]
    rfl
  right_inv t := by
    apply Units.ext
    apply NNReal.eq
    change ((posRealOfPos (Real.exp_pos (Real.log ((t : ℝ≥0) : ℝ))) : ℝ≥0) : ℝ) = ((t : ℝ≥0) : ℝ)
    rw [coe_posRealOfPos]
    exact Real.exp_log (posReal_coe_pos t)
  map_mul' x y := by
    apply Units.ext
    apply NNReal.eq
    change ((posRealOfPos (Real.exp_pos (Multiplicative.toAdd x + Multiplicative.toAdd y)) :
        ℝ≥0) : ℝ) =
      ((posRealOfPos (Real.exp_pos (Multiplicative.toAdd x)) : ℝ≥0) : ℝ) *
      ((posRealOfPos (Real.exp_pos (Multiplicative.toAdd y)) : ℝ≥0) : ℝ)
    rw [coe_posRealOfPos, coe_posRealOfPos, coe_posRealOfPos]
    exact Real.exp_add _ _
  continuous_toFun := by
    have hval : Continuous (fun x : Multiplicative ℝ ↦
        (⟨Real.exp (Multiplicative.toAdd x), (Real.exp_pos _).le⟩ : ℝ≥0)) :=
      Continuous.subtype_mk (Real.continuous_exp.comp continuous_id) _
    have hinv : Continuous (fun x : Multiplicative ℝ ↦
        ((posRealOfPos (Real.exp_pos (Multiplicative.toAdd x)))⁻¹ : ℝ≥0)) := by
      have h : (fun x : Multiplicative ℝ ↦
          ((posRealOfPos (Real.exp_pos (Multiplicative.toAdd x)))⁻¹ : ℝ≥0)) =
          fun x ↦ (⟨Real.exp (-(Multiplicative.toAdd x)), (Real.exp_pos _).le⟩ : ℝ≥0) := by
        funext x
        apply NNReal.eq
        rw [NNReal.coe_inv, coe_posRealOfPos]
        exact (Real.exp_neg _).symm
      rw [h]
      exact Continuous.subtype_mk (Real.continuous_exp.comp continuous_neg) _
    exact Units.continuous_iff.mpr ⟨hval, hinv⟩
  continuous_invFun :=
    continuous_iff_continuousAt.mpr fun t ↦
      ContinuousAt.comp (f := fun u : ℝ≥0ˣ ↦ ((u : ℝ≥0) : ℝ)) (g := Real.log)
        (Real.continuousAt_log (posReal_coe_pos t).ne')
        (continuous_posReal_coe.continuousAt (x := t))

/-- The underlying real value of `expUnitsEquiv x` is `Real.exp (Multiplicative.toAdd x)`. -/
@[simp]
theorem coe_expUnitsEquiv_apply (x : Multiplicative ℝ) :
    ((expUnitsEquiv x : ℝ≥0) : ℝ) = Real.exp (Multiplicative.toAdd x) :=
  coe_posRealOfPos (Real.exp_pos (Multiplicative.toAdd x))

/-- The inverse of `expUnitsEquiv` takes the real logarithm. -/
@[simp]
theorem expUnitsEquiv_symm_apply (t : ℝ≥0ˣ) :
    Multiplicative.toAdd (expUnitsEquiv.symm t) = Real.log ((t : ℝ≥0) : ℝ) := by
  rw [expUnitsEquiv]
  rfl

/-- The exponential isomorphism preserves order. -/
theorem expUnitsEquiv_le_iff {x y : Multiplicative ℝ} :
    expUnitsEquiv x ≤ expUnitsEquiv y ↔ Multiplicative.toAdd x ≤ Multiplicative.toAdd y := by
  rw [posReal_le_iff, coe_expUnitsEquiv_apply, coe_expUnitsEquiv_apply, Real.exp_le_exp]

/-- The exponential map `ℝ ≃ₜ ℝ≥0ˣ` as a homeomorphism. -/
def expUnitsHomeomorph : ℝ ≃ₜ ℝ≥0ˣ where
  toFun x := expUnitsEquiv (Multiplicative.ofAdd x)
  invFun t := Multiplicative.toAdd (expUnitsEquiv.symm t)
  left_inv x := by
    change Multiplicative.toAdd (expUnitsEquiv.symm (expUnitsEquiv (Multiplicative.ofAdd x))) = x
    rw [expUnitsEquiv.symm_apply_apply]
    rfl
  right_inv t := expUnitsEquiv.apply_symm_apply t
  continuous_toFun := expUnitsEquiv.continuous
  continuous_invFun := expUnitsEquiv.symm.continuous

/-- The evaluation formula for `expUnitsHomeomorph`. -/
@[simp]
theorem expUnitsHomeomorph_apply (x : ℝ) :
    expUnitsHomeomorph x = expUnitsEquiv (Multiplicative.ofAdd x) := by
  rw [expUnitsHomeomorph]
  rfl

/-- The real value of `expUnitsHomeomorph x` is `Real.exp x`. -/
theorem coe_expUnitsHomeomorph_apply (x : ℝ) :
    ((expUnitsHomeomorph x : ℝ≥0) : ℝ) = Real.exp x := by
  rw [expUnitsHomeomorph_apply, coe_expUnitsEquiv_apply]
  rfl

/-- The inverse evaluation formula for `expUnitsHomeomorph`. -/
@[simp]
theorem expUnitsHomeomorph_symm_apply (t : ℝ≥0ˣ) :
    expUnitsHomeomorph.symm t = Real.log ((t : ℝ≥0) : ℝ) := by
  rw [expUnitsHomeomorph]
  exact expUnitsEquiv_symm_apply t

/-- The Euler constant `e` as an element of `ℝ≥0ˣ`. -/
def expOneUnits : ℝ≥0ˣ :=
  expUnitsHomeomorph 1

/-- The defining equation of `expOneUnits`. -/
theorem expOneUnits_def : expOneUnits = expUnitsHomeomorph 1 := by
  rw [expOneUnits]

/-- The real value of `expOneUnits` is `Real.exp 1`. -/
@[simp]
theorem coe_expOneUnits : ((expOneUnits : ℝ≥0) : ℝ) = Real.exp 1 := by
  rw [expOneUnits_def, coe_expUnitsHomeomorph_apply]

/-- `1 ≤ expOneUnits` in `ℝ≥0ˣ`. -/
theorem one_le_expOneUnits : (1 : ℝ≥0ˣ) ≤ expOneUnits := by
  rw [posReal_le_iff, Units.val_one, NNReal.coe_one, coe_expOneUnits]
  exact Real.one_le_exp zero_le_one

/-! ### The multiplicative Haar measure `dt / t` on `ℝ≥0ˣ` -/

/-- The canonical multiplicative Haar measure `dt / t` on `ℝ≥0ˣ`, defined as the pushforward of
Lebesgue measure on `ℝ` under the exponential isomorphism `expUnitsEquiv`. -/
def posRealMulHaar : Measure ℝ≥0ˣ :=
  Measure.map expUnitsHomeomorph volume

/-- The defining formula of `posRealMulHaar`. -/
theorem posRealMulHaar_def :
    posRealMulHaar = Measure.map expUnitsHomeomorph volume := by
  rw [posRealMulHaar]

/-- The exponential map `ℝ → ℝ≥0ˣ` is measure-preserving from Lebesgue measure to
`posRealMulHaar`. -/
theorem measurePreserving_expUnitsHomeomorph :
    MeasurePreserving expUnitsHomeomorph volume posRealMulHaar where
  measurable := expUnitsHomeomorph.continuous.measurable
  map_eq := posRealMulHaar_def.symm

/-- The logarithm map `ℝ≥0ˣ → ℝ` is measure-preserving from `posRealMulHaar` to Lebesgue
measure. -/
theorem measurePreserving_expUnitsHomeomorph_symm :
    MeasurePreserving expUnitsHomeomorph.symm posRealMulHaar volume :=
  measurePreserving_expUnitsHomeomorph.symm expUnitsHomeomorph.toMeasurableEquiv

/-- `posRealMulHaar` is a Haar measure on the locally compact abelian group `ℝ≥0ˣ`. -/
instance instIsHaarMeasurePosRealMulHaar : IsHaarMeasure posRealMulHaar := by
  let μM : Measure (Multiplicative ℝ) := (volume : Measure ℝ)
  have _ : IsHaarMeasure μM := TauCeti.instIsHaarMeasureMultiplicative (volume : Measure ℝ)
  have h : posRealMulHaar = Measure.map expUnitsEquiv μM := by
    rw [posRealMulHaar_def]
    rfl
  rw [h]
  exact expUnitsEquiv.isHaarMeasure_map μM

/-- `posRealMulHaar` is σ-finite. -/
instance instSigmaFinitePosRealMulHaar : SigmaFinite posRealMulHaar :=
  inferInstance

/-- `posRealMulHaar` is regular. -/
instance instRegularPosRealMulHaar : Regular posRealMulHaar :=
  inferInstance

/-- `posRealMulHaar` is invariant under inversion `t ↦ t⁻¹`. -/
instance instIsInvInvariantPosRealMulHaar : IsInvInvariant posRealMulHaar where
  inv_eq_self := by
    have hcomp : Inv.inv ∘ expUnitsHomeomorph = expUnitsHomeomorph ∘ Neg.neg := by
      funext x
      apply Units.ext
      apply NNReal.eq
      simp only [Function.comp_apply, Units.val_inv_eq_inv_val, NNReal.coe_inv,
        coe_expUnitsHomeomorph_apply]
      exact (Real.exp_neg x).symm
    change posRealMulHaar.map Inv.inv = posRealMulHaar
    rw [posRealMulHaar_def,
      Measure.map_map measurable_inv expUnitsHomeomorph.continuous.measurable, hcomp,
      ← Measure.map_map expUnitsHomeomorph.continuous.measurable measurable_neg, map_neg_eq_self]

/-! ### Bridge to `TauCeti.multHaar` -/

/-- Pushing `posRealMulHaar` forward to `ℝ` along the coercion recovers `TauCeti.multHaar`. -/
theorem map_posRealMulHaar_coe :
    posRealMulHaar.map (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) = TauCeti.multHaar := by
  rw [posRealMulHaar_def,
    Measure.map_map measurable_posReal_coe expUnitsHomeomorph.continuous.measurable]
  have hcomp : (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ∘ expUnitsHomeomorph = Real.exp := by
    funext x
    exact coe_expUnitsHomeomorph_apply x
  rw [hcomp]
  exact TauCeti.map_volume_exp

/-- The coercion `ℝ≥0ˣ → ℝ` is measure-preserving from `posRealMulHaar` to `TauCeti.multHaar`. -/
theorem measurePreserving_posRealMulHaar_coe :
    MeasurePreserving (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) posRealMulHaar TauCeti.multHaar where
  measurable := measurable_posReal_coe
  map_eq := map_posRealMulHaar_coe

/-! ### Measures of closed intervals and uniqueness -/

/-- Closed intervals `Set.Icc a b` in `ℝ≥0ˣ` are compact. -/
theorem isCompact_posReal_Icc (a b : ℝ≥0ˣ) : IsCompact (Set.Icc a b) := by
  have hpre : Set.Icc a b =
      expUnitsHomeomorph '' Set.Icc (Real.log ((a : ℝ≥0) : ℝ)) (Real.log ((b : ℝ≥0) : ℝ)) := by
    ext t
    constructor
    · rintro ⟨hat, htb⟩
      refine ⟨Real.log ((t : ℝ≥0) : ℝ), ⟨?_, ?_⟩, ?_⟩
      · exact Real.log_le_log (posReal_coe_pos a) hat
      · exact Real.log_le_log (posReal_coe_pos t) htb
      · exact expUnitsHomeomorph.apply_symm_apply t
    · rintro ⟨x, ⟨hax, hxb⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · rw [posReal_le_iff, coe_expUnitsHomeomorph_apply,
          ← Real.log_le_iff_le_exp (posReal_coe_pos a)]
        exact hax
      · rw [posReal_le_iff, coe_expUnitsHomeomorph_apply,
          ← Real.le_log_iff_exp_le (posReal_coe_pos b)]
        exact hxb
  rw [hpre]
  exact isCompact_Icc.image expUnitsHomeomorph.continuous

/-- Closed intervals `Set.Icc a b` in `ℝ≥0ˣ` are measurable. -/
theorem measurableSet_posReal_Icc (a b : ℝ≥0ˣ) : MeasurableSet (Set.Icc a b) :=
  (isCompact_posReal_Icc a b).measurableSet

/-- The preimage of a closed interval `[a, b]` (`0 < a`) in `ℝ≥0ˣ` is compact. -/
theorem isCompact_preimage_coe_Icc {a b : ℝ} (ha : 0 < a) :
    IsCompact ((fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ⁻¹' Set.Icc a b) := by
  by_cases hab : a ≤ b
  · have hb : 0 < b := ha.trans_le hab
    have heq : (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ⁻¹' Set.Icc a b =
        Set.Icc (posRealOfPos ha) (posRealOfPos hb) := by
      ext t
      simp only [mem_preimage, mem_Icc, posReal_le_iff, coe_posRealOfPos]
    rw [heq]
    exact isCompact_posReal_Icc _ _
  · have hempty : (fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ⁻¹' Set.Icc a b = ∅ := by
      ext t
      simp only [mem_preimage, mem_Icc, mem_empty_iff_false, iff_false, not_and, not_le]
      intro h
      exact (lt_of_not_ge hab).trans_le h
    rw [hempty]
    exact isCompact_empty

/-- The preimage of a closed interval `[a, b]` in `ℝ≥0ˣ` is measurable. -/
theorem measurableSet_preimage_coe_Icc (a b : ℝ) :
    MeasurableSet ((fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ⁻¹' Set.Icc a b) :=
  measurableSet_Icc.preimage measurable_posReal_coe

/-- For `a, b` in `ℝ≥0ˣ`, the `posRealMulHaar`-measure of `[a, b]` is
`ENNReal.ofReal (log b - log a)`. -/
theorem posRealMulHaar_Icc (a b : ℝ≥0ˣ) :
    posRealMulHaar (Set.Icc a b) =
      ENNReal.ofReal (Real.log ((b : ℝ≥0) : ℝ) - Real.log ((a : ℝ≥0) : ℝ)) := by
  have hpre : expUnitsHomeomorph ⁻¹' Set.Icc a b =
      Set.Icc (Real.log ((a : ℝ≥0) : ℝ)) (Real.log ((b : ℝ≥0) : ℝ)) := by
    ext x
    simp only [mem_preimage, mem_Icc, posReal_le_iff, coe_expUnitsHomeomorph_apply,
      Real.log_le_iff_le_exp (posReal_coe_pos a), Real.le_log_iff_exp_le (posReal_coe_pos b)]
  rw [posRealMulHaar_def,
    Measure.map_apply expUnitsHomeomorph.continuous.measurable (measurableSet_posReal_Icc a b),
    hpre, Real.volume_Icc]

/-- For `T` in `ℝ≥0ˣ`, the `posRealMulHaar`-measure of `[1, T]` is `ENNReal.ofReal (log T)`. -/
theorem posRealMulHaar_Icc_one (T : ℝ≥0ˣ) :
    posRealMulHaar (Set.Icc 1 T) = ENNReal.ofReal (Real.log ((T : ℝ≥0) : ℝ)) := by
  rw [posRealMulHaar_Icc 1 T, Units.val_one, NNReal.coe_one, Real.log_one, sub_zero]

/-- The interval `[1, e]` in `ℝ≥0ˣ` has `posRealMulHaar`-measure `1`. -/
@[simp]
theorem posRealMulHaar_Icc_one_expOne : posRealMulHaar (Set.Icc 1 expOneUnits) = 1 := by
  rw [posRealMulHaar_Icc_one expOneUnits, coe_expOneUnits, Real.log_exp, ENNReal.ofReal_one]

/-- For `0 < a ≤ b`, the preimage of `[a, b]` in `ℝ≥0ˣ` has measure `log b - log a`. -/
theorem posRealMulHaar_preimage_Icc {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    posRealMulHaar ((fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ⁻¹' Set.Icc a b) =
      ENNReal.ofReal (Real.log b - Real.log a) := by
  rw [← Measure.map_apply measurable_posReal_coe measurableSet_Icc, map_posRealMulHaar_coe,
    TauCeti.multHaar_Icc ha hab]

/-- For `1 ≤ T`, the preimage of `[1, T]` in `ℝ≥0ˣ` has measure `log T`. -/
theorem posRealMulHaar_preimage_Icc_one {T : ℝ} (hT : 1 ≤ T) :
    posRealMulHaar ((fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ⁻¹' Set.Icc 1 T) =
      ENNReal.ofReal (Real.log T) := by
  rw [posRealMulHaar_preimage_Icc one_pos hT, Real.log_one, sub_zero]

/-- The preimage of `[1, e]` in `ℝ≥0ˣ` has measure `1`. -/
@[simp]
theorem posRealMulHaar_preimage_Icc_one_exp_one :
    posRealMulHaar ((fun t : ℝ≥0ˣ ↦ ((t : ℝ≥0) : ℝ)) ⁻¹' Set.Icc 1 (Real.exp 1)) = 1 := by
  rw [posRealMulHaar_preimage_Icc_one (Real.one_le_exp zero_le_one), Real.log_exp,
    ENNReal.ofReal_one]

/-- **Uniqueness of `posRealMulHaar`.** Every left-invariant measure on `ℝ≥0ˣ` that is finite on
compacts is its mass on `[1, e]` times `posRealMulHaar`. -/
theorem eq_smul_posRealMulHaar (μ : Measure ℝ≥0ˣ) [μ.IsMulLeftInvariant]
    [IsFiniteMeasureOnCompacts μ] :
    μ = μ (Set.Icc 1 expOneUnits) • posRealMulHaar := by
  have h := isMulLeftInvariant_eq_smul μ posRealMulHaar
  have hc : μ (Set.Icc 1 expOneUnits) = (haarScalarFactor μ posRealMulHaar : ℝ≥0∞) := by
    conv_lhs => rw [h]
    simp [posRealMulHaar_Icc_one_expOne]
  rw [hc]
  exact h

/-! ### Integration formulas -/

/-- Lebesgue integration against `posRealMulHaar` pulls back to additive Lebesgue integration on
`ℝ` along `expUnitsHomeomorph`. -/
theorem lintegral_posRealMulHaar (f : ℝ≥0ˣ → ℝ≥0∞) :
    ∫⁻ t, f t ∂posRealMulHaar = ∫⁻ x : ℝ, f (expUnitsHomeomorph x) := by
  rw [← measurePreserving_expUnitsHomeomorph.lintegral_comp_emb
    expUnitsHomeomorph.measurableEmbedding]

/-- Bochner integration against `posRealMulHaar` pulls back to additive Lebesgue integration on `ℝ`
along `expUnitsHomeomorph`. -/
theorem integral_posRealMulHaar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : ℝ≥0ˣ → E) :
    ∫ t, f t ∂posRealMulHaar = ∫ x : ℝ, f (expUnitsHomeomorph x) := by
  rw [← measurePreserving_expUnitsHomeomorph.integral_comp
    expUnitsHomeomorph.measurableEmbedding]

end MeasureTheory.ModulatedHaar
