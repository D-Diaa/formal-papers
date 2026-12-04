/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Variational.EulerLagrange
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Taylor
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Second Variation, Open-Domain Variations, and Third-Variation Saddle Tests

Open-domain variational calculus on `[a, b] ⊆ ℝ` (`a < b`) for scalar 1D Lagrangians
`L : ℝ × ℝ × ℝ → ℝ` smooth on an open subset `U ⊆ ℝ × ℝ × ℝ` containing the curve's 1-jet
`x ↦ (x, u x, derivWithin u (Icc a b) x)`, built on `PaperLib.Analysis.Variational.EulerLagrange`
and `TauCeti.Analysis.Calculus.DerivativeTest`.

## Main declarations

* `VariationalCalculus.secondVariation`, `VariationalCalculus.secondVariation_def`,
  `VariationalCalculus.secondVariation_same`,
  `VariationalCalculus.secondVariation_zero_right`,
  `VariationalCalculus.secondVariation_smul_right`,
  `VariationalCalculus.secondVariation_neg_right`: second variation quadratic form.
* `VariationalCalculus.partialX`, `VariationalCalculus.partialU`, `VariationalCalculus.partialV`,
  `VariationalCalculus.HasPartialDerivsUVOn`,
  `VariationalCalculus.HasPartialDerivsOn`, `VariationalCalculus.HasSecondPartialDerivsUVOn`,
  `VariationalCalculus.HasSecondPartialDerivsUVOn.of_mixed`, `ContDiffOn.hasPartialDerivsOn`,
  `ContDiffOn.hasPartialDerivsUVOn`, `ContDiffOn.hasSecondPartialDerivsUVOn`: open-domain partials.
* `VariationalCalculus.exists_pos_forall_mem_Ioo_hasDerivAt_intervalAction_on`,
  `VariationalCalculus.hasDerivAt_intervalAction_on`,
  `VariationalCalculus.contDiffAt_intervalAction_two_on`,
  `VariationalCalculus.deriv_deriv_intervalAction_on`,
  `VariationalCalculus.iteratedDeriv_two_intervalAction_on`,
  `VariationalCalculus.hasDerivAt_intervalAction_of_contDiffOn`,
  `VariationalCalculus.iteratedDeriv_two_intervalAction_of_contDiffOn`: first and second variation
  formulas.
* `VariationalCalculus.eventually_intervalAction_lt_of_secondVariation_pos`,
  `VariationalCalculus.eventually_intervalAction_gt_of_secondVariation_neg`,
  `VariationalCalculus.eventually_intervalAction_lt_of_secondVariation_pos_of_contDiffOn`,
  `VariationalCalculus.eventually_intervalAction_gt_of_secondVariation_neg_of_contDiffOn`:
  extremum tests.
* `VariationalCalculus.contDiffAt_intervalAction_of_contDiffOn`,
  `VariationalCalculus.iteratedDeriv_intervalAction_of_contDiffOn`,
  `VariationalCalculus.iteratedDeriv_three_intervalAction_on`,
  `VariationalCalculus.exists_lt_and_gt_of_deriv_eq_zero_of_iteratedDeriv_three_ne_zero`,
  `VariationalCalculus.not_isLocalExtr_of_deriv_eq_zero_of_iteratedDeriv_three_ne_zero`,
  `VariationalCalculus.not_isLocalExtr_intervalAction_of_thirdVariation_ne_zero`: higher
  variations and saddles.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Set
open scoped ContDiff InnerProductSpace Interval Topology

open TauCeti

namespace VariationalCalculus

/-! ### 1. Second Variation Functional -/

section SecondVariationDefs

/-- The **second variation** of a scalar 1D Lagrangian with second-order partial derivatives
`Luu, Luv, Lvv : ℝ × ℝ × ℝ → ℝ` at a curve `u : ℝ → ℝ` in direction `h : ℝ → ℝ` on `[a, b]`. -/
def secondVariation (Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ) (u h : ℝ → ℝ) (a b : ℝ) : ℝ :=
  ∫ x in a..b,
    (Luu (x, u x, derivWithin u (Icc a b) x) * (h x) ^ 2 +
      2 * Luv (x, u x, derivWithin u (Icc a b) x) * (h x * derivWithin h (Icc a b) x) +
      Lvv (x, u x, derivWithin u (Icc a b) x) * (derivWithin h (Icc a b) x) ^ 2)

/-- Defining interval-integral formula for `VariationalCalculus.secondVariation`. -/
theorem secondVariation_def (Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ) (u h : ℝ → ℝ) (a b : ℝ) :
    secondVariation Luu Luv Lvv u h a b =
      ∫ x in a..b,
        (Luu (x, u x, derivWithin u (Icc a b) x) * (h x) ^ 2 +
          2 * Luv (x, u x, derivWithin u (Icc a b) x) * (h x * derivWithin h (Icc a b) x) +
          Lvv (x, u x, derivWithin u (Icc a b) x) * (derivWithin h (Icc a b) x) ^ 2) := by
  rw [secondVariation]

/-- The second variation over a degenerate interval `[a, a]` vanishes. -/
@[simp, grind =]
theorem secondVariation_same (Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ) (u h : ℝ → ℝ) (a : ℝ) :
    secondVariation Luu Luv Lvv u h a a = 0 := by
  rw [secondVariation_def, intervalIntegral.integral_same]

/-- The second variation in the identically zero direction `0` vanishes. -/
@[simp, grind =]
theorem secondVariation_zero_right (Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ) (u : ℝ → ℝ) (a b : ℝ) :
    secondVariation Luu Luv Lvv u 0 a b = 0 := by
  simp [secondVariation_def]

/-- Quadratic scaling of `VariationalCalculus.secondVariation` under scalar multiplication of the
direction
`h`. -/
@[simp, grind =]
theorem secondVariation_smul_right (Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ) (u : ℝ → ℝ) (c : ℝ)
    (h : ℝ → ℝ) (a b : ℝ) :
    secondVariation Luu Luv Lvv u (c • h) a b = c ^ 2 * secondVariation Luu Luv Lvv u h a b := by
  rw [secondVariation_def, secondVariation_def, ← intervalIntegral.integral_const_mul]
  refine intervalIntegral.integral_congr fun x _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, derivWithin_const_smul_field]
  ring

/-- Sign invariance of `VariationalCalculus.secondVariation` under negation of the direction `h`. -/
@[simp, grind =]
theorem secondVariation_neg_right (Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ) (u h : ℝ → ℝ) (a b : ℝ) :
    secondVariation Luu Luv Lvv u (-h) a b = secondVariation Luu Luv Lvv u h a b := by
  have hneg : (-h : ℝ → ℝ) = (-1 : ℝ) • h := by ext x; simp
  rw [hneg, secondVariation_smul_right]
  norm_num

end SecondVariationDefs

/-! ### 2. Open-Domain Partial Derivatives and `ContDiffOn` Bridges -/

section OpenDomainPartials

/-- Partial derivative of `L : ℝ × ℝ × ℝ → ℝ` with respect to the first coordinate `x`. -/
def partialX (L : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun x ↦ L (x, z.2.1, z.2.2)) z.1

/-- Partial derivative of `L : ℝ × ℝ × ℝ → ℝ` with respect to the second coordinate `u`. -/
def partialU (L : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun q ↦ L (z.1, q, z.2.2)) z.2.1

/-- Partial derivative of `L : ℝ × ℝ × ℝ → ℝ` with respect to the third coordinate `v`. -/
def partialV (L : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) : ℝ :=
  deriv (fun v ↦ L (z.1, z.2.1, v)) z.2.2

/-- Definitional unfolding of `VariationalCalculus.partialX`. -/
theorem partialX_def (L : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    partialX L z = deriv (fun x ↦ L (x, z.2.1, z.2.2)) z.1 := by
  rw [partialX]

/-- Definitional unfolding of `VariationalCalculus.partialU`. -/
theorem partialU_def (L : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    partialU L z = deriv (fun q ↦ L (z.1, q, z.2.2)) z.2.1 := by
  rw [partialU]

/-- Definitional unfolding of `VariationalCalculus.partialV`. -/
theorem partialV_def (L : ℝ × ℝ × ℝ → ℝ) (z : ℝ × ℝ × ℝ) :
    partialV L z = deriv (fun v ↦ L (z.1, z.2.1, v)) z.2.2 := by
  rw [partialV]

@[simp] theorem partialX_const (c : ℝ) (z : ℝ × ℝ × ℝ) : partialX (fun _ ↦ c) z = 0 := by
  simp [partialX_def]

@[simp] theorem partialU_const (c : ℝ) (z : ℝ × ℝ × ℝ) : partialU (fun _ ↦ c) z = 0 := by
  simp [partialU_def]

@[simp] theorem partialV_const (c : ℝ) (z : ℝ × ℝ × ℝ) : partialV (fun _ ↦ c) z = 0 := by
  simp [partialV_def]

/-- `L : ℝ × ℝ × ℝ → ℝ` is continuous on `U` and admits continuous first partial derivatives
`(Lu, Lv)` in the `(u, v)` coordinates on `U`. -/
def HasPartialDerivsUVOn (L Lu Lv : ℝ × ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ × ℝ)) : Prop :=
  ContinuousOn L U ∧ ContinuousOn Lu U ∧ ContinuousOn Lv U ∧
    ∀ z ∈ U, HasFDerivAt (fun p : ℝ × ℝ ↦ L (z.1, p.1, p.2))
      (Lu z • fst ℝ ℝ ℝ + Lv z • snd ℝ ℝ ℝ) (z.2.1, z.2.2)

/-- Definitional unfolding of `VariationalCalculus.HasPartialDerivsUVOn`. -/
theorem hasPartialDerivsUVOn_def (L Lu Lv : ℝ × ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ × ℝ)) :
    HasPartialDerivsUVOn L Lu Lv U ↔
      ContinuousOn L U ∧ ContinuousOn Lu U ∧ ContinuousOn Lv U ∧
        ∀ z ∈ U, HasFDerivAt (fun p : ℝ × ℝ ↦ L (z.1, p.1, p.2))
          (Lu z • fst ℝ ℝ ℝ + Lv z • snd ℝ ℝ ℝ) (z.2.1, z.2.2) := by
  rw [HasPartialDerivsUVOn]

/-- Equivalence characterization of `VariationalCalculus.HasPartialDerivsUVOn`. -/
@[simp, grind =]
theorem hasPartialDerivsUVOn_iff (L Lu Lv : ℝ × ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ × ℝ)) :
    HasPartialDerivsUVOn L Lu Lv U ↔
      ContinuousOn L U ∧ ContinuousOn Lu U ∧ ContinuousOn Lv U ∧
        ∀ z ∈ U, HasFDerivAt (fun p : ℝ × ℝ ↦ L (z.1, p.1, p.2))
          (Lu z • fst ℝ ℝ ℝ + Lv z • snd ℝ ℝ ℝ) (z.2.1, z.2.2) := by
  rw [HasPartialDerivsUVOn]

/-- Congruence of `VariationalCalculus.HasPartialDerivsUVOn` for partial-derivative functions
agreeing on
`U`. -/
theorem HasPartialDerivsUVOn.congr {L Lu Lv Lu' Lv' : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (h : HasPartialDerivsUVOn L Lu Lv U) (hLu : EqOn Lu Lu' U) (hLv : EqOn Lv Lv' U) :
    HasPartialDerivsUVOn L Lu' Lv' U := by
  rw [hasPartialDerivsUVOn_def] at h ⊢
  refine ⟨h.1, h.2.1.congr fun _ hz ↦ (hLu hz).symm, h.2.2.1.congr fun _ hz ↦ (hLv hz).symm,
    fun z hz ↦ ?_⟩
  simpa only [hLu hz, hLv hz] using h.2.2.2 z hz

/-- `L : ℝ × ℝ × ℝ → ℝ` has continuous partial derivatives `(Lx, Lu, Lv)` in all three
coordinates `(x, u, v)` on `U`. -/
def HasPartialDerivsOn (L Lx Lu Lv : ℝ × ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ × ℝ)) : Prop :=
  ContinuousOn Lx U ∧ ContinuousOn Lu U ∧ ContinuousOn Lv U ∧
    ∀ z ∈ U, HasFDerivAt L
      (Lx z • fst ℝ ℝ (ℝ × ℝ) + Lu z • (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)) +
        Lv z • (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) z

/-- Definitional unfolding of `VariationalCalculus.HasPartialDerivsOn`. -/
theorem hasPartialDerivsOn_def (L Lx Lu Lv : ℝ × ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ × ℝ)) :
    HasPartialDerivsOn L Lx Lu Lv U ↔
      ContinuousOn Lx U ∧ ContinuousOn Lu U ∧ ContinuousOn Lv U ∧
        ∀ z ∈ U, HasFDerivAt L
          (Lx z • fst ℝ ℝ (ℝ × ℝ) + Lu z • (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)) +
            Lv z • (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) z := by
  rw [HasPartialDerivsOn]

/-- Equivalence characterization of `VariationalCalculus.HasPartialDerivsOn`. -/
@[simp, grind =]
theorem hasPartialDerivsOn_iff (L Lx Lu Lv : ℝ × ℝ × ℝ → ℝ) (U : Set (ℝ × ℝ × ℝ)) :
    HasPartialDerivsOn L Lx Lu Lv U ↔
      ContinuousOn Lx U ∧ ContinuousOn Lu U ∧ ContinuousOn Lv U ∧
        ∀ z ∈ U, HasFDerivAt L
          (Lx z • fst ℝ ℝ (ℝ × ℝ) + Lu z • (fst ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ)) +
            Lv z • (snd ℝ ℝ ℝ).comp (snd ℝ ℝ (ℝ × ℝ))) z := by
  rw [HasPartialDerivsOn]

/-- Every `L` satisfying `HasPartialDerivsOn L Lx Lu Lv U` is continuous on `U`. -/
theorem HasPartialDerivsOn.continuousOn {L Lx Lu Lv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (h : HasPartialDerivsOn L Lx Lu Lv U) : ContinuousOn L U := by
  rw [hasPartialDerivsOn_def] at h
  exact fun z hz ↦ (h.2.2.2 z hz).continuousAt.continuousWithinAt

/-- Full differentiability `(Lx, Lu, Lv)` on `U` implies `(u, v)`-differentiability `(Lu, Lv)` on
`U`. -/
theorem HasPartialDerivsOn.hasPartialDerivsUVOn {L Lx Lu Lv : ℝ × ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ × ℝ)} (h : HasPartialDerivsOn L Lx Lu Lv U) :
    HasPartialDerivsUVOn L Lu Lv U := by
  have hc := h.continuousOn
  rw [hasPartialDerivsOn_def] at h
  rw [hasPartialDerivsUVOn_def]
  refine ⟨hc, h.2.1, h.2.2.1, fun z hz ↦ ?_⟩
  have hslice : HasFDerivAt (fun p : ℝ × ℝ ↦ (z.1, p.1, p.2))
      (inr ℝ ℝ (ℝ × ℝ)) (z.2.1, z.2.2) :=
    hasFDerivAt_prodMk_right z.1 (z.2.1, z.2.2)
  refine ((h.2.2.2 z hz).comp (z.2.1, z.2.2) hslice).congr_fderiv ?_
  refine ContinuousLinearMap.ext fun p ↦ ?_
  simp

/-- Congruence of `VariationalCalculus.HasPartialDerivsOn`. -/
theorem HasPartialDerivsOn.congr {L Lx Lu Lv Lx' Lu' Lv' : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (h : HasPartialDerivsOn L Lx Lu Lv U) (hLx : EqOn Lx Lx' U) (hLu : EqOn Lu Lu' U)
    (hLv : EqOn Lv Lv' U) : HasPartialDerivsOn L Lx' Lu' Lv' U := by
  rw [hasPartialDerivsOn_def] at h ⊢
  refine ⟨h.1.congr fun _ hz ↦ (hLx hz).symm, h.2.1.congr fun _ hz ↦ (hLu hz).symm,
    h.2.2.1.congr fun _ hz ↦ (hLv hz).symm, fun z hz ↦ ?_⟩
  simpa only [hLx hz, hLu hz, hLv hz] using h.2.2.2 z hz

/-- `L : ℝ × ℝ × ℝ → ℝ` admits continuous first and second `(u, v)`-partial derivatives
`(Lu, Lv)` and `(Luu, Luv, Lvv)` on `U`. -/
def HasSecondPartialDerivsUVOn (L Lu Lv Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ × ℝ)) : Prop :=
  HasPartialDerivsUVOn L Lu Lv U ∧
    HasPartialDerivsUVOn Lu Luu Luv U ∧
    HasPartialDerivsUVOn Lv Luv Lvv U

/-- Definitional unfolding of `VariationalCalculus.HasSecondPartialDerivsUVOn`. -/
theorem hasSecondPartialDerivsUVOn_def (L Lu Lv Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ × ℝ)) :
    HasSecondPartialDerivsUVOn L Lu Lv Luu Luv Lvv U ↔
      HasPartialDerivsUVOn L Lu Lv U ∧
        HasPartialDerivsUVOn Lu Luu Luv U ∧
        HasPartialDerivsUVOn Lv Luv Lvv U := by
  rw [HasSecondPartialDerivsUVOn]

/-- Equivalence characterization of `VariationalCalculus.HasSecondPartialDerivsUVOn`. -/
@[simp, grind =]
theorem hasSecondPartialDerivsUVOn_iff (L Lu Lv Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ)
    (U : Set (ℝ × ℝ × ℝ)) :
    HasSecondPartialDerivsUVOn L Lu Lv Luu Luv Lvv U ↔
      HasPartialDerivsUVOn L Lu Lv U ∧
        HasPartialDerivsUVOn Lu Luu Luv U ∧
        HasPartialDerivsUVOn Lv Luv Lvv U := by
  rw [HasSecondPartialDerivsUVOn]

/-- Mixed-partial symmetry on an open set `U`: if `Lu` has `(u, v)`-partials `(Luu, Luv)` and `Lv`
has `(u, v)`-partials `(Lvu, Lvv)` on open `U`, then `Lvu = Luv` on `U` by Schwarz symmetry,
yielding `VariationalCalculus.HasSecondPartialDerivsUVOn`. -/
theorem HasSecondPartialDerivsUVOn.of_mixed {L Lu Lv Luu Luv Lvu Lvv : ℝ × ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (hL : HasPartialDerivsUVOn L Lu Lv U)
    (hLu : HasPartialDerivsUVOn Lu Luu Luv U) (hLv : HasPartialDerivsUVOn Lv Lvu Lvv U) :
    HasSecondPartialDerivsUVOn L Lu Lv Luu Luv Lvv U := by
  rw [hasPartialDerivsUVOn_def] at hL hLu hLv
  have hsymm : ∀ z ∈ U, Lvu z = Luv z := fun z hz ↦ by
    let S : Set (ℝ × ℝ) := {p : ℝ × ℝ | (z.1, p.1, p.2) ∈ U}
    have hS : IsOpen S := hU.preimage (continuous_const.prodMk continuous_id)
    let f : ℝ × ℝ → ℝ := fun p ↦ L (z.1, p.1, p.2)
    let f' : ℝ × ℝ → (ℝ × ℝ →L[ℝ] ℝ) := fun p ↦
      Lu (z.1, p.1, p.2) • fst ℝ ℝ ℝ + Lv (z.1, p.1, p.2) • snd ℝ ℝ ℝ
    have hf_ev : ∀ᶠ p in 𝓝 (z.2.1, z.2.2), HasFDerivAt f (f' p) p := by
      filter_upwards [hS.mem_nhds hz] with p hp
      exact hL.2.2.2 (z.1, p.1, p.2) hp
    let B : (ℝ × ℝ) →L[ℝ] (ℝ × ℝ →L[ℝ] ℝ) :=
      (Luu z • fst ℝ ℝ ℝ + Luv z • snd ℝ ℝ ℝ).smulRight (fst ℝ ℝ ℝ) +
        (Lvu z • fst ℝ ℝ ℝ + Lvv z • snd ℝ ℝ ℝ).smulRight (snd ℝ ℝ ℝ)
    have hf' : HasFDerivAt f' B (z.2.1, z.2.2) :=
      ((hLu.2.2.2 z hz).smul_const (fst ℝ ℝ ℝ)).add
        ((hLv.2.2.2 z hz).smul_const (snd ℝ ℝ ℝ))
    have hcomm := (second_derivative_symmetric_of_eventually hf_ev hf') (1, 0) (0, 1)
    simpa [B] using hcomm
  rw [hasSecondPartialDerivsUVOn_def]
  exact ⟨(hasPartialDerivsUVOn_def L Lu Lv U).2 hL,
    (hasPartialDerivsUVOn_def Lu Luu Luv U).2 hLu,
    ((hasPartialDerivsUVOn_def Lv Lvu Lvv U).2 hLv).congr
      (fun z hz ↦ hsymm z hz) (fun _ _ ↦ rfl)⟩

private theorem hasPartialDerivsUVOn_congr_fun {L L' Lu Lv Lu' Lv' : ℝ × ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ × ℝ)} (hU : IsOpen U) (h : HasPartialDerivsUVOn L Lu Lv U)
    (hLL' : EqOn L L' U) (hLu : EqOn Lu Lu' U) (hLv : EqOn Lv Lv' U) :
    HasPartialDerivsUVOn L' Lu' Lv' U := by
  rw [hasPartialDerivsUVOn_def] at h ⊢
  refine ⟨h.1.congr fun _ hz ↦ (hLL' hz).symm, h.2.1.congr fun _ hz ↦ (hLu hz).symm,
    h.2.2.1.congr fun _ hz ↦ (hLv hz).symm, fun z hz ↦ ?_⟩
  have hS : IsOpen {p : ℝ × ℝ | (z.1, p.1, p.2) ∈ U} :=
    hU.preimage (continuous_const.prodMk continuous_id)
  have hev : (fun p : ℝ × ℝ ↦ L' (z.1, p.1, p.2)) =ᶠ[𝓝 (z.2.1, z.2.2)]
      fun p : ℝ × ℝ ↦ L (z.1, p.1, p.2) := by
    filter_upwards [hS.mem_nhds hz] with p hp
    exact (hLL' hp).symm
  exact ((h.2.2.2 z hz).congr_of_eventuallyEq hev).congr_fderiv (by simp [hLu hz, hLv hz])

/-- Congruence of `VariationalCalculus.HasSecondPartialDerivsUVOn` on an open set `U`. -/
theorem HasSecondPartialDerivsUVOn.congr
    {L Lu Lv Luu Luv Lvv Lu' Lv' Luu' Luv' Lvv' : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (h : HasSecondPartialDerivsUVOn L Lu Lv Luu Luv Lvv U)
    (hLu : EqOn Lu Lu' U) (hLv : EqOn Lv Lv' U) (hLuu : EqOn Luu Luu' U)
    (hLuv : EqOn Luv Luv' U) (hLvv : EqOn Lvv Lvv' U) :
    HasSecondPartialDerivsUVOn L Lu' Lv' Luu' Luv' Lvv' U := by
  rw [hasSecondPartialDerivsUVOn_def] at h ⊢
  exact ⟨h.1.congr hLu hLv,
    hasPartialDerivsUVOn_congr_fun hU h.2.1 hLu hLuu hLuv,
    hasPartialDerivsUVOn_congr_fun hU h.2.2 hLv hLuv hLvv⟩

private theorem eqOn_partial_fderiv {L : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hfd : ∀ z ∈ U, HasFDerivAt L (fderiv ℝ L z) z) :
    EqOn (partialX L) (fun z ↦ fderiv ℝ L z (1, 0, 0)) U ∧
      EqOn (partialU L) (fun z ↦ fderiv ℝ L z (0, 1, 0)) U ∧
      EqOn (partialV L) (fun z ↦ fderiv ℝ L z (0, 0, 1)) U := by
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rw [partialX_def]
    exact ((hfd z hz).comp_hasDerivAt z.1
      (HasDerivAt.prodMk (hasDerivAt_id z.1) (hasDerivAt_const z.1 (z.2.1, z.2.2)))).deriv
  · rw [partialU_def]
    exact ((hfd z hz).comp_hasDerivAt z.2.1
      (HasDerivAt.prodMk (hasDerivAt_const z.2.1 z.1)
        (HasDerivAt.prodMk (hasDerivAt_id z.2.1) (hasDerivAt_const z.2.1 z.2.2)))).deriv
  · rw [partialV_def]
    exact ((hfd z hz).comp_hasDerivAt z.2.2
      (HasDerivAt.prodMk (hasDerivAt_const z.2.2 z.1)
        (HasDerivAt.prodMk (hasDerivAt_const z.2.2 z.2.1) (hasDerivAt_id z.2.2)))).deriv

/-- If `L : ℝ × ℝ × ℝ → ℝ` is `C¹` on an open set `U`, then it has continuous partial derivatives
`(partialX L, partialU L, partialV L)` on `U`. -/
theorem _root_.ContDiffOn.hasPartialDerivsOn {L : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 1 L U) :
    HasPartialDerivsOn L (partialX L) (partialU L) (partialV L) U := by
  have hfd : ∀ z ∈ U, HasFDerivAt L (fderiv ℝ L z) z := fun z hz ↦
    ((hL.contDiffAt (hU.mem_nhds hz)).differentiableAt one_ne_zero).hasFDerivAt
  obtain ⟨hpx, hpu, hpv⟩ := eqOn_partial_fderiv hfd
  have hfc : ContinuousOn (fderiv ℝ L) U := hL.continuousOn_fderiv_of_isOpen hU le_rfl
  rw [hasPartialDerivsOn_def]
  refine ⟨(hfc.clm_apply (continuousOn_const (c := (1, 0, 0)))).congr hpx,
    (hfc.clm_apply (continuousOn_const (c := (0, 1, 0)))).congr hpu,
    (hfc.clm_apply (continuousOn_const (c := (0, 0, 1)))).congr hpv, fun z hz ↦ ?_⟩
  refine (hfd z hz).congr_fderiv (ContinuousLinearMap.ext fun p ↦ ?_)
  have hp_dec : p = p.1 • (1, 0, 0) + p.2.1 • (0, 1, 0) + p.2.2 • (0, 0, 1) := by
    ext <;> simp
  conv_lhs => rw [hp_dec]
  simp only [map_add, map_smul, smul_eq_mul, add_apply, smul_apply, ContinuousLinearMap.coe_fst',
    ContinuousLinearMap.coe_snd', ContinuousLinearMap.comp_apply, hpx hz, hpu hz, hpv hz]
  ring

/-- If `L : ℝ × ℝ × ℝ → ℝ` is `C¹` on an open set `U`, then it has continuous `(u, v)`-partial
derivatives `(partialU L, partialV L)` on `U`. -/
theorem _root_.ContDiffOn.hasPartialDerivsUVOn {L : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 1 L U) :
    HasPartialDerivsUVOn L (partialU L) (partialV L) U :=
  (hL.hasPartialDerivsOn hU).hasPartialDerivsUVOn

/-- If `L : ℝ × ℝ × ℝ → ℝ` is `C²` on an open set `U`, then it has continuous first and second
`(u, v)`-partial derivatives given by `partialU`, `partialV`, and their compositions on `U`. -/
theorem _root_.ContDiffOn.hasSecondPartialDerivsUVOn {L : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hU : IsOpen U) (hL : ContDiffOn ℝ 2 L U) :
    HasSecondPartialDerivsUVOn L (partialU L) (partialV L)
      (partialU (partialU L)) (partialV (partialU L)) (partialV (partialV L)) U := by
  have hfd1 : ∀ z ∈ U, HasFDerivAt L (fderiv ℝ L z) z := fun z hz ↦
    ((hL.contDiffAt (hU.mem_nhds hz)).differentiableAt two_ne_zero).hasFDerivAt
  obtain ⟨_, hpu, hpv⟩ := eqOn_partial_fderiv hfd1
  have hL1 : ContDiffOn ℝ 1 (fderiv ℝ L) U := hL.fderiv_of_isOpen hU (by norm_num)
  have hCu : ContDiffOn ℝ 1 (partialU L) U :=
    (hL1.clm_apply (contDiffOn_const (c := (0, 1, 0)))).congr hpu
  have hCv : ContDiffOn ℝ 1 (partialV L) U :=
    (hL1.clm_apply (contDiffOn_const (c := (0, 0, 1)))).congr hpv
  exact HasSecondPartialDerivsUVOn.of_mixed hU
    ((hL.of_le one_le_two).hasPartialDerivsUVOn hU)
    (hCu.hasPartialDerivsUVOn hU) (hCv.hasPartialDerivsUVOn hU)

end OpenDomainPartials

/-! ### 3. Jet Localization and Parametric Interval-Integral Differentiation Helpers -/

section LocalizationHelpers

private lemma derivWithin_linear_comb {u h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b)) (ε : ℝ)
    {x : ℝ} (hx : x ∈ Icc a b) :
    derivWithin (fun t ↦ u t + ε * h t) (Icc a b) x =
      derivWithin u (Icc a b) x + ε * derivWithin h (Icc a b) x :=
  ((hu.differentiableOn one_ne_zero x hx).hasDerivWithinAt.add
    ((hh.differentiableOn one_ne_zero x hx).hasDerivWithinAt.const_mul ε)).derivWithin
    (uniqueDiffOn_Icc hab x hx)

private lemma jet_family_continuousOn {u h : ℝ → ℝ} {a b δ : ℝ} (hab : a < b)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b)) :
    ContinuousOn (fun p : ℝ × ℝ ↦
      (p.2, u p.2 + p.1 * h p.2,
        derivWithin u (Icc a b) p.2 + p.1 * derivWithin h (Icc a b) p.2))
      (Icc (-δ) δ ×ˢ Icc a b) := by
  have hsnd : MapsTo Prod.snd (Icc (-δ) δ ×ˢ Icc a b) (Icc a b) := fun _ hp ↦ hp.2
  have hu_diff := uniqueDiffOn_Icc hab
  exact continuousOn_snd.prodMk
    (((hu.continuousOn.comp continuousOn_snd hsnd).add
      (continuousOn_fst.mul (hh.continuousOn.comp continuousOn_snd hsnd))).prodMk
    (((hu.continuousOn_derivWithin hu_diff le_rfl).comp continuousOn_snd hsnd).add
      (continuousOn_fst.mul
        ((hh.continuousOn_derivWithin hu_diff le_rfl).comp continuousOn_snd hsnd))))

private theorem exists_pos_forall_mem_Icc_jet_mem {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ}
    {a b : ℝ} (hab : a < b) (hU : IsOpen U) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    ∃ δ > 0, ∀ ε ∈ Icc (-δ) δ, ∀ x ∈ Icc a b,
      (x, u x + ε * h x, derivWithin u (Icc a b) x + ε * derivWithin h (Icc a b) x) ∈ U := by
  have hcomp : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let u' := derivWithin u (Icc a b)
  let h' := derivWithin h (Icc a b)
  have hu_diff := uniqueDiffOn_Icc hab
  have hval : Continuous (fun p : ℝ × Icc a b ↦ (p.2 : ℝ)) :=
    continuous_subtype_val.comp continuous_snd
  have hγ : Continuous (fun p : ℝ × Icc a b ↦
      (p.2.1, u p.2.1 + p.1 * h p.2.1, u' p.2.1 + p.1 * h' p.2.1)) :=
    hval.prodMk
      (((hu.continuousOn.comp_continuous hval fun p ↦ p.2.2).add
        (continuous_fst.mul (hh.continuousOn.comp_continuous hval fun p ↦ p.2.2))).prodMk
      (((hu.continuousOn_derivWithin hu_diff le_rfl).comp_continuous hval fun p ↦ p.2.2).add
        (continuous_fst.mul
          ((hh.continuousOn_derivWithin hu_diff le_rfl).comp_continuous hval fun p ↦ p.2.2))))
  have hsub : {(0 : ℝ)} ×ˢ (univ : Set (Icc a b)) ⊆
      (fun p : ℝ × Icc a b ↦
        (p.2.1, u p.2.1 + p.1 * h p.2.1, u' p.2.1 + p.1 * h' p.2.1)) ⁻¹' U := by
    rintro ⟨ε, ⟨x, hx⟩⟩ ⟨hε, _⟩
    obtain rfl : ε = 0 := hε
    simpa [u', h'] using hjet x hx
  obtain ⟨O, V, hO, _, h0O, hV, hOV⟩ :=
    generalized_tube_lemma isCompact_singleton isCompact_univ (hU.preimage hγ) hsub
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (hO.mem_nhds (h0O rfl))
  refine ⟨r / 2, half_pos hr, fun ε hε x hx ↦ ?_⟩
  have hball : ε ∈ Metric.ball (0 : ℝ) r := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hε.1], by linarith [hε.2]⟩
  exact hOV (mk_mem_prod (hrO hball) (hV (mem_univ (⟨x, hx⟩ : Icc a b))))

private theorem continuousOn_intervalIntegral_of_continuousOn_Icc_prod
    {a b δ : ℝ} (hab : a < b) {G : ℝ → ℝ → ℝ}
    (hG_cont : ContinuousOn G.uncurry (Icc (-δ) δ ×ˢ Icc a b)) :
    ContinuousOn (fun ε ↦ ∫ x in a..b, G ε x) (Ioo (-δ) δ) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hG_cont.norm
  have hslice : ∀ ε ∈ Icc (-δ) δ, ContinuousOn (G ε) (Icc a b) := fun ε hε ↦
    hG_cont.comp ((continuousOn_const (c := ε)).prodMk continuousOn_id) fun _ hx ↦ ⟨hε, hx⟩
  refine ContinuousOn.mono ?_ Ioo_subset_Icc_self
  rw [continuousOn_iff_continuous_domRestrict]
  refine intervalIntegral.continuous_of_dominated_interval (μ := volume)
    (F := fun ε : Icc (-δ) δ ↦ G ε.1) (bound := fun _ ↦ M)
    (fun ε ↦ by
      have hint : IntervalIntegrable (G ε.1) volume a b :=
        (hslice ε.1 ε.2).intervalIntegrable_of_Icc hab.le
      simpa only [uIoc_of_le hab.le] using hint.1.aestronglyMeasurable)
    (fun ε ↦ ae_of_all _ fun x hx ↦ by
      rw [uIoc_of_le hab.le] at hx
      exact hM (mem_image_of_mem (fun p : ℝ × ℝ ↦ ‖G.uncurry p‖)
        (mk_mem_prod ε.2 (Ioc_subset_Icc_self hx))))
    intervalIntegrable_const ?_
  refine ae_of_all _ fun x hx ↦ ?_
  rw [uIoc_of_le hab.le] at hx
  exact hG_cont.comp_continuous
    ((continuous_subtype_val.comp continuous_id).prodMk continuous_const)
    fun ε ↦ ⟨ε.2, Ioc_subset_Icc_self hx⟩

private theorem hasDerivAt_intervalIntegral_of_continuousOn_Icc_prod
    {a b δ : ℝ} (hab : a < b) (F F' : ℝ → ℝ → ℝ)
    (hF_cont : ContinuousOn F.uncurry (Icc (-δ) δ ×ˢ Icc a b))
    (hF'_cont : ContinuousOn F'.uncurry (Icc (-δ) δ ×ˢ Icc a b))
    (hderiv : ∀ ε ∈ Icc (-δ) δ, ∀ x ∈ Icc a b, HasDerivAt (fun s ↦ F s x) (F' ε x) ε) :
    (∀ ε ∈ Ioo (-δ) δ,
      HasDerivAt (fun s ↦ ∫ x in a..b, F s x) (∫ x in a..b, F' ε x) ε) ∧
      ContinuousOn (fun ε ↦ ∫ x in a..b, F' ε x) (Ioo (-δ) δ) := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cont.norm
  have hslice_F : ∀ ε ∈ Icc (-δ) δ, ContinuousOn (F ε) (Icc a b) := fun ε hε ↦
    hF_cont.comp ((continuousOn_const (c := ε)).prodMk continuousOn_id) fun _ hx ↦ ⟨hε, hx⟩
  have hslice_F' : ∀ ε ∈ Icc (-δ) δ, ContinuousOn (F' ε) (Icc a b) := fun ε hε ↦
    hF'_cont.comp ((continuousOn_const (c := ε)).prodMk continuousOn_id) fun _ hx ↦ ⟨hε, hx⟩
  refine ⟨fun ε₀ hε₀ ↦ ?_, continuousOn_intervalIntegral_of_continuousOn_Icc_prod hab hF'_cont⟩
  have hmeas : ∀ᶠ ε in 𝓝 ε₀, AEStronglyMeasurable (F ε) (volume.restrict (Ι a b)) := by
    filter_upwards [Icc_mem_nhds hε₀.1 hε₀.2] with ε hε
    simpa only [uIoc_of_le hab.le] using
      ((hslice_F ε hε).intervalIntegrable_of_Icc hab.le).1.aestronglyMeasurable
  have hint0 : IntervalIntegrable (F ε₀) volume a b :=
    (hslice_F ε₀ (Ioo_subset_Icc_self hε₀)).intervalIntegrable_of_Icc hab.le
  have hF'0_meas : AEStronglyMeasurable (F' ε₀) (volume.restrict (Ι a b)) := by
    simpa only [uIoc_of_le hab.le] using ((hslice_F' ε₀
      (Ioo_subset_Icc_self hε₀)).intervalIntegrable_of_Icc hab.le).1.aestronglyMeasurable
  exact (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (x₀ := ε₀) (s := Icc (-δ) δ) (bound := fun _ ↦ M)
    (Icc_mem_nhds hε₀.1 hε₀.2) hmeas hint0 hF'0_meas
    (Eventually.of_forall fun x hx ε hε ↦ by
      rw [uIoc_of_le hab.le] at hx
      exact hM (mem_image_of_mem (fun p : ℝ × ℝ ↦ ‖F'.uncurry p‖)
        (mk_mem_prod hε (Ioc_subset_Icc_self hx))))
    intervalIntegrable_const
    (Eventually.of_forall fun x hx ε hε ↦ by
      rw [uIoc_of_le hab.le] at hx
      exact hderiv ε hε x (Ioc_subset_Icc_self hx))).2

end LocalizationHelpers

/-! ### 4. Open-Domain First & Second Variation and Strict Local Extremum Tests -/

section FirstAndSecondVariation

private lemma hasDerivAt_uv_line {L Lu Lv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    (hL : HasPartialDerivsUVOn L Lu Lv U) {x u₀ u₀' h₀ h₀' s : ℝ}
    (hs : (x, u₀ + s * h₀, u₀' + s * h₀') ∈ U) :
    HasDerivAt (fun r : ℝ ↦ L (x, u₀ + r * h₀, u₀' + r * h₀'))
      (Lu (x, u₀ + s * h₀, u₀' + s * h₀') * h₀ +
        Lv (x, u₀ + s * h₀, u₀' + s * h₀') * h₀') s := by
  rw [hasPartialDerivsUVOn_def] at hL
  have hline : HasDerivAt (fun r : ℝ ↦ (u₀ + r * h₀, u₀' + r * h₀')) (h₀, h₀') s := by
    refine (HasDerivAt.prodMk
      (((hasDerivAt_id s).mul_const h₀).const_add u₀)
      (((hasDerivAt_id s).mul_const h₀').const_add u₀')).congr_deriv ?_
    ext <;> simp
  have hfd := (hL.2.2.2 (x, u₀ + s * h₀, u₀' + s * h₀') hs).comp_hasDerivAt s hline
  simpa only [Function.comp_def, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', smul_eq_mul] using hfd

private lemma intervalAction_linear_comb_eq {L : ℝ × ℝ × ℝ → ℝ} {u h : ℝ → ℝ} {a b s : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b)) :
    intervalAction L (fun x ↦ u x + s * h x) a b =
      ∫ x in a..b, L (x, u x + s * h x,
        derivWithin u (Icc a b) x + s * derivWithin h (Icc a b) x) := by
  rw [intervalAction_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hab.le] at hx
  rw [derivWithin_linear_comb hab hu hh s hx]

private lemma firstVariation_linear_comb_eq {Lu Lv : ℝ × ℝ × ℝ → ℝ} {u h : ℝ → ℝ} {a b ε : ℝ}
    (hab : a < b) (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b)) :
    firstVariation Lu Lv (fun x ↦ u x + ε * h x) h a b =
      ∫ x in a..b,
        (Lu (x, u x + ε * h x, derivWithin u (Icc a b) x + ε * derivWithin h (Icc a b) x) * h x +
         Lv (x, u x + ε * h x, derivWithin u (Icc a b) x + ε * derivWithin h (Icc a b) x) *
           derivWithin h (Icc a b) x) := by
  rw [firstVariation_def]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le hab.le] at hx
  simp only [derivWithin_linear_comb hab hu hh ε hx, Real.inner_apply]

private theorem first_variation_open_core
    {L Lu Lv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hU : IsOpen U) (hL : HasPartialDerivsUVOn L Lu Lv U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    ∃ δ > 0,
      (∀ ε ∈ Icc (-δ) δ, ∀ x ∈ Icc a b,
        (x, u x + ε * h x, derivWithin u (Icc a b) x + ε * derivWithin h (Icc a b) x) ∈ U) ∧
      ContinuousOn (fun p : ℝ × ℝ ↦
        Lu (p.2, u p.2 + p.1 * h p.2,
          derivWithin u (Icc a b) p.2 + p.1 * derivWithin h (Icc a b) p.2) * h p.2 +
        Lv (p.2, u p.2 + p.1 * h p.2,
          derivWithin u (Icc a b) p.2 + p.1 * derivWithin h (Icc a b) p.2) *
          derivWithin h (Icc a b) p.2) (Icc (-δ) δ ×ˢ Icc a b) ∧
      ∀ ε ∈ Ioo (-δ) δ, HasDerivAt
        (fun s ↦ intervalAction L (fun x ↦ u x + s * h x) a b)
        (firstVariation Lu Lv (fun x ↦ u x + ε * h x) h a b) ε := by
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_forall_mem_Icc_jet_mem hab hU hu hh hjet
  let u' := derivWithin u (Icc a b); let h' := derivWithin h (Icc a b)
  let γ : ℝ → ℝ → ℝ × ℝ × ℝ := fun ε x ↦ (x, u x + ε * h x, u' x + ε * h' x)
  have hγ_cont : ContinuousOn γ.uncurry (Icc (-δ) δ ×ˢ Icc a b) :=
    jet_family_continuousOn hab hu hh
  have hγ_mem : MapsTo γ.uncurry (Icc (-δ) δ ×ˢ Icc a b) U := fun p hp ↦ hmem p.1 hp.1 p.2 hp.2
  have hsnd : MapsTo Prod.snd (Icc (-δ) δ ×ˢ Icc a b) (Icc a b) := fun _ hp ↦ hp.2
  have hL' := hL; rw [hasPartialDerivsUVOn_def] at hL
  let F₀ : ℝ → ℝ → ℝ := fun ε x ↦ L (γ ε x)
  let F₁ : ℝ → ℝ → ℝ := fun ε x ↦ Lu (γ ε x) * h x + Lv (γ ε x) * h' x
  have hF₀_cont : ContinuousOn F₀.uncurry (Icc (-δ) δ ×ˢ Icc a b) :=
    hL.1.comp hγ_cont hγ_mem
  have hF₁_cont : ContinuousOn F₁.uncurry (Icc (-δ) δ ×ˢ Icc a b) :=
    ((hL.2.1.comp hγ_cont hγ_mem).mul (hh.continuousOn.comp continuousOn_snd hsnd)).add
      ((hL.2.2.1.comp hγ_cont hγ_mem).mul
        ((hh.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).comp continuousOn_snd hsnd))
  obtain ⟨hd₀, _⟩ := hasDerivAt_intervalIntegral_of_continuousOn_Icc_prod hab F₀ F₁
    hF₀_cont hF₁_cont fun ε hε x hx ↦ hasDerivAt_uv_line hL' (hmem ε hε x hx)
  refine ⟨δ, hδ, hmem, hF₁_cont, fun ε hε ↦ ?_⟩
  rw [show (fun s ↦ intervalAction L (fun x ↦ u x + s * h x) a b) = fun s ↦ ∫ x in a..b, F₀ s x
    from funext fun s ↦ intervalAction_linear_comb_eq hab hu hh,
    firstVariation_linear_comb_eq hab hu hh]
  exact hd₀ ε hε

private theorem exists_pos_first_second_variation_data
    {L Lu Lv Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hU : IsOpen U) (hL : HasSecondPartialDerivsUVOn L Lu Lv Luu Luv Lvv U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    ∃ δ > 0,
      ContDiffOn ℝ 2 (fun s ↦ intervalAction L (fun x ↦ u x + s * h x) a b) (Ioo (-δ) δ) ∧
      deriv (deriv (fun s ↦ intervalAction L (fun x ↦ u x + s * h x) a b)) 0 =
        secondVariation Luu Luv Lvv u h a b := by
  have hL_save := hL
  rw [hasSecondPartialDerivsUVOn_def] at hL
  obtain ⟨hL1, hLu1, hLv1⟩ := hL
  obtain ⟨δ, hδ, hmem, hF₁_cont, hd₀⟩ :=
    first_variation_open_core hab hU hL1 hu hh hjet
  let u' := derivWithin u (Icc a b); let h' := derivWithin h (Icc a b)
  let γ : ℝ → ℝ → ℝ × ℝ × ℝ := fun ε x ↦ (x, u x + ε * h x, u' x + ε * h' x)
  have hγ_cont : ContinuousOn γ.uncurry (Icc (-δ) δ ×ˢ Icc a b) :=
    jet_family_continuousOn hab hu hh
  have hγ_mem : MapsTo γ.uncurry (Icc (-δ) δ ×ˢ Icc a b) U := fun p hp ↦ hmem p.1 hp.1 p.2 hp.2
  have hsnd : MapsTo Prod.snd (Icc (-δ) δ ×ˢ Icc a b) (Icc a b) := fun _ hp ↦ hp.2
  have hh_p := hh.continuousOn.comp continuousOn_snd hsnd
  have hh'_p := (hh.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl).comp
    continuousOn_snd hsnd
  have hLu1' := hLu1; have hLv1' := hLv1
  rw [hasPartialDerivsUVOn_def] at hLu1 hLv1
  let F₁ : ℝ → ℝ → ℝ := fun ε x ↦ Lu (γ ε x) * h x + Lv (γ ε x) * h' x
  let F₂ : ℝ → ℝ → ℝ := fun ε x ↦
    Luu (γ ε x) * (h x) ^ 2 + 2 * Luv (γ ε x) * (h x * h' x) + Lvv (γ ε x) * (h' x) ^ 2
  have hF₂_cont : ContinuousOn F₂.uncurry (Icc (-δ) δ ×ˢ Icc a b) :=
    (((hLu1.2.1.comp hγ_cont hγ_mem).mul (hh_p.pow 2)).add
      ((continuousOn_const.mul (hLu1.2.2.1.comp hγ_cont hγ_mem)).mul (hh_p.mul hh'_p))).add
      ((hLv1.2.2.1.comp hγ_cont hγ_mem).mul (hh'_p.pow 2))
  obtain ⟨hd₁, hcont₂⟩ := hasDerivAt_intervalIntegral_of_continuousOn_Icc_prod hab F₁ F₂
    hF₁_cont hF₂_cont fun ε hε x hx ↦ by
      have hd := ((hasDerivAt_uv_line hLu1' (hmem ε hε x hx)).mul_const (h x)).add
        ((hasDerivAt_uv_line hLv1' (hmem ε hε x hx)).mul_const (h' x))
      refine hd.congr_deriv ?_; dsimp only [F₂, γ]; ring
  let φ₀ : ℝ → ℝ := fun s ↦ intervalAction L (fun x ↦ u x + s * h x) a b
  let φ₁ : ℝ → ℝ := fun s ↦ ∫ x in a..b, F₁ s x
  have hd₀' : ∀ ε ∈ Ioo (-δ) δ, HasDerivAt φ₀ (φ₁ ε) ε := fun ε hε ↦
    (hd₀ ε hε).congr_deriv (firstVariation_linear_comb_eq hab hu hh)
  have hφ₁_cd : ContDiffOn ℝ 1 φ₁ (Ioo (-δ) δ) := by
    rw [show (1 : ℕ∞ω) = (0 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun ε hε ↦ (hd₁ ε hε).differentiableAt.differentiableWithinAt,
      fun h0 ↦ absurd h0 (by simp), contDiffOn_zero.2 (hcont₂.congr fun ε hε ↦ (hd₁ ε hε).deriv)⟩
  have hφ₀_cd : ContDiffOn ℝ 2 φ₀ (Ioo (-δ) δ) := by
    rw [show (2 : ℕ∞ω) = (1 : ℕ∞ω) + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
    exact ⟨fun ε hε ↦ (hd₀' ε hε).differentiableAt.differentiableWithinAt,
      fun h0 ↦ absurd h0 (by simp), hφ₁_cd.congr fun ε hε ↦ (hd₀' ε hε).deriv⟩
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  have hev_deriv : deriv φ₀ =ᶠ[𝓝 (0 : ℝ)] φ₁ := by
    filter_upwards [isOpen_Ioo.mem_nhds h0_mem] with ε hε; exact (hd₀' ε hε).deriv
  have hd₁0 : deriv φ₁ 0 = ∫ x in a..b, F₂ 0 x := (hd₁ 0 h0_mem).deriv
  have hdd0 : deriv (deriv φ₀) 0 = secondVariation Luu Luv Lvv u h a b := by
    rw [Filter.EventuallyEq.deriv_eq hev_deriv, hd₁0, secondVariation_def]
    exact intervalIntegral.integral_congr fun x _ ↦ by simp [F₂, γ, u', h']
  exact ⟨δ, hδ, hφ₀_cd, hdd0⟩

/-- **Open-domain neighborhood first variation.** -/
theorem exists_pos_forall_mem_Ioo_hasDerivAt_intervalAction_on
    {L Lu Lv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hU : IsOpen U) (hL : HasPartialDerivsUVOn L Lu Lv U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    ∃ δ > 0,
      (∀ ε ∈ Ioo (-δ) δ, ∀ x ∈ Icc a b,
        (x, u x + ε * h x, derivWithin (fun t ↦ u t + ε * h t) (Icc a b) x) ∈ U) ∧
      ∀ ε ∈ Ioo (-δ) δ, HasDerivAt
        (fun s : ℝ ↦ intervalAction L (fun x ↦ u x + s * h x) a b)
        (firstVariation Lu Lv (fun x ↦ u x + ε * h x) h a b) ε := by
  obtain ⟨δ, hδ, hmem, _, hd₀⟩ := first_variation_open_core hab hU hL hu hh hjet
  refine ⟨δ, hδ, fun ε hε x hx ↦ ?_, hd₀⟩
  rw [derivWithin_linear_comb hab hu hh ε hx]
  exact hmem ε (Ioo_subset_Icc_self hε) x hx

/-- **Open-domain first variation at `ε = 0`.** -/
theorem hasDerivAt_intervalAction_on {L Lu Lv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    {u h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hU : IsOpen U) (hL : HasPartialDerivsUVOn L Lu Lv U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    HasDerivAt (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b)
      (firstVariation Lu Lv u h a b) 0 := by
  obtain ⟨δ, hδ, _, hd⟩ :=
    exists_pos_forall_mem_Ioo_hasDerivAt_intervalAction_on hab hU hL hu hh hjet
  simpa using hd 0 ⟨neg_lt_zero.2 hδ, hδ⟩

/-- **Open-domain `C²` regularity of the perturbed action at `ε = 0`.** -/
theorem contDiffAt_intervalAction_two_on {L Lu Lv Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hU : IsOpen U)
    (hL : HasSecondPartialDerivsUVOn L Lu Lv Luu Luv Lvv U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    ContDiffAt ℝ 2 (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b) 0 := by
  obtain ⟨δ, hδ, hcd, _⟩ := exists_pos_first_second_variation_data hab hU hL hu hh hjet
  exact hcd.contDiffAt (isOpen_Ioo.mem_nhds ⟨neg_lt_zero.2 hδ, hδ⟩)

/-- **Open-domain second derivative of the perturbed action at `ε = 0`.** -/
theorem deriv_deriv_intervalAction_on {L Lu Lv Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hU : IsOpen U)
    (hL : HasSecondPartialDerivsUVOn L Lu Lv Luu Luv Lvv U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    deriv (deriv (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b)) 0 =
      secondVariation Luu Luv Lvv u h a b := by
  obtain ⟨_, _, _, hdd⟩ := exists_pos_first_second_variation_data hab hU hL hu hh hjet
  exact hdd

/-- **Open-domain second variation (`iteratedDeriv 2` form).** -/
theorem iteratedDeriv_two_intervalAction_on {L Lu Lv Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hU : IsOpen U)
    (hL : HasSecondPartialDerivsUVOn L Lu Lv Luu Luv Lvv U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    iteratedDeriv 2 (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b) 0 =
      secondVariation Luu Luv Lvv u h a b := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_deriv_intervalAction_on hab hU hL hu hh hjet

/-- Convenience `ContDiffOn ℝ 1` version of `VariationalCalculus.hasDerivAt_intervalAction_on`. -/
theorem hasDerivAt_intervalAction_of_contDiffOn {L : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    {u h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hU : IsOpen U) (hL : ContDiffOn ℝ 1 L U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    HasDerivAt (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b)
      (firstVariation (partialU L) (partialV L) u h a b) 0 :=
  hasDerivAt_intervalAction_on hab hU (hL.hasPartialDerivsUVOn hU) hu hh hjet

/-- Convenience `ContDiffOn ℝ 2` version of
`VariationalCalculus.iteratedDeriv_two_intervalAction_on`. -/
theorem iteratedDeriv_two_intervalAction_of_contDiffOn {L : ℝ × ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hU : IsOpen U)
    (hL : ContDiffOn ℝ 2 L U) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    iteratedDeriv 2 (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b) 0 =
      secondVariation (partialU (partialU L)) (partialV (partialU L)) (partialV (partialV L))
        u h a b :=
  iteratedDeriv_two_intervalAction_on hab hU (hL.hasSecondPartialDerivsUVOn hU) hu hh hjet

/-- **Second-variation strict local minimum test.** If the first variation of `L` at `u` along `h`
vanishes and the second variation is strictly positive, then `u` strictly minimizes the action along
`ε ↦ u + ε • h` on a punctured neighborhood `𝓝[≠] 0`. -/
theorem eventually_intervalAction_lt_of_secondVariation_pos
    {L Lu Lv Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hU : IsOpen U) (hL : HasSecondPartialDerivsUVOn L Lu Lv Luu Luv Lvv U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U)
    (hfv : firstVariation Lu Lv u h a b = 0)
    (hsv : 0 < secondVariation Luu Luv Lvv u h a b) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      intervalAction L u a b < intervalAction L (fun x ↦ u x + ε * h x) a b := by
  have hd1 := (hasDerivAt_intervalAction_on hab hU hL.1 hu hh hjet).deriv
  have hcd2 := contDiffAt_intervalAction_two_on hab hU hL hu hh hjet
  have hdd := deriv_deriv_intervalAction_on hab hU hL hu hh hjet
  have hev := eventually_lt_of_deriv_deriv_pos (hdd.symm ▸ hsv) (hd1.trans hfv) hcd2.continuousAt
  simpa using hev

/-- **Second-variation strict local maximum test.** If the first variation of `L` at `u` along `h`
vanishes and the second variation is strictly negative, then `u` strictly maximizes the action along
`ε ↦ u + ε • h` on a punctured neighborhood `𝓝[≠] 0`. -/
theorem eventually_intervalAction_gt_of_secondVariation_neg
    {L Lu Lv Luu Luv Lvv : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hU : IsOpen U) (hL : HasSecondPartialDerivsUVOn L Lu Lv Luu Luv Lvv U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U)
    (hfv : firstVariation Lu Lv u h a b = 0)
    (hsv : secondVariation Luu Luv Lvv u h a b < 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      intervalAction L (fun x ↦ u x + ε * h x) a b < intervalAction L u a b := by
  have hd1 := (hasDerivAt_intervalAction_on hab hU hL.1 hu hh hjet).deriv
  have hcd2 := contDiffAt_intervalAction_two_on hab hU hL hu hh hjet
  have hdd := deriv_deriv_intervalAction_on hab hU hL hu hh hjet
  have hev := eventually_gt_of_deriv_deriv_neg (hdd.symm ▸ hsv) (hd1.trans hfv) hcd2.continuousAt
  simpa using hev

/-- `ContDiffOn ℝ 2` minimum specialization of
`VariationalCalculus.eventually_intervalAction_lt_of_secondVariation_pos`. -/
theorem eventually_intervalAction_lt_of_secondVariation_pos_of_contDiffOn
    {L : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hU : IsOpen U) (hL : ContDiffOn ℝ 2 L U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U)
    (hfv : firstVariation (partialU L) (partialV L) u h a b = 0)
    (hsv : 0 < secondVariation (partialU (partialU L)) (partialV (partialU L))
      (partialV (partialV L)) u h a b) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      intervalAction L u a b < intervalAction L (fun x ↦ u x + ε * h x) a b :=
  eventually_intervalAction_lt_of_secondVariation_pos hab hU (hL.hasSecondPartialDerivsUVOn hU)
    hu hh hjet hfv hsv

/-- `ContDiffOn ℝ 2` maximum specialization of
`VariationalCalculus.eventually_intervalAction_gt_of_secondVariation_neg`. -/
theorem eventually_intervalAction_gt_of_secondVariation_neg_of_contDiffOn
    {L : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hU : IsOpen U) (hL : ContDiffOn ℝ 2 L U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U)
    (hfv : firstVariation (partialU L) (partialV L) u h a b = 0)
    (hsv : secondVariation (partialU (partialU L)) (partialV (partialU L))
      (partialV (partialV L)) u h a b < 0) :
    ∀ᶠ ε in 𝓝[≠] (0 : ℝ),
      intervalAction L (fun x ↦ u x + ε * h x) a b < intervalAction L u a b :=
  eventually_intervalAction_gt_of_secondVariation_neg hab hU (hL.hasSecondPartialDerivsUVOn hU)
    hu hh hjet hfv hsv

end FirstAndSecondVariation

/-! ### 5. Higher-Order Parametric Variations and Third-Variation Saddle Tests -/

section HigherVariationAndSaddle

private theorem higher_variation_core {N : ℕ} {L : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    {u h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hU : IsOpen U) (hL : ContDiffOn ℝ N L U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    ContDiffAt ℝ N (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b) 0 ∧
      ∀ k ≤ N,
        iteratedDeriv k (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b) 0 =
          ∫ x in a..b, iteratedDeriv k
            (fun ε : ℝ ↦ L (x, u x + ε * h x,
              derivWithin u (Icc a b) x + ε * derivWithin h (Icc a b) x)) 0 := by
  obtain ⟨δ, hδ, hmem⟩ := exists_pos_forall_mem_Icc_jet_mem hab hU hu hh hjet
  let u' := derivWithin u (Icc a b)
  let h' := derivWithin h (Icc a b)
  let z₀ : ℝ → ℝ × ℝ × ℝ := fun x ↦ (x, u x, u' x)
  let w : ℝ → ℝ × ℝ × ℝ := fun x ↦ (0, h x, h' x)
  have hγ_eq : ∀ ε x, z₀ x + ε • w x = (x, u x + ε * h x, u' x + ε * h' x) := fun ε x ↦ by
    ext <;> simp [z₀, w, smul_eq_mul]
  have hγ_cont : ContinuousOn (fun p : ℝ × ℝ ↦ z₀ p.2 + p.1 • w p.2)
      (Icc (-δ) δ ×ˢ Icc a b) := by
    have h1 := jet_family_continuousOn (δ := δ) hab hu hh
    exact h1.congr fun p _ ↦ hγ_eq p.1 p.2
  have hγ_mem : MapsTo (fun p : ℝ × ℝ ↦ z₀ p.2 + p.1 • w p.2) (Icc (-δ) δ ×ˢ Icc a b) U :=
    fun p hp ↦ by dsimp only; rw [hγ_eq]; exact hmem p.1 hp.1 p.2 hp.2
  have hw_cont : ContinuousOn w (Icc a b) :=
    continuousOn_const.prodMk
      (hh.continuousOn.prodMk (hh.continuousOn_derivWithin (uniqueDiffOn_Icc hab) le_rfl))
  have hw_prod : ContinuousOn (fun p : ℝ × ℝ ↦ w p.2) (Icc (-δ) δ ×ˢ Icc a b) :=
    hw_cont.comp continuousOn_snd fun _ hp ↦ hp.2
  let Φ : ℕ → ℝ → ℝ → ℝ := fun k ε x ↦
    iteratedFDeriv ℝ k L (z₀ x + ε • w x) (fun _ ↦ w x)
  have hΦ_cont : ∀ k ≤ N, ContinuousOn (Φ k).uncurry (Icc (-δ) δ ×ˢ Icc a b) := fun k hk ↦
    continuous_eval.comp_continuousOn
      (((ContinuousOn.continuousOn_iteratedFDeriv hL hU (mod_cast hk)).comp hγ_cont hγ_mem).prodMk
        (continuousOn_pi.2 fun _ ↦ hw_prod))
  have hΦ_deriv : ∀ k < N, ∀ ε ∈ Icc (-δ) δ, ∀ x ∈ Icc a b,
      HasDerivAt (fun s ↦ Φ k s x) (Φ (k + 1) ε x) ε := fun k hk ε hε x hx ↦ by
    have hL_at : ContDiffAt ℝ N L (z₀ x + ε • w x) :=
      hL.contDiffAt (hU.mem_nhds (hγ_mem (mk_mem_prod hε hx)))
    have hdiff : DifferentiableAt ℝ (iteratedFDeriv ℝ k L) (z₀ x + ε • w x) :=
      hL_at.differentiableAt_iteratedFDeriv (by exact_mod_cast Nat.lt_of_lt_of_le hk le_rfl)
    have hline : HasDerivAt (fun s : ℝ ↦ z₀ x + s • w x) (w x) ε := by
      simpa using ((hasDerivAt_id ε).smul_const (w x)).const_add (z₀ x)
    refine ((hdiff.hasFDerivAt.continuousMultilinear_apply_const
      (fun _ : Fin k ↦ w x)).comp_hasDerivAt ε hline).congr_deriv ?_
    simp only [Φ, iteratedFDeriv_succ_apply_left, flipMultilinear_apply_apply]
    rfl
  have hΦ_ind : ∀ m r : ℕ, r + m ≤ N →
      ContDiffOn ℝ m (fun ε ↦ ∫ x in a..b, Φ r ε x) (Ioo (-δ) δ) ∧
      ∀ ε ∈ Ioo (-δ) δ,
        iteratedDeriv m (fun s ↦ ∫ x in a..b, Φ r s x) ε = ∫ x in a..b, Φ (r + m) ε x := by
    intro m
    induction m with
    | zero =>
      intro r hr
      exact ⟨contDiffOn_zero.2
        (continuousOn_intervalIntegral_of_continuousOn_Icc_prod hab (hΦ_cont r hr)),
        fun ε _ ↦ by simp⟩
    | succ m ih =>
      intro r hr
      obtain ⟨hcd_next, hid_next⟩ := ih (r + 1) (by omega)
      obtain ⟨hd_r, _⟩ := hasDerivAt_intervalIntegral_of_continuousOn_Icc_prod hab (Φ r) (Φ (r + 1))
        (hΦ_cont r (by omega)) (hΦ_cont (r + 1) (by omega))
        (fun ε hε x hx ↦ hΦ_deriv r (by omega) ε hε x hx)
      have heq_deriv : EqOn (deriv fun s ↦ ∫ x in a..b, Φ r s x)
          (fun ε ↦ ∫ x in a..b, Φ (r + 1) ε x) (Ioo (-δ) δ) := fun ε hε ↦ (hd_r ε hε).deriv
      refine ⟨?_, fun ε hε ↦ ?_⟩
      · rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_deriv_of_isOpen isOpen_Ioo]
        exact ⟨fun ε hε ↦ (hd_r ε hε).differentiableAt.differentiableWithinAt,
          fun h0 ↦ absurd h0 (by simp), hcd_next.congr heq_deriv⟩
      · have hev : (deriv fun s ↦ ∫ x in a..b, Φ r s x) =ᶠ[𝓝 ε]
            fun ε' ↦ ∫ x in a..b, Φ (r + 1) ε' x := by
          filter_upwards [isOpen_Ioo.mem_nhds hε] with ε' hε'
          exact heq_deriv hε'
        rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq m hev, hid_next ε hε,
          show r + 1 + m = r + (m + 1) by omega]
  have hΦ_pt : ∀ m r : ℕ, r + m ≤ N → ∀ x ∈ Icc a b,
      iteratedDeriv m (fun s ↦ Φ r s x) 0 = Φ (r + m) 0 x := by
    intro m
    induction m with
    | zero => intro r _ x _; simp
    | succ m ih =>
      intro r hr x hx
      have hev : (deriv fun s ↦ Φ r s x) =ᶠ[𝓝 (0 : ℝ)] fun s ↦ Φ (r + 1) s x := by
        filter_upwards [Icc_mem_nhds (neg_lt_zero.2 hδ) hδ] with s hs
        exact (hΦ_deriv r (by omega) s hs x hx).deriv
      rw [iteratedDeriv_succ', Filter.EventuallyEq.iteratedDeriv_eq m hev,
        ih (r + 1) (by omega) x hx, show r + 1 + m = r + (m + 1) by omega]
  have hact_eq : (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b) =
      fun ε : ℝ ↦ ∫ x in a..b, Φ 0 ε x := funext fun ε ↦ by
    rw [intervalAction_linear_comb_eq hab hu hh]
    refine intervalIntegral.integral_congr fun x _ ↦ ?_
    simp [Φ, iteratedFDeriv_zero_apply, hγ_eq, u', h']
  have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
  refine ⟨?_, fun k hk ↦ ?_⟩
  · rw [hact_eq]
    exact (hΦ_ind N 0 (by omega)).1.contDiffAt (isOpen_Ioo.mem_nhds h0_mem)
  · rw [hact_eq, (hΦ_ind k 0 (by simpa using hk)).2 0 h0_mem]
    refine intervalIntegral.integral_congr fun x hx ↦ ?_
    rw [uIcc_of_le hab.le] at hx
    rw [← hΦ_pt k 0 (by simpa using hk) x hx]
    congr 1; ext ε; simp [Φ, iteratedFDeriv_zero_apply, hγ_eq, u', h']

/-- **Higher-order smoothness of the perturbed action on an open domain.** -/
theorem contDiffAt_intervalAction_of_contDiffOn {N : ℕ} {L : ℝ × ℝ × ℝ → ℝ}
    {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hU : IsOpen U)
    (hL : ContDiffOn ℝ N L U) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    ContDiffAt ℝ N (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b) 0 :=
  (higher_variation_core hab hU hL hu hh hjet).1

/-- **Higher-order Leibniz differentiation of the perturbed action on an open domain.** -/
theorem iteratedDeriv_intervalAction_of_contDiffOn {N k : ℕ} (hk : k ≤ N)
    {L : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hU : IsOpen U) (hL : ContDiffOn ℝ N L U) (hu : ContDiffOn ℝ 1 u (Icc a b))
    (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    iteratedDeriv k (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b) 0 =
      ∫ x in a..b, iteratedDeriv k
        (fun ε : ℝ ↦ L (x, u x + ε * h x,
          derivWithin u (Icc a b) x + ε * derivWithin h (Icc a b) x)) 0 :=
  (higher_variation_core hab hU hL hu hh hjet).2 k hk

/-- **Third-variation formula on an open domain.** -/
theorem iteratedDeriv_three_intervalAction_on {L : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)}
    {u h : ℝ → ℝ} {a b : ℝ} (hab : a < b) (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U) :
    ContDiffAt ℝ 3 (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b) 0 ∧
      iteratedDeriv 3 (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b) 0 =
        ∫ x in a..b, iteratedDeriv 3
          (fun ε : ℝ ↦ L (x, u x + ε * h x,
            derivWithin u (Icc a b) x + ε * derivWithin h (Icc a b) x)) 0 :=
  ⟨contDiffAt_intervalAction_of_contDiffOn hab hU hL hu hh hjet,
    iteratedDeriv_intervalAction_of_contDiffOn le_rfl hab hU hL hu hh hjet⟩

/-- **Third-derivative sign-change / inflection criterion.** If `φ : ℝ → ℝ` is `C³` at `0` with
`deriv φ 0 = 0`, `iteratedDeriv 2 φ 0 = 0`, and `iteratedDeriv 3 φ 0 ≠ 0`, then every neighborhood
`(-δ, δ)` of `0` contains nonzero points where `φ ε < φ 0` and nonzero points where `φ 0 < φ ε`. -/
theorem exists_lt_and_gt_of_deriv_eq_zero_of_iteratedDeriv_three_ne_zero {φ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ 3 φ 0) (hd1 : deriv φ 0 = 0) (hd2 : iteratedDeriv 2 φ 0 = 0)
    (hd3 : iteratedDeriv 3 φ 0 ≠ 0) :
    ∀ δ > 0, (∃ ε : ℝ, 0 < |ε| ∧ |ε| < δ ∧ φ ε < φ 0) ∧
      (∃ ε : ℝ, 0 < |ε| ∧ |ε| < δ ∧ φ 0 < φ ε) := by
  obtain ⟨s, hs, hball_s⟩ := hφ.contDiffOn (m := 3) le_rfl (by simp)
  obtain ⟨r, hr, hr_sub⟩ := Metric.mem_nhds_iff.1 hs
  have hball' : ContDiffOn ℝ 3 φ (Metric.ball 0 r) := hball_s.mono hr_sub
  have ho := taylor_isLittleO (convex_ball (0 : ℝ) r) (Metric.mem_ball_self hr) hball'
  rw [nhdsWithin_eq_nhds.2 (Metric.ball_mem_nhds 0 hr)] at ho
  have htay : ∀ ε : ℝ, taylorWithinEval φ 3 (Metric.ball (0 : ℝ) r) 0 ε =
      φ 0 + (iteratedDeriv 3 φ 0 / 6) * ε ^ 3 := fun ε ↦ by
    have hcoeff : ∀ k ≤ 3, iteratedDerivWithin k φ (Metric.ball (0 : ℝ) r) 0 =
        iteratedDeriv k φ 0 := fun k hk ↦
      iteratedDerivWithin_eq_iteratedDeriv Metric.isOpen_ball.uniqueDiffOn
        (hφ.of_le (by exact_mod_cast hk)) (Metric.mem_ball_self hr)
    rw [taylor_within_apply, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [hcoeff 0 (by omega), hcoeff 1 (by omega), hcoeff 2 (by omega),
      hcoeff 3 (by omega), iteratedDeriv_zero, iteratedDeriv_one, hd1, hd2, sub_zero,
      Nat.factorial_zero, Nat.factorial_one, Nat.factorial_two,
      show Nat.factorial 3 = 6 by decide, Nat.cast_one, Nat.cast_ofNat, pow_zero, pow_one,
      smul_eq_mul, mul_zero, add_zero, one_mul, inv_one]
    ring
  simp_rw [htay] at ho
  have hc : 0 < |iteratedDeriv 3 φ 0| / 12 := div_pos (abs_pos.2 hd3) (by norm_num)
  obtain ⟨η, hη, hbound⟩ := Metric.eventually_nhds_iff.1 (ho.bound hc)
  intro δ hδ
  set ε₀ := min (δ / 2) (η / 2)
  have hε₀_pos : 0 < ε₀ := lt_min (half_pos hδ) (half_pos hη)
  have hε₀_δ : ε₀ < δ := (min_le_left _ _).trans_lt (half_lt_self hδ)
  have hε₀_η : ε₀ < η := (min_le_right _ _).trans_lt (half_lt_self hη)
  have hplus := hbound (y := ε₀) (by simpa [Real.dist_eq, abs_of_pos hε₀_pos] using hε₀_η)
  have hminus :=
    hbound (y := -ε₀) (by simpa [Real.dist_eq, abs_neg, abs_of_pos hε₀_pos] using hε₀_η)
  simp only [Real.norm_eq_abs, sub_zero, abs_pow, abs_neg, abs_of_pos hε₀_pos] at hplus hminus
  have hε₀_cub : 0 < ε₀ ^ 3 := pow_pos hε₀_pos 3
  rcases lt_or_gt_of_ne hd3 with hneg | hpos
  · rw [abs_of_neg hneg] at hplus hminus
    exact ⟨⟨ε₀, by rwa [abs_of_pos hε₀_pos], by rwa [abs_of_pos hε₀_pos],
        by nlinarith [(abs_le.1 hplus).2]⟩,
      ⟨-ε₀, by rwa [abs_neg, abs_of_pos hε₀_pos], by rwa [abs_neg, abs_of_pos hε₀_pos],
        by nlinarith [(abs_le.1 hminus).1]⟩⟩
  · rw [abs_of_pos hpos] at hplus hminus
    exact ⟨⟨-ε₀, by rwa [abs_neg, abs_of_pos hε₀_pos], by rwa [abs_neg, abs_of_pos hε₀_pos],
        by nlinarith [(abs_le.1 hminus).2]⟩,
      ⟨ε₀, by rwa [abs_of_pos hε₀_pos], by rwa [abs_of_pos hε₀_pos],
        by nlinarith [(abs_le.1 hplus).1]⟩⟩

/-- **Third-derivative inflection test (no local extremum).** -/
theorem not_isLocalExtr_of_deriv_eq_zero_of_iteratedDeriv_three_ne_zero {φ : ℝ → ℝ}
    (hφ : ContDiffAt ℝ 3 φ 0) (hd1 : deriv φ 0 = 0) (hd2 : iteratedDeriv 2 φ 0 = 0)
    (hd3 : iteratedDeriv 3 φ 0 ≠ 0) :
    ¬ IsLocalMin φ 0 ∧ ¬ IsLocalMax φ 0 := by
  have hsign := exists_lt_and_gt_of_deriv_eq_zero_of_iteratedDeriv_three_ne_zero hφ hd1 hd2 hd3
  refine ⟨fun hmin ↦ ?_, fun hmax ↦ ?_⟩
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmin
    obtain ⟨⟨ε, _, hεδ, hlt⟩, _⟩ := hsign δ hδ
    linarith [hball (by simpa [Real.dist_eq] using hεδ)]
  · obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hmax
    obtain ⟨_, ⟨ε, _, hεδ, hgt⟩⟩ := hsign δ hδ
    linarith [hball (by simpa [Real.dist_eq] using hεδ)]

/-- **Third-variation saddle test for Lagrangian actions.** -/
theorem not_isLocalExtr_intervalAction_of_thirdVariation_ne_zero
    {L : ℝ × ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ × ℝ)} {u h : ℝ → ℝ} {a b : ℝ}
    (hab : a < b) (hU : IsOpen U) (hL : ContDiffOn ℝ 3 L U)
    (hu : ContDiffOn ℝ 1 u (Icc a b)) (hh : ContDiffOn ℝ 1 h (Icc a b))
    (hjet : ∀ x ∈ Icc a b, (x, u x, derivWithin u (Icc a b) x) ∈ U)
    (hfv : firstVariation (partialU L) (partialV L) u h a b = 0)
    (hsv : secondVariation (partialU (partialU L)) (partialV (partialU L))
      (partialV (partialV L)) u h a b = 0)
    (htv : ∫ x in a..b, iteratedDeriv 3
      (fun ε : ℝ ↦ L (x, u x + ε * h x,
        derivWithin u (Icc a b) x + ε * derivWithin h (Icc a b) x)) 0 ≠ 0) :
    ¬ IsLocalMin (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b) 0 ∧
      ¬ IsLocalMax (fun ε : ℝ ↦ intervalAction L (fun x ↦ u x + ε * h x) a b) 0 := by
  have hd1 := (hasDerivAt_intervalAction_of_contDiffOn hab hU (hL.of_le (by norm_num))
    hu hh hjet).deriv
  have hd2 := iteratedDeriv_two_intervalAction_of_contDiffOn hab hU (hL.of_le (by norm_num))
    hu hh hjet
  obtain ⟨hcd3, hd3⟩ := iteratedDeriv_three_intervalAction_on hab hU hL hu hh hjet
  exact not_isLocalExtr_of_deriv_eq_zero_of_iteratedDeriv_three_ne_zero hcd3
    (hd1.trans hfv) (hd2.trans hsv) (by rwa [hd3])

end HigherVariationAndSaddle

end VariationalCalculus
