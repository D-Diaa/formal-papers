/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import TauCeti.Analysis.Convex.Conjugate
public import TauCeti.Analysis.Convex.MongeAmpere.Basic
public import TauCeti.Analysis.Convex.Subdifferential

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.Topology.Algebra.Module.FiniteDimension
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.Differentiability
import TauCeti.Analysis.Convex.FenchelMoreau
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.InnerProductSpace.Spectrum

/-!
# Legendre–Fenchel Dual of Entire Convex Spacelike Graphs in Minkowski 3-Space

For a convex entire spacelike height function `F : EuclideanSpace ℝ (Fin 2) → ℝ` (satisfying
`‖gradient F x‖ < 1` everywhere), this module develops the Legendre–Fenchel dual
`PaperLib.Lorentzian.spacelikeDual F : EuclideanSpace ℝ (Fin 2) → EReal` and relates its
subdifferential and Monge–Ampère measure to the gradient map `gradient F` and its Hessian
determinant.

## Main definitions

* `PaperLib.Lorentzian.spacelikeDual`: the Legendre–Fenchel conjugate of `F` with respect to the
  Euclidean inner product on `EuclideanSpace ℝ (Fin 2)`.

## Main results

* `PaperLib.Lorentzian.spacelikeDual_apply`, `PaperLib.Lorentzian.le_spacelikeDual`: pointwise
  supremum formula and lower bound for the Legendre–Fenchel dual.
* `PaperLib.Lorentzian.spacelikeDual_convex_epigraph`,
  `PaperLib.Lorentzian.spacelikeDual_lowerSemicontinuous`,
  `PaperLib.Lorentzian.spacelikeDual_ne_bot`: convexity, lower semicontinuity, and properness
  (`≠ ⊥`).
* `PaperLib.Lorentzian.spacelikeDual_eq_top_of_one_lt_norm`: finiteness domain lies inside the
  closed unit disk when `‖gradient F x‖ < 1` everywhere.
* `PaperLib.Lorentzian.fenchelConjugate_spacelikeDual`,
  `PaperLib.Lorentzian.le_of_spacelikeDual_le`: biconjugate inversion and order reversal.
* `PaperLib.Lorentzian.mem_subdifferential_spacelikeDual_iff`,
  `PaperLib.Lorentzian.subgradientImage_spacelikeDual`,
  `PaperLib.Lorentzian.mongeAmpereMeasure_spacelikeDual_eq`,
  `PaperLib.Lorentzian.mongeAmpereMeasure_spacelikeDual`: subdifferential duality and
  Monge–Ampère measure formula.
* `PaperLib.Lorentzian.interior_effectiveDomain_spacelikeDual_nonempty`: nonemptiness of the
  interior of the effective domain under a positive lower curvature bound.
* `PaperLib.Lorentzian.mongeAmpereMeasure_spacelikeDual_le`,
  `PaperLib.Lorentzian.le_mongeAmpereMeasure_spacelikeDual_add_quad`: upper and perturbed lower
  hyperbolic Monge–Ampère bounds.

## References

* F. Bonsante, A. Seppi, and P. Smillie (2019), "Entire surfaces of constant curvature in
  Minkowski 3-space", *Math. Ann.* 374(3–4), 1261–1309.
* R. T. Rockafellar (1970), *Convex Analysis*, Princeton University Press, ISBN `978-0-691-01586-6`.
-/

public section

namespace PaperLib.Lorentzian

open MeasureTheory
open scoped RealInnerProductSpace Topology ENNReal

/-- The Legendre–Fenchel dual of a height function `F : EuclideanSpace ℝ (Fin 2) → ℝ` with respect
to the standard Euclidean inner product. -/
noncomputable def spacelikeDual (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : EReal :=
  TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (fun x ↦ (F x : EReal)) y

/-- Pointwise supremum formula for `spacelikeDual`. -/
theorem spacelikeDual_apply (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    spacelikeDual F y =
      ⨆ x : EuclideanSpace ℝ (Fin 2), ((inner ℝ x y - F x : ℝ) : EReal) := by
  rw [spacelikeDual, TauCeti.fenchelConjugate_apply]
  simp [innerₗ_apply_apply, EReal.coe_sub]

/-- Supporting affine lower bound for `spacelikeDual`. -/
theorem le_spacelikeDual (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x y : EuclideanSpace ℝ (Fin 2)) :
    ((inner ℝ x y - F x : ℝ) : EReal) ≤ spacelikeDual F y := by
  rw [spacelikeDual_apply]
  exact le_iSup (fun z : EuclideanSpace ℝ (Fin 2) ↦ ((inner ℝ z y - F z : ℝ) : EReal)) x

/-- The epigraph of `spacelikeDual F` is convex. -/
theorem spacelikeDual_convex_epigraph (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | spacelikeDual F p.1 ≤ (p.2 : EReal)} :=
  TauCeti.convex_epigraph_fenchelConjugate
    (B := innerₗ (EuclideanSpace ℝ (Fin 2))) (fun x ↦ (F x : EReal))

/-- The Legendre–Fenchel dual `spacelikeDual F` is lower semicontinuous. -/
theorem spacelikeDual_lowerSemicontinuous (F : EuclideanSpace ℝ (Fin 2) → ℝ) :
    LowerSemicontinuous (spacelikeDual F) :=
  TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ (fun x ↦ (F x : EReal))

/-- The Legendre–Fenchel dual `spacelikeDual F` never takes the value `⊥`. -/
theorem spacelikeDual_ne_bot (F : EuclideanSpace ℝ (Fin 2) → ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) : spacelikeDual F y ≠ ⊥ :=
  TauCeti.fenchelConjugate_ne_bot (B := innerₗ (EuclideanSpace ℝ (Fin 2)))
    (f := fun x ↦ (F x : EReal)) (x := (0 : EuclideanSpace ℝ (Fin 2)))
    (EReal.coe_ne_top (F 0)) y

/-- A differentiable spacelike function (`‖gradient F x‖ < 1` everywhere) has Legendre–Fenchel dual
equal to `⊤` outside the closed unit ball. -/
theorem spacelikeDual_eq_top_of_one_lt_norm {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hd : Differentiable ℝ F) (hsp : ∀ x, ‖gradient F x‖ < 1)
    {y : EuclideanSpace ℝ (Fin 2)} (hy : 1 < ‖y‖) :
    spacelikeDual F y = ⊤ := by
  have hlip : ∀ x, F x ≤ F 0 + ‖x‖ := by
    intro x
    have hbd : ∀ z ∈ (Set.univ : Set (EuclideanSpace ℝ (Fin 2))),
        ‖fderiv ℝ F z‖ ≤ (1 : ℝ) := by
      intro z _
      rw [← TauCeti.norm_gradient_eq_norm_fderiv]
      exact (hsp z).le
    have hmv := Convex.norm_image_sub_le_of_norm_fderiv_le
      (fun z _ ↦ hd z) hbd convex_univ
      (Set.mem_univ (0 : EuclideanSpace ℝ (Fin 2))) (Set.mem_univ x)
    simp only [sub_zero, one_mul, Real.norm_eq_abs] at hmv
    linarith [le_abs_self (F x - F 0)]
  rw [EReal.eq_top_iff_forall_lt]
  intro r
  have hdenom : 0 < ‖y‖ * (‖y‖ - 1) := mul_pos (by linarith) (by linarith)
  set t : ℝ := max 0 ((r + F 0 + 1) / (‖y‖ * (‖y‖ - 1)))
  have ht0 : 0 ≤ t := le_max_left _ _
  have ht1 : (r + F 0 + 1) / (‖y‖ * (‖y‖ - 1)) ≤ t := le_max_right _ _
  have hmul : r + F 0 + 1 ≤ t * (‖y‖ * (‖y‖ - 1)) := by
    rwa [div_le_iff₀ hdenom] at ht1
  have hreal : r < inner ℝ (t • y) y - F (t • y) := by
    have hinner : inner ℝ (t • y) y = t * ‖y‖ ^ 2 := by
      rw [inner_smul_left, RCLike.conj_to_real, real_inner_self_eq_norm_sq]
    have hnorm : ‖t • y‖ = t * ‖y‖ := by
      rw [norm_smul, Real.norm_of_nonneg ht0]
    have hF : F (t • y) ≤ F 0 + t * ‖y‖ := by
      simpa [hnorm] using hlip (t • y)
    nlinarith
  have hsub : ((inner ℝ (t • y) y - F (t • y) : ℝ) : EReal) ≤ spacelikeDual F y := by
    rw [EReal.coe_sub]
    exact TauCeti.sub_le_fenchelConjugate (B := innerₗ (EuclideanSpace ℝ (Fin 2)))
      (fun x ↦ (F x : EReal)) (t • y) y
  exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.mpr hreal) hsub

private lemma convex_epigraph_coe {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ | (F p.1 : EReal) ≤ (p.2 : EReal)} := by
  have heq : {p : EuclideanSpace ℝ (Fin 2) × ℝ | (F p.1 : EReal) ≤ (p.2 : EReal)} =
      {p : EuclideanSpace ℝ (Fin 2) × ℝ | p.1 ∈ Set.univ ∧ F p.1 ≤ p.2} := by
    ext p
    simp [EReal.coe_le_coe_iff]
  rw [heq]
  exact hconv.convex_epigraph

/-- Fenchel–Moreau biconjugate inversion for a continuous convex function `F`. -/
theorem fenchelConjugate_spacelikeDual {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hcont : Continuous F) (x : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))) (spacelikeDual F) x =
      (F x : EReal) := by
  have hlsc : LowerSemicontinuous (fun z ↦ (F z : EReal)) :=
    (continuous_coe_real_ereal.comp hcont).lowerSemicontinuous
  exact congr_fun
    (TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
      (convex_epigraph_coe hconv) hlsc (fun z ↦ EReal.coe_ne_bot (F z))) x

/-- Order reversal for Legendre–Fenchel duals of continuous convex functions. -/
theorem le_of_spacelikeDual_le {FPlus FMinus : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconvPlus : ConvexOn ℝ Set.univ FPlus) (hcontPlus : Continuous FPlus)
    (hconvMinus : ConvexOn ℝ Set.univ FMinus) (hcontMinus : Continuous FMinus)
    (hle : ∀ y, spacelikeDual FPlus y ≤ spacelikeDual FMinus y)
    (x : EuclideanSpace ℝ (Fin 2)) :
    FMinus x ≤ FPlus x := by
  have hanti := TauCeti.fenchelConjugate_antitone (B := innerₗ (EuclideanSpace ℝ (Fin 2))) hle x
  rw [fenchelConjugate_spacelikeDual hconvMinus hcontMinus x,
    fenchelConjugate_spacelikeDual hconvPlus hcontPlus x] at hanti
  exact EReal.coe_le_coe_iff.mp hanti

private lemma innerₗ_flip :
    (innerₗ (EuclideanSpace ℝ (Fin 2))).flip = innerₗ (EuclideanSpace ℝ (Fin 2)) := by
  ext u v
  simp only [LinearMap.flip_apply, innerₗ_apply_apply]
  exact real_inner_comm u v

/-- Subdifferential duality: `x` lies in the subdifferential of `spacelikeDual F` at `y` if and
only if `y = gradient F x`. -/
theorem mem_subdifferential_spacelikeDual_iff {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hd : Differentiable ℝ F)
    {x y : EuclideanSpace ℝ (Fin 2)} :
    x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (spacelikeDual F) y ↔
      y = gradient F x := by
  have hbi : TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ (Fin 2))).flip
      (spacelikeDual F) x = (F x : EReal) := by
    rw [innerₗ_flip]
    exact fenchelConjugate_spacelikeDual hconv hd.continuous x
  have hiff :
      x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2))) (spacelikeDual F) y ↔
        y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
          (fun z ↦ (F z : EReal)) x := by
    simpa [innerₗ_flip, spacelikeDual] using
      TauCeti.mem_subdifferential_fenchelConjugate_iff
        (B := innerₗ (EuclideanSpace ℝ (Fin 2))) (f := fun z ↦ (F z : EReal)) (y := y) hbi
  rw [hiff]
  have htoReal : (fun z ↦ ((F z : EReal)).toReal) = F := by
    ext z
    exact EReal.toReal_coe (F z)
  constructor
  · intro hy
    have hgrad := TauCeti.gradient_toReal_eq_of_mem_subdifferential hy
      (Filter.Eventually.of_forall fun z ↦ EReal.coe_ne_top (F z))
      (by simpa [htoReal] using hd x)
    simpa [htoReal] using hgrad.symm
  · rintro rfl
    have hmem := TauCeti.gradient_toReal_mem_subdifferential
      (convex_epigraph_coe hconv) (fun z ↦ EReal.coe_ne_bot (F z))
      (EReal.coe_ne_top (F x)) (by simpa [htoReal] using hd x)
    simpa [htoReal] using hmem

/-- The subgradient image of `S` under `spacelikeDual F` is the preimage `gradient F ⁻¹' S`. -/
theorem subgradientImage_spacelikeDual {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hd : Differentiable ℝ F)
    (S : Set (EuclideanSpace ℝ (Fin 2))) :
    TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin 2))) (spacelikeDual F) S =
      gradient F ⁻¹' S := by
  ext x
  simp [TauCeti.mem_subgradientImage_iff, mem_subdifferential_spacelikeDual_iff hconv hd]

/-- The Monge–Ampère measure of `spacelikeDual F` on any measurable set `S` equals the volume of
the gradient preimage of `S` intersected with the interior of the effective domain. -/
theorem mongeAmpereMeasure_spacelikeDual_eq {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hd : Differentiable ℝ F)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    TauCeti.mongeAmpereMeasure MeasureTheory.volume (spacelikeDual F) S =
      MeasureTheory.volume
        (gradient F ⁻¹' (S ∩ interior {y | spacelikeDual F y ≠ ⊤})) := by
  rw [TauCeti.mongeAmpereMeasure_apply MeasureTheory.volume (ν := MeasureTheory.volume)
    (spacelikeDual_convex_epigraph F) (spacelikeDual_ne_bot F)
    MeasureTheory.Measure.AbsolutelyContinuous.rfl hS,
    subgradientImage_spacelikeDual hconv hd]

/-- The Monge–Ampère measure of `spacelikeDual F` on a measurable subset `S` of the interior of
its effective domain equals `volume (gradient F ⁻¹' S)`. -/
theorem mongeAmpereMeasure_spacelikeDual {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hd : Differentiable ℝ F)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (hSint : S ⊆ interior {y | spacelikeDual F y ≠ ⊤}) :
    TauCeti.mongeAmpereMeasure MeasureTheory.volume (spacelikeDual F) S =
      MeasureTheory.volume (gradient F ⁻¹' S) := by
  rw [mongeAmpereMeasure_spacelikeDual_eq hconv hd hS, Set.inter_eq_left.mpr hSint]

/-- The Monge–Ampère measure of `spacelikeDual F` on any measurable set `S` is bounded above by
`volume (gradient F ⁻¹' S)`. -/
theorem mongeAmpereMeasure_spacelikeDual_le_volume_preimage {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hd : Differentiable ℝ F)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S) :
    TauCeti.mongeAmpereMeasure MeasureTheory.volume (spacelikeDual F) S ≤
      MeasureTheory.volume (gradient F ⁻¹' S) := by
  rw [mongeAmpereMeasure_spacelikeDual_eq hconv hd hS]
  exact measure_mono (Set.preimage_mono Set.inter_subset_left)

private lemma isPositive_fderiv_gradient {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc2 : ContDiff ℝ 2 F) (hconv : ConvexOn ℝ Set.univ F) (x : EuclideanSpace ℝ (Fin 2)) :
    ((fderiv ℝ (gradient F) x : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
      EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsPositive := by
  have hd : Differentiable ℝ F := hc2.differentiable (by norm_num)
  have hg1 : ContDiff ℝ 1 (gradient F) := hc2.gradient_right (by norm_num)
  exact hconv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
    (Filter.Eventually.of_forall hd) (hg1.differentiable one_ne_zero x).hasFDerivAt

private lemma inner_gradient_sub_nonneg {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hd : Differentiable ℝ F)
    (x₁ x₂ : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ inner ℝ (gradient F x₂ - gradient F x₁) (x₂ - x₁) := by
  have h1 := hconv.inner_gradient_sub_le (hd x₁) x₂
  have h2 := hconv.inner_gradient_sub_le (hd x₂) x₁
  have h2' : inner ℝ (gradient F x₂) (x₁ - x₂) = -inner ℝ (gradient F x₂) (x₂ - x₁) := by
    rw [← inner_neg_right, neg_sub]
  rw [inner_sub_left]
  linarith

private lemma injOn_gradient_det_pos {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hc2 : ContDiff ℝ 2 F) (hconv : ConvexOn ℝ Set.univ F) :
    Set.InjOn (gradient F) {x | 0 < (fderiv ℝ (gradient F) x).det} := by
  intro x₁ hx₁ x₂ _ hEq
  by_contra hne
  have hd : Differentiable ℝ F := hc2.differentiable (by norm_num)
  have hg1 : ContDiff ℝ 1 (gradient F) := hc2.gradient_right (by norm_num)
  set u : EuclideanSpace ℝ (Fin 2) := x₂ - x₁
  have hu : u ≠ 0 := sub_ne_zero.mpr (Ne.symm hne)
  set φ : ℝ → ℝ := fun t ↦ inner ℝ (gradient F (x₁ + t • u) - gradient F x₁) u
  have hmono : Monotone φ := by
    intro s t hst
    rcases eq_or_lt_of_le hst with rfl | hlt
    · exact le_rfl
    · have hts : 0 < t - s := sub_pos.mpr hlt
      have hdiff : (x₁ + t • u) - (x₁ + s • u) = (t - s) • u := by
        rw [sub_smul]; abel
      have hnn := inner_gradient_sub_nonneg hconv hd (x₁ + s • u) (x₁ + t • u)
      rw [hdiff, inner_smul_right] at hnn
      have hsub : inner ℝ (gradient F (x₁ + t • u) - gradient F (x₁ + s • u)) u =
          φ t - φ s := by
        simp only [φ, inner_sub_left]
        ring
      rw [hsub] at hnn
      nlinarith
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφ1 : φ 1 = 0 := by
    have h1 : x₁ + (1 : ℝ) • u = x₂ := by simp [u]
    simp only [φ, h1, hEq, sub_self, inner_zero_left]
  have hφ_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, φ t = 0 := fun t ht ↦
    le_antisymm (hφ1 ▸ hmono ht.2) (hφ0 ▸ hmono ht.1)
  have hderiv_zero : HasDerivWithinAt φ 0 (Set.Icc (0 : ℝ) 1) 0 := by
    have hconst : HasDerivWithinAt (fun _ : ℝ ↦ (0 : ℝ)) 0 (Set.Icc (0 : ℝ) 1) 0 :=
      hasDerivWithinAt_const 0 (Set.Icc 0 1) 0
    exact hconst.congr hφ_zero hφ0
  have hline : HasDerivAt (fun t : ℝ ↦ x₁ + t • u) u 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const u).const_add x₁
  have hcomp : HasDerivAt (fun t : ℝ ↦ gradient F (x₁ + t • u))
      (fderiv ℝ (gradient F) x₁ u) 0 := by
    have hfd : HasFDerivAt (gradient F) (fderiv ℝ (gradient F) x₁) (x₁ + (0 : ℝ) • u) := by
      simpa using (hg1.differentiable one_ne_zero x₁).hasFDerivAt
    exact hfd.comp_hasDerivAt 0 hline
  have hφ_deriv : HasDerivAt φ (inner ℝ (fderiv ℝ (gradient F) x₁ u) u) 0 := by
    have h := (hcomp.sub_const (gradient F x₁)).inner ℝ (hasDerivAt_const 0 u)
    simpa [φ] using h
  have hinner_zero : inner ℝ (fderiv ℝ (gradient F) x₁ u) u = 0 := by
    have huniq : UniqueDiffWithinAt ℝ (Set.Icc (0 : ℝ) 1) 0 :=
      uniqueDiffOn_Icc (by norm_num : (0 : ℝ) < 1) 0 ⟨le_rfl, zero_le_one⟩
    exact huniq.eq_deriv _ hφ_deriv.hasDerivWithinAt hderiv_zero
  have hpos := isPositive_fderiv_gradient hc2 hconv x₁
  have hker : LinearMap.ker
      ((fderiv ℝ (gradient F) x₁ : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
        EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) = ⊥ := by
    set e := (fderiv ℝ (gradient F) x₁).toContinuousLinearEquivOfDetNeZero (ne_of_gt hx₁)
    rw [LinearMap.ker_eq_bot]
    intro v w hvw
    apply e.injective
    simpa [e] using hvw
  obtain ⟨c, hcpos, hc⟩ := hpos.exists_pos_mul_norm_sq_le_re_inner hker
  have hcu := hc u
  simp only [RCLike.re_to_real, ContinuousLinearMap.coe_coe, hinner_zero] at hcu
  have hnorm_pos : 0 < ‖u‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hu)
  nlinarith

/-- Under a positive lower bound on the Hessian determinant, the interior of the effective domain
of `spacelikeDual F` is nonempty. -/
theorem interior_effectiveDomain_spacelikeDual_nonempty {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {C : ℝ} (hc2 : ContDiff ℝ 2 F) (hconv : ConvexOn ℝ Set.univ F)
    (hsp : ∀ x, ‖gradient F x‖ < 1) (hC : 0 < C)
    (hdet : ∀ x, C * (1 - ‖gradient F x‖ ^ 2) ^ 2 ≤ (fderiv ℝ (gradient F) x).det) :
    (interior {y | spacelikeDual F y ≠ ⊤}).Nonempty := by
  have hd : Differentiable ℝ F := hc2.differentiable (by norm_num)
  have hg1 : ContDiff ℝ 1 (gradient F) := hc2.gradient_right (by norm_num)
  have hdet0 : 0 < (fderiv ℝ (gradient F) 0).det := by
    have h1 : 0 < 1 - ‖gradient F 0‖ ^ 2 := by
      have hlt := hsp 0
      have hnn := norm_nonneg (gradient F 0)
      nlinarith
    exact lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos h1)) (hdet 0)
  set e : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    (fderiv ℝ (gradient F) 0).toContinuousLinearEquivOfDetNeZero hdet0.ne'
  have hfd : HasFDerivAt (gradient F) (e : _ →L[ℝ] _) 0 := by
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hg1.differentiable one_ne_zero 0).hasFDerivAt
  set φ := (hg1.contDiffAt (x := 0)).toOpenPartialHomeomorph (gradient F) hfd one_ne_zero
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ φ.source :=
    (hg1.contDiffAt (x := 0)).mem_toOpenPartialHomeomorph_source hfd one_ne_zero
  have hsub : φ.target ⊆ {y | spacelikeDual F y ≠ ⊤} := by
    intro y hy
    have hinv : gradient F (φ.symm y) = y := by
      have hcoe : (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = gradient F :=
        (hg1.contDiffAt (x := 0)).toOpenPartialHomeomorph_coe hfd one_ne_zero
      simpa [hcoe] using φ.right_inv hy
    have hmem : φ.symm y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (spacelikeDual F) y :=
      (mem_subdifferential_spacelikeDual_iff hconv hd).mpr hinv.symm
    exact TauCeti.ne_top_of_mem_subdifferential
      (B := innerₗ (EuclideanSpace ℝ (Fin 2))) hmem
  have hmem_target : gradient F 0 ∈ φ.target := by
    have hcoe : (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) = gradient F :=
      (hg1.contDiffAt (x := 0)).toOpenPartialHomeomorph_coe hfd one_ne_zero
    simpa [hcoe] using φ.map_source h0_mem
  exact ⟨gradient F 0, interior_maximal hsub φ.open_target hmem_target⟩

/-- Upper hyperbolic Monge–Ampère measure bound for `spacelikeDual F` under a lower bound on the
Hessian determinant of `F`. -/
theorem mongeAmpereMeasure_spacelikeDual_le {F : EuclideanSpace ℝ (Fin 2) → ℝ} {C : ℝ}
    (hc2 : ContDiff ℝ 2 F) (hconv : ConvexOn ℝ Set.univ F)
    (hsp : ∀ x, ‖gradient F x‖ < 1) (hC : 0 < C)
    (hdet : ∀ x, C * (1 - ‖gradient F x‖ ^ 2) ^ 2 ≤ (fderiv ℝ (gradient F) x).det)
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (hSball : S ⊆ Metric.ball 0 1) :
    TauCeti.mongeAmpereMeasure MeasureTheory.volume (spacelikeDual F) S ≤
      ∫⁻ y in S, ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹) ∂MeasureTheory.volume := by
  have hd : Differentiable ℝ F := hc2.differentiable (by norm_num)
  have hg1 : ContDiff ℝ 1 (gradient F) := hc2.gradient_right (by norm_num)
  have hdet_pos : ∀ x, 0 < (fderiv ℝ (gradient F) x).det := fun x ↦ by
    have h1 : 0 < 1 - ‖gradient F x‖ ^ 2 := by
      have hlt := hsp x
      have hnn := norm_nonneg (gradient F x)
      nlinarith
    exact lt_of_lt_of_le (mul_pos hC (sq_pos_of_pos h1)) (hdet x)
  have hs_meas : MeasurableSet (gradient F ⁻¹' S) :=
    hg1.continuous.measurable hS
  have hinj : Set.InjOn (gradient F) (gradient F ⁻¹' S) :=
    (injOn_gradient_det_pos hc2 hconv).mono (fun x _ ↦ hdet_pos x)
  have hfd : ∀ x ∈ gradient F ⁻¹' S,
      HasFDerivWithinAt (gradient F) (fderiv ℝ (gradient F) x) (gradient F ⁻¹' S) x :=
    fun x _ ↦ (hg1.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt
  set g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹)
  calc
    TauCeti.mongeAmpereMeasure MeasureTheory.volume (spacelikeDual F) S
        ≤ MeasureTheory.volume (gradient F ⁻¹' S) :=
      mongeAmpereMeasure_spacelikeDual_le_volume_preimage hconv hd hS
    _ = ∫⁻ _ in gradient F ⁻¹' S, (1 : ℝ≥0∞) ∂MeasureTheory.volume := by
      simp
    _ ≤ ∫⁻ x in gradient F ⁻¹' S,
          ENNReal.ofReal |(fderiv ℝ (gradient F) x).det| * g (gradient F x)
          ∂MeasureTheory.volume := by
      apply MeasureTheory.setLIntegral_mono' hs_meas
      intro x hx
      have hlt : ‖gradient F x‖ < 1 := by
        have hy : gradient F x ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1 := hSball hx
        simpa [Metric.mem_ball, dist_zero_right] using hy
      have h1 : 0 < 1 - ‖gradient F x‖ ^ 2 := by
        have hnn := norm_nonneg (gradient F x)
        nlinarith
      have hden : 0 < C * (1 - ‖gradient F x‖ ^ 2) ^ 2 := mul_pos hC (sq_pos_of_pos h1)
      have hdetx := hdet x
      have habs : |(fderiv ℝ (gradient F) x).det| = (fderiv ℝ (gradient F) x).det :=
        abs_of_pos (lt_of_lt_of_le hden hdetx)
      have hprod : 1 ≤ (fderiv ℝ (gradient F) x).det * (C * (1 - ‖gradient F x‖ ^ 2) ^ 2)⁻¹ := by
        rw [← div_eq_mul_inv, one_le_div hden]
        exact hdetx
      rw [← ENNReal.ofReal_one, habs, ← ENNReal.ofReal_mul (lt_of_lt_of_le hden hdetx).le]
      exact ENNReal.ofReal_le_ofReal hprod
    _ = ∫⁻ y in gradient F '' (gradient F ⁻¹' S), g y ∂MeasureTheory.volume :=
      (MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
        MeasureTheory.volume hs_meas hfd hinj g).symm
    _ ≤ ∫⁻ y in S, g y ∂MeasureTheory.volume :=
      MeasureTheory.lintegral_mono_set (Set.image_preimage_subset _ _)

private lemma det_id_add_smul_ge {H : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hH : (H : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).IsPositive)
    {c : ℝ} (hc : 0 ≤ c) :
    1 + c ^ 2 * H.det ≤ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + c • H).det := by
  let b := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  set HL : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) := H.toLinearMap
  set M : Matrix (Fin 2) (Fin 2) ℝ := LinearMap.toMatrix b b HL
  have hdetH : H.det = M.det := by
    change LinearMap.det HL = M.det
    exact (LinearMap.det_toMatrix b HL).symm
  have hdetSum :
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) + c • H).det =
        (1 + c • M).det := by
    change LinearMap.det (LinearMap.id + c • HL) = (1 + c • M).det
    rw [← LinearMap.det_toMatrix b (LinearMap.id + c • HL), map_add, map_smul,
      LinearMap.toMatrix_id]
  have hM00 : 0 ≤ M 0 0 := by
    have hdiag : M 0 0 = inner ℝ (HL (EuclideanSpace.basisFun (Fin 2) ℝ 0))
        (EuclideanSpace.basisFun (Fin 2) ℝ 0) := by
      change (LinearMap.toMatrix b b HL) 0 0 = _
      rw [LinearMap.toMatrix_apply, real_inner_comm]
      exact (EuclideanSpace.basisFun (Fin 2) ℝ).repr_apply_apply
        (HL (EuclideanSpace.basisFun (Fin 2) ℝ 0)) 0
    rw [hdiag]
    simpa using hH.re_inner_nonneg_left (EuclideanSpace.basisFun (Fin 2) ℝ 0)
  have hM11 : 0 ≤ M 1 1 := by
    have hdiag : M 1 1 = inner ℝ (HL (EuclideanSpace.basisFun (Fin 2) ℝ 1))
        (EuclideanSpace.basisFun (Fin 2) ℝ 1) := by
      change (LinearMap.toMatrix b b HL) 1 1 = _
      rw [LinearMap.toMatrix_apply, real_inner_comm]
      exact (EuclideanSpace.basisFun (Fin 2) ℝ).repr_apply_apply
        (HL (EuclideanSpace.basisFun (Fin 2) ℝ 1)) 1
    rw [hdiag]
    simpa using hH.re_inner_nonneg_left (EuclideanSpace.basisFun (Fin 2) ℝ 1)
  rw [hdetSum, hdetH, Matrix.det_fin_two, Matrix.det_fin_two]
  simp only [Matrix.add_apply, Matrix.one_apply, Matrix.smul_apply, smul_eq_mul,
    ite_true, Fin.reduceEq, ite_false, zero_add]
  nlinarith

private lemma ereal_le_sub_of_add_le {a : EReal} {r s : ℝ}
    (h : a + (r : EReal) ≤ (s : EReal)) : a ≤ ((s - r : ℝ) : EReal) := by
  induction a with
  | bot => exact bot_le
  | top => simp at h
  | coe x =>
    rw [← EReal.coe_add, EReal.coe_le_coe_iff] at h
    exact EReal.coe_le_coe_iff.mpr (by linarith)

private lemma convex_epigraph_add_quad (F : EuclideanSpace ℝ (Fin 2) → ℝ) {ε : ℝ} (hε : 0 < ε)
    (η : ℝ) :
    Convex ℝ {p : EuclideanSpace ℝ (Fin 2) × ℝ |
      spacelikeDual F p.1 + ((ε * (‖p.1‖ ^ 2 - 1) - η : ℝ) : EReal) ≤ (p.2 : EReal)} := by
  set q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ε * (‖y‖ ^ 2 - 1) - η
  have hq_conv : ConvexOn ℝ Set.univ q := by
    refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    have hnorm : ‖a • x + b • y‖ ≤ a * ‖x‖ + b * ‖y‖ := by
      calc
        ‖a • x + b • y‖ ≤ ‖a • x‖ + ‖b • y‖ := norm_add_le _ _
        _ = a * ‖x‖ + b * ‖y‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hsq : ‖a • x + b • y‖ ^ 2 ≤ a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 := by
      have h1 : ‖a • x + b • y‖ ^ 2 ≤ (a * ‖x‖ + b * ‖y‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hnorm 2
      have h2 : a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - (a * ‖x‖ + b * ‖y‖) ^ 2 =
          a * b * (‖x‖ - ‖y‖) ^ 2 := by
        have ha' : a = 1 - b := by linarith
        rw [ha']
        ring
      have h3 : 0 ≤ a * b * (‖x‖ - ‖y‖) ^ 2 :=
        mul_nonneg (mul_nonneg ha hb) (sq_nonneg _)
      linarith
    have hlin : a * (ε * (‖x‖ ^ 2 - 1) - η) + b * (ε * (‖y‖ ^ 2 - 1) - η) =
        ε * (a * ‖x‖ ^ 2 + b * ‖y‖ ^ 2 - 1) - η := by
      have ha' : a = 1 - b := by linarith
      rw [ha']
      ring
    simp only [q, smul_eq_mul]
    rw [hlin]
    nlinarith
  intro p hp r hr a b ha hb hab
  have hp' : (p.1, p.2 - q p.1) ∈
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | spacelikeDual F z.1 ≤ (z.2 : EReal)} :=
    ereal_le_sub_of_add_le hp
  have hr' : (r.1, r.2 - q r.1) ∈
      {z : EuclideanSpace ℝ (Fin 2) × ℝ | spacelikeDual F z.1 ≤ (z.2 : EReal)} :=
    ereal_le_sub_of_add_le hr
  have hcomb : spacelikeDual F (a • p.1 + b • r.1) ≤
      ((a * (p.2 - q p.1) + b * (r.2 - q r.1) : ℝ) : EReal) := by
    simpa [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
      spacelikeDual_convex_epigraph F hp' hr' ha hb hab
  have hqle : q (a • p.1 + b • r.1) ≤ a * q p.1 + b * q r.1 :=
    hq_conv.2 (Set.mem_univ _) (Set.mem_univ _) ha hb hab
  have hlin : a * (p.2 - q p.1) + b * (r.2 - q r.1) + q (a • p.1 + b • r.1) ≤
      a * p.2 + b * r.2 := by
    linarith
  have hstep : spacelikeDual F (a • p.1 + b • r.1) + (q (a • p.1 + b • r.1) : EReal) ≤
      ((a * (p.2 - q p.1) + b * (r.2 - q r.1) : ℝ) : EReal) +
        (q (a • p.1 + b • r.1) : EReal) :=
    add_le_add_left hcomb _
  rw [← EReal.coe_add] at hstep
  exact hstep.trans (EReal.coe_le_coe_iff.mpr (by simpa [smul_eq_mul] using hlin))

/-- Lower hyperbolic Monge–Ampère measure bound for `spacelikeDual F` perturbed by a quadratic
barrier `ε * (‖y‖ ^ 2 - 1) - η`, under an upper bound on the Hessian determinant of `F`. -/
theorem le_mongeAmpereMeasure_spacelikeDual_add_quad {F : EuclideanSpace ℝ (Fin 2) → ℝ}
    {C ε : ℝ} (hc2 : ContDiff ℝ 2 F) (hconv : ConvexOn ℝ Set.univ F)
    (hsp : ∀ x, ‖gradient F x‖ < 1) (hC : 0 < C)
    (hdet : ∀ x, (fderiv ℝ (gradient F) x).det ≤ C * (1 - ‖gradient F x‖ ^ 2) ^ 2)
    (hε : 0 < ε) (η : ℝ) {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : MeasurableSet S)
    (hSint : S ⊆ interior {y | spacelikeDual F y ≠ ⊤}) :
    ∫⁻ y in S, ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹ + 4 * ε ^ 2) ∂MeasureTheory.volume ≤
      TauCeti.mongeAmpereMeasure MeasureTheory.volume
        (fun y ↦ spacelikeDual F y + ((ε * (‖y‖ ^ 2 - 1) - η : ℝ) : EReal)) S := by
  have hd : Differentiable ℝ F := hc2.differentiable (by norm_num)
  have hg1 : ContDiff ℝ 1 (gradient F) := hc2.gradient_right (by norm_num)
  set q : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ ε * (‖y‖ ^ 2 - 1) - η
  set v : EuclideanSpace ℝ (Fin 2) → EReal := fun y ↦ spacelikeDual F y + (q y : EReal)
  have hv_bot : ∀ y, v y ≠ ⊥ := fun y ↦
    EReal.add_ne_bot_iff.mpr ⟨spacelikeDual_ne_bot F y, EReal.coe_ne_bot (q y)⟩
  have hv_dom : {y | v y ≠ ⊤} = {y | spacelikeDual F y ≠ ⊤} := by
    ext y
    simp only [Set.mem_ofPred_eq, v, ne_eq, EReal.add_eq_top_iff, EReal.coe_ne_top,
      EReal.coe_ne_bot, and_false, or_false, not_false_eq_true, and_true]
  have hv_MA : TauCeti.mongeAmpereMeasure MeasureTheory.volume v S =
      MeasureTheory.volume (TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin 2))) v S) := by
    rw [TauCeti.mongeAmpereMeasure_apply MeasureTheory.volume (ν := MeasureTheory.volume)
      (convex_epigraph_add_quad F hε η) hv_bot
      MeasureTheory.Measure.AbsolutelyContinuous.rfl hS, hv_dom, Set.inter_eq_left.mpr hSint]
  set Φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun x ↦ x + (2 * ε) • gradient F x
  have hΦ_fderiv : ∀ x, HasFDerivAt Φ
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
        (2 * ε) • fderiv ℝ (gradient F) x) x := fun x ↦
    (hasFDerivAt_id x).add ((hg1.differentiable one_ne_zero x).hasFDerivAt.const_smul (2 * ε))
  have hΦ_inj : Function.Injective Φ := by
    intro x₁ x₂ hEq
    have hdiff : Φ x₂ - Φ x₁ = (x₂ - x₁) + (2 * ε) • (gradient F x₂ - gradient F x₁) := by
      simp only [Φ, smul_sub]
      abel
    have h0 : inner ℝ (Φ x₂ - Φ x₁) (x₂ - x₁) = 0 := by simp [hEq]
    rw [hdiff, inner_add_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq] at h0
    have hmon := inner_gradient_sub_nonneg hconv hd x₁ x₂
    have hnorm0 : ‖x₂ - x₁‖ ^ 2 = 0 := by nlinarith
    exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))).symm
  have hΦ_sub : Φ '' (gradient F ⁻¹' S) ⊆
      TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin 2))) v S := by
    rintro _ ⟨x, hx, rfl⟩
    rw [TauCeti.mem_subgradientImage_iff]
    refine ⟨gradient F x, hx, ?_⟩
    have hx_sub : x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
        (spacelikeDual F) (gradient F x) :=
      (mem_subdifferential_spacelikeDual_iff hconv hd).mpr rfl
    rw [TauCeti.mem_subdifferential_iff] at hx_sub ⊢
    refine ⟨hv_bot _, ?_, ?_⟩
    · simp only [v, ne_eq, EReal.add_eq_top_iff, EReal.coe_ne_top, EReal.coe_ne_bot,
        and_false, or_false, not_false_eq_true, and_true]
      exact hx_sub.2.1
    · intro y'
      set y := gradient F x
      have hquad : q y + inner ℝ (y' - y) ((2 * ε) • y) ≤ q y' := by
        have hsq : ‖y' - y‖ ^ 2 = ‖y'‖ ^ 2 - 2 * inner ℝ y' y + ‖y‖ ^ 2 :=
          norm_sub_sq_real y' y
        have h1 : inner ℝ (y' - y) ((2 * ε) • y) = 2 * ε * (inner ℝ y' y - ‖y‖ ^ 2) := by
          rw [inner_smul_right, inner_sub_left, real_inner_self_eq_norm_sq]
        have hnn : 0 ≤ ε * ‖y' - y‖ ^ 2 := mul_nonneg hε.le (sq_nonneg _)
        simp only [q]
        nlinarith
      have h1 := hx_sub.2.2 y'
      have hinner_split :
          (innerₗ (EuclideanSpace ℝ (Fin 2)) (y' - y) (Φ x) : EReal) =
            (innerₗ (EuclideanSpace ℝ (Fin 2)) (y' - y) x : EReal) +
              (inner ℝ (y' - y) ((2 * ε) • y) : EReal) := by
        rw [← EReal.coe_add]
        congr 1
        simp only [innerₗ_apply_apply, Φ, y]
        exact inner_add_right (y' - gradient F x) x ((2 * ε) • gradient F x)
      rw [hinner_split]
      calc
        spacelikeDual F y + (q y : EReal) +
            ((innerₗ (EuclideanSpace ℝ (Fin 2)) (y' - y) x : EReal) +
              (inner ℝ (y' - y) ((2 * ε) • y) : EReal))
            = (spacelikeDual F y + (innerₗ (EuclideanSpace ℝ (Fin 2)) (y' - y) x : EReal)) +
                ((q y + inner ℝ (y' - y) ((2 * ε) • y) : ℝ) : EReal) := by
          rw [EReal.coe_add]
          ac_rfl
        _ ≤ spacelikeDual F y' + (q y' : EReal) :=
          add_le_add h1 (EReal.coe_le_coe_iff.mpr hquad)
  set A : Set (EuclideanSpace ℝ (Fin 2)) := {x | 0 < (fderiv ℝ (gradient F) x).det}
  have hA_open : IsOpen A := by
    have hcont_det : Continuous (fun x ↦ (fderiv ℝ (gradient F) x).det) :=
      ContinuousLinearMap.continuous_det.comp (hg1.continuous_fderiv one_ne_zero)
    exact isOpen_lt continuous_const hcont_det
  have hAc_vol : MeasureTheory.volume (gradient F '' Aᶜ) = 0 := by
    have hle := MeasureTheory.addHaar_image_le_lintegral_abs_det_fderiv
      MeasureTheory.volume hA_open.measurableSet.compl
      (fun x _ ↦ (hg1.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
    have hzero : ∫⁻ x in Aᶜ, ENNReal.ofReal |(fderiv ℝ (gradient F) x).det| ∂MeasureTheory.volume =
        0 := by
      have hcont_det : Continuous (fun x ↦ (fderiv ℝ (gradient F) x).det) :=
        ContinuousLinearMap.continuous_det.comp (hg1.continuous_fderiv one_ne_zero)
      have hmeas_det : Measurable (fun x ↦ ENNReal.ofReal |(fderiv ℝ (gradient F) x).det|) :=
        (ENNReal.continuous_ofReal.comp (continuous_abs.comp hcont_det)).measurable
      rw [MeasureTheory.setLIntegral_eq_zero_iff'
        hA_open.measurableSet.compl hmeas_det.aemeasurable]
      refine Filter.Eventually.of_forall fun x hx ↦ ?_
      have hnn : 0 ≤ (fderiv ℝ (gradient F) x).det :=
        (isPositive_fderiv_gradient hc2 hconv x).det_nonneg
      have hnp : ¬ 0 < (fderiv ℝ (gradient F) x).det := hx
      have hdet0 : (fderiv ℝ (gradient F) x).det = 0 := le_antisymm (not_lt.mp hnp) hnn
      simp [hdet0]
    exact nonpos_iff_eq_zero.mp (hle.trans_eq hzero)
  set B : Set (EuclideanSpace ℝ (Fin 2)) := gradient F ⁻¹' S ∩ A
  have hB_meas : MeasurableSet B := (hg1.continuous.measurable hS).inter hA_open.measurableSet
  have hdiff_null : MeasureTheory.volume (S \ (gradient F '' B)) = 0 := by
    have hae := TauCeti.ae_eventually_ne_top_and_differentiableAt_toReal
      (μ := MeasureTheory.volume) (spacelikeDual_convex_epigraph F) (spacelikeDual_ne_bot F)
    have hbad_null : MeasureTheory.volume
        {y | ¬ (spacelikeDual F y ≠ ⊤ →
          (∀ᶠ y' in 𝓝 y, spacelikeDual F y' ≠ ⊤) ∧
            DifferentiableAt ℝ (fun y' ↦ (spacelikeDual F y').toReal) y)} = 0 := hae
    have hsub_null : S \ (gradient F '' B) ⊆
        {y | ¬ (spacelikeDual F y ≠ ⊤ →
          (∀ᶠ y' in 𝓝 y, spacelikeDual F y' ≠ ⊤) ∧
            DifferentiableAt ℝ (fun y' ↦ (spacelikeDual F y').toReal) y)} ∪
          gradient F '' Aᶜ := by
      intro y hy
      by_cases hdiff : spacelikeDual F y ≠ ⊤ →
          (∀ᶠ y' in 𝓝 y, spacelikeDual F y' ≠ ⊤) ∧
            DifferentiableAt ℝ (fun y' ↦ (spacelikeDual F y').toReal) y
      · right
        have hy_ne_top : spacelikeDual F y ≠ ⊤ := interior_subset (hSint hy.1)
        have hda := (hdiff hy_ne_top).2
        set x := gradient (fun y' ↦ (spacelikeDual F y').toReal) y
        have hx_mem : x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ (Fin 2)))
            (spacelikeDual F) y :=
          TauCeti.gradient_toReal_mem_subdifferential
            (spacelikeDual_convex_epigraph F) (spacelikeDual_ne_bot F) hy_ne_top hda
        have hgx : gradient F x = y :=
          ((mem_subdifferential_spacelikeDual_iff hconv hd).mp hx_mem).symm
        have hxA : x ∉ A := by
          intro hxA
          exact hy.2 ⟨x, ⟨by simpa [hgx] using hy.1, hxA⟩, hgx⟩
        exact ⟨x, hxA, hgx⟩
      · left
        exact hdiff
    exact measure_mono_null hsub_null (measure_union_null hbad_null hAc_vol)
  have hrestrict_eq :
      MeasureTheory.volume.restrict S = MeasureTheory.volume.restrict (gradient F '' B) := by
    apply MeasureTheory.Measure.restrict_congr_set
    have hsub : gradient F '' B ⊆ S := by
      rintro _ ⟨x, hx, rfl⟩
      exact hx.1
    rw [MeasureTheory.ae_eq_set]
    exact ⟨hdiff_null, by simp [Set.sdiff_eq_empty.mpr hsub]⟩
  set g : EuclideanSpace ℝ (Fin 2) → ℝ≥0∞ :=
    fun y ↦ ENNReal.ofReal ((C * (1 - ‖y‖ ^ 2) ^ 2)⁻¹ + 4 * ε ^ 2)
  have hs_meas : MeasurableSet (gradient F ⁻¹' S) := hg1.continuous.measurable hS
  calc
    ∫⁻ y in S, g y ∂MeasureTheory.volume
        = ∫⁻ y in gradient F '' B, g y ∂MeasureTheory.volume := by
      rw [hrestrict_eq]
    _ = ∫⁻ x in B, ENNReal.ofReal |(fderiv ℝ (gradient F) x).det| * g (gradient F x)
          ∂MeasureTheory.volume :=
      MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
        MeasureTheory.volume hB_meas
        (fun x _ ↦ (hg1.differentiable one_ne_zero x).hasFDerivAt.hasFDerivWithinAt)
        ((injOn_gradient_det_pos hc2 hconv).mono Set.inter_subset_right) g
    _ ≤ ∫⁻ x in B, ENNReal.ofReal
          |(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
              (2 * ε) • fderiv ℝ (gradient F) x).det|
          ∂MeasureTheory.volume := by
      apply MeasureTheory.setLIntegral_mono' hB_meas
      intro x hx
      have hxA : 0 < (fderiv ℝ (gradient F) x).det := hx.2
      have h1 : 0 < 1 - ‖gradient F x‖ ^ 2 := by
        have hlt := hsp x
        have hnn := norm_nonneg (gradient F x)
        nlinarith
      have hden : 0 < C * (1 - ‖gradient F x‖ ^ 2) ^ 2 := mul_pos hC (sq_pos_of_pos h1)
      have hdetx := hdet x
      have hbound1 :
          (fderiv ℝ (gradient F) x).det *
            ((C * (1 - ‖gradient F x‖ ^ 2) ^ 2)⁻¹ + 4 * ε ^ 2) ≤
            1 + (2 * ε) ^ 2 * (fderiv ℝ (gradient F) x).det := by
        have hdiv : (fderiv ℝ (gradient F) x).det * (C * (1 - ‖gradient F x‖ ^ 2) ^ 2)⁻¹ ≤ 1 := by
          rw [← div_eq_mul_inv, div_le_one hden]
          exact hdetx
        nlinarith
      have hbound2 := det_id_add_smul_ge
        (isPositive_fderiv_gradient hc2 hconv x) (by linarith : 0 ≤ 2 * ε)
      have hPhi_pos :
          0 ≤ (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
            (2 * ε) • fderiv ℝ (gradient F) x).det := by
        nlinarith [sq_nonneg (2 * ε)]
      rw [abs_of_pos hxA, abs_of_nonneg hPhi_pos, ← ENNReal.ofReal_mul hxA.le]
      exact ENNReal.ofReal_le_ofReal (hbound1.trans hbound2)
    _ ≤ ∫⁻ x in gradient F ⁻¹' S, ENNReal.ofReal
          |(ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)) +
              (2 * ε) • fderiv ℝ (gradient F) x).det|
          ∂MeasureTheory.volume :=
      MeasureTheory.lintegral_mono_set Set.inter_subset_left
    _ = ∫⁻ _ in Φ '' (gradient F ⁻¹' S), (1 : ℝ≥0∞) ∂MeasureTheory.volume := by
      simpa using (MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul
        MeasureTheory.volume hs_meas
        (fun x _ ↦ (hΦ_fderiv x).hasFDerivWithinAt)
        hΦ_inj.injOn (fun _ ↦ (1 : ℝ≥0∞))).symm
    _ = MeasureTheory.volume (Φ '' (gradient F ⁻¹' S)) := by
      simp
    _ ≤ MeasureTheory.volume
          (TauCeti.subgradientImage (innerₗ (EuclideanSpace ℝ (Fin 2))) v S) :=
      measure_mono hΦ_sub
    _ = TauCeti.mongeAmpereMeasure MeasureTheory.volume v S :=
      hv_MA.symm

end PaperLib.Lorentzian
