/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Complex.AnnulusDistortion.Essential
public import PaperLib.Analysis.Complex.AnnulusHardy.Basic
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.Analysis.Complex.ThricePuncturedSphere.CylindricalEnds

import PaperLib.Analysis.Complex.AnnulusHardy.Functionals
import Mathlib.Analysis.Complex.Circle
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.Normed.Group.InfiniteSum
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.MetricSpace.Basic
import TauCeti.Analysis.Complex.Annulus.Basic
import TauCeti.Analysis.Complex.Conformal.Inverse.Function
import TauCeti.Analysis.Complex.Laurent.Series
import TauCeti.Analysis.Complex.ThricePuncturedSphere.EndCoordinate
import TauCeti.MeasureTheory.Integral.Circle.Haar

/-!
# Cylindrical Ends, Conformal Annulus Modulus, and Annular Hardy–Hilbert Pullbacks

This module bridges the period-one cylindrical end coordinates of the thrice-punctured sphere
(`TauCeti.Analysis.Complex.ThricePuncturedSphere`), conformal annuli and Grötzsch ring-modulus
distortion (`PaperLib.Analysis.Complex.AnnulusDistortion`), and the annular Hardy–Hilbert space
`Complex.AnnulusHardySpace` (`PaperLib.Analysis.Complex.AnnulusHardy`).

## Main definitions

* `PaperLib.Analysis.PolygonAnnulusHardyInterop.cylindricalCollar`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.negativeCollar`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.cylindricalLiftImage`: truncated cylindrical
  collars of puncture neighborhoods in `ℂ` and lifted exponential strip images.
* `PaperLib.Analysis.PolygonAnnulusHardyInterop.hardyHalfHeight`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.cylindricalSliceFun`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.cylindricalSliceLp`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.cylindricalBoundaryPullback`: cylindrical slice
  maps and isometric Laurent–Fourier boundary pullback from `Complex.AnnulusHardySpace r` into
  `L^2(ℝ/ℤ) × L^2(ℝ/ℤ)`.

## Main results

* `PaperLib.Analysis.PolygonAnnulusHardyInterop.truncatedCylinder_conformalAnnulus_modulus`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.negativeCollar_conformalAnnulus_modulus`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.cylindricalLiftImage_conformalAnnulus_modulus`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.expNegStrip_conformalAnnulus_modulus`:
  concentric annulus identification, conformal rigidity, and exact `Complex.ringModulus` formulas.
* `PaperLib.Analysis.PolygonAnnulusHardyInterop.cylindricalCollar_isEssentialSubannulus`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.ringModulus_subadditivity_nestedCylinders`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.sum_ringModulus_nestedCylinders_le`: essential
  subannulus compatibility and Grötzsch superadditivity for nested cylindrical collars.
* `PaperLib.Analysis.PolygonAnnulusHardyInterop.annulusHardy_cylindricalPullback_isometry`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.tendsto_cylindricalSlice_radialSqMean_add`:
  isometric Laurent–Fourier boundary pullback and radial slice convergence.
* `PaperLib.Analysis.PolygonAnnulusHardyInterop.radialSqMean_threeCircles_logConvex`,
  `PaperLib.Analysis.PolygonAnnulusHardyInterop.radialSqMean_le_rpow_annulusExponent`: Hardy
  three-circles log-convexity for `Complex.radialSqMean` and comparison with `circleMaxNorm`.

## References

* O. Lehto and K. I. Virtanen, *Quasiconformal Mappings in the Plane*, Springer-Verlag, 1973,
  DOI `10.1007/978-3-642-65513-5`.
* L. V. Ahlfors, *Conformal Invariants: Topics in Geometric Function Theory*, McGraw-Hill, 1973.
* J. B. Garnett, *Bounded Analytic Functions*, Springer, 2007, DOI `10.1007/0-387-49763-3`.
* W. Rudin, *Real and Complex Analysis*, 3rd ed., McGraw-Hill, 1987, ISBN `0-07-100276-6`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped ComplexConjugate ENNReal InnerProductSpace Real Topology

namespace PaperLib.Analysis.PolygonAnnulusHardyInterop

open TauCeti.ThricePuncturedSphere

/-! ### Section 1: Truncated Cylindrical Collars and Conformal Ring Modulus -/

section CylindricalCollars

/-- The image in `ℂ` of the truncated positive period-one cylindrical end at puncture `q` over the
open height interval `(s₁, s₂)`. When `0 ≤ s₁ < s₂`, this is a concentric open annulus around the
puncture coordinate center of `q`. -/
def cylindricalCollar (q : Puncture) (s₁ s₂ : ℝ) : Set ℂ :=
  ((↑) : TauCeti.ThricePuncturedSphere → ℂ) ''
    ((↑) '' (q.cylindricalEnd '' {p : Set.Ioi (0 : ℝ) × AddCircle (1 : ℝ) |
      (p.1 : ℝ) ∈ Set.Ioo s₁ s₂}))

/-- Definitional unfolding of `cylindricalCollar`. -/
theorem cylindricalCollar_def (q : Puncture) (s₁ s₂ : ℝ) :
    cylindricalCollar q s₁ s₂ =
      ((↑) : TauCeti.ThricePuncturedSphere → ℂ) ''
        ((↑) '' (q.cylindricalEnd '' {p : Set.Ioi (0 : ℝ) × AddCircle (1 : ℝ) |
          (p.1 : ℝ) ∈ Set.Ioo s₁ s₂})) := by
  unfold cylindricalCollar; rfl

/-- The image in `ℂ` of the truncated negative period-one cylindrical end at `∞` over the open
height interval `(s₁, s₂)`. -/
def negativeCollar (s₁ s₂ : ℝ) : Set ℂ :=
  ((↑) : TauCeti.ThricePuncturedSphere → ℂ) ''
    ((↑) '' (Puncture.negativeEnd '' {p : Set.Iio (0 : ℝ) × AddCircle (1 : ℝ) |
      (p.1 : ℝ) ∈ Set.Ioo s₁ s₂}))

/-- Definitional unfolding of `negativeCollar`. -/
theorem negativeCollar_def (s₁ s₂ : ℝ) :
    negativeCollar s₁ s₂ =
      ((↑) : TauCeti.ThricePuncturedSphere → ℂ) ''
        ((↑) '' (Puncture.negativeEnd '' {p : Set.Iio (0 : ℝ) × AddCircle (1 : ℝ) |
          (p.1 : ℝ) ∈ Set.Ioo s₁ s₂})) := by
  unfold negativeCollar; rfl

/-- The image of the vertical strip `{z : ℂ | z.re ∈ Set.Ioo s₁ s₂}` under the holomorphic
exponential lift `q.cylindricalEndLift`. -/
def cylindricalLiftImage (q : Puncture) (s₁ s₂ : ℝ) : Set ℂ :=
  q.cylindricalEndLift '' {z : ℂ | z.re ∈ Set.Ioo s₁ s₂}

/-- Definitional unfolding of `cylindricalLiftImage`. -/
theorem cylindricalLiftImage_def (q : Puncture) (s₁ s₂ : ℝ) :
    cylindricalLiftImage q s₁ s₂ = q.cylindricalEndLift '' {z : ℂ | z.re ∈ Set.Ioo s₁ s₂} := by
  unfold cylindricalLiftImage; rfl

@[grind =]
theorem mem_cylindricalCollar_iff {q : Puncture} {s₁ s₂ : ℝ} {w : ℂ} :
    w ∈ cylindricalCollar q s₁ s₂ ↔
      ∃ (s : Set.Ioi (0 : ℝ)) (t : AddCircle (1 : ℝ)),
        (s : ℝ) ∈ Set.Ioo s₁ s₂ ∧
          ((q.cylindricalEnd (s, t) : TauCeti.ThricePuncturedSphere) : ℂ) = w := by
  simp only [cylindricalCollar_def, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨s, t⟩, hs, rfl⟩, rfl⟩, rfl⟩
    exact ⟨s, t, hs, rfl⟩
  · rintro ⟨s, t, hs, rfl⟩
    exact ⟨_, ⟨_, ⟨(s, t), hs, rfl⟩, rfl⟩, rfl⟩

@[grind =]
theorem mem_negativeCollar_iff {s₁ s₂ : ℝ} {w : ℂ} :
    w ∈ negativeCollar s₁ s₂ ↔
      ∃ (s : Set.Iio (0 : ℝ)) (t : AddCircle (1 : ℝ)),
        (s : ℝ) ∈ Set.Ioo s₁ s₂ ∧
          ((Puncture.negativeEnd (s, t) : TauCeti.ThricePuncturedSphere) : ℂ) = w := by
  simp only [negativeCollar_def, Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨_, ⟨_, ⟨⟨s, t⟩, hs, rfl⟩, rfl⟩, rfl⟩
    exact ⟨s, t, hs, rfl⟩
  · rintro ⟨s, t, hs, rfl⟩
    exact ⟨_, ⟨_, ⟨(s, t), hs, rfl⟩, rfl⟩, rfl⟩

@[grind =]
theorem mem_cylindricalLiftImage_iff {q : Puncture} {s₁ s₂ : ℝ} {w : ℂ} :
    w ∈ cylindricalLiftImage q s₁ s₂ ↔
      ∃ z : ℂ, z.re ∈ Set.Ioo s₁ s₂ ∧ q.cylindricalEndLift z = w := by
  rw [cylindricalLiftImage_def]; exact Set.mem_image _ _ _

/-- Monotonicity of `cylindricalCollar q` with respect to nested height intervals. -/
theorem cylindricalCollar_mono (q : Puncture) {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    cylindricalCollar q a₁ b₁ ⊆ cylindricalCollar q a₂ b₂ := by
  intro w hw
  rcases mem_cylindricalCollar_iff.mp hw with ⟨s, t, hs, rfl⟩
  exact mem_cylindricalCollar_iff.mpr ⟨s, t, ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩, rfl⟩

/-- Monotonicity of `negativeCollar` with respect to nested height intervals. -/
theorem negativeCollar_mono {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    negativeCollar a₁ b₁ ⊆ negativeCollar a₂ b₂ := by
  intro w hw
  rcases mem_negativeCollar_iff.mp hw with ⟨s, t, hs, rfl⟩
  exact mem_negativeCollar_iff.mpr ⟨s, t, ⟨ha.trans_lt hs.1, hs.2.trans_le hb⟩, rfl⟩

/-- Monotonicity of `cylindricalLiftImage q` with respect to nested strip intervals. -/
theorem cylindricalLiftImage_mono (q : Puncture) {a₁ b₁ a₂ b₂ : ℝ} (ha : a₂ ≤ a₁) (hb : b₁ ≤ b₂) :
    cylindricalLiftImage q a₁ b₁ ⊆ cylindricalLiftImage q a₂ b₂ := by
  intro w hw
  rcases mem_cylindricalLiftImage_iff.mp hw with ⟨z, hz, rfl⟩
  exact mem_cylindricalLiftImage_iff.mpr ⟨z, ⟨ha.trans_lt hz.1, hz.2.trans_le hb⟩, rfl⟩

/-- The negative cylindrical collar over `(s₁, s₂)` agrees with the positive collar at `∞` over
`(-s₂, -s₁)`. -/
theorem negativeCollar_eq_cylindricalCollar_inf (s₁ s₂ : ℝ) :
    negativeCollar s₁ s₂ = cylindricalCollar Puncture.inf (-s₂) (-s₁) := by
  ext w
  simp only [mem_negativeCollar_iff, mem_cylindricalCollar_iff]
  constructor
  · rintro ⟨s, t, hs, hw⟩
    refine ⟨⟨-(s : ℝ), neg_pos.mpr s.2⟩, -t, ⟨neg_lt_neg hs.2, neg_lt_neg hs.1⟩, ?_⟩
    simpa [Puncture.negativeEnd_apply] using hw
  · rintro ⟨s, t, hs, hw⟩
    refine ⟨⟨-(s : ℝ), neg_lt_zero.mpr s.2⟩, -t, ⟨by linarith [hs.2], by linarith [hs.1]⟩, ?_⟩
    have heq : Puncture.negativeEnd (⟨-(s : ℝ), neg_lt_zero.mpr s.2⟩, -t) =
        Puncture.inf.cylindricalEnd (s, t) := by
      rw [Puncture.negativeEnd_apply]
      congr 1
      ext <;> simp
    rw [heq]
    exact hw

/-- Distinct punctures have disjoint cylindrical collars in `ℂ`. -/
theorem cylindricalCollar_disjoint_of_puncture_ne {q r : Puncture} (hqr : q ≠ r)
    (s₁ s₂ t₁ t₂ : ℝ) : Disjoint (cylindricalCollar q s₁ s₂) (cylindricalCollar r t₁ t₂) := by
  rw [Set.disjoint_left]
  intro w hq hr
  rcases mem_cylindricalCollar_iff.mp hq with ⟨sq, tq, -, rfl⟩
  rcases mem_cylindricalCollar_iff.mp hr with ⟨sr, tr, -, heq⟩
  have hval : (q.cylindricalEnd (sq, tq) : TauCeti.ThricePuncturedSphere) =
      (r.cylindricalEnd (sr, tr) : TauCeti.ThricePuncturedSphere) := Subtype.ext heq.symm
  exact Set.disjoint_left.mp (Puncture.disjoint_range_cylindricalEnd hqr)
    ⟨(sq, tq), rfl⟩ ⟨(sr, tr), hval.symm⟩

/-- Truncated collars at the same puncture over disjoint height intervals are disjoint. -/
theorem cylindricalCollar_disjoint_of_le (q : Puncture) {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≤ a₂) :
    Disjoint (cylindricalCollar q a₁ b₁) (cylindricalCollar q a₂ b₂) := by
  rw [Set.disjoint_left]
  intro w h₁ h₂
  rcases mem_cylindricalCollar_iff.mp h₁ with ⟨s₁, t₁, hs₁, rfl⟩
  rcases mem_cylindricalCollar_iff.mp h₂ with ⟨s₂, t₂, hs₂, heq⟩
  have hp : (s₁, t₁) = (s₂, t₂) := q.cylindricalEnd.injective (Subtype.ext (Subtype.ext heq.symm))
  have hs_eq : (s₁ : ℝ) = (s₂ : ℝ) := congrArg (fun p ↦ (p.1 : ℝ)) hp
  linarith [hs₁.2, hs₂.1]

/-- Negative cylindrical collars over disjoint height intervals are disjoint. -/
theorem negativeCollar_disjoint_of_le {a₁ b₁ a₂ b₂ : ℝ} (h : b₁ ≤ a₂) :
    Disjoint (negativeCollar a₁ b₁) (negativeCollar a₂ b₂) := by
  rw [negativeCollar_eq_cylindricalCollar_inf, negativeCollar_eq_cylindricalCollar_inf]
  exact (cylindricalCollar_disjoint_of_le Puncture.inf (neg_le_neg h)).symm

private lemma norm_puncturedCylinder (p : Set.Ioi (0 : ℝ) × AddCircle (1 : ℝ)) :
    ‖(TauCeti.Complex.UnitDisc.puncturedCylinder p : ℂ)‖ =
      Real.exp (-(2 * Real.pi) * (p.1 : ℝ)) := by
  rw [TauCeti.Complex.UnitDisc.puncturedCylinder_apply, Complex.real_smul, norm_mul,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one]

private lemma mem_sphere_openAnnulus_of_puncturedCylinder {s₁ s₂ : ℝ}
    {p : Set.Ioi (0 : ℝ) × AddCircle (1 : ℝ)} (hp : (p.1 : ℝ) ∈ Set.Ioo s₁ s₂) :
    Real.exp (-(2 * Real.pi) * s₂) < ‖(TauCeti.Complex.UnitDisc.puncturedCylinder p : ℂ)‖ ∧
      ‖(TauCeti.Complex.UnitDisc.puncturedCylinder p : ℂ)‖ < Real.exp (-(2 * Real.pi) * s₁) := by
  rw [norm_puncturedCylinder]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  exact ⟨Real.exp_lt_exp.mpr (by nlinarith [hp.2]), Real.exp_lt_exp.mpr (by nlinarith [hp.1])⟩

private lemma exists_puncturedCylinder_eq_of_norm_mem_Ioo {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁)
    {u : ℂ} (hu₁ : Real.exp (-(2 * Real.pi) * s₂) < ‖u‖)
    (hu₂ : ‖u‖ < Real.exp (-(2 * Real.pi) * s₁)) :
    ∃ p : Set.Ioi (0 : ℝ) × AddCircle (1 : ℝ),
      (p.1 : ℝ) ∈ Set.Ioo s₁ s₂ ∧ (TauCeti.Complex.UnitDisc.puncturedCylinder p : ℂ) = u := by
  have hpos : 0 < ‖u‖ := (Real.exp_pos _).trans hu₁
  have hu_lt_one : ‖u‖ < 1 := hu₂.trans_le (Real.exp_le_one_iff.mpr (by nlinarith [Real.pi_pos]))
  have hu_mem : u ∈ Metric.ball (0 : ℂ) 1 \ {0} :=
    ⟨by simpa [Metric.mem_ball, dist_zero_right] using hu_lt_one, norm_pos_iff.mp hpos⟩
  let p := TauCeti.Complex.UnitDisc.puncturedCylinder.symm ⟨u, hu_mem⟩
  refine ⟨p, ?_, ?_⟩
  · have hnorm : Real.exp (-(2 * Real.pi) * (p.1 : ℝ)) = ‖u‖ := by
      rw [← norm_puncturedCylinder p]
      simp [p]
    have hlog1 : -(2 * Real.pi) * s₂ < -(2 * Real.pi) * (p.1 : ℝ) := by
      rw [← Real.log_exp (-(2 * Real.pi) * s₂), ← Real.log_exp (-(2 * Real.pi) * (p.1 : ℝ)), hnorm]
      exact Real.log_lt_log (Real.exp_pos _) hu₁
    have hlog2 : -(2 * Real.pi) * (p.1 : ℝ) < -(2 * Real.pi) * s₁ := by
      rw [← Real.log_exp (-(2 * Real.pi) * (p.1 : ℝ)), ← Real.log_exp (-(2 * Real.pi) * s₁), hnorm]
      exact Real.log_lt_log hpos hu₂
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    exact ⟨by nlinarith, by nlinarith⟩
  · simp [p]

/-- For `0 ≤ s₁`, `cylindricalCollar Puncture.zero s₁ s₂` coincides with the concentric open annulus
`openAnnulusAt 0 (Real.exp (-2 * π * s₂) / 2) (Real.exp (-2 * π * s₁) / 2)`. -/
theorem cylindricalCollar_eq_openAnnulusAt_zero {s₁ : ℝ} (hs₁ : 0 ≤ s₁) (s₂ : ℝ) :
    cylindricalCollar Puncture.zero s₁ s₂ =
      openAnnulusAt 0 (Real.exp (-(2 * Real.pi) * s₂) / 2)
        (Real.exp (-(2 * Real.pi) * s₁) / 2) := by
  ext w
  rw [mem_cylindricalCollar_iff, mem_openAnnulusAt, sub_zero]
  constructor
  · rintro ⟨s, t, hs, rfl⟩
    rw [Puncture.coe_cylindricalEnd, Puncture.coordInv_zero]
    have hb := mem_sphere_openAnnulus_of_puncturedCylinder (p := (s, t)) hs
    rw [norm_div, Complex.norm_ofNat]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · rintro ⟨hw₁, hw₂⟩
    have h2lt1 : ‖2 * w‖ < Real.exp (-(2 * Real.pi) * s₁) := by
      rw [norm_mul, Complex.norm_ofNat]; linarith
    have h2gt : Real.exp (-(2 * Real.pi) * s₂) < ‖2 * w‖ := by
      rw [norm_mul, Complex.norm_ofNat]; linarith
    obtain ⟨p, hp, hpeq⟩ := exists_puncturedCylinder_eq_of_norm_mem_Ioo hs₁ h2gt h2lt1
    refine ⟨p.1, p.2, hp, ?_⟩
    rw [Puncture.coe_cylindricalEnd, Puncture.coordInv_zero, hpeq]
    ring

/-- For `0 ≤ s₁`, `cylindricalCollar Puncture.one s₁ s₂` coincides with the concentric open annulus
`openAnnulusAt 1 (Real.exp (-2 * π * s₂) / 2) (Real.exp (-2 * π * s₁) / 2)`. -/
theorem cylindricalCollar_eq_openAnnulusAt_one {s₁ : ℝ} (hs₁ : 0 ≤ s₁) (s₂ : ℝ) :
    cylindricalCollar Puncture.one s₁ s₂ =
      openAnnulusAt 1 (Real.exp (-(2 * Real.pi) * s₂) / 2)
        (Real.exp (-(2 * Real.pi) * s₁) / 2) := by
  ext w
  rw [mem_cylindricalCollar_iff, mem_openAnnulusAt]
  constructor
  · rintro ⟨s, t, hs, rfl⟩
    rw [Puncture.coe_cylindricalEnd, Puncture.coordInv_one]
    have hb := mem_sphere_openAnnulus_of_puncturedCylinder (p := (s, t)) hs
    have hsub : (1 - (TauCeti.Complex.UnitDisc.puncturedCylinder (s, t) : ℂ) / 2) - 1 =
        -((TauCeti.Complex.UnitDisc.puncturedCylinder (s, t) : ℂ) / 2) := by ring
    rw [hsub, norm_neg, norm_div, Complex.norm_ofNat]
    exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
  · rintro ⟨hw₁, hw₂⟩
    have h2gt : Real.exp (-(2 * Real.pi) * s₂) < ‖2 * (1 - w)‖ := by
      rw [norm_mul, Complex.norm_ofNat, norm_sub_rev]; linarith
    have h2lt1 : ‖2 * (1 - w)‖ < Real.exp (-(2 * Real.pi) * s₁) := by
      rw [norm_mul, Complex.norm_ofNat, norm_sub_rev]; linarith
    obtain ⟨p, hp, hpeq⟩ := exists_puncturedCylinder_eq_of_norm_mem_Ioo hs₁ h2gt h2lt1
    refine ⟨p.1, p.2, hp, ?_⟩
    rw [Puncture.coe_cylindricalEnd, Puncture.coordInv_one, hpeq]
    ring

/-- For `0 ≤ s₁`, `cylindricalCollar Puncture.inf s₁ s₂` coincides with the concentric open annulus
`openAnnulusAt 0 (2 * Real.exp (2 * π * s₁)) (2 * Real.exp (2 * π * s₂))`. -/
theorem cylindricalCollar_eq_openAnnulusAt_inf {s₁ : ℝ} (hs₁ : 0 ≤ s₁) (s₂ : ℝ) :
    cylindricalCollar Puncture.inf s₁ s₂ =
      openAnnulusAt 0 (2 * Real.exp (2 * Real.pi * s₁)) (2 * Real.exp (2 * Real.pi * s₂)) := by
  ext w
  rw [mem_cylindricalCollar_iff, mem_openAnnulusAt, sub_zero]
  constructor
  · rintro ⟨s, t, hs, rfl⟩
    rw [Puncture.coe_cylindricalEnd, Puncture.coordInv_inf, norm_div, Complex.norm_ofNat,
      norm_puncturedCylinder]
    have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hexp_inv : 2 / Real.exp (-(2 * Real.pi) * (s : ℝ)) =
        2 * Real.exp (2 * Real.pi * (s : ℝ)) := by
      rw [neg_mul, Real.exp_neg, div_inv_eq_mul]
    rw [hexp_inv]
    exact ⟨mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [hs.1])) two_pos,
      mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith [hs.2])) two_pos⟩
  · rintro ⟨hw₁, hw₂⟩
    have hw_gt2 : 2 < ‖w‖ := by
      have h1 : 2 ≤ 2 * Real.exp (2 * Real.pi * s₁) := by
        have : 1 ≤ Real.exp (2 * Real.pi * s₁) :=
          Real.one_le_exp (mul_nonneg Real.two_pi_pos.le hs₁)
        linarith
      linarith
    have hw0 : w ≠ 0 := norm_pos_iff.mp (by linarith)
    have hnorm_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw0
    have h2gt : Real.exp (-(2 * Real.pi) * s₂) < ‖2 / w‖ := by
      rw [norm_div, Complex.norm_ofNat, lt_div_iff₀ hnorm_pos]
      have : ‖w‖ * Real.exp (-(2 * Real.pi) * s₂) < 2 * Real.exp (2 * Real.pi * s₂) *
          Real.exp (-(2 * Real.pi) * s₂) :=
        mul_lt_mul_of_pos_right hw₂ (Real.exp_pos _)
      have hexp : Real.exp (2 * Real.pi * s₂) * Real.exp (-(2 * Real.pi) * s₂) = 1 := by
        rw [← Real.exp_add, show 2 * Real.pi * s₂ + -(2 * Real.pi) * s₂ = 0 by ring, Real.exp_zero]
      linarith [hexp]
    have h2lt1 : ‖2 / w‖ < Real.exp (-(2 * Real.pi) * s₁) := by
      rw [norm_div, Complex.norm_ofNat, div_lt_iff₀ hnorm_pos]
      have : 2 * Real.exp (2 * Real.pi * s₁) * Real.exp (-(2 * Real.pi) * s₁) <
          ‖w‖ * Real.exp (-(2 * Real.pi) * s₁) :=
        mul_lt_mul_of_pos_right hw₁ (Real.exp_pos _)
      have hexp : Real.exp (2 * Real.pi * s₁) * Real.exp (-(2 * Real.pi) * s₁) = 1 := by
        rw [← Real.exp_add, show 2 * Real.pi * s₁ + -(2 * Real.pi) * s₁ = 0 by ring, Real.exp_zero]
      linarith [hexp]
    obtain ⟨p, hp, hpeq⟩ := exists_puncturedCylinder_eq_of_norm_mem_Ioo hs₁ h2gt h2lt1
    refine ⟨p.1, p.2, hp, ?_⟩
    rw [Puncture.coe_cylindricalEnd, Puncture.coordInv_inf]
    dsimp only
    rw [hpeq, div_div_eq_mul_div, mul_div_cancel_left₀ _ two_ne_zero]

/-- For `s₂ ≤ 0`, `negativeCollar s₁ s₂` coincides with the concentric open annulus
`openAnnulusAt 0 (2 * Real.exp (-2 * π * s₂)) (2 * Real.exp (-2 * π * s₁))`. -/
theorem negativeCollar_eq_openAnnulusAt (s₁ : ℝ) {s₂ : ℝ} (hs₂ : s₂ ≤ 0) :
    negativeCollar s₁ s₂ =
      openAnnulusAt 0 (2 * Real.exp (-(2 * Real.pi) * s₂))
        (2 * Real.exp (-(2 * Real.pi) * s₁)) := by
  rw [negativeCollar_eq_cylindricalCollar_inf,
    cylindricalCollar_eq_openAnnulusAt_inf (neg_nonneg.mpr hs₂)]
  congr 2 <;> ring_nf

private lemma exists_exp_neg_two_pi_eq {s₁ s₂ : ℝ} {u : ℂ}
    (hu₁ : Real.exp (-(2 * Real.pi) * s₂) < ‖u‖)
    (hu₂ : ‖u‖ < Real.exp (-(2 * Real.pi) * s₁)) :
    ∃ z : ℂ, z.re ∈ Set.Ioo s₁ s₂ ∧ Complex.exp (-(2 * (Real.pi : ℂ)) * z) = u := by
  have hu0 : u ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans hu₁)
  let z : ℂ := -(Complex.log u) / ((2 * Real.pi : ℝ) : ℂ)
  refine ⟨z, ?_, ?_⟩
  · have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
    have hzre : z.re = -Real.log ‖u‖ / (2 * Real.pi) := by
      dsimp [z]
      rw [neg_div, Complex.neg_re, Complex.div_ofReal_re, Complex.log_re]; ring
    rw [hzre]
    have hl1 : -(2 * Real.pi) * s₂ < Real.log ‖u‖ := by
      rw [← Real.log_exp (-(2 * Real.pi) * s₂)]; exact Real.log_lt_log (Real.exp_pos _) hu₁
    have hl2 : Real.log ‖u‖ < -(2 * Real.pi) * s₁ := by
      rw [← Real.log_exp (-(2 * Real.pi) * s₁)]
      exact Real.log_lt_log (norm_pos_iff.mpr hu0) hu₂
    exact ⟨(lt_div_iff₀ hpi).mpr (by linarith), (div_lt_iff₀ hpi).mpr (by linarith)⟩
  · have hpiC : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne'
    have hexp : -(2 * (Real.pi : ℂ)) * z = Complex.log u := by
      dsimp [z]
      rw [show (2 * (Real.pi : ℂ)) = ((2 * Real.pi : ℝ) : ℂ) by push_cast; rfl]
      field_simp [hpiC]
    rw [hexp, Complex.exp_log hu0]

private lemma norm_exp_neg_two_pi_mem_Ioo {s₁ s₂ : ℝ} {z : ℂ} (hz : z.re ∈ Set.Ioo s₁ s₂) :
    Real.exp (-(2 * Real.pi) * s₂) < ‖Complex.exp (-(2 * (Real.pi : ℂ)) * z)‖ ∧
      ‖Complex.exp (-(2 * (Real.pi : ℂ)) * z)‖ < Real.exp (-(2 * Real.pi) * s₁) := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  rw [Complex.norm_exp, show (-(2 * (Real.pi : ℂ)) * z).re = -(2 * Real.pi) * z.re by
    simp [Complex.mul_re]]
  exact ⟨Real.exp_lt_exp.mpr (by nlinarith [hz.2]), Real.exp_lt_exp.mpr (by nlinarith [hz.1])⟩

/-- For every puncture `q : Puncture` and all `s₁, s₂ : ℝ`, `cylindricalLiftImage q s₁ s₂` is an
explicit concentric open annulus centered at `0` (for `q = zero, inf`) or `1` (for `q = one`). -/
theorem cylindricalLiftImage_eq_openAnnulusAt (q : Puncture) (s₁ s₂ : ℝ) :
    cylindricalLiftImage q s₁ s₂ =
      match q with
      | .zero => openAnnulusAt 0 (Real.exp (-(2 * Real.pi) * s₂) / 2)
          (Real.exp (-(2 * Real.pi) * s₁) / 2)
      | .one => openAnnulusAt 1 (Real.exp (-(2 * Real.pi) * s₂) / 2)
          (Real.exp (-(2 * Real.pi) * s₁) / 2)
      | .inf => openAnnulusAt 0 (2 * Real.exp (-(2 * Real.pi) * s₂))
          (2 * Real.exp (-(2 * Real.pi) * s₁)) := by
  ext w; rw [mem_cylindricalLiftImage_iff]
  cases q with
  | zero =>
    rw [mem_openAnnulusAt, sub_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Puncture.cylindricalEndLift_zero]; dsimp only; rw [norm_div, Complex.norm_ofNat]
      have hb := norm_exp_neg_two_pi_mem_Ioo hz
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · rintro ⟨hw₁, hw₂⟩
      obtain ⟨z, hz, hzeq⟩ := exists_exp_neg_two_pi_eq (s₁ := s₁) (s₂ := s₂) (u := 2 * w)
        (by rw [norm_mul, Complex.norm_ofNat]; linarith)
        (by rw [norm_mul, Complex.norm_ofNat]; linarith)
      refine ⟨z, hz, ?_⟩; rw [Puncture.cylindricalEndLift_zero]; dsimp only; rw [hzeq]; ring
  | one =>
    rw [mem_openAnnulusAt]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Puncture.cylindricalEndLift_one]; dsimp only
      rw [show (1 - Complex.exp (-(2 * (Real.pi : ℂ)) * z) / 2) - 1 =
        -(Complex.exp (-(2 * (Real.pi : ℂ)) * z) / 2) by ring,
        norm_neg, norm_div, Complex.norm_ofNat]
      have hb := norm_exp_neg_two_pi_mem_Ioo hz
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · rintro ⟨hw₁, hw₂⟩
      obtain ⟨z, hz, hzeq⟩ := exists_exp_neg_two_pi_eq (s₁ := s₁) (s₂ := s₂) (u := 2 * (1 - w))
        (by rw [norm_mul, Complex.norm_ofNat, norm_sub_rev]; linarith)
        (by rw [norm_mul, Complex.norm_ofNat, norm_sub_rev]; linarith)
      refine ⟨z, hz, ?_⟩; rw [Puncture.cylindricalEndLift_one]; dsimp only; rw [hzeq]; ring
  | inf =>
    rw [mem_openAnnulusAt, sub_zero]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [Puncture.cylindricalEndLift_inf]; dsimp only; rw [norm_mul, Complex.norm_ofNat]
      have hb := norm_exp_neg_two_pi_mem_Ioo hz
      exact ⟨by linarith [hb.1], by linarith [hb.2]⟩
    · rintro ⟨hw₁, hw₂⟩
      obtain ⟨z, hz, hzeq⟩ := exists_exp_neg_two_pi_eq (s₁ := s₁) (s₂ := s₂) (u := w / 2)
        (by rw [norm_div, Complex.norm_ofNat]; linarith)
        (by rw [norm_div, Complex.norm_ofNat]; linarith)
      refine ⟨z, hz, ?_⟩; rw [Puncture.cylindricalEndLift_inf]; dsimp only; rw [hzeq]; ring

/-- For `q ≠ .inf` and `0 ≤ s₁`, `cylindricalCollar q s₁ s₂` agrees with
`cylindricalLiftImage q s₁ s₂`. -/
theorem cylindricalCollar_eq_cylindricalLiftImage {q : Puncture} (hq : q ≠ Puncture.inf)
    {s₁ : ℝ} (hs₁ : 0 ≤ s₁) (s₂ : ℝ) :
    cylindricalCollar q s₁ s₂ = cylindricalLiftImage q s₁ s₂ := by
  cases q
  · rw [cylindricalCollar_eq_openAnnulusAt_zero hs₁, cylindricalLiftImage_eq_openAnnulusAt]
  · rw [cylindricalCollar_eq_openAnnulusAt_one hs₁, cylindricalLiftImage_eq_openAnnulusAt]
  · exact absurd rfl hq

/-- For `s₂ ≤ 0`, `negativeCollar s₁ s₂` agrees with `cylindricalLiftImage .inf s₁ s₂`. -/
theorem negativeCollar_eq_cylindricalLiftImage (s₁ : ℝ) {s₂ : ℝ} (hs₂ : s₂ ≤ 0) :
    negativeCollar s₁ s₂ = cylindricalLiftImage Puncture.inf s₁ s₂ := by
  rw [negativeCollar_eq_openAnnulusAt s₁ hs₂, cylindricalLiftImage_eq_openAnnulusAt]

private lemma isConformalAnnulus_and_ringModulus_exp_div (c : ℂ) {α s₁ s₂ : ℝ}
    (hα : 0 < α) (hs : s₁ < s₂) :
    IsConformalAnnulus (openAnnulusAt c (α * Real.exp (-(2 * Real.pi) * s₂))
        (α * Real.exp (-(2 * Real.pi) * s₁))) ∧
      ringModulus (openAnnulusAt c (α * Real.exp (-(2 * Real.pi) * s₂))
        (α * Real.exp (-(2 * Real.pi) * s₁))) = s₂ - s₁ := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hr₁ : 0 < α * Real.exp (-(2 * Real.pi) * s₂) := by positivity
  have hlt : α * Real.exp (-(2 * Real.pi) * s₂) < α * Real.exp (-(2 * Real.pi) * s₁) :=
    mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hα
  refine ⟨isConformalAnnulus_openAnnulusAt c hr₁ hlt, ?_⟩
  rw [ringModulus_openAnnulusAt c hr₁ hlt,
    show (α * Real.exp (-(2 * Real.pi) * s₁)) / (α * Real.exp (-(2 * Real.pi) * s₂)) =
      Real.exp (2 * Real.pi * (s₂ - s₁)) by
      rw [mul_div_mul_left _ _ hα.ne', ← Real.exp_sub]; congr 1; ring,
    Real.log_exp]
  field_simp [hpi.ne']

/-- **Conformal Annulus Identification and Exact Ring Modulus of Truncated Cylindrical Collars**:
for every puncture `q : Puncture` and `0 ≤ s₁ < s₂`, `cylindricalCollar q s₁ s₂` is a conformal
annulus with exact ring modulus `s₂ - s₁` (reflecting the period-one angular circumference `1`
of `Puncture.cylindricalEnd`). -/
theorem truncatedCylinder_conformalAnnulus_modulus (q : Puncture) {s₁ s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs : s₁ < s₂) :
    IsConformalAnnulus (cylindricalCollar q s₁ s₂) ∧
      ringModulus (cylindricalCollar q s₁ s₂) = s₂ - s₁ := by
  cases q with
  | zero =>
    rw [cylindricalCollar_eq_openAnnulusAt_zero hs₁ s₂]
    simpa [div_eq_inv_mul] using
      isConformalAnnulus_and_ringModulus_exp_div 0 (by positivity : (0 : ℝ) < 2⁻¹) hs
  | one =>
    rw [cylindricalCollar_eq_openAnnulusAt_one hs₁ s₂]
    simpa [div_eq_inv_mul] using
      isConformalAnnulus_and_ringModulus_exp_div 1 (by positivity : (0 : ℝ) < 2⁻¹) hs
  | inf =>
    rw [cylindricalCollar_eq_openAnnulusAt_inf hs₁ s₂]
    have h := isConformalAnnulus_and_ringModulus_exp_div 0 (by positivity : (0 : ℝ) < 2)
      (neg_lt_neg hs)
    simpa [mul_neg, neg_mul, sub_eq_add_neg, add_comm] using h

/-- Exact conformal annulus property and ring modulus `s₂ - s₁` for `negativeCollar s₁ s₂`
when `s₁ < s₂ ≤ 0`. -/
theorem negativeCollar_conformalAnnulus_modulus {s₁ s₂ : ℝ} (hs : s₁ < s₂) (hs₂ : s₂ ≤ 0) :
    IsConformalAnnulus (negativeCollar s₁ s₂) ∧ ringModulus (negativeCollar s₁ s₂) = s₂ - s₁ := by
  rw [negativeCollar_eq_cylindricalCollar_inf]
  have h := truncatedCylinder_conformalAnnulus_modulus Puncture.inf
    (neg_nonneg.mpr hs₂) (neg_lt_neg hs)
  simpa [sub_eq_add_neg, add_comm] using h

/-- Exact conformal annulus property and ring modulus `s₂ - s₁` for `cylindricalLiftImage q s₁ s₂`
for every `q : Puncture` and `s₁ < s₂`. -/
theorem cylindricalLiftImage_conformalAnnulus_modulus (q : Puncture) {s₁ s₂ : ℝ} (hs : s₁ < s₂) :
    IsConformalAnnulus (cylindricalLiftImage q s₁ s₂) ∧
      ringModulus (cylindricalLiftImage q s₁ s₂) = s₂ - s₁ := by
  rw [cylindricalLiftImage_eq_openAnnulusAt]
  cases q with
  | zero =>
    simpa [div_eq_inv_mul] using
      isConformalAnnulus_and_ringModulus_exp_div 0 (by positivity : (0 : ℝ) < 2⁻¹) hs
  | one =>
    simpa [div_eq_inv_mul] using
      isConformalAnnulus_and_ringModulus_exp_div 1 (by positivity : (0 : ℝ) < 2⁻¹) hs
  | inf =>
    exact isConformalAnnulus_and_ringModulus_exp_div 0 two_pos hs

/-- Exact conformal modulus `(s₂ - s₁) / (2π)` for the $2\pi$-periodic exponential strip image
`(fun z ↦ c + Complex.exp (-z)) '' {z : ℂ | z.re ∈ Set.Ioo s₁ s₂}` (`s₁ < s₂`). -/
theorem expNegStrip_conformalAnnulus_modulus (c : ℂ) {s₁ s₂ : ℝ} (hs : s₁ < s₂) :
    let A : Set ℂ := (fun z : ℂ ↦ c + Complex.exp (-z)) '' {z : ℂ | z.re ∈ Set.Ioo s₁ s₂}
    IsConformalAnnulus A ∧ ringModulus A = (s₂ - s₁) / (2 * Real.pi) := by
  intro A
  have hA : A = openAnnulusAt c (Real.exp (-s₂)) (Real.exp (-s₁)) := by
    ext w
    simp only [A, Set.mem_image, Set.mem_ofPred_eq, Set.mem_Ioo, mem_openAnnulusAt]
    constructor
    · rintro ⟨z, hz, rfl⟩
      rw [add_sub_cancel_left, Complex.norm_exp, Complex.neg_re]
      exact ⟨Real.exp_lt_exp.mpr (neg_lt_neg hz.2), Real.exp_lt_exp.mpr (neg_lt_neg hz.1)⟩
    · rintro ⟨hw₁, hw₂⟩
      have hne : w - c ≠ 0 := norm_pos_iff.mp ((Real.exp_pos _).trans hw₁)
      refine ⟨-Complex.log (w - c), ?_, ?_⟩
      · rw [Complex.neg_re, Complex.log_re]
        have hl1 : -s₂ < Real.log ‖w - c‖ := by
          rw [← Real.log_exp (-s₂)]; exact Real.log_lt_log (Real.exp_pos _) hw₁
        have hl2 : Real.log ‖w - c‖ < -s₁ := by
          rw [← Real.log_exp (-s₁)]; exact Real.log_lt_log (norm_pos_iff.mpr hne) hw₂
        exact ⟨by linarith, by linarith⟩
      · rw [neg_neg, Complex.exp_log hne, add_sub_cancel]
  rw [hA]
  have hr₁ : 0 < Real.exp (-s₂) := Real.exp_pos _
  have hlt : Real.exp (-s₂) < Real.exp (-s₁) := Real.exp_lt_exp.mpr (neg_lt_neg hs)
  refine ⟨isConformalAnnulus_openAnnulusAt c hr₁ hlt, ?_⟩
  rw [ringModulus_openAnnulusAt c hr₁ hlt, ← Real.exp_sub, Real.log_exp]
  ring_nf

/-- Schottky biholomorphic classification of truncated cylindrical collars: two collars
`cylindricalCollar q s₁ s₂` and `cylindricalCollar q' t₁ t₂` (`0 ≤ s₁ < s₂`, `0 ≤ t₁ < t₂`) are
biholomorphically equivalent if and only if they have the same length `s₂ - s₁ = t₂ - t₁`. -/
theorem cylindricalCollar_isBiholomorphicEquiv_iff (q q' : Puncture) {s₁ s₂ t₁ t₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs : s₁ < s₂) (ht₁ : 0 ≤ t₁) (ht : t₁ < t₂) :
    IsBiholomorphicEquiv (cylindricalCollar q s₁ s₂) (cylindricalCollar q' t₁ t₂) ↔
      s₂ - s₁ = t₂ - t₁ := by
  refine ⟨fun h ↦ ?_, fun heq ↦ ?_⟩
  · have hmod := h.ringModulus_eq
    rwa [(truncatedCylinder_conformalAnnulus_modulus q hs₁ hs).2,
      (truncatedCylinder_conformalAnnulus_modulus q' ht₁ ht).2] at hmod
  · obtain ⟨r₁, r₂, f, hr₁, hr, hf⟩ :=
      (truncatedCylinder_conformalAnnulus_modulus q hs₁ hs).1.exists_isBiholomorphicOn
    obtain ⟨u₁, u₂, g, hu₁, hu, hg⟩ :=
      (truncatedCylinder_conformalAnnulus_modulus q' ht₁ ht).1.exists_isBiholomorphicOn
    have hmod_r : (2 * Real.pi)⁻¹ * Real.log (r₂ / r₁) = s₂ - s₁ := by
      rw [← ringModulus_eq_of_isConformalAnnulusWith
          (isConformalAnnulusWith_iff.mpr ⟨hr₁, hr, f, hf⟩),
        (truncatedCylinder_conformalAnnulus_modulus q hs₁ hs).2]
    have hmod_u : (2 * Real.pi)⁻¹ * Real.log (u₂ / u₁) = t₂ - t₁ := by
      rw [← ringModulus_eq_of_isConformalAnnulusWith
          (isConformalAnnulusWith_iff.mpr ⟨hu₁, hu, g, hg⟩),
        (truncatedCylinder_conformalAnnulus_modulus q' ht₁ ht).2]
    have hratio : r₂ / r₁ = u₂ / u₁ := by
      have hlog : Real.log (r₂ / r₁) = Real.log (u₂ / u₁) :=
        mul_left_cancel₀ (inv_ne_zero Real.two_pi_pos.ne') (by rw [hmod_r, hmod_u, heq])
      exact Real.log_injOn_pos (div_pos (hr₁.trans hr) hr₁) (div_pos (hu₁.trans hu) hu₁) hlog
    exact (isBiholomorphicEquiv_iff.mpr
      ⟨Function.invFunOn f (openAnnulusAt 0 r₁ r₂), hf.symm⟩).trans
      (((isBiholomorphicEquiv_openAnnulusAt_iff hr₁ hr hu₁ hu).mpr hratio).trans
        (isBiholomorphicEquiv_iff.mpr ⟨g, hg⟩))

/-- Degenerate collar sharpness witness: when `s₂ ≤ s₁`, `cylindricalCollar q s₁ s₂` is empty,
is not a conformal annulus, and has zero ring modulus. -/
theorem cylindricalCollar_degenerate_of_le (q : Puncture) {s₁ s₂ : ℝ} (h : s₂ ≤ s₁) :
    cylindricalCollar q s₁ s₂ = ∅ ∧ ¬ IsConformalAnnulus (cylindricalCollar q s₁ s₂) ∧
      ringModulus (cylindricalCollar q s₁ s₂) = 0 := by
  have hemp : cylindricalCollar q s₁ s₂ = ∅ := by
    ext w
    simp only [mem_cylindricalCollar_iff, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro s _ hs _; linarith [hs.1, hs.2]
  have hnot : ¬ IsConformalAnnulus (cylindricalCollar q s₁ s₂) := fun hA ↦ by
    obtain ⟨w, hw⟩ := hA.nonempty; rw [hemp] at hw; exact Set.notMem_empty w hw
  exact ⟨hemp, hnot, ringModulus_of_not_isConformalAnnulus hnot⟩

end CylindricalCollars

/-! ### Section 2: Nested Cylinders, Essential Subannuli, and Grötzsch Superadditivity -/

section NestedCylindersGrotzsch

private lemma isEssentialSubannulus_exp_scaled (c : ℂ) {α s₁ a b s₂ : ℝ} (hα : 0 < α)
    (hsa : s₁ ≤ a) (hab : a < b) (hbs : b ≤ s₂) :
    IsEssentialSubannulus
      (openAnnulusAt c (α * Real.exp (-(2 * Real.pi) * b)) (α * Real.exp (-(2 * Real.pi) * a)))
      (openAnnulusAt c (α * Real.exp (-(2 * Real.pi) * s₂))
        (α * Real.exp (-(2 * Real.pi) * s₁))) := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  exact isEssentialSubannulus_openAnnulusAt c (by positivity)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hα.le)
    (mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr (by nlinarith)) hα)
    (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) hα.le)

/-- Any nested truncated cylindrical collar `cylindricalCollar q a b` inside
`cylindricalCollar q s₁ s₂` (`0 ≤ s₁ ≤ a < b ≤ s₂`) is an essential subannulus. -/
theorem cylindricalCollar_isEssentialSubannulus (q : Puncture) {s₁ a b s₂ : ℝ}
    (hs₁ : 0 ≤ s₁) (hsa : s₁ ≤ a) (hab : a < b) (hbs : b ≤ s₂) :
    IsEssentialSubannulus (cylindricalCollar q a b) (cylindricalCollar q s₁ s₂) := by
  have ha : 0 ≤ a := hs₁.trans hsa
  cases q with
  | zero =>
    rw [cylindricalCollar_eq_openAnnulusAt_zero ha b,
      cylindricalCollar_eq_openAnnulusAt_zero hs₁ s₂]
    simpa [div_eq_inv_mul] using
      isEssentialSubannulus_exp_scaled 0 (by positivity : (0 : ℝ) < 2⁻¹) hsa hab hbs
  | one =>
    rw [cylindricalCollar_eq_openAnnulusAt_one ha b, cylindricalCollar_eq_openAnnulusAt_one hs₁ s₂]
    simpa [div_eq_inv_mul] using
      isEssentialSubannulus_exp_scaled 1 (by positivity : (0 : ℝ) < 2⁻¹) hsa hab hbs
  | inf =>
    rw [cylindricalCollar_eq_openAnnulusAt_inf ha b, cylindricalCollar_eq_openAnnulusAt_inf hs₁ s₂]
    simpa [mul_neg, neg_mul] using isEssentialSubannulus_exp_scaled 0 two_pos
      (neg_le_neg hbs) (neg_lt_neg hab) (neg_le_neg hsa)

/-- Any nested negative cylindrical collar `negativeCollar a b` inside `negativeCollar s₁ s₂`
(`s₁ ≤ a < b ≤ s₂ ≤ 0`) is an essential subannulus. -/
theorem negativeCollar_isEssentialSubannulus {s₁ a b s₂ : ℝ}
    (hsa : s₁ ≤ a) (hab : a < b) (hbs : b ≤ s₂) (hs₂ : s₂ ≤ 0) :
    IsEssentialSubannulus (negativeCollar a b) (negativeCollar s₁ s₂) := by
  rw [negativeCollar_eq_cylindricalCollar_inf, negativeCollar_eq_cylindricalCollar_inf]
  exact cylindricalCollar_isEssentialSubannulus Puncture.inf (neg_nonneg.mpr hs₂)
    (neg_le_neg hbs) (neg_lt_neg hab) (neg_le_neg hsa)

/-- Radial splitting of a truncated cylindrical collar at `s₂ ∈ (s₁, s₃)` preserves disjointness
and attains exact additivity of `ringModulus`. -/
theorem cylindricalCollar_ringModulus_add (q : Puncture) {s₁ s₂ s₃ : ℝ}
    (hs₁ : 0 ≤ s₁) (hs₁₂ : s₁ < s₂) (hs₂₃ : s₂ < s₃) :
    Disjoint (cylindricalCollar q s₁ s₂) (cylindricalCollar q s₂ s₃) ∧
      ringModulus (cylindricalCollar q s₁ s₂) + ringModulus (cylindricalCollar q s₂ s₃) =
        ringModulus (cylindricalCollar q s₁ s₃) := by
  refine ⟨cylindricalCollar_disjoint_of_le q le_rfl, ?_⟩
  rw [(truncatedCylinder_conformalAnnulus_modulus q hs₁ hs₁₂).2,
    (truncatedCylinder_conformalAnnulus_modulus q (hs₁.trans hs₁₂.le) hs₂₃).2,
    (truncatedCylinder_conformalAnnulus_modulus q hs₁ (hs₁₂.trans hs₂₃)).2]
  ring

/-- **Grötzsch Superadditivity for Nested Cylindrical Collars**: if a biholomorphism `f` maps
`cylindricalCollar q s₁ s₂` onto an essential subannulus `U` of a conformal annulus `B`, and
`(a₁, b₁)` and `(a₂, b₂)` are disjoint subintervals of `(s₁, s₂)` (`0 ≤ s₁`), then their images
under `f` are disjoint essential subannuli of `B` whose ring moduli sum to at most `ringModulus B`
(and in particular `(b₁ - a₁) + (b₂ - a₂) ≤ ringModulus B`). -/
theorem ringModulus_subadditivity_nestedCylinders (q : Puncture) {s₁ a₁ b₁ a₂ b₂ s₂ : ℝ}
    {f : ℂ → ℂ} {U B : Set ℂ}
    (hs₁ : 0 ≤ s₁) (hsa₁ : s₁ ≤ a₁) (hab₁ : a₁ < b₁) (hb₁a₂ : b₁ ≤ a₂)
    (hab₂ : a₂ < b₂) (hbs₂ : b₂ ≤ s₂)
    (hf : IsBiholomorphicOn f (cylindricalCollar q s₁ s₂) U)
    (hUB : IsEssentialSubannulus U B) :
    Disjoint (f '' cylindricalCollar q a₁ b₁) (f '' cylindricalCollar q a₂ b₂) ∧
      IsEssentialSubannulus (f '' cylindricalCollar q a₁ b₁) B ∧
      IsEssentialSubannulus (f '' cylindricalCollar q a₂ b₂) B ∧
      ringModulus (f '' cylindricalCollar q a₁ b₁) +
          ringModulus (f '' cylindricalCollar q a₂ b₂) ≤
        ringModulus B := by
  have hess₁ := cylindricalCollar_isEssentialSubannulus q hs₁ hsa₁ hab₁
    (hb₁a₂.trans (hab₂.le.trans hbs₂))
  have hess₂ := cylindricalCollar_isEssentialSubannulus q hs₁
    (hsa₁.trans (hab₁.le.trans hb₁a₂)) hab₂ hbs₂
  have himg₁ : IsEssentialSubannulus (f '' cylindricalCollar q a₁ b₁) B :=
    (hf.isEssentialSubannulus_image hess₁).trans hUB
  have himg₂ : IsEssentialSubannulus (f '' cylindricalCollar q a₂ b₂) B :=
    (hf.isEssentialSubannulus_image hess₂).trans hUB
  have hbij := (isBiholomorphicOn_iff.mp hf).2.1
  have hdisj_col : Disjoint (cylindricalCollar q a₁ b₁) (cylindricalCollar q a₂ b₂) :=
    cylindricalCollar_disjoint_of_le q hb₁a₂
  have hdisj_img : Disjoint (f '' cylindricalCollar q a₁ b₁) (f '' cylindricalCollar q a₂ b₂) := by
    rw [Set.disjoint_left]
    rintro w ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx₂eq⟩
    have hx₁_mem : x₁ ∈ cylindricalCollar q s₁ s₂ :=
      cylindricalCollar_mono q hsa₁ (hb₁a₂.trans (hab₂.le.trans hbs₂)) hx₁
    have hx₂_mem : x₂ ∈ cylindricalCollar q s₁ s₂ :=
      cylindricalCollar_mono q (hsa₁.trans (hab₁.le.trans hb₁a₂)) hbs₂ hx₂
    have heq : x₁ = x₂ := hbij.injOn hx₁_mem hx₂_mem hx₂eq.symm
    exact Set.disjoint_left.mp hdisj_col hx₁ (heq ▸ hx₂)
  exact ⟨hdisj_img, himg₁, himg₂, ringModulus_add_le hdisj_img himg₁ himg₂⟩

/-- **Finite-Family Grötzsch Superadditivity for Nested Cylindrical Collars**: for any finite
family of disjoint open subintervals `(a i, b i) ⊆ (s₁, s₂)` (`0 ≤ s₁`), the biholomorphic images
inside `B` have moduli summing to at most `ringModulus B`. -/
theorem sum_ringModulus_nestedCylinders_le {ι : Type*} (I : Finset ι) (q : Puncture)
    {s₁ s₂ : ℝ} (hs₁ : 0 ≤ s₁) (a b : ι → ℝ)
    (ha : ∀ i ∈ I, s₁ ≤ a i) (hab : ∀ i ∈ I, a i < b i) (hb : ∀ i ∈ I, b i ≤ s₂)
    (hdisj : (I : Set ι).PairwiseDisjoint fun i ↦ Set.Ioo (a i) (b i))
    {f : ℂ → ℂ} {U B : Set ℂ} (hf : IsBiholomorphicOn f (cylindricalCollar q s₁ s₂) U)
    (hUB : IsEssentialSubannulus U B) :
    ∑ i ∈ I, ringModulus (f '' cylindricalCollar q (a i) (b i)) ≤ ringModulus B := by
  have hbij := (isBiholomorphicOn_iff.mp hf).2.1
  have hess : ∀ i ∈ I, IsEssentialSubannulus (f '' cylindricalCollar q (a i) (b i)) B :=
    fun i hi ↦ (hf.isEssentialSubannulus_image
      (cylindricalCollar_isEssentialSubannulus q hs₁ (ha i hi) (hab i hi) (hb i hi))).trans hUB
  have hdisj_img : (I : Set ι).PairwiseDisjoint fun i ↦ f '' cylindricalCollar q (a i) (b i) := by
    intro i hi j hj hij
    have hdisj_Ioo := hdisj hi hj hij
    have hdisj_col :
        Disjoint (cylindricalCollar q (a i) (b i)) (cylindricalCollar q (a j) (b j)) := by
      rw [Set.disjoint_left]
      intro w hwi hwj
      rcases mem_cylindricalCollar_iff.mp hwi with ⟨si, ti, hsi, rfl⟩
      rcases mem_cylindricalCollar_iff.mp hwj with ⟨sj, tj, hsj, heq⟩
      have heq_end : q.cylindricalEnd (si, ti) = q.cylindricalEnd (sj, tj) :=
        Subtype.ext (Subtype.ext heq.symm)
      have hp : (si, ti) = (sj, tj) := q.cylindricalEnd.injective heq_end
      have hs_eq : (si : ℝ) = (sj : ℝ) := congrArg (fun p ↦ (p.1 : ℝ)) hp
      exact Set.disjoint_left.mp hdisj_Ioo hsi (hs_eq ▸ hsj)
    rw [Function.onFun, Set.disjoint_left]
    rintro w ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hx₂eq⟩
    have hx₁_mem : x₁ ∈ cylindricalCollar q s₁ s₂ :=
      cylindricalCollar_mono q (ha i hi) (hb i hi) hx₁
    have hx₂_mem : x₂ ∈ cylindricalCollar q s₁ s₂ :=
      cylindricalCollar_mono q (ha j hj) (hb j hj) hx₂
    have heq : x₁ = x₂ := hbij.injOn hx₁_mem hx₂_mem hx₂eq.symm
    exact Set.disjoint_left.mp hdisj_col hx₁ (heq ▸ hx₂)
  exact sum_ringModulus_le I hdisj_img hess

end NestedCylindersGrotzsch

/-! ### Section 3: Cylindrical Pullback and Laurent–Fourier Isometry on `AnnulusHardySpace r` -/

section HardyCylindricalPullback

/-- Half-height `-Real.log r / (2 * Real.pi)` of the period-one cylinder corresponding to the
symmetric open annulus `openAnnulus r r⁻¹` (`0 < r < 1`). -/
def hardyHalfHeight (r : ℝ) : ℝ := -Real.log r / (2 * Real.pi)

/-- Definitional unfolding of `hardyHalfHeight`. -/
theorem hardyHalfHeight_def (r : ℝ) : hardyHalfHeight r = -Real.log r / (2 * Real.pi) := by
  unfold hardyHalfHeight; rfl

/-- For `0 < r < 1`, `hardyHalfHeight r` agrees with `TauCeti.Complex.UnitDisc.cylinderRadius.symm`
and is strictly positive. -/
theorem hardyHalfHeight_pos {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) : 0 < hardyHalfHeight r := by
  rw [hardyHalfHeight_def]
  exact div_pos (neg_pos.mpr ((Real.log_neg_iff hr0).mpr hr1)) Real.two_pi_pos

/-- Agreement of `hardyHalfHeight r` with `TauCeti.Complex.UnitDisc.cylinderRadius.symm`. -/
theorem hardyHalfHeight_eq_cylinderRadius_symm {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    hardyHalfHeight r =
      (TauCeti.Complex.UnitDisc.cylinderRadius.symm ⟨r, hr0, hr1⟩ : ℝ) := by
  rw [TauCeti.Complex.UnitDisc.cylinderRadius_symm_apply, hardyHalfHeight_def]

/-- `Real.exp (-(2 * Real.pi * hardyHalfHeight r)) = r` for `0 < r`. -/
@[simp, grind =]
theorem exp_neg_two_pi_hardyHalfHeight {r : ℝ} (hr0 : 0 < r) :
    Real.exp (-(2 * Real.pi * hardyHalfHeight r)) = r := by
  rw [hardyHalfHeight_def,
    show -(2 * Real.pi * (-Real.log r / (2 * Real.pi))) = Real.log r by
      field_simp [Real.two_pi_pos.ne'],
    Real.exp_log hr0]

/-- `Real.exp (2 * Real.pi * hardyHalfHeight r) = r⁻¹` for `0 < r`. -/
@[simp, grind =]
theorem exp_two_pi_hardyHalfHeight {r : ℝ} (hr0 : 0 < r) :
    Real.exp (2 * Real.pi * hardyHalfHeight r) = r⁻¹ := by
  rw [show 2 * Real.pi * hardyHalfHeight r = -( -(2 * Real.pi * hardyHalfHeight r)) by ring,
    Real.exp_neg, exp_neg_two_pi_hardyHalfHeight hr0]

/-- Exact ring modulus identity for the symmetric annulus `openAnnulus r r⁻¹`:
`ringModulus (openAnnulus r r⁻¹) = 2 * hardyHalfHeight r`. -/
theorem ringModulus_openAnnulus_symm_eq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    ringModulus (openAnnulus r r⁻¹) = 2 * hardyHalfHeight r := by
  rw [openAnnulus_symm_eq_ball_diff_closedBall, ← openAnnulusAt_def]
  have hrlt : r < r⁻¹ := hr1.trans ((one_lt_inv₀ hr0).mpr hr1)
  rw [ringModulus_openAnnulusAt 0 hr0 hrlt, hardyHalfHeight_def,
    show r⁻¹ / r = (r⁻¹) ^ (2 : ℕ) by ring, Real.log_pow, Nat.cast_ofNat, Real.log_inv]
  field_simp [Real.two_pi_pos.ne']

/-- The normalized symmetric exponential map `z ↦ Complex.exp (-(2 * Real.pi) * z)` sends the
vertical strip `{z : ℂ | z.re ∈ Set.Ioo (-hardyHalfHeight r) (hardyHalfHeight r)}` onto
`openAnnulus r r⁻¹`. -/
theorem image_symmCylinderExp_eq_openAnnulus {r : ℝ} (hr0 : 0 < r) :
    (fun z : ℂ ↦ Complex.exp (-(2 * (Real.pi : ℂ)) * z)) ''
        {z : ℂ | z.re ∈ Set.Ioo (-hardyHalfHeight r) (hardyHalfHeight r)} =
      openAnnulus r r⁻¹ := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  ext w
  rw [Set.mem_image, mem_openAnnulus]
  constructor
  · rintro ⟨z, hz, rfl⟩
    rw [Complex.norm_exp, show (-(2 * (Real.pi : ℂ)) * z).re = -(2 * Real.pi) * z.re by
      simp [Complex.mul_re]]
    have h1 : Real.exp (-(2 * Real.pi * hardyHalfHeight r)) < Real.exp (-(2 * Real.pi) * z.re) :=
      Real.exp_lt_exp.mpr (by nlinarith [hz.2])
    have h2 : Real.exp (-(2 * Real.pi) * z.re) <
        Real.exp (-(2 * Real.pi) * (-hardyHalfHeight r)) :=
      Real.exp_lt_exp.mpr (by nlinarith [hz.1])
    rw [exp_neg_two_pi_hardyHalfHeight hr0] at h1
    rw [show -(2 * Real.pi) * (-hardyHalfHeight r) = 2 * Real.pi * hardyHalfHeight r by ring,
      exp_two_pi_hardyHalfHeight hr0] at h2
    exact ⟨h1, h2⟩
  · rintro ⟨hw₁, hw₂⟩
    refine exists_exp_neg_two_pi_eq (s₁ := -hardyHalfHeight r) (s₂ := hardyHalfHeight r) ?_ ?_
    · rwa [neg_mul, exp_neg_two_pi_hardyHalfHeight hr0]
    · rwa [show -(2 * Real.pi) * (-hardyHalfHeight r) = 2 * Real.pi * hardyHalfHeight r by ring,
        exp_two_pi_hardyHalfHeight hr0]

/-- Period-one cylindrical slice function at height `s : ℝ`:
`t ↦ f ((Real.exp (-(2 * Real.pi) * s) : ℂ) * (AddCircle.toCircle (-t) : ℂ))`. -/
def cylindricalSliceFun (f : ℂ → ℂ) (s : ℝ) (t : AddCircle (1 : ℝ)) : ℂ :=
  f ((Real.exp (-(2 * Real.pi) * s) : ℂ) * (AddCircle.toCircle (-t) : ℂ))

/-- Definitional unfolding of `cylindricalSliceFun`. -/
theorem cylindricalSliceFun_def (f : ℂ → ℂ) (s : ℝ) (t : AddCircle (1 : ℝ)) :
    cylindricalSliceFun f s t =
      f ((Real.exp (-(2 * Real.pi) * s) : ℂ) * (AddCircle.toCircle (-t) : ℂ)) := by
  unfold cylindricalSliceFun; rfl

/-- For `0 < s`, `cylindricalSliceFun f s t` evaluates `f` along the punctured-disc cylinder
`TauCeti.Complex.UnitDisc.puncturedCylinder` (equivalently
`2 * ((Puncture.zero.cylindricalEnd ...))`). -/
theorem cylindricalSliceFun_eq_puncturedCylinder (f : ℂ → ℂ) {s : ℝ} (hs : 0 < s)
    (t : AddCircle (1 : ℝ)) :
    cylindricalSliceFun f s t =
      f (TauCeti.Complex.UnitDisc.puncturedCylinder (⟨s, hs⟩, t) : ℂ) := by
  rw [cylindricalSliceFun_def, TauCeti.Complex.UnitDisc.puncturedCylinder_apply, Complex.real_smul]

/-- For `0 < s`, `cylindricalSliceFun f s t` agrees with pulling `f` back along the rescaled
puncture neighborhood chart `2 * ((Puncture.zero.cylindricalEnd (⟨s, hs⟩, t) : _) : ℂ)`. -/
theorem cylindricalSliceFun_eq_two_mul_cylindricalEnd_zero (f : ℂ → ℂ) {s : ℝ} (hs : 0 < s)
    (t : AddCircle (1 : ℝ)) :
    cylindricalSliceFun f s t =
      f (2 *
        ((Puncture.zero.cylindricalEnd (⟨s, hs⟩, t) : TauCeti.ThricePuncturedSphere) : ℂ)) := by
  rw [cylindricalSliceFun_eq_puncturedCylinder f hs t, Puncture.coe_cylindricalEnd,
    Puncture.coordInv_zero]
  congr 1; ring

private lemma circle_map_mem_openAnnulus_of_abs_lt {r s : ℝ} (hr0 : 0 < r)
    (hs : |s| < hardyHalfHeight r) (t : AddCircle (1 : ℝ)) :
    (Real.exp (-(2 * Real.pi) * s) : ℂ) * (AddCircle.toCircle (-t) : ℂ) ∈ openAnnulus r r⁻¹ := by
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hslt := abs_lt.mp hs
  rw [mem_openAnnulus, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one]
  refine ⟨?_, ?_⟩
  · rw [← exp_neg_two_pi_hardyHalfHeight hr0]; exact Real.exp_lt_exp.mpr (by nlinarith [hslt.2])
  · rw [← exp_two_pi_hardyHalfHeight hr0]; exact Real.exp_lt_exp.mpr (by nlinarith [hslt.1])

private lemma continuous_cylindricalSliceFun {r : ℝ} (hr0 : 0 < r)
    (f : AnnulusHardySpace r) {s : ℝ} (hs : |s| < hardyHalfHeight r) :
    Continuous (cylindricalSliceFun f s) :=
  f.continuousOn.comp_continuous
    (continuous_const.mul (continuous_subtype_val.comp (AddCircle.continuous_toCircle.comp
      continuous_neg))) fun t ↦ circle_map_mem_openAnnulus_of_abs_lt hr0 hs t

private lemma fourier_neg_eq_toCircle_neg_zpow (t : AddCircle (1 : ℝ)) (k : ℤ) :
    (AddCircle.toCircle (-t) : ℂ) ^ k = fourier (T := (1 : ℝ)) (-k) t := by
  induction t using QuotientAddGroup.induction_on with
  | H x =>
    rw [← AddCircle.coe_neg, AddCircle.toCircle_apply_mk, Circle.coe_exp, fourier_coe_apply,
      div_one, ← Complex.exp_int_mul]
    congr 1; push_cast; ring

private lemma real_zpow_sq (x : ℝ) (k : ℤ) : (x ^ k) ^ 2 = x ^ (2 * k) := by
  rw [← zpow_natCast (x ^ k) 2, ← zpow_mul, mul_comm]; rfl

/-- The $L^2(\mathbb{R}/\mathbb{Z})$ element defined by the cylindrical slice at height `s` of
`f : AnnulusHardySpace r` (`|s| < hardyHalfHeight r`). -/
def cylindricalSliceLp {r : ℝ} (hr0 : 0 < r) (f : AnnulusHardySpace r)
    {s : ℝ} (hs : |s| < hardyHalfHeight r) :
    MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ ⟨cylindricalSliceFun f s,
    continuous_cylindricalSliceFun hr0 f hs⟩

/-- Fourier coefficient formula for `cylindricalSliceLp`: the `m`-th Fourier coefficient on
`AddCircle (1 : ℝ)` is `f.laurentCoeff (-m) * (Real.exp (-(2 * Real.pi) * s) : ℂ) ^ (-m)`. -/
theorem fourierCoeff_cylindricalSliceLp {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) {s : ℝ} (hs : |s| < hardyHalfHeight r) (m : ℤ) :
    fourierCoeff (cylindricalSliceLp hr0 f hs) m =
      f.laurentCoeff (-m) * (Real.exp (-(2 * Real.pi) * s) : ℂ) ^ (-m) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [cylindricalSliceLp, fourierCoeff_toLp]
  change fourierCoeff (cylindricalSliceFun f s) m = _
  refine congrFun (fourierCoeff_eq_of_hasSum (T := (1 : ℝ)) (f := cylindricalSliceFun f s)
    (c := fun n : ℤ ↦ f.laurentCoeff (-n) * (Real.exp (-(2 * Real.pi) * s) : ℂ) ^ (-n))
    fun t ↦ ?_) m
  have hsum := f.hasSum_laurent hr0 hr1 (circle_map_mem_openAnnulus_of_abs_lt hr0 hs t)
  rw [← (Equiv.neg ℤ).hasSum_iff] at hsum
  refine hsum.congr_fun fun n ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply, mul_zpow, fourier_neg_eq_toCircle_neg_zpow,
    neg_neg, smul_eq_mul]
  ring

private lemma lp_norm_sq_eq_tsum (x : lp (fun _ : ℤ ↦ ℂ) 2) :
    ‖x‖ ^ 2 = ∑' m : ℤ, ‖x m‖ ^ 2 := by
  simpa using lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x

private lemma lp_inner_eq_tsum (x y : lp (fun _ : ℤ ↦ ℂ) 2) :
    ⟪x, y⟫_ℂ = ∑' m : ℤ, star (x m) * y m := by
  simpa [Complex.inner, mul_comm] using (lp.hasSum_inner (𝕜 := ℂ) x y).tsum_eq.symm

/-- Squared $L^2(\mathbb{R}/\mathbb{Z})$ norm of `cylindricalSliceLp` equals `radialSqMean f`
at radius `Real.exp (-(2 * Real.pi) * s)`. -/
theorem norm_sq_cylindricalSliceLp {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) {s : ℝ} (hs : |s| < hardyHalfHeight r) :
    ‖cylindricalSliceLp hr0 f hs‖ ^ 2 =
      radialSqMean f (Real.exp (-(2 * Real.pi) * s)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  set ρ := Real.exp (-(2 * Real.pi) * s)
  have hρ_mem := circle_map_mem_openAnnulus_of_abs_lt hr0 hs 0
  have hρ_bounds : r < ρ ∧ ρ < r⁻¹ := by
    rw [mem_openAnnulus, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, Circle.norm_coe, mul_one] at hρ_mem
    exact hρ_mem
  have hrad := hasSum_radialSqMean_of_differentiableOn hr0 hr1 f.differentiableOn
    hρ_bounds.1 hρ_bounds.2
  rw [← (fourierBasis (T := (1 : ℝ))).repr.norm_map (cylindricalSliceLp hr0 f hs),
    lp_norm_sq_eq_tsum]
  have hrew : (fun m : ℤ ↦ ‖(fourierBasis (T := (1 : ℝ))).repr
      (cylindricalSliceLp hr0 f hs) m‖ ^ 2) =
      fun m : ℤ ↦ ‖f.laurentCoeff (-m)‖ ^ 2 * ρ ^ (2 * (-m)) := by
    ext m
    rw [fourierBasis_repr, fourierCoeff_cylindricalSliceLp hr0 hr1 f hs m, norm_mul, mul_pow,
      norm_zpow, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, real_zpow_sq]
  rw [hrew]
  have hneg := (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ ‖f.laurentCoeff k‖ ^ 2 * ρ ^ (2 * k))
  simp only [Equiv.neg_apply] at hneg
  rw [hneg]
  simpa [AnnulusHardySpace.laurentCoeff_def] using hrad.tsum_eq

private lemma summable_boundary_sq {r ρ : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (hρ : 0 < ρ)
    (hρ_le : ∀ k : ℤ, ρ ^ (2 * k) ≤ annulusWeight r k) (f : AnnulusHardySpace r) :
    Summable fun m : ℤ ↦ ‖f.laurentCoeff (-m) * (ρ : ℂ) ^ (-m)‖ ^ 2 := by
  have hdom : Summable fun k : ℤ ↦ ‖f.laurentCoeff k‖ ^ 2 * ρ ^ (2 * k) :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity)
      (fun k ↦ mul_le_mul_of_nonneg_left (hρ_le k) (sq_nonneg _))
      (f.summable_norm_sq_mul_annulusWeight hr0 hr1)
  refine (hdom.comp_injective (Equiv.neg ℤ).injective).congr fun m ↦ ?_
  simp only [Function.comp_apply, Equiv.neg_apply]
  rw [norm_mul, mul_pow, norm_zpow, Complex.norm_real, Real.norm_of_nonneg hρ.le, real_zpow_sq]

private lemma summable_boundary_inner_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) :
    Summable fun m : ℤ ↦ ‖f.laurentCoeff (-m) * (r : ℂ) ^ (-m)‖ ^ 2 :=
  summable_boundary_sq hr0 hr1 hr0
    (fun k ↦ by rw [annulusWeight_def]; exact le_add_of_nonneg_right (by positivity)) f

private lemma summable_boundary_outer_sq {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) :
    Summable fun m : ℤ ↦ ‖f.laurentCoeff (-m) * (r⁻¹ : ℂ) ^ (-m)‖ ^ 2 := by
  simpa only [Complex.ofReal_inv] using summable_boundary_sq hr0 hr1 (inv_pos.mpr hr0)
    (fun k ↦ by rw [annulusWeight_def]; exact le_add_of_nonneg_left (by positivity)) f

private lemma memℓp_boundary_inner {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r) :
    Memℓp (fun m : ℤ ↦ f.laurentCoeff (-m) * (r : ℂ) ^ (-m)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using summable_boundary_inner_sq hr0 hr1 f

private lemma memℓp_boundary_outer {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r) :
    Memℓp (fun m : ℤ ↦ f.laurentCoeff (-m) * (r⁻¹ : ℂ) ^ (-m)) 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using summable_boundary_outer_sq hr0 hr1 f

/-- Isometric Laurent–Fourier boundary pullback from `AnnulusHardySpace r` into the pair of
period-one cylindrical $L^2(\mathbb{R}/\mathbb{Z})$ spaces corresponding to the inner boundary
circle `|z| = r` and outer boundary circle `|z| = r⁻¹`. -/
def cylindricalBoundaryPullback {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) (f : AnnulusHardySpace r) :
    MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) ×
      MeasureTheory.Lp ℂ 2 (@AddCircle.haarAddCircle 1 ⟨zero_lt_one⟩) :=
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  ((fourierBasis (T := (1 : ℝ))).repr.symm
      ⟨fun m ↦ f.laurentCoeff (-m) * (r : ℂ) ^ (-m), memℓp_boundary_inner hr0 hr1 f⟩,
    (fourierBasis (T := (1 : ℝ))).repr.symm
      ⟨fun m ↦ f.laurentCoeff (-m) * (r⁻¹ : ℂ) ^ (-m), memℓp_boundary_outer hr0 hr1 f⟩)

/-- Inner boundary Fourier coefficient identity for `cylindricalBoundaryPullback`. -/
@[simp]
theorem fourierCoeff_cylindricalBoundaryPullback_fst {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) (m : ℤ) :
    fourierCoeff (cylindricalBoundaryPullback hr0 hr1 f).1 m =
      f.laurentCoeff (-m) * (r : ℂ) ^ (-m) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [← fourierBasis_repr]; simp [cylindricalBoundaryPullback]

/-- Outer boundary Fourier coefficient identity for `cylindricalBoundaryPullback`. -/
@[simp]
theorem fourierCoeff_cylindricalBoundaryPullback_snd {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) (m : ℤ) :
    fourierCoeff (cylindricalBoundaryPullback hr0 hr1 f).2 m =
      f.laurentCoeff (-m) * (r⁻¹ : ℂ) ^ (-m) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  rw [← fourierBasis_repr]; simp [cylindricalBoundaryPullback]

/-- **Isometric Laurent–Fourier Pullback Theorem on `AnnulusHardySpace r`**: the boundary pullback
`cylindricalBoundaryPullback hr0 hr1` is an exact Hilbert-space isometry from `AnnulusHardySpace r`
into `L^2(ℝ/ℤ) ⊕₂ L^2(ℝ/ℤ)`, preserving both squared norms and inner products, with Fourier
coefficients matching the scaled Laurent coefficients `f.laurentCoeff (-m) * r ^ (-m)` and
`f.laurentCoeff (-m) * (r⁻¹) ^ (-m)`. -/
theorem annulusHardy_cylindricalPullback_isometry {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f g : AnnulusHardySpace r) :
    ‖(cylindricalBoundaryPullback hr0 hr1 f).1‖ ^ 2 +
        ‖(cylindricalBoundaryPullback hr0 hr1 f).2‖ ^ 2 = ‖f‖ ^ 2 ∧
      ⟪(cylindricalBoundaryPullback hr0 hr1 f).1,
          (cylindricalBoundaryPullback hr0 hr1 g).1⟫_ℂ +
        ⟪(cylindricalBoundaryPullback hr0 hr1 f).2,
          (cylindricalBoundaryPullback hr0 hr1 g).2⟫_ℂ = ⟪f, g⟫_ℂ ∧
      (∀ m : ℤ, fourierCoeff (cylindricalBoundaryPullback hr0 hr1 f).1 m =
          f.laurentCoeff (-m) * (r : ℂ) ^ (-m) ∧
        fourierCoeff (cylindricalBoundaryPullback hr0 hr1 f).2 m =
          f.laurentCoeff (-m) * (r⁻¹ : ℂ) ^ (-m)) := by
  let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
  refine ⟨?_, ?_, fun m ↦ ⟨fourierCoeff_cylindricalBoundaryPullback_fst hr0 hr1 f m,
    fourierCoeff_cylindricalBoundaryPullback_snd hr0 hr1 f m⟩⟩
  · rw [← (fourierBasis (T := (1 : ℝ))).repr.norm_map (cylindricalBoundaryPullback hr0 hr1 f).1,
      ← (fourierBasis (T := (1 : ℝ))).repr.norm_map (cylindricalBoundaryPullback hr0 hr1 f).2,
      lp_norm_sq_eq_tsum, lp_norm_sq_eq_tsum]
    have hs1 : Summable fun m : ℤ ↦
        ‖(fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 f).1 m‖ ^ 2 := by
      simpa [fourierBasis_repr] using summable_boundary_inner_sq hr0 hr1 f
    have hs2 : Summable fun m : ℤ ↦
        ‖(fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 f).2 m‖ ^ 2 := by
      simpa [fourierBasis_repr] using summable_boundary_outer_sq hr0 hr1 f
    rw [← hs1.tsum_add hs2]
    have hterm : (fun m : ℤ ↦
        ‖(fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 f).1 m‖ ^ 2 +
        ‖(fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 f).2 m‖ ^ 2) =
        fun m : ℤ ↦ ‖f.laurentCoeff (-m)‖ ^ 2 * annulusWeight r (-m) := by
      ext m
      rw [fourierBasis_repr, fourierBasis_repr,
        fourierCoeff_cylindricalBoundaryPullback_fst hr0 hr1 f m,
        fourierCoeff_cylindricalBoundaryPullback_snd hr0 hr1 f m,
        norm_mul, norm_mul, mul_pow, mul_pow, norm_zpow, norm_zpow, norm_inv, Complex.norm_real,
        Real.norm_of_nonneg hr0.le, real_zpow_sq, real_zpow_sq, annulusWeight_def]
      ring
    rw [hterm]
    have hneg := (Equiv.neg ℤ).tsum_eq (fun k : ℤ ↦ ‖f.laurentCoeff k‖ ^ 2 * annulusWeight r k)
    simp only [Equiv.neg_apply] at hneg
    rw [hneg, ← f.norm_sq_eq_tsum hr0 hr1]
  · rw [← (fourierBasis (T := (1 : ℝ))).repr.inner_map_map
        (cylindricalBoundaryPullback hr0 hr1 f).1 (cylindricalBoundaryPullback hr0 hr1 g).1,
      ← (fourierBasis (T := (1 : ℝ))).repr.inner_map_map
        (cylindricalBoundaryPullback hr0 hr1 f).2 (cylindricalBoundaryPullback hr0 hr1 g).2,
      lp_inner_eq_tsum, lp_inner_eq_tsum]
    have hs1 : Summable fun m : ℤ ↦
        star ((fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 f).1 m) *
          (fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 g).1 m := by
      simpa [Complex.inner, mul_comm] using (lp.hasSum_inner (𝕜 := ℂ)
        ((fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 f).1)
        ((fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 g).1)).summable
    have hs2 : Summable fun m : ℤ ↦
        star ((fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 f).2 m) *
          (fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 g).2 m := by
      simpa [Complex.inner, mul_comm] using (lp.hasSum_inner (𝕜 := ℂ)
        ((fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 f).2)
        ((fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 g).2)).summable
    rw [← hs1.tsum_add hs2]
    have hterm : (fun m : ℤ ↦
        star ((fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 f).1 m) *
          (fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 g).1 m +
        star ((fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 f).2 m) *
          (fourierBasis (T := (1 : ℝ))).repr (cylindricalBoundaryPullback hr0 hr1 g).2 m) =
        fun m : ℤ ↦ star (f.laurentCoeff (-m)) * g.laurentCoeff (-m) *
          (annulusWeight r (-m) : ℂ) := by
      ext m
      rw [fourierBasis_repr, fourierBasis_repr, fourierBasis_repr, fourierBasis_repr,
        fourierCoeff_cylindricalBoundaryPullback_fst hr0 hr1 f m,
        fourierCoeff_cylindricalBoundaryPullback_fst hr0 hr1 g m,
        fourierCoeff_cylindricalBoundaryPullback_snd hr0 hr1 f m,
        fourierCoeff_cylindricalBoundaryPullback_snd hr0 hr1 g m, annulusWeight_def]
      simp only [star_mul', star_zpow₀, star_inv₀, Complex.star_def, Complex.conj_ofReal]
      push_cast
      have h1 : (r : ℂ) ^ (-m) * (r : ℂ) ^ (-m) = (r : ℂ) ^ (2 * (-m)) := by
        rw [← zpow_add₀ (Complex.ofReal_ne_zero.mpr hr0.ne'), two_mul]
      have h2 : (r : ℂ)⁻¹ ^ (-m) * (r : ℂ)⁻¹ ^ (-m) = (r : ℂ)⁻¹ ^ (2 * (-m)) := by
        rw [← zpow_add₀ (inv_ne_zero (Complex.ofReal_ne_zero.mpr hr0.ne')), two_mul]
      rw [← h1, ← h2]; ring
    rw [hterm]
    have hneg := (Equiv.neg ℤ).tsum_eq
      (fun k : ℤ ↦ star (f.laurentCoeff k) * g.laurentCoeff k * (annulusWeight r k : ℂ))
    simp only [Equiv.neg_apply] at hneg
    rw [hneg, ← f.inner_eq_tsum hr0 hr1 g]

/-- As the cylindrical height `s` increases to `hardyHalfHeight r`, the sum of the squared
$L^2$-means on the symmetric cylindrical slices `s` and `-s` converges to `‖f‖ ^ 2`. -/
theorem tendsto_cylindricalSlice_radialSqMean_add {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (f : AnnulusHardySpace r) :
    Tendsto (fun s : ℝ ↦ radialSqMean f (Real.exp (-(2 * Real.pi) * s)) +
        radialSqMean f (Real.exp (2 * Real.pi * s)))
      (𝓝[<] hardyHalfHeight r) (𝓝 (‖f‖ ^ 2)) := by
  have hcont : Continuous fun s : ℝ ↦ Real.exp (-(2 * Real.pi) * s) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hmaps : Tendsto (fun s : ℝ ↦ Real.exp (-(2 * Real.pi) * s))
      (𝓝[<] hardyHalfHeight r) (𝓝[>] r) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have ht := (hcont.continuousAt (x := hardyHalfHeight r)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Iio (hardyHalfHeight r)))
      rwa [neg_mul, exp_neg_two_pi_hardyHalfHeight hr0] at ht
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
      have hs' : s < hardyHalfHeight r := hs
      rw [Set.mem_Ioi, ← exp_neg_two_pi_hardyHalfHeight hr0]
      exact Real.exp_lt_exp.mpr (by nlinarith)
  refine ((f.tendsto_radialSqMean_add_inv hr0 hr1).comp hmaps).congr fun s ↦ ?_
  dsimp only [Function.comp_apply]
  rw [← Real.exp_neg, show -(-(2 * Real.pi) * s) = 2 * Real.pi * s by ring]

end HardyCylindricalPullback

/-! ### Section 4: Hardy Three-Circles Log-Convexity of `Complex.radialSqMean` -/

section HardyRadialConvexity

private lemma rpow_annulusExponent_zpow {ρ₁ ρ₂ ρ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂)
    (hρ : ρ ∈ Set.Icc ρ₁ ρ₂) (k : ℤ) :
    ρ ^ (2 * k) = (ρ₁ ^ (2 * k)) ^ (1 - annulusExponent ρ₁ ρ₂ ρ) *
      (ρ₂ ^ (2 * k)) ^ (annulusExponent ρ₁ ρ₂ ρ) := by
  have hρ_pos : 0 < ρ := hρ₁.trans_le hρ.1
  have hρ₂_pos : 0 < ρ₂ := hρ₁.trans hρ₁₂
  set θ := annulusExponent ρ₁ ρ₂ ρ
  have hlog : Real.log ρ = (1 - θ) * Real.log ρ₁ + θ * Real.log ρ₂ := by
    have hsub : Real.log ρ₂ - Real.log ρ₁ ≠ 0 :=
      sub_ne_zero.mpr (Real.log_lt_log hρ₁ hρ₁₂).ne'
    dsimp [θ]
    rw [annulusExponent_def, Real.log_div hρ_pos.ne' hρ₁.ne', Real.log_div hρ₂_pos.ne' hρ₁.ne']
    field_simp [hsub]; ring
  have hbase : ρ = ρ₁ ^ (1 - θ) * ρ₂ ^ θ := by
    rw [Real.rpow_def_of_pos hρ₁, Real.rpow_def_of_pos hρ₂_pos, ← Real.exp_add,
      show Real.log ρ₁ * (1 - θ) + Real.log ρ₂ * θ = Real.log ρ by linarith, Real.exp_log hρ_pos]
  calc ρ ^ (2 * k) = (ρ₁ ^ (1 - θ) * ρ₂ ^ θ) ^ (2 * k) := by rw [hbase]
    _ = (ρ₁ ^ (1 - θ)) ^ (2 * k) * (ρ₂ ^ θ) ^ (2 * k) := mul_zpow _ _ _
    _ = (ρ₁ ^ (2 * k)) ^ (1 - θ) * (ρ₂ ^ (2 * k)) ^ θ := by
      congr 1 <;> rw [← Real.rpow_intCast, ← Real.rpow_intCast, ← Real.rpow_mul,
        ← Real.rpow_mul, mul_comm] <;> positivity

private lemma radialSqMean_eq_zero_of_eq_zero {r ρ₀ ρ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hρ₀1 : r < ρ₀) (hρ₀2 : ρ₀ < r⁻¹) (hρ1 : r < ρ) (hρ2 : ρ < r⁻¹)
    (hzero : radialSqMean f ρ₀ = 0) : radialSqMean f ρ = 0 := by
  have hρ₀_pos : 0 < ρ₀ := hr0.trans hρ₀1
  have hsum₀ := hasSum_radialSqMean_of_differentiableOn hr0 hr1 hf hρ₀1 hρ₀2
  have hsum := hasSum_radialSqMean_of_differentiableOn hr0 hr1 hf hρ1 hρ2
  rw [← hsum.tsum_eq]
  have hall : ∀ k : ℤ, ‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 * ρ ^ (2 * k) = 0 := by
    intro k
    have hc0 : ‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 * ρ₀ ^ (2 * k) = 0 :=
      le_antisymm (by
        have hle := hsum₀.summable.le_tsum k (fun _ _ ↦ by positivity)
        rwa [hsum₀.tsum_eq, hzero] at hle) (by positivity)
    have hck : ‖TauCeti.circleLaurentCoeff f 0 1 k‖ ^ 2 = 0 :=
      (mul_eq_zero.mp hc0).resolve_right (zpow_pos hρ₀_pos _).ne'
    simp [hck]
  simp only [hall, tsum_zero]

/-- **Hardy Three-Circles Inequality for `radialSqMean`**: for `f` holomorphic on
`openAnnulus r r⁻¹` (`0 < r < 1`) and `r < ρ₁ < ρ₂ < r⁻¹`, `ρ ∈ [ρ₁, ρ₂]`,
`radialSqMean f ρ ≤ radialSqMean f ρ₁ ^ (1 - θ) * radialSqMean f ρ₂ ^ θ`
where `θ = annulusExponent ρ₁ ρ₂ ρ`. -/
theorem radialSqMean_le_rpow_annulusExponent {r ρ₁ ρ₂ ρ : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hρ₁ : r < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂ : ρ₂ < r⁻¹) (hρ : ρ ∈ Set.Icc ρ₁ ρ₂) :
    radialSqMean f ρ ≤
      radialSqMean f ρ₁ ^ (1 - annulusExponent ρ₁ ρ₂ ρ) *
        radialSqMean f ρ₂ ^ (annulusExponent ρ₁ ρ₂ ρ) := by
  have hρ₁_pos : 0 < ρ₁ := hr0.trans hρ₁
  have hρ₂_pos : 0 < ρ₂ := hρ₁_pos.trans hρ₁₂
  have hρ_lo : r < ρ := hρ₁.trans_le hρ.1
  have hρ_hi : ρ < r⁻¹ := hρ.2.trans_lt hρ₂
  by_cases hS₁ : radialSqMean f ρ₁ = 0
  · rw [radialSqMean_eq_zero_of_eq_zero hr0 hr1 hf hρ₁ (hρ₁₂.trans hρ₂) hρ_lo hρ_hi hS₁]
    exact mul_nonneg (Real.rpow_nonneg (radialSqMean_nonneg f ρ₁) _)
      (Real.rpow_nonneg (radialSqMean_nonneg f ρ₂) _)
  · by_cases hS₂ : radialSqMean f ρ₂ = 0
    · rw [radialSqMean_eq_zero_of_eq_zero hr0 hr1 hf (hρ₁.trans hρ₁₂) hρ₂ hρ_lo hρ_hi hS₂]
      exact mul_nonneg (Real.rpow_nonneg (radialSqMean_nonneg f ρ₁) _)
        (Real.rpow_nonneg (radialSqMean_nonneg f ρ₂) _)
    · set c := TauCeti.circleLaurentCoeff f 0 1
      set θ := annulusExponent ρ₁ ρ₂ ρ
      have hθ : θ ∈ Set.Icc (0 : ℝ) 1 := annulusExponent_mem_Icc hρ₁_pos hρ₁₂ hρ
      have hsum₁ := hasSum_radialSqMean_of_differentiableOn hr0 hr1 hf hρ₁ (hρ₁₂.trans hρ₂)
      have hsum₂ := hasSum_radialSqMean_of_differentiableOn hr0 hr1 hf (hρ₁.trans hρ₁₂) hρ₂
      have hsum := hasSum_radialSqMean_of_differentiableOn hr0 hr1 hf hρ_lo hρ_hi
      have hS₁_pos : 0 < radialSqMean f ρ₁ :=
        lt_of_le_of_ne (radialSqMean_nonneg f ρ₁) (Ne.symm hS₁)
      have hS₂_pos : 0 < radialSqMean f ρ₂ :=
        lt_of_le_of_ne (radialSqMean_nonneg f ρ₂) (Ne.symm hS₂)
      set S₁ := radialSqMean f ρ₁
      set S₂ := radialSqMean f ρ₂
      have hterm : ∀ k : ℤ,
          ‖c k‖ ^ 2 * ρ ^ (2 * k) / (S₁ ^ (1 - θ) * S₂ ^ θ) ≤
            (1 - θ) * (‖c k‖ ^ 2 * ρ₁ ^ (2 * k) / S₁) +
              θ * (‖c k‖ ^ 2 * ρ₂ ^ (2 * k) / S₂) := by
        intro k
        have h1 : 0 ≤ 1 - θ := sub_nonneg.mpr hθ.2
        have h2 : 0 ≤ θ := hθ.1
        have h12 : (1 - θ) + θ = 1 := by ring
        have hρ₁k : 0 ≤ ρ₁ ^ (2 * k) := zpow_nonneg hρ₁_pos.le _
        have hρ₂k : 0 ≤ ρ₂ ^ (2 * k) := zpow_nonneg hρ₂_pos.le _
        have hgeom := Real.geom_mean_le_arith_mean2_weighted h1 h2
          (div_nonneg (mul_nonneg (sq_nonneg ‖c k‖) hρ₁k) hS₁_pos.le)
          (div_nonneg (mul_nonneg (sq_nonneg ‖c k‖) hρ₂k) hS₂_pos.le) h12
        refine le_trans (le_of_eq ?_) hgeom
        rw [Real.div_rpow (mul_nonneg (sq_nonneg ‖c k‖) hρ₁k) hS₁_pos.le,
          Real.div_rpow (mul_nonneg (sq_nonneg ‖c k‖) hρ₂k) hS₂_pos.le,
          Real.mul_rpow (sq_nonneg ‖c k‖) hρ₁k, Real.mul_rpow (sq_nonneg ‖c k‖) hρ₂k,
          div_mul_div_comm]
        congr 1
        rw [rpow_annulusExponent_zpow hρ₁_pos hρ₁₂ hρ k]
        have hck_rpow : (‖c k‖ ^ 2) ^ (1 - θ) * (‖c k‖ ^ 2) ^ θ = ‖c k‖ ^ 2 := by
          by_cases h0 : ‖c k‖ ^ 2 = 0
          · rw [h0]
            by_cases hθ0 : θ = 0
            · rw [hθ0]; simp
            · rw [Real.zero_rpow hθ0, mul_zero]
          · rw [← Real.rpow_add (lt_of_le_of_ne (sq_nonneg _) (Ne.symm h0)), h12, Real.rpow_one]
        calc ‖c k‖ ^ 2 * ((ρ₁ ^ (2 * k)) ^ (1 - θ) * (ρ₂ ^ (2 * k)) ^ θ)
            = ((‖c k‖ ^ 2) ^ (1 - θ) * (‖c k‖ ^ 2) ^ θ) *
                ((ρ₁ ^ (2 * k)) ^ (1 - θ) * (ρ₂ ^ (2 * k)) ^ θ) := by rw [hck_rpow]
          _ = (‖c k‖ ^ 2) ^ (1 - θ) * (ρ₁ ^ (2 * k)) ^ (1 - θ) *
                ((‖c k‖ ^ 2) ^ θ * (ρ₂ ^ (2 * k)) ^ θ) := by ring
      have hdiv_pos : 0 < S₁ ^ (1 - θ) * S₂ ^ θ := by positivity
      have hsum_lhs : HasSum (fun k : ℤ ↦ ‖c k‖ ^ 2 * ρ ^ (2 * k) / (S₁ ^ (1 - θ) * S₂ ^ θ))
          (radialSqMean f ρ / (S₁ ^ (1 - θ) * S₂ ^ θ)) := hsum.div_const _
      have hsum_rhs : HasSum (fun k : ℤ ↦ (1 - θ) * (‖c k‖ ^ 2 * ρ₁ ^ (2 * k) / S₁) +
          θ * (‖c k‖ ^ 2 * ρ₂ ^ (2 * k) / S₂)) 1 := by
        have h1 := (hsum₁.div_const S₁).mul_left (1 - θ)
        have h2 := (hsum₂.div_const S₂).mul_left θ
        rw [div_self hS₁_pos.ne', mul_one] at h1; rw [div_self hS₂_pos.ne', mul_one] at h2
        simpa [sub_add_cancel] using h1.add h2
      have hle_one : radialSqMean f ρ / (S₁ ^ (1 - θ) * S₂ ^ θ) ≤ 1 :=
        calc radialSqMean f ρ / (S₁ ^ (1 - θ) * S₂ ^ θ)
            = ∑' k : ℤ, ‖c k‖ ^ 2 * ρ ^ (2 * k) / (S₁ ^ (1 - θ) * S₂ ^ θ) := hsum_lhs.tsum_eq.symm
          _ ≤ ∑' k : ℤ, ((1 - θ) * (‖c k‖ ^ 2 * ρ₁ ^ (2 * k) / S₁) +
                θ * (‖c k‖ ^ 2 * ρ₂ ^ (2 * k) / S₂)) :=
              hsum_lhs.summable.tsum_le_tsum hterm hsum_rhs.summable
          _ = 1 := hsum_rhs.tsum_eq
      exact (div_le_one hdiv_pos).mp hle_one

private lemma log_radialSqMean_combo_le {r x y a b : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    (hx_lo : Real.log r < x) (hxy : x < y) (hy_hi : y < Real.log r⁻¹)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hpx : 0 < radialSqMean f (Real.exp x)) (hpy : 0 < radialSqMean f (Real.exp y))
    (hpmid : 0 < radialSqMean f (Real.exp (a * x + b * y))) :
    Real.log (radialSqMean f (Real.exp (a * x + b * y))) ≤
      a * Real.log (radialSqMean f (Real.exp x)) + b * Real.log (radialSqMean f (Real.exp y)) := by
  have ha_eq : a = 1 - b := by linarith
  have hr_lt_ex : r < Real.exp x := by rw [← Real.exp_log hr0]; exact Real.exp_lt_exp.mpr hx_lo
  have hex_lt_ey : Real.exp x < Real.exp y := Real.exp_lt_exp.mpr hxy
  have hey_lt_inv : Real.exp y < r⁻¹ := by
    rw [← Real.exp_log (inv_pos.mpr hr0)]; exact Real.exp_lt_exp.mpr hy_hi
  have hmid_mem : Real.exp (a * x + b * y) ∈ Set.Icc (Real.exp x) (Real.exp y) :=
    ⟨Real.exp_le_exp.mpr (by rw [ha_eq]; nlinarith),
      Real.exp_le_exp.mpr (by rw [ha_eq]; nlinarith)⟩
  have hexp_eq : annulusExponent (Real.exp x) (Real.exp y) (Real.exp (a * x + b * y)) = b := by
    rw [annulusExponent_def, ← Real.exp_sub, ← Real.exp_sub, Real.log_exp, Real.log_exp]
    rw [show a * x + b * y - x = b * (y - x) by rw [ha_eq]; ring,
      mul_div_cancel_right₀ _ (sub_ne_zero.mpr hxy.ne')]
  have hmain := radialSqMean_le_rpow_annulusExponent hr0 hr1 hf hr_lt_ex hex_lt_ey hey_lt_inv
    hmid_mem
  rw [hexp_eq, ← ha_eq] at hmain
  have hlog_le := Real.log_le_log hpmid hmain
  rw [Real.log_mul (Real.rpow_pos_of_pos hpx _).ne' (Real.rpow_pos_of_pos hpy _).ne',
    Real.log_rpow hpx, Real.log_rpow hpy] at hlog_le
  simpa [mul_comm] using hlog_le

/-- **Hardy Three-Circles Logarithmic Convexity of `radialSqMean`**: for `f` holomorphic on
`openAnnulus r r⁻¹` (`0 < r < 1`), the logarithmic radial $L^2$-mean
`t ↦ Real.log (radialSqMean f (Real.exp t))` is convex on every convex subset
`I ⊆ Set.Ioo (Real.log r) (Real.log r⁻¹)` where `radialSqMean f (Real.exp t) > 0`. -/
theorem radialSqMean_threeCircles_logConvex {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (openAnnulus r r⁻¹))
    {I : Set ℝ} (hI_conv : Convex ℝ I) (hI_sub : I ⊆ Set.Ioo (Real.log r) (Real.log r⁻¹))
    (hpos : ∀ t ∈ I, 0 < radialSqMean f (Real.exp t)) :
    ConvexOn ℝ I (fun t : ℝ ↦ Real.log (radialSqMean f (Real.exp t))) := by
  refine ⟨hI_conv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hmid_pos : 0 < radialSqMean f (Real.exp (a * x + b * y)) :=
    hpos _ (hI_conv hx hy ha hb hab)
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact log_radialSqMean_combo_le hr0 hr1 hf (hI_sub hx).1 hxy (hI_sub hy).2 ha hb hab
      (hpos x hx) (hpos y hy) hmid_pos
  · rw [show a * x + b * x = x by calc _ = (a + b) * x := by ring
        _ = x := by rw [hab, one_mul],
      show a * Real.log (radialSqMean f (Real.exp x)) +
          b * Real.log (radialSqMean f (Real.exp x)) =
          Real.log (radialSqMean f (Real.exp x)) by
        calc _ = (a + b) * Real.log (radialSqMean f (Real.exp x)) := by ring
          _ = Real.log (radialSqMean f (Real.exp x)) := by rw [hab, one_mul]]
  · have hcomm : a * x + b * y = b * y + a * x := add_comm _ _
    have hle := log_radialSqMean_combo_le hr0 hr1 hf (hI_sub hy).1 hyx (hI_sub hx).2 hb ha
      (by linarith) (hpos y hy) (hpos x hx) (hcomm ▸ hmid_pos)
    linarith [hcomm ▸ hle]

/-- Comparison between the radial $L^2$-mean `radialSqMean` and the Hadamard circle supremum
`circleMaxNorm`: `radialSqMean f ρ ≤ circleMaxNorm f 0 ρ ^ 2`. -/
theorem radialSqMean_le_sq_circleMaxNorm {f : ℂ → ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hf : ContinuousOn f (Metric.sphere (0 : ℂ) ρ)) :
    radialSqMean f ρ ≤ circleMaxNorm f 0 ρ ^ 2 := by
  rw [radialSqMean_def]
  have hpi : 0 < 2 * Real.pi := Real.two_pi_pos
  have hint_le : ∫ θ in (0 : ℝ)..(2 * Real.pi),
      ‖f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 ≤
      ∫ _θ in (0 : ℝ)..(2 * Real.pi), circleMaxNorm f 0 ρ ^ 2 := by
    refine intervalIntegral.integral_mono_on hpi.le ?_ intervalIntegrable_const fun θ _ ↦ ?_
    · refine ContinuousOn.intervalIntegrable ?_
      exact ((hf.comp_continuous (continuous_const.mul (Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const))) fun θ ↦ by
        simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hρ]).norm.pow 2).continuousOn
    · exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_circleMaxNorm hf (by
        simp [Complex.norm_exp_ofReal_mul_I, abs_of_nonneg hρ])) 2
  rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hint_le
  calc (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..(2 * Real.pi),
        ‖f ((ρ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2
      ≤ (2 * Real.pi)⁻¹ * (2 * Real.pi * circleMaxNorm f 0 ρ ^ 2) :=
        mul_le_mul_of_nonneg_left hint_le (inv_nonneg.mpr hpi.le)
    _ = circleMaxNorm f 0 ρ ^ 2 := by field_simp [hpi.ne']

end HardyRadialConvexity

/-! ### Section 5: Dyadic Annulus Non-Vacuity and Sharpness Witness -/

section DyadicWitness

/-- Explicit non-vacuity and sharpness witness on the dyadic annulus `r = 1 / 2`:
* `openAnnulus (1 / 2) (1 / 2)⁻¹` has exact ring modulus `2 * hardyHalfHeight (1 / 2) > 0`;
* `cylindricalCollar Puncture.zero 0 (hardyHalfHeight (1 / 2))` is a conformal annulus with exact
  ring modulus `hardyHalfHeight (1 / 2)`;
* the Hardy monomial `AnnulusHardySpace.monomial (1 / 2) 1` has exact squared norm `17 / 4`,
  matched by `cylindricalBoundaryPullback`, and unit circle mean `radialSqMean = 1`. -/
private theorem dyadicAnnulus_hardyModulus_witness :
    let r : ℝ := 1 / 2
    let hr0 : 0 < r := by norm_num
    let hr1 : r < 1 := by norm_num
    0 < hardyHalfHeight r ∧
      ringModulus (openAnnulus r r⁻¹) = 2 * hardyHalfHeight r ∧
      IsConformalAnnulus (cylindricalCollar Puncture.zero 0 (hardyHalfHeight r)) ∧
      ringModulus (cylindricalCollar Puncture.zero 0 (hardyHalfHeight r)) = hardyHalfHeight r ∧
      ‖AnnulusHardySpace.monomial r 1‖ ^ 2 = 17 / 4 ∧
      ‖(cylindricalBoundaryPullback hr0 hr1 (AnnulusHardySpace.monomial r 1)).1‖ ^ 2 +
        ‖(cylindricalBoundaryPullback hr0 hr1 (AnnulusHardySpace.monomial r 1)).2‖ ^ 2 = 17 / 4 ∧
      radialSqMean (AnnulusHardySpace.monomial r 1) 1 = 1 := by
  intro r hr0 hr1
  have hhpos : 0 < hardyHalfHeight r := hardyHalfHeight_pos hr0 hr1
  have hcol := truncatedCylinder_conformalAnnulus_modulus Puncture.zero le_rfl hhpos
  have hnorm : ‖AnnulusHardySpace.monomial r 1‖ ^ 2 = 17 / 4 := by
    rw [AnnulusHardySpace.norm_sq_monomial hr0 hr1 1, annulusWeight_def]; norm_num [r]
  have hiso := (annulusHardy_cylindricalPullback_isometry hr0 hr1
    (AnnulusHardySpace.monomial r 1) (AnnulusHardySpace.monomial r 1)).1
  have hmean : radialSqMean (AnnulusHardySpace.monomial r 1) 1 = 1 := by
    rw [radialSqMean_def]
    have hval : ∀ θ : ℝ,
        ‖AnnulusHardySpace.monomial r 1 (((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))‖ ^ 2 =
          1 := by
      intro θ
      have hmem : ((1 : ℝ) : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) ∈ openAnnulus r r⁻¹ := by
        rw [mem_openAnnulus, Complex.ofReal_one, one_mul, Complex.norm_exp_ofReal_mul_I]
        norm_num [r]
      rw [AnnulusHardySpace.monomial_apply_of_mem 1 hmem, zpow_one, Complex.ofReal_one, one_mul,
        Complex.norm_exp_ofReal_mul_I, one_pow]
    simp_rw [hval]
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one,
      inv_mul_cancel₀ Real.two_pi_pos.ne']
  exact ⟨hhpos, ringModulus_openAnnulus_symm_eq hr0 hr1, hcol.1, by rw [hcol.2, sub_zero],
    hnorm, by rw [hiso, hnorm], hmean⟩

end DyadicWitness

end PaperLib.Analysis.PolygonAnnulusHardyInterop
