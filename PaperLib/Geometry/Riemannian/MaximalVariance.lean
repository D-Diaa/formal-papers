/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Riemannian.SphereSobolev.Volume
public import PaperLib.Geometry.Riemannian.WarpedSphereDiameter
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Distance
public import TauCeti.Geometry.Manifold.Riemannian.Isometry.Sphere.Basic
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Total

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Maximal Scalar Variance on Compact Riemannian Manifolds and Spheres

Defines the maximal scalar variance `Manifold.maxScalarVariance` of a compact Riemannian
manifold $(M, g)$:
$$\mathcal{M}(M) = \frac{1}{\dim(M) \, \mathrm{Vol}(M)}
  \sup_{p \in M} \int_M \mathrm{dist}(p, y)^2 \, d\mathrm{Vol}_M(y),$$
proves basepoint independence for Riemannian homogeneous manifolds
(`IsPretransitive (Isom I M) M`), and computes exact closed-form formulas for all round unit
spheres $S^n \subseteq \mathbb{R}^{n+1}$ ($n \ge 1$), including $S^1$, $S^2$, $S^3$, even
$n \ge 2$, and odd $n \ge 3$, under standard Lean axioms.

## Main declarations

* `Manifold.maxScalarVariance`, `Manifold.maxScalarVariance_def`,
  `Manifold.maxScalarVariance_nonneg`,
  `Manifold.integral_riemannianEDist_sq_eq_of_isPretransitive`,
  `Manifold.maxScalarVariance_eq_of_isPretransitive`.
* `Manifold.maxScalarVariance_sphere_eq`,
  `Manifold.maxScalarVariance_sphere_pos`,
  `Manifold.maxScalarVariance_sphere_one`,
  `Manifold.maxScalarVariance_sphere_even`,
  `Manifold.maxScalarVariance_sphere_two`,
  `Manifold.maxScalarVariance_sphere_odd`,
  `Manifold.maxScalarVariance_sphere_three`.
-/

public section

open Bundle MeasureTheory Metric Module Set Filter
open scoped ENNReal InnerProductSpace RealInnerProductSpace Manifold Topology

noncomputable section

namespace Manifold

open TauCeti TauCeti.Manifold

attribute [local instance] TauCeti.finrank_euclideanSpace_fin_succ_fact

/-! ### Section 1: Maximal Scalar Variance on Compact Riemannian Manifolds -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [CompactSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [MeasurableSpace M] [BorelSpace M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]

/-- Maximal scalar variance of a compact Riemannian manifold `(M, g)`:
`(dim M * Vol M)⁻¹ * ⨆ p : M, ∫ y : M, dist(p, y)^2 dVol_M(y)`. -/
def maxScalarVariance : ℝ :=
  (⨆ p : M, ∫ y : M, (Manifold.riemannianEDist I p y).toReal ^ 2 ∂riemannianVolume I M) /
    ((finrank ℝ E : ℝ) * riemannianTotalVolume I M)

/-- Definitional expansion of `Manifold.maxScalarVariance`. -/
theorem maxScalarVariance_def :
    maxScalarVariance I M =
      (⨆ p : M, ∫ y : M, (Manifold.riemannianEDist I p y).toReal ^ 2 ∂riemannianVolume I M) /
        ((finrank ℝ E : ℝ) * riemannianTotalVolume I M) :=
  by rfl

/-- Maximal scalar variance is always nonnegative. -/
theorem maxScalarVariance_nonneg : 0 ≤ maxScalarVariance I M := by
  rw [maxScalarVariance_def]
  refine div_nonneg (Real.iSup_nonneg fun p ↦ integral_nonneg fun y ↦ sq_nonneg _) ?_
  exact mul_nonneg (Nat.cast_nonneg _) riemannianTotalVolume_nonneg

variable {I M}

/-- On any compact Riemannian manifold whose isometry group acts transitively,
`∫ y, dist(p, y)^2 dVol(y)` is independent of `p`. -/
theorem integral_riemannianEDist_sq_eq_of_isPretransitive
    [MulAction.IsPretransitive (Isom I M) M] (p q : M) :
    ∫ y : M, (Manifold.riemannianEDist I q y).toReal ^ 2 ∂riemannianVolume I M =
      ∫ y : M, (Manifold.riemannianEDist I p y).toReal ^ 2 ∂riemannianVolume I M := by
  obtain ⟨Φ, rfl⟩ := MulAction.exists_smul_eq (Isom I M) p q
  have hmp : MeasurePreserving Φ (riemannianVolume I M) (riemannianVolume I M) :=
    Φ.measurePreserving_riemannianVolume
  have heq :
      (fun y : M ↦ (Manifold.riemannianEDist I (Φ • p) (Φ y)).toReal ^ 2) =
        fun y : M ↦ (Manifold.riemannianEDist I p y).toReal ^ 2 := by
    funext y
    change (Manifold.riemannianEDist I (Φ p) (Φ y)).toReal ^ 2 = _
    rw [Φ.riemannianEDist_eq]
  have hcomp :=
    hmp.integral_comp (g := fun y : M ↦ (Manifold.riemannianEDist I (Φ • p) y).toReal ^ 2)
      Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
  rw [← hcomp]
  simp only [heq]

/-- On a nonempty homogeneous compact Riemannian manifold, the maximal scalar variance equals
the normalized second distance moment from any single base point `p : M`. -/
theorem maxScalarVariance_eq_of_isPretransitive [Nonempty M]
    [MulAction.IsPretransitive (Isom I M) M] (p : M) :
    maxScalarVariance I M =
      (∫ y : M, (Manifold.riemannianEDist I p y).toReal ^ 2 ∂riemannianVolume I M) /
        ((finrank ℝ E : ℝ) * riemannianTotalVolume I M) := by
  rw [maxScalarVariance_def]
  have hconst :
      (fun q : M ↦
        ∫ y : M, (Manifold.riemannianEDist I q y).toReal ^ 2 ∂riemannianVolume I M) =
        fun _ ↦ ∫ y : M, (Manifold.riemannianEDist I p y).toReal ^ 2 ∂riemannianVolume I M :=
    funext fun q ↦ integral_riemannianEDist_sq_eq_of_isPretransitive p q
  rw [hconst, ciSup_const]

end General

/-! ### Section 2: Trigonometric Recurrence for `∫₀^π r² sin^m r dr` -/

section TrigIntegrals

private def rSqSinPowInt (m : ℕ) : ℝ :=
  ∫ r in (0 : ℝ)..Real.pi, r ^ 2 * Real.sin r ^ m

private def sinPowInt (m : ℕ) : ℝ :=
  ∫ r in (0 : ℝ)..Real.pi, Real.sin r ^ m

private lemma sinPowInt_pos (m : ℕ) : 0 < sinPowInt m :=
  integral_sin_pow_pos m

private lemma sinPowInt_recurrence (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) * sinPowInt (m + 2) = ((m + 1 : ℕ) : ℝ) * sinPowInt m := by
  have h := integral_sin_pow (a := 0) (b := Real.pi) m
  simp only [Real.sin_zero, Real.sin_pi, zero_pow (Nat.succ_ne_zero m)] at h
  have hne : (m : ℝ) + 2 ≠ 0 := by positivity
  rw [sinPowInt, sinPowInt, h]
  push_cast
  field_simp [hne]
  ring

private lemma integral_two_r_sin_pow_mul_cos (m : ℕ) :
    ∫ r in (0 : ℝ)..Real.pi, 2 * r * Real.sin r ^ (m + 1) * Real.cos r =
      -(2 / ((m + 2 : ℕ) : ℝ)) * sinPowInt (m + 2) := by
  let g : ℝ → ℝ := fun r ↦ r * Real.sin r ^ (m + 2)
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt g (Real.sin r ^ (m + 2) +
        ((m + 2 : ℕ) : ℝ) * r * Real.sin r ^ (m + 1) * Real.cos r) r := by
    intro r _
    have hs : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (m + 2))
        (((m + 2 : ℕ) : ℝ) * Real.sin r ^ (m + 1) * Real.cos r) r := by
      have hp := (Real.hasDerivAt_sin r).pow (m + 2)
      change HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (m + 2))
        (((m + 2 : ℕ) : ℝ) * Real.sin r ^ (m + 2 - 1) * Real.cos r) r at hp
      rw [show m + 2 - 1 = m + 1 from rfl] at hp
      exact hp
    have hg := (hasDerivAt_id' r).mul hs
    change HasDerivAt (fun t : ℝ ↦ t * Real.sin t ^ (m + 2)) _ r
    convert hg using 1
    ring
  have hcont : Continuous (fun r : ℝ ↦ Real.sin r ^ (m + 2) +
      ((m + 2 : ℕ) : ℝ) * r * Real.sin r ^ (m + 1) * Real.cos r) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (0 : ℝ) Real.pi)
  have hg0 : g 0 = 0 := by simp [g]
  have hgpi : g Real.pi = 0 := by simp [g]
  rw [hg0, hgpi, sub_zero] at hftc
  have hint1 : IntervalIntegrable (fun r : ℝ ↦ Real.sin r ^ (m + 2)) volume 0 Real.pi :=
    (Continuous.pow Real.continuous_sin _).intervalIntegrable _ _
  have hint2 : IntervalIntegrable
      (fun r : ℝ ↦ ((m + 2 : ℕ) : ℝ) * r * Real.sin r ^ (m + 1) * Real.cos r) volume 0 Real.pi :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_add hint1 hint2] at hftc
  have hlin :
      (fun r : ℝ ↦ ((m + 2 : ℕ) : ℝ) * r * Real.sin r ^ (m + 1) * Real.cos r) =
        fun r : ℝ ↦ (((m + 2 : ℕ) : ℝ) / 2) * (2 * r * Real.sin r ^ (m + 1) * Real.cos r) := by
    ext r
    ring
  rw [hlin, intervalIntegral.integral_const_mul] at hftc
  change sinPowInt (m + 2) +
      ((m + 2 : ℕ) : ℝ) / 2 *
        (∫ r in (0 : ℝ)..Real.pi, 2 * r * Real.sin r ^ (m + 1) * Real.cos r) = 0 at hftc
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp [hm2] at hftc ⊢
  linarith

private lemma rSqSinPowInt_recurrence (m : ℕ) :
    ((m + 2 : ℕ) : ℝ) * rSqSinPowInt (m + 2) - ((m + 1 : ℕ) : ℝ) * rSqSinPowInt m =
      -(2 / ((m + 2 : ℕ) : ℝ)) * sinPowInt (m + 2) := by
  let f : ℝ → ℝ := fun r ↦ r ^ 2 * Real.sin r ^ (m + 1) * Real.cos r
  have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) Real.pi,
      HasDerivAt f (2 * r * Real.sin r ^ (m + 1) * Real.cos r +
        ((m + 1 : ℕ) : ℝ) * r ^ 2 * Real.sin r ^ m -
        ((m + 2 : ℕ) : ℝ) * r ^ 2 * Real.sin r ^ (m + 2)) r := by
    intro r _
    have h1 : HasDerivAt (fun t ↦ t ^ 2 * Real.sin t ^ (m + 1))
        ((2 * r) * Real.sin r ^ (m + 1) +
          r ^ 2 * (((m + 1 : ℕ) : ℝ) * Real.sin r ^ m * Real.cos r)) r := by
      have hp1 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r)
      have hp2 : HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * Real.sin r ^ m * Real.cos r) r := by
        have hp := (Real.hasDerivAt_sin r).pow (m + 1)
        change HasDerivAt (fun t : ℝ ↦ Real.sin t ^ (m + 1))
          (((m + 1 : ℕ) : ℝ) * Real.sin r ^ (m + 1 - 1) * Real.cos r) r at hp
        simpa only [Nat.add_sub_cancel] using hp
      exact hp1.mul hp2
    have hf := h1.mul (Real.hasDerivAt_cos r)
    convert hf using 1
    have hcs : Real.cos r ^ 2 = 1 - Real.sin r ^ 2 := Real.cos_sq' r
    have hp1 : Real.sin r ^ (m + 1) = Real.sin r ^ m * Real.sin r := pow_succ (Real.sin r) m
    have hp2 : Real.sin r ^ (m + 2) = Real.sin r ^ m * Real.sin r ^ 2 := by ring
    push_cast
    calc
      2 * r * Real.sin r ^ (m + 1) * Real.cos r + ((m : ℝ) + 1) * r ^ 2 * Real.sin r ^ m -
          ((m : ℝ) + 2) * r ^ 2 * Real.sin r ^ (m + 2)
          = 2 * r * Real.sin r ^ (m + 1) * Real.cos r +
              ((m : ℝ) + 1) * r ^ 2 * Real.sin r ^ m * (Real.cos r ^ 2 + Real.sin r ^ 2) -
              ((m : ℝ) + 2) * r ^ 2 * Real.sin r ^ (m + 2) := by
            rw [Real.cos_sq_add_sin_sq, mul_one]
      _ = (2 * r * Real.sin r ^ (m + 1) +
              r ^ 2 * (((m : ℝ) + 1) * Real.sin r ^ m * Real.cos r)) * Real.cos r +
            r ^ 2 * Real.sin r ^ (m + 1) * -Real.sin r := by
            rw [hp1, hp2]; ring
  have hcont : Continuous (fun r : ℝ ↦ 2 * r * Real.sin r ^ (m + 1) * Real.cos r +
      ((m + 1 : ℕ) : ℝ) * r ^ 2 * Real.sin r ^ m -
      ((m + 2 : ℕ) : ℝ) * r ^ 2 * Real.sin r ^ (m + 2)) := by
    fun_prop
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable (0 : ℝ) Real.pi)
  have hf0 : f 0 = 0 := by simp [f]
  have hfpi : f Real.pi = 0 := by simp [f]
  rw [hf0, hfpi, sub_zero] at hftc
  have hi1 : IntervalIntegrable (fun r : ℝ ↦ 2 * r * Real.sin r ^ (m + 1) * Real.cos r)
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi2 : IntervalIntegrable (fun r : ℝ ↦ ((m + 1 : ℕ) : ℝ) * r ^ 2 * Real.sin r ^ m)
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  have hi3 : IntervalIntegrable (fun r : ℝ ↦ ((m + 2 : ℕ) : ℝ) * r ^ 2 * Real.sin r ^ (m + 2))
      volume 0 Real.pi := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [intervalIntegral.integral_sub (hi1.add hi2) hi3,
    intervalIntegral.integral_add hi1 hi2] at hftc
  rw [show (fun r : ℝ ↦ ((m + 1 : ℕ) : ℝ) * r ^ 2 * Real.sin r ^ m) =
      fun r : ℝ ↦ ((m + 1 : ℕ) : ℝ) * (r ^ 2 * Real.sin r ^ m) from by ext r; ring,
    show (fun r : ℝ ↦ ((m + 2 : ℕ) : ℝ) * r ^ 2 * Real.sin r ^ (m + 2)) =
      fun r : ℝ ↦ ((m + 2 : ℕ) : ℝ) * (r ^ 2 * Real.sin r ^ (m + 2)) from by ext r; ring,
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_two_r_sin_pow_mul_cos] at hftc
  change -(2 / ((m + 2 : ℕ) : ℝ)) * sinPowInt (m + 2) +
      ((m + 1 : ℕ) : ℝ) * rSqSinPowInt m - ((m + 2 : ℕ) : ℝ) * rSqSinPowInt (m + 2) = 0 at hftc
  linarith

private lemma rSqSinPowInt_div_sinPowInt_recurrence (m : ℕ) :
    rSqSinPowInt (m + 2) / sinPowInt (m + 2) =
      rSqSinPowInt m / sinPowInt m - 2 / ((m + 2 : ℕ) : ℝ) ^ 2 := by
  have hJ1 : 0 < sinPowInt m := sinPowInt_pos m
  have hJ2 : 0 < sinPowInt (m + 2) := sinPowInt_pos (m + 2)
  have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
  have hrec := rSqSinPowInt_recurrence m
  have hJrec := sinPowInt_recurrence m
  have hmul :
      ((m + 2 : ℕ) : ℝ) * rSqSinPowInt (m + 2) * sinPowInt m -
          ((m + 2 : ℕ) : ℝ) * rSqSinPowInt m * sinPowInt (m + 2) =
        -(2 / ((m + 2 : ℕ) : ℝ)) * sinPowInt (m + 2) * sinPowInt m := by
    calc
      ((m + 2 : ℕ) : ℝ) * rSqSinPowInt (m + 2) * sinPowInt m -
          ((m + 2 : ℕ) : ℝ) * rSqSinPowInt m * sinPowInt (m + 2)
          = ((m + 2 : ℕ) : ℝ) * rSqSinPowInt (m + 2) * sinPowInt m -
              rSqSinPowInt m * (((m + 1 : ℕ) : ℝ) * sinPowInt m) := by
            rw [mul_assoc, ← hJrec]; ring
      _ = (((m + 2 : ℕ) : ℝ) * rSqSinPowInt (m + 2) - ((m + 1 : ℕ) : ℝ) * rSqSinPowInt m) *
            sinPowInt m := by ring
      _ = -(2 / ((m + 2 : ℕ) : ℝ)) * sinPowInt (m + 2) * sinPowInt m := by rw [hrec]
  field_simp [hJ1.ne', hJ2.ne', hm2]
  have hmul2 :
      ((m + 2 : ℕ) : ℝ) ^ 2 * rSqSinPowInt (m + 2) * sinPowInt m -
          ((m + 2 : ℕ) : ℝ) ^ 2 * rSqSinPowInt m * sinPowInt (m + 2) =
        -2 * sinPowInt (m + 2) * sinPowInt m := by
    have h1 := congrArg (fun x : ℝ ↦ ((m + 2 : ℕ) : ℝ) * x) hmul
    field_simp [hm2] at h1
    linarith [h1]
  linarith [hmul2]

private lemma rSqSinPowInt_zero_div : rSqSinPowInt 0 / sinPowInt 0 = Real.pi ^ 2 / 3 := by
  have hI0 : rSqSinPowInt 0 = Real.pi ^ 3 / 3 := by
    simp only [rSqSinPowInt, pow_zero, mul_one, integral_pow]
    ring
  have hJ0 : sinPowInt 0 = Real.pi := by
    simp only [sinPowInt, pow_zero, intervalIntegral.integral_const, smul_eq_mul, sub_zero,
      mul_one]
  rw [hI0, hJ0]
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hpi]

private lemma rSqSinPowInt_one_div : rSqSinPowInt 1 / sinPowInt 1 = (Real.pi ^ 2 - 4) / 2 := by
  have hI1 : rSqSinPowInt 1 = Real.pi ^ 2 - 4 := by
    let F : ℝ → ℝ := fun r ↦ -(r ^ 2 * Real.cos r) + 2 * r * Real.sin r + 2 * Real.cos r
    have hderiv : ∀ r ∈ Set.uIcc (0 : ℝ) Real.pi, HasDerivAt F (r ^ 2 * Real.sin r ^ 1) r := by
      intro r _
      have hp0 : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * r) r := by
        simpa using (hasDerivAt_pow 2 r)
      have h1 : HasDerivAt (fun t : ℝ ↦ -(t ^ 2 * Real.cos t))
          (-(2 * r * Real.cos r + r ^ 2 * (-Real.sin r))) r :=
        (hp0.mul (Real.hasDerivAt_cos r)).neg
      have h2 : HasDerivAt (fun t : ℝ ↦ 2 * t * Real.sin t)
          (2 * Real.sin r + 2 * r * Real.cos r) r := by
        have h2t : HasDerivAt (fun t : ℝ ↦ 2 * t) 2 r := by
          simpa using (hasDerivAt_id r).const_mul 2
        exact h2t.mul (Real.hasDerivAt_sin r)
      have h3 : HasDerivAt (fun t : ℝ ↦ 2 * Real.cos t) (2 * (-Real.sin r)) r :=
        (Real.hasDerivAt_cos r).const_mul 2
      convert (h1.add h2).add h3 using 1
      ring
    have hcont : Continuous (fun r : ℝ ↦ r ^ 2 * Real.sin r ^ 1) := by fun_prop
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (hcont.intervalIntegrable (0 : ℝ) Real.pi)
    change rSqSinPowInt 1 = F Real.pi - F 0 at hftc
    rw [hftc]
    simp only [F, Real.cos_pi, Real.sin_pi, Real.cos_zero, Real.sin_zero]
    ring
  have hJ1 : sinPowInt 1 = 2 := by
    simp only [sinPowInt, pow_one, integral_sin, Real.cos_zero, Real.cos_pi]
    ring
  rw [hI1, hJ1]

private lemma rSqSinPowInt_div_sinPowInt_even (k : ℕ) :
    rSqSinPowInt (2 * k) / sinPowInt (2 * k) =
      Real.pi ^ 2 / 3 - 2 * ∑ j ∈ Finset.range k, 1 / ((2 * (j + 1) : ℕ) : ℝ) ^ 2 := by
  induction k with
  | zero => simp [rSqSinPowInt_zero_div]
  | succ k ih =>
    rw [show 2 * (k + 1) = 2 * k + 2 by ring, rSqSinPowInt_div_sinPowInt_recurrence, ih,
      Finset.sum_range_succ]
    push_cast
    ring

private lemma rSqSinPowInt_div_sinPowInt_odd (k : ℕ) :
    rSqSinPowInt (2 * k + 1) / sinPowInt (2 * k + 1) =
      (Real.pi ^ 2 - 4 * ∑ j ∈ Finset.range (k + 1), 1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) / 2 := by
  induction k with
  | zero =>
    simp [rSqSinPowInt_one_div]
  | succ k ih =>
    rw [show 2 * (k + 1) + 1 = (2 * k + 1) + 2 by ring,
      rSqSinPowInt_div_sinPowInt_recurrence, ih]
    conv_rhs =>
      rw [show (k + 1) + 1 = (k + 1).succ from rfl, Finset.sum_range_succ]
    have hcast : ((2 * k + 1 + 2 : ℕ) : ℝ) = ((2 * (k + 1) + 1 : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 2 * k + 1 + 2 = 2 * (k + 1) + 1)
    rw [hcast]
    push_cast
    ring

end TrigIntegrals

/-! ### Section 3: Maximal Scalar Variance of Round Unit Spheres -/

section SphereMaximalVariance

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Geodesic polar ratio formula for the maximal scalar variance of the round unit sphere `S^d`
(`1 ≤ d`): `M(S^d) = (∫₀^π r² sin^(d-1) r dr) / (d * ∫₀^π sin^(d-1) r dr)`. -/
theorem maxScalarVariance_sphere_eq {d : ℕ} (hd : 1 ≤ d) [Fact (finrank ℝ E = d + 1)] :
    maxScalarVariance (𝓡 d) (sphere (0 : E) 1) =
      (∫ r in (0 : ℝ)..Real.pi, r ^ 2 * Real.sin r ^ (d - 1)) /
        ((d : ℝ) * ∫ r in (0 : ℝ)..Real.pi, Real.sin r ^ (d - 1)) := by
  let L0 : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (finrank ℝ E)) := (stdOrthonormalBasis ℝ E).repr
  let L1 : EuclideanSpace ℝ (Fin (finrank ℝ E)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ
      (finCongr (Fact.out (p := finrank ℝ E = d + 1)))
  let L : E ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) := L0.trans L1
  let Φ : RiemannianIsometry (𝓡 d) (𝓡 d) (sphere (0 : E) 1)
      (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := L.unitSphereRiemannianIsometry
  have hmp : MeasurePreserving Φ (riemannianVolume (𝓡 d) (sphere (0 : E) 1))
      (riemannianVolume (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) :=
    Φ.measurePreserving_riemannianVolume
  have htransfer :
      maxScalarVariance (𝓡 d) (sphere (0 : E) 1) =
        maxScalarVariance (𝓡 d) (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := by
    have : Nontrivial E :=
      Module.nontrivial_of_finrank_pos (by rw [Fact.out (p := finrank ℝ E = d + 1)]; omega)
    obtain ⟨p₀, hp₀⟩ := exists_norm_eq E zero_le_one
    let p : sphere (0 : E) 1 := ⟨p₀, mem_sphere_zero_iff_norm.mpr hp₀⟩
    have hneE : Nonempty (sphere (0 : E) 1) := ⟨p⟩
    have hneF : Nonempty (sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) := ⟨Φ p⟩
    rw [maxScalarVariance_eq_of_isPretransitive (I := 𝓡 d) p,
      maxScalarVariance_eq_of_isPretransitive (I := 𝓡 d) (Φ p),
      Φ.riemannianTotalVolume_eq]
    have hcomp := hmp.integral_comp
      (g := fun y : sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 ↦
        (Manifold.riemannianEDist (𝓡 d) (Φ p) y).toReal ^ 2)
      Φ.toDiffeomorph.toHomeomorph.measurableEmbedding
    have heq :
        (fun y : sphere (0 : E) 1 ↦
          (Manifold.riemannianEDist (𝓡 d) (Φ p) (Φ y)).toReal ^ 2) =
          fun y : sphere (0 : E) 1 ↦ (Manifold.riemannianEDist (𝓡 d) p y).toReal ^ 2 := by
      funext y
      rw [Φ.riemannianEDist_eq]
    rw [← hcomp]
    simp only [heq]
  rw [htransfer]
  let F := EuclideanSpace ℝ (Fin (d + 1))
  let p : sphere (0 : F) 1 := ⟨EuclideanSpace.single 0 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, norm_one]⟩
  have hne : Nonempty (sphere (0 : F) 1) := ⟨p⟩
  rw [maxScalarVariance_eq_of_isPretransitive (I := 𝓡 d) p, finrank_euclideanSpace_fin,
    riemannianTotalVolume_sphere_eq_roundSphereVolume]
  have hdist :
      (fun y : sphere (0 : F) 1 ↦ (Manifold.riemannianEDist (𝓡 d) p y).toReal ^ 2) =
        fun y : sphere (0 : F) 1 ↦ sphereDist y p ^ 2 := by
    funext y
    rw [Manifold.riemannianEDist_comm, sphereDist_def, real_inner_comm]
    have hr := riemannianEDist_sphere_eq_arccos hd y p
    have hnn : 0 ≤ Real.arccos ⟪(y : F), (p : F)⟫ := Real.arccos_nonneg _
    change (Manifold.riemannianEDist (𝓡 d) y p).toReal ^ 2 = (Real.arccos ⟪(p : F), (y : F)⟫) ^ 2
    rw [hr, ENNReal.toReal_ofReal hnn, real_inner_comm (p : F) (y : F)]
  rw [hdist, integral_comp_sphereDist_riemannianVolume hd p (fun r : ℝ ↦ r ^ 2), smul_eq_mul]
  have hvol_sphere :
      roundSphereVolume d =
        roundSphereVolume (d - 1) * ∫ r in Set.Ioo (0 : ℝ) Real.pi, Real.sin r ^ (d - 1) := by
    have h1 := integral_comp_sphereDist_riemannianVolume (E := F) hd p (fun _ : ℝ ↦ (1 : ℝ))
    simp only [smul_eq_mul, mul_one, integral_const, Measure.real, riemannianVolume_sphere_univ,
      ENNReal.toReal_ofReal (roundSphereVolume_pos d).le] at h1
    exact h1
  have hIoo_Ioc :
      ∀ f : ℝ → ℝ, (∫ r in Set.Ioo (0 : ℝ) Real.pi, f r) = ∫ r in (0 : ℝ)..Real.pi, f r := by
    intro f
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      MeasureTheory.integral_Ioc_eq_integral_Ioo]
  rw [hvol_sphere, hIoo_Ioc, hIoo_Ioc]
  have hVpos : roundSphereVolume (d - 1) ≠ 0 := (roundSphereVolume_pos (d - 1)).ne'
  simp only [smul_eq_mul]
  field_simp [hVpos]
  congr 1
  exact intervalIntegral.integral_congr fun r _ ↦ mul_comm (Real.sin r ^ (d - 1)) (r ^ 2)

/-- The maximal scalar variance of `S^d` (`1 ≤ d`) is strictly positive. -/
theorem maxScalarVariance_sphere_pos {d : ℕ} (hd : 1 ≤ d) [Fact (finrank ℝ E = d + 1)] :
    0 < maxScalarVariance (𝓡 d) (sphere (0 : E) 1) := by
  rw [maxScalarVariance_sphere_eq (E := E) hd]
  have hden : 0 < (d : ℝ) * ∫ r in (0 : ℝ)..Real.pi, Real.sin r ^ (d - 1) :=
    mul_pos (Nat.cast_pos.mpr hd) (integral_sin_pow_pos (d - 1))
  refine div_pos ?_ hden
  have hcont : ContinuousOn (fun r : ℝ ↦ r ^ 2 * Real.sin r ^ (d - 1)) (Set.Icc 0 Real.pi) :=
    (by fun_prop : Continuous _).continuousOn
  have hnonneg : ∀ r ∈ Set.Ioc (0 : ℝ) Real.pi, 0 ≤ r ^ 2 * Real.sin r ^ (d - 1) :=
    fun r hr ↦ mul_nonneg (sq_nonneg r)
      (pow_nonneg (Real.sin_nonneg_of_mem_Icc ⟨hr.1.le, hr.2⟩) _)
  have hpi2 : Real.pi / 2 ∈ Set.Icc (0 : ℝ) Real.pi :=
    ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hpos_val : 0 < (Real.pi / 2) ^ 2 * Real.sin (Real.pi / 2) ^ (d - 1) := by
    rw [Real.sin_pi_div_two, one_pow, mul_one]
    positivity
  exact intervalIntegral.integral_pos Real.pi_pos hcont hnonneg ⟨Real.pi / 2, hpi2, hpos_val⟩

/-- Maximal scalar variance of the unit circle `S¹`: `M(S¹) = π² / 3`. -/
theorem maxScalarVariance_sphere_one [Fact (finrank ℝ E = 2)] :
    maxScalarVariance (𝓡 1) (sphere (0 : E) 1) = Real.pi ^ 2 / 3 := by
  rw [maxScalarVariance_sphere_eq (E := E) (le_refl 1), Nat.sub_self, Nat.cast_one, one_mul]
  exact rSqSinPowInt_zero_div

/-- Maximal scalar variance of even-dimensional spheres `S^(2k+2)` (`k : ℕ`):
`M(S^(2k+2)) = (1 / (2 * (2k + 2))) * (π² - 4 * ∑ j ∈ range (k + 1), 1 / (2j + 1)²)`. -/
theorem maxScalarVariance_sphere_even (k : ℕ) [Fact (finrank ℝ E = 2 * k + 3)] :
    maxScalarVariance (𝓡 (2 * k + 2)) (sphere (0 : E) 1) =
      (Real.pi ^ 2 - 4 * ∑ j ∈ Finset.range (k + 1), 1 / ((2 * j + 1 : ℕ) : ℝ) ^ 2) /
        (2 * ((2 * k + 2 : ℕ) : ℝ)) := by
  rw [maxScalarVariance_sphere_eq (E := E) (by omega),
    show (2 * k + 2 - 1 : ℕ) = 2 * k + 1 by omega]
  rw [show (∫ r in (0 : ℝ)..Real.pi, r ^ 2 * Real.sin r ^ (2 * k + 1)) /
      (((2 * k + 2 : ℕ) : ℝ) * ∫ r in (0 : ℝ)..Real.pi, Real.sin r ^ (2 * k + 1)) =
      (rSqSinPowInt (2 * k + 1) / sinPowInt (2 * k + 1)) / ((2 * k + 2 : ℕ) : ℝ) by
    dsimp [rSqSinPowInt, sinPowInt]; ring]
  rw [rSqSinPowInt_div_sinPowInt_odd k]
  ring

/-- Maximal scalar variance of the 2-sphere `S²`: `M(S²) = (π² - 4) / 4`. -/
theorem maxScalarVariance_sphere_two [Fact (finrank ℝ E = 3)] :
    maxScalarVariance (𝓡 2) (sphere (0 : E) 1) = (Real.pi ^ 2 - 4) / 4 := by
  have h := maxScalarVariance_sphere_even (E := E) 0
  norm_num at h
  exact h

/-- Maximal scalar variance of odd-dimensional spheres `S^(2k+3)` (`k : ℕ`):
`M(S^(2k+3)) = (1 / (2k + 3)) * (π² / 3 - 2 * ∑ j ∈ range (k + 1), 1 / (2(j + 1))²)`. -/
theorem maxScalarVariance_sphere_odd (k : ℕ) [Fact (finrank ℝ E = 2 * k + 4)] :
    maxScalarVariance (𝓡 (2 * k + 3)) (sphere (0 : E) 1) =
      (Real.pi ^ 2 / 3 - 2 * ∑ j ∈ Finset.range (k + 1), 1 / ((2 * (j + 1) : ℕ) : ℝ) ^ 2) /
        ((2 * k + 3 : ℕ) : ℝ) := by
  rw [maxScalarVariance_sphere_eq (E := E) (by omega),
    show (2 * k + 3 - 1 : ℕ) = 2 * (k + 1) by omega]
  rw [show (∫ r in (0 : ℝ)..Real.pi, r ^ 2 * Real.sin r ^ (2 * (k + 1))) /
      (((2 * k + 3 : ℕ) : ℝ) * ∫ r in (0 : ℝ)..Real.pi, Real.sin r ^ (2 * (k + 1))) =
      (rSqSinPowInt (2 * (k + 1)) / sinPowInt (2 * (k + 1))) / ((2 * k + 3 : ℕ) : ℝ) by
    dsimp [rSqSinPowInt, sinPowInt]; ring]
  rw [rSqSinPowInt_div_sinPowInt_even (k + 1)]

/-- Maximal scalar variance of the 3-sphere `S³`: `M(S³) = (π² / 3 - 1 / 2) / 3`. -/
theorem maxScalarVariance_sphere_three [Fact (finrank ℝ E = 4)] :
    maxScalarVariance (𝓡 3) (sphere (0 : E) 1) = (Real.pi ^ 2 / 3 - 1 / 2) / 3 := by
  have h := maxScalarVariance_sphere_odd (E := E) 0
  norm_num at h
  exact h

end SphereMaximalVariance

end Manifold
