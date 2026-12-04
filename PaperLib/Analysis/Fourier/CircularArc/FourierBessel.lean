/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Fourier.CircularArc.Measure
public import PaperLib.Analysis.SpecialFunctions.Bessel

import PaperLib.Analysis.Fourier.CircularArc.Oscillatory
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# Circular Fourier Modes, Arc Gram Matrices, and Planar Jacobi--Anger Expansions

This module develops circular harmonic analysis and plane-wave Fourier--Bessel expansions on open
circular arcs `PaperLib.EuclideanSpace.circleArc α β` and the unit circle `Metric.sphere 0 1` in
`EuclideanSpace ℝ (Fin 2)` equipped with one-dimensional Euclidean Hausdorff measure `μHE[1]`:

* `PaperLib.EuclideanSpace.circleFourierMode`: normalized integer-order circular Fourier modes
  `ψ_m(x) = (2π)^(-1/2) (planarToComplex x)^m` on `EuclideanSpace ℝ (Fin 2)`, smooth on
  `{x | x ≠ 0}`, of constant modulus `(2π)^(-1/2)` on `Metric.sphere 0 1`, and evaluating to
  `(2π)^(-1/2) exp (i m θ)` along `PaperLib.EuclideanSpace.circleVec θ`.
* `PaperLib.MeasureTheory.arcGramCoeff`,
  `PaperLib.MeasureTheory.setIntegral_circleArc_circleFourierMode_mul_conj`,
  `PaperLib.MeasureTheory.setIntegral_biUnion_circleArc_circleFourierMode_mul_conj`, and
  `PaperLib.MeasureTheory.setIntegral_unitCircle_circleFourierMode_mul_conj`: Dirichlet--sinc
  Toeplitz Gram entries for circular Fourier modes over a single arc `circleArc α β`
  (`0 ≤ α ≤ π`), finite pairwise-disjoint unions of arcs, and full-circle
  `L²(Metric.sphere 0 1, μHE[1])` orthonormality.
* `PaperLib.MeasureTheory.summable_abs_besselJ_int`,
  `PaperLib.MeasureTheory.hasSum_planarJacobiAnger`, and
  `PaperLib.MeasureTheory.hasSum_planarJacobiAnger_cos`: absolute summability of integer-order
  Bessel functions `∑_{n ∈ ℤ} |J_n(x)| < ∞`, bilateral planar Jacobi--Anger expansion of
  `exp (i k ⟪z, circleVec θ⟫_ℝ)`, and real cosine pairing form.
* `PaperLib.MeasureTheory.setIntegral_unitCircle_exp_I_mul_inner`,
  `PaperLib.MeasureTheory.setIntegral_unitCircle_exp_neg_I_mul_inner_mul_exp_I_mul_inner`,
  `PaperLib.MeasureTheory.setIntegral_unitCircle_exp_neg_I_mul_inner_mul_conj_circleFourierMode`,
  and `PaperLib.MeasureTheory.hasSum_setIntegral_circleArc_circleFourierMode_mul_exp_I_mul_inner`:
  full-circle and circular-arc plane-wave Fourier--Bessel pairing identities.
* `PaperLib.MeasureTheory.norm_setIntegral_circleArc_exp_I_mul_inner_le`: uniform
  $O((k \|w\|)^{-1/2})$ stationary-phase decay for plane-wave integrals over circular arcs
  `circleArc α β` (`0 ≤ α ≤ π`).
* Intended-domain witnesses `PaperLib.MeasureTheory.setIntegral_unitCircle_exp_I_mul_inner_zero`
  and `PaperLib.MeasureTheory.setIntegral_semicircle_circleFourierMode_zero_one`
  (non-orthogonality on the open semicircle `circleArc (π / 2) 0`, where the `0`–`1` Gram entry
  is `π⁻¹ ≠ 0`).

## Main declarations

* `PaperLib.EuclideanSpace.circleFourierMode`, `PaperLib.EuclideanSpace.circleFourierMode_def`,
  `PaperLib.EuclideanSpace.circleFourierMode_circleVec`,
  `PaperLib.EuclideanSpace.norm_circleFourierMode_of_mem_sphere`,
  `PaperLib.EuclideanSpace.continuousOn_circleFourierMode_ne_zero`,
  `PaperLib.EuclideanSpace.continuousOn_circleFourierMode_sphere`,
  `PaperLib.EuclideanSpace.continuousOn_circleFourierMode_circleArc`
* `PaperLib.MeasureTheory.arcGramCoeff`, `PaperLib.MeasureTheory.arcGramCoeff_def`,
  `PaperLib.MeasureTheory.arcGramCoeff_zero`, `PaperLib.MeasureTheory.arcGramCoeff_of_ne`,
  `PaperLib.MeasureTheory.arcGramCoeff_neg`, `PaperLib.MeasureTheory.abs_arcGramCoeff_le`,
  `PaperLib.MeasureTheory.integral_circleArc_exp_I_mul_sub`
* `PaperLib.MeasureTheory.setIntegral_circleArc_circleFourierMode_mul_conj`,
  `PaperLib.MeasureTheory.setIntegral_circleArc_circleFourierMode_mul_conj_eq_arcGramCoeff`,
  `PaperLib.MeasureTheory.setIntegral_biUnion_circleArc_circleFourierMode_mul_conj`,
  `PaperLib.MeasureTheory.setIntegral_unitCircle_circleFourierMode_mul_conj`
* `PaperLib.MeasureTheory.summable_abs_besselJ_int`,
  `PaperLib.MeasureTheory.hasSum_planarJacobiAnger`,
  `PaperLib.MeasureTheory.hasSum_planarJacobiAnger_cos`
* `PaperLib.MeasureTheory.setIntegral_unitCircle_exp_I_mul_inner`,
  `PaperLib.MeasureTheory.setIntegral_unitCircle_exp_neg_I_mul_inner_mul_exp_I_mul_inner`,
  `PaperLib.MeasureTheory.setIntegral_unitCircle_exp_neg_I_mul_inner_mul_conj_circleFourierMode`,
  `PaperLib.MeasureTheory.hasSum_setIntegral_circleArc_circleFourierMode_mul_exp_I_mul_inner`
* `PaperLib.MeasureTheory.norm_setIntegral_circleArc_exp_I_mul_inner_le`
* `PaperLib.MeasureTheory.setIntegral_unitCircle_exp_I_mul_inner_zero`,
  `PaperLib.MeasureTheory.setIntegral_semicircle_circleFourierMode_zero_one`
-/

public section

open Filter Function MeasureTheory Metric Set PaperLib
open scoped InnerProductSpace Nat Real Topology

namespace PaperLib.EuclideanSpace

/-! ### 1. Normalized Circular Fourier Modes -/

/-- The `m`-th normalized circular Fourier mode `ψ_m(x) = (2π)^(-1/2) (planarToComplex x)^m` on
`EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def circleFourierMode (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (planarToComplex x) ^ m

/-- Definitional unfolding of `PaperLib.EuclideanSpace.circleFourierMode`. -/
lemma circleFourierMode_def (m : ℤ) (x : EuclideanSpace ℝ (Fin 2)) :
    circleFourierMode m x = ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (planarToComplex x) ^ m := by
  rfl

/-- Evaluation of `circleFourierMode m` along the angular parametrization `circleVec θ`. -/
@[simp, grind =]
theorem circleFourierMode_circleVec (m : ℤ) (θ : ℝ) :
    circleFourierMode m (circleVec θ) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (m : ℂ) * θ) := by
  rw [circleFourierMode_def, planarToComplex_circleVec, ← Complex.exp_int_mul]
  congr 2
  ring

/-- Every circular Fourier mode has constant modulus `(√(2π))⁻¹` on the unit circle
`Metric.sphere 0 1`. -/
theorem norm_circleFourierMode_of_mem_sphere {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) (m : ℤ) :
    ‖circleFourierMode m x‖ = (Real.sqrt (2 * Real.pi))⁻¹ := by
  have hnorm : ‖planarToComplex x‖ = 1 := by
    rw [planarToComplex.norm_map]
    exact mem_sphere_zero_iff_norm.mp hx
  rw [circleFourierMode_def, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), norm_zpow, hnorm, one_zpow, mul_one]

/-- Each circular Fourier mode `circleFourierMode m` is continuous on `ℝ² \ {0}`. -/
theorem continuousOn_circleFourierMode_ne_zero (m : ℤ) :
    ContinuousOn (circleFourierMode m) {x : EuclideanSpace ℝ (Fin 2) | x ≠ 0} := by
  have hfun : circleFourierMode m =
      fun x ↦ ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (planarToComplex x) ^ m :=
    funext (circleFourierMode_def m)
  rw [hfun]
  refine continuousOn_const.mul ?_
  intro x hx
  have hpx : planarToComplex x ≠ 0 := by
    intro h0
    exact hx (planarToComplex.injective (h0.trans planarToComplex.map_zero.symm))
  exact (ContinuousAt.zpow₀ planarToComplex.continuous.continuousAt
    m (Or.inl hpx)).continuousWithinAt

/-- Each circular Fourier mode `circleFourierMode m` is continuous on the unit circle
`Metric.sphere 0 1`. -/
theorem continuousOn_circleFourierMode_sphere (m : ℤ) :
    ContinuousOn (circleFourierMode m) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1) := by
  refine (continuousOn_circleFourierMode_ne_zero m).mono fun x hx h0 ↦ ?_
  have h1 := mem_sphere_zero_iff_norm.mp hx
  simp [h0] at h1

/-- Each circular Fourier mode `circleFourierMode m` is continuous on every circular arc
`circleArc α β`. -/
theorem continuousOn_circleFourierMode_circleArc (m : ℤ) (α β : ℝ) :
    ContinuousOn (circleFourierMode m) (circleArc α β) :=
  (continuousOn_circleFourierMode_sphere m).mono (circleArc_subset_sphere α β)

end PaperLib.EuclideanSpace

namespace PaperLib.MeasureTheory

open PaperLib.EuclideanSpace

/-! ### 2. Arc Gram Coefficients, Circular-Arc Gram Matrices, and Unit-Circle Orthonormality -/

/-- The Dirichlet--sinc arc Gram coefficient `arcGramCoeff α d`, equal to `α` when `d = 0` and
`sin (α d) / d` when `d ≠ 0`. -/
noncomputable def arcGramCoeff (α : ℝ) (d : ℤ) : ℝ :=
  if d = 0 then α else Real.sin (α * (d : ℝ)) / (d : ℝ)

/-- Definitional unfolding of `PaperLib.MeasureTheory.arcGramCoeff`. -/
lemma arcGramCoeff_def (α : ℝ) (d : ℤ) :
    arcGramCoeff α d = if d = 0 then α else Real.sin (α * (d : ℝ)) / (d : ℝ) := by
  rfl

/-- At mode difference `d = 0`, `arcGramCoeff α 0 = α`. -/
@[simp, grind =]
theorem arcGramCoeff_zero (α : ℝ) : arcGramCoeff α 0 = α := by
  simp [arcGramCoeff_def]

/-- For nonzero mode difference `d ≠ 0`, `arcGramCoeff α d = sin (α * d) / d`. -/
theorem arcGramCoeff_of_ne (α : ℝ) {d : ℤ} (hd : d ≠ 0) :
    arcGramCoeff α d = Real.sin (α * (d : ℝ)) / (d : ℝ) := by
  simp [arcGramCoeff_def, hd]

/-- Symmetry `arcGramCoeff α (-d) = arcGramCoeff α d` under negation of the mode difference. -/
theorem arcGramCoeff_neg (α : ℝ) (d : ℤ) : arcGramCoeff α (-d) = arcGramCoeff α d := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  · rw [arcGramCoeff_of_ne α (neg_ne_zero.mpr hd), arcGramCoeff_of_ne α hd]
    push_cast
    rw [mul_neg, Real.sin_neg, neg_div_neg_eq]

/-- Uniform bound `|arcGramCoeff α d| ≤ α` for `0 ≤ α` and all `d : ℤ`. -/
theorem abs_arcGramCoeff_le {α : ℝ} (hα : 0 ≤ α) (d : ℤ) : |arcGramCoeff α d| ≤ α := by
  rcases eq_or_ne d 0 with rfl | hd
  · rw [arcGramCoeff_zero, abs_of_nonneg hα]
  · rw [arcGramCoeff_of_ne α hd, abs_div]
    have hd_pos : 0 < |(d : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hd)
    calc |Real.sin (α * (d : ℝ))| / |(d : ℝ)|
        ≤ |α * (d : ℝ)| / |(d : ℝ)| := div_le_div_of_nonneg_right Real.abs_sin_le_abs hd_pos.le
      _ = α := by
          rw [abs_mul, abs_of_nonneg hα, mul_div_cancel_right₀ _ hd_pos.ne']

/-- Exact Fourier character integral over a symmetric arc interval `(-α + β)..(α + β)`:
`∫ θ in (-α + β)..(α + β), exp (I * d * θ) = 2 * exp (I * d * β) * arcGramCoeff α d`. -/
theorem integral_circleArc_exp_I_mul_sub (α β : ℝ) (d : ℤ) :
    ∫ θ in (-α + β)..(α + β), Complex.exp (Complex.I * (d : ℂ) * θ) =
      2 * Complex.exp (Complex.I * (d : ℂ) * β) * (arcGramCoeff α d : ℂ) := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp [sub_neg_eq_add, two_mul, Complex.real_smul]
  · have hc : Complex.I * (d : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr hd)
    have hint := integral_exp_mul_complex (a := -α + β) (b := α + β) hc
    rw [hint, arcGramCoeff_of_ne α hd]
    have hexp1 : Complex.exp (Complex.I * (d : ℂ) * ((α + β : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (d : ℂ) * (β : ℂ)) *
          Complex.exp (((α * (d : ℝ) : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp2 : Complex.exp (Complex.I * (d : ℂ) * ((-α + β : ℝ) : ℂ)) =
        Complex.exp (Complex.I * (d : ℂ) * (β : ℂ)) *
          Complex.exp (-(((α * (d : ℝ) : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hsin : Complex.exp (((α * (d : ℝ) : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((α * (d : ℝ) : ℝ) : ℂ) * Complex.I)) =
        2 * Complex.I * (Real.sin (α * (d : ℝ)) : ℂ) := by
      rw [Complex.ofReal_sin, Complex.sin]
      field_simp [Complex.I_ne_zero]
      rw [Complex.I_sq]
      ring
    rw [hexp1, hexp2, ← mul_sub, hsin]
    push_cast
    have hdC : (d : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hd
    field_simp [Complex.I_ne_zero, hdC]

private lemma circleFourierMode_mul_conj_circleVec (m n : ℤ) (θ : ℝ) :
    circleFourierMode m (circleVec θ) * starRingEnd ℂ (circleFourierMode n (circleVec θ)) =
      ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * θ) := by
  rw [circleFourierMode_circleVec, circleFourierMode_circleVec, map_mul, map_inv₀,
    Complex.conj_ofReal, ← Complex.exp_conj, map_mul, map_mul, Complex.conj_I,
    map_intCast, Complex.conj_ofReal]
  have hsqrt : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  have hexp : Complex.exp (Complex.I * (m : ℂ) * θ) *
      Complex.exp (-Complex.I * (n : ℂ) * θ) =
      Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * θ) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  calc (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * (m : ℂ) * θ)) *
        (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * Complex.exp (-Complex.I * (n : ℂ) * θ))
      = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹) *
          (Complex.exp (Complex.I * (m : ℂ) * θ) * Complex.exp (-Complex.I * (n : ℂ) * θ)) := by
          ring
    _ = ((2 * Real.pi : ℝ) : ℂ)⁻¹ * Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * θ) := by
          rw [hsqrt, hexp]

/-- Circular-arc Gram matrix entry in terms of `arcGramCoeff`: for `0 ≤ α ≤ π`, `β ∈ ℝ`, and
`m, n : ℤ`, the `L²(circleArc α β, μHE[1])` pairing of `circleFourierMode m` and
`circleFourierMode n` equals `(arcGramCoeff α (m - n) / π : ℂ) * exp (I * (m - n) * β)`. -/
theorem setIntegral_circleArc_circleFourierMode_mul_conj_eq_arcGramCoeff {α : ℝ} (hα0 : 0 ≤ α)
    (hαπ : α ≤ Real.pi) (β : ℝ) (m n : ℤ) :
    ∫ x in EuclideanSpace.circleArc α β,
      EuclideanSpace.circleFourierMode m x *
        starRingEnd ℂ (EuclideanSpace.circleFourierMode n x) ∂μHE[1] =
      ((arcGramCoeff α (m - n) / Real.pi : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * β) := by
  rw [setIntegral_circleArc hα0 hαπ β]
  simp_rw [circleFourierMode_mul_conj_circleVec, intervalIntegral.integral_const_mul,
    integral_circleArc_exp_I_mul_sub α β (m - n)]
  push_cast
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp [hpi]

/-- **Circular-arc Gram matrix**: for `0 ≤ α ≤ π`, `β ∈ ℝ`, and `m, n : ℤ`, the
`L²(circleArc α β, μHE[1])` inner product of `circleFourierMode m` and `circleFourierMode n` is
`α / π` for `m = n` and `(sin ((m - n) * α) / ((m - n) * π)) * exp (I * (m - n) * β)` for
`m ≠ n`. -/
theorem setIntegral_circleArc_circleFourierMode_mul_conj {α : ℝ} (hα0 : 0 ≤ α)
    (hαπ : α ≤ Real.pi) (β : ℝ) (m n : ℤ) :
    ∫ x in EuclideanSpace.circleArc α β,
      EuclideanSpace.circleFourierMode m x *
        starRingEnd ℂ (EuclideanSpace.circleFourierMode n x) ∂μHE[1] =
      if m = n then ((α / Real.pi : ℝ) : ℂ)
      else ((Real.sin (((m - n : ℤ) : ℝ) * α) /
        (((m - n : ℤ) : ℝ) * Real.pi) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * β) := by
  rw [setIntegral_circleArc_circleFourierMode_mul_conj_eq_arcGramCoeff hα0 hαπ β m n]
  by_cases hmn : m = n
  · subst hmn
    simp
  · have hne : m - n ≠ 0 := sub_ne_zero.mpr hmn
    rw [ite_eq_right hmn, arcGramCoeff_of_ne α hne]
    simp [mul_comm α, div_div]

/-- Multi-arc Gram matrix over a finite pairwise-disjoint family of open circular arcs
`circleArc (α i) (β i)` (`i ∈ s`, `0 ≤ α i ≤ π`). -/
theorem setIntegral_biUnion_circleArc_circleFourierMode_mul_conj {ι : Type*} (s : Finset ι)
    (α β : ι → ℝ) (hα0 : ∀ i ∈ s, 0 ≤ α i) (hαπ : ∀ i ∈ s, α i ≤ Real.pi)
    (hdisj : (s : Set ι).PairwiseDisjoint fun i ↦ EuclideanSpace.circleArc (α i) (β i))
    (m n : ℤ) :
    ∫ x in ⋃ i ∈ s, EuclideanSpace.circleArc (α i) (β i),
      EuclideanSpace.circleFourierMode m x *
        starRingEnd ℂ (EuclideanSpace.circleFourierMode n x) ∂μHE[1] =
      ∑ i ∈ s, if m = n then ((α i / Real.pi : ℝ) : ℂ)
      else ((Real.sin (((m - n : ℤ) : ℝ) * α i) /
        (((m - n : ℤ) : ℝ) * Real.pi) : ℝ) : ℂ) *
          Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * β i) := by
  have hf : ∀ i ∈ s, IntegrableOn
      (fun x ↦ EuclideanSpace.circleFourierMode m x *
        starRingEnd ℂ (EuclideanSpace.circleFourierMode n x))
      (EuclideanSpace.circleArc (α i) (β i)) μHE[1] := by
    intro i hi
    rw [integrableOn_circleArc_iff (hα0 i hi) (hαπ i hi) (β i)]
    simp_rw [circleFourierMode_mul_conj_circleVec]
    exact (by fun_prop : Continuous fun θ : ℝ ↦ ((2 * Real.pi : ℝ) : ℂ)⁻¹ *
      Complex.exp (Complex.I * ((m - n : ℤ) : ℂ) * θ)).intervalIntegrable _ _
  rw [setIntegral_biUnion_circleArc s α β hα0 hαπ hdisj hf]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [← setIntegral_circleArc (hα0 i hi) (hαπ i hi) (β i)
      (fun x ↦ EuclideanSpace.circleFourierMode m x *
        starRingEnd ℂ (EuclideanSpace.circleFourierMode n x)),
    setIntegral_circleArc_circleFourierMode_mul_conj (hα0 i hi) (hαπ i hi) (β i) m n]

/-- **Full-circle orthonormality**: the circular Fourier modes `(circleFourierMode m)_{m ∈ ℤ}` are
orthonormal in `L²(Metric.sphere 0 1, μHE[1])`. -/
theorem setIntegral_unitCircle_circleFourierMode_mul_conj (m n : ℤ) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      EuclideanSpace.circleFourierMode m x *
        starRingEnd ℂ (EuclideanSpace.circleFourierMode n x) ∂μHE[1] =
      if m = n then 1 else 0 := by
  rw [setIntegral_unitCircle]
  simp_rw [circleFourierMode_mul_conj_circleVec, intervalIntegral.integral_const_mul]
  have hI := integral_circleArc_exp_I_mul_sub Real.pi 0 (m - n)
  rw [add_zero, add_zero] at hI
  rw [hI]
  by_cases hmn : m = n
  · subst hmn
    simp only [sub_self, arcGramCoeff_zero, Int.cast_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one, ite_eq_left]
    push_cast
    field_simp [Real.pi_ne_zero]
  · have hne : m - n ≠ 0 := sub_ne_zero.mpr hmn
    rw [ite_eq_right hmn, arcGramCoeff_of_ne Real.pi hne, mul_comm Real.pi, Real.sin_int_mul_pi,
      zero_div]
    simp

/-! ### 3. Planar Jacobi--Anger Expansions and Plane-Wave Fourier--Bessel Integrals -/

/-- Absolute summability of integer-order Bessel functions `∑_{n ∈ ℤ} |J_n(x)| < ∞` for every
`x : ℝ`. -/
theorem summable_abs_besselJ_int (x : ℝ) : Summable fun n : ℤ ↦ |Real.besselJ n x| := by
  have hneg : ∀ n : ℤ, |Real.besselJ n x| = |Real.besselJ n (|x|)| := fun n ↦ by
    rcases le_or_gt 0 x with hx | hx
    · rw [abs_of_nonneg hx]
    · rw [abs_of_neg hx, Real.besselJ_int_neg, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow,
        one_mul]
  simp_rw [hneg]
  have hnat : Summable fun m : ℕ ↦ |Real.besselJ (m : ℤ) (|x|)| := by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [abs_zero]
      refine summable_of_ne_finset_zero (s := {0}) fun m hm ↦ ?_
      have hm0 : m ≠ 0 := Finset.mem_singleton.not.mp hm
      have h0 : (Real.besselJ ((m : ℤ) : ℝ) 0 : ℂ) = 0 := by
        rw [Real.ofReal_besselJ_intCast, Complex.ofReal_zero, Complex.besselJ_zero, ite_eq_right]
        exact_mod_cast hm0
      rw [Complex.ofReal_eq_zero.mp h0, abs_zero]
    · refine Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _) (fun m ↦ ?_)
        (Real.summable_pow_div_factorial (|x| / 2))
      have hm_nn : (-1 / 2 : ℝ) < m := by linarith [Nat.cast_nonneg (α := ℝ) m]
      have hle := Real.abs_besselJ_le_div_Gamma (ν := (m : ℝ)) (x := |x|)
        hm_nn (abs_pos.mpr hx)
      rw [Real.Gamma_nat_eq_factorial, Real.rpow_natCast] at hle
      simpa using hle
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun m ↦ ?_⟩
  rw [Real.besselJ_neg_int, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    Int.cast_natCast]

/-- **Bilateral planar Jacobi--Anger expansion**: for `k : ℝ`, `z : EuclideanSpace ℝ (Fin 2)`, and
`θ : ℝ`, `∑_{n ∈ ℤ} I^n J_n(k ‖z‖) exp (I n θ_z) exp (-I n θ) = exp (I k ⟪z, circleVec θ⟫_ℝ)`. -/
theorem hasSum_planarJacobiAnger (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    HasSum
      (fun n : ℤ ↦ Complex.I ^ n * ((Real.besselJ n (k * ‖z‖) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (n : ℂ) * EuclideanSpace.planarAngle z) *
        Complex.exp (-Complex.I * (n : ℂ) * θ))
      (Complex.exp (Complex.I * ((k * ⟪z, EuclideanSpace.circleVec θ⟫_ℝ : ℝ) : ℂ))) := by
  have h := Complex.hasSum_jacobiAnger ((k * ‖z‖ : ℝ) : ℂ)
    (Real.pi / 2 + EuclideanSpace.planarAngle z - θ)
  have hrhs : Complex.exp (Complex.I * ((k * ‖z‖ : ℝ) : ℂ) *
      (Real.sin (Real.pi / 2 + EuclideanSpace.planarAngle z - θ) : ℂ)) =
      Complex.exp (Complex.I * ((k * ⟪z, EuclideanSpace.circleVec θ⟫_ℝ : ℝ) : ℂ)) := by
    congr 1
    rw [show Real.pi / 2 + EuclideanSpace.planarAngle z - θ =
        (EuclideanSpace.planarAngle z - θ) + Real.pi / 2 by ring,
      Real.sin_add_pi_div_two, inner_circleVec_right]
    push_cast
    ring
  rw [hrhs] at h
  refine h.congr_fun fun n ↦ ?_
  have hI : Complex.exp (Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I ^ n := by
    rw [show Complex.I * (n : ℂ) * ((Real.pi / 2 : ℝ) : ℂ) =
        (n : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) by ring,
      Complex.exp_int_mul]
    push_cast
    rw [Complex.exp_pi_div_two_mul_I]
  have hexp : Complex.exp (Complex.I * (n : ℂ) *
      ((Real.pi / 2 + EuclideanSpace.planarAngle z - θ : ℝ) : ℂ)) =
      Complex.I ^ n * Complex.exp (Complex.I * (n : ℂ) * EuclideanSpace.planarAngle z) *
        Complex.exp (-Complex.I * (n : ℂ) * θ) := by
    rw [← hI, ← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp, Real.ofReal_besselJ_intCast]
  ring

/-- **Cosine planar Jacobi--Anger expansion**: grouping opposite indices `n` and `-n` in
`hasSum_planarJacobiAnger` yields
`J_0(k ‖z‖) + 2 ∑_{n ≥ 1} I^n J_n(k ‖z‖) cos (n (θ_z - θ)) = exp (I k ⟪z, circleVec θ⟫_ℝ)`. -/
theorem hasSum_planarJacobiAnger_cos (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) (θ : ℝ) :
    HasSum
      (fun n : ℕ ↦ if n = 0 then ((Real.besselJ 0 (k * ‖z‖) : ℝ) : ℂ)
        else 2 * Complex.I ^ n * ((Real.besselJ n (k * ‖z‖) : ℝ) : ℂ) *
          ((Real.cos ((n : ℝ) * (EuclideanSpace.planarAngle z - θ)) : ℝ) : ℂ))
      (Complex.exp (Complex.I * ((k * ⟪z, EuclideanSpace.circleVec θ⟫_ℝ : ℝ) : ℂ))) := by
  let f : ℤ → ℂ := fun n ↦
    Complex.I ^ n * ((Real.besselJ n (k * ‖z‖) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (n : ℂ) * EuclideanSpace.planarAngle z) *
      Complex.exp (-Complex.I * (n : ℂ) * θ)
  have hf : HasSum f
      (Complex.exp (Complex.I * ((k * ⟪z, EuclideanSpace.circleVec θ⟫_ℝ : ℝ) : ℂ))) :=
    hasSum_planarJacobiAnger k z θ
  have hsub := hf.nat_add_neg.sub (hasSum_ite_eq (0 : ℕ) (f 0))
  rw [add_sub_cancel_right] at hsub
  refine hsub.congr_fun fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn
  · simp [f]
  · rw [ite_eq_right hn, ite_eq_right hn, sub_zero]
    dsimp only [f]
    have hI_neg : Complex.I ^ (-(n : ℤ)) = (-Complex.I) ^ n := by
      rw [zpow_neg, zpow_natCast, ← inv_pow, Complex.inv_I]
    have hJ_neg : ((Real.besselJ ((-(n : ℤ) : ℤ) : ℝ) (k * ‖z‖) : ℝ) : ℂ) =
        (-1 : ℂ) ^ n * ((Real.besselJ (n : ℝ) (k * ‖z‖) : ℝ) : ℂ) := by
      rw [Real.besselJ_neg_int]
      push_cast
      rfl
    have hsign : (-Complex.I) ^ n * (-1 : ℂ) ^ n = Complex.I ^ n := by
      rw [← mul_pow]
      congr 1
      ring
    have hexp_pos : Complex.exp (Complex.I * ((n : ℤ) : ℂ) * EuclideanSpace.planarAngle z) *
        Complex.exp (-Complex.I * ((n : ℤ) : ℂ) * θ) =
        Complex.exp (((n : ℝ) * (EuclideanSpace.planarAngle z - θ) : ℝ) * Complex.I) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hexp_neg : Complex.exp (Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * EuclideanSpace.planarAngle z) *
        Complex.exp (-Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * θ) =
        Complex.exp (-(((n : ℝ) * (EuclideanSpace.planarAngle z - θ) : ℝ) * Complex.I)) := by
      rw [← Complex.exp_add]
      congr 1
      push_cast
      ring
    have hcos : Complex.exp (((n : ℝ) * (EuclideanSpace.planarAngle z - θ) : ℝ) * Complex.I) +
        Complex.exp (-(((n : ℝ) * (EuclideanSpace.planarAngle z - θ) : ℝ) * Complex.I)) =
        2 * ((Real.cos ((n : ℝ) * (EuclideanSpace.planarAngle z - θ)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos, neg_mul]
      ring
    symm
    calc Complex.I ^ (n : ℤ) * ((Real.besselJ ((n : ℤ) : ℝ) (k * ‖z‖) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((n : ℤ) : ℂ) * EuclideanSpace.planarAngle z) *
            Complex.exp (-Complex.I * ((n : ℤ) : ℂ) * θ) +
          Complex.I ^ (-(n : ℤ)) * ((Real.besselJ ((-(n : ℤ) : ℤ) : ℝ) (k * ‖z‖) : ℝ) : ℂ) *
            Complex.exp (Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * EuclideanSpace.planarAngle z) *
            Complex.exp (-Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * θ)
        = Complex.I ^ n * ((Real.besselJ (n : ℝ) (k * ‖z‖) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((n : ℤ) : ℂ) * EuclideanSpace.planarAngle z) *
              Complex.exp (-Complex.I * ((n : ℤ) : ℂ) * θ)) +
          ((-Complex.I) ^ n * (-1 : ℂ) ^ n) * ((Real.besselJ (n : ℝ) (k * ‖z‖) : ℝ) : ℂ) *
            (Complex.exp (Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * EuclideanSpace.planarAngle z) *
              Complex.exp (-Complex.I * ((-(n : ℤ) : ℤ) : ℂ) * θ)) := by
          rw [hI_neg, hJ_neg, zpow_natCast, Int.cast_natCast]
          ring
      _ = Complex.I ^ n * ((Real.besselJ (n : ℝ) (k * ‖z‖) : ℝ) : ℂ) *
            (Complex.exp (((n : ℝ) * (EuclideanSpace.planarAngle z - θ) : ℝ) * Complex.I) +
              Complex.exp (-(((n : ℝ) * (EuclideanSpace.planarAngle z - θ) : ℝ) * Complex.I))) := by
          rw [hsign, hexp_pos, hexp_neg]
          ring
      _ = 2 * Complex.I ^ n * ((Real.besselJ (n : ℝ) (k * ‖z‖) : ℝ) : ℂ) *
            ((Real.cos ((n : ℝ) * (EuclideanSpace.planarAngle z - θ)) : ℝ) : ℂ) := by
          rw [hcos]
          ring

/-- **Full-circle plane-wave integral**:
`∫ x in Metric.sphere 0 1, exp (I * (k * ⟪z, x⟫_ℝ)) ∂μHE[1] = 2π J_0(k ‖z‖)`. -/
theorem setIntegral_unitCircle_exp_I_mul_inner (k : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Complex.exp (Complex.I * ((k * ⟪z, x⟫_ℝ : ℝ) : ℂ)) ∂μHE[1] =
      2 * Real.pi * (Real.besselJ 0 (k * ‖z‖) : ℂ) := by
  rw [setIntegral_unitCircle_zero_two_pi]
  have hcongr : (∫ θ in (0 : ℝ)..(2 * Real.pi),
      Complex.exp (Complex.I * ((k * ⟪z, circleVec θ⟫_ℝ : ℝ) : ℂ))) =
      ∫ θ in (0 : ℝ)..(2 * Real.pi),
        Complex.exp (Complex.I * ((k * ‖z‖ : ℝ) : ℂ) *
          Real.cos (θ - EuclideanSpace.planarAngle z)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [real_inner_comm, inner_circleVec_left]
    congr 1
    push_cast
    ring
  rw [hcongr, Real.integral_exp_I_mul_cos_sub (k * ‖z‖) (EuclideanSpace.planarAngle z)]

/-- **Full-circle plane-wave Gram kernel**:
`∫ x in Metric.sphere 0 1, exp (-I k ⟪x, z⟫_ℝ) * conj (exp (-I k ⟪x, y⟫_ℝ)) ∂μHE[1]` equals
`2π J_0(k ‖z - y‖)`. -/
theorem setIntegral_unitCircle_exp_neg_I_mul_inner_mul_exp_I_mul_inner (k : ℝ)
    (z y : EuclideanSpace ℝ (Fin 2)) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Complex.exp (-Complex.I * ((k * ⟪x, z⟫_ℝ : ℝ) : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Complex.I * ((k * ⟪x, y⟫_ℝ : ℝ) : ℂ))) ∂μHE[1] =
      2 * Real.pi * (Real.besselJ 0 (k * ‖z - y‖) : ℂ) := by
  have hcongr : (fun x : EuclideanSpace ℝ (Fin 2) ↦
      Complex.exp (-Complex.I * ((k * ⟪x, z⟫_ℝ : ℝ) : ℂ)) *
        starRingEnd ℂ (Complex.exp (-Complex.I * ((k * ⟪x, y⟫_ℝ : ℝ) : ℂ)))) =
      fun x ↦ Complex.exp (Complex.I * ((k * ⟪y - z, x⟫_ℝ : ℝ) : ℂ)) := by
    ext x
    rw [← Complex.exp_conj, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal,
      ← Complex.exp_add]
    congr 1
    rw [inner_sub_left, real_inner_comm y x, real_inner_comm z x]
    push_cast
    ring
  rw [hcongr, setIntegral_unitCircle_exp_I_mul_inner k (y - z), norm_sub_rev]

private lemma hasSum_intervalIntegral_exp_I_mul_inner_mul_exp (a b k : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (m : ℤ) :
    HasSum
      (fun p : ℤ ↦ Complex.I ^ p * ((Real.besselJ p (k * ‖z‖) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (p : ℂ) * EuclideanSpace.planarAngle z) *
        ∫ θ in a..b, Complex.exp (Complex.I * ((m - p : ℤ) : ℂ) * θ))
      (∫ θ in a..b, Complex.exp (Complex.I * (m : ℂ) * θ) *
        Complex.exp (Complex.I * ((k * ⟪z, circleVec θ⟫_ℝ : ℝ) : ℂ))) := by
  let F : ℤ → ℝ → ℂ := fun p θ ↦
    Complex.I ^ p * ((Real.besselJ p (k * ‖z‖) : ℝ) : ℂ) *
      Complex.exp (Complex.I * (p : ℂ) * EuclideanSpace.planarAngle z) *
      Complex.exp (Complex.I * ((m - p : ℤ) : ℂ) * θ)
  have hdom : HasSum (fun p : ℤ ↦ ∫ θ in a..b, F p θ)
      (∫ θ in a..b, Complex.exp (Complex.I * (m : ℂ) * θ) *
        Complex.exp (Complex.I * ((k * ⟪z, circleVec θ⟫_ℝ : ℝ) : ℂ))) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun p _ ↦ |Real.besselJ p (k * ‖z‖)|)
      (fun p ↦ by fun_prop)
      (fun p ↦ ae_of_all _ fun θ _ ↦ ?_)
      (ae_of_all _ fun _ _ ↦ summable_abs_besselJ_int (k * ‖z‖))
      intervalIntegrable_const
      (ae_of_all _ fun θ _ ↦ ?_)
    · have h1 : Complex.I * (p : ℂ) * EuclideanSpace.planarAngle z =
          (((p : ℝ) * EuclideanSpace.planarAngle z : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      have h2 : Complex.I * ((m - p : ℤ) : ℂ) * θ =
          ((((m - p : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      simp only [F]
      rw [norm_mul, norm_mul, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul,
        Complex.norm_real, Real.norm_eq_abs, h1, Complex.norm_exp_ofReal_mul_I, mul_one,
        h2, Complex.norm_exp_ofReal_mul_I, mul_one]
    · convert (hasSum_planarJacobiAnger k z θ).mul_left
        (Complex.exp (Complex.I * (m : ℂ) * θ)) using 1
      ext p
      dsimp only [F]
      have hexp : Complex.exp (Complex.I * (m : ℂ) * θ) *
          Complex.exp (-Complex.I * (p : ℂ) * θ) =
          Complex.exp (Complex.I * ((m - p : ℤ) : ℂ) * θ) := by
        rw [← Complex.exp_add]
        congr 1
        push_cast
        ring
      rw [← hexp]
      ring
  refine hdom.congr_fun fun p ↦ ?_
  dsimp only [F]
  rw [intervalIntegral.integral_const_mul]

/-- **Full-circle Fourier--Bessel transform of a plane wave**:
`∫ x in Metric.sphere 0 1, exp (-I k ⟪x, z⟫_ℝ) * conj (ψ_n(x)) ∂μHE[1]` equals
`√(2π) I^(-n) J_n(k ‖z‖) exp (-I n θ_z)`. -/
theorem setIntegral_unitCircle_exp_neg_I_mul_inner_mul_conj_circleFourierMode (k : ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) (n : ℤ) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Complex.exp (-Complex.I * ((k * ⟪x, z⟫_ℝ : ℝ) : ℂ)) *
        starRingEnd ℂ (EuclideanSpace.circleFourierMode n x) ∂μHE[1] =
      Real.sqrt (2 * Real.pi) * Complex.I ^ (-n) * ((Real.besselJ n (k * ‖z‖) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * EuclideanSpace.planarAngle z) := by
  rw [setIntegral_unitCircle]
  have hcongr : (∫ θ in (-Real.pi)..Real.pi,
      Complex.exp (-Complex.I * ((k * ⟪circleVec θ, z⟫_ℝ : ℝ) : ℂ)) *
        starRingEnd ℂ (circleFourierMode n (circleVec θ))) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ∫ θ in (-Real.pi)..Real.pi,
        Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * θ) *
          Complex.exp (Complex.I * ((-k * ⟪z, circleVec θ⟫_ℝ : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [circleFourierMode_circleVec, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.exp_conj,
      map_mul, map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal, real_inner_comm]
    have h1 : Complex.exp (-Complex.I * ((k * ⟪z, circleVec θ⟫_ℝ : ℝ) : ℂ)) =
        Complex.exp (Complex.I * ((-k * ⟪z, circleVec θ⟫_ℝ : ℝ) : ℂ)) := by
      congr 1
      push_cast
      ring
    have h2 : Complex.exp (-Complex.I * (n : ℂ) * θ) =
        Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * θ) := by
      congr 1
      push_cast
      ring
    rw [h1, h2]
    ring
  rw [hcongr]
  have hsum := (hasSum_intervalIntegral_exp_I_mul_inner_mul_exp
    (-Real.pi) Real.pi (-k) z (-n)).mul_left ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹
  have hterm (p : ℤ) : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
      (Complex.I ^ p * ((Real.besselJ p (-k * ‖z‖) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (p : ℂ) * EuclideanSpace.planarAngle z) *
        ∫ θ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((-n - p : ℤ) : ℂ) * θ)) =
      if p = -n then Real.sqrt (2 * Real.pi) * Complex.I ^ (-n) *
        ((Real.besselJ n (k * ‖z‖) : ℝ) : ℂ) *
        Complex.exp (-Complex.I * (n : ℂ) * EuclideanSpace.planarAngle z)
      else 0 := by
    have hI := integral_circleArc_exp_I_mul_sub Real.pi 0 (-n - p)
    rw [add_zero, add_zero] at hI
    rw [hI]
    by_cases hp : p = -n
    · subst hp
      rw [ite_eq_left rfl, sub_self, arcGramCoeff_zero]
      have hJ : Real.besselJ ((-n : ℤ) : ℝ) (-k * ‖z‖) = Real.besselJ (n : ℝ) (k * ‖z‖) := by
        rw [Real.besselJ_neg_int, show (-k * ‖z‖ : ℝ) = -(k * ‖z‖) by ring, Real.besselJ_int_neg,
          ← mul_assoc, ← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0),
          show n + n = 2 * n by ring, zpow_mul, show (-1 : ℝ) ^ (2 : ℤ) = 1 by norm_num,
          one_zpow, one_mul]
      have hsqrt : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (2 * (Real.pi : ℂ)) =
          (Real.sqrt (2 * Real.pi) : ℂ) := by
        have hpos : (Real.sqrt (2 * Real.pi) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr Real.two_pi_pos).ne'
        have hsq : (Real.sqrt (2 * Real.pi) : ℂ) ^ 2 = 2 * (Real.pi : ℂ) := by
          rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt Real.two_pi_pos.le]
          push_cast
          rfl
        field_simp [hpos]
        exact hsq.symm
      have hzero : 2 * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (0 : ℝ)) * (Real.pi : ℂ) =
          2 * (Real.pi : ℂ) := by simp
      rw [hJ, hzero]
      have hexp : Complex.exp (Complex.I * ((-n : ℤ) : ℂ) * EuclideanSpace.planarAngle z) =
          Complex.exp (-Complex.I * (n : ℂ) * EuclideanSpace.planarAngle z) := by
        congr 1
        push_cast
        ring
      rw [hexp]
      calc ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ *
            (Complex.I ^ (-n) * ((Real.besselJ (n : ℝ) (k * ‖z‖) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (n : ℂ) * EuclideanSpace.planarAngle z) *
              (2 * (Real.pi : ℂ)))
          = (((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * (2 * (Real.pi : ℂ))) *
              Complex.I ^ (-n) * ((Real.besselJ (n : ℝ) (k * ‖z‖) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (n : ℂ) * EuclideanSpace.planarAngle z) := by ring
        _ = (Real.sqrt (2 * Real.pi) : ℂ) * Complex.I ^ (-n) *
              ((Real.besselJ (n : ℝ) (k * ‖z‖) : ℝ) : ℂ) *
              Complex.exp (-Complex.I * (n : ℂ) * EuclideanSpace.planarAngle z) := by
              rw [hsqrt]
    · rw [ite_eq_right hp]
      have hne : -n - p ≠ 0 := by omega
      rw [arcGramCoeff_of_ne Real.pi hne, mul_comm Real.pi, Real.sin_int_mul_pi, zero_div]
      simp
  simp_rw [hterm] at hsum
  exact hsum.unique (hasSum_ite_eq (-n) _)

/-- **Circular-arc plane-wave Fourier--Bessel expansion**: for `0 ≤ α ≤ π`, `β, k : ℝ`,
`y : EuclideanSpace ℝ (Fin 2)`, and `m : ℤ`, the circular-arc pairing
`∫ x in circleArc α β, ψ_m(x) exp (I k ⟪y, x⟫_ℝ) ∂μHE[1]` is the sum over `p : ℤ` of
`√(2/π) I^p exp (I (m - p) β) exp (I p θ_y) J_p(k ‖y‖) arcGramCoeff α (m - p)`. -/
theorem hasSum_setIntegral_circleArc_circleFourierMode_mul_exp_I_mul_inner {α : ℝ} (hα0 : 0 ≤ α)
    (hαπ : α ≤ Real.pi) (β k : ℝ) (y : EuclideanSpace ℝ (Fin 2)) (m : ℤ) :
    HasSum
      (fun p : ℤ ↦ (Real.sqrt (2 / Real.pi) : ℂ) * Complex.I ^ p *
        Complex.exp (Complex.I * ((m - p : ℤ) : ℂ) * β) *
        Complex.exp (Complex.I * (p : ℂ) * EuclideanSpace.planarAngle y) *
        ((Real.besselJ p (k * ‖y‖) : ℝ) : ℂ) * (arcGramCoeff α (m - p) : ℂ))
      (∫ x in EuclideanSpace.circleArc α β,
        EuclideanSpace.circleFourierMode m x *
          Complex.exp (Complex.I * ((k * ⟪y, x⟫_ℝ : ℝ) : ℂ)) ∂μHE[1]) := by
  rw [setIntegral_circleArc hα0 hαπ β]
  have hcongr : (∫ θ in (-α + β)..(α + β),
      circleFourierMode m (circleVec θ) *
        Complex.exp (Complex.I * ((k * ⟪y, circleVec θ⟫_ℝ : ℝ) : ℂ))) =
      ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * ∫ θ in (-α + β)..(α + β),
        Complex.exp (Complex.I * (m : ℂ) * θ) *
          Complex.exp (Complex.I * ((k * ⟪y, circleVec θ⟫_ℝ : ℝ) : ℂ)) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [circleFourierMode_circleVec, mul_assoc]
  rw [hcongr]
  have hsum := (hasSum_intervalIntegral_exp_I_mul_inner_mul_exp
    (-α + β) (α + β) k y m).mul_left ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹
  refine hsum.congr_fun fun p ↦ ?_
  rw [integral_circleArc_exp_I_mul_sub α β (m - p)]
  have hsqrt : ((Real.sqrt (2 * Real.pi) : ℝ) : ℂ)⁻¹ * 2 = (Real.sqrt (2 / Real.pi) : ℂ) := by
    have hreal : (Real.sqrt (2 * Real.pi))⁻¹ * 2 = Real.sqrt (2 / Real.pi) := by
      have hpos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr Real.two_pi_pos
      symm
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      field_simp [hpos.ne', Real.pi_ne_zero]
      rw [Real.sq_sqrt Real.two_pi_pos.le]
    rw [← hreal]
    push_cast
    rfl
  rw [← hsqrt]
  ring

/-! ### 4. Circular-Arc Plane-Wave Stationary Phase -/

/-- **Circular-arc plane-wave stationary-phase decay**: for `0 ≤ α ≤ π`, `β : ℝ`, `k > 0`, and
`w ≠ 0` in `EuclideanSpace ℝ (Fin 2)`,
`‖∫ x in circleArc α β, exp (I * (k * ⟪w, x⟫_ℝ)) ∂μHE[1]‖ ≤ 128 * k^(-1/2) * ‖w‖^(-1/2)`. -/
theorem norm_setIntegral_circleArc_exp_I_mul_inner_le {α : ℝ} (hα0 : 0 ≤ α) (hαπ : α ≤ Real.pi)
    (β : ℝ) {k : ℝ} (hk : 0 < k) {w : EuclideanSpace ℝ (Fin 2)} (hw : w ≠ 0) :
    ‖∫ x in EuclideanSpace.circleArc α β,
      Complex.exp (Complex.I * ((k * ⟪w, x⟫_ℝ : ℝ) : ℂ)) ∂μHE[1]‖ ≤
      128 * k ^ (-(1 / 2 : ℝ)) * ‖w‖ ^ (-(1 / 2 : ℝ)) := by
  rw [setIntegral_circleArc hα0 hαπ β]
  have hcongr : (∫ θ in (-α + β)..(α + β),
      Complex.exp (Complex.I * ((k * ⟪w, circleVec θ⟫_ℝ : ℝ) : ℂ))) =
      ∫ θ in (-α + β)..(α + β),
        Complex.exp (Complex.I *
          (((k * ‖w‖) * Real.cos (θ - EuclideanSpace.planarAngle w) : ℝ) : ℂ)) := by
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    rw [real_inner_comm, inner_circleVec_left]
    congr 1
    push_cast
    ring
  rw [hcongr]
  have hw_pos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hxi : k * ‖w‖ ≠ 0 := mul_ne_zero hk.ne' hw_pos.ne'
  have hbd := norm_integral_exp_I_mul_cos_le (a := -α + β) (b := α + β)
    (β := EuclideanSpace.planarAngle w) (ξ := k * ‖w‖)
    (by linarith) (by linarith) hxi
  refine hbd.trans_eq ?_
  rw [abs_of_pos (mul_pos hk hw_pos), Real.mul_rpow hk.le hw_pos.le, mul_assoc]

/-! ### 5. Intended-Domain Witnesses -/

/-- Intended-domain zero-frequency / origin witness: for `z = 0`, the unit-circle plane-wave
integral evaluates to `2π` for every `k : ℝ`. -/
theorem setIntegral_unitCircle_exp_I_mul_inner_zero (k : ℝ) :
    ∫ x in Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      Complex.exp (Complex.I * ((k * ⟪(0 : EuclideanSpace ℝ (Fin 2)), x⟫_ℝ : ℝ) : ℂ)) ∂μHE[1] =
      2 * Real.pi := by
  rw [setIntegral_unitCircle_exp_I_mul_inner k 0]
  simp

/-- Intended-domain non-orthogonality witness: on the open semicircle `circleArc (π / 2) 0`, the
modes `0` and `1` have nonzero inner product `π⁻¹`. -/
theorem setIntegral_semicircle_circleFourierMode_zero_one :
    ∫ x in EuclideanSpace.circleArc (Real.pi / 2) 0,
      EuclideanSpace.circleFourierMode 0 x *
        starRingEnd ℂ (EuclideanSpace.circleFourierMode 1 x) ∂μHE[1] = (Real.pi⁻¹ : ℝ) := by
  rw [setIntegral_circleArc_circleFourierMode_mul_conj
    (by positivity) (by linarith [Real.pi_pos]) 0 0 1]
  simp [Real.sin_pi_div_two]

end PaperLib.MeasureTheory
