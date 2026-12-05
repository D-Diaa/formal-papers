/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.Spectral.WeightedHilbertScale
public import PaperLib.Geometry.Hyperbolic.SphericalHarmonic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Fractional Bessel-Potential Sobolev Spaces and Parabolic Semigroup Bounds on Spheres

Constructs the intrinsic Bessel-potential Sobolev scale `InnerProductSpace.SphereSobolevSpace m s`
on `S^m ⊆ ℝ^{m+1}` via `InnerProductSpace.WeightedHilbertScale` with weights
`(1 + λ_{m, ℓ})^{1/2}`, together with the spherical heat semigroup, parabolic smoothing, $S^2$
spectral tails, and forward/backward Euler rational step error bounds, under standard Lean axioms.

## Main declarations

* `sphereBesselWeight`, `SphereSobolevSpace`, `sphereSobolevInclusion`, `sphereSobolevToL2`,
  `sphereSobolevToL2ZeroEquiv`, `sphereSobolevCutoff`, `sphereSobolevDuality`,
  `sphereSobolevPairing`.
* `sphereHeatSemigroup`, `sphereHeatSmoothingCLM`, `norm_sphereHeatSemigroup_sub_le`.
* `card_sphereHarmonicIdx_deg_two`, `tsum_tail_sphereHarmonicIdx_two_rpow_le`.
* `eulerRationalStep`, `eulerRationalStep_pow_sub_exp_abs_le`,
  `eulerRationalStep_weighted_init_error_le`, `eulerRationalStep_conv_l2_error_le`,
  `eulerRationalStep_conv_l1_error_le`.

Corresponds 1-to-1
(`\label{sbp:sec}`).
-/

public section
noncomputable section
open Filter MeasureTheory Metric Set Topology
open MvPolynomial (sphericalHarmonicToSphereHilbertBasis sphericalHarmonicToSphereLpSubmodule)
open TauCeti.Mostow (SphereHarmonicIdx sphereEigenvalue)
open scoped ENNReal Interval RealInnerProductSpace
namespace InnerProductSpace

/-! ### 1. Bessel Spectral Weight on `S^m` -/
section
/-- Bessel spectral weight `(1 + λ_{m, ℓ})^{1/2}` on `TauCeti.Mostow.SphereHarmonicIdx m`. -/
def sphereBesselWeight (m : ℕ) (idx : SphereHarmonicIdx m) : ℝ :=
  Real.sqrt (1 + sphereEigenvalue m idx.1)

theorem sphereBesselWeight_def (m : ℕ) (idx : SphereHarmonicIdx m) :
    sphereBesselWeight m idx = Real.sqrt (1 + sphereEigenvalue m idx.1) := (rfl)

theorem one_le_sphereBesselWeight (m : ℕ) (idx : SphereHarmonicIdx m) :
    1 ≤ sphereBesselWeight m idx :=
  Real.one_le_sqrt.mpr (by linarith [TauCeti.Mostow.sphereEigenvalue_nonneg m idx.1])

theorem sphereBesselWeight_pos (m : ℕ) (idx : SphereHarmonicIdx m) :
    0 < sphereBesselWeight m idx := zero_lt_one.trans_le (one_le_sphereBesselWeight m idx)

@[simp, grind =] theorem sphereBesselWeight_sq (m : ℕ) (idx : SphereHarmonicIdx m) :
    sphereBesselWeight m idx ^ 2 = 1 + sphereEigenvalue m idx.1 :=
  Real.sq_sqrt (by linarith [TauCeti.Mostow.sphereEigenvalue_nonneg m idx.1])

theorem sphereBesselWeight_zero_deg {m : ℕ} {idx : SphereHarmonicIdx m} (hdeg : idx.1 = 0) :
    sphereBesselWeight m idx = 1 := by
  rw [sphereBesselWeight_def, hdeg, TauCeti.Mostow.sphereEigenvalue_zero, add_zero, Real.sqrt_one]

@[simp, grind =] theorem sphereBesselWeight_rpow_two_mul (m : ℕ) (idx : SphereHarmonicIdx m)
    (p : ℝ) : sphereBesselWeight m idx ^ (2 * p) = (1 + sphereEigenvalue m idx.1) ^ p := by
  rw [Real.rpow_mul (sphereBesselWeight_pos m idx).le, Real.rpow_two, sphereBesselWeight_sq]
end

/-! ### 2. Fractional Bessel-Potential Sobolev Space `H^s(S^m)` -/
section
/-- Intrinsic Bessel-potential fractional Sobolev space $H^s(S^m)$ (`s : ℝ`). -/
abbrev SphereSobolevSpace (m : ℕ) (s : ℝ) : Type :=
  WeightedHilbertScale (sphereBesselWeight m) (sphereBesselWeight_pos m) s

/-- Canonical orthonormal Hilbert basis of `SphereSobolevSpace m s`. -/
def sphereSobolevBasis (m : ℕ) (s : ℝ) :
    HilbertBasis (SphereHarmonicIdx m) ℝ (SphereSobolevSpace m s) := WeightedHilbertScale.basis

theorem sphereSobolevBasis_def (m : ℕ) (s : ℝ) :
    sphereSobolevBasis m s = WeightedHilbertScale.basis := (rfl)

@[simp, grind =] theorem repr_sphereSobolevBasis_apply (m : ℕ) (s : ℝ)
    (u : SphereSobolevSpace m s) (idx : SphereHarmonicIdx m) :
    (sphereSobolevBasis m s).repr u idx = sphereBesselWeight m idx ^ s * u.coeff idx :=
  WeightedHilbertScale.repr_basis_apply u idx

/-- Continuous linear Sobolev scale inclusion `H^t(S^m) →L[ℝ] H^s(S^m)` for `s ≤ t`. -/
def sphereSobolevInclusion {m : ℕ} {s t : ℝ} (hst : s ≤ t) :
    SphereSobolevSpace m t →L[ℝ] SphereSobolevSpace m s :=
  WeightedHilbertScale.inclusionCLM (c := 1) zero_lt_one (one_le_sphereBesselWeight m) hst

theorem sphereSobolevInclusion_def {m : ℕ} {s t : ℝ} (hst : s ≤ t) :
    sphereSobolevInclusion (m := m) hst = WeightedHilbertScale.inclusionCLM (c := 1)
      zero_lt_one (one_le_sphereBesselWeight m) hst := (rfl)

@[simp, grind =] theorem coeff_sphereSobolevInclusion {m : ℕ} {s t : ℝ} (hst : s ≤ t)
    (u : SphereSobolevSpace m t) (idx : SphereHarmonicIdx m) :
    (sphereSobolevInclusion hst u).coeff idx = u.coeff idx :=
  WeightedHilbertScale.coeff_inclusionCLM zero_lt_one (one_le_sphereBesselWeight m) hst u idx

theorem sphereSobolevInclusion_norm_le {m : ℕ} {s t : ℝ} (hst : s ≤ t) :
    ‖sphereSobolevInclusion (m := m) hst‖ ≤ 1 := by
  simpa [sphereSobolevInclusion_def] using
    WeightedHilbertScale.norm_inclusionCLM_le zero_lt_one (one_le_sphereBesselWeight m) hst

theorem sphereSobolevInclusion_injective {m : ℕ} {s t : ℝ} (hst : s ≤ t) :
    Function.Injective (sphereSobolevInclusion (m := m) hst) :=
  WeightedHilbertScale.inclusionCLM_injective zero_lt_one (one_le_sphereBesselWeight m) hst

theorem denseRange_sphereSobolevInclusion {m : ℕ} {s t : ℝ} (hst : s ≤ t) :
    DenseRange (sphereSobolevInclusion (m := m) hst) :=
  WeightedHilbertScale.denseRange_inclusionCLM zero_lt_one (one_le_sphereBesselWeight m) hst

/-- Continuous linear embedding `H^s(S^m) →L[ℝ] L²(S^m)` for `0 ≤ s`. -/
def sphereSobolevToL2 {m : ℕ} {s : ℝ} (hs : 0 ≤ s) : SphereSobolevSpace m s →L[ℝ]
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere :=
  WeightedHilbertScale.toAmbientCLM (sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1)))
    zero_lt_one (one_le_sphereBesselWeight m) hs

theorem sphereSobolevToL2_def {m : ℕ} {s : ℝ} (hs : 0 ≤ s) : sphereSobolevToL2 (m := m) hs =
    WeightedHilbertScale.toAmbientCLM (sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1)))
      zero_lt_one (one_le_sphereBesselWeight m) hs := (rfl)

@[simp, grind =] theorem repr_sphereSobolevToL2 {m : ℕ} {s : ℝ} (hs : 0 ≤ s)
    (u : SphereSobolevSpace m s) (idx : SphereHarmonicIdx m) :
    (sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1))).repr
      (sphereSobolevToL2 hs u) idx = u.coeff idx :=
  WeightedHilbertScale.repr_toAmbientCLM _ zero_lt_one (one_le_sphereBesselWeight m) hs u idx

theorem sphereSobolevToL2_injective {m : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    Function.Injective (sphereSobolevToL2 (m := m) hs) :=
  WeightedHilbertScale.toAmbientCLM_injective _ zero_lt_one (one_le_sphereBesselWeight m) hs

theorem denseRange_sphereSobolevToL2 {m : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    DenseRange (sphereSobolevToL2 (m := m) hs) :=
  WeightedHilbertScale.denseRange_toAmbientCLM _ zero_lt_one (one_le_sphereBesselWeight m) hs

theorem norm_sphereSobolevToL2_le {m : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    ‖sphereSobolevToL2 (m := m) hs‖ ≤ 1 := by
  simpa [sphereSobolevToL2_def] using WeightedHilbertScale.norm_toAmbientCLM_le
    (sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1))) zero_lt_one
    (one_le_sphereBesselWeight m) hs

/-- Canonical linear isometric equivalence `H^0(S^m) ≃ₗᵢ[ℝ] L²(S^m)` at smoothness order `0`. -/
def sphereSobolevToL2ZeroEquiv (m : ℕ) : SphereSobolevSpace m 0 ≃ₗᵢ[ℝ]
    Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere :=
  WeightedHilbertScale.zeroEquiv (sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1)))

theorem sphereSobolevToL2ZeroEquiv_def (m : ℕ) : sphereSobolevToL2ZeroEquiv m =
    WeightedHilbertScale.zeroEquiv (sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1))) :=
  (rfl)

@[simp, grind =] theorem repr_sphereSobolevToL2ZeroEquiv (m : ℕ) (u : SphereSobolevSpace m 0)
    (idx : SphereHarmonicIdx m) :
    (sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1))).repr
      (sphereSobolevToL2ZeroEquiv m u) idx = u.coeff idx :=
  WeightedHilbertScale.repr_zeroEquiv _ u idx

@[simp, grind =] theorem coeff_sphereSobolevToL2ZeroEquiv_symm (m : ℕ)
    (f : Lp ℝ 2 (volume : Measure (EuclideanSpace ℝ (Fin (m + 1)))).toSphere)
    (idx : SphereHarmonicIdx m) :
    ((sphereSobolevToL2ZeroEquiv m).symm f).coeff idx =
      (sphericalHarmonicToSphereHilbertBasis (σ := Fin (m + 1))).repr f idx :=
  WeightedHilbertScale.zeroEquiv_symm_coeff _ f idx

/-- Finite set of spherical harmonic indices on `S^m` of degree `idx.1 ≤ κ`. -/
def sphereHarmonicCutoffFinset (m κ : ℕ) : Finset (SphereHarmonicIdx m) :=
  (Finset.range (κ + 1)).sigma fun _ ↦ Finset.univ

theorem sphereHarmonicCutoffFinset_def (m κ : ℕ) : sphereHarmonicCutoffFinset m κ =
    (Finset.range (κ + 1)).sigma fun _ ↦ Finset.univ := (rfl)

@[simp, grind =] theorem mem_sphereHarmonicCutoffFinset_iff {m κ : ℕ}
    {idx : SphereHarmonicIdx m} :
    idx ∈ sphereHarmonicCutoffFinset m κ ↔ idx.1 ≤ κ := by simp [sphereHarmonicCutoffFinset]

/-- Spectral degree-cutoff projection onto degrees `≤ κ` in `SphereSobolevSpace m s`. -/
def sphereSobolevCutoff (m : ℕ) (s : ℝ) (κ : ℕ) :
    SphereSobolevSpace m s →L[ℝ] SphereSobolevSpace m s :=
  WeightedHilbertScale.projFinset (sphereHarmonicCutoffFinset m κ)

theorem sphereSobolevCutoff_def (m : ℕ) (s : ℝ) (κ : ℕ) : sphereSobolevCutoff m s κ =
    WeightedHilbertScale.projFinset (sphereHarmonicCutoffFinset m κ) := (rfl)

@[simp, grind =] theorem coeff_sphereSobolevCutoff (m : ℕ) (s : ℝ) (κ : ℕ)
    (u : SphereSobolevSpace m s) (idx : SphereHarmonicIdx m) :
    (sphereSobolevCutoff m s κ u).coeff idx = if idx.1 ≤ κ then u.coeff idx else 0 := by
  classical
  simp [sphereSobolevCutoff_def, WeightedHilbertScale.coeff_projFinset]

theorem norm_sphereSobolevCutoff_le (m : ℕ) (s : ℝ) (κ : ℕ) : ‖sphereSobolevCutoff m s κ‖ ≤ 1 :=
  WeightedHilbertScale.norm_projFinset_le (sphereHarmonicCutoffFinset m κ)

theorem norm_sub_sphereSobolevCutoff_sq (m : ℕ) (s : ℝ) (κ : ℕ) (u : SphereSobolevSpace m s) :
    ‖u - sphereSobolevCutoff m s κ u‖ ^ 2 = ‖u‖ ^ 2 - ∑ idx ∈ sphereHarmonicCutoffFinset m κ,
      (1 + sphereEigenvalue m idx.1) ^ s * (u.coeff idx) ^ 2 := by
  rw [sphereSobolevCutoff_def, WeightedHilbertScale.norm_sub_projFinset_sq]
  simp_rw [sphereBesselWeight_rpow_two_mul]

/-- Canonical linear isometric Riesz duality `StrongDual ℝ (H^s(S^m)) ≃ₗᵢ[ℝ] H^{-s}(S^m)`. -/
def sphereSobolevDuality (m : ℕ) (s : ℝ) :
    StrongDual ℝ (SphereSobolevSpace m s) ≃ₗᵢ[ℝ] SphereSobolevSpace m (-s) :=
  WeightedHilbertScale.dualityEquiv s

theorem sphereSobolevDuality_def (m : ℕ) (s : ℝ) :
    sphereSobolevDuality m s = WeightedHilbertScale.dualityEquiv s := (rfl)

/-- Canonical bilinear duality pairing between `H^s(S^m)` and `H^{-s}(S^m)`. -/
def sphereSobolevPairing (m : ℕ) (s : ℝ) (u : SphereSobolevSpace m s)
    (v : SphereSobolevSpace m (-s)) : ℝ := WeightedHilbertScale.dualityPairing s u v

theorem sphereSobolevPairing_def (m : ℕ) (s : ℝ) (u : SphereSobolevSpace m s)
    (v : SphereSobolevSpace m (-s)) :
    sphereSobolevPairing m s u v = WeightedHilbertScale.dualityPairing s u v := (rfl)

theorem sphereSobolevPairing_eq_tsum (m : ℕ) (s : ℝ) (u : SphereSobolevSpace m s)
    (v : SphereSobolevSpace m (-s)) :
    sphereSobolevPairing m s u v = ∑' idx, u.coeff idx * v.coeff idx := by
  rw [sphereSobolevPairing_def, WeightedHilbertScale.dualityPairing_eq_inner_toLpEquiv,
    lp.inner_eq_tsum]
  refine tsum_congr fun idx ↦ ?_
  rw [WeightedHilbertScale.toLpEquiv_apply, WeightedHilbertScale.toLpEquiv_apply,
    RCLike.inner_apply, conj_trivial, mul_mul_mul_comm, ← Real.rpow_add
      (sphereBesselWeight_pos m idx), neg_add_cancel, Real.rpow_zero, one_mul, mul_comm]

@[simp, grind =] theorem sphereSobolevDuality_symm_apply_apply (m : ℕ) (s : ℝ)
    (v : SphereSobolevSpace m (-s)) (u : SphereSobolevSpace m s) :
    (sphereSobolevDuality m s).symm v u = sphereSobolevPairing m s u v :=
  WeightedHilbertScale.dualityEquiv_symm_apply_apply s v u

theorem abs_sphereSobolevPairing_le (m : ℕ) (s : ℝ) (u : SphereSobolevSpace m s)
    (v : SphereSobolevSpace m (-s)) :
    |sphereSobolevPairing m s u v| ≤ ‖u‖ * ‖v‖ := WeightedHilbertScale.abs_dualityPairing_le s u v
end

/-! ### 3. Heat Semigroup and Parabolic Smoothing Estimates on `H^s(S^m)` -/
section
theorem abs_exp_neg_sphereEigenvalue_mul_max_le (m : ℕ) (t : ℝ) (idx : SphereHarmonicIdx m) :
    |Real.exp (-sphereEigenvalue m idx.1 * max t 0)| ≤ 1 := by
  rw [abs_of_pos (Real.exp_pos _), Real.exp_le_one_iff]
  nlinarith [TauCeti.Mostow.sphereEigenvalue_nonneg m idx.1, le_max_right t 0]

/-- Spherical heat semigroup `e^{t Δ_{S^m}}` on `SphereSobolevSpace m s`. -/
def sphereHeatSemigroup (m : ℕ) (s t : ℝ) : SphereSobolevSpace m s →L[ℝ] SphereSobolevSpace m s :=
  WeightedHilbertScale.diagCLM (fun idx ↦ Real.exp (-sphereEigenvalue m idx.1 * max t 0))
    zero_le_one (abs_exp_neg_sphereEigenvalue_mul_max_le m t)

theorem sphereHeatSemigroup_def (m : ℕ) (s t : ℝ) : sphereHeatSemigroup m s t =
    WeightedHilbertScale.diagCLM (fun idx ↦ Real.exp (-sphereEigenvalue m idx.1 * max t 0))
      zero_le_one (abs_exp_neg_sphereEigenvalue_mul_max_le m t) := (rfl)

@[simp, grind =] theorem coeff_sphereHeatSemigroup (m : ℕ) (s t : ℝ) (u : SphereSobolevSpace m s)
    (idx : SphereHarmonicIdx m) : (sphereHeatSemigroup m s t u).coeff idx =
      Real.exp (-sphereEigenvalue m idx.1 * max t 0) * u.coeff idx :=
  WeightedHilbertScale.coeff_diagCLM _ zero_le_one _ u idx

theorem sphereHeatSemigroup_of_nonpos (m : ℕ) (s : ℝ) {t : ℝ} (ht : t ≤ 0) :
    sphereHeatSemigroup m s t = ContinuousLinearMap.id ℝ (SphereSobolevSpace m s) := by
  ext u idx; simp [max_eq_right ht]

@[simp, grind =] theorem sphereHeatSemigroup_zero (m : ℕ) (s : ℝ) :
    sphereHeatSemigroup m s 0 = ContinuousLinearMap.id ℝ (SphereSobolevSpace m s) :=
  sphereHeatSemigroup_of_nonpos m s le_rfl

theorem sphereHeatSemigroup_add (m : ℕ) (s : ℝ) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    (sphereHeatSemigroup m s t₁).comp (sphereHeatSemigroup m s t₂) =
      sphereHeatSemigroup m s (t₁ + t₂) := by
  ext u idx; simp only [ContinuousLinearMap.comp_apply, coeff_sphereHeatSemigroup,
    max_eq_left ht₁, max_eq_left ht₂, max_eq_left (add_nonneg ht₁ ht₂), ← mul_assoc,
    ← Real.exp_add]; congr 2; ring

theorem norm_sphereHeatSemigroup_le (m : ℕ) (s t : ℝ) : ‖sphereHeatSemigroup m s t‖ ≤ 1 :=
  WeightedHilbertScale.norm_diagCLM_le _ zero_le_one _

private lemma rpow_mul_exp_neg_le {y α : ℝ} (hy : 0 ≤ y) (hα : 0 ≤ α) :
    y ^ α * Real.exp (-y) ≤ (α * Real.exp (-1)) ^ α := by
  rcases eq_or_lt_of_le hα with rfl | hα0
  · simp only [Real.rpow_zero, one_mul, zero_mul]; exact Real.exp_le_one_iff.mpr (by linarith)
  · rcases eq_or_lt_of_le hy with rfl | hy0
    · rw [Real.zero_rpow hα0.ne', zero_mul]; positivity
    · have hle : y ≤ α * Real.exp (y / α - 1) := (mul_div_cancel₀ y hα0.ne').symm.le.trans <|
        mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp (y / α - 1)]) hα0.le
      have hr := Real.rpow_le_rpow hy0.le hle hα0.le
      rw [Real.mul_rpow hα0.le (Real.exp_nonneg _), ← Real.exp_mul,
        show (y / α - 1) * α = (-1) * α + y by field_simp [hα0.ne']; ring, Real.exp_add,
        Real.exp_mul, ← mul_assoc, ← Real.mul_rpow hα0.le (Real.exp_nonneg _)] at hr
      exact (mul_le_mul_of_nonneg_right hr (Real.exp_nonneg _)).trans_eq
        (by rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])

private lemma one_sub_exp_neg_rpow_le {x μ : ℝ} (hx : 0 ≤ x) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    1 - Real.exp (-x) ≤ x ^ μ := by
  rcases le_or_gt x 1 with hx1 | hx1
  · rcases eq_or_lt_of_le hx with rfl | hx0
    · simpa using Real.rpow_nonneg le_rfl μ
    · exact (by linarith [Real.add_one_le_exp (-x)] : 1 - Real.exp (-x) ≤ x).trans
        (by simpa using Real.rpow_le_rpow_of_exponent_ge hx0 hx1 hμ1)
  · exact (by linarith [Real.exp_pos (-x)] : 1 - Real.exp (-x) ≤ 1).trans
      (Real.one_le_rpow hx1.le hμ0)

theorem sphereHeatSemigroup_smoothing_bound {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    {γ ρ t : ℝ} (hγρ : γ ≤ ρ) (ht : 0 < t) :
    (1 + sphereEigenvalue m ℓ) ^ (ρ - γ) * Real.exp (-2 * sphereEigenvalue m ℓ * t) ≤
      ((ρ - γ) * Real.exp (-1)) ^ (ρ - γ) * t ^ (-(ρ - γ)) := by
  set lam := sphereEigenvalue m ℓ; have hα : 0 ≤ ρ - γ := sub_nonneg.mpr hγρ
  have h1lam : 1 ≤ lam :=
    (show (1 : ℝ) ≤ m by exact_mod_cast hm).trans (TauCeti.Mostow.le_sphereEigenvalue hm hℓ)
  have h1 : (1 + lam) ^ (ρ - γ) * Real.exp (-2 * lam * t) ≤
      ((2 * lam * t) ^ (ρ - γ) * Real.exp (-(2 * lam * t))) * t ^ (-(ρ - γ)) := by
    rw [show -2 * lam * t = -(2 * lam * t) by ring, Real.mul_rpow (by positivity) ht.le,
      mul_right_comm ((2 * lam) ^ _), mul_assoc _ (t ^ _), ← Real.rpow_add ht, add_neg_cancel,
      Real.rpow_zero, mul_one]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (by linarith) (by linarith) hα)
      (Real.exp_nonneg _)
  exact h1.trans (mul_le_mul_of_nonneg_right (rpow_mul_exp_neg_le (by positivity) hα)
    (Real.rpow_nonneg ht.le _))

theorem sphereHeatSemigroup_eigenvalue_smoothing_bound {m ℓ : ℕ} (hm : 1 ≤ m) (hℓ : 1 ≤ ℓ)
    {γ ρ t : ℝ} (hγρ : γ ≤ ρ) (ht : 0 < t) :
    (1 + sphereEigenvalue m ℓ) ^ ρ * Real.exp (-2 * sphereEigenvalue m ℓ * t) ≤
      ((ρ - γ) * Real.exp (-1)) ^ (ρ - γ) * t ^ (-(ρ - γ)) * (1 + sphereEigenvalue m ℓ) ^ γ := by
  have hpos : 0 < 1 + sphereEigenvalue m ℓ := by
    linarith [TauCeti.Mostow.sphereEigenvalue_nonneg m ℓ]
  rw [show (1 + sphereEigenvalue m ℓ) ^ ρ = (1 + sphereEigenvalue m ℓ) ^ (ρ - γ) *
    (1 + sphereEigenvalue m ℓ) ^ γ by rw [← Real.rpow_add hpos, sub_add_cancel], mul_right_comm]
  exact mul_le_mul_of_nonneg_right (sphereHeatSemigroup_smoothing_bound hm hℓ hγρ ht)
    (Real.rpow_nonneg hpos.le _)

private lemma heat_smoothing_multiplier_le {m : ℕ} (hm : 1 ≤ m) (γ ρ : ℝ) {t : ℝ} (ht : 0 < t)
    (idx : SphereHarmonicIdx m) :
    |Real.exp (-sphereEigenvalue m idx.1 * max t 0)| * sphereBesselWeight m idx ^ (ρ - γ) ≤
      max 1 (((max (ρ - γ) 0) * Real.exp (-1)) ^ (max (ρ - γ) 0 / 2)) *
        (1 + t ^ (-max (ρ - γ) 0 / 2)) := by
  set α := max (ρ - γ) 0; have hα : 0 ≤ α := le_max_right _ _
  have hw :=
    Real.rpow_le_rpow_of_exponent_le (one_le_sphereBesselWeight m idx) (le_max_left (ρ - γ) 0)
  rw [abs_of_pos (Real.exp_pos _), max_eq_left ht.le]
  rcases Nat.eq_zero_or_pos idx.1 with hdeg | hdeg
  · rw [sphereBesselWeight_zero_deg hdeg, hdeg, TauCeti.Mostow.sphereEigenvalue_zero]
    simp only [neg_zero, zero_mul, Real.exp_zero, Real.one_rpow, mul_one]
    nlinarith [le_max_left 1 ((α * Real.exp (-1)) ^ (α / 2)), Real.rpow_nonneg ht.le (-α / 2)]
  · have hsq : (Real.exp (-sphereEigenvalue m idx.1 * t) * sphereBesselWeight m idx ^ α) ^ 2 ≤
        (((α * Real.exp (-1)) ^ (α / 2)) * t ^ (-α / 2)) ^ 2 := by
      rw [mul_pow, ← Real.exp_nat_mul, Nat.cast_ofNat, ← Real.rpow_two (_ ^ α),
        ← Real.rpow_mul (sphereBesselWeight_pos m idx).le, mul_comm α 2,
        sphereBesselWeight_rpow_two_mul, mul_comm, mul_pow, ← Real.rpow_two (_ ^ (α / 2)),
        ← Real.rpow_mul (by positivity), ← Real.rpow_two (t ^ _), ← Real.rpow_mul ht.le,
        div_mul_cancel₀ _ two_ne_zero, div_mul_cancel₀ _ two_ne_zero]
      simpa only [sub_zero, show 2 * (-sphereEigenvalue m idx.1 * t) =
        -2 * sphereEigenvalue m idx.1 * t by ring] using
        sphereHeatSemigroup_smoothing_bound hm hdeg (γ := 0) (ρ := α) hα ht
    have hroot : Real.exp (-sphereEigenvalue m idx.1 * t) * sphereBesselWeight m idx ^ α ≤
        ((α * Real.exp (-1)) ^ (α / 2)) * t ^ (-α / 2) := by
      nlinarith [hsq, (by positivity : 0 ≤ ((α * Real.exp (-1)) ^ (α / 2)) * t ^ (-α / 2))]
    exact (mul_le_mul_of_nonneg_left hw (Real.exp_nonneg _)).trans <| hroot.trans <|
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg ht.le _)).trans
        (mul_le_mul_of_nonneg_left (by linarith) (zero_le_one.trans (le_max_left _ _)))

/-- Parabolic smoothing `e^{t Δ_{S^m}} : H^γ(S^m) →L[ℝ] H^ρ(S^m)` for `t > 0`, `m ≥ 1`. -/
def sphereHeatSmoothingCLM {m : ℕ} (hm : 1 ≤ m) (γ ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    SphereSobolevSpace m γ →L[ℝ] SphereSobolevSpace m ρ :=
  WeightedHilbertScale.diagMap (fun idx ↦ Real.exp (-sphereEigenvalue m idx.1 * max t 0))
    (mul_nonneg (zero_le_one.trans (le_max_left _ _))
      (by linarith [Real.rpow_nonneg ht.le (-max (ρ - γ) 0 / 2)]))
    (heat_smoothing_multiplier_le hm γ ρ ht)

@[simp, grind =] theorem coeff_sphereHeatSmoothingCLM {m : ℕ} (hm : 1 ≤ m) (γ ρ : ℝ)
    {t : ℝ} (ht : 0 < t) (u : SphereSobolevSpace m γ) (idx : SphereHarmonicIdx m) :
    (sphereHeatSmoothingCLM hm γ ρ ht u).coeff idx =
      Real.exp (-sphereEigenvalue m idx.1 * t) * u.coeff idx := by
  rw [sphereHeatSmoothingCLM, WeightedHilbertScale.coeff_diagMap, max_eq_left ht.le]

theorem norm_sphereHeatSmoothingCLM_le {m : ℕ} (hm : 1 ≤ m) (γ ρ : ℝ) {t : ℝ} (ht : 0 < t) :
    ‖sphereHeatSmoothingCLM hm γ ρ ht‖ ≤
      max 1 (((max (ρ - γ) 0) * Real.exp (-1)) ^ (max (ρ - γ) 0 / 2)) *
        (1 + t ^ (-max (ρ - γ) 0 / 2)) :=
  WeightedHilbertScale.norm_diagMap_le _ _ _

theorem norm_sphereHeatSemigroup_sub_le {m : ℕ} {γ ρ t : ℝ} (hγρ : γ ≤ ρ) (hρ2 : ρ ≤ γ + 2)
    (ht : 0 ≤ t) (u : SphereSobolevSpace m ρ) :
    ‖sphereSobolevInclusion hγρ (sphereHeatSemigroup m ρ t u - u)‖ ≤ t ^ ((ρ - γ) / 2) * ‖u‖ := by
  set δ := (ρ - γ) / 2; have hδ0 : 0 ≤ δ := by dsimp [δ]; linarith
  let D := WeightedHilbertScale.diagMap (weight := sphereBesselWeight m)
    (hpos := sphereBesselWeight_pos m) (p := ρ) (q := γ)
    (fun idx ↦ Real.exp (-sphereEigenvalue m idx.1 * max t 0) - 1) (Real.rpow_nonneg ht δ)
    fun idx ↦ by
      set lam := sphereEigenvalue m idx.1
      have hlam : 0 ≤ lam := TauCeti.Mostow.sphereEigenvalue_nonneg m idx.1
      rw [max_eq_left ht, abs_of_nonpos (by linarith [Real.exp_le_one_iff.mpr (by nlinarith :
        -lam * t ≤ 0)]), neg_sub]
      have h1 := one_sub_exp_neg_rpow_le (mul_nonneg hlam ht) hδ0 (by dsimp [δ]; linarith)
      rw [show -(lam * t) = -lam * t by ring, Real.mul_rpow hlam ht] at h1
      have h2 : lam ^ δ * sphereBesselWeight m idx ^ (γ - ρ) ≤ 1 := by
        rw [show γ - ρ = 2 * (-δ) by dsimp [δ]; ring, sphereBesselWeight_rpow_two_mul]
        exact (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hlam (by linarith : lam ≤ 1 + lam)
          hδ0) (Real.rpow_nonneg (by linarith : 0 ≤ 1 + lam) _)).trans_eq
          (by rw [← Real.rpow_add (by linarith : 0 < 1 + lam), add_neg_cancel, Real.rpow_zero])
      exact (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg (sphereBesselWeight_pos m
        idx).le _)).trans (by nlinarith [h2, Real.rpow_nonneg ht δ])
  have heq : sphereSobolevInclusion hγρ (sphereHeatSemigroup m ρ t u - u) = D u := by
    ext idx; simp only [D, coeff_sphereSobolevInclusion, WeightedHilbertScale.coeff_sub,
      coeff_sphereHeatSemigroup, WeightedHilbertScale.coeff_diagMap]; ring
  rw [heq]; exact (D.le_opNorm u).trans
    (mul_le_mul_of_nonneg_right (WeightedHilbertScale.norm_diagMap_le _ _ _) (norm_nonneg u))
end

/-! ### 4. Spectral Multiplicities and Tail Decay on `S²` (`m = 2`) -/
section
@[simp, grind =] theorem sphereEigenvalue_two (ℓ : ℕ) :
    sphereEigenvalue 2 ℓ = (ℓ : ℝ) * ((ℓ : ℝ) + 1) := by
  rw [TauCeti.Mostow.sphereEigenvalue_def]; push_cast; ring

theorem card_sphereHarmonicIdx_deg_two (ℓ : ℕ) :
    Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule (Fin 3) ℓ) = 2 * ℓ + 1 := by
  rcases lt_or_ge ℓ 2 with hℓ | hℓ
  · interval_cases ℓ <;> simp
  · obtain ⟨e, rfl⟩ : ∃ e, ℓ = e + 2 := ⟨ℓ - 2, by omega⟩
    rw [TauCeti.Mostow.finrank_sphericalHarmonicToSphereLpSubmodule_of_two_le 2 (by omega),
      show (2 + (e + 2)).choose (e + 2) = (e + 4).choose 2 from
        (Nat.choose_symm_add (a := 2)).symm.trans (by congr 1; omega),
      show (2 + (e + 2) - 2).choose (e + 2 - 2) = (e + 2).choose 2 by
        rw [show 2 + (e + 2) - 2 = 2 + e by omega, show e + 2 - 2 = e by omega,
          ← Nat.choose_symm_add (a := 2), Nat.add_comm],
      show e + 4 = (e + 3) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
      show e + 3 = (e + 2) + 1 by omega, Nat.choose_succ_succ, Nat.choose_one_right,
      show (e + 2).choose (Nat.succ 1) = (e + 2).choose 2 by rfl]; omega

private lemma tsum_sphereHarmonicIdx_two_const (ℓ : ℕ) (c : ℝ) :
    (∑' _ : Fin (Module.finrank ℝ (sphericalHarmonicToSphereLpSubmodule (Fin (2 + 1)) ℓ)), c) =
      ((2 * ℓ + 1 : ℕ) : ℝ) * c := by
  rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    card_sphereHarmonicIdx_deg_two ℓ, nsmul_eq_mul]

theorem sphereEigenvalue_two_tail_rpow_le {κ ℓ : ℕ} (hℓ : κ + 1 ≤ ℓ) {s r : ℝ} (hsr : s ≤ r) :
    (1 + sphereEigenvalue 2 ℓ) ^ s ≤
      (((κ : ℝ) + 1) * ((κ : ℝ) + 2)) ^ (s - r) * (1 + sphereEigenvalue 2 ℓ) ^ r := by
  have hκ_pos : 0 < ((κ : ℝ) + 1) * ((κ : ℝ) + 2) := by positivity
  have hlow : ((κ : ℝ) + 1) * ((κ : ℝ) + 2) ≤ 1 + sphereEigenvalue 2 ℓ := by
    have hmono := TauCeti.Mostow.sphereEigenvalue_mono 2 hℓ
    rw [sphereEigenvalue_two] at hmono; push_cast at hmono; linarith
  have hpos : 0 < 1 + sphereEigenvalue 2 ℓ := hκ_pos.trans_le hlow
  rw [show (1 + sphereEigenvalue 2 ℓ) ^ s = (1 + sphereEigenvalue 2 ℓ) ^ (s - r) *
    (1 + sphereEigenvalue 2 ℓ) ^ r by rw [← Real.rpow_add hpos, sub_add_cancel] ]
  exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hκ_pos hlow (sub_nonpos.mpr hsr))
    (Real.rpow_nonneg hpos.le _)

theorem sphereEigenvalue_two_inv_rpow_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (1 + sphereEigenvalue 2 ℓ) ^ (-1 : ℝ) ≤ (ℓ : ℝ) ^ (-2 : ℝ) := by
  have hℓ0 : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast hℓ
  exact (Real.rpow_le_rpow_of_nonpos (sq_pos_of_pos hℓ0)
    (by rw [sphereEigenvalue_two]; nlinarith) (by norm_num)).trans_eq
    (by rw [← Real.rpow_two (ℓ : ℝ), ← Real.rpow_mul hℓ0.le]; norm_num)

theorem summable_sphereHarmonicIdx_two_rpow {q : ℝ} (hq : 1 < q) :
    Summable (fun idx : SphereHarmonicIdx 2 ↦ ((idx.1 : ℝ) + 1) ^ (-q - 1)) := by
  rw [summable_sigma_of_nonneg (fun _ ↦ by positivity)]
  have hshift : Summable (fun ℓ : ℕ ↦ ((((ℓ + 1 : ℕ) : ℝ)) ^ (-q)) * 2) :=
    (((summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hq)).mul_right 2).congr
      fun ℓ ↦ by rw [Real.rpow_neg (by positivity : 0 ≤ ((ℓ + 1 : ℕ) : ℝ))]
  refine ⟨fun _ ↦ (hasSum_fintype _).summable, Summable.of_nonneg_of_le
    (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun ℓ ↦ ?_) hshift⟩
  dsimp only; rw [tsum_sphereHarmonicIdx_two_const ℓ]
  exact (mul_le_mul_of_nonneg_right (by push_cast; linarith :
    ((2 * ℓ + 1 : ℕ) : ℝ) ≤ 2 * ((ℓ : ℝ) + 1)) (by positivity)).trans_eq <| by
      push_cast; rw [mul_assoc, ← Real.rpow_one_add' (by positivity : 0 ≤ (ℓ : ℝ) + 1)
        (by linarith), show 1 + (-q - 1) = -q by ring, mul_comm]

private lemma nat_tail_rpow_step_le {q : ℝ} (hq : 1 < q) {a : ℝ} (ha : 1 ≤ a) :
    (a + 1) ^ (-q) ≤ (a ^ (1 - q) - (a + 1) ^ (1 - q)) / (q - 1) := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun x : ℝ ↦ x ^ (1 - q))
    (fun x : ℝ ↦ (1 - q) * x ^ (-q)) (by linarith : a < a + 1)
    (continuousOn_id.rpow_const fun x hx ↦ Or.inl (ha0.trans_le hx.1).ne') fun x hx ↦ by
      simpa [show (1 - q) - 1 = -q by ring] using
        Real.hasDerivAt_rpow_const (p := 1 - q) (x := x) (Or.inl (ha0.trans hx.1).ne')
  rw [show a ^ (1 - q) - (a + 1) ^ (1 - q) = (q - 1) * c ^ (-q) by
    have h := hslope.symm; rw [add_sub_cancel_left, div_one] at h; linarith,
    mul_div_cancel_left₀ _ (by linarith)]
  exact Real.rpow_le_rpow_of_nonpos (ha0.trans hc.1) hc.2.le (by linarith)

theorem tsum_tail_sphereHarmonicIdx_two_rpow_le {q : ℝ} (hq : 1 < q) {κ : ℕ} (hκ : 1 ≤ κ) :
    (∑' idx : {idx : SphereHarmonicIdx 2 // κ + 1 ≤ idx.1}, (idx.1.1 : ℝ) ^ (-q - 1)) ≤
      (3 / (q - 1)) * (κ : ℝ) ^ (1 - q) := by
  classical
  let s : Set (SphereHarmonicIdx 2) := {idx | κ + 1 ≤ idx.1}
  let g : SphereHarmonicIdx 2 → ℝ := s.indicator fun idx ↦ (idx.1 : ℝ) ^ (-q - 1)
  have hg_nn : ∀ idx, 0 ≤ g idx := fun idx ↦ Set.indicator_nonneg (fun _ _ ↦ by positivity) idx
  have hg_sum : Summable g := Summable.of_nonneg_of_le hg_nn (fun idx ↦ by
    by_cases hmem : idx ∈ s
    · simp only [g, Set.indicator_of_mem hmem]
      have h1r : (1 : ℝ) ≤ idx.1 := by exact_mod_cast le_trans (by omega : 1 ≤ κ + 1) hmem
      have hr := Real.rpow_le_rpow_of_nonpos (by linarith : (0 : ℝ) < (idx.1 : ℝ) + 1)
        (by linarith : (idx.1 : ℝ) + 1 ≤ 2 * idx.1) (by linarith : -q - 1 ≤ 0)
      rw [Real.mul_rpow (by norm_num) (by linarith)] at hr
      exact (mul_le_mul_of_nonneg_left hr (by positivity)).trans_eq' <| by
        rw [← mul_assoc, ← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
          show (q + 1) + (-q - 1) = 0 by ring, Real.rpow_zero, one_mul]
    · simp only [g, Set.indicator_of_notMem hmem]; positivity)
    ((summable_sphereHarmonicIdx_two_rpow hq).mul_left (2 ^ (q + 1)))
  let F : ℕ → ℝ := fun ℓ ↦ ∑' j, g ⟨ℓ, j⟩
  have hF0 : ∀ ℓ < κ + 1, F ℓ = 0 := fun ℓ hℓ ↦ by
    dsimp only [F]; rw [show (fun j ↦ g ⟨ℓ, j⟩) = fun _ ↦ 0 from
      funext fun _ ↦ Set.indicator_of_notMem (show ¬κ + 1 ≤ ℓ by omega) _, tsum_zero]
  change (∑' idx : s, (idx.1.1 : ℝ) ^ (-q - 1)) ≤ _
  rw [tsum_subtype s (fun idx : SphereHarmonicIdx 2 ↦ (idx.1 : ℝ) ^ (-q - 1)),
    hg_sum.tsum_sigma' (fun _ ↦ (hasSum_fintype _).summable)]
  refine Summable.tsum_le_of_sum_range_le
    ((summable_sigma_of_nonneg hg_nn).mp hg_sum).2 fun M ↦ ?_
  rcases le_or_gt M (κ + 1) with hM | hM
  · rw [Finset.sum_eq_zero fun ℓ hℓ ↦ hF0 ℓ ((Finset.mem_range.mp hℓ).trans_le hM)]; positivity
  · obtain ⟨N, rfl⟩ : ∃ N, M = (κ + 1) + N := ⟨M - (κ + 1), by omega⟩
    rw [Finset.sum_range_add, Finset.sum_eq_zero fun ℓ hℓ ↦ hF0 ℓ (Finset.mem_range.mp hℓ),
      zero_add]
    have hterm : ∀ n : ℕ, F ((κ + 1) + n) ≤ (3 / (q - 1)) *
        ((((κ + n : ℕ) : ℝ)) ^ (1 - q) - (((κ + (n + 1) : ℕ) : ℝ)) ^ (1 - q)) := fun n ↦ by
      set ℓ : ℕ := (κ + 1) + n
      have hF1 : F ℓ = ((2 * ℓ + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (-q - 1) := by
        dsimp only [F]; rw [show (fun j ↦ g ⟨ℓ, j⟩) = fun _ ↦ (ℓ : ℝ) ^ (-q - 1) from
          funext fun _ ↦ Set.indicator_of_mem (show κ + 1 ≤ ℓ by omega) _]
        exact tsum_sphereHarmonicIdx_two_const ℓ _
      have hstep := nat_tail_rpow_step_le hq
        (by exact_mod_cast (show 1 ≤ κ + n by omega) : (1 : ℝ) ≤ ((κ + n : ℕ) : ℝ))
      rw [show ((κ + n : ℕ) : ℝ) + 1 = (ℓ : ℝ) by dsimp [ℓ]; push_cast; ring,
        show (ℓ : ℝ) = ((κ + (n + 1) : ℕ) : ℝ) by dsimp [ℓ]; push_cast; ring] at hstep
      have hℓ1 : (1 : ℝ) ≤ ℓ := by exact_mod_cast (show 1 ≤ ℓ by omega)
      have h3 : ((2 * ℓ + 1 : ℕ) : ℝ) * (ℓ : ℝ) ^ (-q - 1) ≤ 3 * (ℓ : ℝ) ^ (-q) :=
        (mul_le_mul_of_nonneg_right (by push_cast; linarith :
          ((2 * ℓ + 1 : ℕ) : ℝ) ≤ 3 * (ℓ : ℝ)) (by positivity)).trans_eq (by
            rw [mul_assoc, ← Real.rpow_one_add' (by linarith) (by linarith)]; congr 2; ring)
      rw [hF1]; rw [show ℓ = κ + (n + 1) by omega] at h3 ⊢
      exact (h3.trans (mul_le_mul_of_nonneg_left hstep (by norm_num : (0 : ℝ) ≤ 3))).trans_eq
        (by ring)
    exact (Finset.sum_le_sum fun n _ ↦ hterm n).trans <| by
      rw [← Finset.mul_sum, Finset.sum_range_sub' (fun n ↦ (((κ + n : ℕ) : ℝ)) ^ (1 - q)),
        Nat.add_zero]
      exact mul_le_mul_of_nonneg_left
        (by linarith [show 0 ≤ (((κ + N : ℕ) : ℝ)) ^ (1 - q) by positivity])
        (div_nonneg (by norm_num) (by linarith))

theorem tsum_tail_sphereHarmonicIdx_two_rpow_neg_add_two_le {α : ℝ} (hα : 0 < α)
    {κ : ℕ} (hκ : 1 ≤ κ) :
    (∑' idx : {idx : SphereHarmonicIdx 2 // κ + 1 ≤ idx.1}, (idx.1.1 : ℝ) ^ (-α - 2)) ≤
      (3 / α) * (κ : ℝ) ^ (-α) := by
  have h := tsum_tail_sphereHarmonicIdx_two_rpow_le (q := α + 1) (by linarith) hκ
  rwa [show -(α + 1) - 1 = -α - 2 by ring, show (α + 1) - 1 = α by ring,
    show 1 - (α + 1) = -α by ring] at h
end

/-! ### 5. Forward and Backward Euler Rational Step Multipliers and Error Bounds -/
section
/-- Rational single-step multiplier `1 - λ h` (`fwd = true`) or `(1 + λ h)⁻¹` (`fwd = false`). -/
def eulerRationalStep (fwd : Bool) (lam h : ℝ) : ℝ :=
  if fwd then 1 - lam * h else (1 + lam * h)⁻¹

theorem eulerRationalStep_def (fwd : Bool) (lam h : ℝ) :
    eulerRationalStep fwd lam h = if fwd then 1 - lam * h else (1 + lam * h)⁻¹ := (rfl)

@[simp, grind =] theorem eulerRationalStep_true (lam h : ℝ) :
    eulerRationalStep true lam h = 1 - lam * h := (rfl)

@[simp, grind =] theorem eulerRationalStep_false (lam h : ℝ) :
    eulerRationalStep false lam h = (1 + lam * h)⁻¹ := (rfl)

/-- Exponential decay rate factor `1` (`fwd = true`) or `(1 + max Cc 0)⁻¹` (`fwd = false`). -/
def eulerDecayRate (fwd : Bool) (Cc : ℝ) : ℝ := if fwd then 1 else (1 + max Cc 0)⁻¹

theorem eulerDecayRate_def (fwd : Bool) (Cc : ℝ) :
    eulerDecayRate fwd Cc = if fwd then 1 else (1 + max Cc 0)⁻¹ := (rfl)

@[simp, grind =] theorem eulerDecayRate_true (Cc : ℝ) : eulerDecayRate true Cc = 1 := (rfl)

@[simp, grind =] theorem eulerDecayRate_false (Cc : ℝ) :
    eulerDecayRate false Cc = (1 + max Cc 0)⁻¹ := (rfl)

theorem eulerDecayRate_pos (fwd : Bool) (Cc : ℝ) : 0 < eulerDecayRate fwd Cc := by
  cases fwd <;> [exact inv_pos.mpr (by linarith [le_max_right Cc 0]); exact zero_lt_one]

theorem eulerDecayRate_le_one (fwd : Bool) (Cc : ℝ) : eulerDecayRate fwd Cc ≤ 1 := by
  cases fwd <;> [exact inv_le_one_of_one_le₀ (by linarith [le_max_right Cc 0]); exact le_rfl]

/-- Index shift `0` (`fwd = true`) or `1` (`fwd = false`) in discrete Duhamel convolutions. -/
def eulerConvShift (fwd : Bool) : ℕ := if fwd then 0 else 1

theorem eulerConvShift_def (fwd : Bool) : eulerConvShift fwd = if fwd then 0 else 1 := (rfl)

@[simp, grind =] theorem eulerConvShift_true : eulerConvShift true = 0 := (rfl)

@[simp, grind =] theorem eulerConvShift_false : eulerConvShift false = 1 := (rfl)

theorem eulerRationalStep_nonneg {fwd : Bool} {lam h : ℝ} (hlam : 0 ≤ lam) (hh : 0 ≤ h)
    (hfwd : fwd = true → lam * h ≤ 1) : 0 ≤ eulerRationalStep fwd lam h := by
  cases fwd <;> [exact inv_nonneg.mpr (by nlinarith); exact sub_nonneg.mpr (hfwd rfl)]

theorem eulerRationalStep_le_one {fwd : Bool} {lam h : ℝ} (hlam : 0 ≤ lam) (hh : 0 ≤ h) :
    eulerRationalStep fwd lam h ≤ 1 := by
  cases fwd <;> [exact inv_le_one_of_one_le₀ (by nlinarith);
    (simp only [eulerRationalStep_true]; nlinarith)]

theorem eulerRationalStep_true_le_exp (lam h : ℝ) :
    eulerRationalStep true lam h ≤ Real.exp (-lam * h) := by
  simp only [eulerRationalStep_true]; linarith [Real.add_one_le_exp (-lam * h)]

theorem eulerRationalStep_le_exp_mul_exp {fwd : Bool} {lam h Cc : ℝ} (hlam : 0 ≤ lam)
    (hh : 0 ≤ h) (hCc : lam * h ≤ Cc) :
    eulerRationalStep fwd lam h ≤ Real.exp Cc * Real.exp (-lam * h) := by
  rw [← Real.exp_add]
  exact (eulerRationalStep_le_one hlam hh).trans (Real.one_le_exp (by linarith))

theorem eulerRationalStep_le_exp_decay {fwd : Bool} {lam h Cc : ℝ} (hlam : 0 ≤ lam) (hh : 0 ≤ h)
    (hCc : lam * h ≤ Cc) :
    eulerRationalStep fwd lam h ≤ Real.exp (-eulerDecayRate fwd Cc * lam * h) := by
  cases fwd
  · simp only [eulerRationalStep_false, eulerDecayRate_false]
    set x := lam * h; have hx : 0 ≤ x := mul_nonneg hlam hh
    have h1 : (1 + x)⁻¹ ≤ Real.exp (-(x / (1 + x))) := by
      have hexp := Real.add_one_le_exp (-(x / (1 + x)))
      rwa [show -(x / (1 + x)) + 1 = (1 + x)⁻¹ by
        field_simp [show 1 + x ≠ 0 by linarith]; ring] at hexp
    have h2 : x / (1 + max Cc 0) ≤ x / (1 + x) :=
      div_le_div_of_nonneg_left hx (by linarith) (by linarith [hCc.trans (le_max_left Cc 0)])
    exact h1.trans (Real.exp_le_exp.mpr ((neg_le_neg h2).trans_eq (by dsimp [x]; ring)))
  · simp only [eulerDecayRate_true, neg_one_mul]; exact eulerRationalStep_true_le_exp lam h

private lemma euler_one_step_abs_le {fwd : Bool} {x μ : ℝ} (hx : 0 ≤ x)
    (hfwd : fwd = true → x ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) :
    |Real.exp (-x) - eulerRationalStep fwd x 1| ≤ x ^ (1 + μ) := by
  have hlow : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have hhigh : Real.exp (-x) ≤ (1 + x)⁻¹ := by
    rw [Real.exp_neg]; exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp x])
  have hgap : (1 + x)⁻¹ - (1 - x) ≤ x ^ 2 := by
    rw [show (1 + x)⁻¹ - (1 - x) = x ^ 2 / (1 + x) by
      field_simp [show 1 + x ≠ 0 by linarith]; ring]
    exact div_le_self (sq_nonneg x) (by linarith)
  rcases le_or_gt x 1 with hx1 | hx1
  · have habs : |Real.exp (-x) - eulerRationalStep fwd x 1| ≤ x ^ 2 := by
      cases fwd <;> [rw [eulerRationalStep_false, mul_one, abs_of_nonpos (by linarith)];
        rw [eulerRationalStep_true, mul_one, abs_of_nonneg (by linarith)] ] <;> linarith
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · cases fwd <;> simp [Real.rpow_nonneg le_rfl (1 + μ)]
    · rw [← Real.rpow_two x] at habs
      exact habs.trans (Real.rpow_le_rpow_of_exponent_ge hx_pos hx1 (by linarith))
  · cases fwd
    · simp only [eulerRationalStep_false, mul_one]; rw [abs_of_nonpos (by linarith), neg_sub]
      exact (by linarith [Real.exp_pos (-x), inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1 + x)] :
        (1 + x)⁻¹ - Real.exp (-x) ≤ 1).trans (Real.one_le_rpow hx1.le (by linarith))
    · exfalso; linarith [hfwd rfl]

private lemma pow_sub_pow_abs_le {a b M : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (ha : a ≤ M)
    (hb : b ≤ M) : ∀ k : ℕ, |a ^ k - b ^ k| ≤ (k : ℝ) * M ^ (k - 1) * |a - b|
  | 0 => by simp
  | 1 => by simp
  | n + 2 => by
    have hM0 : 0 ≤ M := ha0.trans ha
    have ih := pow_sub_pow_abs_le ha0 hb0 ha hb (n + 1); simp only [Nat.add_sub_cancel] at ih ⊢
    rw [show a ^ (n + 2) - b ^ (n + 2) =
      a ^ (n + 1) * (a - b) + (a ^ (n + 1) - b ^ (n + 1)) * b by ring]
    have htri := (abs_add_le (a ^ (n + 1) * (a - b))
      ((a ^ (n + 1) - b ^ (n + 1)) * b)).trans_eq (by
        rw [abs_mul, abs_mul, abs_of_nonneg (pow_nonneg ha0 _), abs_of_nonneg hb0])
    exact htri.trans <| (add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha0 ha _)
      (abs_nonneg _)) (mul_le_mul ih hb hb0 (by positivity))).trans_eq (by push_cast; ring)

theorem eulerRationalStep_pow_sub_exp_abs_le {fwd : Bool} {lam h Cc μ : ℝ} (hlam : 0 ≤ lam)
    (hh : 0 ≤ h) (hCc : lam * h ≤ Cc) (hfwd : fwd = true → Cc ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (k : ℕ) :
    |Real.exp (-lam * ((k : ℝ) * h)) - eulerRationalStep fwd lam h ^ k| ≤
      lam ^ (1 + μ) * h ^ (1 + μ) * (k : ℝ) *
        Real.exp (-eulerDecayRate fwd Cc * lam * (((k - 1 : ℕ) : ℝ) * h)) := by
  set a := Real.exp (-lam * h); set b := eulerRationalStep fwd lam h
  have h1 : |a - b| ≤ lam ^ (1 + μ) * h ^ (1 + μ) := by
    have heq : eulerRationalStep fwd lam h = eulerRationalStep fwd (lam * h) 1 := by
      cases fwd <;> simp
    rw [← Real.mul_rpow hlam hh]
    simpa [a, b, heq, show -lam * h = -(lam * h) by ring] using
      euler_one_step_abs_le (mul_nonneg hlam hh) (fun h ↦ hCc.trans (hfwd h)) hμ0 hμ1
  rw [show Real.exp (-lam * ((k : ℝ) * h)) = a ^ k by rw [← Real.exp_nat_mul]; congr 1; ring]
  refine ((pow_sub_pow_abs_le (Real.exp_nonneg _)
      (eulerRationalStep_nonneg hlam hh fun h ↦ hCc.trans (hfwd h))
      (Real.exp_le_exp.mpr (by nlinarith [mul_nonneg hlam hh, eulerDecayRate_le_one fwd Cc]))
      (eulerRationalStep_le_exp_decay hlam hh hCc) k).trans
    (mul_le_mul_of_nonneg_left h1 (by positivity))).trans_eq ?_
  rw [← Real.exp_nat_mul, show ((k - 1 : ℕ) : ℝ) * (-eulerDecayRate fwd Cc * lam * h) =
    -eulerDecayRate fwd Cc * lam * (((k - 1 : ℕ) : ℝ) * h) by ring]; ring

theorem eulerRationalStep_true_pow_sub_exp_abs_le {lam h μ : ℝ} (hlam : 0 ≤ lam) (hh : 0 ≤ h)
    (hCc : lam * h ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (k : ℕ) :
    |Real.exp (-lam * ((k : ℝ) * h)) - eulerRationalStep true lam h ^ k| ≤
      lam ^ (1 + μ) * h ^ (1 + μ) * (k : ℝ) * Real.exp (-lam * (((k - 1 : ℕ) : ℝ) * h)) := by
  simpa only [eulerDecayRate_true, neg_one_mul] using
    eulerRationalStep_pow_sub_exp_abs_le (fwd := true) (Cc := 1) hlam hh hCc (fun _ ↦ le_rfl)
      hμ0 hμ1 k

/-- Explicit constant in `eulerRationalStep_weighted_init_error_le`. -/
def eulerWeightedInitConst (fwd : Bool) (Cc μ γ ρ : ℝ) (a : ℕ) : ℝ :=
  let c := eulerDecayRate fwd Cc; let κ := (a : ℝ) * c / 2
  let β := ((a : ℝ) - min (a : ℝ) (γ + ρ)) + (a : ℝ) * μ
  Real.exp (κ * max Cc 0) * κ ^ (-β) * (β * Real.exp (-1)) ^ β

theorem eulerRationalStep_weighted_init_error_le {fwd : Bool} {lam h Cc μ γ ρ : ℝ} {a k : ℕ}
    (hlam : 1 ≤ lam) (hh : 0 < h) (hCc : lam * h ≤ Cc) (hfwd : fwd = true → Cc ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hρ : 0 ≤ ρ) (ha : 1 ≤ a) (hk : 1 ≤ k) :
    |Real.exp (-lam * ((k : ℝ) * h)) - eulerRationalStep fwd lam h ^ k| ^ a *
        (1 + lam) ^ (-ρ) ≤
      eulerWeightedInitConst fwd Cc μ γ ρ a * h ^ ((a : ℝ) * μ) *
        ((k : ℝ) * h) ^ (min (a : ℝ) (γ + ρ) - (a : ℝ) * μ) *
          lam ^ (min ((a : ℝ) - ρ) γ) := by
  have hlam0 : 0 < lam := zero_lt_one.trans_le hlam
  set tk := (k : ℝ) * h; have htk0 : 0 < tk := mul_pos (by exact_mod_cast hk) hh
  set c := eulerDecayRate fwd Cc; have hc0 : 0 < c := eulerDecayRate_pos fwd Cc
  set κ := (a : ℝ) * c / 2; have ha0 : 0 < (a : ℝ) := by exact_mod_cast ha
  have hκ0 : 0 < κ := by dsimp [κ]; positivity
  set m1 := min (a : ℝ) (γ + ρ); set β := ((a : ℝ) - m1) + (a : ℝ) * μ
  have hβ : 0 ≤ β := by have := min_le_left (a : ℝ) (γ + ρ); nlinarith [mul_nonneg ha0.le hμ0]
  have hexp : Real.exp (-c * lam * (((k - 1 : ℕ) : ℝ) * h)) ≤
      Real.exp (c * max Cc 0 / 2) * Real.exp (-c * (lam * tk) / 2) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have hk_ineq : (k : ℝ) * (lam * h) / 2 - max Cc 0 / 2 ≤ ((k - 1 : ℕ) : ℝ) * (lam * h) := by
      rcases eq_or_lt_of_le hk with rfl | hk2
      · simp; linarith [hCc.trans (le_max_left Cc 0)]
      · have hk2' : (2 : ℝ) ≤ k := by exact_mod_cast hk2
        rw [Nat.cast_sub hk, Nat.cast_one]
        nlinarith [mul_nonneg hlam0.le hh.le, le_max_right Cc 0]
    have := mul_le_mul_of_nonneg_left hk_ineq hc0.le; dsimp [tk]; linarith
  have hpow_a : |Real.exp (-lam * tk) - eulerRationalStep fwd lam h ^ k| ^ a ≤
      Real.exp (κ * max Cc 0) * h ^ ((a : ℝ) * μ) * (lam * tk) ^ (a : ℝ) *
        lam ^ ((a : ℝ) * μ) * Real.exp (-κ * (lam * tk)) := by
    have hraw := eulerRationalStep_pow_sub_exp_abs_le hlam0.le hh.le hCc hfwd hμ0 hμ1 k
    rw [Real.rpow_add hlam0, Real.rpow_one, Real.rpow_add hh, Real.rpow_one] at hraw
    have hbase := (hraw.trans (mul_le_mul_of_nonneg_left hexp (by positivity))).trans_eq
      (by dsimp [tk]; ring : _ = Real.exp (c * max Cc 0 / 2) * h ^ μ * (lam * tk) *
        lam ^ μ * Real.exp (-c * (lam * tk) / 2))
    refine (pow_le_pow_left₀ (abs_nonneg _) hbase a).trans_eq ?_
    simp only [mul_pow, ← Real.rpow_natCast, ← Real.rpow_mul hh.le, ← Real.rpow_mul hlam0.le,
      mul_comm μ (a : ℝ), Real.mul_rpow hlam0.le htk0.le, ← Real.exp_mul]
    rw [show c * max Cc 0 / 2 * (a : ℝ) = κ * max Cc 0 by dsimp [κ]; ring,
      show -c * (lam * tk) / 2 * (a : ℝ) = -κ * (lam * tk) by dsimp [κ]; ring]
  have hfactor : (lam * tk) ^ (a : ℝ) * lam ^ ((a : ℝ) * μ) * lam ^ (-ρ) =
      (lam * tk) ^ β * tk ^ (m1 - (a : ℝ) * μ) * lam ^ (min ((a : ℝ) - ρ) γ) := by
    have hm1 : m1 - ρ = min ((a : ℝ) - ρ) γ := by
      dsimp [m1]; rw [← min_sub_sub_right, add_sub_cancel_right]
    rw [Real.mul_rpow hlam0.le htk0.le, Real.mul_rpow hlam0.le htk0.le, ← hm1]
    have hl : (a : ℝ) + (a : ℝ) * μ + -ρ = β + (m1 - ρ) := by dsimp [β]; ring
    have ht : (a : ℝ) = β + (m1 - (a : ℝ) * μ) := by dsimp [β]; ring
    calc lam ^ (a : ℝ) * tk ^ (a : ℝ) * lam ^ ((a : ℝ) * μ) * lam ^ (-ρ)
      _ = lam ^ ((a : ℝ) + (a : ℝ) * μ + -ρ) * tk ^ (a : ℝ) := by
          rw [Real.rpow_add hlam0, Real.rpow_add hlam0]; ring
      _ = (lam ^ β * tk ^ β) * tk ^ (m1 - (a : ℝ) * μ) * lam ^ (m1 - ρ) := by
          rw [hl, Real.rpow_add hlam0]; nth_rw 1 [ht]; rw [Real.rpow_add htk0]; ring
  have hpeak : (lam * tk) ^ β * Real.exp (-κ * (lam * tk)) ≤
      κ ^ (-β) * (β * Real.exp (-1)) ^ β := by
    rw [show lam * tk = κ⁻¹ * (κ * (lam * tk)) by field_simp [hκ0.ne'],
      Real.mul_rpow (inv_nonneg.mpr hκ0.le) (by positivity), Real.inv_rpow hκ0.le,
      Real.rpow_neg hκ0.le, show -κ * (κ⁻¹ * (κ * (lam * tk))) = -(κ * (lam * tk)) by
        field_simp [hκ0.ne'], mul_assoc]
    exact mul_le_mul_of_nonneg_left (rpow_mul_exp_neg_le (by positivity) hβ) (by positivity)
  have h1 := mul_le_mul hpow_a (Real.rpow_le_rpow_of_nonpos hlam0 (by linarith : lam ≤ 1 + lam)
    (neg_nonpos.mpr hρ)) (by positivity) (by positivity)
  rw [show Real.exp (κ * max Cc 0) * h ^ ((a : ℝ) * μ) * (lam * tk) ^ (a : ℝ) *
      lam ^ ((a : ℝ) * μ) * Real.exp (-κ * (lam * tk)) * lam ^ (-ρ) =
    Real.exp (κ * max Cc 0) * ((lam * tk) ^ (a : ℝ) * lam ^ ((a : ℝ) * μ) * lam ^ (-ρ)) *
      Real.exp (-κ * (lam * tk)) * h ^ ((a : ℝ) * μ) by ring, hfactor] at h1
  have h2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpeak
    (Real.exp_nonneg (κ * max Cc 0))) (by positivity :
    0 ≤ h ^ ((a : ℝ) * μ) * tk ^ (m1 - (a : ℝ) * μ) * lam ^ (min ((a : ℝ) - ρ) γ))
  dsimp only [eulerWeightedInitConst, c, κ, β, m1] at h1 h2 ⊢; linarith

private lemma exp_geom_bounds {y M : ℝ} (hy : 0 < y) (hM : y ≤ M) (k : ℕ) :
    let r := Real.exp (-y)
    (∑ m ∈ Finset.range k, r ^ m) ≤ (1 + M) / y ∧
      (∑ m ∈ Finset.range k, ((m + 1 : ℕ) : ℝ) * r ^ m) ≤ ((1 + M) / y) ^ 2 ∧
      (∑ m ∈ Finset.range k, ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m) ≤ 2 * ((1 + M) / y) ^ 3 := by
  set r := Real.exp (-y); have hr0 : 0 ≤ r := Real.exp_nonneg _
  have hpos : 0 < 1 - r := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hinv : (1 - r)⁻¹ ≤ (1 + M) / y := by
    have hexp : r ≤ (1 + y)⁻¹ := by
      rw [show r = (Real.exp y)⁻¹ from Real.exp_neg y]
      exact inv_anti₀ (by linarith) (by linarith [Real.add_one_le_exp y])
    have hlow : y / (1 + y) ≤ 1 - r := by
      rw [show y / (1 + y) = 1 - (1 + y)⁻¹ by field_simp [show 1 + y ≠ 0 by linarith]; ring]
      linarith
    exact ((inv_anti₀ (div_pos hy (by linarith)) hlow).trans_eq (inv_div _ _)).trans
      (div_le_div_of_nonneg_right (by linarith) hy.le)
  have h0 : ∀ n : ℕ, (∑ m ∈ Finset.range n, r ^ m) ≤ (1 - r)⁻¹ := fun n ↦
    ((le_div_iff₀' hpos).mpr (by rw [mul_comm, geom_sum_mul_neg]; linarith [pow_nonneg hr0 n])
      ).trans_eq ((div_eq_mul_inv 1 (1 - r)).trans (one_mul _))
  have h1 : ∀ n : ℕ, (∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℝ) * r ^ m) ≤ (1 - r)⁻¹ ^ 2 :=
    fun n ↦ by
    have hid : (1 - r) * (∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℝ) * r ^ m) =
        (∑ m ∈ Finset.range n, r ^ m) - (n : ℝ) * r ^ n := by
      induction n with | zero => simp | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, pow_succ]; push_cast; ring
    have hle1 : (1 - r) * (∑ m ∈ Finset.range n, ((m + 1 : ℕ) : ℝ) * r ^ m) ≤ (1 - r)⁻¹ := by
      have hnn : (0 : ℝ) ≤ (n : ℝ) * r ^ n := by positivity
      rw [hid]; linarith [h0 n]
    exact ((le_div_iff₀' hpos).mpr hle1).trans_eq (by rw [div_eq_mul_inv, sq])
  have h2 : (∑ m ∈ Finset.range k, ((m + 1 : ℕ) : ℝ) ^ 2 * r ^ m) ≤ 2 * (1 - r)⁻¹ ^ 3 := by
    have hid2 : (1 - r) * (∑ m ∈ Finset.range k, ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * r ^ m) =
        2 * (∑ m ∈ Finset.range k, ((m + 1 : ℕ) : ℝ) * r ^ m) -
          (k : ℝ) * ((k + 1 : ℕ) : ℝ) * r ^ k := by
      induction k with | zero => simp | succ n ih =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, ih, pow_succ]; push_cast; ring
    have hdom := Finset.sum_le_sum fun m (_ : m ∈ Finset.range k) ↦ mul_le_mul_of_nonneg_right
      (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) m] :
        ((m + 1 : ℕ) : ℝ) ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ)) (pow_nonneg hr0 m)
    have hle2 : (1 - r) * (∑ m ∈ Finset.range k,
        ((m + 1 : ℕ) : ℝ) * ((m + 2 : ℕ) : ℝ) * r ^ m) ≤ 2 * (1 - r)⁻¹ ^ 2 := by
      have hnn2 : (0 : ℝ) ≤ (k : ℝ) * ((k + 1 : ℕ) : ℝ) * r ^ k := by positivity
      rw [hid2]; linarith [h1 k]
    exact hdom.trans (((le_div_iff₀' hpos).mpr hle2).trans_eq (by rw [div_eq_mul_inv]; ring))
  refine ⟨(h0 k).trans hinv, (h1 k).trans (pow_le_pow_left₀ (by positivity) hinv 2),
    h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv 3) (by norm_num))⟩

private lemma euler_conv_pointwise_abs_le {fwd : Bool} {lam h Cc μ s : ℝ} {k j : ℕ}
    (hlam : 0 < lam) (hh : 0 < h) (hCc : lam * h ≤ Cc) (hfwd : fwd = true → Cc ≤ 1)
    (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1) (hj1 : 1 ≤ j) (hjk : j ≤ k)
    (hs : s ∈ Icc (((j - 1 : ℕ) : ℝ) * h) ((j : ℝ) * h)) :
    |Real.exp (-lam * ((k : ℝ) * h - s)) -
        eulerRationalStep fwd lam h ^ (k - j + eulerConvShift fwd)| ≤
      (lam * h) ^ μ * (Real.exp (-lam * h)) ^ (k - j) +
        Real.exp (eulerDecayRate fwd Cc * max Cc 0) * (((k - j + 1 : ℕ) : ℝ)) *
          (lam * h) ^ (1 + μ) * (Real.exp (-eulerDecayRate fwd Cc * lam * h)) ^ (k - j) := by
  set m : ℕ := k - j; set n : ℕ := m + eulerConvShift fwd
  have hm_eq : (m : ℝ) = (k : ℝ) - j := Nat.cast_sub hjk
  have hs1 : (m : ℝ) * h ≤ (k : ℝ) * h - s := by rw [hm_eq]; nlinarith [hs.2]
  have hs2 : (k : ℝ) * h - s ≤ ((m + 1 : ℕ) : ℝ) * h := by
    have := hs.1; rw [Nat.cast_sub hj1, Nat.cast_one] at this; push_cast; rw [hm_eq]; nlinarith
  have hn1 : (m : ℝ) * h ≤ (n : ℝ) * h := by
    dsimp [n]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) (eulerConvShift fwd)]
  have hshift : eulerConvShift fwd ≤ 1 := by cases fwd <;> simp
  have hn2 : (n : ℝ) * h ≤ ((m + 1 : ℕ) : ℝ) * h :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.add_le_add_left hshift m) hh.le
  set a := lam * ((k : ℝ) * h - s); set b := lam * ((n : ℝ) * h)
  have hI1 : |Real.exp (-a) - Real.exp (-b)| ≤ (lam * h) ^ μ * (Real.exp (-lam * h)) ^ m := by
    have hdiff : |a - b| ≤ lam * h := by
      have h1 : -(h : ℝ) ≤ ((k : ℝ) * h - s) - (n : ℝ) * h := by push_cast at hs2 hn2 ⊢; linarith
      have h2 : ((k : ℝ) * h - s) - (n : ℝ) * h ≤ h := by push_cast at hs2 hn2 ⊢; linarith
      rw [show a - b = lam * (((k : ℝ) * h - s) - (n : ℝ) * h) by dsimp [a, b]; ring]
      exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    have hexp : |Real.exp (-a) - Real.exp (-b)| ≤
        Real.exp (-min a b) * (1 - Real.exp (-|a - b|)) := by
      rcases le_total a b with hab | hab
      · rw [min_eq_left hab, abs_of_nonpos (sub_nonpos.mpr hab), neg_sub,
          abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hab)))]
        linarith [show Real.exp (-a) * Real.exp (-(b - a)) = Real.exp (-b) by
          rw [← Real.exp_add]; congr 1; ring]
      · rw [min_eq_right hab, abs_of_nonneg (sub_nonneg.mpr hab),
          abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr (neg_le_neg hab))), neg_sub]
        linarith [show Real.exp (-b) * Real.exp (-(a - b)) = Real.exp (-a) by
          rw [← Real.exp_add]; congr 1; ring]
    rw [mul_comm _ ((Real.exp (-lam * h)) ^ m), show (Real.exp (-lam * h)) ^ m =
      Real.exp (-lam * ((m : ℝ) * h)) by rw [← Real.exp_nat_mul]; congr 1; ring]
    exact hexp.trans (mul_le_mul (Real.exp_le_exp.mpr (by
        linarith [le_min (mul_le_mul_of_nonneg_left hs1 hlam.le)
          (mul_le_mul_of_nonneg_left hn1 hlam.le)]))
      ((one_sub_exp_neg_rpow_le (abs_nonneg _) hμ0 hμ1).trans
        (Real.rpow_le_rpow (abs_nonneg _) hdiff hμ0))
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith [abs_nonneg (a - b)])))
      (Real.exp_nonneg _))
  set c := eulerDecayRate fwd Cc; have hc0 : 0 < c := eulerDecayRate_pos fwd Cc
  have hI2 : |Real.exp (-b) - eulerRationalStep fwd lam h ^ n| ≤ Real.exp (c * max Cc 0) *
      (((m + 1 : ℕ) : ℝ)) * (lam * h) ^ (1 + μ) * (Real.exp (-c * lam * h)) ^ m := by
    have hstep := eulerRationalStep_pow_sub_exp_abs_le hlam.le hh.le hCc hfwd hμ0 hμ1 n
    rw [← Real.mul_rpow hlam.le hh.le, show -lam * ((n : ℝ) * h) = -b by dsimp [b]; ring] at hstep
    rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
    · rw [hn0, Nat.cast_zero, mul_zero, zero_mul] at hstep
      rw [hn0, le_antisymm hstep (abs_nonneg _)]; positivity
    · have hexp_m : Real.exp (-c * lam * (((n - 1 : ℕ) : ℝ) * h)) ≤
          Real.exp (c * max Cc 0) * (Real.exp (-c * lam * h)) ^ m := by
        rw [← Real.exp_nat_mul, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hnm : (m : ℝ) - 1 ≤ ((n - 1 : ℕ) : ℝ) := by
          rw [Nat.cast_sub hn_pos, Nat.cast_one]
          linarith [show (m : ℝ) ≤ n by exact_mod_cast (by dsimp [n]; omega : m ≤ n)]
        have hMc := mul_le_mul_of_nonneg_left (hCc.trans (le_max_left Cc 0)) hc0.le
        have hmul := mul_le_mul_of_nonneg_left hnm (mul_nonneg hc0.le (mul_nonneg hlam.le hh.le))
        nlinarith
      have hn_le : (n : ℝ) ≤ ((m + 1 : ℕ) : ℝ) := by
        exact_mod_cast show n ≤ m + 1 by dsimp [n]; omega
      exact (hstep.trans (mul_le_mul (mul_le_mul_of_nonneg_left hn_le (by positivity))
        hexp_m (Real.exp_nonneg _) (by positivity))).trans_eq (by ring)
  rw [show -lam * ((k : ℝ) * h - s) = -a by dsimp [a]; ring,
    show Real.exp (-a) - eulerRationalStep fwd lam h ^ n =
      (Real.exp (-a) - Real.exp (-b)) + (Real.exp (-b) - eulerRationalStep fwd lam h ^ n) by ring]
  exact (abs_add_le _ _).trans (add_le_add hI1 hI2)

private lemma conv_sum_bound {k : ℕ} {f g₂ : ℕ → ℝ} {a₁ a₂ r₁ r₂ C₁ C₂ h : ℝ}
    (hh : 0 < h) (ha₁ : 0 ≤ a₁) (ha₂ : 0 ≤ a₂) (hg₁ : (∑ m ∈ Finset.range k, r₁ ^ m) ≤ C₁)
    (hg₂ : (∑ m ∈ Finset.range k, g₂ m * r₂ ^ m) ≤ C₂)
    (hpt : ∀ j ∈ Finset.Icc 1 k,
      f j ≤ h * (a₁ * r₁ ^ (k - j) + a₂ * (g₂ (k - j) * r₂ ^ (k - j)))) :
    (∑ j ∈ Finset.Icc 1 k, f j) ≤ (h * a₁) * C₁ + (h * a₂) * C₂ := by
  have h1 : ∀ j ∈ Finset.Icc 1 k,
      f j ≤ (h * a₁) * r₁ ^ (k - j) + (h * a₂) * (g₂ (k - j) * r₂ ^ (k - j)) :=
    fun j hj ↦ (hpt j hj).trans_eq (by ring)
  refine ((Finset.sum_le_sum h1).trans_eq ?_).trans
    (add_le_add (mul_le_mul_of_nonneg_left hg₁ (mul_nonneg hh.le ha₁))
      (mul_le_mul_of_nonneg_left hg₂ (mul_nonneg hh.le ha₂)))
  have hbij : (∑ j ∈ Finset.Icc 1 k,
        ((h * a₁) * r₁ ^ (k - j) + (h * a₂) * (g₂ (k - j) * r₂ ^ (k - j)))) =
      ∑ m ∈ Finset.range k, ((h * a₁) * r₁ ^ m + (h * a₂) * (g₂ m * r₂ ^ m)) :=
    Finset.sum_bij (fun j _ ↦ k - j)
      (fun j hj ↦ Finset.mem_range.mpr (by rw [Finset.mem_Icc] at hj; omega))
      (fun j₁ hj₁ j₂ hj₂ hEq ↦ by rw [Finset.mem_Icc] at hj₁ hj₂; omega)
      (fun m hm ↦ ⟨k - m, Finset.mem_Icc.mpr ⟨by rw [Finset.mem_range] at hm; omega,
        by rw [Finset.mem_range] at hm; omega⟩, by rw [Finset.mem_range] at hm; omega⟩)
      (fun _ _ ↦ rfl)
  rw [hbij, Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]

private lemma integral_Icc_sub_le {h B : ℝ} {j : ℕ} (hh : 0 < h) (hj : 1 ≤ j)
    {φ : ℝ → ℝ} (hcont : Continuous φ)
    (hpt : ∀ s ∈ Icc (((j - 1 : ℕ) : ℝ) * h) ((j : ℝ) * h), φ s ≤ B) :
    (∫ s in (((j - 1 : ℕ) : ℝ) * h)..((j : ℝ) * h), φ s) ≤ h * B := by
  have hab_eq : (j : ℝ) * h - ((j - 1 : ℕ) : ℝ) * h = h := by
    rw [Nat.cast_sub hj, Nat.cast_one]; ring
  have hint := intervalIntegral.integral_mono_on (by linarith) (hcont.intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume)) hpt
  rwa [intervalIntegral.integral_const, smul_eq_mul, hab_eq] at hint

/-- Explicit constant in `eulerRationalStep_conv_l2_error_le`. -/
def eulerConvL2Const (fwd : Bool) (Cc : ℝ) : ℝ :=
  let c := eulerDecayRate fwd Cc; let M := max Cc 0
  (1 + 2 * M) + 4 * Real.exp (2 * c * M) * ((1 + 2 * c * M) / (2 * c)) ^ 3

theorem eulerRationalStep_conv_l2_error_le {fwd : Bool} {lam h Cc μ : ℝ} (hlam : 0 < lam)
    (hh : 0 < h) (hCc : lam * h ≤ Cc) (hfwd : fwd = true → Cc ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (k : ℕ) :
    (∑ j ∈ Finset.Icc 1 k,
        ∫ s in (((j - 1 : ℕ) : ℝ) * h)..((j : ℝ) * h),
          (Real.exp (-lam * ((k : ℝ) * h - s)) -
            eulerRationalStep fwd lam h ^ (k - j + eulerConvShift fwd)) ^ 2) ≤
      eulerConvL2Const fwd Cc * lam ^ (2 * μ - 1) * h ^ (2 * μ) := by
  set c := eulerDecayRate fwd Cc; have hc0 : 0 < c := eulerDecayRate_pos fwd Cc
  set M := max Cc 0; have hxh : 0 < lam * h := mul_pos hlam hh
  set r1 := Real.exp (-(2 * (lam * h))); set r2 := Real.exp (-(2 * c * (lam * h)))
  have hsum := conv_sum_bound hh (by positivity : 0 ≤ 2 * (lam * h) ^ (2 * μ))
    (by positivity : 0 ≤ 2 * Real.exp (2 * c * M) * (lam * h) ^ (2 + 2 * μ))
    (exp_geom_bounds (by linarith) (by linarith [hCc.trans (le_max_left Cc 0)] :
      2 * (lam * h) ≤ 2 * M) k).1
    (exp_geom_bounds (by positivity) (by nlinarith [hCc.trans (le_max_left Cc 0)] :
      2 * c * (lam * h) ≤ 2 * c * M) k).2.2
    (f := fun j ↦ ∫ s in (((j - 1 : ℕ) : ℝ) * h)..((j : ℝ) * h),
      (Real.exp (-lam * ((k : ℝ) * h - s)) -
        eulerRationalStep fwd lam h ^ (k - j + eulerConvShift fwd)) ^ 2)
    (g₂ := fun m ↦ ((m + 1 : ℕ) : ℝ) ^ 2) fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      refine (integral_Icc_sub_le hh hj.1 (by fun_prop) (B := 2 * (lam * h) ^ (2 * μ) *
        r1 ^ (k - j) + 2 * Real.exp (2 * c * M) * (lam * h) ^ (2 + 2 * μ) *
          ((((k - j + 1 : ℕ) : ℝ) ^ 2) * r2 ^ (k - j))) fun s hs ↦ ?_).trans_eq (by ring)
      set X := (lam * h) ^ μ * (Real.exp (-lam * h)) ^ (k - j)
      set Y := Real.exp (c * M) * (((k - j + 1 : ℕ) : ℝ)) *
        (lam * h) ^ (1 + μ) * (Real.exp (-c * lam * h)) ^ (k - j)
      have h1 := pow_le_pow_left₀ (abs_nonneg _)
        (euler_conv_pointwise_abs_le hlam hh hCc hfwd hμ0 hμ1 hj.1 hj.2 hs) 2
      rw [sq_abs] at h1
      have hX2 : X ^ 2 = (lam * h) ^ (2 * μ) * r1 ^ (k - j) := by
        dsimp [X, r1]; rw [mul_pow, ← Real.rpow_two ((lam * h) ^ μ), ← Real.rpow_mul hxh.le,
          mul_comm μ 2, ← pow_mul, mul_comm (k - j) 2, pow_mul, ← Real.exp_nat_mul]
        congr 3; push_cast; ring
      have hY2 : Y ^ 2 = Real.exp (2 * c * M) * (((k - j + 1 : ℕ) : ℝ) ^ 2) *
          (lam * h) ^ (2 + 2 * μ) * r2 ^ (k - j) := by
        dsimp [Y, r2]; rw [mul_pow, mul_pow, mul_pow, ← Real.exp_nat_mul,
          ← Real.rpow_two ((lam * h) ^ (1 + μ)), ← Real.rpow_mul hxh.le,
          show (1 + μ) * 2 = 2 + 2 * μ by ring, ← pow_mul (Real.exp (-c * lam * h)),
          mul_comm (k - j) 2, pow_mul, ← Real.exp_nat_mul]
        simp only [Nat.cast_ofNat, mul_assoc]; ring_nf
      linarith [sq_nonneg (X - Y), h1, hX2, hY2]
  refine hsum.trans_eq ?_
  rw [Real.mul_rpow hlam.le hh.le, Real.mul_rpow hlam.le hh.le,
    show lam ^ (2 * μ) = lam ^ (2 * μ - 1) * lam by rw [← Real.rpow_add_one hlam.ne',
      sub_add_cancel],
    show lam ^ (2 + 2 * μ) = lam ^ (2 * μ - 1) * lam ^ (3 : ℝ) by
      rw [← Real.rpow_add hlam]; congr 1; ring,
    show h ^ (2 + 2 * μ) = h ^ (2 * μ) * h ^ (2 : ℝ) by
      rw [← Real.rpow_add hh]; congr 1; ring, Real.rpow_ofNat, Real.rpow_two]
  dsimp [eulerConvL2Const, c, M]; field_simp [hc0.ne', hlam.ne', hh.ne']; ring

/-- Explicit constant in `eulerRationalStep_conv_l1_error_le`. -/
def eulerConvL1Const (fwd : Bool) (Cc : ℝ) (a : ℕ) : ℝ :=
  let c := eulerDecayRate fwd Cc; let M := max Cc 0
  (a : ℝ) * ((1 + M) + Real.exp (c * M) * ((1 + c * M) / c) ^ 2)

theorem eulerRationalStep_conv_l1_error_le {fwd : Bool} {lam h Cc μ : ℝ} (hlam : 0 < lam)
    (hh : 0 < h) (hCc : lam * h ≤ Cc) (hfwd : fwd = true → Cc ≤ 1) (hμ0 : 0 ≤ μ) (hμ1 : μ ≤ 1)
    (a k : ℕ) :
    |∑ j ∈ Finset.Icc 1 k,
        ∫ s in (((j - 1 : ℕ) : ℝ) * h)..((j : ℝ) * h),
          (Real.exp (-(a : ℝ) * lam * ((k : ℝ) * h - s)) -
            eulerRationalStep fwd lam h ^ (a * (k - j + eulerConvShift fwd)))| ≤
      eulerConvL1Const fwd Cc a * lam ^ (μ - 1) * h ^ μ := by
  set c := eulerDecayRate fwd Cc; have hc0 : 0 < c := eulerDecayRate_pos fwd Cc
  set M := max Cc 0; have hxh : 0 < lam * h := mul_pos hlam hh
  set r1 := Real.exp (-(lam * h)); set r2 := Real.exp (-(c * (lam * h)))
  have hsum := (Finset.abs_sum_le_sum_abs _ _).trans <| conv_sum_bound hh
    (by positivity : 0 ≤ (a : ℝ) * (lam * h) ^ μ)
    (by positivity : 0 ≤ (a : ℝ) * Real.exp (c * M) * (lam * h) ^ (1 + μ))
    (exp_geom_bounds hxh (hCc.trans (le_max_left Cc 0)) k).1
    (exp_geom_bounds (by positivity)
      (by nlinarith [hCc.trans (le_max_left Cc 0)] : c * (lam * h) ≤ c * M) k).2.1
    (f := fun j ↦ |∫ s in (((j - 1 : ℕ) : ℝ) * h)..((j : ℝ) * h),
      (Real.exp (-(a : ℝ) * lam * ((k : ℝ) * h - s)) -
        eulerRationalStep fwd lam h ^ (a * (k - j + eulerConvShift fwd)))|)
    (g₂ := fun m ↦ ((m + 1 : ℕ) : ℝ)) fun j hj ↦ by
      rw [Finset.mem_Icc] at hj
      have hpt : ∀ s ∈ Icc (((j - 1 : ℕ) : ℝ) * h) ((j : ℝ) * h),
          |Real.exp (-(a : ℝ) * lam * ((k : ℝ) * h - s)) -
            eulerRationalStep fwd lam h ^ (a * (k - j + eulerConvShift fwd))| ≤
          (a : ℝ) * (lam * h) ^ μ * r1 ^ (k - j) + (a : ℝ) * Real.exp (c * M) *
            (((k - j + 1 : ℕ) : ℝ)) * (lam * h) ^ (1 + μ) * r2 ^ (k - j) := fun s hs ↦ by
        have hs_le_tk : s ≤ (k : ℝ) * h :=
          hs.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hj.2) hh.le)
        set x := Real.exp (-lam * ((k : ℝ) * h - s))
        set y := eulerRationalStep fwd lam h ^ (k - j + eulerConvShift fwd)
        rw [show Real.exp (-(a : ℝ) * lam * ((k : ℝ) * h - s)) = x ^ a by
            rw [← Real.exp_nat_mul]; congr 1; ring,
          show eulerRationalStep fwd lam h ^ (a * (k - j + eulerConvShift fwd)) = y ^ a by
            rw [mul_comm, pow_mul] ]
        have hpow_diff : |x ^ a - y ^ a| ≤ (a : ℝ) * |x - y| := by
          simpa only [one_pow, mul_one] using pow_sub_pow_abs_le (Real.exp_nonneg _)
            (pow_nonneg (eulerRationalStep_nonneg hlam.le hh.le fun h ↦ hCc.trans (hfwd h)) _)
            (Real.exp_le_one_iff.mpr (by nlinarith)) (pow_le_one₀
              (eulerRationalStep_nonneg hlam.le hh.le fun h ↦ hCc.trans (hfwd h))
              (eulerRationalStep_le_one hlam.le hh.le)) a
        have habs := euler_conv_pointwise_abs_le hlam hh hCc hfwd hμ0 hμ1 hj.1 hj.2 hs
        rw [show Real.exp (-lam * h) = r1 by dsimp [r1]; congr 1; ring,
          show Real.exp (-c * lam * h) = r2 by dsimp [r2]; congr 1; ring] at habs
        exact (hpow_diff.trans (mul_le_mul_of_nonneg_left habs (Nat.cast_nonneg a))).trans_eq
          (by ring)
      have hab : ((j - 1 : ℕ) : ℝ) * h ≤ (j : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le j 1) hh.le
      exact ((intervalIntegral.abs_integral_le_integral_abs (μ := volume) hab).trans
        (integral_Icc_sub_le hh hj.1 (by fun_prop) hpt)).trans_eq (by ring)
  refine hsum.trans_eq ?_
  rw [Real.mul_rpow hlam.le hh.le, Real.mul_rpow hlam.le hh.le,
    show lam ^ μ = lam ^ (μ - 1) * lam by rw [← Real.rpow_add_one hlam.ne', sub_add_cancel],
    show lam ^ (1 + μ) = lam ^ (μ - 1) * lam ^ (2 : ℝ) by
      rw [← Real.rpow_add hlam]; congr 1; ring,
    show h ^ (1 + μ) = h ^ μ * h by rw [add_comm, Real.rpow_add_one hh.ne'], Real.rpow_two]
  dsimp [eulerConvL1Const, c, M]; field_simp [hc0.ne', hlam.ne', hh.ne']
end

/-! ### 6. Concrete Non-Vacuity and Eigenvalue Witnesses on `S²` -/
section
theorem nontrivial_sphereSobolevSpace_two (s : ℝ) : Nontrivial (SphereSobolevSpace 2 s) := by
  let idx0 : TauCeti.Mostow.SphereHarmonicIdx 2 := ⟨0, ⟨0, by simp⟩⟩
  refine ⟨⟨0, WeightedHilbertScale.mode idx0, fun h ↦ ?_⟩⟩
  have hnorm : ‖WeightedHilbertScale.mode (weight := sphereBesselWeight 2)
      (hpos := sphereBesselWeight_pos 2) (p := s) idx0‖ = 1 := by
    rw [WeightedHilbertScale.norm_mode, sphereBesselWeight_zero_deg rfl, Real.one_rpow]
  rw [← h, norm_zero] at hnorm; norm_num at hnorm

@[simp, grind =] theorem sphereBesselWeight_two_deg_one_zero :
    sphereBesselWeight 2 ⟨1, ⟨0, by simp⟩⟩ = Real.sqrt 3 := by
  rw [sphereBesselWeight_def, TauCeti.Mostow.sphereEigenvalue_one]; norm_num
end

end InnerProductSpace
