/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Constructions.HaarToSphere

import TauCeti.Analysis.InnerProductSpace.Orthonormal.Coordinates
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.MeasureTheory.Integral.Gamma

/-!
# Spherical Inner-Product Moments and Dimension-Ratio Asymptotics

Let `E` be a nontrivial finite-dimensional real inner product space of dimension `d`. This file
defines the normalized spherical absolute inner-product moment factor
`PaperLib.MeasureTheory.sphericalInnerMomentFactor` and its rescaled reciprocal ratio
`PaperLib.MeasureTheory.sphericalDimRatio`, proves John's spherical moment formula for
`∫ ξ : Metric.sphere (0 : E) 1, |⟪(ξ : E), v⟫_ℝ| ^ r ∂(volume : Measure E).toSphere` across all
exponents `-1 < r`, deduces the normalized unit-sphere average identity, and establishes the
large-dimension limit of `PaperLib.MeasureTheory.sphericalDimRatio N r` as `N → ∞`.

## Main definitions

* `PaperLib.MeasureTheory.sphericalInnerMomentFactor`: the normalized spherical inner-product moment
  factor `Γ((r + 1) / 2) * Γ(N / 2) / (√π * Γ((N + r) / 2))`.
* `PaperLib.MeasureTheory.sphericalDimRatio`: the dimension-normalized spherical moment ratio
  `√π * Γ((N + r) / 2) / (N ^ (r / 2) * Γ((r + 1) / 2) * Γ(N / 2))`.

## Main results

* `PaperLib.MeasureTheory.sphericalDimRatio_mul_sphericalInnerMomentFactor`,
  `PaperLib.MeasureTheory.sphericalDimRatio_one_left`,
  `PaperLib.MeasureTheory.sphericalDimRatio_zero_right`,
  `PaperLib.MeasureTheory.sphericalDimRatio_two_right`: positivity, reciprocity, and exact
  evaluations of the spherical moment ratios.
* `PaperLib.MeasureTheory.integrable_toSphere_abs_inner_rpow`,
  `PaperLib.MeasureTheory.integral_toSphere_abs_inner_rpow_of_gt_neg_one`,
  `PaperLib.MeasureTheory.integral_toSphere_abs_inner_rpow_div_univ`: integrability and exact Gamma
  evaluation of `ξ ↦ |⟪(ξ : E), v⟫_ℝ| ^ r` on the unit sphere for `-1 < r`.
* `PaperLib.MeasureTheory.tendsto_sphericalDimRatio_atTop`,
  `PaperLib.MeasureTheory.tendsto_rpow_mul_sphericalInnerMomentFactor_atTop`: asymptotic convergence
  of `PaperLib.MeasureTheory.sphericalDimRatio N r` to `√π / (2 ^ (r / 2) * Γ((r + 1) / 2))` as
  `N → ∞`.

## References

* T. Figiel, J. Lindenstrauss, and V. D. Milman, *The dimension of almost spherical sections of
  convex bodies*, Acta Mathematica 139 (1977), 53–94. DOI: `10.1007/bf02392234`.
* J. Lindenstrauss and A. Pełczyński, *Absolutely summing operators in L_p-spaces and their
  applications*, Studia Mathematica 29 (1968), 275–326. DOI: `10.4064/sm-29-3-275-326`.
* G. Pisier, *The Volume of Convex Bodies and Banach Space Geometry*, Cambridge University Press,
  1989. DOI: `10.1017/cbo9780511662454`.
* F. Albiac and N. J. Kalton, *Topics in Banach Space Theory*, 2nd ed., Springer, 2016.
  DOI: `10.1007/978-3-319-31557-7`.
-/

public section

noncomputable section

open Asymptotics Filter Metric Set
open scoped InnerProductSpace Topology

namespace PaperLib

namespace MeasureTheory

open _root_.MeasureTheory

/-! ### Section 1: Spherical moment factors and dimension-normalized ratios -/

/-- Normalized spherical absolute inner-product moment factor in ambient dimension `N`:
`Γ((r + 1) / 2) * Γ(N / 2) / (√π * Γ((N + r) / 2))`. -/
def sphericalInnerMomentFactor (N : ℕ) (r : ℝ) : ℝ :=
  Real.Gamma ((r + 1) / 2) * Real.Gamma ((N : ℝ) / 2) /
    (√Real.pi * Real.Gamma (((N : ℝ) + r) / 2))

/-- Definitional unfolding of `PaperLib.MeasureTheory.sphericalInnerMomentFactor`. -/
theorem sphericalInnerMomentFactor_def (N : ℕ) (r : ℝ) :
    sphericalInnerMomentFactor N r =
      Real.Gamma ((r + 1) / 2) * Real.Gamma ((N : ℝ) / 2) /
        (√Real.pi * Real.Gamma (((N : ℝ) + r) / 2)) := by
  rfl

/-- Dimension-normalized spherical moment ratio in ambient dimension `N`:
`√π * Γ((N + r) / 2) / (N ^ (r / 2) * Γ((r + 1) / 2) * Γ(N / 2))`. -/
def sphericalDimRatio (N : ℕ) (r : ℝ) : ℝ :=
  √Real.pi * Real.Gamma (((N : ℝ) + r) / 2) /
    ((N : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2) * Real.Gamma ((N : ℝ) / 2))

/-- Definitional unfolding of `PaperLib.MeasureTheory.sphericalDimRatio`. -/
theorem sphericalDimRatio_def (N : ℕ) (r : ℝ) :
    sphericalDimRatio N r =
      √Real.pi * Real.Gamma (((N : ℝ) + r) / 2) /
        ((N : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2) * Real.Gamma ((N : ℝ) / 2)) := by
  rfl

/-- For `1 ≤ N` and `-1 < r`, `sphericalInnerMomentFactor N r` is strictly positive. -/
theorem sphericalInnerMomentFactor_pos {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : -1 < r) :
    0 < sphericalInnerMomentFactor N r := by
  rw [sphericalInnerMomentFactor_def]
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_pos
    (mul_pos (Real.Gamma_pos_of_pos (by linarith)) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith)))

/-- For `1 ≤ N` and `-1 < r`, `sphericalDimRatio N r` is strictly positive. -/
theorem sphericalDimRatio_pos {N : ℕ} (hN : 1 ≤ N) {r : ℝ} (hr : -1 < r) :
    0 < sphericalDimRatio N r := by
  rw [sphericalDimRatio_def]
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  exact div_pos
    (mul_pos (Real.sqrt_pos.mpr Real.pi_pos) (Real.Gamma_pos_of_pos (by linarith)))
    (mul_pos (mul_pos (Real.rpow_pos_of_pos (by linarith) _)
      (Real.Gamma_pos_of_pos (by linarith))) (Real.Gamma_pos_of_pos (by linarith)))

/-- Reciprocal relation between `sphericalDimRatio` and `sphericalInnerMomentFactor`:
for `1 ≤ N` and `-1 < r`, their product equals `(N : ℝ) ^ (-r / 2)`. -/
theorem sphericalDimRatio_mul_sphericalInnerMomentFactor {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr : -1 < r) :
    sphericalDimRatio N r * sphericalInnerMomentFactor N r = (N : ℝ) ^ (-r / 2) := by
  rw [sphericalDimRatio_def, sphericalInnerMomentFactor_def]
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hΓr : (Real.Gamma ((r + 1) / 2)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓN : (Real.Gamma ((N : ℝ) / 2)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hΓNr : (Real.Gamma (((N : ℝ) + r) / 2)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  have hpow : (N : ℝ) ^ (r / 2) ≠ 0 := (Real.rpow_pos_of_pos (by linarith) _).ne'
  rw [show -r / 2 = -(r / 2) by ring, Real.rpow_neg (Nat.cast_nonneg N)]
  field_simp

/-- Commuted reciprocal relation between `sphericalInnerMomentFactor` and `sphericalDimRatio`. -/
theorem sphericalInnerMomentFactor_mul_sphericalDimRatio {N : ℕ} (hN : 1 ≤ N)
    {r : ℝ} (hr : -1 < r) :
    sphericalInnerMomentFactor N r * sphericalDimRatio N r = (N : ℝ) ^ (-r / 2) := by
  rw [mul_comm, sphericalDimRatio_mul_sphericalInnerMomentFactor hN hr]

/-- In dimension `N = 1`, `sphericalDimRatio 1 r = 1` for every `-1 < r`. -/
@[simp, grind =]
theorem sphericalDimRatio_one_left {r : ℝ} (hr : -1 < r) :
    sphericalDimRatio 1 r = 1 := by
  rw [sphericalDimRatio_def]
  have hΓr : Real.Gamma ((r + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [Nat.cast_one, Real.one_rpow, one_mul, Real.Gamma_one_half_eq,
    show (1 + r) / 2 = (r + 1) / 2 by ring]
  field_simp

/-- At exponent `r = 0`, `sphericalDimRatio N 0 = 1` for every `1 ≤ N`. -/
@[simp, grind =]
theorem sphericalDimRatio_zero_right {N : ℕ} (hN : 1 ≤ N) :
    sphericalDimRatio N 0 = 1 := by
  rw [sphericalDimRatio_def]
  have hN_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hΓN : Real.Gamma ((N : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [zero_div, Real.rpow_zero, one_mul, zero_add, add_zero, Real.Gamma_one_half_eq]
  field_simp

/-- At exponent `r = 2`, `sphericalDimRatio N 2 = 1` for every `1 ≤ N`. -/
@[simp, grind =]
theorem sphericalDimRatio_two_right {N : ℕ} (hN : 1 ≤ N) :
    sphericalDimRatio N 2 = 1 := by
  rw [sphericalDimRatio_def]
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN2_ne : (N : ℝ) / 2 ≠ 0 := (half_pos hN_pos).ne'
  have hΓN : Real.Gamma ((N : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (half_pos hN_pos)).ne'
  have hsqrt : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [div_self two_ne_zero, Real.rpow_one,
    show ((N : ℝ) + 2) / 2 = (N : ℝ) / 2 + 1 by ring, Real.Gamma_add_one hN2_ne,
    show ((2 : ℝ) + 1) / 2 = 1 / 2 + 1 by ring, Real.Gamma_add_one (by norm_num),
    Real.Gamma_one_half_eq]
  field_simp

/-- In dimension `N = 1`, `sphericalInnerMomentFactor 1 r = 1` for every `-1 < r`. -/
@[simp, grind =]
theorem sphericalInnerMomentFactor_one_left {r : ℝ} (hr : -1 < r) :
    sphericalInnerMomentFactor 1 r = 1 := by
  have h := sphericalDimRatio_mul_sphericalInnerMomentFactor le_rfl hr
  rwa [sphericalDimRatio_one_left hr, one_mul, Nat.cast_one, Real.one_rpow] at h

/-- At exponent `r = 0`, `sphericalInnerMomentFactor N 0 = 1` for every `1 ≤ N`. -/
@[simp, grind =]
theorem sphericalInnerMomentFactor_zero_right {N : ℕ} (hN : 1 ≤ N) :
    sphericalInnerMomentFactor N 0 = 1 := by
  have h := sphericalDimRatio_mul_sphericalInnerMomentFactor hN (by norm_num : (-1 : ℝ) < 0)
  rwa [sphericalDimRatio_zero_right hN, one_mul, neg_zero, zero_div, Real.rpow_zero] at h

/-- At exponent `r = 2`, `sphericalInnerMomentFactor N 2 = (N : ℝ)⁻¹` for every `1 ≤ N`. -/
@[simp, grind =]
theorem sphericalInnerMomentFactor_two_right {N : ℕ} (hN : 1 ≤ N) :
    sphericalInnerMomentFactor N 2 = (N : ℝ)⁻¹ := by
  have h := sphericalDimRatio_mul_sphericalInnerMomentFactor hN (by norm_num : (-1 : ℝ) < 2)
  rw [sphericalDimRatio_two_right hN, one_mul, show -(2 : ℝ) / 2 = -1 by ring,
    Real.rpow_neg_one] at h
  exact h

/-! ### Section 2: John's spherical moment identity -/

section GaussianCoordHelpers

private lemma integrable_abs_rpow_mul_exp_neg_sq {r : ℝ} (hr : -1 < r) :
    Integrable (fun t : ℝ ↦ |t| ^ r * Real.exp (-t ^ 2)) := by
  have h := (TauCeti.integrable_abs_rpow_mul_exp_neg_abs_rpow_iff (q := r) two_pos).mpr hr
  refine h.congr (ae_of_all _ fun t ↦ ?_)
  dsimp only
  rw [Real.rpow_two, sq_abs]

private lemma integral_abs_rpow_mul_exp_neg_sq {r : ℝ} (hr : -1 < r) :
    ∫ t : ℝ, |t| ^ r * Real.exp (-t ^ 2) = Real.Gamma ((r + 1) / 2) := by
  have h := TauCeti.integral_abs_rpow_mul_exp_neg_abs_rpow two_pos hr
  have hcongr : (fun t : ℝ ↦ |t| ^ r * Real.exp (-t ^ 2)) =
      fun t : ℝ ↦ |t| ^ r * Real.exp (-|t| ^ (2 : ℝ)) := by
    ext t
    rw [Real.rpow_two, sq_abs]
  rw [hcongr, h]
  ring

private lemma integrable_exp_neg_sq : Integrable (fun t : ℝ ↦ Real.exp (-t ^ 2)) := by
  simpa only [neg_one_mul] using integrable_exp_neg_mul_sq one_pos

private lemma integral_exp_neg_sq : (∫ t : ℝ, Real.exp (-t ^ 2)) = √Real.pi := by
  simpa only [neg_one_mul, div_one] using integral_gaussian 1

private lemma prod_coord_gaussian_eq {d : ℕ} (i₀ : Fin d) (r : ℝ) (x : Fin d → ℝ) :
    (∏ i : Fin d, ((if i = i₀ then |x i| ^ r else 1) * Real.exp (-(x i) ^ 2))) =
      |x i₀| ^ r * Real.exp (-∑ i : Fin d, (x i) ^ 2) := by
  rw [Finset.prod_mul_distrib, ← Real.exp_sum, Finset.sum_neg_distrib]
  congr 1
  simp

private lemma integrable_and_integral_pi_abs_coord_rpow_mul_exp_neg_sum_sq
    {d : ℕ} (i₀ : Fin d) {r : ℝ} (hr : -1 < r) :
    Integrable (fun x : Fin d → ℝ ↦ |x i₀| ^ r * Real.exp (-∑ i : Fin d, (x i) ^ 2)) ∧
      (∫ x : Fin d → ℝ, |x i₀| ^ r * Real.exp (-∑ i : Fin d, (x i) ^ 2)) =
        Real.Gamma ((r + 1) / 2) * Real.pi ^ (((d : ℝ) - 1) / 2) := by
  let g : Fin d → ℝ → ℝ := fun i t ↦ (if i = i₀ then |t| ^ r else 1) * Real.exp (-t ^ 2)
  have hg_int (i : Fin d) : Integrable (g i) volume := by
    dsimp [g]
    split_ifs
    · exact integrable_abs_rpow_mul_exp_neg_sq hr
    · simpa only [one_mul] using integrable_exp_neg_sq
  have hprod_eq : (fun x : Fin d → ℝ ↦ |x i₀| ^ r * Real.exp (-∑ i : Fin d, (x i) ^ 2)) =
      fun x : Fin d → ℝ ↦ ∏ i : Fin d, g i (x i) :=
    funext fun x ↦ (prod_coord_gaussian_eq i₀ r x).symm
  rw [hprod_eq]
  refine ⟨?_, ?_⟩
  · rw [volume_pi]
    exact Integrable.fin_nat_prod hg_int
  · rw [integral_fin_nat_prod_volume_eq_prod,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hi₀ : (∫ t : ℝ, g i₀ t) = Real.Gamma ((r + 1) / 2) := by
      simpa only [g, ↓reduceIte] using integral_abs_rpow_mul_exp_neg_sq hr
    have hrest : (∏ i ∈ Finset.univ.erase i₀, ∫ t : ℝ, g i t) =
        Real.pi ^ (((d : ℝ) - 1) / 2) := by
      have hcongr : ∀ i ∈ Finset.univ.erase i₀, (∫ t : ℝ, g i t) = √Real.pi := by
        intro i hi
        have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi
        simpa only [g, hne, ↓reduceIte, one_mul] using integral_exp_neg_sq
      have hd : 1 ≤ d := by have := i₀.isLt; omega
      rw [Finset.prod_congr rfl hcongr, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_fin,
        Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast Real.pi_pos.le, Nat.cast_sub hd]
      congr 1
      ring
    rw [hi₀, hrest]

private lemma exists_unit_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] (v : E) : ∃ u : E, ‖u‖ = 1 ∧ v = ‖v‖ • u := by
  rcases eq_or_ne v 0 with rfl | hv
  · obtain ⟨u, hu⟩ := exists_norm_eq E zero_le_one
    exact ⟨u, hu, by simp⟩
  · have hpos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    refine ⟨‖v‖⁻¹ • v, ?_, ?_⟩
    · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le), inv_mul_cancel₀ hpos.ne']
    · rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]

private lemma ray_integral_unit_inner_rpow {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [Nontrivial E] (u : E) (ξ : sphere (0 : E) 1)
    {r : ℝ} (hr : -1 < r) :
    (∫ t in Ioi (0 : ℝ), t ^ (Module.finrank ℝ E - 1) •
        (|⟪t • (ξ : E), u⟫_ℝ| ^ r * Real.exp (-‖t • (ξ : E)‖ ^ 2))) =
      ((1 / 2) * Real.Gamma (((Module.finrank ℝ E : ℝ) + r) / 2)) * |⟪(ξ : E), u⟫_ℝ| ^ r := by
  set d := Module.finrank ℝ E
  have hd : 1 ≤ d := Module.finrank_pos
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hcongr : EqOn
      (fun t : ℝ ↦ t ^ (d - 1) • (|⟪t • (ξ : E), u⟫_ℝ| ^ r * Real.exp (-‖t • (ξ : E)‖ ^ 2)))
      (fun t : ℝ ↦ (t ^ ((d : ℝ) - 1 + r) * Real.exp (-t ^ (2 : ℝ))) * |⟪(ξ : E), u⟫_ℝ| ^ r)
      (Ioi 0) := by
    intro t (ht : 0 < t)
    have ht0 : 0 ≤ t := ht.le
    dsimp only
    rw [smul_eq_mul, real_inner_smul_left, abs_mul, abs_of_pos ht,
      Real.mul_rpow ht0 (abs_nonneg _), norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
      Real.norm_of_nonneg ht0, ← Real.rpow_two, ← Real.rpow_natCast t (d - 1),
      Nat.cast_sub hd, Nat.cast_one, show t ^ ((d : ℝ) - 1) * (t ^ r * |⟪(ξ : E), u⟫_ℝ| ^ r *
        Real.exp (-t ^ (2 : ℝ))) =
        (t ^ ((d : ℝ) - 1) * t ^ r) * Real.exp (-t ^ (2 : ℝ)) * |⟪(ξ : E), u⟫_ℝ| ^ r by ring,
      ← Real.rpow_add ht]
  rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_mul_const,
    integral_rpow_mul_exp_neg_rpow two_pos (by linarith),
    show ((d : ℝ) - 1 + r + 1) / 2 = ((d : ℝ) + r) / 2 by ring]

end GaussianCoordHelpers

section SphericalMoment

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [Nontrivial E]

private lemma integrable_and_integral_gaussian_unit_inner_rpow
    {u : E} (hu : ‖u‖ = 1) {r : ℝ} (hr : -1 < r) :
    Integrable (fun x : E ↦ |⟪x, u⟫_ℝ| ^ r * Real.exp (-‖x‖ ^ 2)) volume ∧
      (∫ x : E, |⟪x, u⟫_ℝ| ^ r * Real.exp (-‖x‖ ^ 2)) =
        Real.Gamma ((r + 1) / 2) * Real.pi ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) := by
  let d := Module.finrank ℝ E
  let i₀ : Fin d := ⟨0, Module.finrank_pos⟩
  obtain ⟨f, hcoord⟩ := TauCeti.exists_linearIsometryEquiv_inner_eq_norm_mul_eval u i₀
  let Φ : E ≃ᵐ (Fin d → ℝ) :=
    f.toMeasurableEquiv.trans (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hmp : MeasurePreserving Φ volume volume :=
    f.measurePreserving.trans (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d))
  let H : (Fin d → ℝ) → ℝ := fun y ↦ |y i₀| ^ r * Real.exp (-∑ i : Fin d, (y i) ^ 2)
  have hcomp : (fun x : E ↦ |⟪x, u⟫_ℝ| ^ r * Real.exp (-‖x‖ ^ 2)) = H ∘ Φ := by
    ext x
    have hinner : ⟪x, u⟫_ℝ = Φ x i₀ := by
      rw [real_inner_comm, hcoord x, hu, one_mul]
      rfl
    have hnorm : ‖x‖ ^ 2 = ∑ i : Fin d, (Φ x i) ^ 2 := by
      rw [← f.norm_map x, EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Real.norm_eq_abs, sq_abs]
      rfl
    simp only [Function.comp_apply, H, hinner, hnorm]
  obtain ⟨hH_int, hH_val⟩ :=
    integrable_and_integral_pi_abs_coord_rpow_mul_exp_neg_sum_sq i₀ hr
  rw [hcomp]
  refine ⟨(hmp.integrable_comp_emb Φ.measurableEmbedding).mpr hH_int, ?_⟩
  rw [Function.comp_def, hmp.integral_comp Φ.measurableEmbedding, hH_val]

private lemma integrable_and_integral_toSphere_unit_inner_rpow
    {u : E} (hu : ‖u‖ = 1) {r : ℝ} (hr : -1 < r) :
    Integrable (fun ξ : sphere (0 : E) 1 ↦ |⟪(ξ : E), u⟫_ℝ| ^ r) (volume : Measure E).toSphere ∧
      (∫ ξ : sphere (0 : E) 1, |⟪(ξ : E), u⟫_ℝ| ^ r ∂(volume : Measure E).toSphere) =
        2 * Real.pi ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) *
          Real.Gamma ((r + 1) / 2) / Real.Gamma (((Module.finrank ℝ E : ℝ) + r) / 2) := by
  set d := Module.finrank ℝ E
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  set F : E → ℝ := fun x ↦ |⟪x, u⟫_ℝ| ^ r * Real.exp (-‖x‖ ^ 2)
  obtain ⟨hF_int, hF_val⟩ := integrable_and_integral_gaussian_unit_inner_rpow hu hr
  set c : ℝ := (1 / 2) * Real.Gamma (((d : ℝ) + r) / 2)
  have hΓ_pos : 0 < Real.Gamma (((d : ℝ) + r) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hc_pos : 0 < c := by positivity
  refine ⟨?_, ?_⟩
  · have hprod := (TauCeti.integrable_and_integral_eq_integral_prod_toSphere F hF_int).1
    have hleft := hprod.integral_prod_left
    have hray_eq : (fun ξ : sphere (0 : E) 1 ↦ |⟪(ξ : E), u⟫_ℝ| ^ r) =
        fun ξ : sphere (0 : E) 1 ↦ c⁻¹ * ∫ t : Ioi (0 : ℝ), F ((t : ℝ) • (ξ : E))
          ∂(Measure.volumeIoiPow (d - 1)) := by
      ext ξ
      rw [TauCeti.integral_volumeIoiPow (d - 1) (fun t ↦ F (t • (ξ : E))),
        ray_integral_unit_inner_rpow u ξ hr, inv_mul_cancel_left₀ hc_pos.ne']
    rw [hray_eq]
    exact hleft.const_mul c⁻¹
  · have hpolar := TauCeti.integral_eq_integral_toSphere_integral_Ioi F hF_int
    rw [hF_val] at hpolar
    dsimp only [F] at hpolar
    simp_rw [ray_integral_unit_inner_rpow u _ hr, integral_const_mul] at hpolar
    rw [eq_div_iff hΓ_pos.ne']
    linarith

/-- For every vector `v : E` in a nontrivial finite-dimensional real inner product space `E` and
every exponent `-1 < r`, `ξ ↦ |⟪(ξ : E), v⟫_ℝ| ^ r` is integrable against the surface measure
`(volume : Measure E).toSphere` on the unit sphere. -/
theorem integrable_toSphere_abs_inner_rpow (v : E) {r : ℝ} (hr : -1 < r) :
    Integrable (fun ξ : sphere (0 : E) 1 ↦ |⟪(ξ : E), v⟫_ℝ| ^ r)
      (volume : Measure E).toSphere := by
  obtain ⟨u, hu, hv⟩ := exists_unit_smul v
  have hfun : (fun ξ : sphere (0 : E) 1 ↦ |⟪(ξ : E), v⟫_ℝ| ^ r) =
      fun ξ : sphere (0 : E) 1 ↦ ‖v‖ ^ r * |⟪(ξ : E), u⟫_ℝ| ^ r := by
    ext ξ
    conv_lhs => rw [hv]
    rw [real_inner_smul_right, abs_mul, abs_norm, Real.mul_rpow (norm_nonneg v) (abs_nonneg _)]
  rw [hfun]
  exact (integrable_and_integral_toSphere_unit_inner_rpow hu hr).1.const_mul (‖v‖ ^ r)

/-- **John's spherical moment identity.** On the unit sphere of a nontrivial finite-dimensional
real inner product space `E` of dimension `d`, for any `v : E` and `-1 < r`,
`∫ ξ, |⟪ξ, v⟫| ^ r ∂volume.toSphere = ‖v‖ ^ r * (2 * π ^ ((d - 1) / 2) * Γ((r + 1) / 2) /
Γ((d + r) / 2))`. -/
theorem integral_toSphere_abs_inner_rpow_of_gt_neg_one (v : E) {r : ℝ} (hr : -1 < r) :
    ∫ ξ : sphere (0 : E) 1, |⟪(ξ : E), v⟫_ℝ| ^ r ∂(volume : Measure E).toSphere =
      ‖v‖ ^ r * (2 * Real.pi ^ (((Module.finrank ℝ E : ℝ) - 1) / 2) *
        Real.Gamma ((r + 1) / 2) / Real.Gamma (((Module.finrank ℝ E : ℝ) + r) / 2)) := by
  obtain ⟨u, hu, hv⟩ := exists_unit_smul v
  have hfun : (fun ξ : sphere (0 : E) 1 ↦ |⟪(ξ : E), v⟫_ℝ| ^ r) =
      fun ξ : sphere (0 : E) 1 ↦ ‖v‖ ^ r * |⟪(ξ : E), u⟫_ℝ| ^ r := by
    ext ξ
    conv_lhs => rw [hv]
    rw [real_inner_smul_right, abs_mul, abs_norm, Real.mul_rpow (norm_nonneg v) (abs_nonneg _)]
  rw [hfun, integral_const_mul, (integrable_and_integral_toSphere_unit_inner_rpow hu hr).2]

/-- **Normalized spherical moment identity.** Dividing the unit-sphere integral of
`ξ ↦ |⟪(ξ : E), v⟫_ℝ| ^ r` (`-1 < r`) by the total surface area of the unit sphere yields
`‖v‖ ^ r * sphericalInnerMomentFactor (Module.finrank ℝ E) r`. -/
theorem integral_toSphere_abs_inner_rpow_div_univ (v : E) {r : ℝ} (hr : -1 < r) :
    (∫ ξ : sphere (0 : E) 1, |⟪(ξ : E), v⟫_ℝ| ^ r ∂(volume : Measure E).toSphere) /
        (volume : Measure E).toSphere.real univ =
      ‖v‖ ^ r * sphericalInnerMomentFactor (Module.finrank ℝ E) r := by
  set d := Module.finrank ℝ E
  have hd_real : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Module.finrank_pos (R := ℝ) (M := E))
  have hΓd : 0 < Real.Gamma ((d : ℝ) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have hΓdr : 0 < Real.Gamma (((d : ℝ) + r) / 2) := Real.Gamma_pos_of_pos (by linarith)
  have huniv : (volume : Measure E).toSphere.real univ =
      2 * Real.pi ^ ((d : ℝ) / 2) / Real.Gamma ((d : ℝ) / 2) := by
    rw [measureReal_def, TauCeti.toSphere_volume_apply_univ,
      ENNReal.toReal_ofReal (div_nonneg (by positivity) hΓd.le)]
  have hpi_split : Real.pi ^ ((d : ℝ) / 2) =
      Real.pi ^ (((d : ℝ) - 1) / 2) * √Real.pi := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add Real.pi_pos]
    congr 1
    ring
  have hpi_ne : Real.pi ^ (((d : ℝ) - 1) / 2) ≠ 0 :=
    (Real.rpow_pos_of_pos Real.pi_pos _).ne'
  have hsqrt_ne : √Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
  rw [integral_toSphere_abs_inner_rpow_of_gt_neg_one v hr, huniv, hpi_split,
    sphericalInnerMomentFactor_def]
  dsimp only [d] at hΓd hΓdr ⊢
  field_simp [hΓd.ne', hΓdr.ne', hpi_ne, hsqrt_ne]

end SphericalMoment

/-! ### Section 3: Large-dimension asymptotics of `sphericalDimRatio` -/

section Asymptotics

private lemma tendsto_atTop_of_even_of_odd {α : Type*} {f : ℕ → α} {l : Filter α}
    (heven : Tendsto (fun k ↦ f (2 * k)) atTop l)
    (hodd : Tendsto (fun k ↦ f (2 * k + 1)) atTop l) :
    Tendsto f atTop l := by
  rw [Filter.tendsto_atTop'] at heven hodd ⊢
  intro s hs
  obtain ⟨K₀, hK₀⟩ := heven s hs
  obtain ⟨K₁, hK₁⟩ := hodd s hs
  refine ⟨2 * (K₀ + K₁) + 1, fun n hn ↦ ?_⟩
  rcases Nat.mod_two_eq_zero_or_one n with hmod | hmod
  · rw [show n = 2 * (n / 2) by omega]
    exact hK₀ (n / 2) (by omega)
  · rw [show n = 2 * (n / 2) + 1 by omega]
    exact hK₁ (n / 2) (by omega)

private lemma isEquivalent_two_mul_add_rpow (c s : ℝ) :
    (fun k : ℕ ↦ (2 * (k : ℝ) + c) ^ s) ~[atTop] fun k : ℕ ↦ (2 : ℝ) ^ s * (k : ℝ) ^ s := by
  refine isEquivalent_of_tendsto_one ?_
  have hlin : Tendsto (fun k : ℕ ↦ 1 + (c / 2) * ((k : ℝ))⁻¹) atTop (𝓝 1) := by
    simpa only [Function.comp_def, mul_zero, add_zero] using
      tendsto_const_nhds.add
        ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (c / 2))
  have hrpow : Tendsto (fun k : ℕ ↦ (1 + (c / 2) * ((k : ℝ))⁻¹) ^ s) atTop (𝓝 1) := by
    simpa only [Function.comp_def, Real.one_rpow] using
      (Real.continuousAt_rpow_const 1 s (Or.inl one_ne_zero)).tendsto.comp hlin
  refine hrpow.congr' ?_
  filter_upwards [eventually_ne_atTop 0,
      tendsto_natCast_atTop_atTop.eventually_gt_atTop (-c / 2)] with k hk0 hkc
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have h2kc_pos : 0 < 2 * (k : ℝ) + c := by linarith
  simp only [Pi.div_apply]
  rw [← Real.mul_rpow zero_le_two hk_pos.le, ← Real.div_rpow h2kc_pos.le (by positivity)]
  congr 1
  field_simp

private lemma tendsto_gamma_div_two_mul_add_rpow_mul_gamma (a b c : ℝ) :
    Tendsto
      (fun k : ℕ ↦ Real.Gamma ((k : ℝ) + 1 + a) /
        ((2 * (k : ℝ) + c) ^ (a - b) * Real.Gamma ((k : ℝ) + 1 + b)))
      atTop (𝓝 (((2 : ℝ) ^ (a - b))⁻¹)) := by
  have hnum := Real.isEquivalent_Gamma_natCast_add_one_add a
  have hden := (isEquivalent_two_mul_add_rpow c (a - b)).mul
    (Real.isEquivalent_Gamma_natCast_add_one_add b)
  refine ((hnum.div hden).congr_right ?_).tendsto_const
  filter_upwards [eventually_ne_atTop 0] with k hk0
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk0
  have hfac_ne : ((Nat.factorial k : ℕ) : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hpow_ne : (k : ℝ) ^ b ≠ 0 := (Real.rpow_pos_of_pos hk_pos b).ne'
  have hpow_sub_ne : (k : ℝ) ^ (a - b) ≠ 0 := (Real.rpow_pos_of_pos hk_pos (a - b)).ne'
  have hpow_split : (k : ℝ) ^ a = (k : ℝ) ^ (a - b) * (k : ℝ) ^ b := by
    rw [← Real.rpow_add hk_pos, sub_add_cancel]
  simp only [Pi.div_apply, Pi.mul_apply, Function.const_apply]
  rw [hpow_split]
  field_simp

private lemma tendsto_gamma_half_ratio_atTop (r : ℝ) :
    Tendsto
      (fun N : ℕ ↦ Real.Gamma (((N : ℝ) + r) / 2) /
        ((N : ℝ) ^ (r / 2) * Real.Gamma ((N : ℝ) / 2)))
      atTop (𝓝 (((2 : ℝ) ^ (r / 2))⁻¹)) := by
  refine tendsto_atTop_of_even_of_odd ?_ ?_
  · have h := tendsto_gamma_div_two_mul_add_rpow_mul_gamma (r / 2 - 1) (-1) 0
    rw [show r / 2 - 1 - (-1) = r / 2 by ring] at h
    refine h.congr fun k ↦ ?_
    have h1 : (((2 * k : ℕ) : ℝ) + r) / 2 = (k : ℝ) + 1 + (r / 2 - 1) := by push_cast; ring
    have h2 : ((2 * k : ℕ) : ℝ) / 2 = (k : ℝ) + 1 + (-1) := by push_cast; ring
    have h3 : ((2 * k : ℕ) : ℝ) = 2 * (k : ℝ) + 0 := by push_cast; ring
    rw [h1, h2, h3]
  · have h := tendsto_gamma_div_two_mul_add_rpow_mul_gamma ((r - 1) / 2) (-(1 / 2)) 1
    rw [show (r - 1) / 2 - -(1 / 2) = r / 2 by ring] at h
    refine h.congr fun k ↦ ?_
    have h1 : (((2 * k + 1 : ℕ) : ℝ) + r) / 2 = (k : ℝ) + 1 + (r - 1) / 2 := by push_cast; ring
    have h2 : ((2 * k + 1 : ℕ) : ℝ) / 2 = (k : ℝ) + 1 + -(1 / 2) := by push_cast; ring
    have h3 : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    rw [h1, h2, h3]

/-- **Asymptotic limit of `sphericalDimRatio`.** For every `-1 < r`, as `N → ∞`,
`sphericalDimRatio N r` converges to `√π / (2 ^ (r / 2) * Γ((r + 1) / 2))`. -/
theorem tendsto_sphericalDimRatio_atTop {r : ℝ} (hr : -1 < r) :
    Tendsto (fun N : ℕ ↦ sphericalDimRatio N r) atTop
      (𝓝 (√Real.pi / ((2 : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2)))) := by
  have hΓr_ne : Real.Gamma ((r + 1) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hnum := (tendsto_gamma_half_ratio_atTop r).const_mul √Real.pi
  have hdiv := hnum.div_const (Real.Gamma ((r + 1) / 2))
  have hlim_eq : √Real.pi * ((2 : ℝ) ^ (r / 2))⁻¹ / Real.Gamma ((r + 1) / 2) =
      √Real.pi / ((2 : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2)) := by
    field_simp
  rw [hlim_eq] at hdiv
  refine hdiv.congr fun N ↦ ?_
  rw [sphericalDimRatio_def]
  ring

/-- **Asymptotic limit of `(N : ℝ) ^ (r / 2) * sphericalInnerMomentFactor N r`.** For every
`-1 < r`, as `N → ∞`, `(N : ℝ) ^ (r / 2) * sphericalInnerMomentFactor N r` converges to
`2 ^ (r / 2) * Γ((r + 1) / 2) / √π`. -/
theorem tendsto_rpow_mul_sphericalInnerMomentFactor_atTop {r : ℝ} (hr : -1 < r) :
    Tendsto (fun N : ℕ ↦ (N : ℝ) ^ (r / 2) * sphericalInnerMomentFactor N r) atTop
      (𝓝 ((2 : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2) / √Real.pi)) := by
  have hlim_ne : √Real.pi / ((2 : ℝ) ^ (r / 2) * Real.Gamma ((r + 1) / 2)) ≠ 0 := by
    have hΓr : 0 < Real.Gamma ((r + 1) / 2) := Real.Gamma_pos_of_pos (by linarith)
    positivity
  have hinv := (tendsto_sphericalDimRatio_atTop hr).inv₀ hlim_ne
  rw [inv_div] at hinv
  refine hinv.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hkey : sphericalDimRatio N r * ((N : ℝ) ^ (r / 2) * sphericalInnerMomentFactor N r) = 1 := by
    rw [← mul_assoc, mul_comm (sphericalDimRatio N r), mul_assoc,
      sphericalDimRatio_mul_sphericalInnerMomentFactor hN hr,
      show -r / 2 = -(r / 2) by ring, ← Real.rpow_add hN_pos, add_neg_cancel, Real.rpow_zero]
  exact inv_eq_of_mul_eq_one_right hkey

end Asymptotics

end MeasureTheory

end PaperLib
