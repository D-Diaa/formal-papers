/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.PDE.SchauderLayerFoundation.SurfaceKernelHolder

import PaperLib.Analysis.Holder.CkDomainNormal
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import TauCeti.Geometry.Euclidean.Volume.Measure
import TauCeti.Topology.MetricSpace.Holder

/-!
# Laplace Layer-Potential Weakly Singular Kernels and Compact Boundary Operators

Verification of `IsHolderWeaklySingularKernel` for the Laplace fundamental solution, double-layer,
and adjoint double-layer kernels (`n ≥ 3`), together with boundedness and compactness of the
induced boundary operators on `TauCeti.HolderSpace` over bounded `C^{1,γ₀}` domains.

## Main definitions

* `PaperLib.Analysis.PDE.SchauderLayerFoundation.singleLayerBoundaryHolderCLM`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.doubleLayerBoundaryHolderCLM`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.adjointDoubleLayerHolderCLM`

## Main results

* `PaperLib.Analysis.PDE.SchauderLayerFoundation`
  `isHolderWeaklySingularKernel_laplaceFundamentalSolution`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.isHolderWeaklySingularKernel_doubleLayer`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.isHolderWeaklySingularKernel_adjointDoubleLayer`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.isCompactOperator_singleLayerBoundaryHolderCLM`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.isCompactOperator_doubleLayerBoundaryHolderCLM`
* `PaperLib.Analysis.PDE.SchauderLayerFoundation.isCompactOperator_adjointDoubleLayerHolderCLM`

## References

* D. Gilbarg and N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Springer-Verlag, Berlin, 1983, Chapters 2, 4, and 6.
* G. B. Folland, *Introduction to Partial Differential Equations*, 2nd ed., Princeton Univ. Press,
  1995, Chapter 3.
* C. Miranda, *Partial Differential Equations of Elliptic Type*, 2nd ed., Springer-Verlag, 1970,
  Chapter II.

## Tags

layer potential, weakly singular kernel, compact operator, Hölder space
-/

public section

noncomputable section

namespace PaperLib.Analysis.PDE.SchauderLayerFoundation

open Filter InnerProductSpace MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal Gradient NNReal RealInnerProductSpace

/-! ### 4. Laplace Layer-Potential Kernels and Compact Boundary Operators (`n ≥ 3`) -/

section LayerPotentialOperators

private lemma norm_rpow_neg_sub_norm_rpow_neg_le {n : ℕ} (hn : 1 ≤ n)
    {u v : EuclideanSpace ℝ (Fin n)} (hsep : 2 * ‖u - v‖ ≤ ‖u‖) (hu : u ≠ 0) :
    |‖u‖ ^ (-(n : ℝ)) - ‖v‖ ^ (-(n : ℝ))| ≤
      (n : ℝ) * 2 ^ (2 * n) * ‖u - v‖ * ‖u‖ ^ (-((n : ℝ) + 1)) := by
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hv_ge : 2⁻¹ * ‖u‖ ≤ ‖v‖ := by linarith [norm_sub_norm_le u v]
  have hv_pos : 0 < ‖v‖ := lt_of_lt_of_le (by positivity) hv_ge
  have hv_le : ‖v‖ ≤ 2 * ‖u‖ := by have h := norm_sub_norm_le v u; rw [norm_sub_rev] at h; linarith
  rw [Real.rpow_neg hu_pos.le, Real.rpow_natCast, Real.rpow_neg hv_pos.le, Real.rpow_natCast,
    inv_sub_inv (pow_ne_zero n hu_pos.ne') (pow_ne_zero n hv_pos.ne'), abs_div,
    abs_of_pos (mul_pos (pow_pos hu_pos n) (pow_pos hv_pos n))]
  have hpow_diff : |‖v‖ ^ n - ‖u‖ ^ n| ≤ (n : ℝ) * (2 * ‖u‖) ^ (n - 1) * ‖u - v‖ := by
    rw [← geom_sum₂_mul ‖v‖ ‖u‖ n, abs_mul, abs_sub_comm]
    refine mul_le_mul ?_ (abs_norm_sub_norm_le u v) (abs_nonneg _) (by positivity)
    rw [abs_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
    calc ∑ i ∈ Finset.range n, ‖v‖ ^ i * ‖u‖ ^ (n - 1 - i)
        ≤ ∑ i ∈ Finset.range n, (2 * ‖u‖) ^ i * (2 * ‖u‖) ^ (n - 1 - i) :=
          Finset.sum_le_sum fun i _ ↦ mul_le_mul (pow_le_pow_left₀ hv_pos.le hv_le i)
            (pow_le_pow_left₀ hu_pos.le (by linarith) (n - 1 - i)) (by positivity) (by positivity)
      _ = ∑ _ ∈ Finset.range n, (2 * ‖u‖) ^ (n - 1) := Finset.sum_congr rfl fun i hi ↦ by
          rw [← pow_add]; congr 1; have := Finset.mem_range.mp hi; omega
      _ = (n : ℝ) * (2 * ‖u‖) ^ (n - 1) := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have hdenom_ge : ‖u‖ ^ (2 * n) * (2 : ℝ)⁻¹ ^ n ≤ ‖u‖ ^ n * ‖v‖ ^ n := by
    calc ‖u‖ ^ (2 * n) * (2 : ℝ)⁻¹ ^ n = ‖u‖ ^ n * (2⁻¹ * ‖u‖) ^ n := by
          rw [mul_pow, show 2 * n = n + n by ring, pow_add]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hv_ge n) (by positivity)
  have hpow2 : (2 : ℝ) ^ (n - 1) * 2 ^ n ≤ 2 ^ (2 * n) := by
    rw [← pow_add]; exact pow_le_pow_right₀ one_le_two (by omega)
  calc |‖v‖ ^ n - ‖u‖ ^ n| / (‖u‖ ^ n * ‖v‖ ^ n)
      ≤ ((n : ℝ) * (2 * ‖u‖) ^ (n - 1) * ‖u - v‖) / (‖u‖ ^ (2 * n) * (2 : ℝ)⁻¹ ^ n) :=
        div_le_div₀ (by positivity) hpow_diff (by positivity) hdenom_ge
    _ = (n : ℝ) * (2 ^ (n - 1) * 2 ^ n) * ‖u - v‖ * ‖u‖ ^ (-((n : ℝ) + 1)) := by
        have hpow_u : ‖u‖ ^ (n - 1) * (‖u‖ ^ (2 * n))⁻¹ = ‖u‖ ^ (-((n : ℝ) + 1)) := by
          rw [← div_eq_mul_inv, ← Real.rpow_natCast ‖u‖ (n - 1), ← Real.rpow_natCast ‖u‖ (2 * n),
            ← Real.rpow_sub hu_pos, Nat.cast_sub hn, Nat.cast_one, Nat.cast_mul, Nat.cast_two]
          congr 1; ring
        rw [mul_pow, inv_pow, div_eq_mul_inv, mul_inv, inv_inv]
        calc ((n : ℝ) * (2 ^ (n - 1) * ‖u‖ ^ (n - 1)) * ‖u - v‖) * ((‖u‖ ^ (2 * n))⁻¹ * 2 ^ n)
            = (n : ℝ) * (2 ^ (n - 1) * 2 ^ n) * ‖u - v‖ * (‖u‖ ^ (n - 1) * (‖u‖ ^ (2 * n))⁻¹) := by
              ring
          _ = _ := by rw [hpow_u]
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hpow2 (by positivity)) (norm_nonneg _))
          (Real.rpow_nonneg hu_pos.le _)

private lemma norm_segment_ge_half {n : ℕ} {x₁ x₂ y z : EuclideanSpace ℝ (Fin n)}
    (hsep : 2 * ‖x₁ - x₂‖ ≤ ‖x₁ - y‖) (hz : z ∈ segment ℝ x₂ x₁) :
    2⁻¹ * ‖x₁ - y‖ ≤ ‖z - y‖ := by
  rcases (segment_eq_image ℝ x₂ x₁).symm ▸ hz with ⟨t, ht, rfl⟩
  rw [show ((1 - t) • x₂ + t • x₁) - y = (x₁ - y) - (1 - t) • (x₁ - x₂) by module]
  have hsm : ‖(1 - t) • (x₁ - x₂)‖ ≤ ‖x₁ - x₂‖ := by
    rw [norm_smul, Real.norm_of_nonneg (by linarith [ht.2])]
    exact mul_le_of_le_one_left (norm_nonneg _) (by linarith [ht.1])
  linarith [norm_sub_norm_le (x₁ - y) ((1 - t) • (x₁ - x₂))]

private lemma rpow_ratio_le_of_sep {r R η : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (hη1 : η ≤ 1) : r * R ^ (η - 1) ≤ r ^ η := by
  have hratio : r / R ≤ (r / R) ^ η := by
    simpa [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge (div_pos hr hR) ((div_le_one hR).mpr hrR) hη1
  calc r * R ^ (η - 1) = (r / R) * R ^ η := by rw [Real.rpow_sub hR, Real.rpow_one]; ring
    _ ≤ (r / R) ^ η * R ^ η := mul_le_mul_of_nonneg_right hratio (Real.rpow_nonneg hR.le _)
    _ = r ^ η := by
        rw [Real.div_rpow hr.le hR.le, div_mul_cancel₀ _ (Real.rpow_pos_of_pos hR η).ne']

private lemma c1_kernel_sep_bounds {n : ℕ} (hn : 3 ≤ n) {x₁ x₂ y : EuclideanSpace ℝ (Fin n)}
    (h1y : x₁ ≠ y) (hsep : 2 * ‖x₁ - x₂‖ ≤ ‖x₁ - y‖) :
    ‖x₂ - y‖ ^ (-(n : ℝ)) ≤ 2 ^ n * ‖x₁ - y‖ ^ (-(n : ℝ)) ∧
    |‖x₁ - y‖ ^ (-(n : ℝ)) - ‖x₂ - y‖ ^ (-(n : ℝ))| ≤
      (n : ℝ) * 2 ^ (2 * n) * ‖x₁ - x₂‖ * ‖x₁ - y‖ ^ (-((n : ℝ) + 1)) := by
  have hR : 0 < ‖x₁ - y‖ := norm_sub_pos_iff.mpr h1y
  have hv_ge : 2⁻¹ * ‖x₁ - y‖ ≤ ‖x₂ - y‖ := by
    have h1 := norm_sub_norm_le (x₁ - y) (x₂ - y)
    rw [show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel] at h1; linarith
  have hv_neg : ‖x₂ - y‖ ^ (-(n : ℝ)) ≤ 2 ^ n * ‖x₁ - y‖ ^ (-(n : ℝ)) := by
    refine (Real.rpow_le_rpow_of_nonpos (by positivity) hv_ge
      (by norm_num : -(n : ℝ) ≤ 0)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) hR.le, inv_eq_one_div, one_div,
      Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two, neg_neg, Real.rpow_natCast]
  have hpow_diff := norm_rpow_neg_sub_norm_rpow_neg_le (by omega : 1 ≤ n)
    (u := x₁ - y) (v := x₂ - y)
    (by simpa [show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel] using hsep) (sub_ne_zero.mpr h1y)
  exact ⟨hv_neg, by simpa [show (x₁ - y) - (x₂ - y) = x₁ - x₂ by abel] using hpow_diff⟩

private lemma c1_kernel_term1_le {n : ℕ} {γ₀ C_tan : ℝ} (hγ1 : γ₀ ≤ 1) (hC_tan : 0 ≤ C_tan)
    {r R a c : ℝ} (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R)
    (ha : a ≤ (n : ℝ) * 2 ^ (2 * n) * r * R ^ (-((n : ℝ) + 1)))
    (hc : c ≤ C_tan * R ^ (1 + γ₀)) (hc0 : 0 ≤ c) :
    a * c ≤ (n : ℝ) * 2 ^ (2 * n) * C_tan * r ^ γ₀ * R ^ (1 - (n : ℝ)) := by
  have hr_le := rpow_ratio_le_of_sep hr hR hrR hγ1
  have h1 : R ^ (-((n : ℝ) + 1)) * R ^ (1 + γ₀) = R ^ (γ₀ - 1) * R ^ (1 - (n : ℝ)) := by
    rw [← Real.rpow_add hR, ← Real.rpow_add hR]; congr 1; ring
  calc a * c ≤ ((n : ℝ) * 2 ^ (2 * n) * r * R ^ (-((n : ℝ) + 1))) * (C_tan * R ^ (1 + γ₀)) :=
        mul_le_mul ha hc hc0 (by positivity)
    _ = (n : ℝ) * 2 ^ (2 * n) * C_tan * ((r * R ^ (γ₀ - 1)) * R ^ (1 - (n : ℝ))) := by
        calc ((n : ℝ) * 2 ^ (2 * n) * r * R ^ (-((n : ℝ) + 1))) * (C_tan * R ^ (1 + γ₀))
            = (n : ℝ) * 2 ^ (2 * n) * C_tan * (r * (R ^ (-((n : ℝ) + 1)) * R ^ (1 + γ₀))) := by
              ring
          _ = _ := by rw [h1]; ring
    _ ≤ (n : ℝ) * 2 ^ (2 * n) * C_tan * (r ^ γ₀ * R ^ (1 - (n : ℝ))) := by gcongr
    _ = _ := by ring

private lemma c1_kernel_term3_le {n : ℕ} {γ₀ C_tan : ℝ} (hC_tan : 0 ≤ C_tan) {r R a c : ℝ}
    (hr : 0 < r) (hR : 0 < R) (hrR : r ≤ R) (ha : a ≤ 2 ^ n * R ^ (-(n : ℝ)))
    (hc : c ≤ C_tan * r ^ (1 + γ₀)) (hc0 : 0 ≤ c) :
    a * c ≤ 2 ^ n * C_tan * r ^ γ₀ * R ^ (1 - (n : ℝ)) := by
  have hdiv : r * R ^ (-1 : ℝ) ≤ 1 := by
    rw [Real.rpow_neg hR.le, Real.rpow_one, ← div_eq_mul_inv]; exact (div_le_one hR).mpr hrR
  calc a * c ≤ (2 ^ n * R ^ (-(n : ℝ))) * (C_tan * r ^ (1 + γ₀)) :=
        mul_le_mul ha hc hc0 (by positivity)
    _ = 2 ^ n * C_tan * ((r ^ γ₀ * (r * R ^ (-1 : ℝ))) * R ^ (1 - (n : ℝ))) := by
        rw [show r ^ (1 + γ₀) = r ^ γ₀ * r by rw [add_comm, Real.rpow_add hr, Real.rpow_one],
          show R ^ (-(n : ℝ)) = R ^ (-1 : ℝ) * R ^ (1 - (n : ℝ)) by
            rw [← Real.rpow_add hR]; congr 1; ring]; ring
    _ ≤ 2 ^ n * C_tan * ((r ^ γ₀ * 1) * R ^ (1 - (n : ℝ))) := by gcongr
    _ = _ := by ring

/-- The Laplace fundamental solution kernel `(x, y) ↦ S_n(x - y)` (`n ≥ 3`) is a
`(1, 1)`-Hölder weakly singular kernel on every subset `S ⊆ ℝⁿ`. -/
theorem isHolderWeaklySingularKernel_laplaceFundamentalSolution {n : ℕ} (hn : 3 ≤ n)
    (S : Set (EuclideanSpace ℝ (Fin n))) :
    ∃ C > 0, IsHolderWeaklySingularKernel n 1 1 C S
      (fun x y ↦ HolderPotential.laplaceFundamentalSolution n (x - y)) := by
  have hn1 : 1 ≤ n := by omega
  have hn2 : n ≠ 2 := by omega
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  have hs := HolderPotential.unitSphereArea_pos hn1
  let c₁ : ℝ := (((n : ℝ) - 2) * HolderPotential.unitSphereArea n)⁻¹
  let c₂ : ℝ := ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
    (2 : ℝ) ^ ((n : ℝ) - 1)
  have hc₁ : 0 < c₁ := by dsimp [c₁]; positivity
  refine ⟨max c₁ c₂, lt_max_of_lt_left hc₁, ?_⟩
  rw [isHolderWeaklySingularKernel_iff, isWeaklySingularKernel_iff]
  refine ⟨⟨one_pos, le_max_of_le_left hc₁.le, ?_, fun x _ y _ _ ↦ ?_⟩, one_pos, le_rfl,
    fun x₁ _ x₂ _ y _ h1y _ hsep ↦ ?_⟩
  · exact (HolderPotential.analyticOnNhd_laplaceFundamentalSolution n).continuousOn.comp
      (continuous_fst.sub continuous_snd).continuousOn fun p hp ↦ by
        rw [mem_compl_singleton_iff, sub_ne_zero]; exact hp.2.2
  · rw [HolderPotential.laplaceFundamentalSolution_eq_rpow_div, abs_div,
      show |‖x - y‖ ^ (2 - (n : ℝ))| = ‖x - y‖ ^ (-((n : ℝ) - 1 - 1)) by
        rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]; congr 1; ring,
      show |(2 - (n : ℝ)) * HolderPotential.unitSphereArea n| =
        ((n : ℝ) - 2) * HolderPotential.unitSphereArea n by
        rw [abs_of_neg (mul_neg_of_neg_of_pos (by linarith) hs)]; ring, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_right (le_max_left c₁ c₂) (Real.rpow_nonneg (norm_nonneg _) _)
  · let f : EuclideanSpace ℝ (Fin n) → ℝ :=
      fun z ↦ HolderPotential.laplaceFundamentalSolution n (z - y)
    have h1y_pos : 0 < ‖x₁ - y‖ := norm_sub_pos_iff.mpr h1y
    have hseg_ne : ∀ z ∈ segment ℝ x₂ x₁, z ≠ y := fun z hz ↦
      norm_sub_pos_iff.mp (lt_of_lt_of_le (by positivity) (norm_segment_ge_half hsep hz))
    have hbd : ∀ z ∈ segment ℝ x₂ x₁, ‖fderiv ℝ f z‖ ≤
        c₂ * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + 1 - 1)) := by
      intro z hz; have hzy : z - y ≠ 0 := sub_ne_zero.mpr (hseg_ne z hz)
      have hfd : fderiv ℝ f z =
          fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (z - y) := by
        have h1 := ((HolderPotential.hasFDerivAt_laplaceFundamentalSolution hn2 hzy).comp z
          ((hasFDerivAt_id z).sub_const y)).fderiv
        change fderiv ℝ f z = _ at h1
        rw [h1, (HolderPotential.hasFDerivAt_laplaceFundamentalSolution hn2 hzy).fderiv]; ext v; rfl
      rw [hfd, HolderPotential.norm_fderiv_laplaceFundamentalSolution hn2 hzy]
      have hrpow_le : ‖z - y‖ ^ (1 - (n : ℝ)) ≤
          (2 : ℝ) ^ ((n : ℝ) - 1) * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + 1 - 1)) := by
        refine (Real.rpow_le_rpow_of_nonpos (by positivity) (norm_segment_ge_half hsep hz)
          (by linarith)).trans_eq ?_
        rw [Real.mul_rpow (by positivity) h1y_pos.le, inv_eq_one_div, one_div,
          Real.inv_rpow zero_le_two, ← Real.rpow_neg zero_le_two]; congr 2 <;> ring
      calc _ ≤ ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹ *
              ((2 : ℝ) ^ ((n : ℝ) - 1) * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + 1 - 1))) :=
            mul_le_mul_of_nonneg_left hrpow_le (by positivity)
        _ = c₂ * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + 1 - 1)) := by dsimp [c₂]; ring
    have hmvt := (convex_segment x₂ x₁).norm_image_sub_le_of_norm_fderiv_le (fun z hz ↦
      ((HolderPotential.hasFDerivAt_laplaceFundamentalSolution hn2
        (sub_ne_zero.mpr (hseg_ne z hz))).comp
        z ((hasFDerivAt_id z).sub_const y)).differentiableAt)
      hbd (left_mem_segment ℝ x₂ x₁) (right_mem_segment ℝ x₂ x₁)
    rw [Real.norm_eq_abs] at hmvt
    calc |f x₁ - f x₂| ≤ c₂ * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + 1 - 1)) * ‖x₁ - x₂‖ := hmvt
      _ = c₂ * ‖x₁ - x₂‖ ^ (1 : ℝ) * ‖x₁ - y‖ ^ (-((n : ℝ) - 1 + 1 - 1)) := by
          rw [Real.rpow_one]; ring
      _ ≤ _ := by gcongr; exact le_max_right c₁ c₂

private lemma continuousOn_fderiv_laplace_sub_clm {n : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin n))} {hn0 : 0 < n} (hC1 : TauCeti.PDE.IsC1Domain hn0 Ω)
    (idx : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (hidx_cont : Continuous idx)
    (hidx_mem : ∀ p ∈ {p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) |
      p.1 ∈ frontier Ω ∧ p.2 ∈ frontier Ω ∧ p.1 ≠ p.2}, idx p ∈ frontier Ω) :
    ContinuousOn (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (p.1 - p.2)
        (TauCeti.PDE.c1OutwardNormal hn0 Ω (idx p)))
      {p | p.1 ∈ frontier Ω ∧ p.2 ∈ frontier Ω ∧ p.1 ≠ p.2} :=
  ((HolderPotential.analyticOnNhd_fderiv_laplaceFundamentalSolution n).continuousOn.comp
    (continuous_fst.sub continuous_snd).continuousOn fun p hp ↦ by
      dsimp; rw [mem_compl_singleton_iff, sub_ne_zero]; exact hp.2.2).clm_apply
    ((TauCeti.PDE.continuousOn_c1OutwardNormal hC1).comp hidx_cont.continuousOn hidx_mem)

private lemma c1_kernel_weak_le {n : ℕ} {γ₀ c_n C_tan C_ws C_hd : ℝ}
    (hc_n : 0 ≤ c_n) (hC_ws : C_ws = c_n * C_tan) {d nrm : ℝ} (hd_pos : 0 < d)
    (hnrm : nrm ≤ C_tan * d ^ (1 + γ₀)) :
    c_n * d ^ (-(n : ℝ)) * nrm ≤ max C_ws C_hd * d ^ (-((n : ℝ) - 1 - γ₀)) := by
  calc c_n * d ^ (-(n : ℝ)) * nrm
      ≤ c_n * d ^ (-(n : ℝ)) * (C_tan * d ^ (1 + γ₀)) := by gcongr
    _ = C_ws * (d ^ (-(n : ℝ)) * d ^ (1 + γ₀)) := by rw [hC_ws]; ring
    _ = C_ws * d ^ (-((n : ℝ) - 1 - γ₀)) := by rw [← Real.rpow_add hd_pos]; congr 2; ring
    _ ≤ max C_ws C_hd * d ^ (-((n : ℝ) - 1 - γ₀)) := by gcongr; exact le_max_left C_ws C_hd

private lemma c1_kernel_diff_combine_le {n : ℕ}
    {γ₀ C_tan K_ν c_n C_ws C_hd r R a₁ a₂ b₁ b₂ t₃ : ℝ}
    (hc_n : 0 ≤ c_n) (hr : 0 ≤ r) (hR : 0 ≤ R) (hC_hd : C_hd =
      c_n * ((n : ℝ) * 2 ^ (2 * n) * C_tan + 2 ^ n * K_ν + 2 ^ n * C_tan))
    (h1 : |a₁| * |b₁| ≤ (n : ℝ) * 2 ^ (2 * n) * C_tan * r ^ γ₀ * R ^ (1 - (n : ℝ)))
    (h2 : a₂ * |b₂| ≤ 2 ^ n * K_ν * r ^ γ₀ * R ^ (1 - (n : ℝ)))
    (h3 : a₂ * |t₃| ≤ 2 ^ n * C_tan * r ^ γ₀ * R ^ (1 - (n : ℝ))) (ha₂ : 0 ≤ a₂) :
    c_n * |a₁ * b₁ + a₂ * b₂ + a₂ * t₃| ≤ max C_ws C_hd * r ^ γ₀ * R ^ (1 - (n : ℝ)) := by
  have htri : |a₁ * b₁ + a₂ * b₂ + a₂ * t₃| ≤ |a₁| * |b₁| + a₂ * |b₂| + a₂ * |t₃| := by
    refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) ?_) <;>
      simp [abs_mul, abs_of_nonneg ha₂]
  calc c_n * |a₁ * b₁ + a₂ * b₂ + a₂ * t₃|
      ≤ c_n * (|a₁| * |b₁| + a₂ * |b₂| + a₂ * |t₃|) := mul_le_mul_of_nonneg_left htri hc_n
    _ ≤ c_n * ((n : ℝ) * 2 ^ (2 * n) * C_tan * r ^ γ₀ * R ^ (1 - (n : ℝ)) +
          2 ^ n * K_ν * r ^ γ₀ * R ^ (1 - (n : ℝ)) + 2 ^ n * C_tan * r ^ γ₀ * R ^ (1 - (n : ℝ))) :=
        mul_le_mul_of_nonneg_left (add_le_add (add_le_add h1 h2) h3) hc_n
    _ = C_hd * r ^ γ₀ * R ^ (1 - (n : ℝ)) := by rw [hC_hd]; ring
    _ ≤ max C_ws C_hd * r ^ γ₀ * R ^ (1 - (n : ℝ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right C_ws C_hd)
          (Real.rpow_nonneg hr _)) (Real.rpow_nonneg hR _)

private lemma isHolderWeaklySingularKernel_normalLaplace {n : ℕ} (hn : 3 ≤ n) {γ₀ : ℝ≥0}
    (hγ₀ : 0 < γ₀) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (γ₀ : ℝ) Ω) (isAdjoint : Bool) (ε : ℝ)
    (hε : |ε| = 1) :
    ∃ C > 0, IsHolderWeaklySingularKernel n (γ₀ : ℝ) (γ₀ : ℝ) C (frontier Ω)
      (fun x y ↦ ε * fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (x - y)
        (TauCeti.PDE.c1OutwardNormal (by omega : 0 < n) Ω (if isAdjoint then x else y))) := by
  have hn0 : 0 < n := by omega
  have hn2 : n ≠ 2 := by omega
  have hγ_pos : 0 < (γ₀ : ℝ) := hγ₀
  obtain ⟨_, _, _, _, _, hck⟩ := TauCeti.PDE.isBoundedCkHolderDomain_iff.mp hΩ
  have hγ_le : (γ₀ : ℝ) ≤ 1 := (MeasureTheory.hasCkHolderBoundary_iff.mp hck).2.2.2.1
  have hC1 := HolderPotential.isC1Domain_of_isBoundedCkHolderDomain hΩ
  obtain ⟨K_ν, hK_ν⟩ :=
    HolderPotential.holderOnWith_c1OutwardNormal_of_isBoundedCkHolderDomain hγ_le hΩ
  obtain ⟨C_tan, hC_tan, htan⟩ := abs_inner_c1OutwardNormal_sub_le_rpow hΩ
  let c_n : ℝ := ((n : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin n)) 1))⁻¹
  have hc_n : 0 < c_n := by
    have hv := TauCeti.volume_real_unitBall_pos n
    dsimp [c_n]; positivity
  let C_ws : ℝ := c_n * C_tan
  let C_hd : ℝ := c_n * ((n : ℝ) * 2 ^ (2 * n) * C_tan + 2 ^ n * (K_ν : ℝ) + 2 ^ n * C_tan)
  refine ⟨max C_ws C_hd, lt_max_of_lt_left (mul_pos hc_n hC_tan), ?_⟩
  rw [isHolderWeaklySingularKernel_iff, isWeaklySingularKernel_iff]
  refine ⟨⟨hγ_pos, le_max_of_le_left (mul_pos hc_n hC_tan).le, ?_, fun x hx y hy hxy ↦ ?_⟩,
    hγ_pos, hγ_le, fun x₁ hx₁ x₂ hx₂ y hy h1y _ hsep ↦ ?_⟩
  · cases isAdjoint
    · exact continuous_const.continuousOn.mul (continuousOn_fderiv_laplace_sub_clm hC1 Prod.snd
        continuous_snd fun _ hp ↦ hp.2.1)
    · exact continuous_const.continuousOn.mul (continuousOn_fderiv_laplace_sub_clm hC1 Prod.fst
        continuous_fst fun _ hp ↦ hp.1)
  · rw [abs_mul, hε, one_mul, HolderPotential.fderiv_laplaceFundamentalSolution_apply hn2,
      abs_mul, abs_mul, abs_of_nonneg hc_n.le, abs_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
    cases isAdjoint
    · change c_n * ‖x - y‖ ^ (-(n : ℝ)) * |⟪x - y, TauCeti.PDE.c1OutwardNormal hn0 Ω y⟫_ℝ| ≤ _
      rw [real_inner_comm]
      exact c1_kernel_weak_le hc_n.le rfl (norm_sub_pos_iff.mpr hxy) (htan x hx y hy)
    · change c_n * ‖x - y‖ ^ (-(n : ℝ)) * |⟪x - y, TauCeti.PDE.c1OutwardNormal hn0 Ω x⟫_ℝ| ≤ _
      rw [show ⟪x - y, TauCeti.PDE.c1OutwardNormal hn0 Ω x⟫_ℝ =
          -⟪TauCeti.PDE.c1OutwardNormal hn0 Ω x, y - x⟫_ℝ by
        rw [real_inner_comm, show x - y = -(y - x) by abel, inner_neg_right], abs_neg]
      exact c1_kernel_weak_le hc_n.le rfl (norm_sub_pos_iff.mpr hxy)
        (by simpa [norm_sub_rev] using htan y hy x hx)
  · by_cases hx12 : x₁ = x₂
    · subst hx12; simp [Real.zero_rpow hγ_pos.ne']
    · let r := ‖x₁ - x₂‖; let R := ‖x₁ - y‖
      have hr : 0 < r := norm_sub_pos_iff.mpr hx12
      have hR : 0 < R := norm_sub_pos_iff.mpr h1y
      have hrR : r ≤ R := by dsimp [r, R]; linarith
      obtain ⟨hv_neg, hpow_diff⟩ := c1_kernel_sep_bounds hn h1y hsep
      let ν := TauCeti.PDE.c1OutwardNormal hn0 Ω
      rw [show -((n : ℝ) - 1 + (γ₀ : ℝ) - (γ₀ : ℝ)) = 1 - (n : ℝ) by ring]
      let ν₁ := if isAdjoint then ν x₁ else ν y
      let ν₂ := if isAdjoint then ν x₂ else ν y
      let νd := if isAdjoint then ν x₁ - ν x₂ else ν y - ν x₁
      let u₂ := if isAdjoint then x₁ - y else x₁ - x₂
      let ν₃ := if isAdjoint then ν x₂ else ν x₁
      have hid : ε * fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (x₁ - y) ν₁ -
            ε * fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (x₂ - y) ν₂ =
            ε * (c_n * ((R ^ (-(n : ℝ)) - ‖x₂ - y‖ ^ (-(n : ℝ))) * ⟪x₁ - y, ν₁⟫_ℝ +
              ‖x₂ - y‖ ^ (-(n : ℝ)) * ⟪u₂, νd⟫_ℝ + ‖x₂ - y‖ ^ (-(n : ℝ)) * ⟪x₁ - x₂, ν₃⟫_ℝ)) := by
        rw [HolderPotential.fderiv_laplaceFundamentalSolution_apply hn2,
          HolderPotential.fderiv_laplaceFundamentalSolution_apply hn2]
        have h1 : ⟪x₁ - y, ν₁⟫_ℝ - ⟪x₂ - y, ν₂⟫_ℝ = ⟪u₂, νd⟫_ℝ + ⟪x₁ - x₂, ν₃⟫_ℝ := by
          cases isAdjoint <;> dsimp [ν₁, ν₂, νd, u₂, ν₃] <;>
            simp only [inner_sub_left, inner_sub_right] <;> ring
        change ε * (c_n * R ^ (-(n : ℝ)) * ⟪x₁ - y, ν₁⟫_ℝ) -
            ε * (c_n * ‖x₂ - y‖ ^ (-(n : ℝ)) * ⟪x₂ - y, ν₂⟫_ℝ) = _
        linear_combination (ε * c_n * ‖x₂ - y‖ ^ (-(n : ℝ))) * h1
      have htan1 : |⟪x₁ - y, ν₁⟫_ℝ| ≤ C_tan * R ^ (1 + (γ₀ : ℝ)) := by
        cases isAdjoint
        · dsimp [ν₁]; rw [real_inner_comm]; exact htan x₁ hx₁ y hy
        · dsimp [ν₁]; rw [real_inner_comm, show x₁ - y = -(y - x₁) by abel,
            inner_neg_right, abs_neg]
          simpa [R, norm_sub_rev] using htan y hy x₁ hx₁
      have hterm1 := c1_kernel_term1_le hγ_le hC_tan.le hr hR hrR hpow_diff htan1 (abs_nonneg _)
      have hterm2 : ‖x₂ - y‖ ^ (-(n : ℝ)) * |⟪u₂, νd⟫_ℝ| ≤
          2 ^ n * (K_ν : ℝ) * r ^ (γ₀ : ℝ) * R ^ (1 - (n : ℝ)) := by
        cases isAdjoint
        · have hν_diff : ‖ν y - ν x₁‖ ≤ (K_ν : ℝ) * R ^ (γ₀ : ℝ) := by
            simpa [dist_eq_norm, norm_sub_rev, R, ν] using hK_ν.dist_le hy hx₁
          have hcs := (abs_real_inner_le_norm (x₁ - x₂) (ν y - ν x₁)).trans
            (mul_le_mul_of_nonneg_left hν_diff (norm_nonneg _))
          have hr_le := rpow_ratio_le_of_sep hr hR hrR hγ_le
          have ha : R ^ (-(n : ℝ)) * R ^ (γ₀ : ℝ) = R ^ ((γ₀ : ℝ) - 1) * R ^ (1 - (n : ℝ)) := by
            rw [← Real.rpow_add hR, ← Real.rpow_add hR]; congr 1; ring
          calc _ ≤ (2 ^ n * R ^ (-(n : ℝ))) * (r * ((K_ν : ℝ) * R ^ (γ₀ : ℝ))) :=
                  mul_le_mul hv_neg hcs (abs_nonneg _) (by positivity)
            _ = 2 ^ n * (K_ν : ℝ) * ((r * R ^ ((γ₀ : ℝ) - 1)) * R ^ (1 - (n : ℝ))) := by
                  calc _ = 2 ^ n * (K_ν : ℝ) * (r * (R ^ (-(n : ℝ)) * R ^ (γ₀ : ℝ))) := by ring
                    _ = _ := by rw [ha]; ring
            _ ≤ 2 ^ n * (K_ν : ℝ) * (r ^ (γ₀ : ℝ) * R ^ (1 - (n : ℝ))) := by gcongr
            _ = _ := by ring
        · have hν_diff : ‖ν x₁ - ν x₂‖ ≤ (K_ν : ℝ) * r ^ (γ₀ : ℝ) := by
            simpa [dist_eq_norm, r, ν] using hK_ν.dist_le hx₁ hx₂
          have hcs := (abs_real_inner_le_norm (x₁ - y) (ν x₁ - ν x₂)).trans
            (mul_le_mul_of_nonneg_left hν_diff (norm_nonneg _))
          have ha : R ^ (-(n : ℝ)) * R = R ^ (1 - (n : ℝ)) := by
            calc _ = R ^ (-(n : ℝ)) * R ^ (1 : ℝ) := by rw [Real.rpow_one]
              _ = _ := by rw [← Real.rpow_add hR]; congr 1; ring
          calc _ ≤ (2 ^ n * R ^ (-(n : ℝ))) * (R * ((K_ν : ℝ) * r ^ (γ₀ : ℝ))) :=
                  mul_le_mul hv_neg hcs (abs_nonneg _) (by positivity)
            _ = 2 ^ n * (K_ν : ℝ) * r ^ (γ₀ : ℝ) * (R ^ (-(n : ℝ)) * R) := by ring
            _ = _ := by rw [ha]
      have htan3 : |⟪x₁ - x₂, ν₃⟫_ℝ| ≤ C_tan * r ^ (1 + (γ₀ : ℝ)) := by
        cases isAdjoint
        · dsimp [ν₃]; rw [real_inner_comm, show x₁ - x₂ = -(x₂ - x₁) by abel,
            inner_neg_right, abs_neg]
          simpa [r, norm_sub_rev] using htan x₂ hx₂ x₁ hx₁
        · dsimp [ν₃]; rw [real_inner_comm]; exact htan x₁ hx₁ x₂ hx₂
      have hterm3 := c1_kernel_term3_le hC_tan.le hr hR hrR hv_neg htan3 (abs_nonneg _)
      cases isAdjoint <;> dsimp [ν₁, ν₂, νd, u₂, ν₃] at hid hterm1 hterm2 hterm3 ⊢ <;>
        · rw [hid, abs_mul, hε, one_mul, abs_mul, abs_of_nonneg hc_n.le]
          exact c1_kernel_diff_combine_le hc_n.le hr.le hR.le rfl hterm1 hterm2 hterm3
            (Real.rpow_nonneg (norm_nonneg _) _)

/-- The Laplace double-layer kernel `(x, y) ↦ -fderiv ℝ S_n (x - y) (ν_Ω y)` (`n ≥ 3`) on a
bounded $C^{1,\gamma_0}$ domain ($0 < \gamma_0 \le 1$) is a `(γ₀, γ₀)`-Hölder weakly singular
kernel on `frontier Ω`. -/
theorem isHolderWeaklySingularKernel_doubleLayer {n : ℕ} (hn : 3 ≤ n) {γ₀ : ℝ≥0}
    (hγ₀ : 0 < γ₀) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (γ₀ : ℝ) Ω) :
    ∃ C > 0, IsHolderWeaklySingularKernel n (γ₀ : ℝ) (γ₀ : ℝ) C (frontier Ω)
      (fun x y ↦ -fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (x - y)
        (TauCeti.PDE.c1OutwardNormal (by omega : 0 < n) Ω y)) := by
  simpa using isHolderWeaklySingularKernel_normalLaplace hn hγ₀ hΩ false (-1) (by norm_num)

/-- The Laplace adjoint double-layer kernel `(x, y) ↦ fderiv ℝ S_n (x - y) (ν_Ω x)` (`n ≥ 3`) on
a bounded $C^{1,\gamma_0}$ domain ($0 < \gamma_0 \le 1$) is a `(γ₀, γ₀)`-Hölder weakly singular
kernel on `frontier Ω`. -/
theorem isHolderWeaklySingularKernel_adjointDoubleLayer {n : ℕ} (hn : 3 ≤ n) {γ₀ : ℝ≥0}
    (hγ₀ : 0 < γ₀) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (γ₀ : ℝ) Ω) :
    ∃ C > 0, IsHolderWeaklySingularKernel n (γ₀ : ℝ) (γ₀ : ℝ) C (frontier Ω)
      (fun x y ↦ fderiv ℝ (HolderPotential.laplaceFundamentalSolution n) (x - y)
        (TauCeti.PDE.c1OutwardNormal (by omega : 0 < n) Ω x)) := by
  simpa using isHolderWeaklySingularKernel_normalLaplace hn hγ₀ hΩ true 1 (by norm_num)

/-- Bounded single-layer boundary operator on Hölder spaces (`n ≥ 3`, `0 < β < 1`). -/
def singleLayerBoundaryHolderCLM {n : ℕ} (hn : 3 ≤ n) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω) (α : ℝ≥0) {β : ℝ≥0} (hβ0 : 0 < (β : ℝ))
    (hβ1 : (β : ℝ) < 1) :
    TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] TauCeti.HolderSpace β (frontier Ω) ℝ :=
  surfaceKernelOpCLM (by omega : 2 ≤ n) hΩ
    (isHolderWeaklySingularKernel_laplaceFundamentalSolution hn (frontier Ω)).choose_spec.2
    α hβ0 (by simpa only [min_self] using hβ1)

@[simp]
theorem singleLayerBoundaryHolderCLM_apply {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {α β : ℝ≥0} (hβ0 : 0 < (β : ℝ)) (hβ1 : (β : ℝ) < 1)
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (x : frontier Ω) :
    singleLayerBoundaryHolderCLM hn hΩ α hβ0 hβ1 μ x =
      HolderPotential.singleLayerBoundaryOp Ω
        (HolderPotential.extFrontierFun Ω (fun z ↦ μ z)) x.1 := by
  rw [singleLayerBoundaryHolderCLM, surfaceKernelOpCLM_apply, surfaceKernelIntegral_singleLayer]

/-- The single-layer boundary operator is compact on `TauCeti.HolderSpace α (frontier Ω) ℝ` for
`n ≥ 3` and `0 < α < 1`. -/
theorem isCompactOperator_singleLayerBoundaryHolderCLM {n : ℕ} (hn : 3 ≤ n)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : MeasureTheory.IsBoundedLipschitzDomain Ω)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hα1 : (α : ℝ) < 1) :
    IsCompactOperator ⇑(singleLayerBoundaryHolderCLM hn hΩ α hα0 hα1) :=
  isCompactOperator_surfaceKernelOpCLM (by omega : 2 ≤ n) hΩ
    (isHolderWeaklySingularKernel_laplaceFundamentalSolution hn (frontier Ω)).choose_spec.2
    hα0 (by simpa only [min_self] using hα1)

/-- Bounded double-layer boundary operator on Hölder spaces on a bounded $C^{1,\gamma_0}$ domain
(`n ≥ 3`, `0 < β < γ₀ ≤ 1`). -/
def doubleLayerBoundaryHolderCLM {n : ℕ} (hn : 3 ≤ n) {γ₀ : ℝ≥0} (hγ₀ : 0 < γ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (γ₀ : ℝ) Ω)
    (α : ℝ≥0) {β : ℝ≥0} (hβ0 : 0 < (β : ℝ)) (hβγ : (β : ℝ) < (γ₀ : ℝ)) :
    TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] TauCeti.HolderSpace β (frontier Ω) ℝ :=
  surfaceKernelOpCLM (by omega : 2 ≤ n) hΩ.isBoundedLipschitzDomain
    (isHolderWeaklySingularKernel_doubleLayer hn hγ₀ hΩ).choose_spec.2
    α hβ0 (by simpa only [min_self] using hβγ)

@[simp]
theorem doubleLayerBoundaryHolderCLM_apply {n : ℕ} (hn : 3 ≤ n) {γ₀ : ℝ≥0} (hγ₀ : 0 < γ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (γ₀ : ℝ) Ω)
    {α β : ℝ≥0} (hβ0 : 0 < (β : ℝ)) (hβγ : (β : ℝ) < (γ₀ : ℝ))
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (x : frontier Ω) :
    doubleLayerBoundaryHolderCLM hn hγ₀ hΩ α hβ0 hβγ μ x =
      HolderPotential.doubleLayerBoundaryOp (by omega : 0 < n) Ω
        (HolderPotential.extFrontierFun Ω (fun z ↦ μ z)) x.1 := by
  rw [doubleLayerBoundaryHolderCLM, surfaceKernelOpCLM_apply, surfaceKernelIntegral_doubleLayer]

/-- The double-layer boundary operator is compact on `TauCeti.HolderSpace α (frontier Ω) ℝ` for
`n ≥ 3` and `0 < α < γ₀ ≤ 1`. -/
theorem isCompactOperator_doubleLayerBoundaryHolderCLM {n : ℕ} (hn : 3 ≤ n) {γ₀ : ℝ≥0}
    (hγ₀ : 0 < γ₀) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (γ₀ : ℝ) Ω)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hαγ : (α : ℝ) < (γ₀ : ℝ)) :
    IsCompactOperator ⇑(doubleLayerBoundaryHolderCLM hn hγ₀ hΩ α hα0 hαγ) :=
  isCompactOperator_surfaceKernelOpCLM (by omega : 2 ≤ n) hΩ.isBoundedLipschitzDomain
    (isHolderWeaklySingularKernel_doubleLayer hn hγ₀ hΩ).choose_spec.2
    hα0 (by simpa only [min_self] using hαγ)

/-- Bounded adjoint double-layer boundary operator on Hölder spaces on a bounded $C^{1,\gamma_0}$
domain (`n ≥ 3`, `0 < β < γ₀ ≤ 1`). -/
def adjointDoubleLayerHolderCLM {n : ℕ} (hn : 3 ≤ n) {γ₀ : ℝ≥0} (hγ₀ : 0 < γ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (γ₀ : ℝ) Ω)
    (α : ℝ≥0) {β : ℝ≥0} (hβ0 : 0 < (β : ℝ)) (hβγ : (β : ℝ) < (γ₀ : ℝ)) :
    TauCeti.HolderSpace α (frontier Ω) ℝ →L[ℝ] TauCeti.HolderSpace β (frontier Ω) ℝ :=
  surfaceKernelOpCLM (by omega : 2 ≤ n) hΩ.isBoundedLipschitzDomain
    (isHolderWeaklySingularKernel_adjointDoubleLayer hn hγ₀ hΩ).choose_spec.2
    α hβ0 (by simpa only [min_self] using hβγ)

@[simp]
theorem adjointDoubleLayerHolderCLM_apply {n : ℕ} (hn : 3 ≤ n) {γ₀ : ℝ≥0} (hγ₀ : 0 < γ₀)
    {Ω : Set (EuclideanSpace ℝ (Fin n))} (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (γ₀ : ℝ) Ω)
    {α β : ℝ≥0} (hβ0 : 0 < (β : ℝ)) (hβγ : (β : ℝ) < (γ₀ : ℝ))
    (μ : TauCeti.HolderSpace α (frontier Ω) ℝ) (x : frontier Ω) :
    adjointDoubleLayerHolderCLM hn hγ₀ hΩ α hβ0 hβγ μ x =
      HolderPotential.doubleLayerAdjointBoundaryOp (by omega : 0 < n) Ω
        (HolderPotential.extFrontierFun Ω (fun z ↦ μ z)) x.1 := by
  rw [adjointDoubleLayerHolderCLM, surfaceKernelOpCLM_apply,
    surfaceKernelIntegral_adjointDoubleLayer]

/-- The adjoint double-layer boundary operator is compact on
`TauCeti.HolderSpace α (frontier Ω) ℝ` for `n ≥ 3` and `0 < α < γ₀ ≤ 1`. -/
theorem isCompactOperator_adjointDoubleLayerHolderCLM {n : ℕ} (hn : 3 ≤ n) {γ₀ : ℝ≥0}
    (hγ₀ : 0 < γ₀) {Ω : Set (EuclideanSpace ℝ (Fin n))}
    (hΩ : TauCeti.PDE.IsBoundedCkHolderDomain 1 (γ₀ : ℝ) Ω)
    {α : ℝ≥0} (hα0 : 0 < (α : ℝ)) (hαγ : (α : ℝ) < (γ₀ : ℝ)) :
    IsCompactOperator ⇑(adjointDoubleLayerHolderCLM hn hγ₀ hΩ α hα0 hαγ) :=
  isCompactOperator_surfaceKernelOpCLM (by omega : 2 ≤ n) hΩ.isBoundedLipschitzDomain
    (isHolderWeaklySingularKernel_adjointDoubleLayer hn hγ₀ hΩ).choose_spec.2
    hα0 (by simpa only [min_self] using hαγ)

/-! ### 5. Non-Degenerate Unit-Ball Instantiation and Sharpness Examples -/

/-- Non-degenerate unit-ball instantiation: on `B = ball 0 1 ⊆ ℝ³`, the single-layer,
double-layer, and adjoint double-layer operators are all compact on `C^{1/2}(∂B)`. -/
example :
    let B : Set (EuclideanSpace ℝ (Fin 3)) := ball 0 1
    let hB : TauCeti.PDE.IsBoundedCkHolderDomain 1 ((1 : ℝ≥0) : ℝ) B :=
      TauCeti.PDE.isBoundedCkHolderDomain_ball (by omega) le_rfl zero_le_one le_rfl one_pos 0
    IsCompactOperator ⇑(singleLayerBoundaryHolderCLM (β := 1 / 2) le_rfl
      hB.isBoundedLipschitzDomain (1 / 2) (by norm_num) (by norm_num)) ∧
    IsCompactOperator ⇑(doubleLayerBoundaryHolderCLM (β := 1 / 2) le_rfl one_pos hB
      (1 / 2) (by norm_num) (by norm_num)) ∧
    IsCompactOperator ⇑(adjointDoubleLayerHolderCLM (β := 1 / 2) le_rfl one_pos hB
      (1 / 2) (by norm_num) (by norm_num)) := by
  intro B hB
  exact ⟨isCompactOperator_singleLayerBoundaryHolderCLM le_rfl hB.isBoundedLipschitzDomain _ _,
    isCompactOperator_doubleLayerBoundaryHolderCLM le_rfl one_pos hB _ _,
    isCompactOperator_adjointDoubleLayerHolderCLM le_rfl one_pos hB _ _⟩

/-- Sharpness example for `abs_inner_c1OutwardNormal_sub_le_rpow`: on the unit ball
`B = ball 0 1 ⊆ ℝ³`, every pair `x, y ∈ ∂B` satisfies `|⟪ν_B(y), x - y⟫| = (1 / 2) * ‖x - y‖^2`. -/
example (x y : EuclideanSpace ℝ (Fin 3))
    (hx : x ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (hy : y ∈ frontier (ball (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    |⟪TauCeti.PDE.c1OutwardNormal (by omega : 0 < 3)
        (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) y, x - y⟫_ℝ| =
      (2 : ℝ)⁻¹ * ‖x - y‖ ^ (1 + ((1 : ℝ≥0) : ℝ)) := by
  rw [TauCeti.PDE.c1OutwardNormal_ball (by omega) 0 one_pos hy, inv_one, one_smul, sub_zero]
  have hx_norm : ‖x‖ = 1 := by
    rwa [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, mem_sphere,
      dist_zero_right] at hx
  have hy_norm : ‖y‖ = 1 := by
    rwa [frontier_ball (0 : EuclideanSpace ℝ (Fin 3)) one_ne_zero, mem_sphere,
      dist_zero_right] at hy
  have hinner : ⟪y, x - y⟫_ℝ = -(2 : ℝ)⁻¹ * ‖x - y‖ ^ 2 := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq, hy_norm]
    have hsq := norm_sub_sq_real x y; rw [hx_norm, hy_norm, real_inner_comm] at hsq; linarith
  rw [hinner, abs_mul, abs_neg, abs_of_nonneg (by positivity), abs_of_nonneg (sq_nonneg _)]
  norm_num [Real.rpow_two]

end LayerPotentialOperators

end PaperLib.Analysis.PDE.SchauderLayerFoundation

end
