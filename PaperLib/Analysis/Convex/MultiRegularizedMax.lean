/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.RegularizedMax
public import Mathlib.Analysis.Convolution
public import Mathlib.Analysis.Fourier.AddCircle
public import TauCeti.RepresentationTheory.Compact.Averaging

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Integral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Demailly's Multivariate Regularized Maximum and Compact-Group Haar Averaging

This module develops Demailly's multivariate smooth convex regularized maximum via genuine
Lebesgue/Bochner convolution on `ι → ℝ`, finite-cover collar gluing, and compact-group Haar
averaging of convex subsolutions:

1. **Multivariate regularized maximum (`TauCeti.demaillyRegMax`)**: convolution average of
   `h ↦ max_j (t_j + η_j h_j)` against `∏ j, TauCeti.regKernel (h j)`, boundary evaluations,
   reindexing invariance, and rescaled / Euclidean convolution identities when `∀ j, 0 < η j`.
2. **Fundamental properties**: coordinatewise monotonicity, global convexity, two-sided sandwich
   `max_j t_j ≤ M_η(t) ≤ max_j (t_j + η_j)`, inactive-subset and single-coordinate elimination,
   and diagonal translation equivariance `M_η(t + a) = M_η(t) + a`.
3. **Smoothness, simplex gradient, convex gluing, and collar smoothness**: `C^∞` regularity,
   simplex partial derivatives (`∂_j M_η ≥ 0`, `∑ ∂_j M_η = 1`), chain rule, second-order
   convexity, abstract convex subsolution gluing, and finite-cover collar gluing
   (`TauCeti.demaillyRegMaxCover`).
4. **Compact-group measure averaging (`TauCeti.measureAverage`)**: normalized Bochner measure
   averages on groups (`@[to_additive]`), compatibility with `TauCeti.haarAverage` on `C(G, E)`,
   translation/orbit invariance, strict upper bounds on compact spaces, and Jensen's inequality for
   convex subsolutions on closed and open convex domains.
5. **`[Nontrivial]` witnesses**: strict corner smoothing `0 < M_{(1,1)}(0,0) < 1` and inactive
   elimination `M_{(1,1)}(0,3) = 3` on `Fin 2 → ℝ`, plus a Haar-averaging witness on
   `AddCircle (1 : ℝ)`.

## Main declarations

* `TauCeti.demaillyRegMax`, `TauCeti.demaillyRegMax_zero`, `TauCeti.demaillyRegMax_unique`,
  `TauCeti.demaillyRegMax_congr_equiv`, `TauCeti.demaillyRegMax_eq_integral_div`,
  `TauCeti.demaillyRegMax_eq_integral_sub_div`, `TauCeti.demaillyRegMax_eq_convolution`,
  `TauCeti.demaillyRegMax_mono`, `TauCeti.convexOn_demaillyRegMax`,
  `TauCeti.sup'_le_demaillyRegMax`, `TauCeti.demaillyRegMax_le_sup'_add`,
  `TauCeti.demaillyRegMax_eq_restrict_subtype`, `TauCeti.demaillyRegMax_eq_erase`,
  `TauCeti.demaillyRegMax_eq_erase_finset`, `TauCeti.demaillyRegMax_add_const`.
* `TauCeti.contDiff_demaillyRegMax`, `TauCeti.fderiv_demaillyRegMax_single_nonneg`,
  `TauCeti.sum_fderiv_demaillyRegMax_single`, `TauCeti.fderiv_demaillyRegMax_comp`,
  `TauCeti.fderiv_fderiv_demaillyRegMax_nonneg`, `TauCeti.convex_weighted_subsolution_lt`,
  `TauCeti.demaillyRegMax_subsolution_lt`, `TauCeti.demaillyRegMaxCover`,
  `TauCeti.contDiffOn_demaillyRegMaxCover`, `TauCeti.fderiv_demaillyRegMaxCover`,
  `TauCeti.demaillyRegMaxCover_subsolution_lt`.
* `TauCeti.measureAverage`, `TauCeti.measureAverage_haarProb_eq_haarAverage`,
  `TauCeti.measureAverage_mul_left`, `TauCeti.measureAverage_add_left`,
  `TauCeti.measureAverage_smul_invariant`, `TauCeti.measureAverage_lt_const_of_continuous`,
  `TauCeti.measureAverage_map_le`, `TauCeti.measureAverage_subsolution_lt`,
  `TauCeti.measureAverage_mem_and_subsolution_lt_of_isOpen`,
  `TauCeti.demaillyRegMax_finTwo_zero_pos_lt_one`, `TauCeti.demaillyRegMax_finTwo_inactive_eq`,
  `TauCeti.measureAverage_addCircle_witness`.
-/

public section
noncomputable section

open Filter MeasureTheory Metric Set
open scoped ContDiff Convolution Topology

namespace TauCeti

/-! ### Part 1: Kernel Properties and Definition of `demaillyRegMax` -/

section KernelHelpers

private def unitBump : ContDiffBump (0 : ℝ) := ⟨(2⁻¹ : ℝ), 1, by norm_num, by norm_num⟩

private lemma regKernel_eq_unitBump (s : ℝ) : regKernel s = unitBump.normed volume s :=
  regKernel_def s

private lemma abs_lt_one_of_regKernel_ne_zero {s : ℝ} (hs : regKernel s ≠ 0) : |s| < 1 := by
  have hmem : s ∈ Function.support (unitBump.normed volume) := by
    rwa [Function.mem_support, ← regKernel_eq_unitBump]
  rwa [ContDiffBump.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs] at hmem

private lemma regKernel_pos_of_abs_lt_one {s : ℝ} (hs : |s| < 1) : 0 < regKernel s := by
  rw [regKernel_eq_unitBump]
  have hmem : s ∈ Function.support (unitBump.normed volume) := by
    rwa [ContDiffBump.support_normed_eq, mem_ball_zero_iff, Real.norm_eq_abs]
  exact lt_of_le_of_ne (unitBump.nonneg_normed s) (Ne.symm hmem)

private lemma integral_regKernel_eq_one : ∫ s : ℝ, regKernel s = 1 := by
  simp_rw [regKernel_eq_unitBump]; exact unitBump.integral_normed

private lemma integral_mul_regKernel_eq_zero : ∫ s : ℝ, s * regKernel s = 0 := by
  have hneg : ∫ s : ℝ, (-s) * regKernel (-s) = ∫ s : ℝ, s * regKernel s := by
    simpa [smul_eq_mul, Module.finrank_self] using
      Measure.integral_comp_smul (volume : Measure ℝ) (fun s ↦ s * regKernel s) (-1 : ℝ)
  have hodd : ∫ s : ℝ, (-s) * regKernel (-s) = -(∫ s : ℝ, s * regKernel s) := by
    simp_rw [regKernel_neg, neg_mul, integral_neg]
  linarith

private lemma prod_regKernel_nonneg {ι : Type*} [Fintype ι] (h : ι → ℝ) :
    0 ≤ ∏ j, regKernel (h j) := Finset.prod_nonneg fun j _ ↦ regKernel_nonneg (h j)

private lemma continuous_prod_regKernel {ι : Type*} [Fintype ι] :
    Continuous (fun h : ι → ℝ ↦ ∏ j, regKernel (h j)) :=
  continuous_finsetProd Finset.univ fun j _ ↦ continuous_regKernel.comp (continuous_apply j)

private lemma hasCompactSupport_prod_regKernel {ι : Type*} [Fintype ι] :
    HasCompactSupport (fun h : ι → ℝ ↦ ∏ j, regKernel (h j)) :=
  HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun _ : ι ↦ isCompact_Icc (a := (-1 : ℝ)) (b := 1)) fun _ hh j _ ↦
    let hlt := abs_lt.mp (abs_lt_one_of_regKernel_ne_zero fun h0 ↦
      hh (Finset.prod_eq_zero (Finset.mem_univ j) h0))
    ⟨hlt.1.le, hlt.2.le⟩

private lemma integrable_mul_prod_regKernel {ι : Type*} [Fintype ι] {f : (ι → ℝ) → ℝ}
    (hf : Continuous f) : Integrable (fun h : ι → ℝ ↦ f h * ∏ j, regKernel (h j)) volume :=
  (hf.mul continuous_prod_regKernel).integrable_of_hasCompactSupport
    hasCompactSupport_prod_regKernel.mul_left

private lemma integral_prod_regKernel_eq_one {ι : Type*} [Fintype ι] :
    ∫ h : ι → ℝ, ∏ j, regKernel (h j) = 1 := by
  rw [integral_fintype_prod_volume_eq_prod]; simp [integral_regKernel_eq_one]

private lemma integral_coord_mul_prod_regKernel {ι : Type*} [Fintype ι] (k : ι) :
    ∫ h : ι → ℝ, h k * ∏ j, regKernel (h j) = 0 := by
  classical
  have hfun : (fun h : ι → ℝ ↦ h k * ∏ j, regKernel (h j)) =
      fun h : ι → ℝ ↦ ∏ j, (if j = k then h j * regKernel (h j) else regKernel (h j)) := by
    funext h
    rw [← Finset.mul_prod_erase Finset.univ (fun j ↦ regKernel (h j)) (Finset.mem_univ k),
      ← Finset.mul_prod_erase Finset.univ
        (fun j ↦ if j = k then h j * regKernel (h j) else regKernel (h j)) (Finset.mem_univ k)]
    simp only [↓reduceIte, mul_assoc]; congr 2
    exact Finset.prod_congr rfl fun j hj ↦ by simp [Finset.ne_of_mem_erase hj]
  rw [hfun, integral_fintype_prod_volume_eq_prod
    (f := fun j x ↦ if j = k then x * regKernel x else regKernel x)]
  exact Finset.prod_eq_zero (Finset.mem_univ k) (by simpa using integral_mul_regKernel_eq_zero)

private lemma integral_affine_mul_prod_regKernel {ι : Type*} [Fintype ι] (a b : ℝ) (k : ι) :
    ∫ h : ι → ℝ, (a + b * h k) * ∏ j, regKernel (h j) = a := by
  have hi1 := integrable_mul_prod_regKernel (ι := ι) (f := fun _ ↦ a) continuous_const
  have hi2 := (integrable_mul_prod_regKernel (ι := ι) (continuous_apply k)).const_mul b
  rw [show (fun h : ι → ℝ ↦ (a + b * h k) * ∏ j, regKernel (h j)) =
      fun h ↦ a * ∏ j, regKernel (h j) + b * (h k * ∏ j, regKernel (h j)) from funext fun _ ↦ by
      ring,
    integral_add hi1 hi2, integral_const_mul, integral_prod_regKernel_eq_one, mul_one,
    integral_const_mul, integral_coord_mul_prod_regKernel k, mul_zero, add_zero]

private lemma abs_lt_one_of_prod_regKernel_ne_zero {ι : Type*} [Fintype ι] {h : ι → ℝ}
    (hh : ∏ j, regKernel (h j) ≠ 0) (j : ι) : |h j| < 1 :=
  abs_lt_one_of_regKernel_ne_zero fun h0 ↦ hh (Finset.prod_eq_zero (Finset.mem_univ j) h0)

private lemma map_diag_mul_volume {ι : Type*} [Fintype ι] {η : ι → ℝ} (hη : ∀ j, 0 < η j) :
    Measure.map (fun h : ι → ℝ ↦ fun j ↦ η j * h j) volume =
      ENNReal.ofReal (∏ j, (η j)⁻¹) • (volume : Measure (ι → ℝ)) := by
  have hmeas : Measurable (fun h : ι → ℝ ↦ fun j ↦ η j * h j) :=
    measurable_pi_iff.mpr fun j ↦ measurable_const.mul (measurable_pi_apply j)
  let c : ι → NNReal := fun j ↦ ⟨(η j)⁻¹, (inv_pos.mpr (hη j)).le⟩
  let ν : ι → Measure ℝ := fun j ↦ c j • (volume : Measure ℝ)
  have hν : ∀ j (s : Set ℝ), ν j s = ENNReal.ofReal (η j)⁻¹ * volume s := fun j s ↦ by
    dsimp only [ν]; rw [← Measure.coe_nnreal_smul, smul_apply, smul_eq_mul,
      ENNReal.ofReal_eq_coe_nnreal (inv_pos.mpr (hη j)).le]; rfl
  have h1 : Measure.map (fun h : ι → ℝ ↦ fun j ↦ η j * h j) volume = Measure.pi ν := by
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hmeas (MeasurableSet.univ_pi hs),
      show (fun h : ι → ℝ ↦ fun j ↦ η j * h j) ⁻¹' Set.univ.pi s =
        Set.univ.pi (fun j ↦ (fun x : ℝ ↦ η j * x) ⁻¹' s j) by ext h; simp [Set.mem_pi],
      volume_pi_pi (α := fun _ : ι ↦ ℝ)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [hν]; simpa [smul_eq_mul, abs_of_pos (inv_pos.mpr (hη j)), Module.finrank_self] using
      Measure.addHaar_preimage_smul (volume : Measure ℝ) (hη j).ne' (s j)
  have h2 : ENNReal.ofReal (∏ j, (η j)⁻¹) • (volume : Measure (ι → ℝ)) = Measure.pi ν := by
    refine (Measure.pi_eq fun s _ ↦ ?_).symm
    rw [smul_apply, smul_eq_mul, volume_pi_pi (α := fun _ : ι ↦ ℝ),
      ENNReal.ofReal_prod_of_nonneg fun j _ ↦ (inv_pos.mpr (hη j)).le, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun j _ ↦ (hν j (s j)).symm
  exact h1.trans h2.symm

end KernelHelpers

section DefinitionAndChangeOfVars

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Demailly's multivariate regularized maximum:** convolution average
`∫ h : ι → ℝ, (max_j (t j + η j * h j)) * ∏ j, regKernel (h j)`. -/
def demaillyRegMax (η t : ι → ℝ) : ℝ :=
  ∫ h : ι → ℝ,
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j * h j) * ∏ j, regKernel (h j)

/-- Definitional formula for `TauCeti.demaillyRegMax`. -/
theorem demaillyRegMax_def (η t : ι → ℝ) :
    demaillyRegMax η t = ∫ h : ι → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j * h j) * ∏ j, regKernel (h j) := by
  rw [demaillyRegMax]

/-- The integrand defining `TauCeti.demaillyRegMax` is Lebesgue integrable for all `η` and `t`. -/
theorem integrable_demaillyRegMax_integrand (η t : ι → ℝ) :
    Integrable (fun h : ι → ℝ ↦
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j * h j) * ∏ j, regKernel (h j))
      volume :=
  integrable_mul_prod_regKernel (Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
    continuous_const.add (continuous_const.mul (continuous_apply j)))

/-- At zero smoothing radii `η = 0`, `TauCeti.demaillyRegMax` reduces to the exact maximum. -/
@[simp, grind =]
theorem demaillyRegMax_zero (t : ι → ℝ) :
    demaillyRegMax (0 : ι → ℝ) t = Finset.univ.sup' Finset.univ_nonempty t := by
  rw [demaillyRegMax_def]
  simp only [Pi.zero_apply, zero_mul, add_zero, integral_const_mul,
    integral_prod_regKernel_eq_one, mul_one]

/-- On a singleton index type `[Unique κ]`, `TauCeti.demaillyRegMax` evaluates to `t default`. -/
@[simp, grind =]
theorem demaillyRegMax_unique {κ : Type*} [Unique κ] (η t : κ → ℝ) :
    demaillyRegMax η t = t default := by
  rw [demaillyRegMax_def, show (fun h : κ → ℝ ↦
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j * h j) * ∏ j, regKernel (h j)) =
      fun h ↦ (t default + η default * h default) * ∏ j, regKernel (h j) from funext fun h ↦ by
    rw [le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by rw [Unique.eq_default j])
      (Finset.le_sup' (f := fun j : κ ↦ t j + η j * h j) (Finset.mem_univ default))],
    integral_affine_mul_prod_regKernel]

/-- `TauCeti.demaillyRegMax` is invariant under reindexing by any equivalence `e : ι' ≃ ι`. -/
theorem demaillyRegMax_congr_equiv {ι' : Type*} [Fintype ι'] [Nonempty ι']
    (e : ι' ≃ ι) (η t : ι → ℝ) : demaillyRegMax (η ∘ e) (t ∘ e) = demaillyRegMax η t := by
  rw [demaillyRegMax_def, demaillyRegMax_def,
    ← (volume_measurePreserving_piCongrLeft (fun _ : ι ↦ ℝ) e).integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
  dsimp only [Function.comp_apply]
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j' : ι' ↦ t (e j') + η (e j') * h j') =
      Finset.univ.sup' Finset.univ_nonempty fun j : ι ↦
        t j + η j * (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e h j) := by
    refine le_antisymm (Finset.sup'_le _ _ fun j' _ ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
    · have hle := Finset.le_sup'
        (f := fun j : ι ↦ t j + η j * (MeasurableEquiv.piCongrLeft (fun _ : ι ↦ ℝ) e h j))
        (Finset.mem_univ (e j'))
      rwa [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply] at hle
    · rw [← e.apply_symm_apply j, MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]
      exact Finset.le_sup' (f := fun j' : ι' ↦ t (e j') + η (e j') * h j')
        (Finset.mem_univ (e.symm j))
  rw [hsup, ← e.prod_comp]; congr 1
  exact Finset.prod_congr rfl fun j' _ ↦ by
    simp [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_apply]

/-- **Change-of-variables identity (centered kernel):** when `∀ j, 0 < η j`,
`demaillyRegMax η t = ∫ v, (max_j (t j + v j)) * ∏ j, (η j)⁻¹ * regKernel (v j / η j)`. -/
theorem demaillyRegMax_eq_integral_div {η : ι → ℝ} (hη : ∀ j, 0 < η j) (t : ι → ℝ) :
    demaillyRegMax η t = ∫ v : ι → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + v j) *
        ∏ j, (η j)⁻¹ * regKernel (v j / η j) := by
  let Φ : (ι → ℝ) ≃ₜ (ι → ℝ) :=
    ⟨⟨fun h j ↦ η j * h j, fun v j ↦ v j / η j,
        fun h ↦ funext fun j ↦ mul_div_cancel_left₀ (h j) (hη j).ne',
        fun v ↦ funext fun j ↦ mul_div_cancel₀ (v j) (hη j).ne'⟩,
      continuous_pi fun j ↦ continuous_const.mul (continuous_apply j),
      continuous_pi fun j ↦ (continuous_apply j : Continuous fun v : ι → ℝ ↦ v j).div_const (η j)⟩
  let g : (ι → ℝ) → ℝ := fun v ↦
    (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + v j) * ∏ j, regKernel (v j / η j)
  have hcomp : ∀ h : ι → ℝ, g (Φ h) =
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j * h j) * ∏ j, regKernel (h j) :=
    fun h ↦ by
      change (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j * h j) *
          ∏ j, regKernel (η j * h j / η j) = _
      congr 1; exact Finset.prod_congr rfl fun j _ ↦ by rw [mul_div_cancel_left₀ (h j) (hη j).ne']
  rw [demaillyRegMax_def]; simp_rw [← hcomp]; rw [← Φ.measurableEmbedding.integral_map]
  change ∫ v : ι → ℝ, g v ∂(Measure.map (fun h : ι → ℝ ↦ fun j ↦ η j * h j) volume) = _
  rw [map_diag_mul_volume hη, integral_smul_measure,
    ENNReal.toReal_ofReal (Finset.prod_nonneg fun j _ ↦ (inv_pos.mpr (hη j)).le),
    smul_eq_mul, ← integral_const_mul]
  exact integral_congr_ae (Eventually.of_forall fun v ↦ by simp [g, Finset.prod_mul_distrib]; ring)

/-- **Change-of-variables identity (shifted kernel):** when `∀ j, 0 < η j`,
`demaillyRegMax η t = ∫ u, (max_j u j) * ∏ j, (η j)⁻¹ * regKernel ((u j - t j) / η j)`. -/
theorem demaillyRegMax_eq_integral_sub_div {η : ι → ℝ} (hη : ∀ j, 0 < η j) (t : ι → ℝ) :
    demaillyRegMax η t = ∫ u : ι → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty u) * ∏ j, (η j)⁻¹ * regKernel ((u j - t j) / η j) := by
  rw [demaillyRegMax_eq_integral_div hη t, ← integral_add_left_eq_self (μ := volume)
    (fun u : ι → ℝ ↦ (Finset.univ.sup' Finset.univ_nonempty u) *
      ∏ j, (η j)⁻¹ * regKernel ((u j - t j) / η j)) t]
  refine integral_congr_ae (Eventually.of_forall fun v ↦ ?_)
  simp only [Pi.add_apply, show ∀ j, (t j + v j - t j) / η j = v j / η j from fun j ↦ by ring]

/-- **Convolution representation:** when `∀ j, 0 < η j`, `demaillyRegMax η` equals the Euclidean
convolution of `u ↦ max_j u j` with `v ↦ ∏ j, (η j)⁻¹ * regKernel (v j / η j)`. -/
theorem demaillyRegMax_eq_convolution {η : ι → ℝ} (hη : ∀ j, 0 < η j) (t : ι → ℝ) :
    demaillyRegMax η t =
      ((fun u : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty u) ⋆[ContinuousLinearMap.mul ℝ ℝ,
          volume] (fun v : ι → ℝ ↦ ∏ j, (η j)⁻¹ * regKernel (v j / η j))) t := by
  rw [demaillyRegMax_eq_integral_sub_div hη t, convolution_def]
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  simp only [ContinuousLinearMap.mul_apply', Pi.sub_apply]; congr 1
  exact Finset.prod_congr rfl fun j _ ↦ by
    rw [show (u j - t j) / η j = -((t j - u j) / η j) by ring, regKernel_neg]

end DefinitionAndChangeOfVars

/-! ### Part 2: Fundamental Properties -/

section FundamentalProperties

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **Coordinatewise monotonicity:** `demaillyRegMax η` is monotone in `t : ι → ℝ`. -/
theorem demaillyRegMax_mono (η : ι → ℝ) : Monotone (demaillyRegMax η) := fun t₁ t₂ hle ↦ by
  rw [demaillyRegMax_def, demaillyRegMax_def]
  refine integral_mono (integrable_demaillyRegMax_integrand η t₁)
    (integrable_demaillyRegMax_integrand η t₂) fun h ↦
      mul_le_mul_of_nonneg_right (Finset.sup'_le _ _ fun j _ ↦ ?_) (prod_regKernel_nonneg h)
  exact (by gcongr; exact hle j : t₁ j + η j * h j ≤ t₂ j + η j * h j).trans
    (Finset.le_sup' (f := fun k ↦ t₂ k + η k * h k) (Finset.mem_univ j))

/-- **Global convexity:** `demaillyRegMax η` is convex on `ℝ^ι` for every `η : ι → ℝ`. -/
theorem convexOn_demaillyRegMax (η : ι → ℝ) : ConvexOn ℝ Set.univ (demaillyRegMax η) := by
  refine ⟨convex_univ, fun t₁ _ t₂ _ a b ha hb hab ↦ ?_⟩
  have hi1 := (integrable_demaillyRegMax_integrand η t₁).const_mul a
  have hi2 := (integrable_demaillyRegMax_integrand η t₂).const_mul b
  rw [demaillyRegMax_def, demaillyRegMax_def, demaillyRegMax_def, smul_eq_mul, smul_eq_mul,
    ← integral_const_mul, ← integral_const_mul, ← integral_add hi1 hi2]
  refine integral_mono (integrable_demaillyRegMax_integrand η (a • t₁ + b • t₂)) (hi1.add hi2)
    fun h ↦ ?_
  have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (a • t₁ + b • t₂) j + η j * h j) ≤
      a * (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t₁ j + η j * h j) +
        b * (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t₂ j + η j * h j) :=
    Finset.sup'_le _ _ fun j _ ↦ by
      have hsplit : (a • t₁ + b • t₂) j + η j * h j =
          a * (t₁ j + η j * h j) + b * (t₂ j + η j * h j) := by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -η j * h j * hab
      rw [hsplit]
      exact add_le_add (mul_le_mul_of_nonneg_left
        (Finset.le_sup' (f := fun k ↦ t₁ k + η k * h k) (Finset.mem_univ j)) ha)
        (mul_le_mul_of_nonneg_left
          (Finset.le_sup' (f := fun k ↦ t₂ k + η k * h k) (Finset.mem_univ j)) hb)
  linarith [mul_le_mul_of_nonneg_right hsup (prod_regKernel_nonneg h)]

/-- **Lower sandwich bound:** `max_j t j ≤ demaillyRegMax η t` for every `η, t : ι → ℝ`. -/
theorem sup'_le_demaillyRegMax (η t : ι → ℝ) :
    Finset.univ.sup' Finset.univ_nonempty t ≤ demaillyRegMax η t := by
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  rw [demaillyRegMax_def, ← integral_affine_mul_prod_regKernel (t k) (η k) k]
  exact integral_mono (integrable_mul_prod_regKernel
      (continuous_const.add (continuous_const.mul (continuous_apply k))))
    (integrable_demaillyRegMax_integrand η t) fun h ↦ mul_le_mul_of_nonneg_right
      (Finset.le_sup' (f := fun j ↦ t j + η j * h j) (Finset.mem_univ k)) (prod_regKernel_nonneg h)

/-- **Upper sandwich bound:** when `∀ j, 0 ≤ η j`, `demaillyRegMax η t ≤ max_j (t j + η j)`. -/
theorem demaillyRegMax_le_sup'_add {η : ι → ℝ} (hη : ∀ j, 0 ≤ η j) (t : ι → ℝ) :
    demaillyRegMax η t ≤ Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j := by
  rw [demaillyRegMax_def, show (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j) =
    ∫ h : ι → ℝ, (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j) * ∏ j, regKernel (h j)
    by rw [integral_const_mul, integral_prod_regKernel_eq_one, mul_one]]
  refine integral_mono (integrable_demaillyRegMax_integrand η t)
    (integrable_mul_prod_regKernel continuous_const) fun h ↦ ?_
  by_cases hh : ∏ j, regKernel (h j) = 0
  · simp [hh]
  · refine mul_le_mul_of_nonneg_right (Finset.sup'_le _ _ fun j _ ↦ ?_) (prod_regKernel_nonneg h)
    have hj : h j ≤ 1 := (abs_lt.mp (abs_lt_one_of_prod_regKernel_ne_zero hh j)).2.le
    exact (by simpa using add_le_add_left (mul_le_mul_of_nonneg_left hj (hη j)) (t j) :
      t j + η j * h j ≤ t j + η j).trans
      (Finset.le_sup' (f := fun k ↦ t k + η k) (Finset.mem_univ j))

/-- **Arbitrary inactive-subset elimination:** if `∀ k, 0 ≤ η k` and every inactive index `j`
(`¬ p j`) is dominated by some active index `k` (`t j + η j ≤ t k - η k`), then `demaillyRegMax η t`
equals `demaillyRegMax` restricted to `{k : ι // p k}`. -/
theorem demaillyRegMax_eq_restrict_subtype (p : ι → Prop) [Fintype {k : ι // p k}]
    [Nonempty {k : ι // p k}] {η t : ι → ℝ} (hη : ∀ k, 0 ≤ η k)
    (hdom : ∀ j, ¬ p j → ∃ k, p k ∧ t j + η j ≤ t k - η k) :
    demaillyRegMax η t =
      demaillyRegMax (fun k : {k : ι // p k} ↦ η k.1) (fun k : {k : ι // p k} ↦ t k.1) := by
  classical
  rw [demaillyRegMax_def, demaillyRegMax_def]
  let φ : ({k : ι // p k} → ℝ) → ℝ := fun z₁ ↦
    (Finset.univ.sup' Finset.univ_nonempty fun k : {k : ι // p k} ↦ t k.1 + η k.1 * z₁ k) *
      ∏ k : {k : ι // p k}, regKernel (z₁ k)
  let ψ : ({k : ι // ¬ p k} → ℝ) → ℝ := fun z₂ ↦ ∏ k : {k : ι // ¬ p k}, regKernel (z₂ k)
  have hcomp := (volume_preserving_piEquivPiSubtypeProd (fun _ : ι ↦ ℝ) p).integral_comp'
    (g := fun z ↦ φ z.1 * ψ z.2)
  have hrew : (∫ h : ι → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j * h j) * ∏ j, regKernel (h j)) =
      ∫ z : ({k : ι // p k} → ℝ) × ({k : ι // ¬ p k} → ℝ), φ z.1 * ψ z.2 := by
    refine Eq.trans ?_ (by convert hcomp)
    refine integral_congr_ae (Eventually.of_forall fun h ↦ ?_)
    have hprod : (∏ j : ι, regKernel (h j)) =
        (∏ k : {k : ι // p k}, regKernel (h k.1)) * (∏ k : {k : ι // ¬ p k}, regKernel (h k.1)) :=
      by convert (Fintype.prod_subtype_mul_prod_subtype p fun j ↦ regKernel (h j)).symm
    change (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j * h j) * ∏ j, regKernel (h j) =
      φ (fun k ↦ h k.1) * ψ (fun k ↦ h k.1)
    dsimp only [φ, ψ]
    by_cases hh : ∏ j : ι, regKernel (h j) = 0
    · rw [hh, mul_zero, mul_assoc, ← hprod, hh, mul_zero]
    · have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j * h j) =
          Finset.univ.sup' Finset.univ_nonempty fun k : {k : ι // p k} ↦ t k.1 + η k.1 * h k.1 := by
        refine le_antisymm (Finset.sup'_le _ _ fun j _ ↦ ?_) (Finset.sup'_le _ _ fun k _ ↦
          Finset.le_sup' (f := fun i ↦ t i + η i * h i) (Finset.mem_univ k.1))
        by_cases hpj : p j
        · exact Finset.le_sup' (f := fun k : {k : ι // p k} ↦ t k.1 + η k.1 * h k.1)
            (Finset.mem_univ ⟨j, hpj⟩)
        · obtain ⟨k, hpk, hjk⟩ := hdom j hpj
          have h1 : η j * h j ≤ η j := by
            simpa only [mul_one] using mul_le_mul_of_nonneg_left
              (abs_lt.mp (abs_lt_one_of_prod_regKernel_ne_zero hh j)).2.le (hη j)
          have h2 : -η k ≤ η k * h k := by
            simpa only [mul_neg, mul_one] using mul_le_mul_of_nonneg_left
              (abs_lt.mp (abs_lt_one_of_prod_regKernel_ne_zero hh k)).1.le (hη k)
          exact (by linarith : t j + η j * h j ≤ t k + η k * h k).trans
            (Finset.le_sup' (f := fun m : {m : ι // p m} ↦ t m.1 + η m.1 * h m.1)
              (Finset.mem_univ ⟨k, hpk⟩))
      rw [hsup, hprod, mul_assoc]
  rw [hrew, Measure.volume_eq_prod, integral_prod_mul φ ψ, integral_prod_regKernel_eq_one, mul_one]

/-- **Single-coordinate elimination (subtype form):** if `∀ k, 0 ≤ η k` and
`t j + η j ≤ max_{k ≠ j} (t k - η k)`, coordinate `j` can be omitted from `demaillyRegMax η t`. -/
theorem demaillyRegMax_eq_erase [DecidableEq ι] (j : ι) [Nonempty {k : ι // k ≠ j}]
    {η t : ι → ℝ} (hη : ∀ k, 0 ≤ η k)
    (hdom : t j + η j ≤ Finset.univ.sup' Finset.univ_nonempty
      fun k : {k : ι // k ≠ j} ↦ t k.1 - η k.1) :
    demaillyRegMax η t =
      demaillyRegMax (fun k : {k : ι // k ≠ j} ↦ η k.1) (fun k : {k : ι // k ≠ j} ↦ t k.1) := by
  refine demaillyRegMax_eq_restrict_subtype (fun k ↦ k ≠ j) hη fun i hi ↦ ?_
  have hij : i = j := not_not.mp hi; subst hij
  rw [Finset.le_sup'_iff] at hdom; obtain ⟨k, -, hk⟩ := hdom; exact ⟨k.1, k.2, hk⟩

/-- **Single-coordinate elimination (`Finset.erase` form):** when
`hne : (Finset.univ.erase j).Nonempty`, `∀ k, 0 ≤ η k`, and
`t j + η j ≤ (Finset.univ.erase j).sup' hne (fun k ↦ t k - η k)`, coordinate `j` can be omitted
from `demaillyRegMax η t`. -/
theorem demaillyRegMax_eq_erase_finset [DecidableEq ι] (j : ι)
    (hne : (Finset.univ.erase j).Nonempty) {η t : ι → ℝ} (hη : ∀ k, 0 ≤ η k)
    (hdom : t j + η j ≤ (Finset.univ.erase j).sup' hne fun k ↦ t k - η k) :
    let _ : Nonempty {k : ι // k ≠ j} := ⟨⟨hne.choose, (Finset.mem_erase.mp hne.choose_spec).1⟩⟩
    demaillyRegMax η t =
      demaillyRegMax (fun k : {k : ι // k ≠ j} ↦ η k.1) (fun k : {k : ι // k ≠ j} ↦ t k.1) := by
  let _ : Nonempty {k : ι // k ≠ j} := ⟨⟨hne.choose, (Finset.mem_erase.mp hne.choose_spec).1⟩⟩
  refine demaillyRegMax_eq_erase j hη ?_
  rw [Finset.le_sup'_iff] at hdom ⊢
  obtain ⟨k, hk, hle⟩ := hdom; exact ⟨⟨k, (Finset.mem_erase.mp hk).1⟩, Finset.mem_univ _, hle⟩

/-- **Diagonal translation equivariance:** adding `a` to every coordinate shifts `demaillyRegMax`
by `a`. -/
theorem demaillyRegMax_add_const (η t : ι → ℝ) (a : ℝ) :
    demaillyRegMax η (fun j ↦ t j + a) = demaillyRegMax η t + a := by
  rw [demaillyRegMax_def, demaillyRegMax_def]
  have hfun : (fun h : ι → ℝ ↦
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (t j + a) + η j * h j) *
        ∏ j, regKernel (h j)) = fun h ↦
      (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j * h j) * ∏ j, regKernel (h j) +
        a * ∏ j, regKernel (h j) := funext fun h ↦ by
    have hsup : (Finset.univ.sup' Finset.univ_nonempty fun j ↦ (t j + a) + η j * h j) =
        (Finset.univ.sup' Finset.univ_nonempty fun j ↦ t j + η j * h j) + a :=
      le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by
          linarith [Finset.le_sup' (f := fun k ↦ t k + η k * h k) (Finset.mem_univ j)])
        (le_sub_iff_add_le.mp <| Finset.sup'_le _ _ fun j _ ↦ by
          linarith [Finset.le_sup' (f := fun k ↦ (t k + a) + η k * h k) (Finset.mem_univ j)])
    rw [hsup, add_mul]
  have hi2 := integrable_mul_prod_regKernel (ι := ι) (f := fun _ ↦ a) continuous_const
  rw [hfun, integral_add (integrable_demaillyRegMax_integrand η t) hi2,
    integral_const_mul, integral_prod_regKernel_eq_one, mul_one]

end FundamentalProperties

/-! ### Part 3: Smoothness, Simplex Partial Derivatives, Convex Gluing, and Collar Smoothness -/

section SmoothnessAndGradient

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- **`C^∞` smoothness:** when `∀ j, 0 < η j`, `demaillyRegMax η` is smooth on `ι → ℝ`. -/
theorem contDiff_demaillyRegMax {η : ι → ℝ} (hη : ∀ j, 0 < η j) :
    ContDiff ℝ ∞ (demaillyRegMax η) := by
  let K : (ι → ℝ) → ℝ := fun v ↦ ∏ j, (η j)⁻¹ * regKernel (v j / η j)
  rw [show demaillyRegMax η =
      (fun u : ι → ℝ ↦ Finset.univ.sup' Finset.univ_nonempty u) ⋆[ContinuousLinearMap.mul ℝ ℝ,
        volume] K from funext (demaillyRegMax_eq_convolution hη)]
  have hK_supp : HasCompactSupport K :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun j ↦ isCompact_Icc (a := -η j) (b := η j)) fun v hv j _ ↦ by
        have hlt := abs_lt.mp (abs_lt_one_of_regKernel_ne_zero fun h0 : regKernel (v j / η j) = 0 ↦
          hv (Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0])))
        exact ⟨by nlinarith [hη j, div_mul_cancel₀ (v j) (hη j).ne'],
          by nlinarith [hη j, div_mul_cancel₀ (v j) (hη j).ne']⟩
  exact hK_supp.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    (Continuous.finset_sup'_apply Finset.univ_nonempty fun j _ ↦
      continuous_apply j).locallyIntegrable
    (contDiff_prod fun j _ ↦ contDiff_const.mul
      (contDiff_regKernel.comp ((contDiff_apply ℝ (fun _ : ι ↦ ℝ) j).div_const (η j))))

/-- When `∀ j, 0 < η j`, `demaillyRegMax η` is Fréchet differentiable everywhere. -/
theorem differentiable_demaillyRegMax {η : ι → ℝ} (hη : ∀ j, 0 < η j) :
    Differentiable ℝ (demaillyRegMax η) :=
  (contDiff_demaillyRegMax hη).differentiable (by simp)

private lemma hasDerivAt_demaillyRegMax_line {η : ι → ℝ} (hη : ∀ j, 0 < η j) (t v : ι → ℝ)
    (s : ℝ) : HasDerivAt (fun r : ℝ ↦ demaillyRegMax η (t + r • v))
      (fderiv ℝ (demaillyRegMax η) (t + s • v) v) s := by
  have hline : HasDerivAt (fun r : ℝ ↦ t + r • v) v s := by
    simpa using ((hasDerivAt_id s).smul_const v).const_add t
  exact (differentiable_demaillyRegMax hη (t + s • v)).hasFDerivAt.comp_hasDerivAt s hline

/-- Directional derivatives of `demaillyRegMax η` along nonnegative directions are nonnegative. -/
theorem fderiv_demaillyRegMax_nonneg_of_nonneg {η : ι → ℝ} (hη : ∀ j, 0 < η j)
    (t : ι → ℝ) {v : ι → ℝ} (hv : 0 ≤ v) : 0 ≤ fderiv ℝ (demaillyRegMax η) t v := by
  have hg : HasDerivAt (fun r : ℝ ↦ demaillyRegMax η (t + r • v))
      (fderiv ℝ (demaillyRegMax η) t v) 0 := by simpa using hasDerivAt_demaillyRegMax_line hη t v 0
  have hmono : Monotone (fun r : ℝ ↦ demaillyRegMax η (t + r • v)) := fun s₁ s₂ hs ↦
    demaillyRegMax_mono η fun j ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; gcongr; exact hv j
  rw [← hg.deriv]; exact hmono.deriv_nonneg

/-- **Nonnegativity of partial derivatives:** when `∀ j, 0 < η j`, `0 ≤ ∂_j M_η(t)`. -/
theorem fderiv_demaillyRegMax_single_nonneg [DecidableEq ι] {η : ι → ℝ} (hη : ∀ j, 0 < η j)
    (t : ι → ℝ) (j : ι) : 0 ≤ fderiv ℝ (demaillyRegMax η) t (Pi.single j 1) :=
  fderiv_demaillyRegMax_nonneg_of_nonneg hη t fun k ↦ by
    by_cases hk : k = j
    · subst hk; simp
    · simp [Pi.single_eq_of_ne hk]

/-- The directional derivative of `demaillyRegMax η` along the all-ones vector equals `1`. -/
theorem fderiv_demaillyRegMax_const_one {η : ι → ℝ} (hη : ∀ j, 0 < η j) (t : ι → ℝ) :
    fderiv ℝ (demaillyRegMax η) t (fun _ ↦ 1) = 1 := by
  have hg1 : HasDerivAt (fun a : ℝ ↦ demaillyRegMax η (t + a • fun _ ↦ (1 : ℝ)))
      (fderiv ℝ (demaillyRegMax η) t (fun _ ↦ 1)) 0 := by
    simpa using hasDerivAt_demaillyRegMax_line hη t (fun _ ↦ 1) 0
  have hg_eq : (fun a : ℝ ↦ demaillyRegMax η (t + a • fun _ ↦ (1 : ℝ))) =
      fun a ↦ demaillyRegMax η t + a := funext fun a ↦ by
    rw [show t + a • (fun _ : ι ↦ (1 : ℝ)) = fun j ↦ t j + a by ext j; simp,
      demaillyRegMax_add_const]
  exact hg1.unique (by rw [hg_eq]; exact (hasDerivAt_id (0 : ℝ)).const_add (demaillyRegMax η t))

/-- **Simplex sum of partial derivatives:** when `∀ j, 0 < η j`, `∑ j, ∂_j M_η(t) = 1`. -/
theorem sum_fderiv_demaillyRegMax_single [DecidableEq ι] {η : ι → ℝ} (hη : ∀ j, 0 < η j)
    (t : ι → ℝ) : ∑ j : ι, fderiv ℝ (demaillyRegMax η) t (Pi.single j 1) = 1 := by
  rw [← map_sum, show (∑ j : ι, Pi.single j (1 : ℝ)) = fun _ : ι ↦ 1 by
    funext k; simp [Finset.sum_apply, Pi.single_apply], fderiv_demaillyRegMax_const_one hη t]

/-- **First-order directional chain rule:**
`D(M_η ∘ u)(x)(v) = ∑ j, ∂_j M_η(u x) * D(u j)(x)(v)`. -/
theorem fderiv_demaillyRegMax_comp [DecidableEq ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {η : ι → ℝ} (hη : ∀ j, 0 < η j) {u : ι → E → ℝ} {x : E}
    (hu : ∀ j, DifferentiableAt ℝ (u j) x) (v : E) :
    fderiv ℝ (fun y ↦ demaillyRegMax η (fun j ↦ u j y)) x v =
      ∑ j : ι, fderiv ℝ (demaillyRegMax η) (fun k ↦ u k x) (Pi.single j 1) *
        fderiv ℝ (u j) x v := by
  have hcomp : HasFDerivAt (demaillyRegMax η ∘ fun y j ↦ u j y)
      ((fderiv ℝ (demaillyRegMax η) (fun k ↦ u k x)).comp
        (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (u j) x)) x :=
    (differentiable_demaillyRegMax hη (fun k ↦ u k x)).hasFDerivAt.comp x
      (hasFDerivAt_pi.mpr fun j ↦ (hu j).hasFDerivAt)
  change fderiv ℝ (demaillyRegMax η ∘ fun y j ↦ u j y) x v = _
  rw [hcomp.fderiv, ContinuousLinearMap.comp_apply,
    show (ContinuousLinearMap.pi fun j ↦ fderiv ℝ (u j) x) v =
      ∑ j : ι, (fderiv ℝ (u j) x v) • Pi.single j (1 : ℝ) by
      funext k; simp [Finset.sum_apply, Pi.single_apply], map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]

/-- **Second-order directional convexity:** when `∀ j, 0 < η j`, the second directional derivative
of `demaillyRegMax η` along every vector `v` is nonnegative. -/
theorem fderiv_fderiv_demaillyRegMax_nonneg {η : ι → ℝ} (hη : ∀ j, 0 < η j) (t v : ι → ℝ) :
    0 ≤ fderiv ℝ (fun y ↦ fderiv ℝ (demaillyRegMax η) y v) t v := by
  let g : ℝ → ℝ := fun s ↦ demaillyRegMax η (t + s • v)
  have hg_conv : ConvexOn ℝ Set.univ g := ⟨convex_univ, fun s₁ _ s₂ _ a b ha hb hab ↦ by
    have hpt : t + (a • s₁ + b • s₂) • v = a • (t + s₁ • v) + b • (t + s₂ • v) := by
      ext j; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; linear_combination -t j * hab
    change demaillyRegMax η (t + (a • s₁ + b • s₂) • v) ≤ _
    rw [hpt]; exact (convexOn_demaillyRegMax η).2 trivial trivial ha hb hab⟩
  have hd_eq : deriv g = fun s ↦ fderiv ℝ (demaillyRegMax η) (t + s • v) v :=
    funext fun s ↦ (hasDerivAt_demaillyRegMax_line hη t v s).deriv
  have hd_mono : Monotone (deriv g) := fun s₁ s₂ hs ↦
    hg_conv.monotoneOn_deriv (fun r _ ↦ (hasDerivAt_demaillyRegMax_line hη t v r).differentiableAt)
      trivial trivial hs
  have hsmooth : Differentiable ℝ (fun y ↦ fderiv ℝ (demaillyRegMax η) y v) :=
    ((ContinuousLinearMap.apply ℝ ℝ v).contDiff.comp
      (contDiff_infty_iff_fderiv.mp (contDiff_demaillyRegMax hη)).2).differentiable (by simp)
  have hd2 : HasDerivAt (deriv g) (fderiv ℝ (fun y ↦ fderiv ℝ (demaillyRegMax η) y v) t v) 0 := by
    rw [hd_eq]
    have hline0 : HasDerivAt (fun r : ℝ ↦ t + r • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add t
    have hf : HasFDerivAt (fun y ↦ fderiv ℝ (demaillyRegMax η) y v)
        (fderiv ℝ (fun y ↦ fderiv ℝ (demaillyRegMax η) y v) t) (t + (0 : ℝ) • v) := by
      simpa using (hsmooth t).hasFDerivAt
    exact hf.comp_hasDerivAt 0 hline0
  rw [← hd2.deriv]; exact hd_mono.deriv_nonneg

end SmoothnessAndGradient

section ConvexAndCollarGluing

/-- **Abstract finite-simplex convex subsolution gluing:** probability-simplex weights `w` preserve
strict convex subsolutions `P (χ j) - θ j < c` whenever `P χ₀ ≤ P (∑ j, w j • χ j)` and
`∑ j, w j * θ j ≤ θ₀`. -/
theorem convex_weighted_subsolution_lt {ι V : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℝ V] {K : Set V} {P : V → ℝ} (hP : ConvexOn ℝ K P)
    {w θ : ι → ℝ} (hw : ∀ j, 0 ≤ w j) (hw_sum : ∑ j, w j = 1)
    {χ : ι → V} (hχ : ∀ j, χ j ∈ K) {χ₀ : V} (hdom : P χ₀ ≤ P (∑ j, w j • χ j))
    {θ₀ c : ℝ} (hθ : ∑ j, w j * θ j ≤ θ₀) (hsub : ∀ j, P (χ j) - θ j < c) : P χ₀ - θ₀ < c := by
  have hconv : P (∑ j, w j • χ j) ≤ ∑ j, w j * P (χ j) := by
    simpa only [smul_eq_mul] using hP.map_sum_le (fun j _ ↦ hw j) hw_sum (fun j _ ↦ hχ j)
  have hsplit : ∑ j, w j * (P (χ j) - θ j) = (∑ j, w j * P (χ j)) - ∑ j, w j * θ j := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  obtain ⟨j₀, -, hj₀_pos⟩ : ∃ j₀ ∈ (Finset.univ : Finset ι), 0 < w j₀ := by
    by_contra hnone; push Not at hnone
    linarith [Finset.sum_eq_zero fun j hj ↦ le_antisymm (hnone j hj) (hw j)]
  have hlt := Finset.sum_lt_sum (s := Finset.univ)
    (fun j _ ↦ mul_le_mul_of_nonneg_left (hsub j).le (hw j))
    ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left (hsub j₀) hj₀_pos⟩
  have hrc : ∑ j : ι, w j * c = c := by rw [← Finset.sum_mul, hw_sum, one_mul]
  linarith

/-- **Subsolution gluing via `TauCeti.demaillyRegMax`:** specializes
`TauCeti.convex_weighted_subsolution_lt` to simplex weights `∂_j M_η(u x)` and linear drift
`θBase + D(M_η ∘ u)(x)(v)`. -/
theorem demaillyRegMax_subsolution_lt {ι E V : Type*} [Fintype ι] [Nonempty ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup V] [Module ℝ V]
    {η : ι → ℝ} (hη : ∀ j, 0 < η j) {u : ι → E → ℝ} {x : E}
    (hu : ∀ j, DifferentiableAt ℝ (u j) x) (v : E) {K : Set V} {P : V → ℝ} (hP : ConvexOn ℝ K P)
    {χ : ι → V} (hχ : ∀ j, χ j ∈ K) {χ₀ : V}
    (hdom : P χ₀ ≤
      P (∑ j : ι, fderiv ℝ (demaillyRegMax η) (fun k ↦ u k x) (Pi.single j 1) • χ j))
    {θBase c : ℝ} (hsub : ∀ j, P (χ j) - θBase - fderiv ℝ (u j) x v < c) :
    P χ₀ - θBase - fderiv ℝ (fun y ↦ demaillyRegMax η (fun j ↦ u j y)) x v < c := by
  have hw := fderiv_demaillyRegMax_single_nonneg hη (fun k ↦ u k x)
  have hw_sum := sum_fderiv_demaillyRegMax_single hη (fun k ↦ u k x)
  have hθ : ∑ j : ι, fderiv ℝ (demaillyRegMax η) (fun k ↦ u k x) (Pi.single j 1) *
      (θBase + fderiv ℝ (u j) x v) ≤
      θBase + fderiv ℝ (fun y ↦ demaillyRegMax η (fun j ↦ u j y)) x v := by
    simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    rw [fderiv_demaillyRegMax_comp hη hu v]
  linarith [convex_weighted_subsolution_lt (c := c) hP hw hw_sum hχ hdom hθ
    (fun j ↦ by linarith [hsub j])]

/-- **Finite-cover regularized maximum:** evaluates `demaillyRegMax` strictly on the active branches
`{k : ι // x ∈ B k}` at covered points `x ∈ ⋃ j, B j` (and `0` outside `⋃ j, B j`). -/
def demaillyRegMaxCover {ι E : Type*} [Fintype ι]
    (B : ι → Set E) (η : ι → ℝ) (u : ι → E → ℝ) (x : E) : ℝ := by
  classical
  exact if hx : ∃ j, x ∈ B j then
    let _ : Nonempty {k : ι // x ∈ B k} := ⟨⟨hx.choose, hx.choose_spec⟩⟩
    demaillyRegMax (fun k : {k : ι // x ∈ B k} ↦ η k.1) (fun k : {k : ι // x ∈ B k} ↦ u k.1 x)
  else 0

/-- Evaluation of `TauCeti.demaillyRegMaxCover` at a covered point `x ∈ ⋃ j, B j`. -/
theorem demaillyRegMaxCover_eq_active {ι E : Type*} [Fintype ι]
    (B : ι → Set E) (η : ι → ℝ) (u : ι → E → ℝ) {x : E}
    [Fintype {k : ι // x ∈ B k}] [Nonempty {k : ι // x ∈ B k}] :
    demaillyRegMaxCover B η u x =
      demaillyRegMax (fun k : {k : ι // x ∈ B k} ↦ η k.1)
        (fun k : {k : ι // x ∈ B k} ↦ u k.1 x) := by
  classical
  have hx : ∃ j, x ∈ B j := let ⟨k⟩ := ‹Nonempty {k : ι // x ∈ B k}›; ⟨k.1, k.2⟩
  simp only [demaillyRegMaxCover, hx, ↓reduceDIte]; congr!

/-- Outside `⋃ j, B j`, `TauCeti.demaillyRegMaxCover` evaluates to `0`. -/
theorem demaillyRegMaxCover_eq_zero_of_not_mem {ι E : Type*} [Fintype ι]
    (B : ι → Set E) (η : ι → ℝ) (u : ι → E → ℝ) {x : E} (hx : ∀ j, x ∉ B j) :
    demaillyRegMaxCover B η u x = 0 := by
  classical
  have hne : ¬ ∃ j, x ∈ B j := fun ⟨j, hj⟩ ↦ hx j hj
  simp only [demaillyRegMaxCover, hne, ↓reduceDIte]

/-- **Local collar germ identity:** when every boundary branch `x ∈ frontier (B j)` is locally
dominated by an active interior branch `x ∈ B k`, `demaillyRegMaxCover B η u` agrees in `𝓝 x` with
`demaillyRegMax` on `{k : ι // x ∈ B k}`. -/
theorem demaillyRegMaxCover_eventuallyEq_active {ι E : Type*} [Fintype ι] [TopologicalSpace E]
    {B : ι → Set E} (hB : ∀ j, IsOpen (B j)) {η : ι → ℝ} (hη : ∀ j, 0 ≤ η j) {u : ι → E → ℝ}
    {x : E} [Fintype {k : ι // x ∈ B k}] [Nonempty {k : ι // x ∈ B k}]
    (hcollar : ∀ j, x ∈ frontier (B j) →
      ∃ k, x ∈ B k ∧ ∀ᶠ y in 𝓝 x, y ∈ B j → u j y + η j ≤ u k y - η k) :
    demaillyRegMaxCover B η u =ᶠ[𝓝 x]
      fun y ↦ demaillyRegMax (fun k : {k : ι // x ∈ B k} ↦ η k.1)
        (fun k : {k : ι // x ∈ B k} ↦ u k.1 y) := by
  classical
  have hact : ∀ᶠ y in 𝓝 x, ∀ k : {k : ι // x ∈ B k}, y ∈ B k.1 :=
    eventually_all.mpr fun k ↦ (hB k.1).mem_nhds k.2
  have hout : ∀ᶠ y in 𝓝 x, ∀ j, x ∉ closure (B j) → y ∉ B j := eventually_all.mpr fun j ↦ by
    by_cases hj : x ∈ closure (B j)
    · exact Eventually.of_forall fun _ h ↦ absurd hj h
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hj] with y hy _ hyB
      exact hy (subset_closure hyB)
  have hfr : ∀ᶠ y in 𝓝 x, ∀ j, x ∈ frontier (B j) → y ∈ B j →
      ∃ k, x ∈ B k ∧ u j y + η j ≤ u k y - η k := eventually_all.mpr fun j ↦ by
    by_cases hj : x ∈ frontier (B j)
    · obtain ⟨k, hxk, hk⟩ := hcollar j hj
      filter_upwards [hk] with y hy _ hyB; exact ⟨k, hxk, hy hyB⟩
    · exact Eventually.of_forall fun _ h ↦ absurd h hj
  filter_upwards [hact, hout, hfr] with y hy_act hy_out hy_fr
  obtain ⟨k₀⟩ := ‹Nonempty {k : ι // x ∈ B k}›
  let _ : Nonempty {k : ι // y ∈ B k} := ⟨⟨k₀.1, hy_act k₀⟩⟩
  rw [demaillyRegMaxCover_eq_active]
  let p : {k : ι // y ∈ B k} → Prop := fun k ↦ x ∈ B k.1
  let _ : Nonempty {k : {k : ι // y ∈ B k} // p k} := ⟨⟨⟨k₀.1, hy_act k₀⟩, k₀.2⟩⟩
  rw [demaillyRegMax_eq_restrict_subtype p (fun k ↦ hη k.1)
    (t := fun k : {k : ι // y ∈ B k} ↦ u k.1 y) fun j hnpj ↦ by
      have hj_cl : x ∈ closure (B j.1) := by by_contra hnc; exact hy_out j.1 hnc j.2
      obtain ⟨k, hxk, hle⟩ := hy_fr j.1
        (by rw [frontier, (hB j.1).interior_eq]; exact ⟨hj_cl, hnpj⟩) j.2
      exact ⟨⟨k, hy_act ⟨k, hxk⟩⟩, hxk, hle⟩]
  let e : {k : ι // x ∈ B k} ≃ {k : {k : ι // y ∈ B k} // p k} :=
    ⟨fun k ↦ ⟨⟨k.1, hy_act k⟩, k.2⟩, fun k ↦ ⟨k.1.1, k.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  exact (demaillyRegMax_congr_equiv e _ _).symm

private lemma collar_of_frontier_lt {ι E : Type*} [TopologicalSpace E]
    {B : ι → Set E} (hB : ∀ j, IsOpen (B j)) {η : ι → ℝ} {u : ι → E → ℝ}
    (hu_cont : ∀ j, ContinuousOn (u j) (closure (B j))) {x : E}
    (hbd : ∀ j, x ∈ frontier (B j) → ∃ k, x ∈ B k ∧ u j x + η j < u k x - η k) :
    ∀ j, x ∈ frontier (B j) →
      ∃ k, x ∈ B k ∧ ∀ᶠ y in 𝓝 x, y ∈ B j → u j y + η j ≤ u k y - η k := fun j hj ↦ by
  obtain ⟨k, hxk, hlt⟩ := hbd j hj; refine ⟨k, hxk, ?_⟩
  have hcj : ContinuousWithinAt (fun y ↦ u j y + η j) (closure (B j)) x :=
    ((hu_cont j).continuousWithinAt hj.1).add continuousWithinAt_const
  have hck : ContinuousWithinAt (fun y ↦ u k y - η k) (closure (B j)) x :=
    ((((hu_cont k).mono subset_closure).continuousAt
      ((hB k).mem_nhds hxk)).continuousWithinAt).sub continuousWithinAt_const
  have hev : ∀ᶠ y in 𝓝[closure (B j)] x, 0 < (u k y - η k) - (u j y + η j) :=
    (hck.sub hcj).eventually (Ioi_mem_nhds (sub_pos.mpr hlt))
  rw [eventually_nhdsWithin_iff] at hev
  filter_upwards [hev] with y hy hyB; linarith [hy (subset_closure hyB)]

/-- **Finite-cover collar smoothness:** if `{B j}` is a finite open cover of `U ⊆ E`, each `u j`
is `C^∞` on `B j` and continuous on `closure (B j)`, `∀ j, 0 < η j`, and boundary values on
`U ∩ frontier (B j)` satisfy `u j x + η j < u k x - η k` for some `x ∈ B k`, then
`demaillyRegMaxCover B η u` is `C^∞` on `U`. -/
theorem contDiffOn_demaillyRegMaxCover {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [NormedSpace ℝ E] {U : Set E} {B : ι → Set E} (hB : ∀ j, IsOpen (B j))
    (hcov : U ⊆ ⋃ j, B j) {η : ι → ℝ} (hη : ∀ j, 0 < η j) {u : ι → E → ℝ}
    (hu_smooth : ∀ j, ContDiffOn ℝ ∞ (u j) (B j))
    (hu_cont : ∀ j, ContinuousOn (u j) (closure (B j)))
    (hbd : ∀ x ∈ U, ∀ j, x ∈ frontier (B j) → ∃ k, x ∈ B k ∧ u j x + η j < u k x - η k) :
    ContDiffOn ℝ ∞ (demaillyRegMaxCover B η u) U := by
  classical
  intro x hxU
  obtain ⟨j₀, hj₀⟩ := Set.mem_iUnion.mp (hcov hxU)
  let _ : Nonempty {k : ι // x ∈ B k} := ⟨⟨j₀, hj₀⟩⟩
  exact (((contDiff_demaillyRegMax (fun k : {k : ι // x ∈ B k} ↦ hη k.1)).contDiffAt.comp x
    (contDiffAt_pi.mpr fun k ↦
      (hu_smooth k.1).contDiffAt ((hB k.1).mem_nhds k.2))).congr_of_eventuallyEq
    (demaillyRegMaxCover_eventuallyEq_active hB (fun j ↦ (hη j).le)
      (collar_of_frontier_lt hB hu_cont (hbd x hxU)))).contDiffWithinAt

/-- **Directional derivative of finite-cover glued regularized maximum:** equals the active-branch
simplex combination of `fderiv ℝ (u k) x v` over `{k : ι // x ∈ B k}`. -/
theorem fderiv_demaillyRegMaxCover {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {B : ι → Set E} (hB : ∀ j, IsOpen (B j))
    {η : ι → ℝ} (hη : ∀ j, 0 < η j) {u : ι → E → ℝ}
    (hu_smooth : ∀ j, ContDiffOn ℝ ∞ (u j) (B j))
    (hu_cont : ∀ j, ContinuousOn (u j) (closure (B j)))
    {x : E} [Fintype {k : ι // x ∈ B k}] [Nonempty {k : ι // x ∈ B k}]
    (hbd : ∀ j, x ∈ frontier (B j) → ∃ k, x ∈ B k ∧ u j x + η j < u k x - η k) (v : E) :
    fderiv ℝ (demaillyRegMaxCover B η u) x v =
      ∑ k : {k : ι // x ∈ B k},
        fderiv ℝ (demaillyRegMax (fun m : {m : ι // x ∈ B m} ↦ η m.1))
          (fun m : {m : ι // x ∈ B m} ↦ u m.1 x) (Pi.single k 1) * fderiv ℝ (u k.1) x v := by
  rw [(demaillyRegMaxCover_eventuallyEq_active hB (fun j ↦ (hη j).le)
    (collar_of_frontier_lt hB hu_cont hbd)).fderiv_eq]
  exact fderiv_demaillyRegMax_comp (fun k : {k : ι // x ∈ B k} ↦ hη k.1)
    (fun k ↦ ((hu_smooth k.1).contDiffAt ((hB k.1).mem_nhds k.2)).differentiableAt (by simp)) v

/-- **Glued convex subsolution inequality on a finite cover:** combines
`TauCeti.fderiv_demaillyRegMaxCover` and `TauCeti.demaillyRegMax_subsolution_lt` on active
branches `{k : ι // x ∈ B k}`. -/
theorem demaillyRegMaxCover_subsolution_lt {ι E V : Type*} [Fintype ι] [DecidableEq ι]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [AddCommGroup V] [Module ℝ V]
    {B : ι → Set E} (hB : ∀ j, IsOpen (B j)) {η : ι → ℝ} (hη : ∀ j, 0 < η j)
    {u : ι → E → ℝ} (hu_smooth : ∀ j, ContDiffOn ℝ ∞ (u j) (B j))
    (hu_cont : ∀ j, ContinuousOn (u j) (closure (B j)))
    {x : E} [Fintype {k : ι // x ∈ B k}] [Nonempty {k : ι // x ∈ B k}]
    (hbd : ∀ j, x ∈ frontier (B j) → ∃ k, x ∈ B k ∧ u j x + η j < u k x - η k) (v : E)
    {K : Set V} {P : V → ℝ} (hP : ConvexOn ℝ K P)
    {χ : ι → V} (hχ : ∀ k : {k : ι // x ∈ B k}, χ k.1 ∈ K) {χ₀ : V}
    (hdom : P χ₀ ≤ P (∑ k : {k : ι // x ∈ B k},
      fderiv ℝ (demaillyRegMax (fun m : {m : ι // x ∈ B m} ↦ η m.1))
        (fun m : {m : ι // x ∈ B m} ↦ u m.1 x) (Pi.single k 1) • χ k.1))
    {θBase c : ℝ}
    (hsub : ∀ k : {k : ι // x ∈ B k}, P (χ k.1) - θBase - fderiv ℝ (u k.1) x v < c) :
    P χ₀ - θBase - fderiv ℝ (demaillyRegMaxCover B η u) x v < c := by
  have hdiff : ∀ k : {k : ι // x ∈ B k}, DifferentiableAt ℝ (u k.1) x := fun k ↦
    ((hu_smooth k.1).contDiffAt ((hB k.1).mem_nhds k.2)).differentiableAt (by simp)
  rw [fderiv_demaillyRegMaxCover hB hη hu_smooth hu_cont hbd v]
  have hres := demaillyRegMax_subsolution_lt (fun k : {k : ι // x ∈ B k} ↦ hη k.1)
    hdiff v hP hχ hdom hsub
  rwa [fderiv_demaillyRegMax_comp (fun k : {k : ι // x ∈ B k} ↦ hη k.1) hdiff v] at hres

end ConvexAndCollarGluing

/-! ### Part 4: Compact-Group Measure Averaging of Convex Subsolutions -/

section MeasureAveraging

variable {G E : Type*} [MeasurableSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- **Measure average:** Bochner integral `∫ g, f g ∂μ` of `f : G → E` against a measure `μ`. -/
def measureAverage (μ : Measure G) (f : G → E) : E := ∫ g, f g ∂μ

/-- Definitional formula for `TauCeti.measureAverage`. -/
theorem measureAverage_def (μ : Measure G) (f : G → E) : measureAverage μ f = ∫ g, f g ∂μ := by
  rw [measureAverage]

/-- Compatibility with `TauCeti.haarAverage`: on a compact topological group `G`, averaging a
continuous map `f : C(G, E)` against `TauCeti.haarProb G` coincides with `TauCeti.haarAverage`. -/
theorem measureAverage_haarProb_eq_haarAverage [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G] (f : C(G, E)) :
    measureAverage (haarProb G) f = haarAverage G (𝕜 := ℝ) f :=
  (haarAverage_apply G (𝕜 := ℝ) f).symm

@[simp, grind =]
theorem measureAverage_zero (μ : Measure G) : measureAverage μ (0 : G → E) = 0 := by
  simp [measureAverage_def]

@[simp]
theorem measureAverage_const [CompleteSpace E] (μ : Measure G) [IsProbabilityMeasure μ] (c : E) :
    measureAverage μ (fun _ : G ↦ c) = c := by
  rw [measureAverage_def, integral_const, probReal_univ, one_smul]

/-- Additivity of `TauCeti.measureAverage` on integrable functions. -/
theorem measureAverage_add {μ : Measure G} {f₁ f₂ : G → E}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) :
    measureAverage μ (fun g ↦ f₁ g + f₂ g) = measureAverage μ f₁ + measureAverage μ f₂ :=
  integral_add hf₁ hf₂

/-- Subtraction linearity of `TauCeti.measureAverage` on integrable functions. -/
theorem measureAverage_sub {μ : Measure G} {f₁ f₂ : G → E}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) :
    measureAverage μ (fun g ↦ f₁ g - f₂ g) = measureAverage μ f₁ - measureAverage μ f₂ :=
  integral_sub hf₁ hf₂

/-- Scalar homogeneity of `TauCeti.measureAverage`. -/
theorem measureAverage_smul (μ : Measure G) (a : ℝ) (f : G → E) :
    measureAverage μ (fun g ↦ a • f g) = a • measureAverage μ f := integral_smul a f

/-- Monotonicity of scalar `TauCeti.measureAverage`. -/
theorem measureAverage_mono {μ : Measure G} {f₁ f₂ : G → ℝ}
    (hf₁ : Integrable f₁ μ) (hf₂ : Integrable f₂ μ) (hle : ∀ g, f₁ g ≤ f₂ g) :
    measureAverage μ f₁ ≤ measureAverage μ f₂ := integral_mono hf₁ hf₂ hle

/-- **Left-translation invariance of `TauCeti.measureAverage`:** for a left-invariant measure `μ`
on a group `G`, `measureAverage μ (fun g ↦ f (h * g)) = measureAverage μ f`. -/
@[to_additive
/-- **Left-translation invariance of `TauCeti.measureAverage`:** for a left-invariant measure `μ`
on an additive group `G`, `measureAverage μ (fun g ↦ f (h + g)) = measureAverage μ f`. -/]
theorem measureAverage_mul_left [Group G] [MeasurableMul G] (μ : Measure G)
    [μ.IsMulLeftInvariant] (h : G) (f : G → E) :
    measureAverage μ (fun g ↦ f (h * g)) = measureAverage μ f := integral_mul_left_eq_self f h

/-- **Right-translation invariance of `TauCeti.measureAverage`:** for a right-invariant measure `μ`
on a group `G`, `measureAverage μ (fun g ↦ f (g * h)) = measureAverage μ f`. -/
@[to_additive
/-- **Right-translation invariance of `TauCeti.measureAverage`:** for a right-invariant measure `μ`
on an additive group `G`, `measureAverage μ (fun g ↦ f (g + h)) = measureAverage μ f`. -/]
theorem measureAverage_mul_right [Group G] [MeasurableMul G] (μ : Measure G)
    [μ.IsMulRightInvariant] (h : G) (f : G → E) :
    measureAverage μ (fun g ↦ f (g * h)) = measureAverage μ f := integral_mul_right_eq_self f h

/-- **Group-action invariance of orbit averages:** averaging `g ↦ f (g • x)` against a
right-invariant measure `μ` produces a `G`-invariant function of `x`. -/
@[to_additive
/-- **Additive-action invariance of orbit averages:** averaging `g ↦ f (g +ᵥ x)` against a
right-invariant measure `μ` produces a `G`-invariant function of `x`. -/]
theorem measureAverage_smul_invariant {X : Type*} [Group G] [MeasurableMul G] [MulAction G X]
    (μ : Measure G) [μ.IsMulRightInvariant] (f : X → E) (h : G) (x : X) :
    measureAverage μ (fun g ↦ f (g • (h • x))) = measureAverage μ (fun g ↦ f (g • x)) := by
  simpa only [smul_smul] using measureAverage_mul_right μ h (fun g ↦ f (g • x))

/-- **Strict upper bound preservation on compact spaces:** if `G` is compact, `μ` is a Borel
probability measure on `G`, and `f : G → ℝ` is continuous with `∀ g, f g < c`, then
`measureAverage μ f < c`. -/
theorem measureAverage_lt_const_of_continuous [TopologicalSpace G] [CompactSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] {f : G → ℝ} (hf : Continuous f) {c : ℝ}
    (hfc : ∀ g, f g < c) : measureAverage μ f < c := by
  have hne : (Set.univ : Set G).Nonempty := by
    by_contra hempty; rw [Set.not_nonempty_iff_eq_empty] at hempty
    exact one_ne_zero (by rw [← measure_univ (μ := μ), hempty, measure_empty])
  obtain ⟨g₀, -, hg₀⟩ := isCompact_univ.exists_isMaxOn hne hf.continuousOn
  exact (measureAverage_mono
    (hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f))
    (integrable_const _) fun g ↦ hg₀ (Set.mem_univ g)).trans_lt
    ((measureAverage_const μ (f g₀)).trans_lt (hfc g₀))

/-- **Jensen's inequality for `TauCeti.measureAverage`:** if `P : E → ℝ` is convex and continuous
on a closed convex set `s`, `μ` is a probability measure, and `χ` takes values in `s` `μ`-a.e.,
then `P (measureAverage μ χ) ≤ measureAverage μ (P ∘ χ)`. -/
theorem measureAverage_map_le [CompleteSpace E] {μ : Measure G} [IsProbabilityMeasure μ]
    {s : Set E} {P : E → ℝ} (hP : ConvexOn ℝ s P) (hPc : ContinuousOn P s) (hs : IsClosed s)
    {χ : G → E} (hχ_mem : ∀ᵐ g ∂μ, χ g ∈ s) (hχ_int : Integrable χ μ)
    (hPχ_int : Integrable (P ∘ χ) μ) : P (measureAverage μ χ) ≤ measureAverage μ (P ∘ χ) :=
  hP.map_integral_le hPc hs hχ_mem hχ_int hPχ_int

/-- **Compact-group measure averaging of convex subsolutions (closed domain):** if `G` is compact,
`μ` is a Borel probability measure, `P : E → ℝ` is convex and continuous on closed `s` in a real
Banach space `E`, and continuous `χ, θ` satisfy `∀ g, χ g ∈ s` and `∀ g, P (χ g) - θ g < c`, then
`P (measureAverage μ χ) - measureAverage μ θ < c`. -/
theorem measureAverage_subsolution_lt [TopologicalSpace G] [CompactSpace G] [BorelSpace G]
    [CompleteSpace E] (μ : Measure G) [IsProbabilityMeasure μ]
    {s : Set E} {P : E → ℝ} (hP : ConvexOn ℝ s P) (hPc : ContinuousOn P s) (hs : IsClosed s)
    {χ : G → E} (hχ_cont : Continuous χ) (hχ_mem : ∀ g, χ g ∈ s)
    {θ : G → ℝ} (hθ_cont : Continuous θ) {c : ℝ} (hsub : ∀ g, P (χ g) - θ g < c) :
    P (measureAverage μ χ) - measureAverage μ θ < c := by
  have hPχ_cont : Continuous (P ∘ χ) := hPc.comp_continuous hχ_cont hχ_mem
  have hPχ_int : Integrable (P ∘ χ) μ :=
    hPχ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hθ_int : Integrable θ μ :=
    hθ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hjensen := measureAverage_map_le hP hPc hs (Eventually.of_forall hχ_mem)
    (hχ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) hPχ_int
  have hlt : measureAverage μ (fun g ↦ (P ∘ χ) g - θ g) < c :=
    measureAverage_lt_const_of_continuous μ (hPχ_cont.sub hθ_cont) hsub
  rw [measureAverage_sub hPχ_int hθ_int] at hlt; linarith

/-- **Compact-group measure averaging of convex subsolutions (open convex domain):** if `U ⊆ E` is
open and convex in a real Banach space `E`, `P : E → ℝ` is convex and continuous on `U`, and
continuous `χ, θ` satisfy `∀ g, χ g ∈ U` and `∀ g, P (χ g) - θ g < c`, then
`measureAverage μ χ ∈ U` and `P (measureAverage μ χ) - measureAverage μ θ < c`. -/
theorem measureAverage_mem_and_subsolution_lt_of_isOpen [TopologicalSpace G] [CompactSpace G]
    [BorelSpace G] [CompleteSpace E] (μ : Measure G) [IsProbabilityMeasure μ]
    {U : Set E} {P : E → ℝ} (hU : IsOpen U) (hP : ConvexOn ℝ U P) (hPc : ContinuousOn P U)
    {χ : G → E} (hχ_cont : Continuous χ) (hχ_mem : ∀ g, χ g ∈ U)
    {θ : G → ℝ} (hθ_cont : Continuous θ) {c : ℝ} (hsub : ∀ g, P (χ g) - θ g < c) :
    measureAverage μ χ ∈ U ∧ P (measureAverage μ χ) - measureAverage μ θ < c := by
  obtain ⟨K₁, -, hK₁_closed, hK₁_conv, hrange_K₁, hK₁_U⟩ :=
    Convex.exists_isCompact_isClosed_convex_between (isCompact_range hχ_cont) hU hP.1
      (Set.range_subset_iff.mpr hχ_mem)
  have hχ_K₁ : ∀ g, χ g ∈ K₁ := fun g ↦ hrange_K₁ (Set.mem_range_self g)
  exact ⟨hK₁_U (hK₁_conv.integral_mem hK₁_closed (Eventually.of_forall hχ_K₁)
    (hχ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))),
    measureAverage_subsolution_lt μ (hP.subset hK₁_U hK₁_conv) (hPc.mono hK₁_U) hK₁_closed
      hχ_cont hχ_K₁ hθ_cont hsub⟩

end MeasureAveraging

/-! ### Part 5: `[Nontrivial]` Witnesses -/

section Witnesses

/-- **Strict corner-smoothing witness on `Fin 2 → ℝ`:**
`0 < demaillyRegMax (fun _ : Fin 2 ↦ 1) 0 < 1`. -/
theorem demaillyRegMax_finTwo_zero_pos_lt_one :
    0 < demaillyRegMax (fun _ : Fin 2 ↦ (1 : ℝ)) 0 ∧
      demaillyRegMax (fun _ : Fin 2 ↦ (1 : ℝ)) 0 < 1 := by
  have hsup_two : ∀ h : Fin 2 → ℝ,
      (Finset.univ.sup' Finset.univ_nonempty fun j : Fin 2 ↦ (0 : Fin 2 → ℝ) j + 1 * h j) =
        max (h 0) (h 1) := fun h ↦
    le_antisymm (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp) (max_le (by simp) (by simp))
  refine ⟨?_, ?_⟩
  · rw [demaillyRegMax_def]; simp_rw [hsup_two]
    have hsplit : ∀ h : Fin 2 → ℝ, max (h 0) (h 1) * ∏ j, regKernel (h j) =
        ((2⁻¹ : ℝ) * (h 0 * ∏ j, regKernel (h j)) + (2⁻¹ : ℝ) * (h 1 * ∏ j, regKernel (h j))) +
          (2⁻¹ : ℝ) * (|h 0 - h 1| * ∏ j, regKernel (h j)) := fun h ↦ by
      rcases le_total (h 0) (h 1) with hle | hle
      · rw [max_eq_right hle, abs_of_nonpos (sub_nonpos.mpr hle)]; ring
      · rw [max_eq_left hle, abs_of_nonneg (sub_nonneg.mpr hle)]; ring
    simp_rw [hsplit]
    let f0 : (Fin 2 → ℝ) → ℝ := fun h ↦ (2⁻¹ : ℝ) * (h 0 * ∏ j, regKernel (h j))
    let f1 : (Fin 2 → ℝ) → ℝ := fun h ↦ (2⁻¹ : ℝ) * (h 1 * ∏ j, regKernel (h j))
    let f2 : (Fin 2 → ℝ) → ℝ := fun h ↦ (2⁻¹ : ℝ) * (|h 0 - h 1| * ∏ j, regKernel (h j))
    have hi0 : Integrable f0 volume :=
      (integrable_mul_prod_regKernel (continuous_apply 0)).const_mul _
    have hi1 : Integrable f1 volume :=
      (integrable_mul_prod_regKernel (continuous_apply 1)).const_mul _
    have hc_abs : Continuous fun h : Fin 2 → ℝ ↦ |h 0 - h 1| :=
      ((continuous_apply 0).sub (continuous_apply 1)).abs
    have hi2 : Integrable f2 volume := (integrable_mul_prod_regKernel hc_abs).const_mul _
    change 0 < ∫ h : Fin 2 → ℝ, (f0 h + f1 h) + f2 h
    rw [integral_add (f := fun h ↦ f0 h + f1 h) (g := f2) (hi0.add hi1) hi2, integral_add hi0 hi1,
      show ∫ h, f0 h = 0 by dsimp [f0]; rw [integral_const_mul, integral_coord_mul_prod_regKernel,
        mul_zero],
      show ∫ h, f1 h = 0 by dsimp [f1]; rw [integral_const_mul, integral_coord_mul_prod_regKernel,
        mul_zero], add_zero, zero_add]
    refine (continuous_const.mul (hc_abs.mul
      continuous_prod_regKernel)).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hasCompactSupport_prod_regKernel.mul_left.mul_left
      (fun h ↦ mul_nonneg (by norm_num) (mul_nonneg (abs_nonneg _) (prod_regKernel_nonneg h)))
      (x := ![(4⁻¹ : ℝ), -(4⁻¹ : ℝ)]) ?_
    have hp0 : 0 < regKernel (4⁻¹ : ℝ) := regKernel_pos_of_abs_lt_one (by norm_num)
    have hp1 : 0 < regKernel (-(4⁻¹ : ℝ)) := regKernel_pos_of_abs_lt_one (by norm_num)
    have habs : 0 < |(4⁻¹ : ℝ) - -(4⁻¹ : ℝ)| := by norm_num
    simpa [f2, Fin.prod_univ_two] using (by positivity :
      0 < (2⁻¹ : ℝ) * (|(4⁻¹ : ℝ) - -(4⁻¹ : ℝ)| *
        (regKernel (4⁻¹ : ℝ) * regKernel (-(4⁻¹ : ℝ))))).ne'
  · suffices hpos : 0 < 1 - demaillyRegMax (fun _ : Fin 2 ↦ (1 : ℝ)) 0 by linarith
    rw [demaillyRegMax_def]; simp_rw [hsup_two]
    have hi1 : Integrable (fun h : Fin 2 → ℝ ↦ ∏ j, regKernel (h j)) volume :=
      continuous_prod_regKernel.integrable_of_hasCompactSupport hasCompactSupport_prod_regKernel
    have hi2 := integrable_mul_prod_regKernel
      ((continuous_apply (0 : Fin 2)).max (continuous_apply 1))
    rw [show (1 : ℝ) = ∫ h : Fin 2 → ℝ, ∏ j, regKernel (h j) from
        integral_prod_regKernel_eq_one.symm, ← integral_sub hi1 hi2,
      show (fun h : Fin 2 → ℝ ↦
        (∏ j, regKernel (h j)) - max (h 0) (h 1) * ∏ j, regKernel (h j)) =
        fun h : Fin 2 → ℝ ↦ (1 - max (h 0) (h 1)) * ∏ j, regKernel (h j) from funext fun _ ↦ by
        ring]
    refine ((continuous_const.sub ((continuous_apply 0).max (continuous_apply 1))).mul
      continuous_prod_regKernel).integral_pos_of_hasCompactSupport_nonneg_ne_zero
      hasCompactSupport_prod_regKernel.mul_left (fun h ↦ ?_) (x := (0 : Fin 2 → ℝ)) ?_
    · by_cases hh : ∏ j, regKernel (h j) = 0
      · simp [hh]
      · refine mul_nonneg ?_ (prod_regKernel_nonneg h)
        linarith [max_le (abs_lt.mp (abs_lt_one_of_prod_regKernel_ne_zero hh 0)).2.le
          (abs_lt.mp (abs_lt_one_of_prod_regKernel_ne_zero hh 1)).2.le]
    · have hp0 : 0 < regKernel 0 := regKernel_pos_of_abs_lt_one (by norm_num)
      simpa [Fin.prod_univ_two] using (by positivity : 0 < regKernel 0 * regKernel 0).ne'

/-- **Exact inactive-coordinate elimination witness on `Fin 2 → ℝ`:**
`demaillyRegMax (fun _ : Fin 2 ↦ 1) ![0, 3] = 3`. -/
theorem demaillyRegMax_finTwo_inactive_eq :
    demaillyRegMax (fun _ : Fin 2 ↦ (1 : ℝ)) ![0, 3] = 3 := by
  let _ : Unique {k : Fin 2 // k ≠ 0} :=
    ⟨⟨⟨1, by decide⟩⟩, fun ⟨k, hk⟩ ↦ by fin_cases k; exacts [absurd rfl hk, rfl]⟩
  rw [demaillyRegMax_eq_erase (0 : Fin 2) (fun _ ↦ zero_le_one)]
  · convert demaillyRegMax_unique (κ := {k : Fin 2 // k ≠ 0})
      (fun _ ↦ (1 : ℝ)) (fun k ↦ (![0, 3] : Fin 2 → ℝ) k.1)
    rfl
  · refine le_trans (by norm_num : (0 : ℝ) + 1 ≤ (3 : ℝ) - 1) ?_
    simpa using Finset.le_sup' (f := fun k : {k : Fin 2 // k ≠ 0} ↦
      (![0, 3] : Fin 2 → ℝ) k.1 - 1) (Finset.mem_univ (⟨1, by decide⟩ : {k : Fin 2 // k ≠ 0}))

/-- **Compact-group Haar-averaging witness on `AddCircle (1 : ℝ)`:** for `χ g = Re (e^{2π i g})`,
`P x = x ^ 2`, and `θ = 0`, we have `measureAverage haarAddCircle χ = 0`,
`∀ g, P (χ g) - θ g < 2`, and
`P (measureAverage haarAddCircle χ) - measureAverage haarAddCircle θ < 2`. -/
theorem measureAverage_addCircle_witness :
    let _ : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩
    let μ : Measure (AddCircle (1 : ℝ)) := AddCircle.haarAddCircle
    let χ : AddCircle (1 : ℝ) → ℝ := fun g ↦ (fourier (T := (1 : ℝ)) 1 g).re
    measureAverage μ χ = 0 ∧ (∀ g : AddCircle (1 : ℝ), (χ g) ^ 2 - 0 < 2) ∧
      (measureAverage μ χ) ^ 2 - measureAverage μ (fun _ : AddCircle (1 : ℝ) ↦ (0 : ℝ)) < 2 := by
  intro _ μ χ
  have hχ_cont : Continuous χ := Complex.continuous_re.comp (fourier (T := (1 : ℝ)) 1).continuous
  have hshift : ∀ g : AddCircle (1 : ℝ),
      χ (((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) + g) = -χ g := fun g ↦ by
    have hf : fourier (T := (1 : ℝ)) 1 (((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) + g) =
        fourier (T := (1 : ℝ)) 1 ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) *
          fourier (T := (1 : ℝ)) 1 g := by
      simp only [fourier_apply, one_zsmul, AddCircle.toCircle_add, Circle.coe_mul]
    have hhalf : fourier (T := (1 : ℝ)) 1 ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) = -1 := by
      rw [fourier_coe_apply, show (2 * Real.pi * Complex.I * (1 : ℤ) * (2⁻¹ : ℝ) / (1 : ℝ) : ℂ) =
        Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]
    simp only [χ, hf, hhalf, neg_one_mul, Complex.neg_re]
  have havg_zero : measureAverage μ χ = 0 := by
    have hinv := measureAverage_add_left μ ((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) χ
    have hneg : measureAverage μ (fun g ↦ χ (((2⁻¹ : ℝ) : AddCircle (1 : ℝ)) + g)) =
        -measureAverage μ χ := by simp_rw [hshift]; exact integral_neg χ
    linarith
  have hbound : ∀ g : AddCircle (1 : ℝ), (χ g) ^ 2 - 0 < 2 := fun g ↦ by
    nlinarith [abs_le.mp ((Complex.abs_re_le_norm _).trans_eq
      (by simp [fourier_apply] : ‖fourier (T := (1 : ℝ)) 1 g‖ = 1))]
  exact ⟨havg_zero, hbound, measureAverage_subsolution_lt μ (by decide : Even 2).convexOn_pow
    (continuous_pow 2).continuousOn isClosed_univ hχ_cont (fun _ ↦ Set.mem_univ _)
    continuous_const hbound⟩

end Witnesses

end TauCeti
