/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.StokesOseenExterior.FlatGraphMap

import TauCeti.Analysis.Sobolev.W1p.CompactSupport
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Flattened Divergence Operator, Exact Piola Transform, and Weak Flattened Stokes System

Building on `FlatGraphMap`, this module develops the divergence operator and weak formulation for
the flattened inhomogeneous Stokes system in 3D:

1. **Flattened directional derivatives and Piola transform**: `flatSlope3`, `flatDerivL`,
   `integral_flatDerivL_w1p0_eq_zero`, the exact Piola operator `piolaH10` on `H¹₀(Ω; ℝ³)`, and
   the identity `sum_flatDerivL_piolaH10 : ∑ j, flatDerivL j (piolaH10 v j) = sobolevDivH10L v`.
2. **Weak flattened Stokes system**: `IsWeakFlattenedStokesOn`, test-function characterization,
   restriction to open subsets, constant pressure shift, gradient-only energy bound
   `abs_energyFormH1_flatPrincipal_le`, and Nečas pressure normalization on Bogovskii domains
   and flat boxes.
-/

public section

noncomputable section

namespace TauCeti.PDE

open PaperLib.Analysis.StokesOseenExterior
open Filter Function _root_.MeasureTheory Metric Set Real TopologicalSpace Matrix
open scoped ContDiff Distributions ENNReal NNReal Gradient InnerProductSpace Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

/-! ### Section 1: Flattened Divergence Operator and Exact Piola Isomorphism -/

section PiolaTransform

/-- The `j`-th slope coefficient for `flatDerivL`: `g₀`, `g₁`, or `0` for `j = 0, 1, 2`. -/
def flatSlope3 (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (j : Fin 3) (y : Euclid3) : ℝ :=
  if h : j.1 < 2 then flatSlope ψ ⟨j.1, h⟩ y else 0

@[simp]
theorem flatSlope3_zero (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Euclid3) :
    flatSlope3 ψ 0 y = flatSlope ψ 0 y := by
  rfl

@[simp]
theorem flatSlope3_one (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Euclid3) :
    flatSlope3 ψ 1 y = flatSlope ψ 1 y := by
  rfl

@[simp]
theorem flatSlope3_two (ψ : EuclideanSpace ℝ (Fin 2) → ℝ) (y : Euclid3) :
    flatSlope3 ψ 2 y = 0 := by
  rfl

theorem contDiff_flatSlope3 {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (j : Fin 3) : ContDiff ℝ 2 (flatSlope3 ψ j) := by
  fin_cases j
  · exact hψ.contDiff_flatSlope (by norm_num) 0
  · exact hψ.contDiff_flatSlope (by norm_num) 1
  · exact contDiff_const

theorem abs_flatSlope3_le {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (j : Fin 3) (y : Euclid3) : |flatSlope3 ψ j y| ≤ M := by
  fin_cases j
  · exact hψ.abs_flatSlope_le (by norm_num) 0 y
  · exact hψ.abs_flatSlope_le (by norm_num) 1 y
  · simp [hψ.pos.le]

theorem norm_gradient_flatSlope3_le {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (j : Fin 3) (y : Euclid3) : ‖∇ (flatSlope3 ψ j) y‖ ≤ M := by
  fin_cases j
  · exact hψ.norm_gradient_flatSlope_le (by norm_num) 0 y
  · exact hψ.norm_gradient_flatSlope_le (by norm_num) 1 y
  · change ‖∇ (flatSlope3 ψ 2) y‖ ≤ M
    have h0 : flatSlope3 ψ 2 = fun _ ↦ 0 := funext fun _ ↦ rfl
    rw [h0]; simp [hψ.pos.le]

theorem gradient_flatSlope3_inner_single_two {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (j : Fin 3) (y : Euclid3) :
    ⟪∇ (flatSlope3 ψ j) y, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ = 0 := by
  fin_cases j
  · exact gradient_flatSlope_inner_single_two (hψ.contDiff.of_le (by norm_num)) 0 y
  · exact gradient_flatSlope_inner_single_two (hψ.contDiff.of_le (by norm_num)) 1 y
  · change ⟪∇ (flatSlope3 ψ 2) y, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ = 0
    have h0 : flatSlope3 ψ 2 = fun _ ↦ 0 := funext fun _ ↦ rfl
    rw [h0]; simp

/-- The flattened directional derivative `B_j u = ∂_j u - flatSlope3 ψ j · ∂₂ u` on `W^{1,2}(Ω)`. -/
def flatDerivL {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    (Ω : Opens Euclid3) (j : Fin 3) :
    W1p volume Ω 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ω : Set Euclid3)) :=
  w1pPartialDerivL (Ω := Ω) j -
    (mulBoundedLpL (Ω := Ω) (flatSlope3 ψ j) (contDiff_flatSlope3 hψ j).continuous
      hψ.pos.le (fun x _ ↦ abs_flatSlope3_le hψ j x)).comp (w1pPartialDerivL (Ω := Ω) 2)

theorem flatDerivL_apply_ae {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {Ω : Opens Euclid3} (j : Fin 3) (u : W1p volume Ω 2) :
    (flatDerivL hψ Ω j u : Euclid3 → ℝ) =ᵐ[volume.restrict (Ω : Set Euclid3)]
      fun y ↦ ⟪W1p.gradient u y, EuclideanSpace.single j (1 : ℝ)⟫_ℝ -
        flatSlope3 ψ j y * ⟪W1p.gradient u y, EuclideanSpace.single (2 : Fin 3) (1 : ℝ)⟫_ℝ := by
  rw [flatDerivL, sub_apply, ContinuousLinearMap.comp_apply]
  filter_upwards [Lp.coeFn_sub (w1pPartialDerivL (Ω := Ω) j u)
      (mulBoundedLpL (Ω := Ω) (flatSlope3 ψ j) (contDiff_flatSlope3 hψ j).continuous
        hψ.pos.le (fun x _ ↦ abs_flatSlope3_le hψ j x) (w1pPartialDerivL (Ω := Ω) 2 u)),
    w1pPartialDerivL_apply_ae (Ω := Ω) j u,
    mulBoundedLpL_apply_ae (Ω := Ω) (contDiff_flatSlope3 hψ j).continuous hψ.pos.le
      (fun x _ ↦ abs_flatSlope3_le hψ j x) (w1pPartialDerivL (Ω := Ω) 2 u),
    w1pPartialDerivL_apply_ae (Ω := Ω) 2 u] with y hs h1 h2 h3
  rw [hs, Pi.sub_apply, h1, h2, h3]

theorem flatDerivL_two {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (Ω : Opens Euclid3) (u : W1p volume Ω 2) :
    flatDerivL hψ Ω 2 u = w1pPartialDerivL (Ω := Ω) 2 u := by
  apply Lp.ext
  filter_upwards [flatDerivL_apply_ae hψ 2 u, w1pPartialDerivL_apply_ae (Ω := Ω) 2 u] with y h1 h2
  rw [h1, flatSlope3_two, zero_mul, sub_zero, h2]

theorem norm_flatDerivL_le {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {Ω : Opens Euclid3} (j : Fin 3) (u : W1p volume Ω 2) :
    ‖flatDerivL hψ Ω j u‖ ≤ (1 + M) * ‖W1p.gradient u‖ := by
  have h1 : ‖w1pPartialDerivL (Ω := Ω) j u‖ ≤ ‖W1p.gradient u‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [w1pPartialDerivL_apply_ae (Ω := Ω) j u] with y hy
    rw [hy, Real.norm_eq_abs]
    have := abs_real_inner_le_norm (W1p.gradient u y) (EuclideanSpace.single j (1 : ℝ))
    rwa [PiLp.norm_single, norm_one, mul_one] at this
  have h2 : ‖w1pPartialDerivL (Ω := Ω) 2 u‖ ≤ ‖W1p.gradient u‖ := by
    refine Lp.norm_le_norm_of_ae_le ?_
    filter_upwards [w1pPartialDerivL_apply_ae (Ω := Ω) 2 u] with y hy
    rw [hy, Real.norm_eq_abs]
    have := abs_real_inner_le_norm (W1p.gradient u y) (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    rwa [PiLp.norm_single, norm_one, mul_one] at this
  rw [flatDerivL, sub_apply, ContinuousLinearMap.comp_apply]
  refine (norm_sub_le _ _).trans ?_
  have hmul : ‖mulBoundedLpL (Ω := Ω) (flatSlope3 ψ j) (contDiff_flatSlope3 hψ j).continuous
      hψ.pos.le (fun x _ ↦ abs_flatSlope3_le hψ j x) (w1pPartialDerivL (Ω := Ω) 2 u)‖ ≤
      M * ‖w1pPartialDerivL (Ω := Ω) 2 u‖ :=
    norm_mulBoundedLpL_apply_le _ _ _ _
  nlinarith [hψ.pos]

theorem flatDerivL_restrictL {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {V U : Opens Euclid3} (hVU : V ≤ U)
    (j : Fin 3) (u : W1p volume U 2) :
    flatDerivL hψ V j (W1p.restrictL hVU u) = Wkp.restrictL hVU 0 (flatDerivL hψ U j u) := by
  apply Lp.ext
  have hU_ae := (flatDerivL_apply_ae hψ j u).filter_mono
    (ae_mono (Measure.restrict_mono_set volume (SetLike.coe_subset_coe.mpr hVU)))
  filter_upwards [flatDerivL_apply_ae hψ j (W1p.restrictL hVU u),
    W1p.gradient_restrictL_ae hVU u, Wkp.value_restrictL_ae hVU 0 (flatDerivL hψ U j u), hU_ae]
    with x h1 h2 h3 h4
  rw [Wkp.value_zero, Wkp.value_zero] at h3
  rw [h1, h2, h3, h4]

/-- On any bounded open set `Ω`, the flattened derivative `flatDerivL hψ Ω j w` of any
`w ∈ W^{1,2}_0(Ω)` has integral zero over `Ω`. -/
theorem integral_flatDerivL_w1p0_eq_zero {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {Ω : Opens Euclid3}
    (hΩ_bdd : Bornology.IsBounded (Ω : Set Euclid3)) (j : Fin 3) (w : W1p0 volume Ω 2) :
    ∫ x in (Ω : Set Euclid3), (flatDerivL hψ Ω j (w : W1p volume Ω 2) : Euclid3 → ℝ) x = 0 := by
  have : IsFiniteMeasure (volume.restrict (Ω : Set Euclid3)) :=
    ⟨by simpa using hΩ_bdd.measure_lt_top⟩
  have h1 : Integrable (w1pPartialDerivL (Ω := Ω) j (w : W1p volume Ω 2) : Euclid3 → ℝ)
      (volume.restrict (Ω : Set Euclid3)) := (Lp.memLp _).integrable one_le_two
  have h2 : Integrable (fun x ↦ flatSlope3 ψ j x *
      (w1pPartialDerivL (Ω := Ω) 2 (w : W1p volume Ω 2) : Euclid3 → ℝ) x)
      (volume.restrict (Ω : Set Euclid3)) := by
    refine ((Lp.memLp (w1pPartialDerivL (Ω := Ω) 2 (w : W1p volume Ω 2))).integrable
      one_le_two).bdd_mul (contDiff_flatSlope3 hψ j).continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_eq_abs]; exact abs_flatSlope3_le hψ j x)
  have hae : (flatDerivL hψ Ω j (w : W1p volume Ω 2) : Euclid3 → ℝ)
      =ᵐ[volume.restrict (Ω : Set Euclid3)]
      fun x ↦ (w1pPartialDerivL (Ω := Ω) j (w : W1p volume Ω 2) : Euclid3 → ℝ) x -
        flatSlope3 ψ j x *
          (w1pPartialDerivL (Ω := Ω) 2 (w : W1p volume Ω 2) : Euclid3 → ℝ) x := by
    filter_upwards [flatDerivL_apply_ae hψ j (w : W1p volume Ω 2),
      w1pPartialDerivL_apply_ae (Ω := Ω) j (w : W1p volume Ω 2),
      w1pPartialDerivL_apply_ae (Ω := Ω) 2 (w : W1p volume Ω 2)] with x h0 ha hb
    rw [h0, ha, hb]
  rw [integral_congr_ae hae, integral_sub h1 h2]
  have hI1 : ∫ x in (Ω : Set Euclid3),
      (w1pPartialDerivL (Ω := Ω) j (w : W1p volume Ω 2) : Euclid3 → ℝ) x = 0 := by
    rw [integral_congr_ae (w1pPartialDerivL_apply_ae (Ω := Ω) j (w : W1p volume Ω 2))]
    exact W1p0.setIntegral_inner_gradient_eq_zero hΩ_bdd w (EuclideanSpace.single j (1 : ℝ))
  have hI2 : ∫ x in (Ω : Set Euclid3), flatSlope3 ψ j x *
      (w1pPartialDerivL (Ω := Ω) 2 (w : W1p volume Ω 2) : Euclid3 → ℝ) x = 0 :=
    integral_mul_w1pPartialDerivL_eq_zero_of_deriv_zero hΩ_bdd
      ((contDiff_flatSlope3 hψ j).of_le (by norm_num)) hψ.pos.le hψ.pos.le
      (fun x _ ↦ abs_flatSlope3_le hψ j x) (fun x _ ↦ norm_gradient_flatSlope3_le hψ j x)
      2 (fun x _ ↦ gradient_flatSlope3_inner_single_two hψ j x) w
  rw [hI1, hI2, sub_zero]

/-- The exact Piola operator `P(v) = (v₀, v₁, v₂ + g₀ v₀ + g₁ v₁)` on `H¹₀(Ω; ℝ³)` intertwining
Euclidean divergence with flattened divergence. -/
def piolaH10 {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    (Ω : Opens Euclid3) (v : SobolevH10Vec Ω) : SobolevH10Vec Ω :=
  WithLp.toLp 2 fun j : Fin 3 ↦
    match j with
    | 0 => v 0
    | 1 => v 1
    | 2 =>
      ⟨(v 2 : W1p volume Ω 2) +
          w1pC1SMul (flatSlope ψ 0) ((hψ.contDiff_flatSlope (by norm_num) 0).of_le (by norm_num))
            hψ.pos.le hψ.pos.le (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 0 y)
            (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 0 y) (v 0 : W1p volume Ω 2) +
          w1pC1SMul (flatSlope ψ 1) ((hψ.contDiff_flatSlope (by norm_num) 1).of_le (by norm_num))
            hψ.pos.le hψ.pos.le (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 1 y)
            (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 1 y) (v 1 : W1p volume Ω 2),
        (w1p0Submodule volume Ω 2).add_mem
          ((w1p0Submodule volume Ω 2).add_mem (v 2).2
            (w1pC1SMul_mem_w1p0Submodule (by norm_num)
              ((hψ.contDiff_flatSlope (by norm_num) 0).of_le (by norm_num)) hψ.pos.le hψ.pos.le
              (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 0 y)
              (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 0 y) (v 0).2))
          (w1pC1SMul_mem_w1p0Submodule (by norm_num)
            ((hψ.contDiff_flatSlope (by norm_num) 1).of_le (by norm_num)) hψ.pos.le hψ.pos.le
            (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 1 y)
            (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 1 y) (v 1).2)⟩

theorem piolaH10_apply_zero {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (Ω : Opens Euclid3) (v : SobolevH10Vec Ω) :
    piolaH10 hψ Ω v 0 = v 0 := by
  rfl

theorem piolaH10_apply_one {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (Ω : Opens Euclid3) (v : SobolevH10Vec Ω) :
    piolaH10 hψ Ω v 1 = v 1 := by
  rfl

theorem piolaH10_apply_two {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (Ω : Opens Euclid3) (v : SobolevH10Vec Ω) :
    (piolaH10 hψ Ω v 2 : W1p volume Ω 2) =
      (v 2 : W1p volume Ω 2) +
      w1pC1SMul (flatSlope ψ 0) ((hψ.contDiff_flatSlope (by norm_num) 0).of_le (by norm_num))
        hψ.pos.le hψ.pos.le (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 0 y)
        (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 0 y) (v 0 : W1p volume Ω 2) +
      w1pC1SMul (flatSlope ψ 1) ((hψ.contDiff_flatSlope (by norm_num) 1).of_le (by norm_num))
        hψ.pos.le hψ.pos.le (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 1 y)
        (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 1 y) (v 1 : W1p volume Ω 2) := by
  rfl

theorem norm_piolaH10_apply_le {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (Ω : Opens Euclid3) (v : SobolevH10Vec Ω) (j : Fin 3) :
    ‖(piolaH10 hψ Ω v j : W1p volume Ω 2)‖ ≤ (1 + 4 * M) * ‖v‖ := by
  have hcomp : ∀ i : Fin 3, ‖(v i : W1p volume Ω 2)‖ ≤ ‖v‖ := fun i ↦ PiLp.norm_apply_le v i
  fin_cases j
  · change ‖(piolaH10 hψ Ω v 0 : W1p volume Ω 2)‖ ≤ (1 + 4 * M) * ‖v‖
    rw [piolaH10_apply_zero]
    exact (hcomp 0).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [hψ.pos]))
  · change ‖(piolaH10 hψ Ω v 1 : W1p volume Ω 2)‖ ≤ (1 + 4 * M) * ‖v‖
    rw [piolaH10_apply_one]
    exact (hcomp 1).trans (le_mul_of_one_le_left (norm_nonneg _) (by linarith [hψ.pos]))
  · change ‖(piolaH10 hψ Ω v 2 : W1p volume Ω 2)‖ ≤ (1 + 4 * M) * ‖v‖
    rw [piolaH10_apply_two]
    have h0 := norm_w1pC1SMul_le ((hψ.contDiff_flatSlope (by norm_num) 0).of_le (by norm_num))
      hψ.pos.le hψ.pos.le (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 0 y)
      (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 0 y) (v 0 : W1p volume Ω 2)
    have h1 := norm_w1pC1SMul_le ((hψ.contDiff_flatSlope (by norm_num) 1).of_le (by norm_num))
      hψ.pos.le hψ.pos.le (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 1 y)
      (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 1 y) (v 1 : W1p volume Ω 2)
    calc ‖(v 2 : W1p volume Ω 2) + _ + _‖
        ≤ ‖(v 2 : W1p volume Ω 2)‖ + ‖w1pC1SMul _ _ _ _ _ _ (v 0 : W1p volume Ω 2)‖ +
          ‖w1pC1SMul _ _ _ _ _ _ (v 1 : W1p volume Ω 2)‖ :=
            (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
      _ ≤ ‖v‖ + 2 * M * ‖v‖ + 2 * M * ‖v‖ := by
          nlinarith [hcomp 0, hcomp 1, hcomp 2, h0, h1, hψ.pos]
      _ = (1 + 4 * M) * ‖v‖ := by ring

private lemma flatDerivL_sum_three_eq {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (Ω : Opens Euclid3) (u0 u1 u2 : W1p volume Ω 2) :
    flatDerivL hψ Ω 0 u0 + flatDerivL hψ Ω 1 u1 +
      w1pPartialDerivL (Ω := Ω) 2 (u2 +
        w1pC1SMul (flatSlope ψ 0) ((hψ.contDiff_flatSlope (by norm_num) 0).of_le (by norm_num))
          hψ.pos.le hψ.pos.le (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 0 y)
          (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 0 y) u0 +
        w1pC1SMul (flatSlope ψ 1) ((hψ.contDiff_flatSlope (by norm_num) 1).of_le (by norm_num))
          hψ.pos.le hψ.pos.le (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 1 y)
          (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 1 y) u1) =
    w1pPartialDerivL (Ω := Ω) 0 u0 + w1pPartialDerivL (Ω := Ω) 1 u1 +
      w1pPartialDerivL (Ω := Ω) 2 u2 := by
  let g0u0 := w1pC1SMul (flatSlope ψ 0)
    ((hψ.contDiff_flatSlope (by norm_num) 0).of_le (by norm_num)) hψ.pos.le hψ.pos.le
    (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 0 y)
    (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 0 y) u0
  let g1u1 := w1pC1SMul (flatSlope ψ 1)
    ((hψ.contDiff_flatSlope (by norm_num) 1).of_le (by norm_num)) hψ.pos.le hψ.pos.le
    (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 1 y)
    (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 1 y) u1
  let a0 := flatDerivL hψ Ω 0 u0
  let a1 := flatDerivL hψ Ω 1 u1
  let c2 := w1pPartialDerivL (Ω := Ω) 2 u2
  let c0 := w1pPartialDerivL (Ω := Ω) 2 g0u0
  let c1 := w1pPartialDerivL (Ω := Ω) 2 g1u1
  let b0 := w1pPartialDerivL (Ω := Ω) 0 u0
  let b1 := w1pPartialDerivL (Ω := Ω) 1 u1
  change a0 + a1 + w1pPartialDerivL (Ω := Ω) 2 (u2 + g0u0 + g1u1) = b0 + b1 + c2
  rw [map_add, map_add]
  apply Lp.ext
  filter_upwards [Lp.coeFn_add (a0 + a1) (c2 + c0 + c1), Lp.coeFn_add a0 a1,
    Lp.coeFn_add (c2 + c0) c1, Lp.coeFn_add c2 c0,
    Lp.coeFn_add (b0 + b1) c2, Lp.coeFn_add b0 b1,
    flatDerivL_apply_ae hψ 0 u0, flatDerivL_apply_ae hψ 1 u1,
    w1pPartialDerivL_apply_ae (Ω := Ω) 0 u0, w1pPartialDerivL_apply_ae (Ω := Ω) 1 u1,
    w1pPartialDerivL_apply_ae (Ω := Ω) 2 u2,
    w1pPartialDerivL_apply_ae (Ω := Ω) 2 g0u0, w1pPartialDerivL_apply_ae (Ω := Ω) 2 g1u1,
    gradient_w1pC1SMul_ae ((hψ.contDiff_flatSlope (by norm_num) 0).of_le (by norm_num))
      hψ.pos.le hψ.pos.le (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 0 y)
      (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 0 y) u0,
    gradient_w1pC1SMul_ae ((hψ.contDiff_flatSlope (by norm_num) 1).of_le (by norm_num))
      hψ.pos.le hψ.pos.le (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 1 y)
      (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 1 y) u1]
    with y h1 h2 h3 h4 h5 h6 hB0 hB1 hw0 hw1 hw2 hc0 hc1 hg0 hg1
  rw [h1, Pi.add_apply, h2, Pi.add_apply, h3, Pi.add_apply, h4, Pi.add_apply,
    h5, Pi.add_apply, h6, Pi.add_apply, hB0, hB1, hw0, hw1, hw2, hc0, hc1, hg0, hg1,
    inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_left, real_inner_smul_left,
    gradient_flatSlope_inner_single_two (hψ.contDiff.of_le (by norm_num)) 0 y,
    gradient_flatSlope_inner_single_two (hψ.contDiff.of_le (by norm_num)) 1 y,
    flatSlope3_zero, flatSlope3_one]
  ring

private lemma sobolevDivH10L_eq_sum_three (Ω : Opens Euclid3) (v : SobolevH10Vec Ω) :
    sobolevDivH10L (Ω := Ω) v =
      w1pPartialDerivL (Ω := Ω) 0 (v 0 : W1p volume Ω 2) +
        w1pPartialDerivL (Ω := Ω) 1 (v 1 : W1p volume Ω 2) +
        w1pPartialDerivL (Ω := Ω) 2 (v 2 : W1p volume Ω 2) := by
  rw [sobolevDivH10L_apply, sobolevDivL_apply, Fin.sum_univ_three]
  simp only [sobolevH10VecInclL_apply]

/-- **Exact Piola divergence identity**: `∑_j B_j (P(v)_j) = div v` identically on `H¹₀(Ω; ℝ³)`. -/
theorem sum_flatDerivL_piolaH10 {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (Ω : Opens Euclid3) (v : SobolevH10Vec Ω) :
    ∑ j : Fin 3, flatDerivL hψ Ω j (piolaH10 hψ Ω v j : W1p volume Ω 2) =
      sobolevDivH10L (Ω := Ω) v := by
  have hL : ∑ j : Fin 3, flatDerivL hψ Ω j (piolaH10 hψ Ω v j : W1p volume Ω 2) =
      flatDerivL hψ Ω 0 (v 0 : W1p volume Ω 2) + flatDerivL hψ Ω 1 (v 1 : W1p volume Ω 2) +
        w1pPartialDerivL (Ω := Ω) 2 ((v 2 : W1p volume Ω 2) +
          w1pC1SMul (flatSlope ψ 0) ((hψ.contDiff_flatSlope (by norm_num) 0).of_le (by norm_num))
            hψ.pos.le hψ.pos.le (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 0 y)
            (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 0 y) (v 0 : W1p volume Ω 2) +
          w1pC1SMul (flatSlope ψ 1) ((hψ.contDiff_flatSlope (by norm_num) 1).of_le (by norm_num))
            hψ.pos.le hψ.pos.le (fun y _ ↦ hψ.abs_flatSlope_le (by norm_num) 1 y)
            (fun y _ ↦ hψ.norm_gradient_flatSlope_le (by norm_num) 1 y)
            (v 1 : W1p volume Ω 2)) := by
    rw [Fin.sum_univ_three]
    exact congrArg₂ (· + ·)
      (congrArg₂ (· + ·)
        (congrArg (flatDerivL hψ Ω 0) (congrArg Subtype.val (piolaH10_apply_zero hψ Ω v)))
        (congrArg (flatDerivL hψ Ω 1) (congrArg Subtype.val (piolaH10_apply_one hψ Ω v))))
      ((flatDerivL_two hψ Ω _).trans
        (congrArg (w1pPartialDerivL (Ω := Ω) 2) (piolaH10_apply_two hψ Ω v)))
  have hR := sobolevDivH10L_eq_sum_three Ω v
  exact hL.trans ((flatDerivL_sum_three_eq hψ Ω (v 0) (v 1) (v 2)).trans hR.symm)

end PiolaTransform

/-! ### Section 2: Weak Flattened Stokes System and Nečas Pressure Normalization -/

section WeakFlattenedStokes

/-- A weak solution `(u, p)` of the flattened inhomogeneous Stokes system
`-div(a_ψ ∇u_j) + B_j* p = f_j`, `∑_j B_j u_j = h` on an open set `U ⊆ ℝ³`. -/
def IsWeakFlattenedStokesOn {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) (U : Opens Euclid3)
    (f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3)))
    (h : W1p volume U 2) (u : Fin 3 → W1p volume U 2)
    (p : Lp ℝ 2 (volume.restrict (U : Set Euclid3))) : Prop :=
  (∑ j : Fin 3, flatDerivL hψ U j (u j) = W1p.value h) ∧
  ∀ (j : Fin 3) (φ : W1p0 volume U 2),
    energyFormH1 (flatPrincipal ψ) 0 0 (u j) (φ : W1p volume U 2) -
      ⟪p, flatDerivL hψ U j (φ : W1p volume U 2)⟫_ℝ =
    ⟪f j, W1p.value (φ : W1p volume U 2)⟫_ℝ

@[simp]
theorem isWeakFlattenedStokesOn_iff {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {U : Opens Euclid3}
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
    {h : W1p volume U 2} {u : Fin 3 → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set Euclid3))} :
    IsWeakFlattenedStokesOn hψ U f h u p ↔
      (∑ j : Fin 3, flatDerivL hψ U j (u j) = W1p.value h) ∧
      ∀ (j : Fin 3) (φ : W1p0 volume U 2),
        energyFormH1 (flatPrincipal ψ) 0 0 (u j) (φ : W1p volume U 2) -
          ⟪p, flatDerivL hψ U j (φ : W1p volume U 2)⟫_ℝ =
        ⟪f j, W1p.value (φ : W1p volume U 2)⟫_ℝ := by
  rfl

/-- Testing the weak flattened Stokes momentum equation against test functions `𝓓(U, ℝ)` extends
by density to all `φ ∈ W^{1,2}_0(U)`. -/
theorem isWeakFlattenedStokesOn_of_testFunction {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {U : Opens Euclid3}
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
    {h : W1p volume U 2} {u : Fin 3 → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
    (hdiv : ∑ j : Fin 3, flatDerivL hψ U j (u j) = W1p.value h)
    (hmom : ∀ (j : Fin 3) (φ : 𝓓(U, ℝ)),
      energyFormH1 (flatPrincipal ψ) 0 0 (u j) (W1p.ofTestFunctionₗ volume U 2 φ) -
        ⟪p, flatDerivL hψ U j (W1p.ofTestFunctionₗ volume U 2 φ)⟫_ℝ =
      ⟪f j, W1p.value (W1p.ofTestFunctionₗ volume U 2 φ)⟫_ℝ) :
    IsWeakFlattenedStokesOn hψ U f h u p := by
  refine ⟨hdiv, fun j φ ↦ ?_⟩
  have hM : 0 < M := hψ.pos
  have hE := hψ.uniformlyEllipticOn_flatPrincipal (by norm_num)
  have hcoeff := hψ.memLp_energyIntegrand_flatPrincipal (by norm_num) U
  have hval_cont : Continuous (W1p.value (mu := volume) (Omega := U) (p := 2)) := by
    have hEq : (W1p.value (mu := volume) (Omega := U) (p := 2)) =
        (W1p.valueL (mu := volume) (Omega := U) (p := 2)) := by
      funext w; exact (W1p.valueL_apply w).symm
    rw [hEq]; exact (W1p.valueL (mu := volume) (Omega := U) (p := 2)).continuous
  let formCLM : W1p volume U 2 →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun w ↦ energyFormH1 (flatPrincipal ψ) 0 0 (u j) w
        map_add' := fun w₁ w₂ ↦ energyFormH1_add_right hcoeff (u j) w₁ w₂
        map_smul' := fun c w ↦ by
          simp [energyFormH1_smul_right] }
      ((1 + M) ^ 5 * ‖u j‖) fun w ↦ by
        have hnb := norm_energyFormH1_le_of_bounds (mu := volume) (Omega := U)
          (a := flatPrincipal ψ) (b := 0) (c := 0) (Lam := (1 + M) ^ 5) (beta := 0) (gamma := 0)
          (by positivity)
          (Eventually.of_forall fun x η ξ ↦ hE.upper_bound (mem_univ x) η ξ)
          (Eventually.of_forall fun _ ↦ by simp) (Eventually.of_forall fun _ ↦ by simp) (u j) w
        simpa [add_zero, mul_assoc] using hnb
  have hcl : IsClosed {w : W1p volume U 2 |
      formCLM w - ⟪p, flatDerivL hψ U j w⟫_ℝ = ⟪f j, W1p.value w⟫_ℝ} :=
    isClosed_eq (formCLM.continuous.sub (continuous_const.inner (flatDerivL hψ U j).continuous))
      (continuous_const.inner hval_cont)
  exact w1p0Submodule_subset_of_isClosed hcl (fun ψ₀ ↦ hmom j ψ₀) φ.2

theorem IsWeakFlattenedStokesOn.test_sobolevH10Vec {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {U : Opens Euclid3}
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
    {h : W1p volume U 2} {u : Fin 3 → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
    (hs : IsWeakFlattenedStokesOn hψ U f h u p) (v : SobolevH10Vec U) :
    (∑ j : Fin 3, energyFormH1 (flatPrincipal ψ) 0 0 (u j) (v j : W1p volume U 2)) -
      ⟪p, ∑ j : Fin 3, flatDerivL hψ U j (v j : W1p volume U 2)⟫_ℝ =
    ∑ j : Fin 3, ⟪f j, W1p.value (v j : W1p volume U 2)⟫_ℝ := by
  rw [inner_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun j _ ↦ hs.2 j (v j)

/-- Subtracting a constant from the pressure preserves `IsWeakFlattenedStokesOn` on bounded open
sets. -/
theorem IsWeakFlattenedStokesOn.sub_const_pressure {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {U : Opens Euclid3}
    (hU_bdd : Bornology.IsBounded (U : Set Euclid3))
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
    {h : W1p volume U 2} {u : Fin 3 → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
    (hs : IsWeakFlattenedStokesOn hψ U f h u p) (c : ℝ) :
    ∃ p₀ : Lp ℝ 2 (volume.restrict (U : Set Euclid3)),
      (p₀ : Euclid3 → ℝ) =ᵐ[volume.restrict (U : Set Euclid3)]
        (fun x ↦ (p : Euclid3 → ℝ) x - c) ∧
      IsWeakFlattenedStokesOn hψ U f h u p₀ := by
  have : IsFiniteMeasure (volume.restrict (U : Set Euclid3)) :=
    ⟨by simpa using hU_bdd.measure_lt_top⟩
  let cLp : Lp ℝ 2 (volume.restrict (U : Set Euclid3)) := (memLp_const c).toLp (fun _ ↦ c)
  have hcLp : (cLp : Euclid3 → ℝ) =ᵐ[volume.restrict (U : Set Euclid3)] fun _ ↦ c :=
    (memLp_const c).coeFn_toLp
  refine ⟨p - cLp, ?_, hs.1, fun j φ ↦ ?_⟩
  · filter_upwards [Lp.coeFn_sub p cLp, hcLp] with x h1 h2
    rw [h1, Pi.sub_apply, h2]
  · have hc0 : ⟪cLp, flatDerivL hψ U j (φ : W1p volume U 2)⟫_ℝ = 0 := by
      rw [inner_lp_eq_setIntegral_real]
      have hae : (fun x ↦ (cLp : Euclid3 → ℝ) x *
          (flatDerivL hψ U j (φ : W1p volume U 2) : Euclid3 → ℝ) x)
          =ᵐ[volume.restrict (U : Set Euclid3)]
          fun x ↦ c * (flatDerivL hψ U j (φ : W1p volume U 2) : Euclid3 → ℝ) x :=
        hcLp.mono fun x hx ↦ by dsimp only; rw [hx]
      rw [integral_congr_ae hae, integral_const_mul,
        integral_flatDerivL_w1p0_eq_zero hψ hU_bdd j φ, mul_zero]
    rw [inner_sub_left, hc0, sub_zero]
    exact hs.2 j φ

private lemma restrict_energyFormH1_ofTestFunction {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {V U : Opens Euclid3} (hVU : V ≤ U)
    (w : W1p volume U 2) (φ : 𝓓(V, ℝ)) :
    energyFormH1 (flatPrincipal ψ) 0 0 (W1p.restrictL hVU w)
        (W1p.ofTestFunctionₗ volume V 2 φ) =
      energyFormH1 (flatPrincipal ψ) 0 0 w
        (W1p.ofTestFunctionₗ volume U 2
          ⟨φ, φ.contDiff, φ.hasCompactSupport,
            φ.tsupport_subset.trans (SetLike.coe_subset_coe.mpr hVU)⟩) := by
  let Φ : 𝓓(U, ℝ) :=
    ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans (SetLike.coe_subset_coe.mpr hVU)⟩
  have hV_sub : (V : Set Euclid3) ⊆ U := SetLike.coe_subset_coe.mpr hVU
  rw [energyFormH1_zero_zero_eq_setIntegral, energyFormH1_zero_zero_eq_setIntegral]
  have hL : ∫ x in (V : Set Euclid3), matrixBilinearForm (flatPrincipal ψ x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume V 2 φ) x)
        (W1p.gradient (W1p.restrictL hVU w) x) =
      ∫ x in (V : Set Euclid3), matrixBilinearForm (flatPrincipal ψ x)
        (∇ (φ : Euclid3 → ℝ) x) (W1p.gradient w x) := by
    refine integral_congr_ae ?_
    filter_upwards [W1p.gradient_restrictL_ae hVU w,
      gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2
    rw [h1, W1p.gradient_ofTestFunctionₗ, h2]
  have hR : ∫ x in (U : Set Euclid3), matrixBilinearForm (flatPrincipal ψ x)
        (W1p.gradient (W1p.ofTestFunctionₗ volume U 2 Φ) x) (W1p.gradient w x) =
      ∫ x in (U : Set Euclid3), matrixBilinearForm (flatPrincipal ψ x)
        (∇ (φ : Euclid3 → ℝ) x) (W1p.gradient w x) := by
    refine integral_congr_ae ?_
    filter_upwards [gradientTestFunctionLp_apply_ae (mu := volume) 2 Φ] with x hx
    rw [W1p.gradient_ofTestFunctionₗ, hx]; rfl
  rw [hL, hR, setIntegral_eq_integral_of_forall_compl_eq_zero,
    setIntegral_eq_integral_of_forall_compl_eq_zero]
  · intro x hxU
    have hnx : x ∉ tsupport (φ : Euclid3 → ℝ) := fun hx ↦ hxU (hV_sub (φ.tsupport_subset hx))
    rw [gradient_of_notMem_tsupport hnx, map_zero, zero_apply]
  · intro x hxV
    have hnx : x ∉ tsupport (φ : Euclid3 → ℝ) := fun hx ↦ hxV (φ.tsupport_subset hx)
    rw [gradient_of_notMem_tsupport hnx, map_zero, zero_apply]

/-- Restricting a weak flattened Stokes solution from `U` to an open subset `V ≤ U`. -/
theorem IsWeakFlattenedStokesOn.restrict {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {V U : Opens Euclid3} (hVU : V ≤ U)
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
    {h : W1p volume U 2} {u : Fin 3 → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
    (hs : IsWeakFlattenedStokesOn hψ U f h u p) :
    IsWeakFlattenedStokesOn hψ V (fun j ↦ Wkp.restrictL hVU 0 (f j)) (W1p.restrictL hVU h)
      (fun j ↦ W1p.restrictL hVU (u j)) (Wkp.restrictL hVU 0 p) := by
  refine isWeakFlattenedStokesOn_of_testFunction hψ ?_ fun j φ ↦ ?_
  · have hdiv : ∑ j : Fin 3, flatDerivL hψ V j (W1p.restrictL hVU (u j)) =
        Wkp.restrictL hVU 0 (∑ j : Fin 3, flatDerivL hψ U j (u j)) := by
      rw [map_sum]
      exact Finset.sum_congr rfl fun j _ ↦ flatDerivL_restrictL hψ hVU j (u j)
    rw [hdiv, hs.1]
    apply Lp.ext
    filter_upwards [Wkp.value_restrictL_ae hVU 0 (W1p.value h),
      W1p.value_restrictL_ae hVU h] with x h1 h2
    rw [Wkp.value_zero, Wkp.value_zero] at h1; rw [h1, h2]
  · let Φ : 𝓓(U, ℝ) :=
      ⟨φ, φ.contDiff, φ.hasCompactSupport, φ.tsupport_subset.trans (SetLike.coe_subset_coe.mpr hVU)⟩
    have hV_sub : (V : Set Euclid3) ⊆ U := SetLike.coe_subset_coe.mpr hVU
    have he := restrict_energyFormH1_ofTestFunction (ψ := ψ) hVU (u j) φ
    have hp : ⟪Wkp.restrictL hVU 0 p, flatDerivL hψ V j (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
        ⟪p, flatDerivL hψ U j (W1p.ofTestFunctionₗ volume U 2 Φ)⟫_ℝ := by
      rw [inner_lp_eq_setIntegral_real, inner_lp_eq_setIntegral_real]
      have hL : ∫ x in (V : Set Euclid3), (Wkp.restrictL hVU 0 p : Euclid3 → ℝ) x *
            (flatDerivL hψ V j (W1p.ofTestFunctionₗ volume V 2 φ) : Euclid3 → ℝ) x =
          ∫ x in (V : Set Euclid3), (p : Euclid3 → ℝ) x *
            (⟪∇ (φ : Euclid3 → ℝ) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ -
              flatSlope3 ψ j x * ⟪∇ (φ : Euclid3 → ℝ) x, EuclideanSpace.single 2 (1 : ℝ)⟫_ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [Wkp.value_restrictL_ae hVU 0 p,
          flatDerivL_apply_ae hψ j (W1p.ofTestFunctionₗ volume V 2 φ),
          gradientTestFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2 h3
        rw [Wkp.value_zero, Wkp.value_zero] at h1
        rw [h1, h2, W1p.gradient_ofTestFunctionₗ, h3]
      have hR : ∫ x in (U : Set Euclid3), (p : Euclid3 → ℝ) x *
            (flatDerivL hψ U j (W1p.ofTestFunctionₗ volume U 2 Φ) : Euclid3 → ℝ) x =
          ∫ x in (U : Set Euclid3), (p : Euclid3 → ℝ) x *
            (⟪∇ (φ : Euclid3 → ℝ) x, EuclideanSpace.single j (1 : ℝ)⟫_ℝ -
              flatSlope3 ψ j x * ⟪∇ (φ : Euclid3 → ℝ) x, EuclideanSpace.single 2 (1 : ℝ)⟫_ℝ) := by
        refine integral_congr_ae ?_
        filter_upwards [flatDerivL_apply_ae hψ j (W1p.ofTestFunctionₗ volume U 2 Φ),
          gradientTestFunctionLp_apply_ae (mu := volume) 2 Φ] with x h1 h2
        rw [h1, W1p.gradient_ofTestFunctionₗ, h2]; rfl
      rw [hL, hR, setIntegral_eq_integral_of_forall_compl_eq_zero,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      · intro x hxU
        have hnx : x ∉ tsupport (φ : Euclid3 → ℝ) := fun hx ↦ hxU (hV_sub (φ.tsupport_subset hx))
        simp [gradient_of_notMem_tsupport hnx]
      · intro x hxV
        have hnx : x ∉ tsupport (φ : Euclid3 → ℝ) := fun hx ↦ hxV (φ.tsupport_subset hx)
        simp [gradient_of_notMem_tsupport hnx]
    have hf : ⟪Wkp.restrictL hVU 0 (f j), W1p.value (W1p.ofTestFunctionₗ volume V 2 φ)⟫_ℝ =
        ⟪f j, W1p.value (W1p.ofTestFunctionₗ volume U 2 Φ)⟫_ℝ := by
      rw [inner_lp_eq_setIntegral_real, inner_lp_eq_setIntegral_real]
      have hL : ∫ x in (V : Set Euclid3), (Wkp.restrictL hVU 0 (f j) : Euclid3 → ℝ) x *
            (W1p.value (W1p.ofTestFunctionₗ volume V 2 φ) : Euclid3 → ℝ) x =
          ∫ x in (V : Set Euclid3), (f j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x := by
        refine integral_congr_ae ?_
        filter_upwards [Wkp.value_restrictL_ae hVU 0 (f j),
          testFunctionLp_apply_ae (mu := volume) 2 φ] with x h1 h2
        rw [Wkp.value_zero, Wkp.value_zero] at h1
        rw [h1, W1p.value_ofTestFunctionₗ, h2]
      have hR : ∫ x in (U : Set Euclid3), (f j : Euclid3 → ℝ) x *
            (W1p.value (W1p.ofTestFunctionₗ volume U 2 Φ) : Euclid3 → ℝ) x =
          ∫ x in (U : Set Euclid3), (f j : Euclid3 → ℝ) x * (φ : Euclid3 → ℝ) x := by
        refine integral_congr_ae ?_
        filter_upwards [testFunctionLp_apply_ae (mu := volume) 2 Φ] with x hx
        rw [W1p.value_ofTestFunctionₗ, hx]; rfl
      rw [hL, hR, setIntegral_eq_integral_of_forall_compl_eq_zero,
        setIntegral_eq_integral_of_forall_compl_eq_zero]
      · intro x hxU
        have hnx : x ∉ tsupport (φ : Euclid3 → ℝ) := fun hx ↦ hxU (hV_sub (φ.tsupport_subset hx))
        simp [image_eq_zero_of_notMem_tsupport hnx]
      · intro x hxV
        have hnx : x ∉ tsupport (φ : Euclid3 → ℝ) := fun hx ↦ hxV (φ.tsupport_subset hx)
        simp [image_eq_zero_of_notMem_tsupport hnx]
    have hmom := hs.2 j ⟨W1p.ofTestFunctionₗ volume U 2 Φ, W1p.ofTestFunctionₗ_mem_w1p0Submodule Φ⟩
    exact (congrArg₂ (· - ·) he hp).trans (hmom.trans hf.symm)

/-- Upper bound on the drift-free energy form `energyFormH1 (flatPrincipal ψ) 0 0` in terms of
gradients only. -/
theorem abs_energyFormH1_flatPrincipal_le {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hψ : IsFlatGraphProfile 3 M ψ) {U : Opens Euclid3} (u v : W1p volume U 2) :
    |energyFormH1 (flatPrincipal ψ) 0 0 u v| ≤
      (1 + M) ^ 5 * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by
  have hM : 0 < M := hψ.pos
  have hE := hψ.uniformlyEllipticOn_flatPrincipal (by norm_num)
  rw [energyFormH1_zero_zero_eq_setIntegral]
  have hmul : Integrable (fun x ↦ ‖W1p.gradient v x‖ * ‖W1p.gradient u x‖)
      (volume.restrict (U : Set Euclid3)) :=
    (Lp.memLp (W1p.gradient v)).norm.integrable_mul (Lp.memLp (W1p.gradient u)).norm
  calc |∫ x in (U : Set Euclid3),
          matrixBilinearForm (flatPrincipal ψ x) (W1p.gradient v x) (W1p.gradient u x)|
      ≤ ∫ x in (U : Set Euclid3),
          ‖matrixBilinearForm (flatPrincipal ψ x) (W1p.gradient v x) (W1p.gradient u x)‖ :=
        abs_integral_le_integral_abs
    _ ≤ ∫ x in (U : Set Euclid3), (1 + M) ^ 5 * (‖W1p.gradient v x‖ * ‖W1p.gradient u x‖) := by
        refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
          (hmul.const_mul _) (Eventually.of_forall fun x ↦ ?_)
        dsimp only
        rw [Real.norm_eq_abs, matrixBilinearForm_apply, ← mul_assoc]
        exact hE.upper_bound (mem_univ x) _ _
    _ = (1 + M) ^ 5 * ∫ x in (U : Set Euclid3), ‖W1p.gradient v x‖ * ‖W1p.gradient u x‖ :=
        integral_const_mul _ _
    _ ≤ (1 + M) ^ 5 * (‖W1p.gradient v‖ * ‖W1p.gradient u‖) := by
        gcongr
        have hcs := abs_real_inner_le_norm
          ((Lp.memLp (W1p.gradient v)).norm.toLp (fun x ↦ ‖W1p.gradient v x‖))
          ((Lp.memLp (W1p.gradient u)).norm.toLp (fun x ↦ ‖W1p.gradient u x‖))
        have hnv : ‖(Lp.memLp (W1p.gradient v)).norm.toLp (fun x ↦ ‖W1p.gradient v x‖)‖ =
            ‖W1p.gradient v‖ := by
          rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
          exact Lp.aestronglyMeasurable _
        have hnu : ‖(Lp.memLp (W1p.gradient u)).norm.toLp (fun x ↦ ‖W1p.gradient u x‖)‖ =
            ‖W1p.gradient u‖ := by
          rw [Lp.norm_toLp, eLpNorm_norm, ← Lp.norm_def]
          exact Lp.aestronglyMeasurable _
        rw [hnv, hnu, inner_lp_eq_setIntegral_real] at hcs
        have hcongr : ∫ x in (U : Set Euclid3),
            ((Lp.memLp (W1p.gradient v)).norm.toLp (fun x ↦ ‖W1p.gradient v x‖) : Euclid3 → ℝ) x *
            ((Lp.memLp (W1p.gradient u)).norm.toLp (fun x ↦ ‖W1p.gradient u x‖) : Euclid3 → ℝ) x =
            ∫ x in (U : Set Euclid3), ‖W1p.gradient v x‖ * ‖W1p.gradient u x‖ := by
          refine integral_congr_ae ?_
          filter_upwards [(Lp.memLp (W1p.gradient v)).norm.coeFn_toLp,
            (Lp.memLp (W1p.gradient u)).norm.coeFn_toLp] with x h1 h2
          rw [h1, h2]
        rw [hcongr] at hcs
        exact (le_abs_self _).trans hcs
    _ = (1 + M) ^ 5 * ‖W1p.gradient u‖ * ‖W1p.gradient v‖ := by ring

/-- **Flattened Nečas pressure normalization** on any bounded open set `U` admitting a Euclidean
Bogovskii right inverse `B`. The shifted pressure `p₀ = p - ⨍_U p` is bounded purely by
`‖f‖` and `‖∇u‖` (independent of `‖p‖`). -/
theorem IsWeakFlattenedStokesOn.exists_sub_avg_pressure_bound_of_bogovskii
    {M : ℝ} {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ)
    {U : Opens Euclid3} (hU_bdd : Bornology.IsBounded (U : Set Euclid3))
    {B : l2ZeroMeanSubmodule U →L[ℝ] SobolevH10Vec U}
    (hB : ∀ g : l2ZeroMeanSubmodule U,
      sobolevDivH10L (Ω := U) (B g) = (g : Lp ℝ 2 (volume.restrict (U : Set Euclid3))))
    {f : Fin 3 → Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
    {h : W1p volume U 2} {u : Fin 3 → W1p volume U 2}
    {p : Lp ℝ 2 (volume.restrict (U : Set Euclid3))}
    (hs : IsWeakFlattenedStokesOn hψ U f h u p) :
    ∃ (c : ℝ) (p₀ : Lp ℝ 2 (volume.restrict (U : Set Euclid3))),
      (p₀ : Euclid3 → ℝ) =ᵐ[volume.restrict (U : Set Euclid3)]
        (fun x ↦ (p : Euclid3 → ℝ) x - c) ∧
      IsWeakFlattenedStokesOn hψ U f h u p₀ ∧
      ‖p₀‖ ≤ (1 + 4 * M) * ‖B‖ *
        ((1 + M) ^ 5 * (∑ j : Fin 3, ‖W1p.gradient (u j)‖) + ∑ j : Fin 3, ‖f j‖) := by
  have hM : 0 < M := hψ.pos
  let c : ℝ := ⨍ y in (U : Set Euclid3), (p : Euclid3 → ℝ) y
  obtain ⟨p₀, hp₀_ae, hs₀⟩ := hs.sub_const_pressure hψ hU_bdd c
  refine ⟨c, p₀, hp₀_ae, hs₀, ?_⟩
  let K : ℝ := (1 + 4 * M) *
    ((1 + M) ^ 5 * (∑ j : Fin 3, ‖W1p.gradient (u j)‖) + ∑ j : Fin 3, ‖f j‖)
  have hKnn : 0 ≤ K := by
    have h1 : 0 ≤ ∑ j : Fin 3, ‖W1p.gradient (u j)‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    have h2 : 0 ≤ ∑ j : Fin 3, ‖f j‖ := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
    dsimp only [K]
    positivity
  have hnecas := necas_inequality_of_bogovskii hU_bdd hB p hKnn fun v ↦ by
    have hdiv_w : ∑ j : Fin 3, flatDerivL hψ U j (piolaH10 hψ U v j : W1p volume U 2) =
        sobolevDivH10L (Ω := U) v := sum_flatDerivL_piolaH10 hψ U v
    have htest := hs.test_sobolevH10Vec hψ (piolaH10 hψ U v)
    rw [hdiv_w] at htest
    have heq : ∫ x in (U : Set Euclid3),
        (p : Euclid3 → ℝ) x * (sobolevDivH10L (Ω := U) v : Euclid3 → ℝ) x =
        (∑ j : Fin 3, energyFormH1 (flatPrincipal ψ) 0 0 (u j)
            (piolaH10 hψ U v j : W1p volume U 2)) -
        ∑ j : Fin 3, ⟪f j, W1p.value (piolaH10 hψ U v j : W1p volume U 2)⟫_ℝ := by
      rw [← inner_lp_eq_setIntegral_real]; linarith
    rw [heq]
    have h1 : |∑ j : Fin 3, energyFormH1 (flatPrincipal ψ) 0 0 (u j)
          (piolaH10 hψ U v j : W1p volume U 2)| ≤
        (1 + M) ^ 5 * (∑ j : Fin 3, ‖W1p.gradient (u j)‖) * ((1 + 4 * M) * ‖v‖) := by
      rw [Finset.mul_sum, Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hwj : ‖W1p.gradient (piolaH10 hψ U v j : W1p volume U 2)‖ ≤ (1 + 4 * M) * ‖v‖ :=
        (W1p.norm_gradient_le _).trans (norm_piolaH10_apply_le hψ U v j)
      exact (abs_energyFormH1_flatPrincipal_le hψ (u j)
          (piolaH10 hψ U v j : W1p volume U 2)).trans
        (mul_le_mul_of_nonneg_left hwj (by positivity))
    have h2 : |∑ j : Fin 3, ⟪f j, W1p.value (piolaH10 hψ U v j : W1p volume U 2)⟫_ℝ| ≤
        (∑ j : Fin 3, ‖f j‖) * ((1 + 4 * M) * ‖v‖) := by
      rw [Finset.sum_mul]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
      have hwj : ‖W1p.value (piolaH10 hψ U v j : W1p volume U 2)‖ ≤ (1 + 4 * M) * ‖v‖ :=
        (W1p.norm_value_le _).trans (norm_piolaH10_apply_le hψ U v j)
      exact (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left hwj (norm_nonneg _))
    calc |(∑ j : Fin 3, energyFormH1 (flatPrincipal ψ) 0 0 (u j)
            (piolaH10 hψ U v j : W1p volume U 2)) -
            ∑ j : Fin 3, ⟪f j, W1p.value (piolaH10 hψ U v j : W1p volume U 2)⟫_ℝ|
        ≤ |∑ j : Fin 3, energyFormH1 (flatPrincipal ψ) 0 0 (u j)
            (piolaH10 hψ U v j : W1p volume U 2)| +
            |∑ j : Fin 3, ⟪f j, W1p.value (piolaH10 hψ U v j : W1p volume U 2)⟫_ℝ| := abs_sub _ _
      _ ≤ K * ‖v‖ := by
          have hKeq : K * ‖v‖ = (1 + M) ^ 5 * (∑ j : Fin 3, ‖W1p.gradient (u j)‖) *
              ((1 + 4 * M) * ‖v‖) + (∑ j : Fin 3, ‖f j‖) * ((1 + 4 * M) * ‖v‖) := by
            dsimp only [K]; ring
          linarith
  have hnorm_eq : ‖p₀‖ = lpNorm (fun x ↦ (p : Euclid3 → ℝ) x - c) 2
      (volume.restrict (U : Set Euclid3)) := by
    rw [lpNorm, Lp.norm_def]
    congr 1
    exact eLpNorm_congr_ae hp₀_ae
  rw [hnorm_eq]
  exact hnecas.trans_eq (by dsimp only [K]; ring)

private lemma exists_bogovskii_of_isStarShapedBall {Ω : Opens Euclid3} {x₀ : Euclid3} {r₀ R₁ : ℝ}
    (hU : IsStarShapedBall (Ω : Set Euclid3) x₀ r₀ R₁) :
    ∃ B : l2ZeroMeanSubmodule Ω →L[ℝ] SobolevH10Vec Ω,
      ∀ f : l2ZeroMeanSubmodule Ω,
        sobolevDivH10L (Ω := Ω) (B f) = (f : Lp ℝ 2 (volume.restrict (Ω : Set Euclid3))) := by
  cases Ω with
  | mk U hOpen => exact exists_bogovskii_starShaped hU

/-- Nečas pressure normalization on a flat box `flatBoxOpen r` (`r > 0`), with a constant depending
only on `r` and `M`. -/
theorem IsWeakFlattenedStokesOn.exists_sub_avg_pressure_bound_flatBox
    {M r : ℝ} (hr : 0 < r) {ψ : EuclideanSpace ℝ (Fin 2) → ℝ} (hψ : IsFlatGraphProfile 3 M ψ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (f : Fin 3 → Lp ℝ 2 (volume.restrict (flatBox r)))
        (h : W1p volume (flatBoxOpen r) 2) (u : Fin 3 → W1p volume (flatBoxOpen r) 2)
        (p : Lp ℝ 2 (volume.restrict (flatBox r))),
        IsWeakFlattenedStokesOn hψ (flatBoxOpen r) f h u p →
        ∃ (c : ℝ) (p₀ : Lp ℝ 2 (volume.restrict (flatBox r))),
          (p₀ : Euclid3 → ℝ) =ᵐ[volume.restrict (flatBox r)]
            (fun x ↦ (p : Euclid3 → ℝ) x - c) ∧
          IsWeakFlattenedStokesOn hψ (flatBoxOpen r) f h u p₀ ∧
          ‖p₀‖ ≤ C * (∑ j : Fin 3, ‖W1p.gradient (u j)‖ + ∑ j : Fin 3, ‖f j‖) := by
  obtain ⟨B, hB⟩ :=
    exists_bogovskii_of_isStarShapedBall (Ω := flatBoxOpen r) (isStarShapedBall_flatBox hr)
  have hM : 0 < M := hψ.pos
  refine ⟨(1 + 4 * M) * ‖B‖ * (1 + M) ^ 5, by positivity, fun f h u p hs ↦ ?_⟩
  obtain ⟨c, p₀, hp₀_ae, hs₀, hle⟩ :=
    hs.exists_sub_avg_pressure_bound_of_bogovskii hψ (isBounded_flatBox r) hB
  refine ⟨c, p₀, hp₀_ae, hs₀, hle.trans ?_⟩
  let G : ℝ := ∑ j : Fin 3, ‖W1p.gradient (u j)‖
  let F : ℝ := ∑ j : Fin 3, ‖f j‖
  have h1le : (1 : ℝ) ≤ (1 + M) ^ 5 := one_le_pow₀ (by linarith)
  have hFnn : 0 ≤ F := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hF_le : F ≤ (1 + M) ^ 5 * F := le_mul_of_one_le_left hFnn h1le
  calc (1 + 4 * M) * ‖B‖ * ((1 + M) ^ 5 * G + F)
      ≤ (1 + 4 * M) * ‖B‖ * ((1 + M) ^ 5 * G + (1 + M) ^ 5 * F) := by gcongr
    _ = (1 + 4 * M) * ‖B‖ * (1 + M) ^ 5 * (G + F) := by ring

end WeakFlattenedStokes

end TauCeti.PDE
