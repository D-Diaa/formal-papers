/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.Convex.SemiConcave
public import TauCeti.Analysis.Calculus.BumpFunction.Convolution
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import PaperLib.Analysis.Convex.HessianTaylor
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Convex.Continuous
import TauCeti.Analysis.Calculus.ContDiff.Convolution
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.Rademacher
import TauCeti.Analysis.Calculus.SecondOrderExpansion
import TauCeti.Analysis.InnerProductSpace.Laplacian.Convolution
import TauCeti.Analysis.InnerProductSpace.Laplacian.Integral
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Local Semi-Convexity and Alexandrov Mollifier Convergence

Finite-dimensional real inner product space theory of locally semi-convex functions and Alexandrov
second-order derivatives under shrinking bump mollification:

1. **Local semi-convexity (`Convex.IsLocallySemiConvexOn`)**: convexity of `x ↦ u x + (C/2)‖x‖²`
   on every compact convex subset `K ⊆ Ω`, equivalence with local paraboloid semi-convexity on open
   sets, local Lipschitz continuity (`IsLocallySemiConvexOn.locallyLipschitzOn`), `C²` membership,
   and Alexandrov a.e. second-order Taylor differentiability.
2. **Alexandrov Hessian and Laplacian**: `Convex.alexandrovHessianReal` and
   `Convex.alexandrovLaplacian`, pointwise agreement with classical derivatives at `C²` points, and
   `AEStronglyMeasurable` regularity via mollifier convergence.
3. **Mollifier convergence (`tendsto_*_convolution_at_*`)**: pointwise convergence of `∇ (u ⋆ φ_k)`
   at differentiability points and of `D² (u ⋆ φ_k)` and `Δ (u ⋆ φ_k)` at Alexandrov points.

## Main declarations

* `Convex.IsLocallySemiConvexOn`, `Convex.isLocallySemiConvexOn_def`,
  `Convex.isLocallySemiConvexOn_iff`, `Convex.IsLocallySemiConvexOn.subset`,
  `Convex.IsLocallySemiConvexOn.of_convexOn`, `Convex.IsLocallySemiConvexOn.of_isSemiConvexOn`,
  `Convex.isLocallySemiConvexOn_of_contDiffOn_two`,
  `Convex.IsLocallySemiConvexOn.exists_ball_isSemiConvexOn`,
  `Convex.IsLocallySemiConvexOn.locallyLipschitzOn`,
  `Convex.IsLocallySemiConvexOn.ae_existsUnique_isSymmetric_isLittleO`
* `Convex.alexandrovHessianReal`, `Convex.alexandrovHessianReal_def`,
  `Convex.alexandrovHessianReal_eq_of_isSymmetric_of_isLittleO`,
  `Convex.alexandrovLaplacian`, `Convex.alexandrovLaplacian_def`,
  `Convex.alexandrovLaplacian_eq_sum`,
  `Convex.alexandrovHessianReal_eq_fderiv_gradient_of_contDiffAt`,
  `Convex.alexandrovLaplacian_eq_laplacian_of_contDiffAt`
* `Convex.tendsto_gradient_convolution_at_differentiable`,
  `Convex.tendsto_fderiv_gradient_convolution_at_alexandrov`,
  `Convex.tendsto_laplacian_convolution_at_alexandrov`,
  `Convex.IsLocallySemiConvexOn.aestronglyMeasurable_alexandrovHessianReal`,
  `Convex.IsLocallySemiConvexOn.aestronglyMeasurable_alexandrovLaplacian`
-/

public section

noncomputable section

open Asymptotics ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory
  MeasureTheory.Measure Metric Set
open scoped Convolution ENNReal Gradient NNReal RealInnerProductSpace Topology

namespace Convex

/-! ### 1. Local semi-convexity and Alexandrov regularity -/

section LocalSemiConvex

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A real function `u` on `Ω` is *locally semi-convex* if on every compact convex subset `K ⊆ Ω`
there exists `C : ℝ` such that `x ↦ u x + (C / 2) * ‖x‖ ^ 2` is convex on `K`. -/
def IsLocallySemiConvexOn (Ω : Set E) (u : E → ℝ) : Prop :=
  ∀ K ⊆ Ω, IsCompact K → Convex ℝ K → ∃ C : ℝ, ConvexOn ℝ K (fun x ↦ u x + (C / 2) * ‖x‖ ^ 2)

/-- Definitional unfolding of `Convex.IsLocallySemiConvexOn`. -/
theorem isLocallySemiConvexOn_def (Ω : Set E) (u : E → ℝ) :
    IsLocallySemiConvexOn Ω u =
      (∀ K ⊆ Ω, IsCompact K → Convex ℝ K →
        ∃ C : ℝ, ConvexOn ℝ K (fun x ↦ u x + (C / 2) * ‖x‖ ^ 2)) := by
  rw [IsLocallySemiConvexOn]

@[simp, grind =]
theorem isLocallySemiConvexOn_iff {Ω : Set E} {u : E → ℝ} :
    IsLocallySemiConvexOn Ω u ↔
      ∀ K ⊆ Ω, IsCompact K → Convex ℝ K →
        ∃ C : ℝ, ConvexOn ℝ K (fun x ↦ u x + (C / 2) * ‖x‖ ^ 2) := by
  rw [IsLocallySemiConvexOn]

/-- Local semi-convexity restricts to subsets. -/
theorem IsLocallySemiConvexOn.subset {Ω Ω' : Set E} {u : E → ℝ}
    (hu : IsLocallySemiConvexOn Ω u) (hΩ : Ω' ⊆ Ω) : IsLocallySemiConvexOn Ω' u :=
  fun K hK hKc hKconv ↦ hu K (hK.trans hΩ) hKc hKconv

/-- Every convex function on `Ω` is locally semi-convex on `Ω`. -/
theorem IsLocallySemiConvexOn.of_convexOn {Ω : Set E} {u : E → ℝ} (hu : ConvexOn ℝ Ω u) :
    IsLocallySemiConvexOn Ω u := fun K hK _ hKconv ↦
  ⟨0, by simpa only [zero_div, zero_mul, add_zero] using hu.subset hK hKconv⟩

/-- Every globally `C`-semi-convex function on `Ω` is locally semi-convex on `Ω`. -/
theorem IsLocallySemiConvexOn.of_isSemiConvexOn {C : ℝ} {Ω : Set E} {u : E → ℝ}
    (hu : TauCeti.IsSemiConvexOn C Ω u) : IsLocallySemiConvexOn Ω u :=
  fun _K hK _ hKconv ↦ ⟨C, (hu.subset hK).convexOn_add_half_mul_norm_sq hKconv⟩

/-- A `C²` function on an open set `Ω` is locally semi-convex on `Ω`. -/
theorem isLocallySemiConvexOn_of_contDiffOn_two {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) : IsLocallySemiConvexOn Ω u := by
  intro K hK hKc hKconv
  have hcont : ContinuousOn (fun x ↦ ‖fderiv ℝ (fderiv ℝ u) x‖) K :=
    ((hu.fderiv_of_isOpen hΩ (m := 1) (by norm_num)).continuousOn_fderiv_of_isOpen hΩ
      le_rfl).norm.mono hK
  obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hcont
  refine ⟨max M 0, hKconv, fun x hx y hy a b ha hb hab ↦ ?_⟩
  set z := a • x + b • y
  have hzK : z ∈ K := hKconv hx hy ha hb hab
  have hseg_x : segment ℝ z x ⊆ Ω := (hKconv.segment_subset hzK hx).trans hK
  have hseg_y : segment ℝ z y ⊆ Ω := (hKconv.segment_subset hzK hy).trans hK
  have hM' : ∀ w ∈ K, ∀ v : E, (-max M 0) * ‖v‖ ^ 2 ≤ fderiv ℝ (fderiv ℝ u) w v v := by
    intro w hw v
    have h1 := ContinuousLinearMap.le_opNorm₂ (fderiv ℝ (fderiv ℝ u) w) v v
    have h2M : ‖fderiv ℝ (fderiv ℝ u) w‖ ≤ M := by
      simpa only [Real.norm_eq_abs, abs_norm] using hM w hw
    have h2 : ‖fderiv ℝ (fderiv ℝ u) w‖ ≤ max M 0 := h2M.trans (le_max_left M 0)
    have h3 : |fderiv ℝ (fderiv ℝ u) w v v| ≤ max M 0 * ‖v‖ ^ 2 := by
      rw [← Real.norm_eq_abs]
      exact h1.trans (by nlinarith [norm_nonneg v])
    linarith [(abs_le.1 h3).1]
  have htx := Convex.quadratic_le_taylorRemainder_of_segment hΩ hu hseg_x fun w hw ↦
    hM' w (hKconv.segment_subset hzK hx hw) (x - z)
  have hty := Convex.quadratic_le_taylorRemainder_of_segment hΩ hu hseg_y fun w hw ↦
    hM' w (hKconv.segment_subset hzK hy hw) (y - z)
  have hdx : DifferentiableAt ℝ u z :=
    (hu.differentiableOn (by norm_num) z (hK hzK)).differentiableAt (hΩ.mem_nhds (hK hzK))
  rw [hdx.hasFDerivAt.taylorRemainder_eq] at htx hty
  have hnorm_x : ‖x‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, x - z⟫_ℝ + ‖x - z‖ ^ 2 := by
    have := norm_add_sq_real z (x - z); rw [add_sub_cancel] at this; linarith
  have hnorm_y : ‖y‖ ^ 2 = ‖z‖ ^ 2 + 2 * ⟪z, y - z⟫_ℝ + ‖y - z‖ ^ 2 := by
    have := norm_add_sq_real z (y - z); rw [add_sub_cancel] at this; linarith
  have hlin : a • (x - z) + b • (y - z) = 0 := by
    calc a • (x - z) + b • (y - z) = z - (a + b) • z := by simp only [z]; module
      _ = 0 := by rw [hab, one_smul, sub_self]
  have hf_zero : a * fderiv ℝ u z (x - z) + b * fderiv ℝ u z (y - z) = 0 := by
    calc a * fderiv ℝ u z (x - z) + b * fderiv ℝ u z (y - z)
        = fderiv ℝ u z (a • (x - z) + b • (y - z)) := by simp [map_add, map_smul]
      _ = 0 := by rw [hlin, map_zero]
  have hin_zero : a * ⟪z, x - z⟫_ℝ + b * ⟪z, y - z⟫_ℝ = 0 := by
    rw [← real_inner_smul_right, ← real_inner_smul_right, ← inner_add_right, hlin, inner_zero_right]
  have hcomb_u := add_le_add (mul_le_mul_of_nonneg_left htx ha) (mul_le_mul_of_nonneg_left hty hb)
  have hfz : a * u z + b * u z = u z := by rw [← add_mul, hab, one_mul]
  have hnz : a * ‖z‖ ^ 2 + b * ‖z‖ ^ 2 = ‖z‖ ^ 2 := by rw [← add_mul, hab, one_mul]
  have hM0 : 0 ≤ max M 0 := le_max_right M 0
  have hquad_comb :
      a * (max M 0 / 2 * ‖x‖ ^ 2) + b * (max M 0 / 2 * ‖y‖ ^ 2) =
        max M 0 / 2 * ‖z‖ ^ 2 + a * (max M 0 / 2 * ‖x - z‖ ^ 2) +
          b * (max M 0 / 2 * ‖y - z‖ ^ 2) := by
    rw [hnorm_x, hnorm_y]
    have hkill : a * (max M 0 / 2 * (2 * ⟪z, x - z⟫_ℝ)) +
        b * (max M 0 / 2 * (2 * ⟪z, y - z⟫_ℝ)) = 0 := by
      calc a * (max M 0 / 2 * (2 * ⟪z, x - z⟫_ℝ)) +
            b * (max M 0 / 2 * (2 * ⟪z, y - z⟫_ℝ))
          = max M 0 * (a * ⟪z, x - z⟫_ℝ + b * ⟪z, y - z⟫_ℝ) := by ring
        _ = 0 := by rw [hin_zero, mul_zero]
    have hsplit :
        a * (max M 0 / 2 * (‖z‖ ^ 2 + 2 * ⟪z, x - z⟫_ℝ + ‖x - z‖ ^ 2)) +
          b * (max M 0 / 2 * (‖z‖ ^ 2 + 2 * ⟪z, y - z⟫_ℝ + ‖y - z‖ ^ 2)) =
        (a * ‖z‖ ^ 2 + b * ‖z‖ ^ 2) * (max M 0 / 2) +
          (a * (max M 0 / 2 * (2 * ⟪z, x - z⟫_ℝ)) +
            b * (max M 0 / 2 * (2 * ⟪z, y - z⟫_ℝ))) +
          a * (max M 0 / 2 * ‖x - z‖ ^ 2) + b * (max M 0 / 2 * ‖y - z‖ ^ 2) := by ring
    rw [hsplit, hnz, hkill, add_zero]; ring
  simp only [smul_eq_mul]
  linarith

variable [FiniteDimensional ℝ E]

/-- Around every point of an open set `Ω`, a locally semi-convex function is `C`-semi-convex
on a ball inside `Ω`. -/
theorem IsLocallySemiConvexOn.exists_ball_isSemiConvexOn {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu : IsLocallySemiConvexOn Ω u) {x : E} (hx : x ∈ Ω) :
    ∃ r > 0, ∃ C : ℝ, ball x r ⊆ Ω ∧ TauCeti.IsSemiConvexOn C (ball x r) u := by
  obtain ⟨r, hr, hrΩ⟩ := Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds hx)
  obtain ⟨C, hC⟩ := hu (closedBall x r) hrΩ (isCompact_closedBall x r) (convex_closedBall x r)
  refine ⟨r, hr, C, ball_subset_closedBall.trans hrΩ, ?_⟩
  rw [TauCeti.isSemiConvexOn_iff_convexOn isOpen_ball (convex_ball x r)]
  exact hC.subset ball_subset_closedBall (convex_ball x r)

/-- A locally semi-convex function on an open set in a finite-dimensional inner product space is
locally Lipschitz on that open set. -/
theorem IsLocallySemiConvexOn.locallyLipschitzOn {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu : IsLocallySemiConvexOn Ω u) : LocallyLipschitzOn Ω u := by
  intro x hx
  obtain ⟨r, hr, C, _, hsemi⟩ := hu.exists_ball_isSemiConvexOn hΩ hx
  have hconv : ConvexOn ℝ (ball x r) (fun y ↦ u y + (C / 2) * ‖y‖ ^ 2) :=
    hsemi.convexOn_add_half_mul_norm_sq (convex_ball x r)
  have hl1 : LocallyLipschitzOn (ball x r) (fun y ↦ u y + (C / 2) * ‖y‖ ^ 2) :=
    hconv.locallyLipschitzOn isOpen_ball
  obtain ⟨K₁, t₁, ht₁, hK₁⟩ := hl1 (mem_ball_self hr)
  rw [nhdsWithin_eq_nhds.2 (isOpen_ball.mem_nhds (mem_ball_self hr))] at ht₁
  let K₂ : ℝ≥0 := (|C| * (‖x‖ + r)).toNNReal
  have hK₂ : LipschitzOnWith K₂ (fun y : E ↦ (C / 2) * ‖y‖ ^ 2) (ball x r) := by
    refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
    have ha_norm : ‖a‖ ≤ ‖x‖ + r := by
      have ha' : ‖a - x‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_ball.1 ha).le
      have htri : ‖a‖ ≤ ‖x‖ + ‖a - x‖ := by simpa using norm_add_le x (a - x)
      linarith
    have hb_norm : ‖b‖ ≤ ‖x‖ + r := by
      have hb' : ‖b - x‖ ≤ r := by rw [← dist_eq_norm]; exact (mem_ball.1 hb).le
      have htri : ‖b‖ ≤ ‖x‖ + ‖b - x‖ := by simpa using norm_add_le x (b - x)
      linarith
    rw [Real.dist_eq, ← mul_sub, abs_mul, abs_div, abs_of_pos (two_pos : (0 : ℝ) < 2)]
    have hsq : |‖a‖ ^ 2 - ‖b‖ ^ 2| ≤ 2 * (‖x‖ + r) * dist a b := by
      rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
        dist_eq_norm]
      exact mul_le_mul (by linarith) (abs_norm_sub_norm_le a b) (abs_nonneg _) (by positivity)
    have hK₂_ge : |C| * (‖x‖ + r) ≤ K₂ := Real.le_coe_toNNReal _
    calc (|C| / 2) * |‖a‖ ^ 2 - ‖b‖ ^ 2|
        ≤ (|C| / 2) * (2 * (‖x‖ + r) * dist a b) := mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = (|C| * (‖x‖ + r)) * dist a b := by ring
      _ ≤ (K₂ : ℝ) * dist a b := mul_le_mul_of_nonneg_right hK₂_ge dist_nonneg
  let s : Set E := t₁ ∩ ball x r
  have hs : s ∈ 𝓝 x := Filter.inter_mem ht₁ (ball_mem_nhds x hr)
  refine ⟨K₁ + K₂, Ω ∩ s, inter_mem_nhdsWithin Ω hs, ?_⟩
  refine LipschitzOnWith.of_dist_le_mul fun a ha b hb ↦ ?_
  have h1 := (hK₁.mono inter_subset_left).dist_le_mul a ha.2 b hb.2
  have h2 := (hK₂.mono inter_subset_right).dist_le_mul a ha.2 b hb.2
  rw [Real.dist_eq] at h1 h2 ⊢
  have htri : |u a - u b| ≤ |(u a + (C / 2) * ‖a‖ ^ 2) - (u b + (C / 2) * ‖b‖ ^ 2)| +
      |(C / 2) * ‖a‖ ^ 2 - (C / 2) * ‖b‖ ^ 2| := by
    have hsplit : u a - u b =
        ((u a + (C / 2) * ‖a‖ ^ 2) - (u b + (C / 2) * ‖b‖ ^ 2)) -
          ((C / 2) * ‖a‖ ^ 2 - (C / 2) * ‖b‖ ^ 2) := by ring
    rw [hsplit]
    exact abs_sub _ _
  push_cast
  linarith

/-- **Alexandrov's theorem for locally semi-convex functions on open sets.** -/
theorem IsLocallySemiConvexOn.ae_existsUnique_isSymmetric_isLittleO [MeasurableSpace E]
    [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure] {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu : IsLocallySemiConvexOn Ω u) :
    ∀ᵐ x ∂μ, x ∈ Ω → DifferentiableAt ℝ u x ∧ ∃! A : E →L[ℝ] E, A.IsSymmetric ∧
      (fun x' ↦ u x' - u x - ⟪∇ u x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := by
  choose r hr C _hrΩ hsemi using fun x : Ω ↦ hu.exists_ball_isSemiConvexOn hΩ x.2
  obtain ⟨c, hc, hΩeq⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : Ω ↦ ball x.1 (r x))
    fun _ ↦ isOpen_ball
  have hΩsub : Ω ⊆ ⋃ x ∈ c, ball x.1 (r x) := by
    rw [hΩeq]; exact fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩
  have hballs : ∀ x ∈ c, ∀ᵐ z ∂μ, z ∈ ball x.1 (r x) →
      DifferentiableAt ℝ u z ∧ ∃! A : E →L[ℝ] E, A.IsSymmetric ∧
        (fun x' ↦ u x' - u z - ⟪∇ u z, x' - z⟫_ℝ - ⟪A (x' - z), x' - z⟫_ℝ / 2)
          =o[𝓝 z] fun x' ↦ ‖x' - z‖ ^ 2 := fun x _ ↦ by
    filter_upwards [(hsemi x).ae_existsUnique_isSymmetric_isLittleO (μ := μ) isOpen_ball]
      with z hz hzx
    obtain ⟨hd, A, ⟨hAsym, _, hT⟩, _⟩ := hz hzx
    exact ⟨hd, A, ⟨hAsym, hT⟩, fun A' hA' ↦
      TauCeti.eq_of_isSymmetric_of_isLittleO hA'.1 hAsym hA'.2 hT⟩
  filter_upwards [(ae_ball_iff hc).2 hballs] with z hz hzΩ
  obtain ⟨x, hx, hzx⟩ := mem_iUnion₂.1 (hΩsub hzΩ)
  exact hz x hx hzx

end LocalSemiConvex

/-! ### 2. Alexandrov Hessian and Laplacian -/

section AlexandrovOperators

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Canonical Alexandrov Hessian operator of `u` at `x`: equals the unique symmetric operator `A`
appearing in the second-order Taylor expansion of `u` at `x` around `∇ u x` whenever it exists,
and `0` otherwise. -/
noncomputable def alexandrovHessianReal (u : E → ℝ) (x : E) : E →L[ℝ] E := by
  classical
  exact if h : ∃ A : E →L[ℝ] E, A.IsSymmetric ∧
      (fun x' ↦ u x' - u x - ⟪∇ u x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2
    then Classical.choose h else 0

/-- Definitional unfolding of `Convex.alexandrovHessianReal`. -/
theorem alexandrovHessianReal_def (u : E → ℝ) (x : E) :
    alexandrovHessianReal u x = by
      classical
      exact if h : ∃ A : E →L[ℝ] E, A.IsSymmetric ∧
          (fun x' ↦ u x' - u x - ⟪∇ u x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
            =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2
        then Classical.choose h else 0 := by
  rw [alexandrovHessianReal]

/-- Any symmetric operator `A` giving a second-order Taylor expansion of `u` at `x` around `∇ u x`
equals `alexandrovHessianReal u x`. -/
theorem alexandrovHessianReal_eq_of_isSymmetric_of_isLittleO {u : E → ℝ} {x : E} {A : E →L[ℝ] E}
    (hAsym : A.IsSymmetric)
    (hT : (fun x' ↦ u x' - u x - ⟪∇ u x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
      =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2) :
    alexandrovHessianReal u x = A := by
  classical
  have hex : ∃ B : E →L[ℝ] E, B.IsSymmetric ∧
      (fun x' ↦ u x' - u x - ⟪∇ u x, x' - x⟫_ℝ - ⟪B (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := ⟨A, hAsym, hT⟩
  rw [alexandrovHessianReal_def]
  split_ifs
  have hB := Classical.choose_spec hex
  exact TauCeti.eq_of_isSymmetric_of_isLittleO hB.1 hAsym hB.2 hT

/-- `alexandrovHessianReal u x` is always symmetric. -/
theorem isSymmetric_alexandrovHessianReal (u : E → ℝ) (x : E) :
    (alexandrovHessianReal u x).IsSymmetric := by
  classical
  rw [alexandrovHessianReal_def]
  split_ifs with hex
  · exact (Classical.choose_spec hex).1
  · intro v w; simp

/-- `alexandrovHessianReal` agrees whenever `u` and `v` agree on a neighborhood of `x`. -/
theorem alexandrovHessianReal_congr_nhds {u v : E → ℝ} {x : E} (huv : u =ᶠ[𝓝 x] v) :
    alexandrovHessianReal u x = alexandrovHessianReal v x := by
  classical
  have hgr : ∇ u x = ∇ v x := huv.gradient_eq
  have heq : ∀ A : E →L[ℝ] E,
      ((fun x' ↦ u x' - u x - ⟪∇ u x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2) ↔
      ((fun x' ↦ v x' - v x - ⟪∇ v x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2) := fun A ↦ by
    have hux : u x = v x := huv.eq_of_nhds
    refine ⟨fun h ↦ h.congr' ?_ EventuallyEq.rfl, fun h ↦ h.congr' ?_ EventuallyEq.rfl⟩
    · filter_upwards [huv] with x' hx'; rw [hx', hux, hgr]
    · filter_upwards [huv] with x' hx'; rw [hx', hux, hgr]
  by_cases hex : ∃ A : E →L[ℝ] E, A.IsSymmetric ∧
      (fun x' ↦ u x' - u x - ⟪∇ u x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
        =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2
  · obtain ⟨A, hAsym, hT⟩ := hex
    rw [alexandrovHessianReal_eq_of_isSymmetric_of_isLittleO hAsym hT,
      alexandrovHessianReal_eq_of_isSymmetric_of_isLittleO hAsym ((heq A).1 hT)]
  · have hexv : ¬ ∃ A : E →L[ℝ] E, A.IsSymmetric ∧
        (fun x' ↦ v x' - v x - ⟪∇ v x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
          =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := fun ⟨A, hAsym, hT⟩ ↦ hex ⟨A, hAsym, (heq A).2 hT⟩
    simp only [alexandrovHessianReal_def]
    split_ifs; rfl

/-- Alexandrov Laplacian of `u` at `x`: trace of `alexandrovHessianReal u x` along
`stdOrthonormalBasis`. -/
noncomputable def alexandrovLaplacian [FiniteDimensional ℝ E] (u : E → ℝ) (x : E) : ℝ :=
  ∑ i, ⟪alexandrovHessianReal u x (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫_ℝ

/-- Definitional unfolding of `Convex.alexandrovLaplacian`. -/
theorem alexandrovLaplacian_def [FiniteDimensional ℝ E] (u : E → ℝ) (x : E) :
    alexandrovLaplacian u x =
      ∑ i, ⟪alexandrovHessianReal u x (stdOrthonormalBasis ℝ E i),
        stdOrthonormalBasis ℝ E i⟫_ℝ := by
  rw [alexandrovLaplacian]

/-- `alexandrovLaplacian` computes the trace against any finite orthonormal basis. -/
theorem alexandrovLaplacian_eq_sum [FiniteDimensional ℝ E] {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) (u : E → ℝ) (x : E) :
    alexandrovLaplacian u x = ∑ i, ⟪alexandrovHessianReal u x (b i), b i⟫_ℝ := by
  rw [alexandrovLaplacian_def]
  set A := alexandrovHessianReal u x
  set e := stdOrthonormalBasis ℝ E
  have h1 : ∀ j, ⟪A (e j), e j⟫_ℝ = ∑ i, ⟪e j, b i⟫_ℝ * ⟪A (b i), e j⟫_ℝ := fun j ↦ by
    have hrep := b.sum_repr' (e j)
    have hA : A (e j) = ∑ i, ⟪b i, e j⟫_ℝ • A (b i) := by
      conv_lhs => rw [← hrep]
      simp [_root_.map_sum, map_smul]
    rw [hA, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [real_inner_smul_left, real_inner_comm (b i) (e j)]
  have h2 : ∀ i, ⟪A (b i), b i⟫_ℝ = ∑ j, ⟪A (b i), e j⟫_ℝ * ⟪e j, b i⟫_ℝ := fun i ↦ by
    rw [← e.sum_inner_mul_inner (A (b i)) (b i)]
  simp_rw [h1, h2]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- Neighborhood congruence for `alexandrovLaplacian`. -/
theorem alexandrovLaplacian_congr_nhds [FiniteDimensional ℝ E] {u v : E → ℝ} {x : E}
    (huv : u =ᶠ[𝓝 x] v) : alexandrovLaplacian u x = alexandrovLaplacian v x := by
  simp only [alexandrovLaplacian_def, alexandrovHessianReal_congr_nhds huv]

private lemma isLittleO_taylor_two_of_contDiffAt {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) :
    (fun x' ↦ u x' - u x - ⟪∇ u x, x' - x⟫_ℝ - ⟪fderiv ℝ (∇ u) x (x' - x), x' - x⟫_ℝ / 2)
      =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2 := by
  have hu1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (m := 1) (by norm_num)
  let L : E →L[ℝ] StrongDual ℝ E :=
    (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  let L' : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hgrad_fd : HasFDerivAt (∇ u) (L' ∘L fderiv ℝ (fderiv ℝ u) x) x := by
    have hgrad_eq : ∇ u = L' ∘ fderiv ℝ u := rfl
    rw [hgrad_eq]
    exact L'.hasFDerivAt.comp x (hu1.differentiableAt one_ne_zero).hasFDerivAt
  have hdf : fderiv ℝ (∇ u) x = L' ∘L fderiv ℝ (fderiv ℝ u) x := hgrad_fd.fderiv
  let A : E →L[ℝ] E := fderiv ℝ (∇ u) x
  let g : E → ℝ := fun y ↦ u y - ⟪A (y - x), y - x⟫_ℝ / 2
  have hg_cd : ContDiffAt ℝ 2 g x := by
    refine hu.sub ?_
    have hsub : ContDiffAt ℝ 2 (fun y : E ↦ y - x) x :=
      (contDiff_id.sub contDiff_const).contDiffAt
    have hA : ContDiffAt ℝ 2 (fun y : E ↦ A (y - x)) x :=
      A.contDiff.contDiffAt.comp x hsub
    exact (hA.inner ℝ hsub).div_const 2
  have hsym : A.IsSymmetric := by
    have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
      (hu.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
    exact TauCeti.isSymmetric_of_hasFDerivAt_gradient hdiff_ev (hgrad_fd.congr_fderiv hdf.symm)
  have hquad_fd : ∀ y : E, HasFDerivAt (fun z : E ↦ ⟪A (z - x), z - x⟫_ℝ / 2)
      (L (A (y - x))) y := fun y ↦ by
    have h1 := ((A.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).inner ℝ
      ((hasFDerivAt_id y).sub_const x)).mul_const (2⁻¹ : ℝ)
    simp_rw [div_eq_mul_inv]
    refine h1.congr_fderiv ?_
    ext v
    simp only [L, smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, ContinuousLinearEquiv.coe_coe,
      LinearIsometryEquiv.coe_toContinuousLinearEquiv, InnerProductSpace.toDual_apply_apply]
    have hs : ⟪A (y - x), v⟫_ℝ = ⟪v, A (y - x)⟫_ℝ := real_inner_comm _ _
    have hsym_vy : ⟪A v, y - x⟫_ℝ = ⟪A (y - x), v⟫_ℝ :=
      (hsym v (y - x)).trans (real_inner_comm (A (y - x)) v)
    simp only [Function.comp_def, id_eq, ContinuousLinearMap.id_apply, smul_eq_mul]
    linarith
  obtain ⟨r₁, hr₁, hball₁⟩ := Metric.nhds_basis_ball.mem_iff.1
    ((hu.eventually (by norm_num)).and (hg_cd.eventually (by norm_num)))
  have hdu_ball : ∀ y ∈ ball x r₁, DifferentiableAt ℝ u y := fun y hy ↦
    (hball₁ hy).1.differentiableAt (by norm_num)
  have hg_fd : ∀ y ∈ ball x r₁, fderiv ℝ g y = fderiv ℝ u y - L (A (y - x)) :=
    fun y hy ↦ ((hdu_ball y hy).hasFDerivAt.sub (hquad_fd y)).fderiv
  have hg_fd_nhds : fderiv ℝ g =ᶠ[𝓝 x] fun y ↦ fderiv ℝ u y - L (A (y - x)) :=
    eventually_of_mem (ball_mem_nhds x hr₁) hg_fd
  have hcont_g2 : ContinuousAt (fderiv ℝ (fderiv ℝ g)) x :=
    (hg_cd.fderiv_right (m := 1) (by norm_num)).continuousAt_fderiv one_ne_zero
  have hlin_fd : HasFDerivAt (fun y : E ↦ L (A (y - x))) (L.comp A) x := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, ContinuousLinearMap.comp_id, id_eq] using
      (L.comp A).hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)
  have hlin_eq : L.comp A = fderiv ℝ (fderiv ℝ u) x := by
    ext v w
    simp [L, L', hdf, A]
  have hg2_zero : fderiv ℝ (fderiv ℝ g) x = 0 := by
    rw [hg_fd_nhds.fderiv_eq]
    have hfd_sub : HasFDerivAt (fun y ↦ fderiv ℝ u y - L (A (y - x)))
        (fderiv ℝ (fderiv ℝ u) x - L.comp A) x :=
      (hu1.differentiableAt one_ne_zero).hasFDerivAt.sub hlin_fd
    rw [hfd_sub.fderiv, hlin_eq, sub_self]
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.1 hcont_g2 (ε / 2) (half_pos hε)
  refine Filter.eventually_of_mem (ball_mem_nhds x (lt_min hr₁ hr₂)) fun y hy ↦ ?_
  have hy1 : y ∈ ball x r₁ := ball_subset_ball (min_le_left _ _) hy
  have hseg : segment ℝ x y ⊆ ball x r₁ := (convex_ball x r₁).segment_subset (mem_ball_self hr₁) hy1
  have hnorm_g : ‖Convex.taylorRemainder g y x‖ ≤ ((ε / 2) / 2) * ‖y - x‖ ^ 2 := by
    refine Convex.norm_taylorRemainder_le_of_segment isOpen_ball
      (fun z hz ↦ (hball₁ hz).2.contDiffWithinAt) hseg fun z hz ↦ ?_
    have hseg2 : segment ℝ x y ⊆ ball x r₂ :=
      (convex_ball x r₂).segment_subset (mem_ball_self hr₂)
        (ball_subset_ball (min_le_right _ _) hy)
    have hd := hball₂ (hseg2 hz)
    rw [hg2_zero, dist_zero_right] at hd
    exact hd.le
  have htr : Convex.taylorRemainder g y x =
      u y - u x - ⟪∇ u x, y - x⟫_ℝ - ⟪A (y - x), y - x⟫_ℝ / 2 := by
    rw [Convex.taylorRemainder_def, hg_fd x (mem_ball_self hr₁)]
    have hux : fderiv ℝ u x (y - x) = ⟪∇ u x, y - x⟫_ℝ := by
      rw [((hu.differentiableAt (by norm_num)).hasGradientAt.hasFDerivAt).fderiv,
        InnerProductSpace.toDual_apply_apply]
    simp only [g, L, sub_self, map_zero, sub_zero, inner_zero_left, hux]
    ring
  rw [htr, Real.norm_eq_abs] at hnorm_g
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact hnorm_g.trans (by nlinarith [sq_nonneg ‖y - x‖])

/-- At a point where `u` is `C²`, `alexandrovHessianReal u x` equals `fderiv ℝ (∇ u) x`. -/
theorem alexandrovHessianReal_eq_fderiv_gradient_of_contDiffAt {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) : alexandrovHessianReal u x = fderiv ℝ (∇ u) x := by
  have hsym : (fderiv ℝ (∇ u) x).IsSymmetric := by
    have hdiff_ev : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ u y :=
      (hu.eventually (by norm_num)).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
    exact TauCeti.isSymmetric_of_hasFDerivAt_gradient hdiff_ev
      ((hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero).hasFDerivAt
  exact alexandrovHessianReal_eq_of_isSymmetric_of_isLittleO hsym
    (isLittleO_taylor_two_of_contDiffAt hu)

/-- At a point where `u` is `C²`, `alexandrovLaplacian u x` equals `Δ u x`. -/
theorem alexandrovLaplacian_eq_laplacian_of_contDiffAt [FiniteDimensional ℝ E] {u : E → ℝ} {x : E}
    (hu : ContDiffAt ℝ 2 u x) : alexandrovLaplacian u x = Δ u x := by
  have hu1 : ContDiffAt ℝ 1 (fderiv ℝ u) x := hu.fderiv_right (m := 1) (by norm_num)
  let L' : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have hdf : fderiv ℝ (∇ u) x = L' ∘L fderiv ℝ (fderiv ℝ u) x :=
    (L'.hasFDerivAt.comp x (hu1.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [alexandrovLaplacian_def, alexandrovHessianReal_eq_fderiv_gradient_of_contDiffAt hu,
    TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (stdOrthonormalBasis ℝ E)
      (hu1.differentiableAt one_ne_zero)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hev : fderiv ℝ (fun y ↦ fderiv ℝ u y (stdOrthonormalBasis ℝ E i)) x =
      (ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ E i)) ∘L
        fderiv ℝ (fderiv ℝ u) x :=
    ((ContinuousLinearMap.apply ℝ ℝ (stdOrthonormalBasis ℝ E i)).hasFDerivAt.comp x
      (hu1.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  rw [hdf, comp_apply, hev, comp_apply]
  simp [L', InnerProductSpace.toDual_symm_apply]

end AlexandrovOperators

/-! ### 3. Mollifier convergence and measurability of Alexandrov operators -/

section MollifierHelpers

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma quad_taylor_eq_sub_add_const (u₀ : ℝ) (g x : E) (A : E →L[ℝ] E)
    (hAsym : A.IsSymmetric) (y t : E) :
    (u₀ + ⟪g, (y - t) - x⟫_ℝ + ⟪A ((y - t) - x), (y - t) - x⟫_ℝ / 2) =
      (u₀ + ⟪g, y - x⟫_ℝ + ⟪A (y - x), y - x⟫_ℝ / 2) - ⟪y - x, A t⟫_ℝ +
        (-⟪g, t⟫_ℝ + ⟪A t, t⟫_ℝ / 2) := by
  have hsub : (y - t) - x = (y - x) - t := by abel
  have h1 : ⟪A (y - x), t⟫_ℝ = ⟪y - x, A t⟫_ℝ := hAsym (y - x) t
  have h2 : ⟪A t, y - x⟫_ℝ = ⟪y - x, A t⟫_ℝ := (real_inner_comm (A t) (y - x)).symm
  rw [hsub, inner_sub_right g (y - x) t, map_sub A (y - x) t,
    inner_sub_left (A (y - x)) (A t) ((y - x) - t),
    inner_sub_right (A (y - x)) (y - x) t,
    inner_sub_right (A t) (y - x) t, h1, h2]
  ring

private lemma fderiv_quad_taylor_shifted (u₀ : ℝ) (g x m : E) (c : ℝ) (A : E →L[ℝ] E)
    (hAsym : A.IsSymmetric) (y : E) :
    HasFDerivAt (fun z ↦ (u₀ + ⟪g, z - x⟫_ℝ + ⟪A (z - x), z - x⟫_ℝ / 2) - ⟪z - x, m⟫_ℝ + c)
      (innerSL ℝ (g - m + A (y - x))) y := by
  have h1 : HasFDerivAt (fun z ↦ u₀ + ⟪g, z - x⟫_ℝ) (innerSL ℝ g) y := by
    have h := ((innerSL ℝ g).hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).const_add u₀
    simpa [Function.comp_def] using h
  have h2 : HasFDerivAt (fun z : E ↦ ⟪A (z - x), z - x⟫_ℝ / 2) (innerSL ℝ (A (y - x))) y := by
    have h := ((A.hasFDerivAt.comp y ((hasFDerivAt_id y).sub_const x)).inner ℝ
      ((hasFDerivAt_id y).sub_const x)).mul_const (2⁻¹ : ℝ)
    simp_rw [div_eq_mul_inv]
    refine h.congr_fderiv ?_
    ext v
    simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      fderivInnerCLM_apply, innerSL_apply_apply, Function.comp_def, id_eq,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    have hs : ⟪A (y - x), v⟫_ℝ = ⟪v, A (y - x)⟫_ℝ := real_inner_comm _ _
    have hsym_vy : ⟪A v, y - x⟫_ℝ = ⟪A (y - x), v⟫_ℝ :=
      (hAsym v (y - x)).trans (real_inner_comm (A (y - x)) v)
    linarith
  have h3 : HasFDerivAt (fun z ↦ ⟪z - x, m⟫_ℝ) (innerSL ℝ m) y := by
    have h := ((hasFDerivAt_id y).sub_const x).inner ℝ (hasFDerivAt_const m y)
    refine h.congr_fderiv ?_
    ext v
    simp [real_inner_comm]
  have htot := ((h1.add h2).sub h3).add_const c
  refine htot.congr_fderiv ?_
  ext v
  rw [_root_.sub_apply, add_apply, innerSL_apply_apply, innerSL_apply_apply, innerSL_apply_apply,
    innerSL_apply_apply]
  have hA : ⟪A (y - x), v⟫_ℝ = ⟪A y, v⟫_ℝ - ⟪A x, v⟫_ℝ := by
    rw [map_sub, inner_sub_left]
  rw [inner_add_left, inner_sub_left, hA]
  ring

end MollifierHelpers

section MollifierConvergence

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {μ : Measure E} [μ.IsAddHaarMeasure]

private lemma shrinking_normed_eq_scale {R : ℝ} (hR : 0 < R) (k : ℕ) (z : E) :
    (ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ z =
      ((k : ℝ) + 1) ^ Module.finrank ℝ E *
        (ContDiffBump.shrinking (c := (0 : E)) hR 0).normed μ (((k : ℝ) + 1) • z) := by
  set S : ℝ := (k : ℝ) + 1
  have hS : 0 < S := by positivity
  set d := Module.finrank ℝ E
  have hI : ∫ t, (ContDiffBump.shrinking (c := (0 : E)) hR k) t ∂μ =
      (S ^ d)⁻¹ * ∫ s, (ContDiffBump.shrinking (c := (0 : E)) hR 0) s ∂μ := by
    simp_rw [ContDiffBump.shrinking_apply_eq hR k]
    rw [Measure.integral_comp_smul_of_nonneg μ _ S (hR := hS.le), smul_eq_mul]
  have hI0 : ∫ s, (ContDiffBump.shrinking (c := (0 : E)) hR 0) s ∂μ ≠ 0 :=
    ((ContDiffBump.shrinking (c := (0 : E)) hR 0).integral_pos (μ := μ)).ne'
  have hSd : S ^ d ≠ 0 := pow_ne_zero _ hS.ne'
  rw [ContDiffBump.normed_def, ContDiffBump.normed_def, hI, ContDiffBump.shrinking_apply_eq hR k]
  change (ContDiffBump.shrinking (c := (0 : E)) hR 0) (S • z) /
      ((S ^ d)⁻¹ * ∫ s, (ContDiffBump.shrinking (c := (0 : E)) hR 0) s ∂μ) =
    S ^ d * ((ContDiffBump.shrinking (c := (0 : E)) hR 0) (S • z) /
      ∫ s, (ContDiffBump.shrinking (c := (0 : E)) hR 0) s ∂μ)
  field_simp

private lemma fderiv_shrinking_normed_apply {R : ℝ} (hR : 0 < R) (k : ℕ) (z v : E) :
    fderiv ℝ ((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) z v =
      ((k : ℝ) + 1) ^ Module.finrank ℝ E * ((k : ℝ) + 1) *
        fderiv ℝ ((ContDiffBump.shrinking (c := (0 : E)) hR 0).normed μ)
          (((k : ℝ) + 1) • z) v := by
  set S : ℝ := (k : ℝ) + 1
  set d := Module.finrank ℝ E
  set ρ₀ : E → ℝ := (ContDiffBump.shrinking (c := (0 : E)) hR 0).normed μ
  have hcd₀ : ContDiff ℝ 1 ρ₀ :=
    (ContDiffBump.shrinking (c := (0 : E)) hR 0).contDiff_normed
  have hρ₀ : DifferentiableAt ℝ ρ₀ (S • z) := hcd₀.differentiable one_ne_zero (S • z)
  have hfn : ((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) =
      fun y ↦ S ^ d * ρ₀ (S • y) := funext fun y ↦ shrinking_normed_eq_scale hR k y
  have hfd : HasFDerivAt (fun y ↦ S ^ d * ρ₀ (S • y))
      ((S ^ d * S) • fderiv ℝ ρ₀ (S • z)) z := by
    have hsmul : HasFDerivAt (fun y : E ↦ S • y) (S • ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).const_smul S
    have hcomp := (hρ₀.hasFDerivAt.comp z hsmul).const_mul (S ^ d)
    refine hcomp.congr_fderiv ?_
    ext w
    simp [mul_assoc]
  rw [hfn, hfd.fderiv]
  simp [smul_eq_mul, mul_assoc]

private lemma fderiv_fderiv_shrinking_normed_apply {R : ℝ} (hR : 0 < R) (k : ℕ) (z v w : E) :
    fderiv ℝ (fun y ↦ fderiv ℝ ((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) y w) z v =
      ((k : ℝ) + 1) ^ Module.finrank ℝ E * ((k : ℝ) + 1) ^ 2 *
        fderiv ℝ (fun ζ ↦ fderiv ℝ ((ContDiffBump.shrinking (c := (0 : E)) hR 0).normed μ) ζ w)
          (((k : ℝ) + 1) • z) v := by
  set S : ℝ := (k : ℝ) + 1
  set d := Module.finrank ℝ E
  set ρ₀ : E → ℝ := (ContDiffBump.shrinking (c := (0 : E)) hR 0).normed μ
  have hcd₀ : ContDiff ℝ 2 ρ₀ :=
    (ContDiffBump.shrinking (c := (0 : E)) hR 0).contDiff_normed
  have hcd₁ : ContDiff ℝ 1 (fun ζ ↦ fderiv ℝ ρ₀ ζ w) :=
    (hcd₀.fderiv_right (m := 1) (by norm_num)).clm_apply contDiff_const
  have hdiff₁ : DifferentiableAt ℝ (fun ζ ↦ fderiv ℝ ρ₀ ζ w) (S • z) :=
    hcd₁.differentiable one_ne_zero (S • z)
  have hfn : (fun y ↦ fderiv ℝ ((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) y w) =
      fun y ↦ (S ^ d * S) * fderiv ℝ ρ₀ (S • y) w :=
    funext fun y ↦ fderiv_shrinking_normed_apply hR k y w
  have hfd : HasFDerivAt (fun y ↦ (S ^ d * S) * fderiv ℝ ρ₀ (S • y) w)
      ((S ^ d * S ^ 2) • fderiv ℝ (fun ζ ↦ fderiv ℝ ρ₀ ζ w) (S • z)) z := by
    have hsmul : HasFDerivAt (fun y : E ↦ S • y) (S • ContinuousLinearMap.id ℝ E) z :=
      (hasFDerivAt_id z).const_smul S
    have hcomp := (hdiff₁.hasFDerivAt.comp z hsmul).const_mul (S ^ d * S)
    refine hcomp.congr_fderiv ?_
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply, id_apply, map_smul, smul_eq_mul]
    ring
  rw [hfn, hfd.fderiv]
  simp only [smul_apply, smul_eq_mul]

private lemma convolution_shrinking_add {R : ℝ} (hR : 0 < R) (k : ℕ) {w r : E → ℝ}
    (hw : LocallyIntegrable w μ) (hr : LocallyIntegrable r μ) :
    ((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ ⋆[lsmul ℝ ℝ, μ] (w + r)) =
      ((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ ⋆[lsmul ℝ ℝ, μ] w) +
        ((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ ⋆[lsmul ℝ ℝ, μ] r) := by
  set ρ := (ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ
  have hρc : HasCompactSupport ρ :=
    (ContDiffBump.shrinking (c := (0 : E)) hR k).hasCompactSupport_normed
  have hρcont : Continuous ρ := (ContDiffBump.shrinking (c := (0 : E)) hR k).continuous_normed
  have hcw := hρc.convolutionExists_left (lsmul ℝ ℝ) hρcont hw
  have hcr := hρc.convolutionExists_left (lsmul ℝ ℝ) hρcont hr
  ext y
  simp only [convolution_def, lsmul_apply, smul_eq_mul, Pi.add_apply, mul_add]
  exact integral_add (hcw y).integrable (hcr y).integrable

private lemma convolution_quad_taylor_aux {ρ : E → ℝ} (hρc : HasCompactSupport ρ)
    (hρcont : Continuous ρ) (hρi : Integrable ρ μ) (hρ1 : ∫ t, ρ t ∂μ = 1)
    (u₀ : ℝ) (g x : E) (A : E →L[ℝ] E) (hAsym : A.IsSymmetric) (y : E) :
    (ρ ⋆[lsmul ℝ ℝ, μ] fun z ↦ u₀ + ⟪g, z - x⟫_ℝ + ⟪A (z - x), z - x⟫_ℝ / 2) y =
      (u₀ + ⟪g, y - x⟫_ℝ + ⟪A (y - x), y - x⟫_ℝ / 2) -
        ⟪y - x, ∫ t, ρ t • A t ∂μ⟫_ℝ + ∫ t, ρ t * (-⟪g, t⟫_ℝ + ⟪A t, t⟫_ℝ / 2) ∂μ := by
  have hm_int : Integrable (fun t ↦ ρ t • A t) μ :=
    (hρcont.smul A.continuous).integrable_of_hasCompactSupport
      (hρc.mono fun _ ht h0 ↦ ht (by simp [h0]))
  have hc_int : Integrable (fun t ↦ ρ t * (-⟪g, t⟫_ℝ + ⟪A t, t⟫_ℝ / 2)) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hρc.mul_right
    exact hρcont.mul (((continuous_const.inner continuous_id).neg).add
      ((A.continuous.inner continuous_id).div_const 2))
  have hi1 : Integrable (fun t ↦ ρ t * (u₀ + ⟪g, y - x⟫_ℝ + ⟪A (y - x), y - x⟫_ℝ / 2)) μ :=
    hρi.mul_const _
  have hi2 : Integrable (fun t ↦ ⟪y - x, ρ t • A t⟫_ℝ) μ :=
    (innerSL ℝ (y - x)).integrable_comp hm_int
  have hstep :
      (fun t ↦ lsmul ℝ ℝ (ρ t)
        (u₀ + ⟪g, (y - t) - x⟫_ℝ + ⟪A ((y - t) - x), (y - t) - x⟫_ℝ / 2)) =
      fun t ↦
        (ρ t * (u₀ + ⟪g, y - x⟫_ℝ + ⟪A (y - x), y - x⟫_ℝ / 2) - ⟪y - x, ρ t • A t⟫_ℝ) +
          ρ t * (-⟪g, t⟫_ℝ + ⟪A t, t⟫_ℝ / 2) := by
    ext t
    simp only [lsmul_apply, smul_eq_mul,
      quad_taylor_eq_sub_add_const u₀ g x A hAsym y t, real_inner_smul_right]
    ring
  have hadd := integral_add (hi1.sub hi2) hc_int
  simp only [Pi.sub_apply] at hadd
  have hsub := integral_sub hi1 hi2
  have hcomm := (innerSL ℝ (y - x)).integral_comp_comm hm_int
  simp only [innerSL_apply_apply] at hcomm
  rw [convolution_def, hstep, hadd, hsub, integral_mul_const, hρ1, one_mul, hcomm.symm]

private lemma convolution_shrinking_quad_taylor {R : ℝ} (hR : 0 < R) (k : ℕ)
    (u₀ : ℝ) (g x : E) (A : E →L[ℝ] E) (hAsym : A.IsSymmetric) :
    ∃ (m : E) (c : ℝ),
      ((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ ⋆[lsmul ℝ ℝ, μ]
          fun y ↦ u₀ + ⟪g, y - x⟫_ℝ + ⟪A (y - x), y - x⟫_ℝ / 2) =
        fun y ↦ (u₀ + ⟪g, y - x⟫_ℝ + ⟪A (y - x), y - x⟫_ℝ / 2) - ⟪y - x, m⟫_ℝ + c := by
  let b := ContDiffBump.shrinking (c := (0 : E)) hR k
  let ρ := b.normed μ
  refine ⟨∫ t, ρ t • A t ∂μ, ∫ t, ρ t * (-⟪g, t⟫_ℝ + ⟪A t, t⟫_ℝ / 2) ∂μ, ?_⟩
  ext y
  exact convolution_quad_taylor_aux b.hasCompactSupport_normed b.continuous_normed
    b.integrable_normed b.integral_normed u₀ g x A hAsym y

private lemma convolution_shrinking_affine {R : ℝ} (hR : 0 < R) (k : ℕ)
    (u₀ : ℝ) (g x : E) :
    ∃ c : ℝ,
      ((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ ⋆[lsmul ℝ ℝ, μ]
          fun y ↦ u₀ + ⟪g, y - x⟫_ℝ) =
        fun y ↦ (u₀ + ⟪g, y - x⟫_ℝ) + c := by
  let b := ContDiffBump.shrinking (c := (0 : E)) hR k
  let ρ := b.normed μ
  have hρc : HasCompactSupport ρ := b.hasCompactSupport_normed
  have hρcont : Continuous ρ := b.continuous_normed
  have hρi : Integrable ρ μ := b.integrable_normed
  have hc_int : Integrable (fun t ↦ ρ t * (-⟪g, t⟫_ℝ)) μ := by
    refine Continuous.integrable_of_hasCompactSupport ?_ hρc.mul_right
    exact hρcont.mul (continuous_const.inner continuous_id).neg
  refine ⟨∫ t, ρ t * (-⟪g, t⟫_ℝ) ∂μ, ?_⟩
  ext y
  have hstep : (fun t ↦ lsmul ℝ ℝ (ρ t) (u₀ + ⟪g, (y - t) - x⟫_ℝ)) =
      fun t ↦ ρ t * (u₀ + ⟪g, y - x⟫_ℝ) + ρ t * (-⟪g, t⟫_ℝ) := by
    ext t
    have hsub : (y - t) - x = (y - x) - t := by abel
    simp only [lsmul_apply, smul_eq_mul, hsub, inner_sub_right]
    ring
  have hadd := integral_add (hρi.mul_const (u₀ + ⟪g, y - x⟫_ℝ)) hc_int
  rw [convolution_def, hstep, hadd, integral_mul_const, b.integral_normed, one_mul]

private lemma tendsto_fderiv_convolution_at_differentiable {u : E → ℝ} (hu : LocallyIntegrable u μ)
    {R : ℝ} (hR : 0 < R) {x : E} (hdiff : DifferentiableAt ℝ u x) :
    Tendsto
      (fun k : ℕ ↦ fderiv ℝ
        (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) ⋆[lsmul ℝ ℝ, μ] u) x)
      atTop (𝓝 (fderiv ℝ u x)) := by
  let ρ₀ : E → ℝ := (ContDiffBump.shrinking (c := (0 : E)) hR 0).normed μ
  have hρ₀c : HasCompactSupport ρ₀ :=
    (ContDiffBump.shrinking (c := (0 : E)) hR 0).hasCompactSupport_normed
  have hρ₀cd : ContDiff ℝ 1 ρ₀ :=
    (ContDiffBump.shrinking (c := (0 : E)) hR 0).contDiff_normed
  have hρ₀_int : Integrable (fun s ↦ ‖fderiv ℝ ρ₀ s‖) μ :=
    (hρ₀cd.continuous_fderiv one_ne_zero).norm.integrable_of_hasCompactSupport
      (hρ₀c.fderiv ℝ).norm
  set C₀ : ℝ := ∫ s, ‖fderiv ℝ ρ₀ s‖ ∂μ
  have hC₀ : 0 ≤ C₀ := integral_nonneg fun s ↦ norm_nonneg _
  let w : E → ℝ := fun y ↦ u x + ⟪∇ u x, y - x⟫_ℝ
  let r : E → ℝ := fun y ↦ u y - w y
  have hw_loc : LocallyIntegrable w μ :=
    (continuous_const.add (continuous_const.inner
      (continuous_id.sub continuous_const))).locallyIntegrable
  have hr_loc : LocallyIntegrable r μ := hu.sub hw_loc
  have hu_eq : u = w + r := by ext y; simp [r]
  have hr_o : r =o[𝓝 x] fun y ↦ y - x := by
    have hgrad : (fun y ↦ u y - u x - (InnerProductSpace.toDual ℝ E (∇ u x)) (y - x))
        =o[𝓝 x] fun y ↦ y - x :=
      HasFDerivAt.isLittleO hdiff.hasGradientAt
    refine hgrad.congr' (Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl
    simp only [r, w, InnerProductSpace.toDual_apply_apply]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := ε / (2 * R * (C₀ + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.mem_nhds_iff.1 ((Asymptotics.isLittleO_iff.1 hr_o) hε')
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  refine ⟨N, fun k hk ↦ ?_⟩
  set ρ_k := (ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ
  have hρc_k : HasCompactSupport ρ_k :=
    (ContDiffBump.shrinking (c := (0 : E)) hR k).hasCompactSupport_normed
  have hρcd_k : ContDiff ℝ 1 ρ_k :=
    (ContDiffBump.shrinking (c := (0 : E)) hR k).contDiff_normed
  have hsplit : ρ_k ⋆[lsmul ℝ ℝ, μ] u =
      (ρ_k ⋆[lsmul ℝ ℝ, μ] w) + (ρ_k ⋆[lsmul ℝ ℝ, μ] r) := by
    rw [hu_eq, convolution_shrinking_add hR k hw_loc hr_loc]
  have hw_cd : DifferentiableAt ℝ (ρ_k ⋆[lsmul ℝ ℝ, μ] w) x :=
    ((hρc_k.contDiff_convolution_left (lsmul ℝ ℝ) hρcd_k hw_loc).differentiable
      one_ne_zero) x
  have hr_cd : DifferentiableAt ℝ (ρ_k ⋆[lsmul ℝ ℝ, μ] r) x :=
    ((hρc_k.contDiff_convolution_left (lsmul ℝ ℝ) hρcd_k hr_loc).differentiable
      one_ne_zero) x
  have hw_fd : fderiv ℝ (ρ_k ⋆[lsmul ℝ ℝ, μ] w) x = fderiv ℝ u x := by
    obtain ⟨c, hqw⟩ := convolution_shrinking_affine (μ := μ) hR k (u x) (∇ u x) x
    have hfd_w : HasFDerivAt (fun y ↦ (u x + ⟪∇ u x, y - x⟫_ℝ) + c)
        (innerSL ℝ (∇ u x)) x := by
      have h1 := ((innerSL ℝ (∇ u x)).hasFDerivAt.comp x
        ((hasFDerivAt_id x).sub_const x)).const_add (u x)
      have h2 := h1.add_const c
      simpa [Function.comp_def] using h2
    have hin : innerSL ℝ (∇ u x) = InnerProductSpace.toDual ℝ E (∇ u x) := by
      ext v; simp
    rw [hqw, hfd_w.fderiv, hdiff.hasGradientAt.hasFDerivAt.fderiv, hin]
  have hr_fd : ‖fderiv ℝ (ρ_k ⋆[lsmul ℝ ℝ, μ] r) x‖ ≤ ε / 2 := by
    refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
    have hconv_eq : fderiv ℝ (ρ_k ⋆[lsmul ℝ ℝ, μ] r) x v =
        ∫ z, fderiv ℝ ρ_k z v * r (x - z) ∂μ := by
      rw [← convolution_flip]
      rw [hρc_k.fderiv_convolution_right_apply ((lsmul ℝ ℝ).flip) hr_loc hρcd_k x v,
        convolution_def]
      have h1 : (∫ t, (lsmul ℝ ℝ).flip (r t) (fderiv ℝ ρ_k (x - t) v) ∂μ) =
          ∫ t, fderiv ℝ ρ_k (x - t) v * r t ∂μ := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp [smul_eq_mul]
      rw [h1, ← integral_sub_left_eq_self (fun z ↦ fderiv ℝ ρ_k z v * r (x - z)) μ x]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      simp [sub_sub_cancel]
    rw [hconv_eq]
    set S : ℝ := (k : ℝ) + 1
    have hS : 0 < S := by positivity
    set d := Module.finrank ℝ E
    have hSk_gt : R / δ < S := hN.trans_le (by
      have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith)
    have hrad_lt : R / S < δ := (div_lt_iff₀ hS).2 (by
      have h1 : R < S * δ := (div_lt_iff₀ hδ).1 hSk_gt
      linarith)
    have hdom_int : Integrable (fun z ↦ ε' * R * ‖v‖ * (S ^ d * ‖fderiv ℝ ρ₀ (S • z)‖)) μ := by
      have hcomp := (hρ₀_int.comp_smul hS.ne').const_mul (S ^ d)
      exact hcomp.const_mul (ε' * R * ‖v‖)
    have hpt : ∀ z : E, ‖fderiv ℝ ρ_k z v * r (x - z)‖ ≤
        ε' * R * ‖v‖ * (S ^ d * ‖fderiv ℝ ρ₀ (S • z)‖) := fun z ↦ by
      by_cases hz : z ∈ closedBall (0 : E) (R / S)
      · have hz_norm : ‖z‖ ≤ R / S := by simpa [mem_closedBall, dist_zero_right] using hz
        have hxz : dist (x - z) x < δ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact hz_norm.trans_lt hrad_lt
        have hr_le : ‖r (x - z)‖ ≤ ε' * ‖z‖ := by
          have hb := hδ_bound hxz
          simpa [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg] using hb
        have hr_le' : ‖r (x - z)‖ ≤ ε' * (R / S) :=
          hr_le.trans (mul_le_mul_of_nonneg_left hz_norm hε'.le)
        have hf_eq : fderiv ℝ ρ_k z v = S ^ d * S * fderiv ℝ ρ₀ (S • z) v :=
          fderiv_shrinking_normed_apply hR k z v
        have hf_le : ‖fderiv ℝ ρ_k z v‖ ≤ S ^ d * S * ‖fderiv ℝ ρ₀ (S • z)‖ * ‖v‖ := by
          rw [hf_eq, norm_mul, Real.norm_of_nonneg (by positivity)]
          calc (S ^ d * S) * ‖fderiv ℝ ρ₀ (S • z) v‖
              ≤ (S ^ d * S) * (‖fderiv ℝ ρ₀ (S • z)‖ * ‖v‖) :=
                mul_le_mul_of_nonneg_left ((fderiv ℝ ρ₀ (S • z)).le_opNorm v) (by positivity)
            _ = _ := by ring
        calc ‖fderiv ℝ ρ_k z v * r (x - z)‖
            = ‖fderiv ℝ ρ_k z v‖ * ‖r (x - z)‖ := norm_mul _ _
          _ ≤ (S ^ d * S * ‖fderiv ℝ ρ₀ (S • z)‖ * ‖v‖) * (ε' * (R / S)) :=
              mul_le_mul hf_le hr_le' (norm_nonneg _) (by positivity)
          _ = ε' * R * ‖v‖ * (S ^ d * ‖fderiv ℝ ρ₀ (S • z)‖) := by
              field_simp
      · have hz_ts : z ∉ tsupport ρ_k := by
          rw [(ContDiffBump.shrinking (c := (0 : E)) hR k).tsupport_normed_eq,
            ContDiffBump.rOut_shrinking]
          exact hz
        have hloc0 : ρ_k =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport ρ_k).isOpen_compl.mem_nhds hz_ts] with y hy
          exact image_eq_zero_of_notMem_tsupport hy
        have hfd0 : fderiv ℝ ρ_k z = 0 := hloc0.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        simp only [hfd0, _root_.zero_apply, zero_mul, norm_zero]
        positivity
    refine (norm_integral_le_of_norm_le hdom_int (Eventually.of_forall hpt)).trans ?_
    rw [integral_const_mul, integral_const_mul,
      Measure.integral_comp_smul_of_nonneg μ (fun s ↦ ‖fderiv ℝ ρ₀ s‖) S (hR := hS.le),
      smul_eq_mul]
    have hSd : S ^ d ≠ 0 := pow_ne_zero _ hS.ne'
    have hscale_eq : S ^ d * ((S ^ d)⁻¹ * C₀) = C₀ := by field_simp
    rw [hscale_eq]
    have hC₀_lt : C₀ ≤ C₀ + 1 := le_add_of_nonneg_right zero_le_one
    calc ε' * R * ‖v‖ * C₀
        ≤ ε' * R * ‖v‖ * (C₀ + 1) := mul_le_mul_of_nonneg_left hC₀_lt (by positivity)
      _ = (ε / 2) * ‖v‖ := by simp only [ε']; field_simp
  rw [dist_eq_norm, hsplit, fderiv_add hw_cd hr_cd, hw_fd, add_sub_cancel_left]
  exact hr_fd.trans_lt (half_lt_self hε)

/-- At every point of differentiability of a locally integrable function `u`, the gradients of its
shrinking normalized-bump mollifications converge to `∇ u x`. -/
theorem tendsto_gradient_convolution_at_differentiable {u : E → ℝ} (hu : LocallyIntegrable u μ)
    {R : ℝ} (hR : 0 < R) {x : E} (hdiff : DifferentiableAt ℝ u x) :
    Tendsto
      (fun k : ℕ ↦
        ∇ (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) ⋆[lsmul ℝ ℝ, μ] u) x)
      atTop (𝓝 (∇ u x)) := by
  let L' : StrongDual ℝ E →L[ℝ] E :=
    (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.toContinuousLinearMap
  have heq : (fun k : ℕ ↦
        ∇ (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) ⋆[lsmul ℝ ℝ, μ] u) x) =
      fun k : ℕ ↦
        L' (fderiv ℝ (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) ⋆[lsmul ℝ ℝ, μ] u)
          x) := rfl
  have hgx : ∇ u x = L' (fderiv ℝ u x) := rfl
  rw [heq, hgx]
  exact L'.continuous.continuousAt.tendsto.comp
    (tendsto_fderiv_convolution_at_differentiable hu hR hdiff)

/-- At every point where a locally integrable function `u` has an Alexandrov second-order Taylor
expansion with symmetric Hessian `A`, the Hessian `fderiv ℝ (∇ (ρ_k ⋆ u)) x` of the shrinking
normalized-bump mollifications converges to `A` in operator norm. -/
theorem tendsto_fderiv_gradient_convolution_at_alexandrov {u : E → ℝ}
    (hu : LocallyIntegrable u μ) {R : ℝ} (hR : 0 < R) {x : E} {A : E →L[ℝ] E}
    (hAsym : A.IsSymmetric)
    (hT : (fun x' ↦ u x' - u x - ⟪∇ u x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
      =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2) :
    Tendsto (fun k : ℕ ↦
        fderiv ℝ (∇ (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) ⋆[lsmul ℝ ℝ, μ] u))
          x)
      atTop (𝓝 A) := by
  let ρ₀ : E → ℝ := (ContDiffBump.shrinking (c := (0 : E)) hR 0).normed μ
  have hρ₀c : HasCompactSupport ρ₀ :=
    (ContDiffBump.shrinking (c := (0 : E)) hR 0).hasCompactSupport_normed
  have hρ₀cd : ContDiff ℝ 2 ρ₀ :=
    (ContDiffBump.shrinking (c := (0 : E)) hR 0).contDiff_normed
  have hρ₀_int : Integrable (fun s ↦ ‖fderiv ℝ (fderiv ℝ ρ₀) s‖) μ :=
    ((hρ₀cd.fderiv_right (m := 1) (by norm_num)).continuous_fderiv
      one_ne_zero).norm.integrable_of_hasCompactSupport ((hρ₀c.fderiv ℝ).fderiv ℝ).norm
  set C₂ : ℝ := ∫ s, ‖fderiv ℝ (fderiv ℝ ρ₀) s‖ ∂μ
  have hC₂ : 0 ≤ C₂ := integral_nonneg fun s ↦ norm_nonneg _
  let w : E → ℝ := fun y ↦ u x + ⟪∇ u x, y - x⟫_ℝ + ⟪A (y - x), y - x⟫_ℝ / 2
  let r : E → ℝ := fun y ↦ u y - w y
  have hw_loc : LocallyIntegrable w μ :=
    ((continuous_const.add (continuous_const.inner (continuous_id.sub continuous_const))).add
      (((A.continuous.comp (continuous_id.sub continuous_const)).inner
        (continuous_id.sub continuous_const)).div_const 2)).locallyIntegrable
  have hr_loc : LocallyIntegrable r μ := hu.sub hw_loc
  have hu_eq : u = w + r := by ext y; simp [r]
  have hr_o : r =o[𝓝 x] fun y ↦ ‖y - x‖ ^ 2 := by
    refine hT.congr' (Eventually.of_forall fun y ↦ ?_) EventuallyEq.rfl
    simp only [r, w]
    ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  set ε' : ℝ := ε / (2 * R ^ 2 * (C₂ + 1))
  have hε' : 0 < ε' := by positivity
  obtain ⟨δ, hδ, hδ_bound⟩ := Metric.mem_nhds_iff.1 ((Asymptotics.isLittleO_iff.1 hr_o) hε')
  obtain ⟨N, hN⟩ := exists_nat_gt (R / δ)
  refine ⟨N, fun k hk ↦ ?_⟩
  set ρ_k := (ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ
  have hρc_k : HasCompactSupport ρ_k :=
    (ContDiffBump.shrinking (c := (0 : E)) hR k).hasCompactSupport_normed
  have hρcd_k : ContDiff ℝ 2 ρ_k :=
    (ContDiffBump.shrinking (c := (0 : E)) hR k).contDiff_normed
  have hsplit : ρ_k ⋆[lsmul ℝ ℝ, μ] u =
      (ρ_k ⋆[lsmul ℝ ℝ, μ] w) + (ρ_k ⋆[lsmul ℝ ℝ, μ] r) := by
    rw [hu_eq, convolution_shrinking_add hR k hw_loc hr_loc]
  have hw_cd2 : ContDiff ℝ 2 (ρ_k ⋆[lsmul ℝ ℝ, μ] w) :=
    hρc_k.contDiff_convolution_left (lsmul ℝ ℝ) hρcd_k hw_loc
  have hr_cd2 : ContDiff ℝ 2 (ρ_k ⋆[lsmul ℝ ℝ, μ] r) :=
    hρc_k.contDiff_convolution_left (lsmul ℝ ℝ) hρcd_k hr_loc
  have hw_grad_diff : DifferentiableAt ℝ (∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] w)) x :=
    (hw_cd2.gradient_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hr_grad_diff : DifferentiableAt ℝ (∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] r)) x :=
    (hr_cd2.gradient_right (m := 1) le_rfl).differentiable one_ne_zero x
  have hgrad_add : ∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] u) =
      ∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] w) + ∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] r) := by
    ext y
    have hfd1 := ((hw_cd2.differentiable (by norm_num) y).hasFDerivAt.add
      (hr_cd2.differentiable (by norm_num) y).hasFDerivAt).fderiv
    have hval1 : ∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] u) y =
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ρ_k ⋆[lsmul ℝ ℝ, μ] u) y) := rfl
    rw [hval1, hsplit, hfd1, map_add]
    rfl
  have hw_hess : fderiv ℝ (∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] w)) x = A := by
    obtain ⟨m, c, hqw⟩ := convolution_shrinking_quad_taylor (μ := μ) hR k (u x) (∇ u x) x A hAsym
    have hgrad_w : ∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] w) = fun y ↦ (∇ u x - m) + A (y - x) := by
      ext y
      have hfd := fderiv_quad_taylor_shifted (u x) (∇ u x) x m c A hAsym y
      have h1 : fderiv ℝ (ρ_k ⋆[lsmul ℝ ℝ, μ] w) y =
          innerSL ℝ (∇ u x - m + A (y - x)) := by
        rw [hqw]
        simpa [w] using hfd.fderiv
      have hval : ∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] w) y =
          (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (ρ_k ⋆[lsmul ℝ ℝ, μ] w) y) := rfl
      have hsymm_inner : ∀ v : E,
          (InnerProductSpace.toDual ℝ E).symm (innerSL ℝ v) = v := fun v ↦ by
        apply (InnerProductSpace.toDual ℝ E).injective
        ext u
        simp
      rw [hval, h1, hsymm_inner]
    rw [hgrad_w]
    have hA_fd : HasFDerivAt (fun y : E ↦ (∇ u x - m) + A (y - x)) A x := by
      have h := (A.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add (∇ u x - m)
      simpa [Function.comp_def] using h
    exact hA_fd.fderiv
  have hr_hess : ‖fderiv ℝ (∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] r)) x‖ ≤ ε / 2 := by
    refine opNorm_le_bound _ (by positivity) fun v ↦ ?_
    set z₀ : E := fderiv ℝ (∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] r)) x v
    suffices hinner : ‖z₀‖ ^ 2 ≤ (ε / 2 * ‖v‖) * ‖z₀‖ by
      by_cases hz₀ : z₀ = 0
      · rw [hz₀, norm_zero]; positivity
      · have hz₀_pos : 0 < ‖z₀‖ := norm_pos_iff.2 hz₀
        nlinarith [sq_abs ‖z₀‖]
    have hinner_eq : ⟪z₀, z₀⟫_ℝ =
        ∫ z, fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) z v * r (x - z) ∂μ := by
      have hfd_inner : HasFDerivAt (fun y ↦ ⟪∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] r) y, z₀⟫_ℝ)
          ((innerSL ℝ z₀).comp (fderiv ℝ (∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] r)) x)) x := by
        have h := (innerSL ℝ z₀).hasFDerivAt.comp x hr_grad_diff.hasFDerivAt
        have heq_fn : (⇑(innerSL ℝ z₀) ∘ ∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] r)) =
            fun y ↦ ⟪∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] r) y, z₀⟫_ℝ := by
          ext y; simp [real_inner_comm]
        rw [heq_fn] at h
        exact h
      have hfn_eq : (fun y ↦ ⟪∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] r) y, z₀⟫_ℝ) =
          fun y ↦ fderiv ℝ (ρ_k ⋆[lsmul ℝ ℝ, μ] r) y z₀ := by
        ext y
        have hy := (hr_cd2.differentiable (by norm_num) y).hasGradientAt.hasFDerivAt.fderiv
        rw [hy, InnerProductSpace.toDual_apply_apply]
      have hconv_eq : fderiv ℝ (fun y ↦ fderiv ℝ (ρ_k ⋆[lsmul ℝ ℝ, μ] r) y z₀) x v =
          ∫ z, fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) z v * r (x - z) ∂μ := by
        rw [← convolution_flip]
        rw [hρc_k.fderiv_fderiv_convolution_right_apply ((lsmul ℝ ℝ).flip) hr_loc hρcd_k x v z₀,
          convolution_def]
        have h1 : (∫ t, (lsmul ℝ ℝ).flip (r t)
              (fderiv ℝ (fun z ↦ fderiv ℝ ρ_k z z₀) (x - t) v) ∂μ) =
            ∫ t, fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) (x - t) v * r t ∂μ := by
          refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
          simp [smul_eq_mul]
        rw [h1, ← integral_sub_left_eq_self
          (fun z ↦ fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) z v * r (x - z)) μ x]
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        simp [sub_sub_cancel]
      rw [← hconv_eq, ← hfn_eq, hfd_inner.fderiv, ContinuousLinearMap.comp_apply,
        innerSL_apply_apply, real_inner_comm]
    rw [← real_inner_self_eq_norm_sq, hinner_eq]
    set S : ℝ := (k : ℝ) + 1
    have hS : 0 < S := by positivity
    set d := Module.finrank ℝ E
    have hSk_gt : R / δ < S := hN.trans_le (by
      have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith)
    have hrad_lt : R / S < δ := (div_lt_iff₀ hS).2 (by
      have h1 : R < S * δ := (div_lt_iff₀ hδ).1 hSk_gt
      linarith)
    have hdom_int : Integrable
        (fun z ↦ ε' * R ^ 2 * ‖v‖ * ‖z₀‖ * (S ^ d * ‖fderiv ℝ (fderiv ℝ ρ₀) (S • z)‖)) μ :=
      ((hρ₀_int.comp_smul hS.ne').const_mul (S ^ d)).const_mul (ε' * R ^ 2 * ‖v‖ * ‖z₀‖)
    have hpt : ∀ z : E, ‖fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) z v * r (x - z)‖ ≤
        ε' * R ^ 2 * ‖v‖ * ‖z₀‖ * (S ^ d * ‖fderiv ℝ (fderiv ℝ ρ₀) (S • z)‖) := fun z ↦ by
      by_cases hz : z ∈ closedBall (0 : E) (R / S)
      · have hz_norm : ‖z‖ ≤ R / S := by simpa [mem_closedBall, dist_zero_right] using hz
        have hxz : dist (x - z) x < δ := by
          rw [dist_eq_norm, sub_sub_cancel_left, norm_neg]
          exact hz_norm.trans_lt hrad_lt
        have hr_le : ‖r (x - z)‖ ≤ ε' * ‖z‖ ^ 2 := by
          have hb := hδ_bound hxz
          simpa [Real.norm_eq_abs, sub_sub_cancel_left, norm_neg, sq_abs] using hb
        have hr_le' : ‖r (x - z)‖ ≤ ε' * (R / S) ^ 2 :=
          hr_le.trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg z) hz_norm 2) hε'.le)
        have hf_eq : fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) z v =
            S ^ d * S ^ 2 * fderiv ℝ (fun ζ ↦ fderiv ℝ ρ₀ ζ z₀) (S • z) v :=
          fderiv_fderiv_shrinking_normed_apply hR k z v z₀
        have hev_fd : fderiv ℝ (fun ζ ↦ fderiv ℝ ρ₀ ζ z₀) (S • z) =
            (ContinuousLinearMap.apply ℝ ℝ z₀) ∘L fderiv ℝ (fderiv ℝ ρ₀) (S • z) :=
          ((ContinuousLinearMap.apply ℝ ℝ z₀).hasFDerivAt.comp (S • z)
            ((hρ₀cd.fderiv_right (m := 1) (by norm_num)).differentiable
              one_ne_zero (S • z)).hasFDerivAt).fderiv
        have hf0_le : ‖fderiv ℝ (fun ζ ↦ fderiv ℝ ρ₀ ζ z₀) (S • z) v‖ ≤
            ‖fderiv ℝ (fderiv ℝ ρ₀) (S • z)‖ * ‖v‖ * ‖z₀‖ := by
          rw [hev_fd, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply]
          calc ‖fderiv ℝ (fderiv ℝ ρ₀) (S • z) v z₀‖
              ≤ ‖fderiv ℝ (fderiv ℝ ρ₀) (S • z) v‖ * ‖z₀‖ :=
                (fderiv ℝ (fderiv ℝ ρ₀) (S • z) v).le_opNorm z₀
            _ ≤ (‖fderiv ℝ (fderiv ℝ ρ₀) (S • z)‖ * ‖v‖) * ‖z₀‖ :=
                mul_le_mul_of_nonneg_right
                  ((fderiv ℝ (fderiv ℝ ρ₀) (S • z)).le_opNorm v) (norm_nonneg z₀)
        have hf_le : ‖fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) z v‖ ≤
            S ^ d * S ^ 2 * ‖fderiv ℝ (fderiv ℝ ρ₀) (S • z)‖ * ‖v‖ * ‖z₀‖ := by
          rw [hf_eq, norm_mul, Real.norm_of_nonneg (by positivity)]
          calc (S ^ d * S ^ 2) * ‖fderiv ℝ (fun ζ ↦ fderiv ℝ ρ₀ ζ z₀) (S • z) v‖
              ≤ (S ^ d * S ^ 2) * (‖fderiv ℝ (fderiv ℝ ρ₀) (S • z)‖ * ‖v‖ * ‖z₀‖) :=
                mul_le_mul_of_nonneg_left hf0_le (by positivity)
            _ = _ := by ring
        calc ‖fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) z v * r (x - z)‖
            = ‖fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) z v‖ * ‖r (x - z)‖ := norm_mul _ _
          _ ≤ (S ^ d * S ^ 2 * ‖fderiv ℝ (fderiv ℝ ρ₀) (S • z)‖ * ‖v‖ * ‖z₀‖) *
                (ε' * (R / S) ^ 2) :=
              mul_le_mul hf_le hr_le' (norm_nonneg _) (by positivity)
          _ = ε' * R ^ 2 * ‖v‖ * ‖z₀‖ * (S ^ d * ‖fderiv ℝ (fderiv ℝ ρ₀) (S • z)‖) := by
              field_simp
      · have hz_ts : z ∉ tsupport ρ_k := by
          rw [(ContDiffBump.shrinking (c := (0 : E)) hR k).tsupport_normed_eq,
            ContDiffBump.rOut_shrinking]
          exact hz
        have hfd0 : (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) =ᶠ[𝓝 z] 0 := by
          filter_upwards [(isClosed_tsupport ρ_k).isOpen_compl.mem_nhds hz_ts] with y hy
          have hy_loc : ρ_k =ᶠ[𝓝 y] 0 := by
            filter_upwards [(isClosed_tsupport ρ_k).isOpen_compl.mem_nhds hy] with w hw
            exact image_eq_zero_of_notMem_tsupport hw
          simp [hy_loc.fderiv_eq]
        have hfd20 : fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) z = 0 :=
          hfd0.fderiv_eq.trans (fderiv_const_apply (0 : ℝ))
        simp only [hfd20, _root_.zero_apply, zero_mul, norm_zero]
        positivity
    have hnorm_le : ‖∫ z, fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) z v * r (x - z) ∂μ‖ ≤
        ∫ z, ε' * R ^ 2 * ‖v‖ * ‖z₀‖ * (S ^ d * ‖fderiv ℝ (fderiv ℝ ρ₀) (S • z)‖) ∂μ :=
      norm_integral_le_of_norm_le hdom_int (Eventually.of_forall hpt)
    have hSd : S ^ d ≠ 0 := pow_ne_zero _ hS.ne'
    have hscale_eq : S ^ d * ((S ^ d)⁻¹ * C₂) = C₂ := by field_simp
    have hC₂_lt : C₂ ≤ C₂ + 1 := le_add_of_nonneg_right zero_le_one
    calc (∫ z, fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) z v * r (x - z) ∂μ)
        ≤ ‖∫ z, fderiv ℝ (fun ζ ↦ fderiv ℝ ρ_k ζ z₀) z v * r (x - z) ∂μ‖ := by
            rw [Real.norm_eq_abs]; exact le_abs_self _
      _ ≤ ∫ z, ε' * R ^ 2 * ‖v‖ * ‖z₀‖ * (S ^ d * ‖fderiv ℝ (fderiv ℝ ρ₀) (S • z)‖) ∂μ :=
            hnorm_le
      _ = ε' * R ^ 2 * ‖v‖ * ‖z₀‖ *
            (S ^ d * ∫ z, ‖fderiv ℝ (fderiv ℝ ρ₀) (S • z)‖ ∂μ) := by
            rw [integral_const_mul, integral_const_mul]
      _ = ε' * R ^ 2 * ‖v‖ * ‖z₀‖ * C₂ := by
            rw [Measure.integral_comp_smul_of_nonneg μ
              (fun s ↦ ‖fderiv ℝ (fderiv ℝ ρ₀) s‖) S (hR := hS.le), smul_eq_mul, hscale_eq]
      _ ≤ ε' * R ^ 2 * ‖v‖ * ‖z₀‖ * (C₂ + 1) :=
            mul_le_mul_of_nonneg_left hC₂_lt (by positivity)
      _ = (ε / 2 * ‖v‖) * ‖z₀‖ := by simp only [ε']; field_simp
  rw [dist_eq_norm, hgrad_add, fderiv_add hw_grad_diff hr_grad_diff, hw_hess, add_sub_cancel_left]
  exact hr_hess.trans_lt (half_lt_self hε)

/-- At every point where a locally integrable function `u` has an Alexandrov second-order Taylor
expansion with symmetric Hessian `A`, the Laplacians `Δ (ρ_k ⋆ u) x` of its shrinking
normalized-bump mollifications converge to `alexandrovLaplacian u x`. -/
theorem tendsto_laplacian_convolution_at_alexandrov {u : E → ℝ}
    (hu : LocallyIntegrable u μ) {R : ℝ} (hR : 0 < R) {x : E} {A : E →L[ℝ] E}
    (hAsym : A.IsSymmetric)
    (hT : (fun x' ↦ u x' - u x - ⟪∇ u x, x' - x⟫_ℝ - ⟪A (x' - x), x' - x⟫_ℝ / 2)
      =o[𝓝 x] fun x' ↦ ‖x' - x‖ ^ 2) :
    Tendsto (fun k : ℕ ↦
        Δ (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) ⋆[lsmul ℝ ℝ, μ] u) x)
      atTop (𝓝 (alexandrovLaplacian u x)) := by
  have hhess : alexandrovHessianReal u x = A :=
    alexandrovHessianReal_eq_of_isSymmetric_of_isLittleO hAsym hT
  have hclm := tendsto_fderiv_gradient_convolution_at_alexandrov hu hR hAsym hT
  have htr : Tendsto (fun k : ℕ ↦
      ∑ i, ⟪fderiv ℝ (∇ (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ)
        ⋆[lsmul ℝ ℝ, μ] u)) x (stdOrthonormalBasis ℝ E i),
        stdOrthonormalBasis ℝ E i⟫_ℝ)
      atTop (𝓝 (∑ i, ⟪A (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫_ℝ)) := by
    have hsum : ∀ s : Finset (Fin (Module.finrank ℝ E)),
        Tendsto (fun k : ℕ ↦ ∑ i ∈ s,
          ⟪fderiv ℝ (∇ (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ)
            ⋆[lsmul ℝ ℝ, μ] u)) x (stdOrthonormalBasis ℝ E i),
            stdOrthonormalBasis ℝ E i⟫_ℝ)
          atTop (𝓝 (∑ i ∈ s,
            ⟪A (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫_ℝ)) := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
      | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        refine Tendsto.add ?_ ih
        exact (Continuous.inner ((ContinuousLinearMap.apply ℝ E
          (stdOrthonormalBasis ℝ E i)).continuous) continuous_const).continuousAt.tendsto.comp
          hclm
    exact hsum Finset.univ
  have heq : (fun k : ℕ ↦
        Δ (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ) ⋆[lsmul ℝ ℝ, μ] u) x) =
      fun k : ℕ ↦
        ∑ i, ⟪fderiv ℝ (∇ (((ContDiffBump.shrinking (c := (0 : E)) hR k).normed μ)
          ⋆[lsmul ℝ ℝ, μ] u)) x (stdOrthonormalBasis ℝ E i),
          stdOrthonormalBasis ℝ E i⟫_ℝ := by
    ext k
    let b_k := ContDiffBump.shrinking (c := (0 : E)) hR k
    have hcd : ContDiffAt ℝ 2 ((b_k.normed μ) ⋆[lsmul ℝ ℝ, μ] u) x :=
      (b_k.hasCompactSupport_normed.contDiff_convolution_left
        (lsmul ℝ ℝ) b_k.contDiff_normed hu).contDiffAt
    rw [← alexandrovLaplacian_eq_laplacian_of_contDiffAt hcd, alexandrovLaplacian_def,
      alexandrovHessianReal_eq_fderiv_gradient_of_contDiffAt hcd]
  rw [heq, alexandrovLaplacian_def, hhess]
  exact htr

/-- The Alexandrov Hessian of a locally semi-convex function on an open set `Ω` is
`AEStronglyMeasurable` with respect to `μ.restrict Ω`. -/
theorem IsLocallySemiConvexOn.aestronglyMeasurable_alexandrovHessianReal {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu : IsLocallySemiConvexOn Ω u) :
    AEStronglyMeasurable (alexandrovHessianReal u) (μ.restrict Ω) := by
  have hcont_Ω : ContinuousOn u Ω := (hu.locallyLipschitzOn hΩ).continuousOn
  choose r hr hrΩ using fun x : Ω ↦ Metric.nhds_basis_closedBall.mem_iff.1 (hΩ.mem_nhds x.2)
  obtain ⟨c, hc, hΩeq⟩ := TopologicalSpace.isOpen_iUnion_countable (fun x : Ω ↦ ball x.1 (r x))
    fun _ ↦ isOpen_ball
  have hΩsub : Ω ⊆ ⋃ x ∈ c, ball x.1 (r x) := by
    rw [hΩeq]; exact fun y hy ↦ mem_iUnion.2 ⟨⟨y, hy⟩, mem_ball_self (hr ⟨y, hy⟩)⟩
  have hball_meas : ∀ x : c, AEStronglyMeasurable (alexandrovHessianReal u)
      (μ.restrict (ball x.1.1 (r x.1))) := fun x ↦ by
    set B : Set E := ball x.1.1 (r x.1)
    set K : Set E := closedBall x.1.1 (r x.1)
    set ux : E → ℝ := K.indicator u
    have hux_int : Integrable ux μ := by
      have hcon : ContinuousOn u K := hcont_Ω.mono (hrΩ x.1)
      rw [integrable_indicator_iff measurableSet_closedBall]
      exact hcon.integrableOn_compact (isCompact_closedBall (x.1.1 : E) (r x.1))
    have hux_loc : LocallyIntegrable ux μ := hux_int.locallyIntegrable
    have hux_nhds : ∀ y ∈ B, ux =ᶠ[𝓝 y] u := fun y hy ↦ by
      filter_upwards [isOpen_ball.mem_nhds hy] with z hz
      exact indicator_of_mem (ball_subset_closedBall hz) u
    have hconv_ae : ∀ᵐ y ∂(μ.restrict B),
        Tendsto (fun k : ℕ ↦
          fderiv ℝ (∇ (((ContDiffBump.shrinking (c := (0 : E)) one_pos k).normed μ)
            ⋆[lsmul ℝ ℝ, μ] ux)) y)
          atTop (𝓝 (alexandrovHessianReal u y)) := by
      rw [ae_restrict_iff' measurableSet_ball]
      filter_upwards [hu.ae_existsUnique_isSymmetric_isLittleO (μ := μ) hΩ] with y hy hyB
      obtain ⟨_, A, ⟨hAsym, hT⟩, _⟩ := hy (hrΩ x.1 (ball_subset_closedBall hyB))
      have hTu : (fun x' ↦ ux x' - ux y - ⟪∇ ux y, x' - y⟫_ℝ - ⟪A (x' - y), x' - y⟫_ℝ / 2)
          =o[𝓝 y] fun x' ↦ ‖x' - y‖ ^ 2 := by
        have hnh := hux_nhds y hyB
        have hgr : ∇ ux y = ∇ u y := hnh.gradient_eq
        have hy_val : ux y = u y := hnh.eq_of_nhds
        refine hT.congr' ?_ EventuallyEq.rfl
        filter_upwards [hnh] with z hz
        rw [hz, hy_val, hgr]
      have hhess_eq : alexandrovHessianReal u y = A :=
        alexandrovHessianReal_eq_of_isSymmetric_of_isLittleO hAsym hT
      rw [hhess_eq]
      exact tendsto_fderiv_gradient_convolution_at_alexandrov hux_loc one_pos hAsym hTu
    have hseq_meas : ∀ k : ℕ, AEStronglyMeasurable (fun y ↦
        fderiv ℝ (∇ (((ContDiffBump.shrinking (c := (0 : E)) one_pos k).normed μ)
          ⋆[lsmul ℝ ℝ, μ] ux)) y) (μ.restrict B) := fun k ↦ by
      let b_k := ContDiffBump.shrinking (c := (0 : E)) one_pos k
      set ρ_k := b_k.normed μ
      have hcd2 : ContDiff ℝ 2 (ρ_k ⋆[lsmul ℝ ℝ, μ] ux) :=
        b_k.hasCompactSupport_normed.contDiff_convolution_left
          (lsmul ℝ ℝ) b_k.contDiff_normed hux_loc
      have hcont : Continuous (fun y ↦ fderiv ℝ (∇ (ρ_k ⋆[lsmul ℝ ℝ, μ] ux)) y) :=
        (hcd2.gradient_right (m := 1) le_rfl).continuous_fderiv one_ne_zero
      exact hcont.aestronglyMeasurable
    exact aestronglyMeasurable_of_tendsto_ae atTop hseq_meas hconv_ae
  let _ : Countable c := hc.to_subtype
  have hle : μ.restrict Ω ≤ Measure.sum (fun x : c ↦ μ.restrict (ball x.1.1 (r x.1))) := by
    refine Measure.le_iff.2 fun s hs ↦ ?_
    have hcov : s ∩ Ω ⊆ ⋃ x : c, s ∩ ball x.1.1 (r x.1) := by
      intro y ⟨hys, hyΩ⟩
      obtain ⟨x, hx, hyB⟩ := mem_iUnion₂.1 (hΩsub hyΩ)
      exact mem_iUnion.2 ⟨⟨x, hx⟩, hys, hyB⟩
    calc μ.restrict Ω s = μ (s ∩ Ω) := Measure.restrict_apply hs
      _ ≤ μ (⋃ x : c, s ∩ ball x.1.1 (r x.1)) := measure_mono hcov
      _ ≤ ∑' x : c, μ (s ∩ ball x.1.1 (r x.1)) := measure_iUnion_le _
      _ = ∑' x : c, μ.restrict (ball x.1.1 (r x.1)) s := by
          simp_rw [Measure.restrict_apply hs]
      _ = Measure.sum (fun x : c ↦ μ.restrict (ball x.1.1 (r x.1))) s := by
          rw [Measure.sum_apply _ hs]
  exact (aestronglyMeasurable_sum_measure_iff.2 hball_meas).mono_measure hle

/-- The Alexandrov Laplacian of a locally semi-convex function on an open set `Ω` is
`AEStronglyMeasurable` with respect to `μ.restrict Ω`. -/
theorem IsLocallySemiConvexOn.aestronglyMeasurable_alexandrovLaplacian {Ω : Set E} {u : E → ℝ}
    (hΩ : IsOpen Ω) (hu : IsLocallySemiConvexOn Ω u) :
    AEStronglyMeasurable (alexandrovLaplacian u) (μ.restrict Ω) := by
  have hsum : (alexandrovLaplacian u) = fun x ↦
      ∑ i, ⟪alexandrovHessianReal u x (stdOrthonormalBasis ℝ E i),
        stdOrthonormalBasis ℝ E i⟫_ℝ := by
    ext x; rw [alexandrovLaplacian_def]
  rw [hsum]
  refine Finset.aestronglyMeasurable_fun_sum _ fun i _ ↦ ?_
  have hH := hu.aestronglyMeasurable_alexandrovHessianReal (μ := μ) hΩ
  have hev : Continuous (fun A : E →L[ℝ] E ↦
      ⟪A (stdOrthonormalBasis ℝ E i), stdOrthonormalBasis ℝ E i⟫_ℝ) :=
    Continuous.inner ((ContinuousLinearMap.apply ℝ E (stdOrthonormalBasis ℝ E i)).continuous)
      continuous_const
  exact hev.comp_aestronglyMeasurable hH

end MollifierConvergence

end Convex
