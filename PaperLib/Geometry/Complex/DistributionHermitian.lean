/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Complex.HermitianForm
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic

import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Geometry.Manifold.MFDeriv.RestrictScalars

/-!
# Polarized Distribution Manifolds and Perturbed Hermitian Metrics

Fiberwise, compact-parameter, and complex-manifold theory of polarized tangent distributions
`Ξ` and perturbed Hermitian forms `σL + N • σPerp` (used in Barlet/Douady horizontal compactness):

1. **Fiberwise orthogonal splitting and Young–Cauchy–Schwarz perturbation**: for a continuous
   bilinear form `qL` positive definite on a subspace `Ξ` of an inner product space `V` and the
   orthogonal complement form `orthoPerpForm Ξ`, Young's inequality on cross-terms yields an
   explicit threshold `perturbationThreshold qL c₁ > 0` above which `qL + N • orthoPerpForm Ξ`
   is strictly positive definite on all of `V` while agreeing with `qL` on `Ξ`, together with
   complex `I`-invariance and compact-parameter uniform thresholds.
2. **Manifold `SmoothTwoForm` perturbation on compact complex manifolds**: given a smooth real
   `(1, 1)`-form `σL` positive definite on a `J_M`-invariant tangent distribution `Ξ` and a smooth
   semipositive `(1, 1)`-form `σPerp` with kernel `Ξ`, there exists `N₀ > 0` such that for every
   `N ≥ N₀`, `σL + N • σPerp` is `IsHermitian E`, induces a smooth Hermitian Riemannian metric and
   finite Borel volume measure, agrees with `σL` on `Ξ`, and is monotone in `FormLE`.
3. **$N$-rigidity volume criterion**: uniform upper bounds on `∫ (f + N * e) ∂μ` (Bochner,
   `lintegral`, and finite-sum cycle forms) force `e = 0` `μ`-a.e., hence everywhere on any open
   continuity locus (in particular a dense open subset) when `μ` has `IsOpenPosMeasure`.
4. **`[Nontrivial]` witnesses on `ℂ × ℂ`**: explicit polarized distribution `Ξ = ℂ × {0}` on
   `ℂ × ℂ` separating `N = 0` (indefinite), `N = 1` (semipositive non-Hermitian), and `N ≥ 2`
   (Hermitian).

## Main declarations

- `TauCeti.orthoPerpForm`, `TauCeti.orthoPerpForm_def`, `TauCeti.orthoPerpForm_apply`,
  `TauCeti.orthoPerpForm_self_eq_zero_iff`, `TauCeti.orthoPerpForm_map_J`,
  `TauCeti.IsPosDefOn`, `TauCeti.isPosDefOn_def`, `TauCeti.isPosDefOn_iff`,
  `TauCeti.perturbedBilinForm`, `TauCeti.perturbationThreshold`,
  `TauCeti.perturbedBilinForm_coercive`, `TauCeti.IsPosDefOn.exists_pos_perturbedBilinForm_posDef`,
  `TauCeti.exists_pos_perturbedBilinForm_complex`,
  `TauCeti.exists_uniform_pos_perturbedBilinForm_of_compact`,
  `TauCeti.exists_uniform_pos_perturbedBilinForm_ortho_of_compact`.
- `TauCeti.SmoothTwoForm.IsPositiveOn`, `TauCeti.SmoothTwoForm.isPositiveOn_def`,
  `TauCeti.SmoothTwoForm.isPositiveOn_iff`, `TauCeti.SmoothTwoForm.IsKernelOn`,
  `TauCeti.SmoothTwoForm.isKernelOn_def`, `TauCeti.SmoothTwoForm.isKernelOn_iff`,
  `TauCeti.SmoothTwoForm.IsSemipositive.mem_ker_bilinFormAt_iff_eval₂_J_eq_zero`,
  `TauCeti.SmoothTwoForm.IsSemipositive.isKernelOn_iff_forall_eval₂_J_eq_zero`,
  `TauCeti.SmoothTwoForm.IsKernelOn.map_J_mem`,
  `TauCeti.SmoothTwoForm.IsPositiveOn.exists_pos_isHermitian_add_smul`,
  `TauCeti.SmoothTwoForm.IsPositiveOn.exists_pos_metric_add_smul`,
  `TauCeti.SmoothTwoForm.IsSemipositive.formLE_add_smul`.
- `MeasureTheory.ae_eq_zero_of_forall_integral_add_mul_le`,
  `MeasureTheory.ae_eq_zero_of_integral_add_mul_eq`,
  `MeasureTheory.ae_eq_zero_of_forall_lintegral_add_mul_le`,
  `TauCeti.eq_zero_of_forall_sum_mul_add_le`,
  `MeasureTheory.eqOn_zero_of_ae_eq_zero_of_continuousOn`.
- `TauCeti.complexTwoSpaceDist`, `TauCeti.complexTwoSpaceCrossForm`,
  `TauCeti.complexTwoSpaceDistFormL`, `TauCeti.complexTwoSpaceDistFormPerp`,
  `TauCeti.isPositiveOn_complexTwoSpaceDistFormL`,
  `TauCeti.isSemipositive_complexTwoSpaceDistFormPerp`,
  `TauCeti.isKernelOn_complexTwoSpaceDistFormPerp`,
  `TauCeti.not_isSemipositive_complexTwoSpaceDistFormL`,
  `TauCeti.isSemipositive_and_not_isHermitian_one_complexTwoSpace`,
  `TauCeti.isHermitian_add_smul_complexTwoSpace`,
  `TauCeti.exists_nontrivial_distributionHermitian_witnesses`.
-/

public section
noncomputable section

open Bundle MeasureTheory Set
open scoped ContDiff Manifold Topology TauCeti.ComplexManifold

namespace TauCeti

section FiberwiseSplitting

variable {V : Type*} [NormedAddCommGroup V]

section OrthoPerp

variable [InnerProductSpace ℝ V] (Ξ : Submodule ℝ V) [Ξ.HasOrthogonalProjection]

/-- Orthogonal-complement inner product form `g⊥(v, w) := ⟪π_{Ξ⊥}(v), π_{Ξ⊥}(w)⟫_ℝ`
associated to a subspace `Ξ` admitting an orthogonal projection. -/
def orthoPerpForm : V →L[ℝ] V →L[ℝ] ℝ :=
  ((innerSL ℝ (E := V)).comp Ξᗮ.starProjection).flip.comp Ξᗮ.starProjection

/-- Definitional formula for `orthoPerpForm`. -/
theorem orthoPerpForm_def :
    orthoPerpForm Ξ =
      ((innerSL ℝ (E := V)).comp Ξᗮ.starProjection).flip.comp Ξᗮ.starProjection :=
  (rfl)

@[simp, grind =]
theorem orthoPerpForm_apply (v w : V) :
    orthoPerpForm Ξ v w = Inner.inner ℝ (Ξᗮ.starProjection v) (Ξᗮ.starProjection w) := by
  change (((innerSL ℝ (E := V)).comp Ξᗮ.starProjection).flip (Ξᗮ.starProjection v)) w = _
  rw [ContinuousLinearMap.flip_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    real_inner_comm]

theorem orthoPerpForm_symm (v w : V) : orthoPerpForm Ξ v w = orthoPerpForm Ξ w v := by
  rw [orthoPerpForm_apply, orthoPerpForm_apply, real_inner_comm]

theorem orthoPerpForm_self_eq_norm_sq (v : V) :
    orthoPerpForm Ξ v v = ‖Ξᗮ.starProjection v‖ ^ 2 := by
  rw [orthoPerpForm_apply, real_inner_self_eq_norm_sq]

theorem orthoPerpForm_self_nonneg (v : V) : 0 ≤ orthoPerpForm Ξ v v := by
  rw [orthoPerpForm_self_eq_norm_sq]; exact sq_nonneg _

@[grind =]
theorem orthoPerpForm_eq_zero_left {u : V} (hu : u ∈ Ξ) (w : V) :
    orthoPerpForm Ξ u w = 0 := by
  rw [orthoPerpForm_apply]
  have hproj : Ξᗮ.starProjection u = 0 := by
    rw [Submodule.starProjection_orthogonal_val, Ξ.starProjection_eq_self_iff.mpr hu, sub_self]
  rw [hproj, inner_zero_left]

@[grind =]
theorem orthoPerpForm_eq_zero_right (v : V) {u : V} (hu : u ∈ Ξ) :
    orthoPerpForm Ξ v u = 0 := by
  rw [orthoPerpForm_symm, orthoPerpForm_eq_zero_left Ξ hu v]

theorem orthoPerpForm_self_eq_zero_iff (v : V) : orthoPerpForm Ξ v v = 0 ↔ v ∈ Ξ := by
  rw [orthoPerpForm_self_eq_norm_sq, sq_eq_zero_iff, norm_eq_zero,
    Submodule.starProjection_orthogonal_val, sub_eq_zero, eq_comm,
    Submodule.starProjection_eq_self_iff]

theorem orthoPerpForm_self_pos_of_mem_orthogonal {w : V} (hw : w ∈ Ξᗮ) (hw0 : w ≠ 0) :
    0 < orthoPerpForm Ξ w w := by
  rw [orthoPerpForm_self_eq_norm_sq, Ξᗮ.starProjection_eq_self_iff.mpr hw]
  exact sq_pos_of_pos (norm_pos_iff.mpr hw0)

/-- If `J : V →L[ℝ] V` is an orthogonal complex structure (`⟪J u, J v⟫ = ⟪u, v⟫` and
`J (J v) = -v`) preserving `Ξ`, then `orthoPerpForm Ξ` is `J`-invariant. -/
theorem orthoPerpForm_map_J (J : V →L[ℝ] V) (hJsq : ∀ v : V, J (J v) = -v)
    (hJorth : ∀ u v : V, Inner.inner ℝ (J u) (J v) = Inner.inner ℝ u v)
    (hJinv : ∀ u ∈ Ξ, J u ∈ Ξ) (v w : V) :
    orthoPerpForm Ξ (J v) (J w) = orthoPerpForm Ξ v w := by
  have hJorth_mem (z : V) (hz : z ∈ Ξᗮ) : J z ∈ Ξᗮ := by
    intro u hu
    have hneg : J (-(J u)) = u := by rw [map_neg, hJsq, neg_neg]
    rw [← hneg, hJorth]
    exact hz (-(J u)) (Ξ.neg_mem (hJinv u hu))
  have hcomm (x : V) : Ξᗮ.starProjection (J x) = J (Ξᗮ.starProjection x) := by
    refine Submodule.eq_starProjection_of_mem_orthogonal (u := J x)
      (hJorth_mem _ (Ξᗮ.starProjection_apply_mem x)) ?_
    have hsub : x - Ξᗮ.starProjection x ∈ Ξ := by
      rw [Submodule.starProjection_orthogonal_val, sub_sub_cancel]
      exact Ξ.starProjection_apply_mem x
    rw [← map_sub]
    exact Ξ.le_orthogonal_orthogonal (hJinv _ hsub)
  rw [orthoPerpForm_apply, orthoPerpForm_apply, hcomm v, hcomm w, hJorth]

end OrthoPerp

/-- Strict positive definiteness of a continuous real bilinear form `q` on a subspace `Ξ`. -/
def IsPosDefOn [NormedSpace ℝ V] (q : V →L[ℝ] V →L[ℝ] ℝ) (Ξ : Submodule ℝ V) : Prop :=
  ∀ u ∈ Ξ, u ≠ 0 → 0 < q u u

/-- Definitional characterization of `IsPosDefOn`. -/
theorem isPosDefOn_def [NormedSpace ℝ V] (q : V →L[ℝ] V →L[ℝ] ℝ) (Ξ : Submodule ℝ V) :
    IsPosDefOn q Ξ ↔ ∀ u ∈ Ξ, u ≠ 0 → 0 < q u u := Iff.rfl

@[simp, grind =]
theorem isPosDefOn_iff [NormedSpace ℝ V] {q : V →L[ℝ] V →L[ℝ] ℝ} {Ξ : Submodule ℝ V} :
    IsPosDefOn q Ξ ↔ ∀ u ∈ Ξ, u ≠ 0 → 0 < q u u := Iff.rfl

/-- Perturbed bilinear form `qL + N • gPerp`. -/
def perturbedBilinForm [NormedSpace ℝ V] (qL gPerp : V →L[ℝ] V →L[ℝ] ℝ) (N : ℝ) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  qL + N • gPerp

/-- Definitional formula for `perturbedBilinForm`. -/
theorem perturbedBilinForm_def [NormedSpace ℝ V] (qL gPerp : V →L[ℝ] V →L[ℝ] ℝ) (N : ℝ) :
    perturbedBilinForm qL gPerp N = qL + N • gPerp := (rfl)

@[simp, grind =]
theorem perturbedBilinForm_apply [NormedSpace ℝ V] (qL gPerp : V →L[ℝ] V →L[ℝ] ℝ)
    (N : ℝ) (v w : V) :
    perturbedBilinForm qL gPerp N v w = qL v w + N * gPerp v w := by
  simp [perturbedBilinForm_def]

/-- Explicit Young-inequality threshold `‖qL‖ + 2 ‖qL‖² / c₁ + c₁ / 2` guaranteeing positive
definiteness of `qL + N • orthoPerpForm Ξ` whenever `c₁ ‖u‖² ≤ qL u u` on `Ξ`. -/
def perturbationThreshold [NormedSpace ℝ V] (qL : V →L[ℝ] V →L[ℝ] ℝ) (c₁ : ℝ) : ℝ :=
  ‖qL‖ + 2 * ‖qL‖ ^ 2 / c₁ + c₁ / 2

/-- Definitional formula for `perturbationThreshold`. -/
theorem perturbationThreshold_def [NormedSpace ℝ V] (qL : V →L[ℝ] V →L[ℝ] ℝ) (c₁ : ℝ) :
    perturbationThreshold qL c₁ = ‖qL‖ + 2 * ‖qL‖ ^ 2 / c₁ + c₁ / 2 := (rfl)

theorem perturbationThreshold_pos [NormedSpace ℝ V] (qL : V →L[ℝ] V →L[ℝ] ℝ) {c₁ : ℝ}
    (hc₁ : 0 < c₁) : 0 < perturbationThreshold qL c₁ := by
  rw [perturbationThreshold_def]
  have h1 : 0 ≤ ‖qL‖ := norm_nonneg _
  have h2 : 0 ≤ 2 * ‖qL‖ ^ 2 / c₁ := div_nonneg (mul_nonneg zero_le_two (sq_nonneg _)) hc₁.le
  linarith

/-- On a finite-dimensional real normed space, positive definiteness of `q` on `Ξ` implies a
uniform coercive lower bound `c₁ * ‖u‖² ≤ q u u` on `Ξ`. -/
theorem IsPosDefOn.exists_coercive_bound [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {q : V →L[ℝ] V →L[ℝ] ℝ} {Ξ : Submodule ℝ V} (hq : IsPosDefOn q Ξ) :
    ∃ c₁ : ℝ, 0 < c₁ ∧ ∀ u ∈ Ξ, c₁ * ‖u‖ ^ 2 ≤ q u u := by
  by_cases hΞ : Nontrivial Ξ
  · have hclosed : IsClosed (Ξ : Set V) := Ξ.isClosed_of_finiteDimensional
    set S : Set V := (Ξ : Set V) ∩ Metric.sphere (0 : V) 1
    have hS_compact : IsCompact S := (isCompact_sphere (0 : V) 1).inter_left hclosed
    obtain ⟨⟨u₀, hu₀Ξ⟩, hu₀ne⟩ := exists_ne (0 : Ξ)
    have hu₀_ne0 : u₀ ≠ 0 := fun h ↦ hu₀ne (Subtype.ext h)
    have hnu₀ : ‖u₀‖ ≠ 0 := norm_ne_zero_iff.mpr hu₀_ne0
    have hS_ne : S.Nonempty :=
      ⟨‖u₀‖⁻¹ • u₀, Ξ.smul_mem _ hu₀Ξ, by simp [norm_smul, hnu₀]⟩
    have hcont : Continuous (fun v : V ↦ q v v) := q.continuous.clm_apply continuous_id
    obtain ⟨u_min, hu_min_mem, hu_min⟩ := hS_compact.exists_isMinOn hS_ne hcont.continuousOn
    have hc₁ : 0 < q u_min u_min :=
      hq u_min hu_min_mem.1 (ne_zero_of_mem_unit_sphere ⟨u_min, hu_min_mem.2⟩)
    refine ⟨q u_min u_min, hc₁, fun u huΞ ↦ ?_⟩
    by_cases hu0 : u = 0
    · subst hu0; simp
    · have hnu : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu0
      set u₁ : V := ‖u‖⁻¹ • u
      have hu₁S : u₁ ∈ S := ⟨Ξ.smul_mem _ huΞ, by simp [u₁, norm_smul, hnu]⟩
      have hle : q u_min u_min ≤ q u₁ u₁ := hu_min hu₁S
      have hscale : q u u = ‖u‖ ^ 2 * q u₁ u₁ := by
        have hu_eq : u = ‖u‖ • u₁ := by rw [smul_smul, mul_inv_cancel₀ hnu, one_smul]
        conv_lhs => rw [hu_eq, map_smul, map_smul q ‖u‖ u₁, smul_apply, smul_eq_mul, smul_eq_mul]
        ring
      rw [hscale, mul_comm]
      exact mul_le_mul_of_nonneg_left hle (sq_nonneg _)
  · rw [not_nontrivial_iff_subsingleton] at hΞ
    refine ⟨1, zero_lt_one, fun u hu ↦ ?_⟩
    have hu0 : (⟨u, hu⟩ : Ξ) = 0 := Subsingleton.elim _ _
    have hu' : u = 0 := congrArg Subtype.val hu0
    subst hu'; simp

/-- **Fiberwise Young–Cauchy–Schwarz perturbation theorem.** Given `c₁ > 0` with
`c₁ ‖u‖² ≤ qL u u` on `Ξ`, for every `N ≥ perturbationThreshold qL c₁`, the perturbed form
`qL + N • orthoPerpForm Ξ` is globally coercive on `V` with constant `c₁ / 2` and agrees with `qL`
whenever the left argument belongs to `Ξ`. -/
theorem perturbedBilinForm_coercive [InnerProductSpace ℝ V]
    (Ξ : Submodule ℝ V) [Ξ.HasOrthogonalProjection] (qL : V →L[ℝ] V →L[ℝ] ℝ) {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hcoerc : ∀ u ∈ Ξ, c₁ * ‖u‖ ^ 2 ≤ qL u u) {N : ℝ}
    (hN : perturbationThreshold qL c₁ ≤ N) :
    (∀ v : V, (c₁ / 2) * ‖v‖ ^ 2 ≤ perturbedBilinForm qL (orthoPerpForm Ξ) N v v) ∧
      (∀ u ∈ Ξ, ∀ w : V, perturbedBilinForm qL (orthoPerpForm Ξ) N u w = qL u w) := by
  refine ⟨fun v ↦ ?_, fun u hu w ↦ by
    rw [perturbedBilinForm_apply, orthoPerpForm_eq_zero_left Ξ hu w, mul_zero, add_zero]⟩
  set u := Ξ.starProjection v
  set w := Ξᗮ.starProjection v
  have huΞ : u ∈ Ξ := Ξ.starProjection_apply_mem v
  have hw_orth : w ∈ Ξᗮ := by
    rw [show w = v - u from Ξ.starProjection_orthogonal_val v]
    exact Ξ.sub_starProjection_mem_orthogonal v
  have huv : u + w = v := by
    rw [show w = v - u from Ξ.starProjection_orthogonal_val v, add_sub_cancel]
  have hinner0 : Inner.inner ℝ u w = 0 := by
    rw [real_inner_comm]; exact (Ξ.mem_orthogonal' w).mp hw_orth u huΞ
  have hpyth : ‖v‖ ^ 2 = ‖u‖ ^ 2 + ‖w‖ ^ 2 := by
    rw [← huv, norm_add_sq_real, hinner0]; ring
  have hq_exp : qL v v = qL u u + qL u w + qL w u + qL w w := by
    rw [← huv, map_add, map_add, add_apply, add_apply]
    ring
  have hperp_v : orthoPerpForm Ξ v v = ‖w‖ ^ 2 := orthoPerpForm_self_eq_norm_sq Ξ v
  have hcross1 : |qL u w| ≤ ‖qL‖ * ‖u‖ * ‖w‖ := qL.le_opNorm₂ u w
  have hcross2 : |qL w u| ≤ ‖qL‖ * ‖w‖ * ‖u‖ := qL.le_opNorm₂ w u
  have hww : |qL w w| ≤ ‖qL‖ * ‖w‖ * ‖w‖ := qL.le_opNorm₂ w w
  have hcross_sum : -2 * ‖qL‖ * ‖u‖ * ‖w‖ ≤ qL u w + qL w u := by
    linarith [neg_abs_le (qL u w), neg_abs_le (qL w u)]
  have hww_ge : -(‖qL‖ * ‖w‖ ^ 2) ≤ qL w w := by
    have h := neg_abs_le (qL w w)
    nlinarith [hww]
  have hyoung : 2 * ‖qL‖ * ‖u‖ * ‖w‖ ≤ (c₁ / 2) * ‖u‖ ^ 2 + (2 * ‖qL‖ ^ 2 / c₁) * ‖w‖ ^ 2 := by
    have hsq : 0 ≤ (c₁ * ‖u‖ - 2 * ‖qL‖ * ‖w‖) ^ 2 / (2 * c₁) :=
      div_nonneg (sq_nonneg _) (by linarith)
    have hid : (c₁ * ‖u‖ - 2 * ‖qL‖ * ‖w‖) ^ 2 / (2 * c₁) =
        (c₁ / 2) * ‖u‖ ^ 2 + (2 * ‖qL‖ ^ 2 / c₁) * ‖w‖ ^ 2 - 2 * ‖qL‖ * ‖u‖ * ‖w‖ := by
      field_simp; ring
    linarith
  have hN_ge : c₁ / 2 * ‖w‖ ^ 2 ≤ (N - ‖qL‖ - 2 * ‖qL‖ ^ 2 / c₁) * ‖w‖ ^ 2 := by
    rw [perturbationThreshold_def] at hN
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  rw [perturbedBilinForm_apply, hq_exp, hperp_v, hpyth]
  have hquu := hcoerc u huΞ
  nlinarith

/-- Finite-dimensional positive-definite fiberwise perturbation: if `qL` is positive definite on
`Ξ`, there exists `N₀ > 0` such that `qL + N • orthoPerpForm Ξ` is positive definite on `V` for all
`N ≥ N₀` and agrees with `qL` on `Ξ`. -/
theorem IsPosDefOn.exists_pos_perturbedBilinForm_posDef [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] (Ξ : Submodule ℝ V) (qL : V →L[ℝ] V →L[ℝ] ℝ)
    (hqL : IsPosDefOn qL Ξ) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      (∀ v : V, v ≠ 0 → 0 < perturbedBilinForm qL (orthoPerpForm Ξ) N v v) ∧
        (∀ u ∈ Ξ, ∀ u' ∈ Ξ, perturbedBilinForm qL (orthoPerpForm Ξ) N u u' = qL u u') := by
  obtain ⟨c₁, hc₁, hcoerc⟩ := hqL.exists_coercive_bound
  refine ⟨perturbationThreshold qL c₁, perturbationThreshold_pos qL hc₁, fun N hN ↦ ?_⟩
  obtain ⟨hpos, hagree⟩ := perturbedBilinForm_coercive Ξ qL hc₁ hcoerc hN
  refine ⟨fun v hv ↦ ?_, fun u hu u' _ ↦ hagree u hu u'⟩
  exact lt_of_lt_of_le (mul_pos (half_pos hc₁) (sq_pos_of_pos (norm_pos_iff.mpr hv))) (hpos v)

/-- Complex inner-product space specialization: for a complex subspace `Ξ : Submodule ℂ V` and
a `Complex.I`-invariant continuous real bilinear form `qL` positive definite on `Ξ`, there exists
`N₀ > 0` such that for all `N ≥ N₀`, the perturbed form is `Complex.I`-invariant, strictly positive
definite on `V`, and agrees with `qL` on `Ξ`. -/
theorem exists_pos_perturbedBilinForm_complex [InnerProductSpace ℂ V] [FiniteDimensional ℂ V]
    (Ξ : Submodule ℂ V) (qL : V →L[ℝ] V →L[ℝ] ℝ)
    (hqL_inv : ∀ v w : V, qL (Complex.I • v) (Complex.I • w) = qL v w)
    (hqL_pos : ∀ u ∈ Ξ, u ≠ 0 → 0 < qL u u) :
    let _ : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
    let gPerp := orthoPerpForm (Ξ.restrictScalars ℝ)
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      (∀ v w : V,
        perturbedBilinForm qL gPerp N (Complex.I • v) (Complex.I • w) =
          perturbedBilinForm qL gPerp N v w) ∧
      (∀ v : V, v ≠ 0 → 0 < perturbedBilinForm qL gPerp N v v) ∧
      (∀ u ∈ Ξ, ∀ u' ∈ Ξ, perturbedBilinForm qL gPerp N u u' = qL u u') := by
  let _ : InnerProductSpace ℝ V := InnerProductSpace.complexToReal
  have : FiniteDimensional ℝ V := FiniteDimensional.trans ℝ ℂ V
  let J : V →L[ℝ] V := Complex.I • ContinuousLinearMap.id ℝ V
  have hJ_apply (v : V) : J v = Complex.I • v := rfl
  have hJ_sq (v : V) : J (J v) = -v := by
    rw [hJ_apply, hJ_apply, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hJ_orth (u v : V) : Inner.inner ℝ (J u) (J v) = Inner.inner ℝ u v := by
    change RCLike.re (Inner.inner ℂ (Complex.I • u) (Complex.I • v)) =
      RCLike.re (Inner.inner ℂ u v)
    simp [inner_smul_left, inner_smul_right]
  have hJ_inv : ∀ u ∈ Ξ.restrictScalars ℝ, J u ∈ Ξ.restrictScalars ℝ :=
    fun u hu ↦ Ξ.smul_mem Complex.I hu
  obtain ⟨N₀, hN₀, hmain⟩ := IsPosDefOn.exists_pos_perturbedBilinForm_posDef
    (Ξ.restrictScalars ℝ) qL fun u hu hne ↦ hqL_pos u hu hne
  refine ⟨N₀, hN₀, fun N hN ↦ ⟨fun v w ↦ ?_, (hmain N hN).1, (hmain N hN).2⟩⟩
  rw [perturbedBilinForm_apply, perturbedBilinForm_apply, hqL_inv,
    ← hJ_apply v, ← hJ_apply w, orthoPerpForm_map_J (Ξ.restrictScalars ℝ) J hJ_sq hJ_orth hJ_inv]

/-- **Compact-parameter bundle perturbation** (general continuous `(qL, gPerp)` form): over a
compact space `X`, given continuous families `qL, gPerp : X → V →L[ℝ] V →L[ℝ] ℝ` on a
finite-dimensional space `V` such that at each `x : X`, `gPerp x` is nonnegative on the diagonal,
vanishes on `Ξ x`, has diagonal zero-locus inside `Ξ x`, and `qL x` is positive definite on `Ξ x`,
there exists a uniform `N₀ > 0` such that `qL x + N • gPerp x` is strictly positive definite for
all `x : X` and `N ≥ N₀`, and agrees with `qL x` on `Ξ x`. -/
theorem exists_uniform_pos_perturbedBilinForm_of_compact [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {X : Type*} [TopologicalSpace X] [CompactSpace X] (Ξ : X → Submodule ℝ V)
    (qL gPerp : X → V →L[ℝ] V →L[ℝ] ℝ) (hqL_cont : Continuous qL) (hg_cont : Continuous gPerp)
    (hg_nonneg : ∀ (x : X) (v : V), 0 ≤ gPerp x v v)
    (hg_ker : ∀ (x : X) (v : V), gPerp x v v = 0 → v ∈ Ξ x)
    (hg_vanish : ∀ (x : X), ∀ u ∈ Ξ x, ∀ w : V, gPerp x u w = 0)
    (hqL_pos : ∀ (x : X), IsPosDefOn (qL x) (Ξ x)) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ x : X,
      (∀ v : V, v ≠ 0 → 0 < perturbedBilinForm (qL x) (gPerp x) N v v) ∧
        (∀ u ∈ Ξ x, ∀ w : V, perturbedBilinForm (qL x) (gPerp x) N u w = qL x u w) := by
  by_cases hX : Nonempty X
  · by_cases hV : Nontrivial V
    · set K : Set (X × V) := Set.univ ×ˢ Metric.sphere (0 : V) 1
      have hK_compact : IsCompact K := isCompact_univ.prod (isCompact_sphere (0 : V) 1)
      have heval_cont (Φ : X → V →L[ℝ] V →L[ℝ] ℝ) (hΦ : Continuous Φ) :
          Continuous (fun p : X × V ↦ Φ p.1 p.2 p.2) :=
        ((hΦ.comp continuous_fst).clm_apply continuous_snd).clm_apply continuous_snd
      have hq_cont := heval_cont qL hqL_cont
      have hp_cont := heval_cont gPerp hg_cont
      set F : Set (X × V) := K ∩ {p | qL p.1 p.2 p.2 ≤ 0}
      have hF_compact : IsCompact F := hK_compact.inter_right (isClosed_le hq_cont continuous_const)
      have h_pos_of_N (N₀ : ℝ) (hN₀ : 0 < N₀)
          (hbound : ∀ p ∈ K, 0 < qL p.1 p.2 p.2 + N₀ * gPerp p.1 p.2 p.2) :
          ∃ N₀' : ℝ, 0 < N₀' ∧ ∀ N : ℝ, N₀' ≤ N → ∀ x : X,
            (∀ v : V, v ≠ 0 → 0 < perturbedBilinForm (qL x) (gPerp x) N v v) ∧
              (∀ u ∈ Ξ x, ∀ w : V, perturbedBilinForm (qL x) (gPerp x) N u w = qL x u w) := by
        refine ⟨N₀, hN₀, fun N hN x ↦ ⟨fun v hv ↦ ?_, fun u hu w ↦ by
          rw [perturbedBilinForm_apply, hg_vanish x u hu w, mul_zero, add_zero]⟩⟩
        have hnv : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
        set u : V := ‖v‖⁻¹ • v
        have huK : (x, u) ∈ K := ⟨Set.mem_univ x, by simp [u, norm_smul, hnv]⟩
        have hv_eq : v = ‖v‖ • u := by rw [smul_smul, mul_inv_cancel₀ hnv, one_smul]
        have hscale (Φ : V →L[ℝ] V →L[ℝ] ℝ) : Φ v v = ‖v‖ ^ 2 * Φ u u := by
          conv_lhs => rw [hv_eq, map_smul, map_smul Φ ‖v‖ u, smul_apply, smul_eq_mul, smul_eq_mul]
          ring
        rw [perturbedBilinForm_apply, hscale (qL x), hscale (gPerp x)]
        have hcore : 0 < qL x u u + N * gPerp x u u :=
          lt_of_lt_of_le (hbound (x, u) huK)
            (add_le_add_right (mul_le_mul_of_nonneg_right hN (hg_nonneg x u)) _)
        have hnsq : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
        nlinarith
      by_cases hF : F.Nonempty
      · have hF_perp_pos : ∀ p ∈ F, 0 < gPerp p.1 p.2 p.2 := by
          intro p hp
          have hple : qL p.1 p.2 p.2 ≤ 0 := hp.2
          rcases lt_or_eq_of_le (hg_nonneg p.1 p.2) with hlt | heq
          · exact hlt
          · have hmem : p.2 ∈ Ξ p.1 := hg_ker p.1 p.2 heq.symm
            have hne : p.2 ≠ 0 := ne_zero_of_mem_unit_sphere ⟨p.2, hp.1.2⟩
            linarith [hqL_pos p.1 p.2 hmem hne]
        obtain ⟨p_g, hp_g, hg_min⟩ := hF_compact.exists_isMinOn hF hp_cont.continuousOn
        obtain ⟨p_q, hp_q, hq_min⟩ := hF_compact.exists_isMinOn hF hq_cont.continuousOn
        set c₀ : ℝ := gPerp p_g.1 p_g.2 p_g.2
        set m₀ : ℝ := qL p_q.1 p_q.2 p_q.2
        have hc₀ : 0 < c₀ := hF_perp_pos p_g hp_g
        set N₀ : ℝ := max 1 ((1 - m₀) / c₀)
        refine h_pos_of_N N₀ (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) fun p hp ↦ ?_
        by_cases hpF : p ∈ F
        · have hm : m₀ ≤ qL p.1 p.2 p.2 := hq_min hpF
          have hc : c₀ ≤ gPerp p.1 p.2 p.2 := hg_min hpF
          have hN_ge : (1 - m₀) / c₀ ≤ N₀ := le_max_right _ _
          have hN_nonneg : 0 ≤ N₀ := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
          have h1 : 1 - m₀ ≤ N₀ * c₀ := (div_le_iff₀ hc₀).mp hN_ge
          have h2 : N₀ * c₀ ≤ N₀ * gPerp p.1 p.2 p.2 := mul_le_mul_of_nonneg_left hc hN_nonneg
          linarith
        · have hq_pos : 0 < qL p.1 p.2 p.2 := by
            by_contra hle; exact hpF ⟨hp, not_lt.mp hle⟩
          have hN_nonneg : 0 ≤ N₀ := (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).le
          exact add_pos_of_pos_of_nonneg hq_pos (mul_nonneg hN_nonneg (hg_nonneg p.1 p.2))
      · rw [Set.not_nonempty_iff_eq_empty] at hF
        refine h_pos_of_N 1 zero_lt_one fun p hp ↦ ?_
        have hq_pos : 0 < qL p.1 p.2 p.2 := by
          by_contra hle
          have hpF : p ∈ F := ⟨hp, not_lt.mp hle⟩
          rw [hF] at hpF; exact hpF
        exact add_pos_of_pos_of_nonneg hq_pos (mul_nonneg zero_le_one (hg_nonneg p.1 p.2))
    · rw [not_nontrivial_iff_subsingleton] at hV
      refine ⟨1, zero_lt_one, fun N _ x ↦ ⟨fun v hv ↦ absurd (Subsingleton.elim v 0) hv,
        fun u hu w ↦ by rw [perturbedBilinForm_apply, hg_vanish x u hu w, mul_zero, add_zero]⟩⟩
  · rw [not_nonempty_iff] at hX
    refine ⟨1, zero_lt_one, fun _ _ x ↦ False.elim (hX.false x)⟩

/-- Compact-parameter bundle perturbation for a fixed subspace `Ξ` in a finite-dimensional inner
product space `V` with continuous `qL : X → V →L[ℝ] V →L[ℝ] ℝ`. -/
theorem exists_uniform_pos_perturbedBilinForm_ortho_of_compact [InnerProductSpace ℝ V]
    [FiniteDimensional ℝ V] {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (Ξ : Submodule ℝ V) (qL : X → V →L[ℝ] V →L[ℝ] ℝ) (hqL_cont : Continuous qL)
    (hqL_pos : ∀ x : X, IsPosDefOn (qL x) Ξ) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N → ∀ x : X,
      (∀ v : V, v ≠ 0 → 0 < perturbedBilinForm (qL x) (orthoPerpForm Ξ) N v v) ∧
        (∀ u ∈ Ξ, ∀ w : V, perturbedBilinForm (qL x) (orthoPerpForm Ξ) N u w = qL x u w) :=
  exists_uniform_pos_perturbedBilinForm_of_compact (fun _ ↦ Ξ) qL (fun _ ↦ orthoPerpForm Ξ)
    hqL_cont continuous_const (fun _ ↦ orthoPerpForm_self_nonneg Ξ)
    (fun _ v hv ↦ (orthoPerpForm_self_eq_zero_iff Ξ v).mp hv)
    (fun _ _ hu w ↦ orthoPerpForm_eq_zero_left Ξ hu w) hqL_pos

end FiberwiseSplitting

namespace SmoothTwoForm

section ManifoldDistribution

variable (E : Type*) [NormedAddCommGroup E] [NormedSpace ℂ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- A smooth real `2`-form `σ` is **positive on a tangent distribution** `Ξ` when `σ` is a
real `(1, 1)`-form and `σ_x(v, J_M v) > 0` for all `x : M` and all nonzero `v ∈ Ξ x`. -/
def IsPositiveOn (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (Ξ : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)) : Prop :=
  σ.IsRealOneOne E ∧
    ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), v ∈ Ξ x → v ≠ 0 →
      0 < σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v)

variable {E}

/-- A smooth `2`-form `σ` has **kernel `Ξ`** when at every `x : M` the null space of
`σ.bilinFormAt x` equals `Ξ x`. -/
def IsKernelOn (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (Ξ : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)) : Prop :=
  ∀ x : M, LinearMap.ker (σ.bilinFormAt x) = Ξ x

/-- Definitional characterization of `SmoothTwoForm.IsPositiveOn`. -/
theorem isPositiveOn_def (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (Ξ : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    σ.IsPositiveOn E Ξ ↔ σ.IsRealOneOne E ∧
      ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), v ∈ Ξ x → v ≠ 0 →
        0 < σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) :=
  Iff.rfl

@[simp, grind =]
theorem isPositiveOn_iff {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {Ξ : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} :
    σ.IsPositiveOn E Ξ ↔ σ.IsRealOneOne E ∧
      ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x), v ∈ Ξ x → v ≠ 0 →
        0 < σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) :=
  Iff.rfl

/-- Definitional characterization of `SmoothTwoForm.IsKernelOn`. -/
theorem isKernelOn_def (σ : SmoothTwoForm 𝓘(ℝ, E) M)
    (Ξ : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    σ.IsKernelOn Ξ ↔ ∀ x : M, LinearMap.ker (σ.bilinFormAt x) = Ξ x :=
  Iff.rfl

@[simp, grind =]
theorem isKernelOn_iff {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {Ξ : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} :
    σ.IsKernelOn Ξ ↔ ∀ x : M, LinearMap.ker (σ.bilinFormAt x) = Ξ x :=
  Iff.rfl

/-- Any distribution `Ξ` appearing as the kernel of a real `(1, 1)`-form is automatically
`J_M`-invariant (hence a complex tangent distribution). -/
theorem IsKernelOn.map_J_mem {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    {Ξ : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)} (hσ : σ.IsRealOneOne E)
    (hker : σ.IsKernelOn Ξ) (x : M) {v : TangentSpace 𝓘(ℝ, E) x} (hv : v ∈ Ξ x) :
    SmoothAlmostComplexStructure.ofComplexManifold E M x v ∈ Ξ x := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  rw [← hker x, LinearMap.mem_ker, LinearMap.ext_iff] at hv ⊢
  intro w
  rw [SmoothForm.bilinFormAt_apply, LinearMap.zero_apply]
  have hw : J x (-(J x w)) = w := by
    change J.toEndomorphism x (-(J x w)) = w
    rw [map_neg]; exact neg_eq_iff_eq_neg.mpr (J.apply_apply x w)
  rw [← hw, invariant_iff.mp (isRealOneOne_iff.mp hσ) x v (-(J x w))]
  simpa [SmoothForm.bilinFormAt_apply] using hv (-(J x w))

private lemma eval₂_apply_J_symm_of_isSemipositive {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsSemipositive E) (x : M) (u v : TangentSpace 𝓘(ℝ, E) x) :
    σ.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x v) =
      σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x u) := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have h1 := invariant_iff.mp (isRealOneOne_iff.mp hσ.isRealOneOne) x u (J x v)
  rw [J.apply_apply, SmoothBundleForm.eval₂_neg_right] at h1
  have h2 : σ.eval₂ x (-(J x u)) v = σ.eval₂ x u (J x v) := by
    rw [SmoothBundleForm.eval₂_neg_left, h1]
  rw [← h2, SmoothBundleForm.eval₂_neg_left, SmoothBundleForm.eval₂_swap σ x v _]

/-- For a semipositive `(1, 1)`-form `σ`, a tangent vector `v` lies in the kernel of
`σ.bilinFormAt x` if and only if `σ_x(v, J_M v) = 0`. -/
theorem IsSemipositive.mem_ker_bilinFormAt_iff_eval₂_J_eq_zero {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsSemipositive E) (x : M) (v : TangentSpace 𝓘(ℝ, E) x) :
    v ∈ LinearMap.ker (σ.bilinFormAt x) ↔
      σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = 0 := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  rw [LinearMap.mem_ker, LinearMap.ext_iff]
  refine ⟨fun h ↦ by simpa [SmoothForm.bilinFormAt_apply] using h (J x v), fun hv0 w ↦ ?_⟩
  rw [SmoothForm.bilinFormAt_apply, LinearMap.zero_apply]
  have hwJ : J x (-(J x w)) = w := by
    change J.toEndomorphism x (-(J x w)) = w
    rw [map_neg]; exact neg_eq_iff_eq_neg.mpr (J.apply_apply x w)
  have hcs (z : TangentSpace 𝓘(ℝ, E) x) : σ.eval₂ x v (J x z) = 0 := by
    have hpoly (t : ℝ) : 0 ≤ 2 * t * σ.eval₂ x v (J x z) + t ^ 2 * σ.eval₂ x z (J x z) := by
      have h0 := hσ.eval₂_nonneg x (v + t • z)
      have hJadd : J x (v + t • z) = J x v + t • J x z := by
        change J.toEndomorphism x (v + t • z) = J.toEndomorphism x v + t • J.toEndomorphism x z
        rw [map_add, map_smul]
      rw [hJadd, SmoothBundleForm.eval₂_add_left, SmoothBundleForm.eval₂_add_right,
        SmoothBundleForm.eval₂_add_right, SmoothBundleForm.eval₂_smul_left,
        SmoothBundleForm.eval₂_smul_right, SmoothBundleForm.eval₂_smul_left,
        SmoothBundleForm.eval₂_smul_right,
        eval₂_apply_J_symm_of_isSemipositive hσ x z v, hv0] at h0
      simp only [smul_eq_mul] at h0
      linarith
    by_contra hne
    set b := σ.eval₂ x v (J x z)
    set a := σ.eval₂ x z (J x z)
    have ha : 0 ≤ a := hσ.eval₂_nonneg x z
    rcases eq_or_lt_of_le ha with ha0 | ha_pos
    · have h1 := hpoly (-b)
      rw [← ha0, mul_zero, add_zero] at h1
      have hsq : 0 < b ^ 2 := sq_pos_of_ne_zero hne
      nlinarith
    · have h1 := hpoly (-(b / a))
      have : 2 * (-(b / a)) * b + (-(b / a)) ^ 2 * a = -(b ^ 2 / a) := by
        field_simp; ring
      rw [this] at h1
      have hpos : 0 < b ^ 2 / a := div_pos (sq_pos_of_ne_zero hne) ha_pos
      linarith
  simpa only [hwJ] using hcs (-(J x w))

/-- A semipositive `(1, 1)`-form `σ` has kernel `Ξ` if and only if at every `x : M`,
`σ_x(v, J_M v) = 0 ↔ v ∈ Ξ x`. -/
theorem IsSemipositive.isKernelOn_iff_forall_eval₂_J_eq_zero {σ : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσ : σ.IsSemipositive E) (Ξ : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)) :
    σ.IsKernelOn Ξ ↔ ∀ (x : M) (v : TangentSpace 𝓘(ℝ, E) x),
      σ.eval₂ x v (SmoothAlmostComplexStructure.ofComplexManifold E M x v) = 0 ↔ v ∈ Ξ x := by
  simp only [isKernelOn_iff, SetLike.ext_iff, hσ.mem_ker_bilinFormAt_iff_eval₂_J_eq_zero]

/-- Adding a larger scalar multiple of a semipositive `(1, 1)`-form increases in `FormLE`. -/
theorem IsSemipositive.formLE_add_smul {σL σPerp : SmoothTwoForm 𝓘(ℝ, E) M}
    (hσL : σL.IsRealOneOne E) (hσPerp : σPerp.IsSemipositive E) {N₁ N₂ : ℝ} (hN : N₁ ≤ N₂) :
    FormLE E (σL + N₁ • σPerp) (σL + N₂ • σPerp) := by
  refine formLE_iff.mpr ⟨hσL.add (hσPerp.isRealOneOne.smul N₁), ?_⟩
  have hsub : (σL + N₂ • σPerp) - (σL + N₁ • σPerp) = (N₂ - N₁) • σPerp := by
    rw [sub_smul]; abel
  rw [hsub]
  exact hσPerp.smul_of_nonneg (sub_nonneg.mpr hN)

private lemma inChartAt_continuousOn_J (η : SmoothTwoForm 𝓘(ℝ, E) M) (x : M) {r : ℝ}
    (hcb_sub : Metric.closedBall (extChartAt 𝓘(ℝ, E) x x) (r / 2) ⊆
      (extChartAt 𝓘(ℝ, E) x).target) :
    ContinuousOn (fun p : E × E ↦ RoughForm.inChartAt η.1 x p.1
        ![p.2, (Complex.I • ContinuousLinearMap.id ℝ E) p.2])
      (Metric.closedBall (extChartAt 𝓘(ℝ, E) x x) (r / 2) ×ˢ Metric.sphere (0 : E) 1) := by
  let L : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  intro p hp
  have hc1 : ContinuousWithinAt (fun q : E × E ↦ RoughForm.inChartAt η.1 x q.1)
      (Metric.closedBall (extChartAt 𝓘(ℝ, E) x x) (r / 2) ×ˢ Metric.sphere (0 : E) 1) p :=
    ((η.isSmoothForm.continuousOn_inChartAt x).continuousWithinAt (hcb_sub hp.1)).comp
      continuous_fst.continuousWithinAt fun q hq ↦ hcb_sub hq.1
  have hc2 : ContinuousWithinAt (fun q : E × E ↦ (![q.2, L q.2] : Fin 2 → E))
      (Metric.closedBall (extChartAt 𝓘(ℝ, E) x x) (r / 2) ×ˢ Metric.sphere (0 : E) 1) p := by
    rw [continuousWithinAt_pi]; intro i; fin_cases i
    · exact continuous_snd.continuousWithinAt
    · exact (L.continuous.comp continuous_snd).continuousWithinAt
  exact hc1.eval hc2

private lemma inChartAt_eval_J_eq (η : SmoothTwoForm 𝓘(ℝ, E) M) {x y : M}
    (hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source) (u : E) :
    RoughForm.inChartAt η.1 x (extChartAt 𝓘(ℝ, E) x y)
        ![u, (Complex.I • ContinuousLinearMap.id ℝ E) u] =
      η.eval₂ y ((tangentSpaceCastModel 𝓘(ℝ, E) y).symm (tangentCoordChange 𝓘(ℝ, E) x y y u))
        (SmoothAlmostComplexStructure.ofComplexManifold E M y
          ((tangentSpaceCastModel 𝓘(ℝ, E) y).symm (tangentCoordChange 𝓘(ℝ, E) x y y u))) := by
  have hy_chart : y ∈ (chartAt E x).source := by simpa only [extChartAt_source] using hy
  rw [RoughForm.inChartAt_chart_apply η.1 x hy, SmoothBundleForm.eval₂_apply]
  congr 1; ext i; fin_cases i
  · rfl
  · change tangentCoordChange 𝓘(ℝ, E) x y y (Complex.I • u) =
      SmoothAlmostComplexStructure.ofComplexManifold E M y (tangentCoordChange 𝓘(ℝ, E) x y y u)
    rw [tangentCoordChange_smul ℝ (𝕜' := ℂ) ⟨hy_chart, mem_chart_source E y⟩ Complex.I u,
      SmoothAlmostComplexStructure.ofComplexManifold_apply]

private lemma local_exists_pos_tames_add_smul [FiniteDimensional ℂ E]
    {Ξ : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)}
    {σL σPerp : SmoothTwoForm 𝓘(ℝ, E) M} (hσL : σL.IsPositiveOn E Ξ)
    (hσPerp : σPerp.IsSemipositive E) (hker : σPerp.IsKernelOn Ξ) (x : M) :
    ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ N_x : ℝ, 0 < N_x ∧
      ∀ y ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) y, v ≠ 0 →
        0 < σL.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v) +
          N_x * σPerp.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v) := by
  have : FiniteDimensional ℝ E := .trans ℝ ℂ E
  have : ProperSpace E := FiniteDimensional.proper ℝ E
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  let L : E →L[ℝ] E := Complex.I • ContinuousLinearMap.id ℝ E
  by_cases hE : Nontrivial E
  · set z₀ : E := extChartAt 𝓘(ℝ, E) x x
    obtain ⟨r, hr_pos, hball_sub⟩ :=
      Metric.isOpen_iff.mp (isOpen_extChartAt_target x) z₀ (mem_extChartAt_target x)
    have hcb_sub : Metric.closedBall z₀ (r / 2) ⊆ (extChartAt 𝓘(ℝ, E) x).target :=
      (Metric.closedBall_subset_ball (half_lt_self hr_pos)).trans hball_sub
    set K : Set (E × E) := Metric.closedBall z₀ (r / 2) ×ˢ Metric.sphere (0 : E) 1
    have hK : IsCompact K := (isCompact_closedBall z₀ (r / 2)).prod (isCompact_sphere (0 : E) 1)
    have hKne : K.Nonempty := (Metric.nonempty_closedBall.mpr (half_pos hr_pos).le).prod
      (NormedSpace.sphere_nonempty.mpr zero_le_one)
    have hK_perp_nonneg : ∀ p ∈ K, 0 ≤ RoughForm.inChartAt σPerp.1 x p.1 ![p.2, L p.2] := by
      intro p hp
      have hzt : p.1 ∈ (extChartAt 𝓘(ℝ, E) x).target := hcb_sub hp.1
      set y : M := (extChartAt 𝓘(ℝ, E) x).symm p.1
      have hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source := (extChartAt 𝓘(ℝ, E) x).map_target hzt
      rw [← (extChartAt 𝓘(ℝ, E) x).right_inv hzt, inChartAt_eval_J_eq σPerp hy p.2]
      exact hσPerp.eval₂_nonneg y _
    have hK_zero_imp : ∀ p ∈ K,
        RoughForm.inChartAt σPerp.1 x p.1 ![p.2, L p.2] = 0 →
          0 < RoughForm.inChartAt σL.1 x p.1 ![p.2, L p.2] := by
      intro p hp h0
      have hzt : p.1 ∈ (extChartAt 𝓘(ℝ, E) x).target := hcb_sub hp.1
      set y : M := (extChartAt 𝓘(ℝ, E) x).symm p.1
      have hy : y ∈ (extChartAt 𝓘(ℝ, E) x).source := (extChartAt 𝓘(ℝ, E) x).map_target hzt
      rw [← (extChartAt 𝓘(ℝ, E) x).right_inv hzt, inChartAt_eval_J_eq σPerp hy p.2] at h0
      rw [← (extChartAt 𝓘(ℝ, E) x).right_inv hzt, inChartAt_eval_J_eq σL hy p.2]
      have hu_ne : p.2 ≠ 0 := ne_zero_of_mem_unit_sphere ⟨p.2, hp.2⟩
      set vy : TangentSpace 𝓘(ℝ, E) y :=
        (tangentSpaceCastModel 𝓘(ℝ, E) y).symm (tangentCoordChange 𝓘(ℝ, E) x y y p.2)
      have hvy_ne : vy ≠ 0 := fun hvy0 ↦ hu_ne <| by
        have h0' : tangentCoordChange 𝓘(ℝ, E) x y y p.2 = 0 := by
          simpa [vy] using congrArg (tangentSpaceCastModel 𝓘(ℝ, E) y) hvy0
        have hinv : tangentCoordChange 𝓘(ℝ, E) y x y
            (tangentCoordChange 𝓘(ℝ, E) x y y p.2) = p.2 := by
          rw [tangentCoordChange_comp ⟨⟨hy, mem_extChartAt_source y⟩, hy⟩,
            tangentCoordChange_self hy]
        rw [← hinv, h0', map_zero]
      have hmem : vy ∈ Ξ y :=
        ((hσPerp.isKernelOn_iff_forall_eval₂_J_eq_zero Ξ).mp hker y vy).mp h0
      exact hσL.2 y vy hmem hvy_ne
    set F : Set (E × E) := K ∩ {p | RoughForm.inChartAt σL.1 x p.1 ![p.2, L p.2] ≤ 0}
    have hF_compact : IsCompact F := by
      have hF_closed :
          IsClosed {p : K | RoughForm.inChartAt σL.1 x p.1.1 ![p.1.2, L p.1.2] ≤ 0} :=
        isClosed_le (continuousOn_iff_continuous_domRestrict.mp
          (inChartAt_continuousOn_J σL x hcb_sub)) continuous_const
      have hK_comp : CompactSpace K := isCompact_iff_compactSpace.mp hK
      have h1 := hF_closed.isCompact.image continuous_subtype_val
      have himg : Subtype.val '' {p : K |
          RoughForm.inChartAt σL.1 x p.1.1 ![p.1.2, L p.1.2] ≤ 0} = F := by
        ext p; simp [F, and_comm]
      rwa [himg] at h1
    have hNx : ∃ N_x : ℝ, 0 < N_x ∧ ∀ p ∈ K,
        0 < RoughForm.inChartAt σL.1 x p.1 ![p.2, L p.2] +
          N_x * RoughForm.inChartAt σPerp.1 x p.1 ![p.2, L p.2] := by
      by_cases hF : F.Nonempty
      · have hF_pos : ∀ p ∈ F, 0 < RoughForm.inChartAt σPerp.1 x p.1 ![p.2, L p.2] := fun p hp ↦ by
          have hp_le : RoughForm.inChartAt σL.1 x p.1 ![p.2, L p.2] ≤ 0 := hp.2
          rcases lt_or_eq_of_le (hK_perp_nonneg p hp.1) with hlt | heq
          · exact hlt
          · linarith [hK_zero_imp p hp.1 heq.symm]
        obtain ⟨p_g, hp_g, hg_min⟩ := hF_compact.exists_isMinOn hF
          ((inChartAt_continuousOn_J σPerp x hcb_sub).mono Set.inter_subset_left)
        obtain ⟨p_l, hp_l, hl_min⟩ := hF_compact.exists_isMinOn hF
          ((inChartAt_continuousOn_J σL x hcb_sub).mono Set.inter_subset_left)
        set c₀ := RoughForm.inChartAt σPerp.1 x p_g.1 ![p_g.2, L p_g.2]
        set m₀ := RoughForm.inChartAt σL.1 x p_l.1 ![p_l.2, L p_l.2]
        have hc₀ : 0 < c₀ := hF_pos p_g hp_g
        set N_x := max 1 ((1 - m₀) / c₀)
        have hNx_pos : 0 < N_x := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
        refine ⟨N_x, hNx_pos, fun p hp ↦ ?_⟩
        by_cases hpF : p ∈ F
        · have hm : m₀ ≤ RoughForm.inChartAt σL.1 x p.1 ![p.2, L p.2] := hl_min hpF
          have hc : c₀ ≤ RoughForm.inChartAt σPerp.1 x p.1 ![p.2, L p.2] := hg_min hpF
          have h1 : 1 - m₀ ≤ N_x * c₀ := (div_le_iff₀ hc₀).mp (le_max_right _ _)
          have h2 : N_x * c₀ ≤ N_x * RoughForm.inChartAt σPerp.1 x p.1 ![p.2, L p.2] :=
            mul_le_mul_of_nonneg_left hc hNx_pos.le
          linarith
        · have hq_pos : 0 < RoughForm.inChartAt σL.1 x p.1 ![p.2, L p.2] := by
            by_contra hle; exact hpF ⟨hp, not_lt.mp hle⟩
          exact add_pos_of_pos_of_nonneg hq_pos (mul_nonneg hNx_pos.le (hK_perp_nonneg p hp))
      · rw [Set.not_nonempty_iff_eq_empty] at hF
        refine ⟨1, zero_lt_one, fun p hp ↦ ?_⟩
        have hq_pos : 0 < RoughForm.inChartAt σL.1 x p.1 ![p.2, L p.2] := by
          by_contra hle
          have hpF : p ∈ F := ⟨hp, not_lt.mp hle⟩
          rw [hF] at hpF; exact hpF
        exact add_pos_of_pos_of_nonneg hq_pos (mul_nonneg zero_le_one (hK_perp_nonneg p hp))
    obtain ⟨N_x, hNx_pos, hNx_bound⟩ := hNx
    refine ⟨(extChartAt 𝓘(ℝ, E) x).source ∩ (extChartAt 𝓘(ℝ, E) x) ⁻¹' Metric.ball z₀ (r / 2),
      (continuousOn_extChartAt x).isOpen_inter_preimage (isOpen_extChartAt_source x)
        Metric.isOpen_ball,
      ⟨mem_extChartAt_source x, Metric.mem_ball_self (half_pos hr_pos)⟩, N_x, hNx_pos,
      fun y hy v hv ↦ ?_⟩
    set z : E := extChartAt 𝓘(ℝ, E) x y
    set w : E := tangentCoordChange 𝓘(ℝ, E) y x y (tangentSpaceCastModel 𝓘(ℝ, E) y v)
    have hsymm_w :
        (tangentSpaceCastModel 𝓘(ℝ, E) y).symm (tangentCoordChange 𝓘(ℝ, E) x y y w) = v :=
      (tangentSpaceCastModel 𝓘(ℝ, E) y).injective <| by
        rw [ContinuousLinearEquiv.apply_symm_apply]; dsimp only [w]
        rw [tangentCoordChange_comp ⟨⟨mem_extChartAt_source y, hy.1⟩, mem_extChartAt_source y⟩,
          tangentCoordChange_self (mem_extChartAt_source y)]
    have hw_ne : w ≠ 0 := fun hw0 ↦ hv <| by rw [← hsymm_w, hw0, map_zero, map_zero]
    have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw_ne
    set u : E := ‖w‖⁻¹ • w
    have hpK : (z, u) ∈ K := ⟨Metric.ball_subset_closedBall hy.2, by simp [u, norm_smul, hnw]⟩
    have hscale (η : SmoothTwoForm 𝓘(ℝ, E) M) :
        η.eval₂ y v (J y v) = ‖w‖ ^ 2 * RoughForm.inChartAt η.1 x z ![u, L u] := by
      have hw_eq : w = ‖w‖ • u := by rw [smul_smul, mul_inv_cancel₀ hnw, one_smul]
      have hvec : ![w, L w] = fun i ↦ ‖w‖ • ![u, L u] i := by
        ext i; fin_cases i
        · exact hw_eq
        · change L w = ‖w‖ • L u; rw [← map_smul, ← hw_eq]
      have h1 := inChartAt_eval_J_eq η hy.1 w; rw [hsymm_w] at h1
      rw [← h1, hvec, (RoughForm.inChartAt η.1 x z).map_smul_univ, smul_eq_mul, Fin.prod_const]
    rw [hscale σL, hscale σPerp]
    have hpos_sum := hNx_bound (z, u) hpK
    have hnw_sq : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    nlinarith
  · rw [not_nontrivial_iff_subsingleton] at hE
    refine ⟨Set.univ, isOpen_univ, mem_univ x, 1, zero_lt_one, fun y _ v hv ↦ ?_⟩
    exact absurd ((tangentSpaceCastModel 𝓘(ℝ, E) y).injective (Subsingleton.elim _ _)) hv

/-- **Perturbed Hermitian metrics on compact polarized distribution manifolds.** Let `M` be a
compact complex manifold modelled on finite-dimensional `E`, `Ξ` a tangent distribution,
`σL` a smooth real `(1, 1)`-form positive definite on `Ξ`, and `σPerp` a smooth semipositive
`(1, 1)`-form whose kernel at each `x : M` equals `Ξ x`. Then there exists `N₀ > 0` such that for
all `N ≥ N₀`, `σL + N • σPerp` is a Hermitian form (`IsHermitian E`) that agrees with `σL`
whenever one argument lies in `Ξ x`. -/
theorem IsPositiveOn.exists_pos_isHermitian_add_smul [CompactSpace M] [FiniteDimensional ℂ E]
    {Ξ : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)}
    {σL σPerp : SmoothTwoForm 𝓘(ℝ, E) M} (hσL : σL.IsPositiveOn E Ξ)
    (hσPerp : σPerp.IsSemipositive E) (hker : σPerp.IsKernelOn Ξ) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ N : ℝ, N₀ ≤ N →
      (σL + N • σPerp).IsHermitian E ∧
        ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x), u ∈ Ξ x →
          (σL + N • σPerp).eval₂ x u w = σL.eval₂ x u w := by
  let J := SmoothAlmostComplexStructure.ofComplexManifold E M
  have hlocal : ∀ x : M, ∃ U : Set M, IsOpen U ∧ x ∈ U ∧ ∃ N_x : ℝ, 0 < N_x ∧
      ∀ y ∈ U, ∀ v : TangentSpace 𝓘(ℝ, E) y, v ≠ 0 →
        0 < σL.eval₂ y v (J y v) + N_x * σPerp.eval₂ y v (J y v) :=
    local_exists_pos_tames_add_smul hσL hσPerp hker
  choose U hU_open hxU N_loc hN_pos hN_bound using hlocal
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hU_open fun x _ ↦
    mem_iUnion.mpr ⟨x, hxU x⟩
  let N₀ : ℝ := 1 + ∑ x ∈ s, N_loc x
  have hN₀_pos : 0 < N₀ :=
    add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun x _ ↦ (hN_pos x).le)
  have hN₀_herm : (σL + N₀ • σPerp).IsHermitian E := by
    refine isHermitian_iff.mpr ⟨isRealOneOne_iff.mp (hσL.1.add (hσPerp.isRealOneOne.smul N₀)),
      tames_iff.mpr fun y v hv ↦ ?_⟩
    rw [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, smul_eq_mul]
    obtain ⟨x, hxs, hyU⟩ := mem_iUnion₂.mp (hs (mem_univ y))
    have hNx_le : N_loc x ≤ N₀ := by
      linarith [Finset.single_le_sum (fun z _ ↦ (hN_pos z).le) hxs]
    have h1 := hN_bound x y hyU v hv
    have h2 : N_loc x * σPerp.eval₂ y v (J y v) ≤ N₀ * σPerp.eval₂ y v (J y v) :=
      mul_le_mul_of_nonneg_right hNx_le (hσPerp.eval₂_nonneg y v)
    linarith
  refine ⟨N₀, hN₀_pos, fun N hN ↦ ⟨?_, fun x u w hu ↦ ?_⟩⟩
  · have heq : σL + N • σPerp = (σL + N₀ • σPerp) + (N - N₀) • σPerp := by
      rw [sub_smul]; abel
    rw [heq]
    exact hN₀_herm.add_semipositive (hσPerp.smul_of_nonneg (sub_nonneg.mpr hN))
  · have hker_u : u ∈ LinearMap.ker (σPerp.bilinFormAt x) := by
      rw [hker x]; exact hu
    have hperp0 : σPerp.eval₂ x u w = 0 := by
      simpa [SmoothForm.bilinFormAt_apply] using LinearMap.congr_fun hker_u w
    rw [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, smul_eq_mul, hperp0, mul_zero, add_zero]

/-- **Perturbed Hermitian Riemannian metrics on compact polarized distribution manifolds.**
Under the hypotheses of `IsPositiveOn.exists_pos_isHermitian_add_smul`, there exists `N₀ > 0`
such that for all `N ≥ N₀`, `(σL + N • σPerp)` induces a smooth Hermitian Riemannian metric `gN`
satisfying `gN.inner x u w = σL.eval₂ x u (J_M w)` whenever `u ∈ Ξ x` (and in particular on
`Ξ x × Ξ x`). -/
theorem IsPositiveOn.exists_pos_metric_add_smul [CompactSpace M] [FiniteDimensional ℂ E]
    {Ξ : (x : M) → Submodule ℝ (TangentSpace 𝓘(ℝ, E) x)}
    {σL σPerp : SmoothTwoForm 𝓘(ℝ, E) M} (hσL : σL.IsPositiveOn E Ξ)
    (hσPerp : σPerp.IsSemipositive E) (hker : σPerp.IsKernelOn Ξ) :
    ∃ N₀ : ℝ, 0 < N₀ ∧ ∀ (N : ℝ) (_ : N₀ ≤ N),
      ∃ hHerm : (σL + N • σPerp).IsHermitian E,
        ∀ (x : M) (u w : TangentSpace 𝓘(ℝ, E) x), u ∈ Ξ x →
          hHerm.toContMDiffRiemannianMetric.inner x u w =
            σL.eval₂ x u (SmoothAlmostComplexStructure.ofComplexManifold E M x w) := by
  obtain ⟨N₀, hN₀, hmain⟩ := hσL.exists_pos_isHermitian_add_smul hσPerp hker
  refine ⟨N₀, hN₀, fun N hN ↦ ?_⟩
  obtain ⟨hHerm, hagree⟩ := hmain N hN
  refine ⟨hHerm, fun x u w hu ↦ ?_⟩
  rw [hHerm.toContMDiffRiemannianMetric_inner, hagree x u _ hu]

end ManifoldDistribution

end SmoothTwoForm

end TauCeti

namespace MeasureTheory

/-- **$N$-rigidity volume criterion (Bochner integral).** If `e ≥ 0` `μ`-a.e. and
`∫ x, f x + N * e x ∂μ ≤ C` holds uniformly for all `N ≥ N₀`, then `e = 0` `μ`-a.e. (and hence
`∫ x, f x + N * e x ∂μ = ∫ x, f x ∂μ` for all `N`). -/
theorem ae_eq_zero_of_forall_integral_add_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f e : α → ℝ} (hf : Integrable f μ) (he : Integrable e μ) (he_nn : 0 ≤ᵐ[μ] e)
    (N₀ C : ℝ) (hbound : ∀ N : ℝ, N₀ ≤ N → ∫ x, (f x + N * e x) ∂μ ≤ C) :
    e =ᵐ[μ] 0 := by
  have hint_e_nn : 0 ≤ ∫ x, e x ∂μ := integral_nonneg_of_ae he_nn
  have hint_e_zero : ∫ x, e x ∂μ = 0 := by
    by_contra hne
    have hpos : 0 < ∫ x, e x ∂μ := lt_of_le_of_ne hint_e_nn (Ne.symm hne)
    set N := max N₀ ((C - ∫ x, f x ∂μ + 1) / ∫ x, e x ∂μ)
    have h1 := hbound N (le_max_left _ _)
    have hsplit : ∫ x, (f x + N * e x) ∂μ = (∫ x, f x ∂μ) + N * ∫ x, e x ∂μ := by
      rw [integral_add hf (he.const_mul N), integral_const_mul]
    have h2 : C - ∫ x, f x ∂μ + 1 ≤ N * ∫ x, e x ∂μ :=
      (div_le_iff₀ hpos).mp (le_max_right _ _)
    linarith
  exact (integral_eq_zero_iff_of_nonneg_ae he_nn he).mp hint_e_zero

/-- **$N$-rigidity equality criterion (Bochner integral).** If `e ≥ 0` `μ`-a.e. and
`∫ x, f x + N * e x ∂μ = ∫ x, f x ∂μ` for a single `N ≠ 0`, then `e = 0` `μ`-a.e. -/
theorem ae_eq_zero_of_integral_add_mul_eq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f e : α → ℝ} (hf : Integrable f μ) (he : Integrable e μ) (he_nn : 0 ≤ᵐ[μ] e)
    {N : ℝ} (hN : N ≠ 0) (heq : ∫ x, (f x + N * e x) ∂μ = ∫ x, f x ∂μ) :
    e =ᵐ[μ] 0 := by
  rw [integral_add hf (he.const_mul N), integral_const_mul] at heq
  have hmul : N * ∫ x, e x ∂μ = 0 := by linarith
  have hint0 : ∫ x, e x ∂μ = 0 := (mul_eq_zero.mp hmul).resolve_left hN
  exact (integral_eq_zero_iff_of_nonneg_ae he_nn he).mp hint0

/-- **$N$-rigidity volume criterion (`lintegral` in `ℝ≥0∞`).** If `e` is `AEMeasurable` and
`∫⁻ x, f x + ENNReal.ofReal N * e x ∂μ ≤ C` holds for all `N ≥ N₀` with `C ≠ ⊤`, then `e = 0`
`μ`-a.e. -/
theorem ae_eq_zero_of_forall_lintegral_add_mul_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f e : α → ENNReal} (he : AEMeasurable e μ) {N₀ : ℝ} {C : ENNReal} (hC : C ≠ ⊤)
    (hbound : ∀ N : ℝ, N₀ ≤ N → ∫⁻ x, (f x + ENNReal.ofReal N * e x) ∂μ ≤ C) :
    e =ᵐ[μ] 0 := by
  have hint_le (N : ℝ) (hN : N₀ ≤ N) : ENNReal.ofReal N * ∫⁻ x, e x ∂μ ≤ C := by
    calc ENNReal.ofReal N * ∫⁻ x, e x ∂μ
        = ∫⁻ x, ENNReal.ofReal N * e x ∂μ := (lintegral_const_mul'' _ he).symm
      _ ≤ ∫⁻ x, (f x + ENNReal.ofReal N * e x) ∂μ := lintegral_mono fun _ ↦ le_add_self
      _ ≤ C := hbound N hN
  have hint0 : ∫⁻ x, e x ∂μ = 0 := by
    by_contra hne
    by_cases htop : ∫⁻ x, e x ∂μ = ⊤
    · have h1 := hint_le (max N₀ 1) (le_max_left _ _)
      have hN1 : ENNReal.ofReal (max N₀ 1) ≠ 0 :=
        ENNReal.ofReal_ne_zero_iff.mpr (lt_of_lt_of_le zero_lt_one (le_max_right _ _))
      rw [htop, ENNReal.mul_top hN1, top_le_iff] at h1
      exact hC h1
    · set r : ℝ := (∫⁻ x, e x ∂μ).toReal
      have hr_pos : 0 < r := ENNReal.toReal_pos hne htop
      set N : ℝ := max N₀ ((C.toReal + 1) / r)
      have hN_ge : (C.toReal + 1) / r ≤ N := le_max_right _ _
      have hmul_gt : C.toReal < N * r := by
        have h1 : C.toReal + 1 ≤ N * r := (div_le_iff₀ hr_pos).mp hN_ge
        linarith
      have h1 := hint_le N (le_max_left _ _)
      have hN_nonneg : 0 ≤ N := by
        have hC_nn : 0 ≤ C.toReal := ENNReal.toReal_nonneg
        exact le_trans (div_nonneg (by linarith) hr_pos.le) hN_ge
      have htoReal := ENNReal.toReal_mono hC h1
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hN_nonneg] at htoReal
      linarith
  exact (lintegral_eq_zero_iff' he).mp hint0

/-- On any topological space with a measure `μ` of full support (`IsOpenPosMeasure`), an `e` that
vanishes `μ`-a.e. vanishes identically on every open subset on which `e` is continuous. -/
theorem eqOn_zero_of_ae_eq_zero_of_continuousOn {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]
    {μ : Measure Z} [μ.IsOpenPosMeasure] {e : Z → ℝ} {U : Set Z} (hU : IsOpen U)
    (he_cont : ContinuousOn e U) (he_ae : e =ᵐ[μ] 0) :
    Set.EqOn e 0 U := by
  intro z hzU
  by_contra hne
  set V : Set Z := U ∩ e ⁻¹' {y | y ≠ 0}
  have hV_open : IsOpen V := he_cont.isOpen_inter_preimage hU isOpen_ne
  have hzV : z ∈ V := ⟨hzU, hne⟩
  have hV_pos : 0 < μ V := hV_open.measure_pos μ ⟨z, hzV⟩
  have hsub : V ⊆ {x | e x ≠ 0} := fun x hx ↦ hx.2
  have hzero : μ {x | e x ≠ 0} = 0 := ae_iff.mp he_ae
  have hV_zero : μ V = 0 := measure_mono_null hsub hzero
  exact hV_pos.ne' hV_zero

end MeasureTheory

namespace TauCeti

/-- **$N$-rigidity criterion for finite cycle-component sums.** If `s` is a finite index set with
nonnegative multiplicities `n i ≥ 0` and nonnegative transverse excesses `e i ≥ 0`, and
`∑ i ∈ s, n i * (f i + N * e i) ≤ C` for all `N ≥ N₀`, then `e i = 0` for every component
`i ∈ s` with `n i ≠ 0`. -/
theorem eq_zero_of_forall_sum_mul_add_le {ι : Type*} (s : Finset ι) (n f e : ι → ℝ)
    (hn : ∀ i ∈ s, 0 ≤ n i) (he : ∀ i ∈ s, 0 ≤ e i) (N₀ C : ℝ)
    (hbound : ∀ N : ℝ, N₀ ≤ N → ∑ i ∈ s, n i * (f i + N * e i) ≤ C) :
    ∀ i ∈ s, n i ≠ 0 → e i = 0 := by
  have hsum_nn : 0 ≤ ∑ i ∈ s, n i * e i :=
    Finset.sum_nonneg fun i hi ↦ mul_nonneg (hn i hi) (he i hi)
  have hsum_zero : ∑ i ∈ s, n i * e i = 0 := by
    by_contra hne
    have hpos : 0 < ∑ i ∈ s, n i * e i := lt_of_le_of_ne hsum_nn (Ne.symm hne)
    set F0 : ℝ := ∑ i ∈ s, n i * f i
    set N : ℝ := max N₀ ((C - F0 + 1) / ∑ i ∈ s, n i * e i)
    have h1 := hbound N (le_max_left _ _)
    have hexp : ∑ i ∈ s, n i * (f i + N * e i) = F0 + N * ∑ i ∈ s, n i * e i := by
      simp only [F0, mul_add, Finset.sum_add_distrib]
      rw [Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_; ring
    have h2 : C - F0 + 1 ≤ N * ∑ i ∈ s, n i * e i := (div_le_iff₀ hpos).mp (le_max_right _ _)
    linarith
  have hterm : ∀ i ∈ s, n i * e i = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun i hi ↦ mul_nonneg (hn i hi) (he i hi)).mp hsum_zero
  intro i hi hni
  exact (mul_eq_zero.mp (hterm i hi)).resolve_left hni

section Witnesses

/-- Horizontal complex distribution `Ξ_p = ℂ × {0}` inside `TangentSpace 𝓘(ℝ, ℂ × ℂ) p` on
`ℂ × ℂ`. -/
def complexTwoSpaceDist (p : ℂ × ℂ) : Submodule ℝ (TangentSpace 𝓘(ℝ, ℂ × ℂ) p) where
  carrier := {v | (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v).2 = 0}
  add_mem' {a b} ha hb := by
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) p (a + b)).2 = 0
    rw [map_add, Prod.snd_add, ha, hb, add_zero]
  zero_mem' := by simp
  smul_mem' c x hx := by
    change (NormedSpace.fromTangentSpace (𝕜 := ℝ) p (c • x)).2 = 0
    have heq : (NormedSpace.fromTangentSpace (𝕜 := ℝ) p (c • x)) =
        c • NormedSpace.fromTangentSpace (𝕜 := ℝ) p x := rfl
    rw [heq, Prod.smul_snd, hx, smul_zero]

@[simp, grind =]
theorem mem_complexTwoSpaceDist_iff (p : ℂ × ℂ) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
    v ∈ complexTwoSpaceDist p ↔ (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v).2 = 0 :=
  Iff.rfl

private def complexCrossBilin : (ℂ × ℂ) →L[ℝ] (ℂ × ℂ) →L[ℝ] ℝ :=
  let re1 : (ℂ × ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let im1 : (ℂ × ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)
  let re2 : (ℂ × ℂ) →L[ℝ] ℝ := Complex.reCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  let im2 : (ℂ × ℂ) →L[ℝ] ℝ := Complex.imCLM.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)
  (im1.smulRight re2 - re1.smulRight im2) + (im2.smulRight re1 - re2.smulRight im1)

private lemma complexCrossBilin_apply (u w : ℂ × ℂ) :
    complexCrossBilin u w =
      u.1.im * w.2.re - u.1.re * w.2.im + (u.2.im * w.1.re - u.2.re * w.1.im) := by
  dsimp only [complexCrossBilin]
  rw [add_apply, add_apply, sub_apply, sub_apply, sub_apply, sub_apply]
  simp only [ContinuousLinearMap.smulRight_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    Complex.reCLM_apply, Complex.imCLM_apply, smul_eq_mul]

private lemma complexCrossBilin_self (v : ℂ × ℂ) : complexCrossBilin v v = 0 := by
  rw [complexCrossBilin_apply]; ring

/-- Cross-term real `(1, 1)`-form `dy₁ ∧ dx₂ + dy₂ ∧ dx₁` on `ℂ × ℂ`, evaluating on `(v, J v)`
to `-2 Re(v₁ \bar{v}₂)`. -/
def complexTwoSpaceCrossForm : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothTwoForm.const complexCrossBilin

@[grind =]
theorem complexTwoSpaceCrossForm_eval₂ (p : ℂ × ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
    complexTwoSpaceCrossForm.eval₂ p v w =
      (NormedSpace.fromTangentSpace p v).1.im * (NormedSpace.fromTangentSpace p w).2.re -
        (NormedSpace.fromTangentSpace p v).1.re * (NormedSpace.fromTangentSpace p w).2.im +
      ((NormedSpace.fromTangentSpace p v).2.im * (NormedSpace.fromTangentSpace p w).1.re -
        (NormedSpace.fromTangentSpace p v).2.re * (NormedSpace.fromTangentSpace p w).1.im) := by
  rw [complexTwoSpaceCrossForm, SmoothTwoForm.const_apply complexCrossBilin complexCrossBilin_self,
    complexCrossBilin_apply]

/-- Polarizing smooth real `(1, 1)`-form `σL = dx₁ ∧ dy₁ + dy₁ ∧ dx₂ + dy₂ ∧ dx₁` on `ℂ × ℂ`,
which is positive definite on `Ξ = ℂ × {0}` yet indefinite globally. -/
def complexTwoSpaceDistFormL : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff complexPlaneKahlerForm +
    complexTwoSpaceCrossForm

/-- Transverse semipositive `(1, 1)`-form `σPerp = dx₂ ∧ dy₂` on `ℂ × ℂ`, whose kernel is
precisely `Ξ = ℂ × {0}`. -/
def complexTwoSpaceDistFormPerp : SmoothTwoForm 𝓘(ℝ, ℂ × ℂ) (ℂ × ℂ) :=
  SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff complexPlaneKahlerForm

private lemma eval₂_fst_kahler (p : ℂ × ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
    (SmoothForm.mpullback Prod.fst contDiff_fst.contMDiff complexPlaneKahlerForm).eval₂ p v w =
      (NormedSpace.fromTangentSpace p v).1.re * (NormedSpace.fromTangentSpace p w).1.im -
        (NormedSpace.fromTangentSpace p v).1.im * (NormedSpace.fromTangentSpace p w).1.re := by
  rw [SmoothForm.eval₂_mpullback, complexPlaneKahlerForm_eval₂]
  have hmf (u : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
      NormedSpace.fromTangentSpace p.1 (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.fst p u) =
        (NormedSpace.fromTangentSpace p u).1 := by
    rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
      mfderiv_eq_fderiv, hasFDerivAt_fst.fderiv]; rfl
  rw [hmf, hmf]

private lemma eval₂_snd_kahler (p : ℂ × ℂ) (v w : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
    (SmoothForm.mpullback Prod.snd contDiff_snd.contMDiff complexPlaneKahlerForm).eval₂ p v w =
      (NormedSpace.fromTangentSpace p v).2.re * (NormedSpace.fromTangentSpace p w).2.im -
        (NormedSpace.fromTangentSpace p v).2.im * (NormedSpace.fromTangentSpace p w).2.re := by
  rw [SmoothForm.eval₂_mpullback, complexPlaneKahlerForm_eval₂]
  have hmf (u : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
      NormedSpace.fromTangentSpace p.2 (mfderiv 𝓘(ℝ, ℂ × ℂ) 𝓘(ℝ, ℂ) Prod.snd p u) =
        (NormedSpace.fromTangentSpace p u).2 := by
    rw [NormedSpace.fromTangentSpace_apply, NormedSpace.fromTangentSpace_apply,
      mfderiv_eq_fderiv, hasFDerivAt_snd.fderiv]; rfl
  rw [hmf, hmf]

private lemma fromTangentSpace_J_complexTwoSpace (p : ℂ × ℂ) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
    NormedSpace.fromTangentSpace p
        (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) p v) =
      Complex.I • NormedSpace.fromTangentSpace p v :=
  (NormedSpace.fromTangentSpace_apply p _).trans
    ((SmoothAlmostComplexStructure.ofComplexManifold_apply (E := ℂ × ℂ) (M := ℂ × ℂ) p v).trans
      (congrArg (Complex.I • ·) (NormedSpace.fromTangentSpace_apply p v).symm))

private lemma complexTwoSpaceCrossForm_isRealOneOne :
    complexTwoSpaceCrossForm.IsRealOneOne (ℂ × ℂ) := by
  rw [SmoothTwoForm.isRealOneOne_iff, SmoothTwoForm.invariant_iff]
  intro p v w
  rw [complexTwoSpaceCrossForm_eval₂, complexTwoSpaceCrossForm_eval₂,
    fromTangentSpace_J_complexTwoSpace, fromTangentSpace_J_complexTwoSpace]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  ring

private lemma complexTwoSpaceDistFormL_eval₂_J (p : ℂ × ℂ) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
    complexTwoSpaceDistFormL.eval₂ p v
        (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) p v) =
      ((NormedSpace.fromTangentSpace p v).1.re ^ 2 +
          (NormedSpace.fromTangentSpace p v).1.im ^ 2) -
        2 * ((NormedSpace.fromTangentSpace p v).1.re * (NormedSpace.fromTangentSpace p v).2.re +
          (NormedSpace.fromTangentSpace p v).1.im * (NormedSpace.fromTangentSpace p v).2.im) := by
  rw [complexTwoSpaceDistFormL, SmoothBundleForm.eval₂_add, eval₂_fst_kahler,
    complexTwoSpaceCrossForm_eval₂, fromTangentSpace_J_complexTwoSpace]
  simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  ring

private lemma complexTwoSpaceDistFormPerp_eval₂_J (p : ℂ × ℂ) (v : TangentSpace 𝓘(ℝ, ℂ × ℂ) p) :
    complexTwoSpaceDistFormPerp.eval₂ p v
        (SmoothAlmostComplexStructure.ofComplexManifold (ℂ × ℂ) (ℂ × ℂ) p v) =
      (NormedSpace.fromTangentSpace p v).2.re ^ 2 +
        (NormedSpace.fromTangentSpace p v).2.im ^ 2 := by
  rw [complexTwoSpaceDistFormPerp, eval₂_snd_kahler, fromTangentSpace_J_complexTwoSpace]
  simp only [Prod.smul_snd, smul_eq_mul, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, zero_add]
  ring

/-- `complexTwoSpaceDistFormL` is positive on `complexTwoSpaceDist`. -/
theorem isPositiveOn_complexTwoSpaceDistFormL :
    complexTwoSpaceDistFormL.IsPositiveOn (ℂ × ℂ) complexTwoSpaceDist := by
  refine SmoothTwoForm.isPositiveOn_iff.mpr ⟨?_, fun p v hv hne ↦ ?_⟩
  · exact (SmoothTwoForm.IsRealOneOne.mpullback_of_holomorphic
      (contDiff_fst (𝕜 := ℂ)).contMDiff isHermitian_complexPlaneKahlerForm.isRealOneOne).add
      complexTwoSpaceCrossForm_isRealOneOne
  · rw [complexTwoSpaceDistFormL_eval₂_J]
    have hv2 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v).2 = 0 :=
      (mem_complexTwoSpaceDist_iff p v).mp hv
    have hv1 : (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v).1 ≠ 0 := by
      intro h0
      exact hne ((NormedSpace.fromTangentSpace (𝕜 := ℝ) p).injective
        ((Prod.ext h0 hv2).trans (map_zero _).symm))
    have hns : 0 < Complex.normSq (NormedSpace.fromTangentSpace (𝕜 := ℝ) p v).1 :=
      Complex.normSq_pos.mpr hv1
    rw [Complex.normSq_apply] at hns
    rw [hv2, Complex.zero_re, Complex.zero_im]
    nlinarith

/-- `complexTwoSpaceDistFormPerp` is a semipositive `(1, 1)`-form on `ℂ × ℂ`. -/
theorem isSemipositive_complexTwoSpaceDistFormPerp :
    complexTwoSpaceDistFormPerp.IsSemipositive (ℂ × ℂ) :=
  SmoothTwoForm.IsSemipositive.mpullback_of_holomorphic
    (contDiff_snd (𝕜 := ℂ)).contMDiff isHermitian_complexPlaneKahlerForm.isSemipositive

/-- The kernel of `complexTwoSpaceDistFormPerp` at every point of `ℂ × ℂ` is
`complexTwoSpaceDist`. -/
theorem isKernelOn_complexTwoSpaceDistFormPerp :
    complexTwoSpaceDistFormPerp.IsKernelOn complexTwoSpaceDist := by
  rw [isSemipositive_complexTwoSpaceDistFormPerp.isKernelOn_iff_forall_eval₂_J_eq_zero]
  intro p v
  rw [complexTwoSpaceDistFormPerp_eval₂_J, mem_complexTwoSpaceDist_iff]
  constructor
  · intro h0
    have hre : (NormedSpace.fromTangentSpace p v).2.re = 0 := by
      nlinarith [sq_nonneg (NormedSpace.fromTangentSpace p v).2.im]
    have him : (NormedSpace.fromTangentSpace p v).2.im = 0 := by
      nlinarith [sq_nonneg (NormedSpace.fromTangentSpace p v).2.re]
    exact Complex.ext hre him
  · intro h0; simp [h0]

/-- Negative witness (`N = 0`): `complexTwoSpaceDistFormL` is a real `(1, 1)`-form positive on
`Ξ`, yet is neither semipositive nor Hermitian globally on `ℂ × ℂ`. -/
theorem not_isSemipositive_complexTwoSpaceDistFormL :
    complexTwoSpaceDistFormL.IsRealOneOne (ℂ × ℂ) ∧
      ¬ complexTwoSpaceDistFormL.IsSemipositive (ℂ × ℂ) ∧
      ¬ complexTwoSpaceDistFormL.IsHermitian (ℂ × ℂ) := by
  refine ⟨isPositiveOn_complexTwoSpaceDistFormL.1, fun h ↦ ?_, fun h ↦ ?_⟩
  · let v₀ : TangentSpace 𝓘(ℝ, ℂ × ℂ) (0 : ℂ × ℂ) :=
      (NormedSpace.fromTangentSpace (0 : ℂ × ℂ)).symm (1, 1)
    have hge := h.eval₂_nonneg (0 : ℂ × ℂ) v₀
    rw [complexTwoSpaceDistFormL_eval₂_J] at hge
    have hv₀ : NormedSpace.fromTangentSpace (0 : ℂ × ℂ) v₀ = (1, 1) :=
      (NormedSpace.fromTangentSpace (0 : ℂ × ℂ)).apply_symm_apply (1, 1)
    rw [hv₀] at hge
    simp at hge
  · let v₀ : TangentSpace 𝓘(ℝ, ℂ × ℂ) (0 : ℂ × ℂ) :=
      (NormedSpace.fromTangentSpace (0 : ℂ × ℂ)).symm (1, 1)
    have hge := h.isSemipositive.eval₂_nonneg (0 : ℂ × ℂ) v₀
    rw [complexTwoSpaceDistFormL_eval₂_J] at hge
    have hv₀ : NormedSpace.fromTangentSpace (0 : ℂ × ℂ) v₀ = (1, 1) :=
      (NormedSpace.fromTangentSpace (0 : ℂ × ℂ)).apply_symm_apply (1, 1)
    rw [hv₀] at hge
    simp at hge

/-- Boundary witness (`N = 1`): `σL + 1 • σPerp` is semipositive on `ℂ × ℂ` yet fails to be
Hermitian (degenerate along `(1, 1)`). -/
theorem isSemipositive_and_not_isHermitian_one_complexTwoSpace :
    (complexTwoSpaceDistFormL + (1 : ℝ) • complexTwoSpaceDistFormPerp).IsSemipositive (ℂ × ℂ) ∧
      ¬ (complexTwoSpaceDistFormL + (1 : ℝ) • complexTwoSpaceDistFormPerp).IsHermitian (ℂ × ℂ) := by
  refine ⟨SmoothTwoForm.isSemipositive_iff.mpr ⟨SmoothTwoForm.isRealOneOne_iff.mp
      (isPositiveOn_complexTwoSpaceDistFormL.1.add
        (isSemipositive_complexTwoSpaceDistFormPerp.isRealOneOne.smul 1)),
      fun p v ↦ ?_⟩, fun h ↦ ?_⟩
  · rw [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, smul_eq_mul, one_mul,
      complexTwoSpaceDistFormL_eval₂_J, complexTwoSpaceDistFormPerp_eval₂_J]
    nlinarith [sq_nonneg ((NormedSpace.fromTangentSpace p v).1.re -
        (NormedSpace.fromTangentSpace p v).2.re),
      sq_nonneg ((NormedSpace.fromTangentSpace p v).1.im -
        (NormedSpace.fromTangentSpace p v).2.im)]
  · let v₀ : TangentSpace 𝓘(ℝ, ℂ × ℂ) (0 : ℂ × ℂ) :=
      (NormedSpace.fromTangentSpace (0 : ℂ × ℂ)).symm (1, 1)
    have hne : v₀ ≠ 0 := fun h0 ↦ by
      have h1 := congrArg (NormedSpace.fromTangentSpace (0 : ℂ × ℂ)) h0
      simp [v₀] at h1
    have hpos := SmoothTwoForm.tames_iff.mp h.tames (0 : ℂ × ℂ) v₀ hne
    rw [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, smul_eq_mul, one_mul,
      complexTwoSpaceDistFormL_eval₂_J, complexTwoSpaceDistFormPerp_eval₂_J] at hpos
    have hv₀ : NormedSpace.fromTangentSpace (0 : ℂ × ℂ) v₀ = (1, 1) :=
      (NormedSpace.fromTangentSpace (0 : ℂ × ℂ)).apply_symm_apply (1, 1)
    rw [hv₀] at hpos
    simp at hpos; linarith

/-- Positive witness (`N ≥ 2`): for every `N ≥ 2`,
`complexTwoSpaceDistFormL + N • complexTwoSpaceDistFormPerp` is Hermitian on `ℂ × ℂ` and agrees
with `complexTwoSpaceDistFormL` on `complexTwoSpaceDist`. -/
theorem isHermitian_add_smul_complexTwoSpace {N : ℝ} (hN : 2 ≤ N) :
    (complexTwoSpaceDistFormL + N • complexTwoSpaceDistFormPerp).IsHermitian (ℂ × ℂ) ∧
      ∀ (p : ℂ × ℂ) (u w : TangentSpace 𝓘(ℝ, ℂ × ℂ) p), u ∈ complexTwoSpaceDist p →
        (complexTwoSpaceDistFormL + N • complexTwoSpaceDistFormPerp).eval₂ p u w =
          complexTwoSpaceDistFormL.eval₂ p u w := by
  refine ⟨SmoothTwoForm.isHermitian_iff.mpr ⟨SmoothTwoForm.isRealOneOne_iff.mp
      (isPositiveOn_complexTwoSpaceDistFormL.1.add
        (isSemipositive_complexTwoSpaceDistFormPerp.isRealOneOne.smul N)),
      SmoothTwoForm.tames_iff.mpr fun p v hv ↦ ?_⟩, fun p u w hu ↦ ?_⟩
  · rw [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, smul_eq_mul,
      complexTwoSpaceDistFormL_eval₂_J, complexTwoSpaceDistFormPerp_eval₂_J]
    set z := NormedSpace.fromTangentSpace p v
    have hz : z ≠ 0 := fun h0 ↦ hv ((NormedSpace.fromTangentSpace p).injective
      (h0.trans (map_zero _).symm))
    have hre_sq : (z.1.re - z.2.re) ^ 2 ≥ 0 := sq_nonneg _
    have him_sq : (z.1.im - z.2.im) ^ 2 ≥ 0 := sq_nonneg _
    have hz2_nn : 0 ≤ z.2.re ^ 2 + z.2.im ^ 2 := add_nonneg (sq_nonneg _) (sq_nonneg _)
    by_cases hz2 : z.2 = 0
    · have hz1 : z.1 ≠ 0 := fun h1 ↦ hz (Prod.ext h1 hz2)
      have hns : 0 < Complex.normSq z.1 := Complex.normSq_pos.mpr hz1
      rw [Complex.normSq_apply] at hns
      rw [hz2, Complex.zero_re, Complex.zero_im]
      nlinarith
    · have hns2 : 0 < Complex.normSq z.2 := Complex.normSq_pos.mpr hz2
      rw [Complex.normSq_apply] at hns2
      nlinarith
  · have hker_u : u ∈ LinearMap.ker (complexTwoSpaceDistFormPerp.bilinFormAt p) := by
      rw [isKernelOn_complexTwoSpaceDistFormPerp p]; exact hu
    have hperp0 : complexTwoSpaceDistFormPerp.eval₂ p u w = 0 := by
      simpa [SmoothForm.bilinFormAt_apply] using LinearMap.congr_fun hker_u w
    rw [SmoothBundleForm.eval₂_add, SmoothForm.eval₂_smul, smul_eq_mul, hperp0, mul_zero, add_zero]

/-- Summary of `[Nontrivial]` distribution-Hermitian witnesses on `ℂ × ℂ`: `σL` is positive on
`Ξ`, `σPerp` is semipositive with kernel `Ξ`, `N = 0` fails semipositivity, `N = 1` is semipositive
non-Hermitian, and every `N ≥ 2` is Hermitian and agrees with `σL` on `Ξ`. -/
theorem exists_nontrivial_distributionHermitian_witnesses :
    Nontrivial (ℂ × ℂ) ∧
      complexTwoSpaceDistFormL.IsPositiveOn (ℂ × ℂ) complexTwoSpaceDist ∧
      complexTwoSpaceDistFormPerp.IsSemipositive (ℂ × ℂ) ∧
      complexTwoSpaceDistFormPerp.IsKernelOn complexTwoSpaceDist ∧
      ¬ complexTwoSpaceDistFormL.IsSemipositive (ℂ × ℂ) ∧
      ((complexTwoSpaceDistFormL + (1 : ℝ) • complexTwoSpaceDistFormPerp).IsSemipositive (ℂ × ℂ) ∧
        ¬ (complexTwoSpaceDistFormL + (1 : ℝ) • complexTwoSpaceDistFormPerp).IsHermitian
          (ℂ × ℂ)) ∧
      ∀ N : ℝ, 2 ≤ N →
        (complexTwoSpaceDistFormL + N • complexTwoSpaceDistFormPerp).IsHermitian (ℂ × ℂ) :=
  ⟨inferInstance, isPositiveOn_complexTwoSpaceDistFormL, isSemipositive_complexTwoSpaceDistFormPerp,
    isKernelOn_complexTwoSpaceDistFormPerp, not_isSemipositive_complexTwoSpaceDistFormL.2.1,
    isSemipositive_and_not_isHermitian_one_complexTwoSpace,
    fun _ hN ↦ (isHermitian_add_smul_complexTwoSpace hN).1⟩

end Witnesses

end TauCeti

end
