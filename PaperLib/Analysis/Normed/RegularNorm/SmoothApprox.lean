/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import TauCeti.Analysis.Calculus.ParametricIntegral.Basic
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Convex.SquareRootSeminorm

/-!
# Smooth Approximation of `C¹` Smooth Norms

This module constructs smooth approximations of norms on finite-dimensional Euclidean space
whose squares are `C¹` and satisfy a quadratic gradient increment bound
`⟪h, ∇(f²)(x + h) - ∇(f²)(x)⟫ ≤ α (f h)²`.

The construction mollifies `x ↦ (f x)²` over the space of continuous linear endomorphisms
`GL(E) ⊆ E →L[ℝ] E` against a compactly supported `C^∞` normalized bump function centered at
the identity, avoiding manifold charts on `SO(n)` while working uniformly for all dimensions
`n : ℕ`. Outside the origin, a rank-one change of variables transfers the parameter `x` into
the smooth bump kernel, yielding `C^∞` regularity on `{x | x ≠ 0}`. Averaging over coordinate
sign flips preserves absolute-norm symmetry.

## Main declarations

* `PaperLib.NormedSpace.exists_smooth_norm_approx_family`: for any norm `f` on
  `EuclideanSpace ℝ (Fin n)` whose square is `C¹` with `α`-bounded gradient increments, produces a
  family of norms `f_ε` (`ε ∈ (0, 1)`) within `(1 ± ε)` of `f`, with `(f_ε)²` globally `C¹`, `C^∞`
  away from `0`, satisfying the same `α`-gradient-increment and Hessian bounds, and converging
  uniformly along with its gradient on compact sets as `ε → 0⁺`.
* `PaperLib.NormedSpace.exists_abs_smooth_norm_approx_family`: sign-flip-averaged variant preserving
  absolute-norm invariance.
* `PaperLib.NormedSpace.exists_abs_smooth_norm_approx_family_euclidean_two`: concrete instantiation
  on `EuclideanSpace ℝ (Fin 2)` with the standard Euclidean norm.
-/

public section

open Filter MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

namespace PaperLib.NormedSpace

section Helpers

private abbrev Euc (n : ℕ) := EuclideanSpace ℝ (Fin n)

private abbrev EndEuc (n : ℕ) := Euc n →L[ℝ] Euc n

/-- Triangle inequality for a finite sum under a seminorm. -/
private lemma seminorm_sum_le {n : ℕ} {ι : Type*} (f : Seminorm ℝ (Euc n))
    (s : Finset ι) (g : ι → Euc n) : f (∑ i ∈ s, g i) ≤ ∑ i ∈ s, f (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      exact (map_add_le_add f _ _).trans (add_le_add_right ih _)

/-- Any seminorm on `EuclideanSpace ℝ (Fin n)` is bounded by a positive multiple of the
Euclidean norm. -/
private lemma seminorm_le_const_mul_norm {n : ℕ} (f : Seminorm ℝ (Euc n)) :
    ∃ C > 0, ∀ x : Euc n, f x ≤ C * ‖x‖ := by
  refine ⟨(∑ i : Fin n, f (EuclideanSpace.single i 1)) + 1, by positivity, fun x ↦ ?_⟩
  have hx : x = ∑ i : Fin n, x.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
    ext j
    have hsum : (∑ i : Fin n, x.ofLp i • EuclideanSpace.single i (1 : ℝ)).ofLp j =
        ∑ i : Fin n, x.ofLp i * (Pi.single (M := fun _ : Fin n ↦ ℝ) i (1 : ℝ) j) := by
      simp [Finset.sum_apply]
    rw [hsum, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; rw [Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  calc f x = f (∑ i : Fin n, x.ofLp i • EuclideanSpace.single i (1 : ℝ)) := congrArg f hx
    _ ≤ ∑ i : Fin n, f (x.ofLp i • EuclideanSpace.single i (1 : ℝ)) :=
          seminorm_sum_le f Finset.univ _
    _ = ∑ i : Fin n, |x.ofLp i| * f (EuclideanSpace.single i (1 : ℝ)) :=
          Finset.sum_congr rfl fun _ _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin n, ‖x‖ * f (EuclideanSpace.single i (1 : ℝ)) :=
          Finset.sum_le_sum fun i _ ↦
            mul_le_mul_of_nonneg_right (PiLp.norm_apply_le x i) (apply_nonneg f _)
    _ = (∑ i : Fin n, f (EuclideanSpace.single i (1 : ℝ))) * ‖x‖ := by
          rw [← Finset.mul_sum, mul_comm]
    _ ≤ ((∑ i : Fin n, f (EuclideanSpace.single i (1 : ℝ))) + 1) * ‖x‖ := by
          nlinarith [norm_nonneg x]

/-- Every seminorm on `EuclideanSpace ℝ (Fin n)` is continuous. -/
private lemma continuous_seminorm {n : ℕ} (f : Seminorm ℝ (Euc n)) : Continuous f := by
  obtain ⟨C, hC_pos, hC⟩ := seminorm_le_const_mul_norm f
  refine Metric.continuous_iff.mpr fun x ε hε ↦ ⟨ε / C, div_pos hε hC_pos, fun y hy ↦ ?_⟩
  rw [dist_eq_norm] at hy; rw [Real.dist_eq]
  have habs : |f y - f x| ≤ f (y - x) := by
    rw [abs_le]
    have h1 : f y ≤ f (y - x) + f x := by
      conv_lhs => rw [(sub_add_cancel y x).symm]
      exact map_add_le_add f (y - x) x
    have h2 : f x ≤ f (y - x) + f y := by
      conv_lhs => rw [(sub_sub_cancel y x).symm]
      exact (map_sub_le_add f y (y - x)).trans_eq (add_comm _ _)
    constructor <;> linarith
  exact habs.trans_lt ((hC (y - x)).trans_lt
    ((mul_lt_mul_of_pos_left hy hC_pos).trans_eq (mul_div_cancel₀ ε hC_pos.ne')))

/-- A norm on `EuclideanSpace ℝ (Fin n)` dominates a positive multiple of the Euclidean norm. -/
private lemma norm_le_const_mul_seminorm {n : ℕ} (f : Seminorm ℝ (Euc n))
    (hf_norm : ∀ x, f x = 0 → x = 0) : ∃ C > 0, ∀ x : Euc n, ‖x‖ ≤ C * f x := by
  by_cases hn : n = 0
  · subst hn; exact ⟨1, one_pos, fun x ↦ by simp [Subsingleton.elim x 0]⟩
  · have hne : (Metric.sphere (0 : Euc n) 1).Nonempty :=
      ⟨EuclideanSpace.single ⟨0, Nat.pos_of_ne_zero hn⟩ 1, by simp [PiLp.norm_single]⟩
    obtain ⟨u₀, hu₀, hmin⟩ := (isCompact_sphere (0 : Euc n) 1).exists_isMinOn hne
      (continuous_seminorm f).continuousOn
    have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
      rw [Metric.mem_sphere, h0, dist_self] at hu₀; norm_num at hu₀
    have hm_pos : 0 < f u₀ := lt_of_le_of_ne (apply_nonneg f u₀) fun h ↦ hu₀_ne (hf_norm u₀ h.symm)
    refine ⟨(f u₀)⁻¹, inv_pos.mpr hm_pos, fun x ↦ ?_⟩
    by_cases hx : x = 0
    · simp [hx]
    · have hnorm_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
      have hmem : ‖x‖⁻¹ • x ∈ Metric.sphere (0 : Euc n) 1 := by
        rw [Metric.mem_sphere, dist_zero_right, norm_smul, norm_inv, norm_norm,
          inv_mul_cancel₀ hnorm_pos.ne']
      have hle : f u₀ ≤ f (‖x‖⁻¹ • x) := hmin hmem
      rw [map_smul_eq_mul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hnorm_pos)] at hle
      have h1 : f u₀ * ‖x‖ ≤ f x := by
        calc f u₀ * ‖x‖ ≤ ‖x‖⁻¹ * f x * ‖x‖ := mul_le_mul_of_nonneg_right hle hnorm_pos.le
          _ = ‖x‖⁻¹ * ‖x‖ * f x := by ring
          _ = f x := by rw [inv_mul_cancel₀ hnorm_pos.ne', one_mul]
      have h2 := mul_le_mul_of_nonneg_left h1 (inv_pos.mpr hm_pos).le
      rwa [← mul_assoc, inv_mul_cancel₀ hm_pos.ne', one_mul] at h2

/-- Operator-norm comparability for a norm `f` on `EuclideanSpace ℝ (Fin n)`. -/
private lemma exists_seminorm_clm_bound {n : ℕ} (f : Seminorm ℝ (Euc n))
    (hf_norm : ∀ x, f x = 0 → x = 0) :
    ∃ C > 0, ∀ (A : EndEuc n) (x : Euc n), f (A x) ≤ C * ‖A‖ * f x := by
  obtain ⟨C₁, hC₁, h1⟩ := seminorm_le_const_mul_norm f
  obtain ⟨C₂, hC₂, h2⟩ := norm_le_const_mul_seminorm f hf_norm
  refine ⟨C₁ * C₂, mul_pos hC₁ hC₂, fun A x ↦ ?_⟩
  calc f (A x) ≤ C₁ * ‖A x‖ := h1 (A x)
    _ ≤ C₁ * (‖A‖ * ‖x‖) := mul_le_mul_of_nonneg_left (A.le_opNorm x) hC₁.le
    _ ≤ C₁ * (‖A‖ * (C₂ * f x)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (h2 x) (norm_nonneg A)) hC₁.le
    _ = (C₁ * C₂) * ‖A‖ * f x := by ring

/-- The gradient of a `C¹` function on `EuclideanSpace ℝ (Fin n)` is continuous. -/
private lemma continuous_gradient_of_contDiff_one {n : ℕ} {F : Euc n → ℝ}
    (hF : ContDiff ℝ 1 F) : Continuous (gradient F) := by
  have hcomp : gradient F = (InnerProductSpace.toDual ℝ (Euc n)).symm ∘ fderiv ℝ F := by ext z; rfl
  rw [hcomp]
  exact (InnerProductSpace.toDual ℝ (Euc n)).symm.continuous.comp (hF.continuous_fderiv one_ne_zero)

/-- Convexity of the square of a seminorm composed with a linear map. -/
private lemma convexOn_seminorm_sq_comp {n : ℕ} (f : Seminorm ℝ (Euc n)) (A : EndEuc n) :
    ConvexOn ℝ Set.univ (fun x : Euc n ↦ (f (A x)) ^ 2) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have htri : f (A (a • x + b • y)) ≤ a * f (A x) + b * f (A y) := by
    rw [map_add, map_smul, map_smul]
    calc f (a • A x + b • A y) ≤ f (a • A x) + f (b • A y) := map_add_le_add f _ _
      _ = |a| * f (A x) + |b| * f (A y) := by simp only [map_smul_eq_mul, Real.norm_eq_abs]
      _ = a * f (A x) + b * f (A y) := by rw [abs_of_nonneg ha, abs_of_nonneg hb]
  exact (pow_le_pow_left₀ (apply_nonneg f _) htri 2).trans
    (by nlinarith [sq_nonneg (f (A x) - f (A y)), mul_nonneg ha hb])

/-- The determinant of a continuous linear endomorphism on a finite-dimensional real normed
space is `C^∞`. -/
private lemma contDiff_det_clm {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] :
    ContDiff ℝ ∞ (fun L : V →L[ℝ] V ↦ LinearMap.det (L : V →ₗ[ℝ] V)) := by
  let b := Module.finBasis ℝ V
  have hdet : (fun L : V →L[ℝ] V ↦ LinearMap.det (L : V →ₗ[ℝ] V)) =
      fun L ↦ ∑ σ : Equiv.Perm (Fin (Module.finrank ℝ V)),
        ((Equiv.Perm.sign σ : ℤ) : ℝ) * ∏ i, b.repr (L (b i)) (σ i) := by
    ext L; rw [← LinearMap.det_toMatrix b, Matrix.det_apply]
    exact Finset.sum_congr rfl fun σ _ ↦ by
      simp [LinearMap.toMatrix_apply, Units.smul_def, zsmul_eq_mul]
  rw [hdet]
  refine ContDiff.sum fun σ _ ↦ contDiff_const.mul (contDiff_prod fun i _ ↦ ?_)
  exact ({ toFun := fun L : V →L[ℝ] V ↦ b.repr (L (b i)) (σ i)
           map_add' := fun _ _ ↦ by simp
           map_smul' := fun _ _ ↦ by simp } : (V →L[ℝ] V) →ₗ[ℝ] ℝ).toContinuousLinearMap.contDiff

/-- `t ↦ |t⁻¹|` is `C^∞` at any nonzero real number `t`. -/
private lemma contDiffAt_abs_inv {t : ℝ} (ht : t ≠ 0) :
    ContDiffAt ℝ ∞ (fun s : ℝ ↦ |s⁻¹|) t := by
  have habs : ContDiffAt ℝ ∞ abs t⁻¹ := by
    rcases lt_or_gt_of_ne (inv_ne_zero ht) with hneg | hpos
    · exact contDiffAt_id.neg.congr_of_eventuallyEq <|
        (eventually_lt_nhds hneg).mono fun _ hs ↦ abs_of_neg hs
    · exact contDiffAt_id.congr_of_eventuallyEq <|
        (eventually_gt_nhds hpos).mono fun _ hs ↦ abs_of_pos hs
  exact habs.comp t (contDiffAt_inv ℝ ht)

/-- Rank-one operator mapping unit vector `u₀` to `x`. -/
private noncomputable def rankOneUpdate {n : ℕ} (u₀ x : Euc n) : EndEuc n :=
  ContinuousLinearMap.id ℝ (Euc n) + (innerSL ℝ u₀).smulRight (x - u₀)

/-- Inverse of `rankOneUpdate u₀ x` on the open half-space `{x | 0 < ⟪x, u₀⟫_ℝ}`. -/
private noncomputable def rankOneUpdateInv {n : ℕ} (u₀ x : Euc n) : EndEuc n :=
  ContinuousLinearMap.id ℝ (Euc n) - ((⟪x, u₀⟫_ℝ)⁻¹) • (innerSL ℝ u₀).smulRight (x - u₀)

private lemma rankOneUpdate_apply_self {n : ℕ} {u₀ : Euc n} (hu₀ : ⟪u₀, u₀⟫_ℝ = 1) (x : Euc n) :
    rankOneUpdate u₀ x u₀ = x := by
  simp only [rankOneUpdate, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, hu₀, one_smul, add_sub_cancel]

private lemma rankOneUpdate_comp_inv {n : ℕ} {u₀ x : Euc n}
    (hu₀ : ⟪u₀, u₀⟫_ℝ = 1) (hx : ⟪x, u₀⟫_ℝ ≠ 0) :
    (rankOneUpdate u₀ x).comp (rankOneUpdateInv u₀ x) = ContinuousLinearMap.id ℝ (Euc n) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, rankOneUpdate,
    rankOneUpdateInv, add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  have hinner : ⟪u₀, v - (⟪x, u₀⟫_ℝ)⁻¹ • ⟪u₀, v⟫_ℝ • (x - u₀)⟫_ℝ = (⟪x, u₀⟫_ℝ)⁻¹ * ⟪u₀, v⟫_ℝ := by
    rw [inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_right, hu₀,
      real_inner_comm x u₀]
    have hx' : ⟪u₀, x⟫_ℝ ≠ 0 := by rwa [real_inner_comm] at hx
    field_simp [hx']; ring
  rw [hinner, smul_smul, sub_add_cancel]

private lemma rankOneUpdateInv_comp {n : ℕ} {u₀ x : Euc n}
    (hu₀ : ⟪u₀, u₀⟫_ℝ = 1) (hx : ⟪x, u₀⟫_ℝ ≠ 0) :
    (rankOneUpdateInv u₀ x).comp (rankOneUpdate u₀ x) = ContinuousLinearMap.id ℝ (Euc n) := by
  ext v
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, rankOneUpdate,
    rankOneUpdateInv, add_apply, sub_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    innerSL_apply_apply]
  have hinner : ⟪u₀, v + ⟪u₀, v⟫_ℝ • (x - u₀)⟫_ℝ = ⟪x, u₀⟫_ℝ * ⟪u₀, v⟫_ℝ := by
    rw [inner_add_right, inner_smul_right, inner_sub_right, hu₀, real_inner_comm u₀ x]; ring
  rw [hinner, smul_smul, ← mul_assoc, inv_mul_cancel₀ hx, one_mul, add_sub_cancel_right]

/-- Right-composition by `rankOneUpdate u₀ x` as a continuous linear endomorphism of `EndEuc n`. -/
private noncomputable def rightCompCLM {n : ℕ} (u₀ x : Euc n) : EndEuc n →L[ℝ] EndEuc n :=
  (ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).flip (rankOneUpdate u₀ x)

/-- Right-composition by `rankOneUpdate u₀ x` as a linear equivalence for `⟪x, u₀⟫_ℝ ≠ 0`. -/
private noncomputable def rightCompEquiv {n : ℕ} {u₀ x : Euc n}
    (hu₀ : ⟪u₀, u₀⟫_ℝ = 1) (hx : ⟪x, u₀⟫_ℝ ≠ 0) : EndEuc n ≃ₗ[ℝ] EndEuc n where
  toFun A := A.comp (rankOneUpdate u₀ x)
  map_add' A B := ContinuousLinearMap.add_comp A B _
  map_smul' c A := ContinuousLinearMap.smul_comp c A _
  invFun B := B.comp (rankOneUpdateInv u₀ x)
  left_inv A := by
    simp only [ContinuousLinearMap.comp_assoc, rankOneUpdate_comp_inv hu₀ hx,
      ContinuousLinearMap.comp_id]
  right_inv B := by
    simp only [ContinuousLinearMap.comp_assoc, rankOneUpdateInv_comp hu₀ hx,
      ContinuousLinearMap.comp_id]

private lemma contDiff_rankOneUpdate {n : ℕ} (u₀ : Euc n) : ContDiff ℝ ∞ (rankOneUpdate u₀) :=
  contDiff_const.add
    ((ContinuousLinearMap.smulRightL ℝ (Euc n) (Euc n) (innerSL ℝ u₀)).contDiff.comp
      (contDiff_id.sub contDiff_const))

private lemma contDiffOn_rankOneUpdateInv {n : ℕ} (u₀ : Euc n) :
    ContDiffOn ℝ ∞ (rankOneUpdateInv u₀) {x : Euc n | 0 < ⟪x, u₀⟫_ℝ} := by
  unfold rankOneUpdateInv
  refine contDiffOn_const.sub ?_
  have hinner : ContDiffOn ℝ ∞ (fun x : Euc n ↦ ⟪x, u₀⟫_ℝ) {x : Euc n | 0 < ⟪x, u₀⟫_ℝ} := by
    have : (fun x : Euc n ↦ ⟪x, u₀⟫_ℝ) = fun x ↦ innerSL ℝ u₀ x := by
      ext x; exact real_inner_comm u₀ x
    rw [this]; exact (innerSL ℝ u₀).contDiff.contDiffOn
  exact (hinner.inv fun _ hx ↦ ne_of_gt hx).smul
    (((ContinuousLinearMap.smulRightL ℝ (Euc n) (Euc n) (innerSL ℝ u₀)).contDiff.comp
      (contDiff_id.sub contDiff_const)).contDiffOn)

/-- Hessian bounds for any convex `C¹` two-homogeneous function that is `C^∞` away from `0` and
satisfies the `α`-gradient-increment bound. -/
private lemma hessian_bounds_of_convex_smooth {n : ℕ} {F : Euc n → ℝ} {α : ℝ}
    (hconv : ConvexOn ℝ Set.univ F) (hhom : ∀ (c : ℝ) (x : Euc n), F (c • x) = c ^ 2 * F x)
    (hc1 : ContDiff ℝ 1 F) (hcinf : ContDiffOn ℝ ∞ F {x : Euc n | x ≠ 0})
    (hsmooth : ∀ x h, ⟪h, gradient F (x + h) - gradient F x⟫_ℝ ≤ α * F h)
    {x : Euc n} (hx : x ≠ 0) (h : Euc n) :
    0 ≤ ⟪h, fderiv ℝ (gradient F) x h⟫_ℝ ∧ ⟪h, fderiv ℝ (gradient F) x h⟫_ℝ ≤ α * F h := by
  have hc2 : ContDiffAt ℝ 2 F x := (hcinf.contDiffAt (isOpen_ne.mem_nhds hx)).of_le (by simp)
  have hgrad_diff : DifferentiableAt ℝ (gradient F) x := by
    have hcomp : gradient F = (InnerProductSpace.toDual ℝ (Euc n)).symm ∘ fderiv ℝ F := by
      ext z; rfl
    rw [hcomp]
    exact (InnerProductSpace.toDual ℝ (Euc n)).symm.differentiableAt.comp x
      ((hc2.fderiv_right (by norm_num)).differentiableAt one_ne_zero)
  have hH : HasFDerivAt (gradient F) (fderiv ℝ (gradient F) x) x := hgrad_diff.hasFDerivAt
  have hpos := hconv.isPositive_of_hasFDerivAt_gradient Filter.univ_mem
    (Filter.Eventually.of_forall fun y ↦ hc1.differentiable one_ne_zero y) hH
  refine ⟨by simpa [real_inner_comm] using hpos.2 h, ?_⟩
  have hline : HasDerivAt (fun t : ℝ ↦ x + t • h) h 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const h).const_add x
  have hφ : HasDerivAt (fun t : ℝ ↦ ⟪h, gradient F (x + t • h)⟫_ℝ)
      ⟪h, fderiv ℝ (gradient F) x h⟫_ℝ 0 := by
    have h1 := HasFDerivAt.comp_hasDerivAt 0 (innerSL ℝ h).hasFDerivAt
      (HasFDerivAt.comp_hasDerivAt_of_eq 0 hH hline (by simp))
    simpa only [Function.comp_def, innerSL_apply_apply] using h1
  have hslope_le : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      t⁻¹ • (⟪h, gradient F (x + (0 + t) • h)⟫_ℝ - ⟪h, gradient F (x + (0 : ℝ) • h)⟫_ℝ) ≤
        α * F h := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    simp only [zero_add, zero_smul, add_zero, smul_eq_mul]; rw [← inner_sub_right]
    have hstep := hsmooth x (t • h)
    rw [real_inner_smul_left, hhom t h] at hstep
    have hdiv := mul_le_mul_of_nonneg_left hstep (inv_pos.mpr (sq_pos_of_pos ht)).le
    have hlhs : (t ^ 2)⁻¹ * (t * ⟪h, gradient F (x + t • h) - gradient F x⟫_ℝ) =
        t⁻¹ * ⟪h, gradient F (x + t • h) - gradient F x⟫_ℝ := by field_simp [ht.ne']
    have hrhs : (t ^ 2)⁻¹ * (α * (t ^ 2 * F h)) = α * F h := by field_simp [ht.ne']
    linarith
  exact le_of_tendsto hφ.tendsto_slope_zero_right hslope_le

/-- Uniform convergence of squares `(f_ε x)² → (f x)²` on any compact set from the multiplicative
`(1 ± ε)` envelope. -/
private lemma tendstoUniformlyOn_sq_of_mul_bounds {n : ℕ}
    (f : Seminorm ℝ (Euc n)) (f_ε : ℝ → Seminorm ℝ (Euc n))
    (hbounds : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Euc n,
      (1 - ε) * f x ≤ f_ε ε x ∧ f_ε ε x ≤ (1 + ε) * f x)
    {K : Set (Euc n)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun ε x ↦ (f_ε ε x) ^ 2) (fun x ↦ (f x) ^ 2) (𝓝[>] 0) K := by
  obtain ⟨M, hM⟩ := hK.exists_bound_of_continuousOn ((continuous_seminorm f).pow 2).continuousOn
  set M' := max M 0
  have hM'_nonneg : 0 ≤ M' := le_max_right M 0
  rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  have hη' : 0 < min 1 (η / (3 * M' + 1)) := lt_min one_pos (div_pos hη (by positivity))
  filter_upwards [Ioo_mem_nhdsGT hη'] with ε hε x hx
  have hε01 : ε ∈ Set.Ioo (0 : ℝ) 1 := ⟨hε.1, hε.2.trans_le (min_le_left _ _)⟩
  obtain ⟨hlo, hhi⟩ := hbounds ε hε01 x
  have hsq_lo : ((1 - ε) * f x) ^ 2 ≤ (f_ε ε x) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg (by linarith [hε01.2]) (apply_nonneg f x)) hlo 2
  have hsq_hi : (f_ε ε x) ^ 2 ≤ ((1 + ε) * f x) ^ 2 :=
    pow_le_pow_left₀ (apply_nonneg (f_ε ε) x) hhi 2
  have hFx_le : (f x) ^ 2 ≤ M' := by
    have hMx := hM x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at hMx
    exact hMx.trans (le_max_left M 0)
  rw [Real.dist_eq, abs_sub_comm]
  have habs : |(f_ε ε x) ^ 2 - (f x) ^ 2| ≤ 3 * ε * (f x) ^ 2 := by
    rw [abs_le]; constructor <;> nlinarith [hε01.1, hε01.2, sq_nonneg (f x)]
  have hε_small : ε < η / (3 * M' + 1) := hε.2.trans_le (min_le_right _ _)
  calc |(f_ε ε x) ^ 2 - (f x) ^ 2| ≤ 3 * ε * (f x) ^ 2 := habs
    _ ≤ 3 * ε * M' := by gcongr; linarith [hε01.1]
    _ ≤ (3 * M' + 1) * ε := by nlinarith [hε01.1]
    _ < (3 * M' + 1) * (η / (3 * M' + 1)) := by gcongr
    _ = η := by field_simp [show (3 * M' + 1 : ℝ) ≠ 0 by positivity]

section HaarMollification

/-- Smooth bump centered at the identity endomorphism with outer radius `δ`. -/
private noncomputable def idBump {n : ℕ} (δ : ℝ) (hδ : 0 < δ) :
    ContDiffBump (ContinuousLinearMap.id ℝ (Euc n)) where
  rIn := δ / 2
  rOut := δ
  rIn_pos := half_pos hδ
  rIn_lt_rOut := half_lt_self hδ

/-- Mollified squared norm `F^{(δ)}(x) = ∫ A, ρ_δ(A) * (f (A x))² dμ(A)`. -/
private noncomputable def mollifySq {n : ℕ} [MeasurableSpace (EndEuc n)]
    (f : Seminorm ℝ (Euc n)) (μ : Measure (EndEuc n)) (δ : ℝ) (hδ : 0 < δ) (x : Euc n) : ℝ :=
  ∫ A, (idBump δ hδ).normed μ A * (f (A x)) ^ 2 ∂μ

private lemma integrable_mollifySq_integrand {n : ℕ} [MeasurableSpace (EndEuc n)]
    [BorelSpace (EndEuc n)] (f : Seminorm ℝ (Euc n)) (μ : Measure (EndEuc n))
    [μ.IsAddHaarMeasure] (δ : ℝ) (hδ : 0 < δ) (x : Euc n) :
    Integrable (fun A : EndEuc n ↦ (idBump δ hδ).normed μ A * (f (A x)) ^ 2) μ :=
  ((idBump δ hδ).continuous_normed.mul
    (((continuous_seminorm f).comp (ContinuousLinearMap.apply ℝ (Euc n) x).continuous).pow 2))
    |>.integrable_of_hasCompactSupport ((idBump δ hδ).hasCompactSupport_normed.mul_right)

private lemma mollifySq_nonneg {n : ℕ} [MeasurableSpace (EndEuc n)]
    (f : Seminorm ℝ (Euc n)) (μ : Measure (EndEuc n)) (δ : ℝ) (hδ : 0 < δ) (x : Euc n) :
    0 ≤ mollifySq f μ δ hδ x :=
  integral_nonneg fun A ↦ mul_nonneg ((idBump δ hδ).nonneg_normed A) (sq_nonneg _)

private lemma mollifySq_smul {n : ℕ} [MeasurableSpace (EndEuc n)]
    (f : Seminorm ℝ (Euc n)) (μ : Measure (EndEuc n)) (δ : ℝ) (hδ : 0 < δ) (c : ℝ) (x : Euc n) :
    mollifySq f μ δ hδ (c • x) = c ^ 2 * mollifySq f μ δ hδ x := by
  unfold mollifySq; rw [← integral_const_mul]; congr 1; ext A
  rw [map_smul, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs]; ring

private lemma convexOn_mollifySq {n : ℕ} [MeasurableSpace (EndEuc n)]
    [BorelSpace (EndEuc n)] (f : Seminorm ℝ (Euc n)) (μ : Measure (EndEuc n))
    [μ.IsAddHaarMeasure] (δ : ℝ) (hδ : 0 < δ) :
    ConvexOn ℝ Set.univ (mollifySq f μ δ hδ) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, mollifySq]
  have hint_x := integrable_mollifySq_integrand f μ δ hδ x
  have hint_y := integrable_mollifySq_integrand f μ δ hδ y
  have hint_xy := integrable_mollifySq_integrand f μ δ hδ (a • x + b • y)
  have hle : ∀ A : EndEuc n,
      (idBump δ hδ).normed μ A * (f (A (a • x + b • y))) ^ 2 ≤
        a * ((idBump δ hδ).normed μ A * (f (A x)) ^ 2) +
        b * ((idBump δ hδ).normed μ A * (f (A y)) ^ 2) := fun A ↦ by
    have hA := (convexOn_seminorm_sq_comp f A).2 (mem_univ x) (mem_univ y) ha hb hab
    simp only [smul_eq_mul] at hA
    nlinarith [(idBump δ hδ).nonneg_normed (μ := μ) A]
  calc ∫ A, (idBump δ hδ).normed μ A * (f (A (a • x + b • y))) ^ 2 ∂μ
      ≤ ∫ A, (a * ((idBump δ hδ).normed μ A * (f (A x)) ^ 2) +
          b * ((idBump δ hδ).normed μ A * (f (A y)) ^ 2)) ∂μ :=
        integral_mono hint_xy ((hint_x.const_mul a).add (hint_y.const_mul b)) hle
    _ = a * ∫ A, (idBump δ hδ).normed μ A * (f (A x)) ^ 2 ∂μ +
          b * ∫ A, (idBump δ hδ).normed μ A * (f (A y)) ^ 2 ∂μ := by
        rw [integral_add (hint_x.const_mul a) (hint_y.const_mul b),
          integral_const_mul, integral_const_mul]

/-- The mollified seminorm `f^{(δ)}(x) = √(mollifySq f μ δ hδ x)`. -/
private noncomputable def mollifySeminorm {n : ℕ} [MeasurableSpace (EndEuc n)]
    [BorelSpace (EndEuc n)] (f : Seminorm ℝ (Euc n)) (μ : Measure (EndEuc n))
    [μ.IsAddHaarMeasure] (δ : ℝ) (hδ : 0 < δ) : Seminorm ℝ (Euc n) :=
  TauCeti.squareRootSeminorm (mollifySq f μ δ hδ)
    (convexOn_mollifySq f μ δ hδ) (mollifySq_smul f μ δ hδ)

private lemma mollifySeminorm_sq {n : ℕ} [MeasurableSpace (EndEuc n)]
    [BorelSpace (EndEuc n)] (f : Seminorm ℝ (Euc n)) (μ : Measure (EndEuc n))
    [μ.IsAddHaarMeasure] (δ : ℝ) (hδ : 0 < δ) (x : Euc n) :
    (mollifySeminorm f μ δ hδ x) ^ 2 = mollifySq f μ δ hδ x := by
  simp only [mollifySeminorm, TauCeti.squareRootSeminorm_apply]
  exact Real.sq_sqrt (mollifySq_nonneg f μ δ hδ x)

private lemma mollifySeminorm_bounds {n : ℕ} [MeasurableSpace (EndEuc n)]
    [BorelSpace (EndEuc n)] (f : Seminorm ℝ (Euc n)) (μ : Measure (EndEuc n))
    [μ.IsAddHaarMeasure] {C : ℝ} (hC_pos : 0 < C)
    (hC : ∀ (A : EndEuc n) (x : Euc n), f (A x) ≤ C * ‖A‖ * f x)
    {ε δ : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) (hδ : 0 < δ) (hCδ : C * δ ≤ ε) (x : Euc n) :
    (1 - ε) * f x ≤ mollifySeminorm f μ δ hδ x ∧
      mollifySeminorm f μ δ hδ x ≤ (1 + ε) * f x := by
  have hint := integrable_mollifySq_integrand f μ δ hδ x
  have hρ_int : Integrable ((idBump δ hδ).normed μ) μ := (idBump δ hδ).integrable_normed
  have hpt : ∀ A : EndEuc n,
      (idBump δ hδ).normed μ A * ((1 - ε) * f x) ^ 2 ≤
        (idBump δ hδ).normed μ A * (f (A x)) ^ 2 ∧
      (idBump δ hδ).normed μ A * (f (A x)) ^ 2 ≤
        (idBump δ hδ).normed μ A * ((1 + ε) * f x) ^ 2 := fun A ↦ by
    by_cases hA : (idBump δ hδ).normed μ A = 0
    · simp [hA]
    · have hmem : A ∈ Metric.ball (ContinuousLinearMap.id ℝ (Euc n)) δ := by
        have : A ∈ Function.support ((idBump δ hδ).normed μ) := hA
        rwa [(idBump δ hδ).support_normed_eq] at this
      have hdist : ‖A - ContinuousLinearMap.id ℝ (Euc n)‖ < δ := by
        simpa [Metric.mem_ball, dist_eq_norm] using hmem
      have hdiff : f ((A - ContinuousLinearMap.id ℝ (Euc n)) x) ≤ ε * f x :=
        calc f ((A - ContinuousLinearMap.id ℝ (Euc n)) x)
            ≤ C * ‖A - ContinuousLinearMap.id ℝ (Euc n)‖ * f x := hC _ x
          _ ≤ C * δ * f x := by gcongr
          _ ≤ ε * f x := mul_le_mul_of_nonneg_right hCδ (apply_nonneg f x)
      have hup : f (A x) ≤ (1 + ε) * f x := by
        have hdecomp : A x = x + (A - ContinuousLinearMap.id ℝ (Euc n)) x := by simp
        rw [hdecomp]
        exact (map_add_le_add f _ _).trans (by linarith)
      have hlo : (1 - ε) * f x ≤ f (A x) := by
        have hdecomp : x = A x - (A - ContinuousLinearMap.id ℝ (Euc n)) x := by simp
        have h1 : f x ≤ f (A x) + f ((A - ContinuousLinearMap.id ℝ (Euc n)) x) := by
          conv_lhs => rw [hdecomp]
          exact map_sub_le_add f _ _
        linarith
      have hρ : 0 ≤ (idBump δ hδ).normed μ A := (idBump δ hδ).nonneg_normed A
      exact ⟨mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (mul_nonneg (by linarith [hε.2]) (apply_nonneg f x)) hlo 2) hρ,
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (apply_nonneg f _) hup 2) hρ⟩
  have hsq_lo : ((1 - ε) * f x) ^ 2 ≤ mollifySq f μ δ hδ x := by
    calc ((1 - ε) * f x) ^ 2
        = ∫ A, (idBump δ hδ).normed μ A * ((1 - ε) * f x) ^ 2 ∂μ := by
            rw [integral_mul_const, (idBump δ hδ).integral_normed, one_mul]
      _ ≤ mollifySq f μ δ hδ x := integral_mono (hρ_int.mul_const _) hint fun A ↦ (hpt A).1
  have hsq_hi : mollifySq f μ δ hδ x ≤ ((1 + ε) * f x) ^ 2 := by
    calc mollifySq f μ δ hδ x
        ≤ ∫ A, (idBump δ hδ).normed μ A * ((1 + ε) * f x) ^ 2 ∂μ :=
            integral_mono hint (hρ_int.mul_const _) fun A ↦ (hpt A).2
      _ = ((1 + ε) * f x) ^ 2 := by rw [integral_mul_const, (idBump δ hδ).integral_normed, one_mul]
  simp only [mollifySeminorm, TauCeti.squareRootSeminorm_apply]
  exact ⟨by rw [← Real.sqrt_sq (mul_nonneg (by linarith [hε.2]) (apply_nonneg f x))]
            exact Real.sqrt_le_sqrt hsq_lo,
    Real.sqrt_le_iff.mpr ⟨mul_nonneg (by linarith [hε.1]) (apply_nonneg f x), hsq_hi⟩⟩

/-- `mollifySq` is `C¹` and its gradient is the mollified adjoint gradient integral. -/
private lemma contDiff_one_and_gradient_mollifySq {n : ℕ} [MeasurableSpace (EndEuc n)]
    [BorelSpace (EndEuc n)] (f : Seminorm ℝ (Euc n))
    (hf_c1 : ContDiff ℝ 1 (fun x ↦ (f x) ^ 2)) (μ : Measure (EndEuc n)) [μ.IsAddHaarMeasure]
    (δ : ℝ) (hδ : 0 < δ) :
    ContDiff ℝ 1 (mollifySq f μ δ hδ) ∧
      ∀ x : Euc n, gradient (mollifySq f μ δ hδ) x =
        ∫ A, (idBump δ hδ).normed μ A •
          A.adjoint (gradient (fun z ↦ (f z) ^ 2) (A x)) ∂μ := by
  let S : Set (EndEuc n) := Metric.closedBall (ContinuousLinearMap.id ℝ (Euc n)) δ
  have hS_meas : MeasurableSet S := measurableSet_closedBall
  have hS_comp : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let ν : Measure S := μ.comap ((↑) : S → EndEuc n)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [comap_subtype_coe_apply hS_meas, image_univ, Subtype.range_coe]
        exact measure_closedBall_lt_top⟩
  have hρ_zero_out : ∀ A ∉ S, (idBump δ hδ).normed μ A = 0 := fun A hA ↦ by
    by_contra hne
    have hmem : A ∈ Metric.ball (ContinuousLinearMap.id ℝ (Euc n)) δ := by
      have : A ∈ Function.support ((idBump δ hδ).normed μ) := hne
      rwa [(idBump δ hδ).support_normed_eq] at this
    exact hA (Metric.ball_subset_closedBall hmem)
  have hg_cont : Continuous (fun A : S ↦ (idBump δ hδ).normed μ A.1) :=
    (idBump δ hδ).continuous_normed.comp continuous_subtype_val
  have hg_int : Integrable (fun A : S ↦ (idBump δ hδ).normed μ A.1) ν :=
    integrableOn_univ.1 (hg_cont.continuousOn.integrableOn_compact isCompact_univ)
  have hH_c1 : ContDiff ℝ 1 (fun p : Euc n × EndEuc n ↦ (f (p.2 p.1)) ^ 2) := by
    have heval : ContDiff ℝ ∞ (fun p : Euc n × EndEuc n ↦ p.2 p.1) :=
      (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc n) (F := Euc n)).contDiff.comp
        (contDiff_snd.prodMk contDiff_fst)
    exact hf_c1.comp (heval.of_le (by simp))
  have heq_fun : mollifySq f μ δ hδ =
      fun x ↦ ∫ A : S, (idBump δ hδ).normed μ A.1 • (f (A.1 x)) ^ 2 ∂ν := by
    ext x; unfold mollifySq
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
      (fun A hA ↦ by simp [hρ_zero_out A hA]), ← integral_subtype_comap hS_meas]
    rfl
  have hc1 : ContDiff ℝ 1 (mollifySq f μ δ hδ) := by
    rw [heq_fun]
    exact contDiffOn_univ.1 <| TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := ν)
      (ι := Subtype.val) (F := fun p : Euc n × EndEuc n ↦ (f (p.2 p.1)) ^ 2)
      hg_int continuous_subtype_val isOpen_univ hH_c1.contDiffOn (U := Set.univ)
      fun _ _ _ ↦ mem_univ _
  refine ⟨hc1, fun x ↦ ?_⟩
  have hderiv := TauCeti.hasFDerivAt_integral_smul_of_contDiffOn (μ := ν)
    (ι := Subtype.val) (F := fun p : Euc n × EndEuc n ↦ (f (p.2 p.1)) ^ 2)
    hg_int continuous_subtype_val isOpen_univ hH_c1.contDiffOn (x₀ := x) fun _ ↦ mem_univ _
  rw [← heq_fun] at hderiv
  let G : Euc n := ∫ A, (idBump δ hδ).normed μ A •
    A.adjoint (gradient (fun z ↦ (f z) ^ 2) (A x)) ∂μ
  have hgrad_cont := continuous_gradient_of_contDiff_one hf_c1
  have hint_grad : Integrable (fun A : S ↦ (idBump δ hδ).normed μ A.1 •
      A.1.adjoint (gradient (fun z ↦ (f z) ^ 2) (A.1 x))) ν :=
    integrableOn_univ.1 <| (hg_cont.smul
      ((ContinuousLinearMap.adjoint.continuous.comp continuous_subtype_val).clm_apply
        (hgrad_cont.comp ((ContinuousLinearMap.apply ℝ (Euc n) x).continuous.comp
          continuous_subtype_val)))).continuousOn.integrableOn_compact isCompact_univ
  have hint_fd : Integrable (fun A : S ↦ (idBump δ hδ).normed μ A.1 •
      fderiv ℝ (fun z ↦ (f (A.1 z)) ^ 2) x) ν := by
    have hc : Continuous (fun A : S ↦ (idBump δ hδ).normed μ A.1 •
        fderiv ℝ (fun z ↦ (f (A.1 z)) ^ 2) x) := by
      refine hg_cont.smul ?_
      have hfd_eq : ∀ A : EndEuc n, fderiv ℝ (fun z ↦ (f (A z)) ^ 2) x =
          (fderiv ℝ (fun z ↦ (f z) ^ 2) (A x)).comp A := fun A ↦
        ((hf_c1.differentiable one_ne_zero (A x)).hasFDerivAt.comp x A.hasFDerivAt).fderiv
      simp_rw [hfd_eq]
      exact (ContinuousLinearMap.compL ℝ (Euc n) (Euc n) ℝ).isBoundedBilinearMap.continuous.comp
        (((hf_c1.continuous_fderiv one_ne_zero).comp
          ((ContinuousLinearMap.apply ℝ (Euc n) x).continuous.comp continuous_subtype_val)).prodMk
          continuous_subtype_val)
    exact integrableOn_univ.1 (hc.continuousOn.integrableOn_compact isCompact_univ)
  have hG_eq : G = ∫ A : S, (idBump δ hδ).normed μ A.1 •
      A.1.adjoint (gradient (fun z ↦ (f z) ^ 2) (A.1 x)) ∂ν := by
    dsimp only [G]
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
      (fun A hA ↦ by simp [hρ_zero_out A hA]), ← integral_subtype_comap hS_meas]
  have htoDual : ∫ A : S, (idBump δ hδ).normed μ A.1 •
      fderiv ℝ (fun z ↦ (f (A.1 z)) ^ 2) x ∂ν = InnerProductSpace.toDual ℝ (Euc n) G := by
    ext h
    rw [ContinuousLinearMap.integral_apply hint_fd h, InnerProductSpace.toDual_apply_apply,
      hG_eq, real_inner_comm h]
    have hcomm := (innerSL ℝ h).integral_comp_comm hint_grad
    simp only [innerSL_apply_apply] at hcomm
    rw [← hcomm]; congr 1; ext A
    have hfd : fderiv ℝ (fun z ↦ (f (A.1 z)) ^ 2) x h =
        ⟪gradient (fun z ↦ (f z) ^ 2) (A.1 x), A.1 h⟫_ℝ := by
      have h1 : fderiv ℝ (fun z ↦ (f (A.1 z)) ^ 2) x =
          (InnerProductSpace.toDual ℝ (Euc n) (gradient (fun z ↦ (f z) ^ 2) (A.1 x))).comp A.1 :=
        ((hf_c1.differentiable one_ne_zero (A.1 x)).hasGradientAt.hasFDerivAt.comp x
          A.1.hasFDerivAt).fderiv
      rw [h1, ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    simp only [smul_apply, smul_eq_mul, hfd, inner_smul_right,
      ContinuousLinearMap.adjoint_inner_right]
    rw [real_inner_comm (A.1 h)]
  rw [htoDual] at hderiv
  exact (hasGradientAt_iff_hasFDerivAt.mpr hderiv).gradient

/-- `mollifySq` inherits the `α`-gradient-increment bound. -/
private lemma mollifySq_smooth_bound {n : ℕ} [MeasurableSpace (EndEuc n)]
    [BorelSpace (EndEuc n)] (f : Seminorm ℝ (Euc n))
    (hf_c1 : ContDiff ℝ 1 (fun x ↦ (f x) ^ 2)) {α : ℝ}
    (hsmooth : ∀ x h,
      ⟪h, gradient (fun z ↦ (f z) ^ 2) (x + h) - gradient (fun z ↦ (f z) ^ 2) x⟫_ℝ ≤
        α * (f h) ^ 2)
    (μ : Measure (EndEuc n)) [μ.IsAddHaarMeasure] (δ : ℝ) (hδ : 0 < δ) (x h : Euc n) :
    ⟪h, gradient (mollifySq f μ δ hδ) (x + h) - gradient (mollifySq f μ δ hδ) x⟫_ℝ ≤
      α * mollifySq f μ δ hδ h := by
  have hgrad := (contDiff_one_and_gradient_mollifySq f hf_c1 μ δ hδ).2
  have hgrad_cont := continuous_gradient_of_contDiff_one hf_c1
  have hint_g : ∀ y : Euc n, Integrable (fun A : EndEuc n ↦ (idBump δ hδ).normed μ A •
      A.adjoint (gradient (fun z ↦ (f z) ^ 2) (A y))) μ := fun y ↦
    ((idBump δ hδ).continuous_normed.smul
      (ContinuousLinearMap.adjoint.continuous.clm_apply
        (hgrad_cont.comp (ContinuousLinearMap.apply ℝ (Euc n) y).continuous)))
      |>.integrable_of_hasCompactSupport ((idBump δ hδ).hasCompactSupport_normed.smul_right)
  rw [hgrad (x + h), hgrad x, ← integral_sub (hint_g (x + h)) (hint_g x)]
  have hcomm := (innerSL ℝ h).integral_comp_comm ((hint_g (x + h)).sub (hint_g x))
  simp only [innerSL_apply_apply, Pi.sub_apply] at hcomm
  rw [← hcomm]
  have hintegrand : ∀ A : EndEuc n,
      ⟪h, (idBump δ hδ).normed μ A • A.adjoint (gradient (fun z ↦ (f z) ^ 2) (A (x + h))) -
        (idBump δ hδ).normed μ A • A.adjoint (gradient (fun z ↦ (f z) ^ 2) (A x))⟫_ℝ ≤
      α * ((idBump δ hδ).normed μ A * (f (A h)) ^ 2) := fun A ↦ by
    rw [← smul_sub, ← map_sub, inner_smul_right, ContinuousLinearMap.adjoint_inner_right, map_add]
    have hρ : 0 ≤ (idBump δ hδ).normed μ A := (idBump δ hδ).nonneg_normed A
    have := mul_le_mul_of_nonneg_left (hsmooth (A x) (A h)) hρ
    linarith
  exact (integral_mono ((innerSL ℝ h).integrable_comp ((hint_g (x + h)).sub (hint_g x)))
    ((integrable_mollifySq_integrand f μ δ hδ h).const_mul α) hintegrand).trans_eq
    (integral_const_mul α _)

/-- `mollifySq` is `C^∞` away from the origin. -/
private lemma contDiffOn_mollifySq_ne_zero {n : ℕ} [MeasurableSpace (EndEuc n)]
    [BorelSpace (EndEuc n)] (f : Seminorm ℝ (Euc n))
    (μ : Measure (EndEuc n)) [μ.IsAddHaarMeasure] (δ : ℝ) (hδ : 0 < δ) :
    ContDiffOn ℝ ∞ (mollifySq f μ δ hδ) {x : Euc n | x ≠ 0} := by
  intro x₀ hx₀
  have hnorm_pos : 0 < ‖x₀‖ := norm_pos_iff.mpr hx₀
  set u₀ : Euc n := ‖x₀‖⁻¹ • x₀
  have hu₀_inner : ⟪u₀, u₀⟫_ℝ = 1 := by
    rw [real_inner_self_eq_norm_sq, norm_smul, norm_inv, norm_norm,
      inv_mul_cancel₀ hnorm_pos.ne', one_pow]
  have hx₀_inner : 0 < ⟪x₀, u₀⟫_ℝ := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq]
    have : ‖x₀‖⁻¹ * ‖x₀‖ ^ 2 = ‖x₀‖ := by field_simp [hnorm_pos.ne']
    linarith
  let U : Set (Euc n) := {x : Euc n | 0 < ⟪x, u₀⟫_ℝ}
  have hU_open : IsOpen U := isOpen_lt continuous_const (continuous_id.inner continuous_const)
  obtain ⟨r', hr'_pos, hr'_sub⟩ := Metric.mem_nhds_iff.mp (hU_open.mem_nhds hx₀_inner)
  set r : ℝ := r' / 2
  have hr_pos : 0 < r := half_pos hr'_pos
  have hr_sub : Metric.closedBall x₀ r ⊆ U :=
    (Metric.closedBall_subset_ball (half_lt_self hr'_pos)).trans hr'_sub
  have hcov : ∀ x ∈ U, mollifySq f μ δ hδ x =
      |(LinearMap.det (rightCompCLM u₀ x : EndEuc n →ₗ[ℝ] EndEuc n))⁻¹| *
        ∫ B, (f (B u₀)) ^ 2 * (idBump δ hδ).normed μ (B.comp (rankOneUpdateInv u₀ x)) ∂μ := by
    intro x hxU
    have hxne : ⟪x, u₀⟫_ℝ ≠ 0 := ne_of_gt hxU
    let R : EndEuc n ≃ₗ[ℝ] EndEuc n := rightCompEquiv hu₀_inner hxne
    have hR_coe : (R : EndEuc n →ₗ[ℝ] EndEuc n) =
        (rightCompCLM u₀ x : EndEuc n →ₗ[ℝ] EndEuc n) := by ext A; rfl
    have hR_det : LinearMap.det (R : EndEuc n →ₗ[ℝ] EndEuc n) ≠ 0 :=
      (LinearEquiv.isUnit_det' R).ne_zero
    have hR_cont : Continuous (R : EndEuc n →ₗ[ℝ] EndEuc n) :=
      (R : EndEuc n →ₗ[ℝ] EndEuc n).continuous_of_finiteDimensional
    let φ : EndEuc n → ℝ := fun B ↦
      (f (B u₀)) ^ 2 * (idBump δ hδ).normed μ (B.comp (rankOneUpdateInv u₀ x))
    have hφ_cont : Continuous φ :=
      (((continuous_seminorm f).comp (ContinuousLinearMap.apply ℝ (Euc n) u₀).continuous).pow 2).mul
        ((idBump δ hδ).continuous_normed.comp
          ((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).flip
            (rankOneUpdateInv u₀ x)).continuous)
    have hcomp : ∀ A : EndEuc n,
        (idBump δ hδ).normed μ A * (f (A x)) ^ 2 = φ ((R : EndEuc n →ₗ[ℝ] EndEuc n) A) := fun A ↦ by
      dsimp only [φ, R, rightCompEquiv]
      simp only [LinearMap.coe_mk, AddHom.coe_mk, ContinuousLinearMap.comp_assoc,
        rankOneUpdate_comp_inv hu₀_inner hxne, ContinuousLinearMap.comp_id,
        ContinuousLinearMap.comp_apply, rankOneUpdate_apply_self hu₀_inner x, mul_comm]
    unfold mollifySq; simp_rw [hcomp]
    rw [← integral_map hR_cont.measurable.aemeasurable hφ_cont.aestronglyMeasurable,
      Measure.map_linearMap_addHaar_eq_smul_addHaar μ hR_det,
      integral_smul_measure, ENNReal.toReal_ofReal (abs_nonneg _), smul_eq_mul, hR_coe]
  obtain ⟨K_M, hK_M⟩ := (isCompact_closedBall x₀ r).exists_bound_of_continuousOn
    (contDiff_rankOneUpdate u₀).continuous.continuousOn
  set R₀ : ℝ := (‖ContinuousLinearMap.id ℝ (Euc n)‖ + δ) * max K_M 0 + 1
  let S : Set (EndEuc n) := Metric.closedBall 0 R₀
  have hS_meas : MeasurableSet S := measurableSet_closedBall
  have hS_comp : CompactSpace S := isCompact_iff_compactSpace.mp (isCompact_closedBall 0 R₀)
  let ν : Measure S := μ.comap ((↑) : S → EndEuc n)
  have hν_fin : IsFiniteMeasure ν :=
    ⟨by rw [comap_subtype_coe_apply hS_meas, image_univ, Subtype.range_coe]
        exact measure_closedBall_lt_top⟩
  have hsupp_in_S : ∀ x ∈ Metric.ball x₀ r, ∀ B ∉ S,
      (idBump δ hδ).normed μ (B.comp (rankOneUpdateInv u₀ x)) = 0 := by
    intro x hxB B hBS; by_contra hne
    have hxU : x ∈ U := hr_sub (Metric.ball_subset_closedBall hxB)
    have hmem : B.comp (rankOneUpdateInv u₀ x) ∈
        Metric.ball (ContinuousLinearMap.id ℝ (Euc n)) δ := by
      have : B.comp (rankOneUpdateInv u₀ x) ∈ Function.support ((idBump δ hδ).normed μ) := hne
      rwa [(idBump δ hδ).support_normed_eq] at this
    have hdist : ‖B.comp (rankOneUpdateInv u₀ x) - ContinuousLinearMap.id ℝ (Euc n)‖ < δ := by
      simpa [Metric.mem_ball, dist_eq_norm] using hmem
    have hnorm1 : ‖B.comp (rankOneUpdateInv u₀ x)‖ ≤ ‖ContinuousLinearMap.id ℝ (Euc n)‖ + δ := by
      calc ‖B.comp (rankOneUpdateInv u₀ x)‖
          = ‖ContinuousLinearMap.id ℝ (Euc n) +
              (B.comp (rankOneUpdateInv u₀ x) - ContinuousLinearMap.id ℝ (Euc n))‖ := by
                rw [add_sub_cancel]
        _ ≤ ‖ContinuousLinearMap.id ℝ (Euc n)‖ +
              ‖B.comp (rankOneUpdateInv u₀ x) - ContinuousLinearMap.id ℝ (Euc n)‖ := norm_add_le _ _
        _ ≤ ‖ContinuousLinearMap.id ℝ (Euc n)‖ + δ := by linarith
    have hB_eq : B = (B.comp (rankOneUpdateInv u₀ x)).comp (rankOneUpdate u₀ x) := by
      rw [ContinuousLinearMap.comp_assoc, rankOneUpdateInv_comp hu₀_inner (ne_of_gt hxU),
        ContinuousLinearMap.comp_id]
    have hnormB : ‖B‖ ≤ R₀ := by
      rw [hB_eq]
      calc ‖(B.comp (rankOneUpdateInv u₀ x)).comp (rankOneUpdate u₀ x)‖
          ≤ ‖B.comp (rankOneUpdateInv u₀ x)‖ * ‖rankOneUpdate u₀ x‖ :=
            ContinuousLinearMap.opNorm_comp_le _ _
        _ ≤ (‖ContinuousLinearMap.id ℝ (Euc n)‖ + δ) * max K_M 0 := by
            gcongr
            exact (hK_M x (Metric.ball_subset_closedBall hxB)).trans (le_max_left K_M 0)
        _ ≤ R₀ := by dsimp only [R₀]; linarith
    exact hBS (by simpa [S, Metric.mem_closedBall, dist_zero_right] using hnormB)
  have hfac1 : ContDiffAt ℝ ∞
      (fun x ↦ |(LinearMap.det (rightCompCLM u₀ x : EndEuc n →ₗ[ℝ] EndEuc n))⁻¹|) x₀ := by
    have hdet_cinf : ContDiff ℝ ∞
        (fun x ↦ LinearMap.det (rightCompCLM u₀ x : EndEuc n →ₗ[ℝ] EndEuc n)) := by
      let L : EndEuc n →L[ℝ] (EndEuc n →L[ℝ] EndEuc n) :=
        ((ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).flip.toLinearMap
          ).toContinuousLinearMap
      exact contDiff_det_clm.comp (L.contDiff.comp (contDiff_rankOneUpdate u₀))
    have hdet_ne : LinearMap.det (rightCompCLM u₀ x₀ : EndEuc n →ₗ[ℝ] EndEuc n) ≠ 0 := by
      let R₀' : EndEuc n ≃ₗ[ℝ] EndEuc n := rightCompEquiv hu₀_inner (ne_of_gt hx₀_inner)
      have hcoe : (R₀' : EndEuc n →ₗ[ℝ] EndEuc n) =
          (rightCompCLM u₀ x₀ : EndEuc n →ₗ[ℝ] EndEuc n) := by ext A; rfl
      rw [← hcoe]; exact (LinearEquiv.isUnit_det' R₀').ne_zero
    exact (contDiffAt_abs_inv hdet_ne).comp x₀ hdet_cinf.contDiffAt
  have hfac2 : ContDiffAt ℝ ∞
      (fun x ↦ ∫ B : S, (f (B.1 u₀)) ^ 2 •
        (idBump δ hδ).normed μ (B.1.comp (rankOneUpdateInv u₀ x)) ∂ν) x₀ := by
    have hg_cont : Continuous (fun B : S ↦ (f (B.1 u₀)) ^ 2) :=
      ((continuous_seminorm f).comp
        ((ContinuousLinearMap.apply ℝ (Euc n) u₀).continuous.comp continuous_subtype_val)).pow 2
    have hg_int : Integrable (fun B : S ↦ (f (B.1 u₀)) ^ 2) ν :=
      integrableOn_univ.1 (hg_cont.continuousOn.integrableOn_compact isCompact_univ)
    have hH : ContDiffOn ℝ ∞
        (fun p : Euc n × EndEuc n ↦ (idBump δ hδ).normed μ (p.2.comp (rankOneUpdateInv u₀ p.1)))
        (U ×ˢ Set.univ) := by
      have hminv : ContDiffOn ℝ ∞ (fun p : Euc n × EndEuc n ↦ rankOneUpdateInv u₀ p.1)
          (U ×ˢ Set.univ) :=
        (contDiffOn_rankOneUpdateInv u₀).comp contDiffOn_fst fun _ hp ↦ hp.1
      have hcompL := (ContinuousLinearMap.compL ℝ (Euc n) (Euc n) (Euc n)).isBoundedBilinearMap
      exact (idBump δ hδ).contDiff_normed.comp_contDiffOn
        (hcompL.contDiff.comp_contDiffOn (contDiffOn_snd.prodMk hminv))
    exact (TauCeti.contDiffOn_integral_smul_of_contDiffOn (μ := ν) (ι := Subtype.val)
      (F := fun p : Euc n × EndEuc n ↦
        (idBump δ hδ).normed μ (p.2.comp (rankOneUpdateInv u₀ p.1)))
      hg_int continuous_subtype_val (hU_open.prod isOpen_univ) hH
      (U := Metric.ball x₀ r) fun _ hx _ ↦
        ⟨hr_sub (Metric.ball_subset_closedBall hx), mem_univ _⟩).contDiffAt
      (Metric.ball_mem_nhds x₀ hr_pos)
  have hev : mollifySq f μ δ hδ =ᶠ[𝓝 x₀]
      fun x ↦ |(LinearMap.det (rightCompCLM u₀ x : EndEuc n →ₗ[ℝ] EndEuc n))⁻¹| *
        ∫ B : S, (f (B.1 u₀)) ^ 2 •
          (idBump δ hδ).normed μ (B.1.comp (rankOneUpdateInv u₀ x)) ∂ν := by
    filter_upwards [Metric.ball_mem_nhds x₀ hr_pos] with x hx
    rw [hcov x (hr_sub (Metric.ball_subset_closedBall hx))]; congr 1
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := S)
      (fun B hB ↦ by simp [hsupp_in_S x hx B hB]), ← integral_subtype_comap hS_meas]
    rfl
  exact ((hfac1.mul hfac2).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Uniform convergence of mollified gradients on compact sets as `δ → 0⁺`. -/
private lemma tendstoUniformlyOn_gradient_mollifySq {n : ℕ} [MeasurableSpace (EndEuc n)]
    [BorelSpace (EndEuc n)] (f : Seminorm ℝ (Euc n))
    (hf_c1 : ContDiff ℝ 1 (fun x ↦ (f x) ^ 2)) (μ : Measure (EndEuc n)) [μ.IsAddHaarMeasure]
    {δfn : ℝ → ℝ} (hδ_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 < δfn ε)
    (hδ_tendsto : Tendsto δfn (𝓝[>] 0) (𝓝 0))
    {K : Set (Euc n)} (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun ε x ↦ if h : 0 < δfn ε then gradient (mollifySq f μ (δfn ε) h) x else
        gradient (fun z ↦ (f z) ^ 2) x)
      (gradient (fun z ↦ (f z) ^ 2)) (𝓝[>] 0) K := by
  have hgrad_cont := continuous_gradient_of_contDiff_one hf_c1
  let G : EndEuc n × Euc n → Euc n := fun p ↦ p.1.adjoint (gradient (fun z ↦ (f z) ^ 2) (p.1 p.2))
  have hG_cont : Continuous G :=
    (ContinuousLinearMap.adjoint.continuous.comp continuous_fst).clm_apply
      (hgrad_cont.comp (isBoundedBilinearMap_apply (𝕜 := ℝ) (E := Euc n) (F := Euc n)).continuous)
  let L : Set (EndEuc n × Euc n) := Metric.closedBall (ContinuousLinearMap.id ℝ (Euc n)) 1 ×ˢ K
  have hG_uc : UniformContinuousOn G L :=
    ((isCompact_closedBall _ _).prod hK).uniformContinuousOn_of_continuous hG_cont.continuousOn
  rw [Metric.tendstoUniformlyOn_iff]; intro η hη
  rw [Metric.uniformContinuousOn_iff] at hG_uc
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hG_uc (η / 2) (half_pos hη)
  have hδ_small : ∀ᶠ ε in 𝓝[>] (0 : ℝ), δfn ε < min 1 δ₀ :=
    hδ_tendsto.eventually (Iio_mem_nhds (lt_min one_pos hδ₀_pos))
  filter_upwards [Ioo_mem_nhdsGT one_pos, hδ_small] with ε hε01 hδ_lt x hxK
  have hδ : 0 < δfn ε := hδ_pos ε hε01
  simp only [dite_eq_left_of_eq_true (eq_true hδ), dist_eq_norm, norm_sub_rev]
  rw [(contDiff_one_and_gradient_mollifySq f hf_c1 μ (δfn ε) hδ).2 x]
  have hint_g : Integrable (fun A : EndEuc n ↦ (idBump (δfn ε) hδ).normed μ A •
      A.adjoint (gradient (fun z ↦ (f z) ^ 2) (A x))) μ :=
    ((idBump (δfn ε) hδ).continuous_normed.smul
      (ContinuousLinearMap.adjoint.continuous.clm_apply
        (hgrad_cont.comp (ContinuousLinearMap.apply ℝ (Euc n) x).continuous)))
      |>.integrable_of_hasCompactSupport ((idBump (δfn ε) hδ).hasCompactSupport_normed.smul_right)
  have hint_c : Integrable (fun A : EndEuc n ↦
      (idBump (δfn ε) hδ).normed μ A • gradient (fun z ↦ (f z) ^ 2) x) μ :=
    ((idBump (δfn ε) hδ).integrable_normed).smul_const _
  rw [← (idBump (δfn ε) hδ).integral_normed_smul μ (gradient (fun z ↦ (f z) ^ 2) x),
    ← integral_sub hint_g hint_c]
  have hpt_le : ∀ A : EndEuc n,
      ‖(idBump (δfn ε) hδ).normed μ A • A.adjoint (gradient (fun z ↦ (f z) ^ 2) (A x)) -
        (idBump (δfn ε) hδ).normed μ A • gradient (fun z ↦ (f z) ^ 2) x‖ ≤
      (idBump (δfn ε) hδ).normed μ A * (η / 2) := fun A ↦ by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg ((idBump (δfn ε) hδ).nonneg_normed A)]
    by_cases hA : (idBump (δfn ε) hδ).normed μ A = 0
    · simp [hA]
    · have hmem : A ∈ Metric.ball (ContinuousLinearMap.id ℝ (Euc n)) (δfn ε) := by
        have : A ∈ Function.support ((idBump (δfn ε) hδ).normed μ) := hA
        rwa [(idBump (δfn ε) hδ).support_normed_eq] at this
      have hdistA : dist A (ContinuousLinearMap.id ℝ (Euc n)) < δfn ε := Metric.mem_ball.mp hmem
      have hA_L : (A, x) ∈ L :=
        ⟨Metric.mem_closedBall.mpr (hdistA.le.trans (hδ_lt.le.trans (min_le_left _ _))), hxK⟩
      have hid_L : (ContinuousLinearMap.id ℝ (Euc n), x) ∈ L :=
        ⟨Metric.mem_closedBall_self zero_le_one, hxK⟩
      have hdist_pair : dist (A, x) (ContinuousLinearMap.id ℝ (Euc n), x) < δ₀ := by
        rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]
        exact hdistA.trans (hδ_lt.trans_le (min_le_right _ _))
      have hG_close := hδ₀ (A, x) hA_L (ContinuousLinearMap.id ℝ (Euc n), x) hid_L hdist_pair
      have hG_id : G (ContinuousLinearMap.id ℝ (Euc n), x) = gradient (fun z ↦ (f z) ^ 2) x := by
        simp only [G, ContinuousLinearMap.id_apply]
        exact ext_inner_left ℝ fun w ↦ by
          rw [ContinuousLinearMap.adjoint_inner_right, ContinuousLinearMap.id_apply]
      rw [hG_id, dist_eq_norm] at hG_close
      exact mul_le_mul_of_nonneg_left hG_close.le ((idBump (δfn ε) hδ).nonneg_normed A)
  exact (norm_integral_le_integral_norm _).trans_lt <|
    (integral_mono (hint_g.sub hint_c).norm
      (((idBump (δfn ε) hδ).integrable_normed).mul_const _) hpt_le).trans_lt <| by
      rw [integral_mul_const, (idBump (δfn ε) hδ).integral_normed, one_mul]
      exact half_lt_self hη

/-- Internal version of `exists_smooth_norm_approx_family` parameterized by a Borel measurable
space on `EndEuc n`. -/
private theorem exists_smooth_norm_approx_family_aux {n : ℕ}
    [MeasurableSpace (EndEuc n)] [BorelSpace (EndEuc n)] (f : Seminorm ℝ (Euc n))
    (hf_norm : ∀ x, f x = 0 → x = 0) (hf_c1 : ContDiff ℝ 1 (fun x ↦ (f x) ^ 2)) {α : ℝ}
    (hsmooth : ∀ x h,
      ⟪h, gradient (fun z ↦ (f z) ^ 2) (x + h) - gradient (fun z ↦ (f z) ^ 2) x⟫_ℝ ≤
        α * (f h) ^ 2) :
    ∃ f_ε : ℝ → Seminorm ℝ (Euc n),
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (∀ x, f_ε ε x = 0 → x = 0) ∧
        (∀ x, (1 - ε) * f x ≤ f_ε ε x ∧ f_ε ε x ≤ (1 + ε) * f x) ∧
        ContDiff ℝ 1 (fun x ↦ (f_ε ε x) ^ 2) ∧
        ContDiffOn ℝ ∞ (fun x ↦ (f_ε ε x) ^ 2) {x | x ≠ 0} ∧
        (∀ x h, ⟪h, gradient (fun z ↦ (f_ε ε z) ^ 2) (x + h) -
            gradient (fun z ↦ (f_ε ε z) ^ 2) x⟫_ℝ ≤ α * (f_ε ε h) ^ 2) ∧
        (∀ x ≠ 0, ∀ h, 0 ≤ ⟪h, fderiv ℝ (gradient (fun z ↦ (f_ε ε z) ^ 2)) x h⟫_ℝ ∧
          ⟪h, fderiv ℝ (gradient (fun z ↦ (f_ε ε z) ^ 2)) x h⟫_ℝ ≤ α * (f_ε ε h) ^ 2)) ∧
      (∀ K : Set (Euc n), IsCompact K →
        TendstoUniformlyOn (fun ε x ↦ (f_ε ε x) ^ 2) (fun x ↦ (f x) ^ 2) (𝓝[>] 0) K ∧
        TendstoUniformlyOn (fun ε x ↦ gradient (fun z ↦ (f_ε ε z) ^ 2) x)
          (gradient (fun z ↦ (f z) ^ 2)) (𝓝[>] 0) K) := by
  let μ : Measure (EndEuc n) := (Module.finBasis ℝ (EndEuc n)).addHaar
  obtain ⟨C, hC_pos, hC⟩ := exists_seminorm_clm_bound f hf_norm
  let δfn : ℝ → ℝ := fun ε ↦ min (1 / 2) (ε / (2 * C))
  have hδ_pos : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, 0 < δfn ε := fun ε hε ↦
    lt_min (by positivity) (div_pos hε.1 (by positivity))
  have hCδ : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, C * δfn ε ≤ ε := fun ε hε ↦ by
    calc C * δfn ε ≤ C * (ε / (2 * C)) := mul_le_mul_of_nonneg_left (min_le_right _ _) hC_pos.le
      _ = ε / 2 := by field_simp [hC_pos.ne']
      _ ≤ ε := by linarith [hε.1]
  let f_ε : ℝ → Seminorm ℝ (Euc n) := fun ε ↦
    if h : 0 < δfn ε then mollifySeminorm f μ (δfn ε) h else f
  have hsq_eq : ∀ ε, ∀ h : 0 < δfn ε, (fun x ↦ (f_ε ε x) ^ 2) = mollifySq f μ (δfn ε) h := by
    intro ε h; ext x; simp only [f_ε, dite_eq_left_of_eq_true (eq_true h), mollifySeminorm_sq]
  have hbounds : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Euc n,
      (1 - ε) * f x ≤ f_ε ε x ∧ f_ε ε x ≤ (1 + ε) * f x := fun ε hε x ↦ by
    have hδ := hδ_pos ε hε
    simp only [f_ε, dite_eq_left_of_eq_true (eq_true hδ)]
    exact mollifySeminorm_bounds f μ hC_pos hC hε hδ (hCδ ε hε) x
  refine ⟨f_ε, fun ε hε ↦ ?_, fun K hK ↦ ?_⟩
  · have hδ := hδ_pos ε hε
    have hsq := hsq_eq ε hδ
    have hnorm_ε : ∀ x, f_ε ε x = 0 → x = 0 := fun x hx ↦ by
      have hlo := (hbounds ε hε x).1; rw [hx] at hlo
      exact hf_norm x (le_antisymm
        (nonpos_of_mul_nonpos_right hlo (by linarith [hε.2])) (apply_nonneg f x))
    refine ⟨hnorm_ε, hbounds ε hε,
      by rw [hsq]; exact (contDiff_one_and_gradient_mollifySq f hf_c1 μ (δfn ε) hδ).1,
      by rw [hsq]; exact contDiffOn_mollifySq_ne_zero f μ (δfn ε) hδ,
      fun x h ↦ ?_, fun x hx h ↦ ?_⟩
    · rw [hsq, show (f_ε ε h) ^ 2 = mollifySq f μ (δfn ε) hδ h from congrFun hsq h]
      exact mollifySq_smooth_bound f hf_c1 hsmooth μ (δfn ε) hδ x h
    · rw [hsq, show (f_ε ε h) ^ 2 = mollifySq f μ (δfn ε) hδ h from congrFun hsq h]
      exact hessian_bounds_of_convex_smooth (convexOn_mollifySq f μ (δfn ε) hδ)
        (mollifySq_smul f μ (δfn ε) hδ)
        (contDiff_one_and_gradient_mollifySq f hf_c1 μ (δfn ε) hδ).1
        (contDiffOn_mollifySq_ne_zero f μ (δfn ε) hδ)
        (mollifySq_smooth_bound f hf_c1 hsmooth μ (δfn ε) hδ) hx h
  · refine ⟨tendstoUniformlyOn_sq_of_mul_bounds f f_ε hbounds hK, ?_⟩
    have hδ_tendsto : Tendsto δfn (𝓝[>] 0) (𝓝 0) := by
      have hcont : ContinuousAt (fun ε : ℝ ↦ ε / (2 * C)) 0 :=
        (continuous_id.div_const (2 * C)).continuousAt
      have h0 : (0 : ℝ) / (2 * C) = 0 := zero_div _
      have ht : Tendsto (fun ε : ℝ ↦ ε / (2 * C)) (𝓝 0) (𝓝 0) := by
        simpa only [h0] using hcont.tendsto
      have hmin : Tendsto (fun ε : ℝ ↦ min (1 / 2) (ε / (2 * C))) (𝓝[>] 0) (𝓝 (min (1 / 2) 0)) :=
        (tendsto_const_nhds (x := (1 / 2 : ℝ))).min (ht.mono_left nhdsWithin_le_nhds)
      rwa [min_eq_right (by positivity : (0 : ℝ) ≤ 1 / 2)] at hmin
    refine (tendstoUniformlyOn_gradient_mollifySq f hf_c1 μ hδ_pos hδ_tendsto hK).congr ?_
    filter_upwards [Ioo_mem_nhdsGT one_pos] with ε hε x _
    have hδ := hδ_pos ε hε
    simp only [dite_eq_left_of_eq_true (eq_true hδ), hsq_eq ε hδ]

end HaarMollification

section SignFlip

/-- Coordinatewise sign-flip linear isometry equivalence on `EuclideanSpace ℝ (Fin n)`. -/
private noncomputable def signFlip {n : ℕ} (s : Fin n → Bool) : Euc n ≃ₗᵢ[ℝ] Euc n where
  toFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if s i then x.ofLp i else -(x.ofLp i)
  map_add' x y := by
    ext i; by_cases hs : s i
    · simp [hs]
    · simp only [hs, Bool.false_eq_true, ↓reduceIte, WithLp.equiv_symm_apply, PiLp.add_apply]; ring
  map_smul' c x := by ext i; by_cases hs : s i <;> simp [hs]
  invFun x := (WithLp.equiv 2 (Fin n → ℝ)).symm fun i ↦ if s i then x.ofLp i else -(x.ofLp i)
  left_inv x := by ext i; by_cases hs : s i <;> simp [hs]
  right_inv x := by ext i; by_cases hs : s i <;> simp [hs]
  norm_map' x := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by by_cases hs : s i <;> simp [hs]

private lemma signFlip_apply {n : ℕ} (s : Fin n → Bool) (x : Euc n) (i : Fin n) :
    (signFlip s x).ofLp i = if s i then x.ofLp i else -(x.ofLp i) := rfl

private lemma abs_signFlip_apply {n : ℕ} (s : Fin n → Bool) (x : Euc n) (i : Fin n) :
    |(signFlip s x).ofLp i| = |x.ofLp i| := by
  by_cases hs : s i <;> simp [signFlip_apply, hs]

private lemma signFlip_comp_signFlip {n : ℕ} (s t : Fin n → Bool) (x : Euc n) :
    signFlip s (signFlip t x) = signFlip (fun i ↦ (s i == t i)) x := by
  ext i; cases hs : s i <;> cases ht : t i <;> simp [signFlip_apply, hs, ht]

private lemma signFlip_inner_left {n : ℕ} (s : Fin n → Bool) (x y : Euc n) :
    ⟪signFlip s x, y⟫_ℝ = ⟪x, signFlip s y⟫_ℝ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact Finset.sum_congr rfl fun i _ ↦ by by_cases hs : s i <;> simp [signFlip_apply, hs]

private lemma exists_signFlip_eq_of_abs_eq {n : ℕ} {x y : Euc n}
    (habs : ∀ i, |x.ofLp i| = |y.ofLp i|) : ∃ s : Fin n → Bool, signFlip s y = x := by
  classical
  refine ⟨fun i ↦ decide (x.ofLp i = y.ofLp i), ?_⟩
  ext i; rw [signFlip_apply]
  by_cases hxy : x.ofLp i = y.ofLp i
  · simp [hxy]
  · simp only [decide_eq_false hxy, Bool.false_eq_true, ↓reduceIte]
    exact (abs_eq_abs.mp (habs i)).resolve_left hxy |>.symm

private lemma gradient_comp_signFlip {n : ℕ} {F : Euc n → ℝ}
    (hF : Differentiable ℝ F) (s : Fin n → Bool) (x : Euc n) :
    gradient (fun z ↦ F (signFlip s z)) x = signFlip s (gradient F (signFlip s x)) := by
  have h1 : HasFDerivAt (fun z ↦ F (signFlip s z))
      ((InnerProductSpace.toDual ℝ (Euc n) (gradient F (signFlip s x))).comp
        (signFlip s).toContinuousLinearMap) x :=
    (hF (signFlip s x)).hasGradientAt.hasFDerivAt.comp x
      (signFlip s).toContinuousLinearMap.hasFDerivAt
  have h2 : (InnerProductSpace.toDual ℝ (Euc n) (gradient F (signFlip s x))).comp
      (signFlip s).toContinuousLinearMap =
      InnerProductSpace.toDual ℝ (Euc n) (signFlip s (gradient F (signFlip s x))) := by
    ext v; simp only [ContinuousLinearMap.comp_apply, InnerProductSpace.toDual_apply_apply]
    exact (signFlip_inner_left s (gradient F (signFlip s x)) v).symm
  rw [h2] at h1
  exact (hasGradientAt_iff_hasFDerivAt.mpr h1).gradient

private lemma signFlip_perm_bijective {n : ℕ} (t : Fin n → Bool) :
    Function.Bijective (fun s : Fin n → Bool ↦ fun i ↦ (s i == t i)) := by
  have hinv : Function.Involutive (fun s : Fin n → Bool ↦ fun i ↦ (s i == t i)) := by
    intro s; ext i; cases h1 : s i <;> cases h2 : t i <;> simp [h1, h2]
  exact hinv.bijective

end SignFlip

end Helpers

/-- Smooth approximation of a `C¹` smooth norm on `EuclideanSpace ℝ (Fin n)`.

Given a norm `f` on `EuclideanSpace ℝ (Fin n)` whose square is `C¹` and satisfies
`⟪h, ∇(f²)(x + h) - ∇(f²)(x)⟫ ≤ α (f h)²`, there exists a family of norms `f_ε` (`ε ∈ (0, 1)`)
such that:
- `(1 - ε) f x ≤ f_ε ε x ≤ (1 + ε) f x` for all `x`;
- `(f_ε ε)²` is globally `C¹` and `C^∞` on `{x | x ≠ 0}`;
- `⟪h, ∇(f_ε ε²)(x + h) - ∇(f_ε ε²)(x)⟫ ≤ α (f_ε ε h)²` for all `x, h`;
- `0 ≤ ⟪h, D(∇(f_ε ε²))(x) h⟫ ≤ α (f_ε ε h)²` for all `x ≠ 0` and `h`;
- `(f_ε ε)² → f²` and `∇(f_ε ε²) → ∇(f²)` uniformly on compact subsets as `ε → 0⁺`. -/
theorem exists_smooth_norm_approx_family {n : ℕ}
    (f : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (hf_norm : ∀ x, f x = 0 → x = 0)
    (hf_c1 : ContDiff ℝ 1 (fun x ↦ (f x) ^ 2))
    {α : ℝ}
    (hsmooth : ∀ x h,
      ⟪h, gradient (fun z ↦ (f z) ^ 2) (x + h) - gradient (fun z ↦ (f z) ^ 2) x⟫_ℝ ≤
        α * (f h) ^ 2) :
    ∃ f_ε : ℝ → Seminorm ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (∀ x, f_ε ε x = 0 → x = 0) ∧
        (∀ x, (1 - ε) * f x ≤ f_ε ε x ∧ f_ε ε x ≤ (1 + ε) * f x) ∧
        ContDiff ℝ 1 (fun x ↦ (f_ε ε x) ^ 2) ∧
        ContDiffOn ℝ ∞ (fun x ↦ (f_ε ε x) ^ 2) {x | x ≠ 0} ∧
        (∀ x h,
          ⟪h, gradient (fun z ↦ (f_ε ε z) ^ 2) (x + h) -
            gradient (fun z ↦ (f_ε ε z) ^ 2) x⟫_ℝ ≤ α * (f_ε ε h) ^ 2) ∧
        (∀ x ≠ 0, ∀ h,
          0 ≤ ⟪h, fderiv ℝ (gradient (fun z ↦ (f_ε ε z) ^ 2)) x h⟫_ℝ ∧
          ⟪h, fderiv ℝ (gradient (fun z ↦ (f_ε ε z) ^ 2)) x h⟫_ℝ ≤ α * (f_ε ε h) ^ 2)) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        TendstoUniformlyOn (fun ε x ↦ (f_ε ε x) ^ 2) (fun x ↦ (f x) ^ 2) (𝓝[>] 0) K ∧
        TendstoUniformlyOn (fun ε x ↦ gradient (fun z ↦ (f_ε ε z) ^ 2) x)
          (gradient (fun z ↦ (f z) ^ 2)) (𝓝[>] 0) K) :=
  @exists_smooth_norm_approx_family_aux n (borel (EndEuc n)) ⟨rfl⟩ f hf_norm hf_c1 α hsmooth

/-- Smooth approximation of an absolute `C¹` smooth norm on `EuclideanSpace ℝ (Fin n)`.

Under the hypotheses of `PaperLib.NormedSpace.exists_smooth_norm_approx_family`, if `f` is
additionally an absolute norm (invariant under coordinatewise sign flips), then the approximating
norms `f_ε` can also be chosen to be absolute norms. -/
theorem exists_abs_smooth_norm_approx_family {n : ℕ}
    (f : Seminorm ℝ (EuclideanSpace ℝ (Fin n)))
    (hf_norm : ∀ x, f x = 0 → x = 0)
    (hf_c1 : ContDiff ℝ 1 (fun x ↦ (f x) ^ 2))
    {α : ℝ}
    (hsmooth : ∀ x h,
      ⟪h, gradient (fun z ↦ (f z) ^ 2) (x + h) - gradient (fun z ↦ (f z) ^ 2) x⟫_ℝ ≤
        α * (f h) ^ 2)
    (habs : ∀ x y : EuclideanSpace ℝ (Fin n),
      (∀ i, |x.ofLp i| = |y.ofLp i|) → f x = f y) :
    ∃ f_ε : ℝ → Seminorm ℝ (EuclideanSpace ℝ (Fin n)),
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (∀ x, f_ε ε x = 0 → x = 0) ∧
        (∀ x, (1 - ε) * f x ≤ f_ε ε x ∧ f_ε ε x ≤ (1 + ε) * f x) ∧
        ContDiff ℝ 1 (fun x ↦ (f_ε ε x) ^ 2) ∧
        ContDiffOn ℝ ∞ (fun x ↦ (f_ε ε x) ^ 2) {x | x ≠ 0} ∧
        (∀ x h,
          ⟪h, gradient (fun z ↦ (f_ε ε z) ^ 2) (x + h) -
            gradient (fun z ↦ (f_ε ε z) ^ 2) x⟫_ℝ ≤ α * (f_ε ε h) ^ 2) ∧
        (∀ x ≠ 0, ∀ h,
          0 ≤ ⟪h, fderiv ℝ (gradient (fun z ↦ (f_ε ε z) ^ 2)) x h⟫_ℝ ∧
          ⟪h, fderiv ℝ (gradient (fun z ↦ (f_ε ε z) ^ 2)) x h⟫_ℝ ≤ α * (f_ε ε h) ^ 2) ∧
        (∀ x y : EuclideanSpace ℝ (Fin n),
          (∀ i, |x.ofLp i| = |y.ofLp i|) → f_ε ε x = f_ε ε y)) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin n)), IsCompact K →
        TendstoUniformlyOn (fun ε x ↦ (f_ε ε x) ^ 2) (fun x ↦ (f x) ^ 2) (𝓝[>] 0) K ∧
        TendstoUniformlyOn (fun ε x ↦ gradient (fun z ↦ (f_ε ε z) ^ 2) x)
          (gradient (fun z ↦ (f z) ^ 2)) (𝓝[>] 0) K) := by
  obtain ⟨g_ε, hg_prop, hg_unif⟩ := exists_smooth_norm_approx_family f hf_norm hf_c1 hsmooth
  let w : ℝ := (2 : ℝ)⁻¹ ^ n
  have hw_pos : 0 < w := by positivity
  have hw_card : w * (Fintype.card (Fin n → Bool) : ℝ) = 1 := by
    have hcard : (Fintype.card (Fin n → Bool) : ℝ) = (2 : ℝ) ^ n := by
      simp [Fintype.card_pi, Fintype.card_bool]
    rw [hcard]; dsimp only [w]; rw [← mul_pow]; norm_num
  let Q : ℝ → Euc n → ℝ := fun ε x ↦ w * ∑ s : Fin n → Bool, (g_ε ε (signFlip s x)) ^ 2
  have hQ_nonneg : ∀ ε x, 0 ≤ Q ε x := fun ε x ↦
    mul_nonneg hw_pos.le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hQ_smul : ∀ ε (c : ℝ) (x : Euc n), Q ε (c • x) = c ^ 2 * Q ε x := fun ε c x ↦ by
    dsimp only [Q]
    have hsum : ∀ s : Fin n → Bool,
        (g_ε ε (signFlip s (c • x))) ^ 2 = c ^ 2 * (g_ε ε (signFlip s x)) ^ 2 := fun s ↦ by
      rw [map_smul, map_smul_eq_mul, Real.norm_eq_abs, mul_pow, sq_abs]
    simp_rw [hsum, ← Finset.mul_sum]; ring
  have hQ_conv : ∀ ε, ConvexOn ℝ Set.univ (Q ε) := fun ε ↦ by
    refine ConvexOn.smul hw_pos.le ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun s _ ↦
      (convexOn_seminorm_sq_comp (g_ε ε) (signFlip s).toContinuousLinearMap).2
        (mem_univ x) (mem_univ y) ha hb hab
  let f_ε : ℝ → Seminorm ℝ (Euc n) := fun ε ↦
    TauCeti.squareRootSeminorm (Q ε) (hQ_conv ε) (hQ_smul ε)
  have hf_sq : ∀ ε, (fun x ↦ (f_ε ε x) ^ 2) = Q ε := fun ε ↦ by
    ext x; simp only [f_ε, TauCeti.squareRootSeminorm_apply]; exact Real.sq_sqrt (hQ_nonneg ε x)
  have hf_bounds : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Euc n,
      (1 - ε) * f x ≤ f_ε ε x ∧ f_ε ε x ≤ (1 + ε) * f x := fun ε hε x ↦ by
    have hterm : ∀ s : Fin n → Bool,
        ((1 - ε) * f x) ^ 2 ≤ (g_ε ε (signFlip s x)) ^ 2 ∧
        (g_ε ε (signFlip s x)) ^ 2 ≤ ((1 + ε) * f x) ^ 2 := fun s ↦ by
      obtain ⟨hlo, hhi⟩ := (hg_prop ε hε).2.1 (signFlip s x)
      rw [habs (signFlip s x) x (abs_signFlip_apply s x)] at hlo hhi
      exact ⟨pow_le_pow_left₀ (mul_nonneg (by linarith [hε.2]) (apply_nonneg f x)) hlo 2,
        pow_le_pow_left₀ (apply_nonneg _ _) hhi 2⟩
    have hQ_lo : ((1 - ε) * f x) ^ 2 ≤ Q ε x := by
      calc ((1 - ε) * f x) ^ 2 = w * ∑ _s : Fin n → Bool, ((1 - ε) * f x) ^ 2 := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hw_card, one_mul]
        _ ≤ Q ε x := mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ (hterm s).1) hw_pos.le
    have hQ_hi : Q ε x ≤ ((1 + ε) * f x) ^ 2 := by
      calc Q ε x ≤ w * ∑ _s : Fin n → Bool, ((1 + ε) * f x) ^ 2 :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ ↦ (hterm s).2) hw_pos.le
        _ = ((1 + ε) * f x) ^ 2 := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hw_card, one_mul]
    simp only [f_ε, TauCeti.squareRootSeminorm_apply]
    exact ⟨by rw [← Real.sqrt_sq (mul_nonneg (by linarith [hε.2]) (apply_nonneg f x))]
              exact Real.sqrt_le_sqrt hQ_lo,
      Real.sqrt_le_iff.mpr ⟨mul_nonneg (by linarith [hε.1]) (apply_nonneg f x), hQ_hi⟩⟩
  have hQ_grad : ∀ ε ∈ Set.Ioo (0 : ℝ) 1, ∀ x : Euc n, gradient (Q ε) x =
      w • ∑ s : Fin n → Bool, signFlip s (gradient (fun z ↦ (g_ε ε z) ^ 2) (signFlip s x)) := by
    intro ε hε x
    have hgd : Differentiable ℝ (fun z ↦ (g_ε ε z) ^ 2) :=
      (hg_prop ε hε).2.2.1.differentiable one_ne_zero
    have hterm_g : ∀ s : Fin n → Bool,
        HasGradientAt (fun z ↦ (g_ε ε (signFlip s z)) ^ 2)
          (signFlip s (gradient (fun z ↦ (g_ε ε z) ^ 2) (signFlip s x))) x := fun s ↦ by
      rw [← gradient_comp_signFlip hgd s x]
      exact ((hgd (signFlip s x)).comp x
        (signFlip s).toContinuousLinearMap.differentiableAt).hasGradientAt
    have hfd := HasFDerivAt.sum fun s (_ : s ∈ Finset.univ) ↦ (hterm_g s).hasFDerivAt
    rw [← map_sum (InnerProductSpace.toDual ℝ (Euc n)),
      show (∑ i : Fin n → Bool, fun z : Euc n ↦ (g_ε ε (signFlip i z)) ^ 2) =
        fun z : Euc n ↦ ∑ s : Fin n → Bool, (g_ε ε (signFlip s z)) ^ 2 from by
        ext z; exact Finset.sum_apply z _ _] at hfd
    have hfd_w := (hasGradientAt_iff_hasFDerivAt.mpr hfd).hasFDerivAt.const_mul w
    rw [← map_smul (InnerProductSpace.toDual ℝ (Euc n))] at hfd_w
    exact (hasGradientAt_iff_hasFDerivAt.mpr hfd_w).gradient
  refine ⟨f_ε, fun ε hε ↦ ?_, fun K hK ↦ ?_⟩
  · obtain ⟨_, _, hgc1, hgcinf, hgsmooth, _⟩ := hg_prop ε hε
    have hnorm_ε : ∀ x, f_ε ε x = 0 → x = 0 := fun x hx ↦ by
      have hlo := (hf_bounds ε hε x).1; rw [hx] at hlo
      exact hf_norm x (le_antisymm
        (nonpos_of_mul_nonpos_right hlo (by linarith [hε.2])) (apply_nonneg f x))
    have hc1_ε : ContDiff ℝ 1 (fun x ↦ (f_ε ε x) ^ 2) := by
      rw [hf_sq ε]
      exact contDiff_const.mul (ContDiff.sum fun s _ ↦
        hgc1.comp (signFlip s).toContinuousLinearMap.contDiff)
    have hcinf_ε : ContDiffOn ℝ ∞ (fun x ↦ (f_ε ε x) ^ 2) {x | x ≠ 0} := by
      rw [hf_sq ε]
      exact contDiffOn_const.mul (ContDiffOn.sum fun s _ ↦
        hgcinf.comp (signFlip s).toContinuousLinearMap.contDiff.contDiffOn fun _ hx h0 ↦
          hx ((signFlip s).injective (by simpa using h0)))
    have hsmooth_ε : ∀ x h,
        ⟪h, gradient (fun z ↦ (f_ε ε z) ^ 2) (x + h) -
          gradient (fun z ↦ (f_ε ε z) ^ 2) x⟫_ℝ ≤ α * (f_ε ε h) ^ 2 := by
      intro x h
      rw [hf_sq ε, show (f_ε ε h) ^ 2 = Q ε h from congrFun (hf_sq ε) h,
        hQ_grad ε hε (x + h), hQ_grad ε hε x, ← smul_sub, ← Finset.sum_sub_distrib,
        inner_smul_right, inner_sum]
      have hle : ∑ s : Fin n → Bool,
          ⟪h, signFlip s (gradient (fun z ↦ (g_ε ε z) ^ 2) (signFlip s (x + h))) -
            signFlip s (gradient (fun z ↦ (g_ε ε z) ^ 2) (signFlip s x))⟫_ℝ ≤
          ∑ s : Fin n → Bool, α * (g_ε ε (signFlip s h)) ^ 2 :=
        Finset.sum_le_sum fun s _ ↦ by
          rw [← map_sub, ← signFlip_inner_left, map_add]
          exact hgsmooth (signFlip s x) (signFlip s h)
      exact (mul_le_mul_of_nonneg_left hle hw_pos.le).trans_eq <| by
        rw [← Finset.mul_sum]; dsimp only [Q]; ring
    have hhess_ε : ∀ x ≠ 0, ∀ h,
        0 ≤ ⟪h, fderiv ℝ (gradient (fun z ↦ (f_ε ε z) ^ 2)) x h⟫_ℝ ∧
        ⟪h, fderiv ℝ (gradient (fun z ↦ (f_ε ε z) ^ 2)) x h⟫_ℝ ≤ α * (f_ε ε h) ^ 2 := by
      intro x hx h
      rw [hf_sq ε, show (f_ε ε h) ^ 2 = Q ε h from congrFun (hf_sq ε) h]
      exact hessian_bounds_of_convex_smooth (hQ_conv ε) (hQ_smul ε)
        (by rw [← hf_sq ε]; exact hc1_ε) (by rw [← hf_sq ε]; exact hcinf_ε)
        (fun y v ↦ by
          rw [← show (f_ε ε v) ^ 2 = Q ε v from congrFun (hf_sq ε) v, ← hf_sq ε]
          exact hsmooth_ε y v) hx h
    have habs_ε : ∀ x y : Euc n, (∀ i, |x.ofLp i| = |y.ofLp i|) → f_ε ε x = f_ε ε y := by
      intro x y hxy
      obtain ⟨t, rfl⟩ := exists_signFlip_eq_of_abs_eq hxy
      simp only [f_ε, TauCeti.squareRootSeminorm_apply]; congr 1; dsimp only [Q]; congr 1
      simp_rw [signFlip_comp_signFlip]
      exact Fintype.sum_bijective (fun s : Fin n → Bool ↦ fun i ↦ (s i == t i))
        (signFlip_perm_bijective t) _ _ fun _ ↦ rfl
    exact ⟨hnorm_ε, hf_bounds ε hε, hc1_ε, hcinf_ε, hsmooth_ε, hhess_ε, habs_ε⟩
  · refine ⟨tendstoUniformlyOn_sq_of_mul_bounds f f_ε hf_bounds hK, ?_⟩
    have hf_diff : Differentiable ℝ (fun z ↦ (f z) ^ 2) := hf_c1.differentiable one_ne_zero
    have hf_grad_inv : ∀ (s : Fin n → Bool) (x : Euc n),
        signFlip s (gradient (fun z ↦ (f z) ^ 2) (signFlip s x)) =
          gradient (fun z ↦ (f z) ^ 2) x := fun s x ↦ by
      rw [← gradient_comp_signFlip hf_diff s x,
        show (fun z ↦ (f (signFlip s z)) ^ 2) = fun z ↦ (f z) ^ 2 from by
          ext z; exact congrArg (· ^ 2) (habs (signFlip s z) z (abs_signFlip_apply s z))]
    have hterm_unif : ∀ s : Fin n → Bool,
        TendstoUniformlyOn
          (fun ε x ↦ signFlip s (gradient (fun z ↦ (g_ε ε z) ^ 2) (signFlip s x)))
          (fun x ↦ gradient (fun z ↦ (f z) ^ 2) x) (𝓝[>] 0) K := fun s ↦ by
      have hgu := (hg_unif (signFlip s '' K) (hK.image (signFlip s).continuous)).2
      rw [Metric.tendstoUniformlyOn_iff] at hgu ⊢
      intro η hη
      filter_upwards [hgu η hη] with ε hε x hx
      rw [← hf_grad_inv s x, LinearIsometryEquiv.dist_map]
      exact hε (signFlip s x) (mem_image_of_mem _ hx)
    rw [Metric.tendstoUniformlyOn_iff]; intro η hη
    have hfin : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ s : Fin n → Bool, ∀ x ∈ K,
        dist (gradient (fun z ↦ (f z) ^ 2) x)
          (signFlip s (gradient (fun z ↦ (g_ε ε z) ^ 2) (signFlip s x))) < η := by
      rw [Filter.eventually_all]
      exact fun s ↦ (Metric.tendstoUniformlyOn_iff.mp (hterm_unif s)) η hη
    filter_upwards [Ioo_mem_nhdsGT one_pos, hfin] with ε hε hclose x hxK
    rw [hf_sq ε, hQ_grad ε hε x, dist_eq_norm]
    have hgrad_avg : gradient (fun z ↦ (f z) ^ 2) x =
        w • ∑ _s : Fin n → Bool, gradient (fun z ↦ (f z) ^ 2) x := by
      rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, hw_card,
        one_smul]
    rw [hgrad_avg, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, Real.norm_eq_abs,
      abs_of_pos hw_pos]
    calc w * ‖∑ s : Fin n → Bool, (gradient (fun z ↦ (f z) ^ 2) x -
            signFlip s (gradient (fun z ↦ (g_ε ε z) ^ 2) (signFlip s x)))‖
        ≤ w * ∑ s : Fin n → Bool, ‖gradient (fun z ↦ (f z) ^ 2) x -
            signFlip s (gradient (fun z ↦ (g_ε ε z) ^ 2) (signFlip s x))‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le _ _) hw_pos.le
      _ < w * ∑ _s : Fin n → Bool, η :=
          mul_lt_mul_of_pos_left (Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun s _ ↦ by
            simpa [dist_eq_norm] using hclose s x hxK) hw_pos
      _ = η := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, hw_card, one_mul]

/-- Concrete witness for `PaperLib.NormedSpace.exists_abs_smooth_norm_approx_family` on
`EuclideanSpace ℝ (Fin 2)` with the standard Euclidean norm and smoothness constant `α = 2`. -/
theorem exists_abs_smooth_norm_approx_family_euclidean_two :
    ∃ f_ε : ℝ → Seminorm ℝ (EuclideanSpace ℝ (Fin 2)),
      (∀ ε ∈ Set.Ioo (0 : ℝ) 1,
        (∀ x, f_ε ε x = 0 → x = 0) ∧
        (∀ x, (1 - ε) * normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) x ≤ f_ε ε x ∧
          f_ε ε x ≤ (1 + ε) * normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) x) ∧
        ContDiff ℝ 1 (fun x ↦ (f_ε ε x) ^ 2) ∧
        ContDiffOn ℝ ∞ (fun x ↦ (f_ε ε x) ^ 2) {x | x ≠ 0} ∧
        (∀ x h,
          ⟪h, gradient (fun z ↦ (f_ε ε z) ^ 2) (x + h) -
            gradient (fun z ↦ (f_ε ε z) ^ 2) x⟫_ℝ ≤
            2 * (f_ε ε h) ^ 2) ∧
        (∀ x ≠ 0, ∀ h,
          0 ≤ ⟪h, fderiv ℝ (gradient (fun z ↦ (f_ε ε z) ^ 2)) x h⟫_ℝ ∧
          ⟪h, fderiv ℝ (gradient (fun z ↦ (f_ε ε z) ^ 2)) x h⟫_ℝ ≤ 2 * (f_ε ε h) ^ 2) ∧
        (∀ x y : EuclideanSpace ℝ (Fin 2),
          (∀ i, |x.ofLp i| = |y.ofLp i|) → f_ε ε x = f_ε ε y)) ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K →
        TendstoUniformlyOn (fun ε x ↦ (f_ε ε x) ^ 2)
          (fun x ↦ (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) x) ^ 2) (𝓝[>] 0) K ∧
        TendstoUniformlyOn (fun ε x ↦ gradient (fun z ↦ (f_ε ε z) ^ 2) x)
          (gradient (fun z ↦ (normSeminorm ℝ (EuclideanSpace ℝ (Fin 2)) z) ^ 2)) (𝓝[>] 0) K) := by
  let f := normSeminorm ℝ (EuclideanSpace ℝ (Fin 2))
  have hsq : (fun x : EuclideanSpace ℝ (Fin 2) ↦ (f x) ^ 2) = fun x ↦ ⟪x, x⟫_ℝ := by
    ext x; simp [f]
  have hf_c1 : ContDiff ℝ 1 (fun x ↦ (f x) ^ 2) := by
    rw [hsq]; exact (contDiff_id.inner ℝ contDiff_id).of_le le_top
  have hgrad : ∀ x : EuclideanSpace ℝ (Fin 2),
      gradient (fun z ↦ (f z) ^ 2) x = (2 : ℝ) • x := fun x ↦ by
    rw [hsq]
    have h1 := (hasFDerivAt_id x).inner ℝ (hasFDerivAt_id x)
    have h2 : fderivInnerCLM ℝ (x, x) ∘L
        (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).prod
          (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) =
        InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((2 : ℝ) • x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply,
        InnerProductSpace.toDual_apply_apply, real_inner_comm x v, inner_smul_left,
        RCLike.conj_to_real]
      ring
    exact (hasGradientAt_iff_hasFDerivAt.mpr (by simpa only [id_eq, h2] using h1)).gradient
  refine exists_abs_smooth_norm_approx_family f (fun x hx ↦ norm_eq_zero.mp hx) hf_c1 (α := 2)
    (fun x h ↦ ?_) (fun x y hxy ↦ ?_)
  · rw [hgrad (x + h), hgrad x, ← smul_sub, add_sub_cancel_left, inner_smul_right,
      real_inner_self_eq_norm_sq]
    simp [f]
  · simp only [f, coe_normSeminorm, EuclideanSpace.norm_eq]; congr 1
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Real.norm_eq_abs, Real.norm_eq_abs, hxy i]

end PaperLib.NormedSpace
