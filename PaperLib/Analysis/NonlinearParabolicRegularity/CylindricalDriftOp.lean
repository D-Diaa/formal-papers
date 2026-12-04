/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.NonlinearParabolicRegularity.ChartTransfer
public import PaperLib.Analysis.ParabolicCauchyRegularity.CauchyIsomorphism
public import TauCeti.Analysis.PDE.Parabolic.Holder.CompSpatial

import PaperLib.Analysis.Calculus.CompactSupportLipschitz

/-!
# Cylindrical Drift Operator, Boundary Conditions, and Reflection Symmetry

This module provides the global cylindrical drift extension, canonical cylindrical parabolic
operator, homogeneous lateral Neumann boundary condition, and reflection-invariance infrastructure
on smooth cylinders `ℝ × Ω` with `Ω ⊆ ℝⁿ⁻¹` (`n ≥ 2`).

## Main declarations

* `PaperLib.Analysis.NonlinearParabolicRegularity.slabSpatialMap_slabMk`: pointwise evaluation of
  `TauCeti.PDE.slabSpatialMap` on `slabMk`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.crossUnity`: smooth compactly supported
  cross-sectional partition-of-unity sum from a `FermiAtlas`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.cylDriftExt`: compactly supported `C¹` global
  extension of a vector field `k` agreeing with `k` on `{|x₁| ≤ R + 1} ∩ (ℝ × closure Ω)`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.cylDriftField`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.cylParabolicOpL`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.exists_cylChartDriftHolder`: Hölder drift
  coefficients, canonical cylindrical parabolic operator `∂ₜ - Δ + ⟪k, ∇·⟫ + Λ`, and
  slab-independent chart-drift Hölder lifts for any `α ≤ 1`.
* `PaperLib.Analysis.NonlinearParabolicRegularity.HasHomogLateralNeumann`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.hasHomogLateralNeumann_axialCoord`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.not_hasHomogLateralNeumann_crossCoord_unitBall`,
  `PaperLib.Analysis.NonlinearParabolicRegularity.compSpatialL_reflect_eq_self_of_even_cauchy`:
  homogeneous lateral Neumann boundary condition with positive and negative witnesses, and
  reflection-invariance for chart Cauchy solvers.
-/

public section
noncomputable section

open Filter Set Topology Metric InnerProductSpace TauCeti TauCeti.PDE
open ParabolicSpaceTime ParabolicC2HolderSpace PaperLib.Analysis.Calculus
open scoped ContDiff NNReal ENNReal BoundedContinuousFunction Laplacian

namespace PaperLib.Analysis.NonlinearParabolicRegularity

/-! ### Spatial slab maps and cross-sectional partition of unity -/

section SlabAndCrossUnity

/-- Pointwise evaluation of `slabSpatialMap` on `slabMk`. -/
@[simp]
theorem slabSpatialMap_slabMk {E : Type*}
    (Φ : E → E) {a b : ℝ} (x : E) (t : Icc a b) :
    slabSpatialMap Φ (slabMk x t) = slabMk (Φ x) t := by
  apply Subtype.ext
  ext
  · rw [space_slabSpatialMap, space_slabMk, space_slabMk]
  · rw [time_slabSpatialMap, time_slabMk, time_slabMk]

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

/-- Sum of the interior and boundary partition-of-unity cutoffs of `A`, equal to `1` on
`closure Ω` with compact support. -/
def crossUnity {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (y : EuclideanSpace ℝ (Fin (n - 1))) : ℝ :=
  A.chi0 y + ∑ m : Fin A.numCharts, A.chi m y

/-- Pointwise expansion of `crossUnity A` as the sum of the interior and boundary cutoffs. -/
@[simp]
theorem crossUnity_apply {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (y : EuclideanSpace ℝ (Fin (n - 1))) :
    crossUnity A y = A.chi0 y + ∑ m : Fin A.numCharts, A.chi m y := by
  rw [crossUnity]

/-- The partition-of-unity sum `crossUnity A` equals `1` everywhere on `closure Ω`. -/
theorem crossUnity_eq_one_on_closure {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {y : EuclideanSpace ℝ (Fin (n - 1))} (hy : y ∈ closure Ω) :
    crossUnity A y = 1 :=
  A.sum_eq_one_on_closure hy

/-- The partition-of-unity sum `crossUnity A` is globally smooth. -/
theorem contDiff_crossUnity {hd : 0 < n - 1} (A : FermiAtlas hd Ω) :
    ContDiff ℝ ∞ (crossUnity A) :=
  A.contDiff_chi0.add (ContDiff.sum fun m _ ↦ A.contDiff_chi m)

/-- The partition-of-unity sum `crossUnity A` has compact support. -/
theorem hasCompactSupport_crossUnity {hd : 0 < n - 1} (A : FermiAtlas hd Ω) :
    HasCompactSupport (crossUnity A) := by
  have hfun : crossUnity A = A.chi0 + ∑ m : Fin A.numCharts, A.chi m := by
    ext y; simp
  rw [hfun]
  exact A.hasCompactSupport_chi0.add
    (HasCompactSupport.finset_sum fun m _ ↦ A.hasCompactSupport_chi m)

end SlabAndCrossUnity

/-! ### Global cylindrical drift extension and canonical parabolic operator -/

section CylindricalOperatorExtension

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

/-- Compactly supported global cutoff extension of a vector field `k` along the cylinder with
axial cutoff radius `R ≥ 0`, agreeing with `k` on `{|axialCoord x| ≤ R + 1} ∩ (ℝ × closure Ω)`. -/
def cylDriftExt {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  let b : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  (crossUnity A (cylCrossProj x) * b (axialCoord x)) • k x

/-- On the truncated cylinder where `cylCrossProj x ∈ closure Ω` and `|axialCoord x| ≤ R + 1`,
the cutoff extension `cylDriftExt A k hR` agrees pointwise with `k`. -/
theorem cylDriftExt_eq_of_abs_axialCoord_le {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) {R : ℝ} (hR : 0 ≤ R)
    {x : EuclideanSpace ℝ (Fin n)} (hx_cross : cylCrossProj x ∈ closure Ω)
    (hx_ax : |axialCoord x| ≤ R + 1) :
    cylDriftExt A k hR x = k x := by
  unfold cylDriftExt
  dsimp only
  let b : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hb : b (axialCoord x) = 1 := by
    refine b.one_of_mem_closedBall ?_
    rwa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs]
  rw [crossUnity_eq_one_on_closure A hx_cross, hb, one_mul, one_smul]

/-- If `k` vanishes on `closure (cylDomain Ω) ∩ {R < |axialCoord x|}`, then `cylDriftExt A k hR`
agrees with `k` everywhere on `closure (cylDomain Ω)`. -/
theorem cylDriftExt_eq_on_closure (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} {R : ℝ} (hR : 0 ≤ R)
    (hk_supp : ∀ x ∈ closure (cylDomain Ω), R < |axialCoord x| → k x = 0)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ closure (cylDomain Ω)) :
    cylDriftExt A k hR x = k x := by
  by_cases hax : R < |axialCoord x|
  · unfold cylDriftExt
    dsimp only
    rw [hk_supp x hx hax, smul_zero]
  · push Not at hax
    have hx_cl : cylCrossProj x ∈ closure Ω := by rwa [closure_cylDomain hn] at hx
    exact cylDriftExt_eq_of_abs_axialCoord_le A k hR hx_cl (by linarith)

/-- Each negated coordinate of `cylDriftExt A k hR` is globally `C¹` when `k` is `C¹`. -/
theorem contDiff_neg_cylDriftExt_coord (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R) (i : Fin n) :
    ContDiff ℝ 1 (fun x ↦ -(cylDriftExt A k hR x i)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  have hcut : ContDiff ℝ 1 (fun x : EuclideanSpace ℝ (Fin n) ↦
      crossUnity A (cylCrossProj x) * b (axialCoord x)) := by
    have h1 : ContDiff ℝ ∞
        (fun x : EuclideanSpace ℝ (Fin n) ↦ crossUnity A (cylCrossProj x)) := by
      have h : (fun x : EuclideanSpace ℝ (Fin n) ↦ crossUnity A (cylCrossProj x)) =
          crossUnity A ∘ (bhmCrossProjCLM hn) := by ext x; simp
      rw [h]
      exact (contDiff_crossUnity A).comp (bhmCrossProjCLM hn).contDiff
    have h2 : ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin n) ↦ b (axialCoord x)) := by
      have h : (fun x : EuclideanSpace ℝ (Fin n) ↦ b (axialCoord x)) =
          (b : ℝ → ℝ) ∘ (axialCoordCLM hn) := by ext x; simp
      rw [h]
      exact b.contDiff.comp (axialCoordCLM hn).contDiff
    exact (h1.mul h2).of_le (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))
  have hk_i : ContDiff ℝ 1 (fun x ↦ k x i) := by
    have hproj : (fun x ↦ k x i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ k := rfl
    rw [hproj]
    exact ((EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.of_le
      (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞))).comp hk
  have heq : (fun x ↦ -(cylDriftExt A k hR x i)) =
      fun x ↦ -((crossUnity A (cylCrossProj x) * b (axialCoord x)) * k x i) := by
    ext x; simp [cylDriftExt, b]
  rw [heq]
  exact (hcut.mul hk_i).neg

/-- Each negated coordinate of `cylDriftExt A k hR` has compact support. -/
theorem hasCompactSupport_neg_cylDriftExt_coord (hn : 0 < n) {hd : 0 < n - 1}
    (A : FermiAtlas hd Ω) (k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    {R : ℝ} (hR : 0 ≤ R) (i : Fin n) :
    HasCompactSupport (fun x ↦ -(cylDriftExt A k hR x i)) := by
  let b : ContDiffBump (0 : ℝ) := ⟨R + 1, R + 2, by linarith, by linarith⟩
  let K : Set (EuclideanSpace ℝ (Fin n)) :=
    (cylSplitEquiv hn).symm '' (tsupport (crossUnity A) ×ˢ tsupport (b : ℝ → ℝ))
  have hK : IsCompact K :=
    ((hasCompactSupport_crossUnity A).prod b.hasCompactSupport).image
      (cylSplitEquiv hn).symm.continuous
  refine HasCompactSupport.of_support_subset_isCompact hK fun x hx ↦ ?_
  have hne : crossUnity A (cylCrossProj x) * b (axialCoord x) ≠ 0 := by
    intro h0
    apply hx
    have hzero : cylDriftExt A k hR x = 0 := by
      change (crossUnity A (cylCrossProj x) * b (axialCoord x)) • k x = 0
      rw [h0, zero_smul]
    simp [hzero]
  have h1 : cylCrossProj x ∈ tsupport (crossUnity A) :=
    subset_tsupport _ (left_ne_zero_of_mul hne)
  have h2 : axialCoord x ∈ tsupport (b : ℝ → ℝ) :=
    subset_tsupport _ (right_ne_zero_of_mul hne)
  refine ⟨(cylCrossProj x, axialCoord x), ⟨h1, h2⟩, ?_⟩
  rw [cylSplitEquiv_symm_apply, cylCoordInsert_cylCrossProj_axialCoord hn]

/-- Canonical `HolderSpace α` first-order drift coefficient `-cylDriftExt A k hR` on any closed
parabolic slab `[t₀, t₁]` (`α ≤ 1`), with slab- and `α`-independent norm bound. -/
def cylDriftField (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R)
    {α : ℝ≥0} (hα : α ≤ 1) (t₀ t₁ : ℝ) (i : Fin n) :
    HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
  let h := exists_bounded_lip_of_contDiff1_compactSupport
    (contDiff_neg_cylDriftExt_coord hn A hk hR i)
    (hasCompactSupport_neg_cylDriftExt_coord hn A k hR i)
  slabHolderOfBoundedLip hα
    h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.1 h.choose_spec.choose_spec.2.2

/-- Pointwise evaluation of the `HolderSpace α` drift field `cylDriftField`. -/
@[simp]
theorem cylDriftField_apply (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R)
    {α : ℝ≥0} (hα : α ≤ 1) (t₀ t₁ : ℝ) (i : Fin n)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) :
    cylDriftField hn A hk hR hα t₀ t₁ i p =
      -(cylDriftExt A k hR (p : ParabolicSpaceTime _).space i) := by
  simp [cylDriftField]

/-- Slab- and `α`-independent `HolderSpace α` norm bound on `cylDriftField`. -/
theorem exists_norm_cylDriftField_le (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R) :
    ∃ K_k : ℝ, 0 ≤ K_k ∧ ∀ {α : ℝ≥0} (hα : α ≤ 1) {t₀ t₁ : ℝ} (i : Fin n),
      ‖cylDriftField hn A hk hR hα t₀ t₁ i‖ ≤ K_k := by
  let bound : Fin n → ℝ := fun i ↦
    let h := exists_bounded_lip_of_contDiff1_compactSupport
      (contDiff_neg_cylDriftExt_coord hn A hk hR i)
      (hasCompactSupport_neg_cylDriftExt_coord hn A k hR i)
    h.choose + max (h.choose_spec.choose : ℝ) (2 * h.choose)
  have hnn : ∀ i : Fin n, 0 ≤ bound i := fun i ↦ by
    dsimp only [bound]
    have h := exists_bounded_lip_of_contDiff1_compactSupport
      (contDiff_neg_cylDriftExt_coord hn A hk hR i)
      (hasCompactSupport_neg_cylDriftExt_coord hn A k hR i)
    have hM := h.choose_spec.choose_spec.1
    linarith [le_max_right (h.choose_spec.choose : ℝ) (2 * h.choose)]
  refine ⟨∑ i : Fin n, bound i, Finset.sum_nonneg fun i _ ↦ hnn i, fun {α} hα {t₀ t₁} i ↦ ?_⟩
  have hle : ‖cylDriftField hn A hk hR hα t₀ t₁ i‖ ≤ bound i :=
    norm_slabHolderOfBoundedLip_le hα _ _ _
  exact hle.trans (Finset.single_le_sum (fun j _ ↦ hnn j) (Finset.mem_univ i))

/-- Canonical global parabolic operator `∂ₜ - Δ + ⟪cylDriftExt, ∇·⟫ + Λ` on
`ParabolicC2HolderSpace α` over `ℝⁿ × [t₀, t₁]` for `α ≤ 1`. -/
def cylParabolicOpL (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R)
    {α : ℝ≥0} (hα : α ≤ 1) (Λ : ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht →L[ℝ]
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ :=
  euclideanParabolicOperatorL (ht := ht) hα
    (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j))
    (cylDriftField hn A hk hR hα t₀ t₁)
    (HolderSpace.const (-Λ))

/-- Unfolding identity expressing `cylParabolicOpL` as a `euclideanParabolicOperatorL`. -/
theorem cylParabolicOpL_eq_euclidean (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R)
    {α : ℝ≥0} (hα : α ≤ 1) (Λ : ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁) :
    cylParabolicOpL hn A hk hR hα Λ ht =
      euclideanParabolicOperatorL (ht := ht) hα
        (fun i j : Fin n ↦ HolderSpace.const ((1 : Matrix (Fin n) (Fin n) ℝ) i j))
        (cylDriftField hn A hk hR hα t₀ t₁)
        (HolderSpace.const (-Λ)) := by
  rw [cylParabolicOpL]

/-- Pointwise evaluation of `cylParabolicOpL` in terms of `timeDerivL`, `Δ`, `gradient`, and
`Λ`. -/
theorem cylParabolicOpL_apply (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R)
    {α : ℝ≥0} (hα : α ≤ 1) (Λ : ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) :
    cylParabolicOpL hn A hk hR hα Λ ht u p =
      timeDerivL u p -
        Δ (fun y ↦ u (slabMk y (slabTime p))) (p : ParabolicSpaceTime _).space +
        inner ℝ (cylDriftExt A k hR (p : ParabolicSpaceTime _).space)
          (gradient (fun y ↦ u (slabMk y (slabTime p)))
            (p : ParabolicSpaceTime _).space) +
        Λ * u p := by
  have hΔ := euclideanParabolicOperatorL_one_apply hα u p
  rw [euclideanParabolicOperatorL_apply] at hΔ
  simp only [HolderSpace.const_apply, Pi.zero_apply, HolderSpace.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero, Matrix.one_apply, ite_mul, one_mul, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte] at hΔ
  have hlap : ∑ i : Fin n, spatialSecondFDerivL u p
      (EuclideanSpace.single i 1) (EuclideanSpace.single i 1) =
      Δ (fun y ↦ u (slabMk y (slabTime p))) (p : ParabolicSpaceTime _).space := by
    linarith
  have hgrad : ∑ i : Fin n,
      (-(cylDriftExt A k hR (p : ParabolicSpaceTime _).space i)) *
        spatialFDerivL u p (EuclideanSpace.single i 1) =
      -inner ℝ (cylDriftExt A k hR (p : ParabolicSpaceTime _).space)
        (gradient (fun y ↦ u (slabMk y (slabTime p))) (p : ParabolicSpaceTime _).space) := by
    let e := EuclideanSpace.basisFun (Fin n) ℝ
    have hexp : cylDriftExt A k hR (p : ParabolicSpaceTime _).space =
        ∑ i : Fin n, (cylDriftExt A k hR (p : ParabolicSpaceTime _).space i) •
          EuclideanSpace.single i (1 : ℝ) := by
      simpa [e, EuclideanSpace.basisFun_repr, EuclideanSpace.basisFun_apply] using
        (e.sum_repr (cylDriftExt A k hR (p : ParabolicSpaceTime _).space)).symm
    have hfd : inner ℝ (gradient (fun y ↦ u (slabMk y (slabTime p)))
          (p : ParabolicSpaceTime _).space)
        (cylDriftExt A k hR (p : ParabolicSpaceTime _).space) =
        ∑ i : Fin n, (cylDriftExt A k hR (p : ParabolicSpaceTime _).space i) *
          spatialFDerivL u p (EuclideanSpace.single i 1) := by
      rw [gradient, InnerProductSpace.toDual_symm_apply, u.fderiv_eq, slabMk_space_slabTime]
      conv_lhs => rw [hexp]
      simp [map_sum, map_smul, smul_eq_mul]
    rw [real_inner_comm, hfd, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [cylParabolicOpL, euclideanParabolicOperatorL_apply]
  simp only [HolderSpace.const_apply, cylDriftField_apply, Matrix.one_apply, ite_mul, one_mul,
    zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  rw [hlap, hgrad]
  ring

/-- On `closure (cylDomain Ω)`, if `k` vanishes for `R < |axialCoord x|`, then `cylParabolicOpL`
agrees pointwise with `∂ₜ + stationaryDriftOp k + Λ`. -/
theorem cylParabolicOpL_apply_on_closure (hn : 0 < n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    {k : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hk : ContDiff ℝ 1 k) {R : ℝ} (hR : 0 ≤ R)
    (hk_supp : ∀ x ∈ closure (cylDomain Ω), R < |axialCoord x| → k x = 0)
    {α : ℝ≥0} (hα : α ≤ 1) (Λ : ℝ) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (u : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht)
    {p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁}
    (hp : (p : ParabolicSpaceTime _).space ∈ closure (cylDomain Ω)) :
    cylParabolicOpL hn A hk hR hα Λ ht u p =
      timeDerivL u p +
        stationaryDriftOp k (fun y ↦ u (slabMk y (slabTime p)))
          (p : ParabolicSpaceTime _).space +
        Λ * u p := by
  rw [cylParabolicOpL_apply hn A hk hR hα Λ ht u p,
    cylDriftExt_eq_on_closure hn A hR hk_supp hp, stationaryDriftOp_def]
  ring

/-- Slab- and `α`-independent `HolderSpace α` lift of `cylChartDrift A m i ∘ cylCrossProj`
for all `α ≤ 1`. -/
theorem exists_cylChartDriftHolder (hn : 2 ≤ n) {hd : 0 < n - 1} (A : FermiAtlas hd Ω) :
    ∃ K_d : ℝ, 0 ≤ K_d ∧ ∀ {α : ℝ≥0}, α ≤ 1 → ∀ {t₀ t₁ : ℝ}
      (m : Fin A.numCharts) (i : Fin n),
      ∃ d : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ,
        (∀ p, d p = cylChartDrift A m i (cylCrossProj (p : ParabolicSpaceTime _).space)) ∧
        ‖d‖ ≤ K_d := by
  have hn0 : 0 < n := by omega
  have hmi : ∀ (m : Fin A.numCharts) (i : Fin n),
      ∃ (M : ℝ) (L : ℝ≥0), 0 ≤ M ∧ (∀ y, ‖cylChartDrift A m i y‖ ≤ M) ∧
        LipschitzWith L (cylChartDrift A m i) := fun m i ↦
    exists_bounded_lip_of_contDiff1_compactSupport
      ((contDiff_cylChartDrift A m i).of_le
        (by simp : (1 : WithTop ℕ∞) ≤ (∞ : WithTop ℕ∞)))
      (hasCompactSupport_cylChartDrift A m i)
  let B : Fin A.numCharts → Fin n → ℝ := fun m i ↦
    (hmi m i).choose + max ((hmi m i).choose_spec.choose : ℝ) (2 * (hmi m i).choose)
  have hB_nn : ∀ m i, 0 ≤ B m i := fun m i ↦ by
    dsimp only [B]
    have hM := (hmi m i).choose_spec.choose_spec.1
    linarith [le_max_right ((hmi m i).choose_spec.choose : ℝ) (2 * (hmi m i).choose)]
  refine ⟨∑ m : Fin A.numCharts, ∑ i : Fin n, B m i,
    Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun i _ ↦ hB_nn m i,
    fun {α} hα {t₀ t₁} m i ↦ ?_⟩
  have hM := (hmi m i).choose_spec.choose_spec.1
  have hbdd : ∀ x : EuclideanSpace ℝ (Fin n),
      ‖(cylChartDrift A m i ∘ cylCrossProj) x‖ ≤ (hmi m i).choose :=
    fun x ↦ (hmi m i).choose_spec.choose_spec.2.1 (cylCrossProj x)
  have hlip : LipschitzWith (hmi m i).choose_spec.choose
      (cylChartDrift A m i ∘ cylCrossProj (n := n)) := by
    simpa using (hmi m i).choose_spec.choose_spec.2.2.comp (lipschitzWith_cylCrossProj hn0)
  refine ⟨slabHolderOfBoundedLip hα hM hbdd hlip,
    fun p ↦ slabHolderOfBoundedLip_apply hα hM hbdd hlip p, ?_⟩
  have hle : ‖slabHolderOfBoundedLip hα (a := t₀) (b := t₁) hM hbdd hlip‖ ≤ B m i :=
    norm_slabHolderOfBoundedLip_le hα hM hbdd hlip
  exact hle.trans ((Finset.single_le_sum (fun j _ ↦ hB_nn m j) (Finset.mem_univ i)).trans
    (Finset.single_le_sum (fun m' _ ↦ Finset.sum_nonneg fun j _ ↦ hB_nn m' j)
      (Finset.mem_univ m)))

end CylindricalOperatorExtension

/-! ### Homogeneous lateral Neumann BC and even-reflection commutation -/

section LateralNeumannAndReflection

variable {n : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin (n - 1)))}

/-- Homogeneous lateral Neumann boundary condition on `cylLateralBoundary Ω`. -/
def HasHomogLateralNeumann (Ω : Set (EuclideanSpace ℝ (Fin (n - 1))))
    (v : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
    HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
      inner ℝ (gradient v x) (cylLiftNormal ν') = 0

/-- Definitional characterization of `HasHomogLateralNeumann Ω v`. -/
theorem hasHomogLateralNeumann_iff {v : EuclideanSpace ℝ (Fin n) → ℝ} :
    HasHomogLateralNeumann Ω v ↔
      ∀ x ∈ cylLateralBoundary Ω, ∀ ν' : EuclideanSpace ℝ (Fin (n - 1)),
        HasInwardUnitNormalAt Ω ν' (cylCrossProj x) →
          inner ℝ (gradient v x) (cylLiftNormal ν') = 0 :=
  Iff.rfl

/-- The zero function satisfies `HasHomogLateralNeumann Ω` for any cross-section `Ω`. -/
theorem hasHomogLateralNeumann_zero :
    HasHomogLateralNeumann Ω (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) := by
  intro x _ ν' _
  have h0 : gradient (fun _ : EuclideanSpace ℝ (Fin n) ↦ (0 : ℝ)) x = 0 := by
    rw [gradient, fderiv_const_apply]; simp
  rw [h0, inner_zero_left]

/-- Non-constant positive witness: in dimension `n ≥ 2`, the axial coordinate
`axialCoord : EuclideanSpace ℝ (Fin n) → ℝ` satisfies `HasHomogLateralNeumann Ω` for every
cross-section `Ω`, since its gradient `EuclideanSpace.single ⟨0, _⟩ 1` is orthogonal to every
lifted cross-sectional normal `cylLiftNormal ν'`. -/
theorem hasHomogLateralNeumann_axialCoord (hn : 2 ≤ n) :
    HasHomogLateralNeumann Ω (axialCoord (n := n)) := by
  have hn0 : 0 < n := by omega
  intro x _ ν' _
  rw [inner_gradient_left, (hasFDerivAt_axialCoord hn0 x).fderiv, axialCoordCLM_apply,
    cylLiftNormal_def, axialCoord_cylCoordInsert hn0]

/-- Nontrivial negative witness: on `EuclideanSpace ℝ (Fin 2)` with unit-ball cross-section
`Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1`, the cross-sectional coordinate `x ↦ x ⟨1, _⟩`
fails `HasHomogLateralNeumann`, since at `(0, 1) ∈ cylLateralBoundary Ω` the lifted inward unit
normal `-EuclideanSpace.single 1 1` gives inner product `-1 ≠ 0`. -/
theorem not_hasHomogLateralNeumann_crossCoord_unitBall :
    ¬ HasHomogLateralNeumann (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1)
      (fun x : EuclideanSpace ℝ (Fin 2) ↦ x ⟨1, by omega⟩) := by
  intro h
  let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single ⟨0, by omega⟩ 1
  let x₀ : EuclideanSpace ℝ (Fin 2) := cylCoordInsert e₀ 0
  have hν' : HasInwardUnitNormalAt (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) (-e₀) e₀ :=
    hasInwardUnitNormalAt_unitBall_basis (by omega : 0 < 1)
  have hcross : cylCrossProj x₀ = e₀ := cylCrossProj_cylCoordInsert (by omega : 0 < 2) e₀ 0
  have hx₀ : x₀ ∈ cylLateralBoundary (Metric.ball (0 : EuclideanSpace ℝ (Fin 1)) 1) := by
    rw [cylLateralBoundary_def, mem_ofPred_eq, hcross]
    exact ⟨by omega, (hasInwardUnitNormalAt_iff.mp hν').1⟩
  have hzero := h x₀ hx₀ (-e₀) (by rwa [hcross])
  have hproj : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 2) ↦ x ⟨1, by omega⟩)
      (EuclideanSpace.proj (𝕜 := ℝ) ⟨1, by omega⟩) x₀ :=
    (EuclideanSpace.proj (𝕜 := ℝ) (⟨1, by omega⟩ : Fin 2)).hasFDerivAt
  rw [inner_gradient_left, hproj.fderiv] at hzero
  have heval : (EuclideanSpace.proj (𝕜 := ℝ) (⟨1, by omega⟩ : Fin 2)) (cylLiftNormal (-e₀)) =
      -1 := by
    simp [e₀, cylLiftNormal_def, cylCoordInsert_def]
  rw [heval] at hzero
  norm_num at hzero

/-- Closure of `HasHomogLateralNeumann Ω` under addition of globally differentiable functions. -/
theorem hasHomogLateralNeumann_add {u v : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu_d : Differentiable ℝ u) (hv_d : Differentiable ℝ v)
    (hu : HasHomogLateralNeumann Ω u) (hv : HasHomogLateralNeumann Ω v) :
    HasHomogLateralNeumann Ω (fun x ↦ u x + v x) := by
  intro x hx ν' hν
  have hgrad : gradient (fun y ↦ u y + v y) x = gradient u x + gradient v x := by
    rw [gradient, gradient, gradient, ← map_add]
    congr 1
    exact ((hu_d x).hasFDerivAt.add (hv_d x).hasFDerivAt).fderiv
  rw [hgrad, inner_add_left, hu x hx ν' hν, hv x hx ν' hν, add_zero]

/-- Closure of `HasHomogLateralNeumann Ω` under finite sums of globally differentiable
functions. -/
theorem hasHomogLateralNeumann_finset_sum {ι : Type*} (s : Finset ι)
    {u : ι → EuclideanSpace ℝ (Fin n) → ℝ}
    (hd : ∀ i ∈ s, Differentiable ℝ (u i))
    (hneu : ∀ i ∈ s, HasHomogLateralNeumann Ω (u i)) :
    HasHomogLateralNeumann Ω (fun x ↦ ∑ i ∈ s, u i x) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasHomogLateralNeumann_zero (n := n) (Ω := Ω)
  | @insert a s ha ih =>
    have hsum_eq : (fun x ↦ ∑ i ∈ insert a s, u i x) =
        fun x ↦ u a x + ∑ i ∈ s, u i x := by
      ext x; exact Finset.sum_insert ha
    rw [hsum_eq]
    have hds : Differentiable ℝ (fun x ↦ ∑ i ∈ s, u i x) := fun x ↦
      DifferentiableAt.fun_sum fun i hi ↦ hd i (Finset.mem_insert_of_mem hi) x
    exact hasHomogLateralNeumann_add (hd a (Finset.mem_insert_self a s)) hds
      (hneu a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hd i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hneu i (Finset.mem_insert_of_mem hi)))

/-- Multiplying any function by the interior cutoff `A.chi0 ∘ cylCrossProj` satisfies the
homogeneous lateral Neumann BC on `cylLateralBoundary Ω`, because `tsupport A.chi0 ⊆ Ω` is
disjoint from `frontier Ω`. -/
theorem hasHomogLateralNeumann_chi0_mul {hd : 0 < n - 1}
    (hΩ : IsSmoothBoundedDomain Ω) (A : FermiAtlas hd Ω)
    (v : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasHomogLateralNeumann Ω (fun x ↦ A.chi0 (cylCrossProj x) * v x) := by
  intro x hx ν' _
  rw [cylLateralBoundary_def] at hx
  have hnot_mem : cylCrossProj x ∉ tsupport A.chi0 := fun hmem ↦ by
    have hmemΩ : cylCrossProj x ∈ Ω := A.tsupport_chi0_subset hmem
    have hnotΩ : cylCrossProj x ∉ Ω := by
      have hfr := hx.2
      rw [frontier, hΩ.isOpen.interior_eq] at hfr
      exact hfr.2
    exact hnotΩ hmemΩ
  have hopen : IsOpen ((cylCrossProj (n := n)) ⁻¹' (tsupport A.chi0)ᶜ) :=
    (isClosed_tsupport A.chi0).isOpen_compl.preimage continuous_cylCrossProj
  have hev : (fun y ↦ A.chi0 (cylCrossProj y) * v y) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hopen.mem_nhds hnot_mem] with y hy
    rw [image_eq_zero_of_notMem_tsupport hy, zero_mul]
  rw [gradient, hev.fderiv_eq, fderiv_const_apply]
  simp

/-- Pointwise agreement of `slabSpaceMap` for `reflectNormalCLM` and `reflectNormalLIE`. -/
theorem slabSpaceMap_reflectNormalCLM_eq (hn : 2 ≤ n) {a b : ℝ}
    (p : slab (E := EuclideanSpace ℝ (Fin n)) a b) :
    slabSpaceMap (reflectNormalCLM hn) p = slabSpaceMap (reflectNormalLIE hn) p := by
  obtain ⟨x, t, rfl⟩ : ∃ x t, slabMk x t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [slabSpaceMap_slabMk, slabSpaceMap_slabMk, reflectNormalCLM_apply]

private lemma reflectNormalCLM_single (hn : 2 ≤ n) (i : Fin n) :
    reflectNormalCLM hn (EuclideanSpace.single i (1 : ℝ)) =
      (if i = ⟨1, by omega⟩ then (-1 : ℝ) else 1) • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp only [reflectNormalCLM_apply, reflectNormalLIE_apply, PiLp.smul_apply, smul_eq_mul,
    EuclideanSpace.single]
  split_ifs with h1 h2 h3 <;> simp_all

/-- The chart parabolic operator with principal matrix `cylMetricExt A m`, zero drift, and
constant zeroth-order coefficient `-Λ` commutes with spatial reflection across `{w₁ = 0}`. -/
theorem euclideanParabolicOperatorL_cylMetric_compSpatialL_reflect (hn : 2 ≤ n)
    {α : ℝ≥0} (hα : α ≤ 1) {hd : 0 < n - 1} (A : FermiAtlas hd Ω) (m : Fin A.numCharts)
    {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    (a_m : Fin n → Fin n →
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
    (ha_m : ∀ i j p, a_m i j p = cylMetricExt A m i j (p : ParabolicSpaceTime _).space)
    (Λ : ℝ) (v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht)
    (p : slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) :
    euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ))
        (compSpatialL α ℝ ht (reflectNormalCLM hn) v) p =
      euclideanParabolicOperatorL hα a_m 0 (HolderSpace.const (-Λ)) v
        (slabSpaceMap (reflectNormalCLM hn) p) := by
  simp only [euclideanParabolicOperatorL_apply, timeDerivL_compSpatialL,
    spatialSecondFDerivL_compSpatialL, compSpatialL_apply, ContinuousLinearMap.bilinearComp_apply,
    Pi.zero_apply, HolderSpace.zero_apply, HolderSpace.const_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  congr 1
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [reflectNormalCLM_single hn i, reflectNormalCLM_single hn j]
  simp only [map_smul, _root_.smul_apply, smul_eq_mul]
  rw [ha_m i j p, ha_m i j (slabSpaceMap (reflectNormalCLM hn) p)]
  obtain ⟨w, t, rfl⟩ : ∃ w t, slabMk w t = p := ⟨_, _, slabMk_space_slabTime p⟩
  rw [slabSpaceMap_slabMk, space_slabMk, space_slabMk, reflectNormalCLM_apply,
    cylMetricExt_even hn A m i j w]
  by_cases hi : i = ⟨1, by omega⟩
  · subst hi
    by_cases hj : j = ⟨1, by omega⟩
    · subst hj; simp
    · simp only [↓reduceIte, hj, cylMetricExt_block_diag_normal hn A m j, zero_mul]
  · by_cases hj : j = ⟨1, by omega⟩
    · subst hj
      rw [cylMetricExt_symm A m i ⟨1, by omega⟩, cylMetricExt_block_diag_normal hn A m i]
      simp [hi]
    · simp [hi, hj]

/-- If the forcing `g` and initial datum `v₀` are even in `w₁`, the unique Cauchy solution of
the boundary chart operator `∂ₜ - a_mⁱʲ ∂ᵢ∂ⱼ + Λ` is even in `w₁`. -/
theorem compSpatialL_reflect_eq_self_of_even_cauchy (hn : 2 ≤ n)
    {α : ℝ≥0} (hα₀ : 0 < α) (hα₁ : α < 1) {hd : 0 < n - 1} (A : FermiAtlas hd Ω)
    (m : Fin A.numCharts) {t₀ t₁ : ℝ} (ht : t₀ < t₁)
    (a_m : Fin n → Fin n →
      HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
    (ha_m : ∀ i j p, a_m i j p = cylMetricExt A m i j (p : ParabolicSpaceTime _).space)
    {lam : ℝ} (hlam : 0 < lam)
    (ha_low : ∀ p (ξ : EuclideanSpace ℝ (Fin n)),
      lam * ‖ξ‖ ^ 2 ≤ (Matrix.of fun i j ↦ a_m i j p).toQuadraticForm' ξ)
    (Λ : ℝ)
    (g : HolderSpace α (slab (E := EuclideanSpace ℝ (Fin n)) t₀ t₁) ℝ)
    (hg_even : ∀ p, g (slabSpaceMap (reflectNormalCLM hn) p) = g p)
    (v₀ : CkHolderSpace 2 α (EuclideanSpace ℝ (Fin n)) ℝ)
    (hv₀_even : ∀ x, v₀ (reflectNormalCLM hn x) = v₀ x) :
    let v := (euclideanCauchyDataCLE ht hα₀ hα₁ a_m 0
      (HolderSpace.const (-Λ)) hlam ha_low).symm (g, v₀)
    compSpatialL α ℝ ht (reflectNormalCLM hn) v = v := by
  intro v
  have hv := (euclideanCauchyDataCLE_symm_eq_iff ht hα₀ hα₁ a_m 0 (HolderSpace.const (-Λ))
    hlam ha_low g v₀ v).mp rfl
  symm
  rw [show v = (euclideanCauchyDataCLE ht hα₀ hα₁ a_m 0 (HolderSpace.const (-Λ))
      hlam ha_low).symm (g, v₀) from rfl,
    euclideanCauchyDataCLE_symm_eq_iff]
  refine ⟨?_, ?_⟩
  · ext p
    rw [euclideanParabolicOperatorL_cylMetric_compSpatialL_reflect hn hα₁.le A m a_m ha_m Λ v p,
      hv.1, hg_even p]
  · ext x
    rw [spatialTrace_apply, compSpatialL_apply, slabSpaceMap_slabMk, ← spatialTrace_apply,
      hv.2, hv₀_even x]

/-- Every reflection-invariant `ParabolicC2HolderSpace` function has vanishing `w₁`-derivative on
the hyperplane `{w₁ = 0}` at every time slice. -/
theorem fderiv_single_one_eq_zero_of_compSpatialL_reflect_eq_self (hn : 2 ≤ n)
    {α : ℝ≥0} {t₀ t₁ : ℝ} {ht : t₀ < t₁}
    {v : ParabolicC2HolderSpace α (EuclideanSpace ℝ (Fin n)) ℝ ht}
    (heven : compSpatialL α ℝ ht (reflectNormalCLM hn) v = v)
    (t : Icc t₀ t₁) {w : EuclideanSpace ℝ (Fin n)} (hw : w ⟨1, by omega⟩ = 0) :
    fderiv ℝ (fun y ↦ v (slabMk y t)) w (EuclideanSpace.single ⟨1, by omega⟩ 1) = 0 := by
  rw [v.fderiv_eq t w]
  have hρw : reflectNormalCLM hn w = w := by
    rw [reflectNormalCLM_apply]; exact reflectNormalLIE_eq_self_of_zero hn hw
  have hslab : slabSpaceMap (reflectNormalCLM hn) (slabMk w t) = slabMk w t := by
    rw [slabSpaceMap_slabMk, hρw]
  have hfd : spatialFDerivL v (slabMk w t) (EuclideanSpace.single ⟨1, by omega⟩ 1) =
      -(spatialFDerivL v (slabMk w t) (EuclideanSpace.single ⟨1, by omega⟩ 1)) := by
    conv_lhs => rw [← heven]
    rw [spatialFDerivL_compSpatialL, ContinuousLinearMap.comp_apply, hslab,
      reflectNormalCLM_single hn ⟨1, by omega⟩]
    simp
  linarith

end LateralNeumannAndReflection

end PaperLib.Analysis.NonlinearParabolicRegularity
