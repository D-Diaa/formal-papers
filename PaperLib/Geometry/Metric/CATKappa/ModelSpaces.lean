/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.Metric.CATKappa
public import PaperLib.Geometry.Metric.CATSpace
public import PaperLib.Geometry.Sphere.Slerp

import PaperLib.Geometry.Metric.CATKappa.Rescaling

/-!
# $\mathrm{CAT}(\kappa)$ Constant-Curvature Model Space Forms and Negative-Curvature Bridge

This module establishes the negative-curvature characterization `Metric.isCATKappaSpace_of_neg_iff`
(extending `PaperLib.Geometry.Metric.CATKappa.Rescaling`) together with geodesic descriptions,
geodesic metric space instances, sharp $\mathrm{CAT}(\kappa)$ classifications, and failure bounds
for the three constant-curvature model space families under standard Lean axioms:

1. **Negative-curvature bridge**: `Metric.isCATKappaSpace_of_neg_iff` ($\kappa < 0$).
2. **Euclidean spaces `EuclideanSpace ℝ (Fin n)`**: `Metric.isCATKappaSpace_zero_euclideanSpace`,
   `Metric.isCATKappaSpace_euclideanSpace_of_nonneg`,
   `Metric.isCATKappaSpace_euclideanSpace_fin_one`,
   `Metric.not_isCATKappaSpace_euclideanSpace_of_neg`.
3. **Spherical spaces `SpaceForm.SphereSpace n c`**: `SpaceForm.SphereSpace.instIsGeodesicSpace`,
   `SpaceForm.SphereSpace.isGeodesicSegment_slerp`,
   `SpaceForm.SphereSpace.eqOn_slerp_of_isGeodesicSegment`,
   `Metric.isCATKappaSpace_one_sphereSpace_one`, `Metric.isCATKappaSpace_sphereSpace`,
   `Metric.not_isCATKappaSpace_sphereSpace_of_lt`.
4. **Hyperbolic spaces `SpaceForm.HyperbolicSpace n c`**:
   `SpaceForm.HyperbolicSpace.instIsGeodesicSpace`, `Metric.isCATKappaSpace_hyperbolicSpace`,
   `Metric.not_isCATKappaSpace_hyperbolicSpace_of_lt`.

## Main definitions

* `SpaceForm.SphereSpace.instIsGeodesicSpace`: geodesic metric space instance on
  `SpaceForm.SphereSpace n c` for $n \ge 1$.
* `SpaceForm.HyperbolicSpace.instIsGeodesicSpace`: geodesic metric space instance on
  `SpaceForm.HyperbolicSpace n c`.

## Main results

* `Metric.isCATKappaSpace_of_neg_iff`: equivalence between `Metric.IsCATKappaSpace κ X` and
  `CompleteSpace X ∧ Metric.IsCATSpace κ X` for $\kappa < 0$.
* `Metric.isCATKappaSpace_zero_euclideanSpace`,
  `Metric.isCATKappaSpace_euclideanSpace_of_nonneg`,
  `Metric.isCATKappaSpace_euclideanSpace_fin_one`,
  `Metric.not_isCATKappaSpace_euclideanSpace_of_neg`: sharp $\mathrm{CAT}(\kappa)$
  classification of `EuclideanSpace ℝ (Fin n)`.
* `SpaceForm.SphereSpace.isGeodesicSegment_slerp`,
  `SpaceForm.SphereSpace.eqOn_slerp_of_isGeodesicSegment`,
  `Metric.isCATKappaSpace_one_sphereSpace_one`, `Metric.isCATKappaSpace_sphereSpace`,
  `Metric.not_isCATKappaSpace_sphereSpace_of_lt`: spherical geodesic characterization and sharp
  $\mathrm{CAT}(\kappa)$ classification of `SpaceForm.SphereSpace n c`.
* `Metric.isCATKappaSpace_hyperbolicSpace`,
  `Metric.not_isCATKappaSpace_hyperbolicSpace_of_lt`: sharp $\mathrm{CAT}(\kappa)$
  classification of `SpaceForm.HyperbolicSpace n c`.

## References

* M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature* (1999), Springer-Verlag,
  Berlin, Chapters I.2 and II.1, ISBN 978-3-540-64324-1.
-/

public section
open PaperLib.Geometry.Hyperbolic

open Filter Set
open scoped Topology RealInnerProductSpace

namespace Metric

/-! ### Shared Private Geometric Helpers -/

section Helpers

private lemma norm_smul_add_smul_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u₀ u₁ : E} (hu₀ : ‖u₀‖ = 1) (hu₁ : ‖u₁‖ = 1) (h01 : ⟪u₀, u₁⟫ = 0) {a b : ℝ}
    (hab : a ^ 2 + b ^ 2 = 1) : ‖a • u₀ + b • u₁‖ = 1 := by
  have h10 : ⟪u₁, u₀⟫ = 0 := by rw [real_inner_comm]; exact h01
  have hsq : ‖a • u₀ + b • u₁‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      h01, h10]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu₀, hu₁]
    nlinarith
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 (by rw [hsq, one_pow])

private lemma sphereSpace_one_dist_eq {n : ℕ} (a b : SpaceForm.SphereSpace n 1) :
    dist a b = Real.arccos ⟪(a.val : EuclideanSpace ℝ (Fin (n + 1))), b.val⟫ := by
  rw [SpaceForm.SphereSpace.dist_eq_of_pos one_pos, Real.sqrt_one, div_one]

private lemma sphereSpace_one_cos_dist_eq {n : ℕ} (a b : SpaceForm.SphereSpace n 1) :
    Real.cos (dist a b) = ⟪(a.val : EuclideanSpace ℝ (Fin (n + 1))), b.val⟫ := by
  simpa using SpaceForm.SphereSpace.cos_sqrt_mul_dist one_pos a b

private lemma sphereSpace_one_val_ne_neg_of_dist_lt_pi {n : ℕ}
    {a b : SpaceForm.SphereSpace n 1} (h : dist a b < Real.pi) : a.val ≠ -b.val := by
  intro hneg
  have hpi : dist a b = Real.pi := by
    rw [sphereSpace_one_dist_eq, hneg, coe_neg_sphere, inner_neg_left,
      real_inner_self_eq_norm_sq, b.norm_val]
    norm_num
  linarith

private lemma sin_sub_add_sin_mul_cos_div {α : ℝ} (hsin : Real.sin α ≠ 0) (s : ℝ) :
    Real.sin ((1 - s) * α) / Real.sin α + (Real.sin (s * α) / Real.sin α) * Real.cos α =
      Real.cos (s * α) := by
  rw [show (1 - s) * α = α - s * α by ring, Real.sin_sub]
  field_simp [hsin]
  ring

private lemma hyperbolicSpace_neg_one_cosh_dist_eq {n : ℕ}
    (u v : SpaceForm.HyperbolicSpace n (-1)) :
    Real.cosh (dist u v) =
      -TauCeti.lorentzForm (u.toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) v.toHyperboloid := by
  simpa using SpaceForm.HyperbolicSpace.cosh_sqrt_neg_mul_dist (by norm_num : (-1 : ℝ) < 0) u v

end Helpers

/-! ### 1. Negative-Curvature $\mathrm{CAT}(\kappa)$ Characterization -/

section NegativeCurvatureBridge

/-- At negative curvature $\kappa < 0$, `Metric.IsCATKappaSpace κ X` is equivalent to completeness
together with `Metric.IsCATSpace κ X`. -/
theorem isCATKappaSpace_of_neg_iff {κ : ℝ} (hκ : κ < 0) {X : Type*} [MetricSpace X] :
    IsCATKappaSpace κ X ↔ CompleteSpace X ∧ IsCATSpace κ X := by
  have hr : 0 < Real.sqrt (-κ) := Real.sqrt_pos.2 (neg_pos.2 hκ)
  refine ⟨fun h ↦ ⟨h.1, h.isCATSpace_of_nonpos hκ.le⟩, fun ⟨hcomp, hcat⟩ ↦ ?_⟩
  have : IsCATNegOneSpace (Rescaled (Real.sqrt (-κ)) hr X) :=
    (isCATSpace_neg_iff_isCATNegOneSpace_rescaled hκ).1 hcat
  have : TauCeti.IsGeodesicSpace X := hcat.toIsGeodesicSpace
  refine ⟨hcomp, fun x y _ ↦ TauCeti.IsGeodesicSpace.exists_isGeodesicSegment x y,
    fun p x y γ σ hx hy hγ hσ _ s hs t ht ↦ ?_⟩
  have hang := hypComparisonAngle_mono_of_isCATNegOneSpace
    (p := Rescaled.toRescaled (Real.sqrt (-κ)) hr p)
    (fun e ↦ hx (congrArg Rescaled.ofRescaled e))
    (fun e ↦ hy (congrArg Rescaled.ofRescaled e))
    ((Rescaled.isGeodesicSegment_iff (c := Real.sqrt (-κ)) (hc := hr)).2 hγ)
    ((Rescaled.isGeodesicSegment_iff (c := Real.sqrt (-κ)) (hc := hr)).2 hσ)
    hs ⟨zero_lt_one, le_rfl⟩ ht ⟨zero_lt_one, le_rfl⟩ hs.2 ht.2
  have hck : Real.sqrt (-κ) ^ 2 * (-1) = κ := by rw [Real.sq_sqrt (neg_pos.2 hκ).le]; ring
  have heq (a b d : X) :
      hypComparisonAngle (Rescaled.toRescaled (Real.sqrt (-κ)) hr a)
        (Rescaled.toRescaled (Real.sqrt (-κ)) hr b)
        (Rescaled.toRescaled (Real.sqrt (-κ)) hr d) = comparisonAngleK κ a b d := by
    rw [← comparisonAngleK_neg_one, comparisonAngleK_of_dist_eq_mul
      (f := Rescaled.toRescaled (Real.sqrt (-κ)) hr) hr
      (fun u v ↦ by simp [Rescaled.dist_eq]), hck]
  rw [hγ.target, hσ.target] at hang
  exact (heq p (γ s) (σ t) ▸ heq p x y ▸ hang)

end NegativeCurvatureBridge

/-! ### 2. Euclidean Model Spaces `EuclideanSpace ℝ (Fin n)` -/

section Euclidean

/-- Every Euclidean space `EuclideanSpace ℝ (Fin n)` is a $\mathrm{CAT}(0)$ space. -/
theorem isCATKappaSpace_zero_euclideanSpace (n : ℕ) :
    IsCATKappaSpace 0 (EuclideanSpace ℝ (Fin n)) :=
  isCATKappaSpace_zero_iff.2 ⟨inferInstance, inferInstance⟩

/-- Every Euclidean space `EuclideanSpace ℝ (Fin n)` is $\mathrm{CAT}(\kappa)$ for all
$\kappa \ge 0$. -/
theorem isCATKappaSpace_euclideanSpace_of_nonneg (n : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsCATKappaSpace κ (EuclideanSpace ℝ (Fin n)) :=
  (isCATKappaSpace_zero_euclideanSpace n).mono_of_le hκ

/-- The $1$-dimensional Euclidean line `EuclideanSpace ℝ (Fin 1)` is $\mathrm{CAT}(\kappa)$ for
every $\kappa \in \mathbb{R}$. -/
theorem isCATKappaSpace_euclideanSpace_fin_one (κ : ℝ) :
    IsCATKappaSpace κ (EuclideanSpace ℝ (Fin 1)) := by
  let e : ℝ ≃ᵢ EuclideanSpace ℝ (Fin 1) :=
    { toFun := fun r ↦ WithLp.toLp 2 (fun _ ↦ r)
      invFun := fun x ↦ x 0
      left_inv := fun _ ↦ rfl
      right_inv := fun x ↦ by ext i; fin_cases i; rfl
      isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
        simp [EuclideanSpace.dist_eq, Real.dist_eq, Real.sqrt_sq_eq_abs] }
  exact (isCATKappaSpace_real κ).map_isometryEquiv e

/-- Sharpness: for $n \ge 2$ and $\kappa < 0$, `EuclideanSpace ℝ (Fin n)` fails to be a
$\mathrm{CAT}(\kappa)$ space. -/
theorem not_isCATKappaSpace_euclideanSpace_of_neg {n : ℕ} (hn : 2 ≤ n) {κ : ℝ} (hκ : κ < 0) :
    ¬ IsCATKappaSpace κ (EuclideanSpace ℝ (Fin n)) := by
  intro h
  -- Step 1: Construct a unit equilateral triangle (p, x, y) in E^n (n >= 2).
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  let e1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i1 1
  let p : EuclideanSpace ℝ (Fin n) := 0
  let x : EuclideanSpace ℝ (Fin n) := e0
  let y : EuclideanSpace ℝ (Fin n) := (1 / 2 : ℝ) • e0 + (Real.sqrt 3 / 2) • e1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hinner : ⟪e0, e1⟫ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left, hi]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hpx : dist p x = 1 := by simp [p, x, dist_zero_left, he0]
  have hpy : dist p y = 1 := by
    rw [dist_zero_left]
    exact norm_smul_add_smul_eq_one he0 he1 hinner (by nlinarith)
  have hxy : dist x y = 1 := by
    rw [dist_eq_norm, show x - y = (1 / 2 : ℝ) • e0 + (-Real.sqrt 3 / 2) • e1 by
      dsimp only [x, y]; module]
    exact norm_smul_add_smul_eq_one he0 he1 hinner (by nlinarith)
  -- Step 2: Apply the CAT(kappa) hinge inequality at midpoint s = t = 1/2.
  have hγ := TauCeti.isGeodesicSegment_lineMap p x
  have hσ := TauCeti.isGeodesicSegment_lineMap p y
  have hang := h.2.2 p x y _ _ (fun e ↦ by rw [e, dist_self] at hpx; norm_num at hpx)
    (fun e ↦ by rw [e, dist_self] at hpy; norm_num at hpy) hγ hσ
    (edist_sum_lt_two_mul_catKappaDiameter_iff.2 fun hk ↦ (hk.not_ge hκ.le).elim)
    (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  have hcos := Real.strictAntiOn_cos.antitoneOn
    ⟨comparisonAngleK_nonneg κ p _ _, comparisonAngleK_le_pi κ p _ _⟩
    ⟨comparisonAngleK_nonneg κ p x y, comparisonAngleK_le_pi κ p x y⟩ hang
  rw [cos_comparisonAngleK_of_nonpos hκ.le, cos_comparisonAngleK_of_nonpos hκ.le,
    comparisonCosK_of_neg hκ, comparisonCosK_of_neg hκ] at hcos
  have h12_px : dist p (AffineMap.lineMap p x (1 / 2 : ℝ)) = 1 / 2 := by
    rw [hγ.dist_source_apply ⟨by norm_num, by norm_num⟩, hpx, mul_one]
  have h12_py : dist p (AffineMap.lineMap p y (1 / 2 : ℝ)) = 1 / 2 := by
    rw [hσ.dist_source_apply ⟨by norm_num, by norm_num⟩, hpy, mul_one]
  have h12_xy : dist (AffineMap.lineMap p x (1 / 2 : ℝ)) (AffineMap.lineMap p y (1 / 2 : ℝ)) =
      1 / 2 := by
    rw [dist_eq_norm, show AffineMap.lineMap p x (1 / 2 : ℝ) - AffineMap.lineMap p y (1 / 2 : ℝ) =
        (1 / 2 : ℝ) • (x - y) by simp [AffineMap.lineMap_apply_module]; module,
      norm_smul, Real.norm_of_nonneg (by norm_num), ← dist_eq_norm, hxy, mul_one]
  rw [hpx, hpy, hxy, h12_px, h12_py, h12_xy] at hcos
  -- Step 3: Derive a contradiction from hyperbolic double-angle identities at u = sqrt(-kappa) / 2.
  set u := Real.sqrt (-κ) / 2
  have hu : 0 < u := div_pos (Real.sqrt_pos.2 (neg_pos.2 hκ)) two_pos
  have hr2 : Real.sqrt (-κ) = 2 * u := by dsimp only [u]; ring
  have hch_gt : 1 < Real.cosh u := Real.one_lt_cosh.2 hu.ne'
  have hsh_pos : 0 < Real.sinh u := Real.sinh_pos_iff.2 hu
  have hch2 : Real.cosh u ^ 2 = 1 + Real.sinh u ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq u]
  have hch_2u : Real.cosh (2 * u) = 2 * Real.cosh u ^ 2 - 1 := by
    linarith [Real.cosh_two_mul u, Real.cosh_sq_sub_sinh_sq u]
  have hl : (Real.cosh (Real.sqrt (-κ) * (1 / 2)) * Real.cosh (Real.sqrt (-κ) * (1 / 2)) -
      Real.cosh (Real.sqrt (-κ) * (1 / 2))) /
      (Real.sinh (Real.sqrt (-κ) * (1 / 2)) * Real.sinh (Real.sqrt (-κ) * (1 / 2))) =
      Real.cosh u / (Real.cosh u + 1) := by
    rw [hr2, show 2 * u * (1 / 2 : ℝ) = u by ring]
    field_simp [hsh_pos.ne', (show Real.cosh u + 1 ≠ 0 by linarith)]
    ring_nf; rw [hch2]; ring
  have hr_eq : (Real.cosh (Real.sqrt (-κ) * 1) * Real.cosh (Real.sqrt (-κ) * 1) -
      Real.cosh (Real.sqrt (-κ) * 1)) /
      (Real.sinh (Real.sqrt (-κ) * 1) * Real.sinh (Real.sqrt (-κ) * 1)) =
      (2 * Real.cosh u ^ 2 - 1) / (2 * Real.cosh u ^ 2) := by
    rw [mul_one, hr2, hch_2u, Real.sinh_two_mul u]
    field_simp [hsh_pos.ne', (show Real.cosh u ≠ 0 by linarith)]; rw [hch2]; ring
  have hden2 : 0 < 2 * Real.cosh u ^ 2 := mul_pos two_pos (sq_pos_of_pos (Real.cosh_pos u))
  rw [hl, hr_eq, div_le_div_iff₀ hden2 (by linarith)] at hcos
  nlinarith [hch_gt]

end Euclidean

end Metric

/-! ### 3. Spherical Model Spaces `SpaceForm.SphereSpace n c` -/

namespace SpaceForm.SphereSpace

open Metric

/-- Spherical linear interpolation `Metric.slerp` defines a minimizing geodesic segment on
`SpaceForm.SphereSpace n 1` between non-antipodal points. -/
theorem isGeodesicSegment_slerp {n : ℕ}
    {x y : SpaceForm.SphereSpace n 1} (hneg : x.val ≠ -y.val) :
    TauCeti.IsGeodesicSegment (fun t ↦ (⟨slerp x.val y.val t⟩ : SpaceForm.SphereSpace n 1))
      x y := by
  refine ⟨SphereSpace.ext (slerp_zero x.val y.val),
    SphereSpace.ext (slerp_one hneg), fun s hs t ht ↦ ?_⟩
  rw [sphereSpace_one_dist_eq, sphereSpace_one_dist_eq]
  set θ := Real.arccos ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), y.val⟫
  have hθ_mem : θ ∈ Ico (0 : ℝ) Real.pi := arccos_inner_mem_Ico_of_ne_neg hneg
  have hdot : ⟪(slerp x.val y.val s : EuclideanSpace ℝ (Fin (n + 1))), slerp x.val y.val t⟫ =
      Real.cos ((s - t) * θ) := by
    rcases eq_or_ne x.val y.val with heq | hne
    · rw [heq, slerp_self, slerp_self, real_inner_self_eq_norm_sq, y.norm_val, one_pow]
      have hθ0 : θ = 0 := by
        dsimp only [θ]; rw [heq, real_inner_self_eq_norm_sq, y.norm_val, one_pow, Real.arccos_one]
      rw [hθ0, mul_zero, Real.cos_zero]
    · have hθ_pos : 0 < θ := Real.arccos_pos.2 (lt_of_le_of_ne
        (inner_unitSphere_mem_Icc x.val y.val).2 fun h ↦
          hne ((inner_unitSphere_eq_one_iff x.val y.val).1 h))
      have hsin : Real.sin θ ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_mem.2).ne'
      have hcos : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), y.val⟫ = Real.cos θ :=
        (Real.cos_arccos (inner_unitSphere_mem_Icc x.val y.val).1
          (inner_unitSphere_mem_Icc x.val y.val).2).symm
      have hcos_yx : ⟪(y.val : EuclideanSpace ℝ (Fin (n + 1))), x.val⟫ = Real.cos θ := by
        rw [real_inner_comm, hcos]
      rw [coe_slerp_of_ne_of_ne_neg hne hneg, coe_slerp_of_ne_of_ne_neg hne hneg]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, x.norm_val, y.norm_val, one_pow]
      have hθ_eq : Real.arccos ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), y.val⟫ = θ := rfl
      rw [hθ_eq, hcos, hcos_yx]
      have hs_sub : Real.sin ((1 - s) * θ) =
          Real.sin θ * Real.cos (s * θ) - Real.cos θ * Real.sin (s * θ) := by
        rw [show (1 - s) * θ = θ - s * θ by ring, Real.sin_sub]
      have ht_sub : Real.sin ((1 - t) * θ) =
          Real.sin θ * Real.cos (t * θ) - Real.cos θ * Real.sin (t * θ) := by
        rw [show (1 - t) * θ = θ - t * θ by ring, Real.sin_sub]
      rw [show (s - t) * θ = s * θ - t * θ by ring, Real.cos_sub (s * θ) (t * θ),
        hs_sub, ht_sub]
      have hsq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
      field_simp [hsin]; ring_nf; rw [hsq]; ring
  have hst : |s - t| * θ ∈ Icc (0 : ℝ) Real.pi := by
    have : |s - t| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
    exact ⟨mul_nonneg (abs_nonneg _) hθ_mem.1,
      (mul_le_mul this hθ_mem.2.le hθ_mem.1 zero_le_one).trans (by linarith)⟩
  rw [hdot, ← Real.cos_abs, abs_mul, abs_of_nonneg hθ_mem.1, Real.arccos_cos hst.1 hst.2]

private lemma slerp_eq_of_antipodal_greatCircle {n : ℕ} {x y : SpaceForm.SphereSpace n 1}
    (hant : x.val = -y.val) (q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hxq : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), q⟫ = 0) :
    TauCeti.IsGeodesicSegment
      (fun t ↦ (⟨TauCeti.greatCircle x.val q hxq (t * Real.pi)⟩ : SpaceForm.SphereSpace n 1))
      x y := by
  refine ⟨SphereSpace.ext (Subtype.ext (by simp)),
    SphereSpace.ext (Subtype.ext (by simp [hant])), fun s hs t ht ↦ ?_⟩
  have hpxy : dist x y = Real.pi := by
    rw [sphereSpace_one_dist_eq, hant, coe_neg_sphere, inner_neg_left, real_inner_self_eq_norm_sq,
      y.norm_val]
    norm_num
  rw [hpxy, sphereSpace_one_dist_eq, TauCeti.inner_greatCircle]
  have h1 : |s - t| ≤ 1 := abs_sub_le_iff.2 ⟨by linarith [hs.2, ht.1], by linarith [hs.1, ht.2]⟩
  rw [show s * Real.pi - t * Real.pi = (s - t) * Real.pi by ring, ← Real.cos_abs, abs_mul,
    abs_of_pos Real.pi_pos, Real.arccos_cos (mul_nonneg (abs_nonneg _) Real.pi_pos.le)
      (by nlinarith [Real.pi_pos])]

/-- Every geodesic segment in `SpaceForm.SphereSpace n 1` between points at distance $< \pi$
agrees on `[0, 1]` with `Metric.slerp`. -/
theorem eqOn_slerp_of_isGeodesicSegment {n : ℕ}
    {x y : SpaceForm.SphereSpace n 1} {γ : ℝ → SpaceForm.SphereSpace n 1}
    (hd : dist x y < Real.pi) (hγ : TauCeti.IsGeodesicSegment γ x y) :
    EqOn γ (fun t ↦ ⟨slerp x.val y.val t⟩) (Icc 0 1) := by
  intro t ht
  have hneg : x.val ≠ -y.val := sphereSpace_one_val_ne_neg_of_dist_lt_pi hd
  rcases eq_or_ne x y with rfl | hxy
  · have h1 := hγ.dist_source_apply ht; rw [dist_self, mul_zero] at h1
    apply SphereSpace.ext; change (γ t).val = slerp x.val x.val t
    rw [slerp_self, ← dist_eq_zero.1 h1]
  set α := dist x y
  have hα_pos : 0 < α := dist_pos.2 hxy
  have hα_eq : Real.arccos ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), y.val⟫ = α := by
    rw [← sphereSpace_one_dist_eq]
  have hc1 : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), (γ t).val⟫ = Real.cos (t * α) := by
    rw [← hγ.dist_source_apply ht, ← sphereSpace_one_cos_dist_eq]
  have hc1' : ⟪((γ t).val : EuclideanSpace ℝ (Fin (n + 1))), x.val⟫ = Real.cos (t * α) := by
    rw [real_inner_comm]; exact hc1
  have hc2' : ⟪((γ t).val : EuclideanSpace ℝ (Fin (n + 1))), y.val⟫ = Real.cos ((1 - t) * α) := by
    rw [← hγ.dist_apply_target ht, ← sphereSpace_one_cos_dist_eq]
  have hc2 : ⟪(y.val : EuclideanSpace ℝ (Fin (n + 1))), (γ t).val⟫ = Real.cos ((1 - t) * α) := by
    rw [real_inner_comm]; exact hc2'
  have hsin_α : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα_pos hd).ne'
  set a₀ := Real.sin ((1 - t) * α) / Real.sin α
  set a₁ := Real.sin (t * α) / Real.sin α
  have hx_y : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), y.val⟫ = Real.cos α :=
    (sphereSpace_one_cos_dist_eq x y).symm
  have hy_x : ⟪(y.val : EuclideanSpace ℝ (Fin (n + 1))), x.val⟫ = Real.cos α := by
    rw [real_inner_comm]; exact hx_y
  have ha_cos : a₀ + a₁ * Real.cos α = Real.cos (t * α) :=
    sin_sub_add_sin_mul_cos_div hsin_α t
  have hb_cos : a₀ * Real.cos α + a₁ = Real.cos ((1 - t) * α) := by
    have h := sin_sub_add_sin_mul_cos_div hsin_α (1 - t)
    rw [show 1 - (1 - t) = t by ring] at h
    linarith [h]
  have hsum_id : a₀ * Real.cos (t * α) + a₁ * Real.cos ((1 - t) * α) = 1 := by
    have h1 := Real.sin_add ((1 - t) * α) (t * α)
    rw [show (1 - t) * α + t * α = α by ring] at h1
    dsimp only [a₀, a₁]; field_simp [hsin_α]; linarith [h1]
  have hnorm_sq : ‖(γ t).val -
      (a₀ • (x.val : EuclideanSpace ℝ (Fin (n + 1))) + a₁ • y.val)‖ ^ 2 = 0 := by
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_sub_left, inner_sub_right, inner_add_left, inner_add_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq,
      (γ t).norm_val, x.norm_val, y.norm_val, hc1, hc1', hc2, hc2', hx_y, hy_x,
      ← ha_cos, ← hb_cos]
    linarith [hsum_id, show a₀ * (a₀ + a₁ * Real.cos α) + a₁ * (a₀ * Real.cos α + a₁) =
      a₀ * Real.cos (t * α) + a₁ * Real.cos ((1 - t) * α) by rw [← ha_cos, ← hb_cos]]
  have hvec : ((γ t).val : EuclideanSpace ℝ (Fin (n + 1))) = a₀ • x.val + a₁ • y.val :=
    sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm_sq))
  apply SphereSpace.ext; apply Subtype.ext
  rw [coe_slerp_of_ne_of_ne_neg (fun e ↦ hxy (SphereSpace.ext e)) hneg, hα_eq]
  exact hvec

/-- Every positive-dimensional sphere `SpaceForm.SphereSpace n c` ($n \ge 1$) is a geodesic
metric space. -/
instance instIsGeodesicSpace (n : ℕ) [NeZero n] (c : ℝ) :
    TauCeti.IsGeodesicSpace (SpaceForm.SphereSpace n c) where
  exists_isGeodesicSegment x y := by
    have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.2 (NeZero.ne n)
    let e : SpaceForm.SphereSpace n 1 ≃ SpaceForm.SphereSpace n c :=
      ⟨fun a ↦ ⟨a.val⟩, fun a ↦ ⟨a.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have he (u v : SpaceForm.SphereSpace n 1) :
        dist (e u) (e v) = (1 / scale c) * dist u v := by
      change dist (⟨u.val⟩ : SpaceForm.SphereSpace n c) ⟨v.val⟩ = _
      rw [dist_eq, dist_eq_of_pos one_pos, Real.sqrt_one, div_one, div_eq_inv_mul, one_div]
    obtain ⟨γ, hγ⟩ : ∃ γ : ℝ → SpaceForm.SphereSpace n 1,
        TauCeti.IsGeodesicSegment γ ⟨x.val⟩ ⟨y.val⟩ := by
      by_cases hneg : x.val = -y.val
      · have hsum := Submodule.finrank_add_finrank_orthogonal
          (ℝ ∙ (x.val : EuclideanSpace ℝ (Fin (n + 1))))
        have htot : Module.finrank ℝ (EuclideanSpace ℝ (Fin (n + 1))) = n + 1 :=
          finrank_euclideanSpace_fin
        have h1 : Module.finrank ℝ (ℝ ∙ (x.val : EuclideanSpace ℝ (Fin (n + 1)))) = 1 :=
          finrank_span_singleton (ne_zero_of_mem_unit_sphere x.val)
        rw [h1, htot] at hsum
        have hpos : 0 < Module.finrank ℝ (ℝ ∙ (x.val : EuclideanSpace ℝ (Fin (n + 1))))ᗮ := by
          omega
        obtain ⟨q0, hq0_ne⟩ := Module.finrank_pos_iff_exists_ne_zero.1 hpos
        have hq0_coe_ne : (q0 : EuclideanSpace ℝ (Fin (n + 1))) ≠ 0 :=
          fun h0 ↦ hq0_ne (Subtype.ext h0)
        let q : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
          ⟨‖(q0 : EuclideanSpace ℝ (Fin (n + 1)))‖⁻¹ • (q0 : EuclideanSpace ℝ (Fin (n + 1))), by
            simp [norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.2 hq0_coe_ne)]⟩
        have hxq : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
            (q : EuclideanSpace ℝ (Fin (n + 1)))⟫ = 0 := by
          have h0 : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))),
              (q0 : EuclideanSpace ℝ (Fin (n + 1)))⟫ = 0 :=
            (Submodule.mem_orthogonal _ _).1 q0.2 _ (Submodule.mem_span_singleton_self _)
          dsimp only [q]; rw [real_inner_smul_right, h0, mul_zero]
        exact ⟨_, slerp_eq_of_antipodal_greatCircle hneg q hxq⟩
      · exact ⟨_, isGeodesicSegment_slerp hneg⟩
    exact ⟨e ∘ γ,
      congrArg (fun a : SpaceForm.SphereSpace n 1 ↦ (⟨a.val⟩ : SpaceForm.SphereSpace n c))
        hγ.source,
      congrArg (fun a : SpaceForm.SphereSpace n 1 ↦ (⟨a.val⟩ : SpaceForm.SphereSpace n c))
        hγ.target,
      fun s hs' t ht' ↦ by
        change dist (e (γ s)) (e (γ t)) = |s - t| * dist (e ⟨x.val⟩) (e ⟨y.val⟩)
        rw [he, he, hγ.dist_eq s hs' t ht']; ring⟩

end SpaceForm.SphereSpace

namespace Metric

section SphereModel

/-- **Unit-sphere $\mathrm{CAT}(1)$ theorem**: `SpaceForm.SphereSpace n 1` is a $\mathrm{CAT}(1)$
metric space for all $n \in \mathbb{N}$. -/
theorem isCATKappaSpace_one_sphereSpace_one (n : ℕ) :
    IsCATKappaSpace 1 (SpaceForm.SphereSpace n 1) := by
  refine ⟨inferInstance, fun x y hxy ↦ ?_, fun p x y γ σ hx hy hγ hσ hperim s hs t ht ↦ ?_⟩
  · -- Step 1: Join points at distance < pi via SLERP.
    have hxy_lt : dist x y < Real.pi := by
      simpa using edist_lt_catKappaDiameter_iff.1 hxy one_pos
    exact ⟨_, SpaceForm.SphereSpace.isGeodesicSegment_slerp
      (sphereSpace_one_val_ne_neg_of_dist_lt_pi hxy_lt)⟩
  · -- Step 2: Verify exact equality of spherical comparison cosines along SLERP hinges.
    have hdom := edist_lt_catKappaDiameter_of_perim_lt hperim
    have hpx_lt : dist p x < Real.pi := by
      simpa using edist_lt_catKappaDiameter_iff.1 hdom.1 one_pos
    have hpy_lt : dist p y < Real.pi := by
      simpa using edist_lt_catKappaDiameter_iff.1 hdom.2.1 one_pos
    have hγs := SpaceForm.SphereSpace.eqOn_slerp_of_isGeodesicSegment hpx_lt hγ
      (Ioc_subset_Icc_self hs)
    have hσt := SpaceForm.SphereSpace.eqOn_slerp_of_isGeodesicSegment hpy_lt hσ
      (Ioc_subset_Icc_self ht)
    have hpx_neg : p.val ≠ -x.val := sphereSpace_one_val_ne_neg_of_dist_lt_pi hpx_lt
    have hpy_neg : p.val ≠ -y.val := sphereSpace_one_val_ne_neg_of_dist_lt_pi hpy_lt
    set α := dist p x
    set β := dist p y
    have hα_pos : 0 < α := dist_pos.2 hx.symm
    have hβ_pos : 0 < β := dist_pos.2 hy.symm
    have hα_eq : Real.arccos ⟪(p.val : EuclideanSpace ℝ (Fin (n + 1))), x.val⟫ = α := by
      rw [← sphereSpace_one_dist_eq]
    have hβ_eq : Real.arccos ⟪(p.val : EuclideanSpace ℝ (Fin (n + 1))), y.val⟫ = β := by
      rw [← sphereSpace_one_dist_eq]
    have hds : dist p (γ s) = s * α := hγ.dist_source_apply (Ioc_subset_Icc_self hs)
    have hdt : dist p (σ t) = t * β := hσ.dist_source_apply (Ioc_subset_Icc_self ht)
    have hsin_α : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα_pos hpx_lt).ne'
    have hsin_β : Real.sin β ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hβ_pos hpy_lt).ne'
    have hsin_sα : Real.sin (s * α) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (mul_pos hs.1 hα_pos)
      ((mul_le_of_le_one_left hα_pos.le hs.2).trans_lt hpx_lt)).ne'
    have hsin_tβ : Real.sin (t * β) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (mul_pos ht.1 hβ_pos)
      ((mul_le_of_le_one_left hβ_pos.le ht.2).trans_lt hpy_lt)).ne'
    have hipx : ⟪(p.val : EuclideanSpace ℝ (Fin (n + 1))), x.val⟫ = Real.cos α :=
      (sphereSpace_one_cos_dist_eq p x).symm
    have hixp : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), p.val⟫ = Real.cos α := by
      rw [real_inner_comm]; exact hipx
    have hipy : ⟪(p.val : EuclideanSpace ℝ (Fin (n + 1))), y.val⟫ = Real.cos β :=
      (sphereSpace_one_cos_dist_eq p y).symm
    have hixy : ⟪(x.val : EuclideanSpace ℝ (Fin (n + 1))), y.val⟫ = Real.cos (dist x y) :=
      (sphereSpace_one_cos_dist_eq x y).symm
    set a₀ := Real.sin ((1 - s) * α) / Real.sin α
    set a₁ := Real.sin (s * α) / Real.sin α
    set b₀ := Real.sin ((1 - t) * β) / Real.sin β
    set b₁ := Real.sin (t * β) / Real.sin β
    have hist : Real.cos (dist (γ s) (σ t)) =
        ⟪a₀ • (p.val : EuclideanSpace ℝ (Fin (n + 1))) + a₁ • x.val,
          b₀ • (p.val : EuclideanSpace ℝ (Fin (n + 1))) + b₁ • y.val⟫ := by
      rw [sphereSpace_one_cos_dist_eq (γ s) (σ t), hγs, hσt,
        coe_slerp_of_ne_neg hpx_neg, coe_slerp_of_ne_neg hpy_neg,
        hα_eq, hβ_eq, slerpCoeff₀_eq_sin_div hα_pos.ne', slerpCoeff₁_eq_sin_div hα_pos.ne',
        slerpCoeff₀_eq_sin_div hβ_pos.ne', slerpCoeff₁_eq_sin_div hβ_pos.ne']
    have ha_cos : a₀ + a₁ * Real.cos α = Real.cos (s * α) :=
      sin_sub_add_sin_mul_cos_div hsin_α s
    have hb_cos : b₀ + b₁ * Real.cos β = Real.cos (t * β) :=
      sin_sub_add_sin_mul_cos_div hsin_β t
    have hist' : Real.cos (dist (γ s) (σ t)) - Real.cos (s * α) * Real.cos (t * β) =
        a₁ * b₁ * (Real.cos (dist x y) - Real.cos α * Real.cos β) := by
      rw [hist]
      simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_self_eq_norm_sq, p.norm_val, one_pow, mul_one]
      rw [hixp, hipy, hixy]
      have ha0 : a₀ = Real.cos (s * α) - a₁ * Real.cos α := by linarith [ha_cos]
      have hb0 : b₀ = Real.cos (t * β) - b₁ * Real.cos β := by linarith [hb_cos]
      rw [ha0, hb0]; ring
    have hcos_eq : comparisonCosK 1 p (γ s) (σ t) = comparisonCosK 1 p x y := by
      rw [comparisonCosK_def, comparisonCosK_def]
      simp only [show ¬(1 : ℝ) < 0 by norm_num, one_ne_zero, ↓reduceIte, Real.sqrt_one, one_mul,
        hds, hdt, hist']
      change _ = (Real.cos (dist x y) - Real.cos α * Real.cos β) / (Real.sin α * Real.sin β)
      dsimp only [a₁, b₁]
      generalize Real.sin α = S₁ at hsin_α ⊢
      generalize Real.sin β = S₂ at hsin_β ⊢
      generalize Real.sin (s * α) = S₃ at hsin_sα ⊢
      generalize Real.sin (t * β) = S₄ at hsin_tβ ⊢
      field_simp [hsin_α, hsin_β, hsin_sα, hsin_tβ]
    rw [comparisonAngleK_def, comparisonAngleK_def, hcos_eq]

/-- **Spherical $\mathrm{CAT}(\kappa)$ theorem**: for all $n \in \mathbb{N}$ and $0 < c \le \kappa$,
`SpaceForm.SphereSpace n c` is a $\mathrm{CAT}(\kappa)$ space. -/
theorem isCATKappaSpace_sphereSpace {n : ℕ} {c κ : ℝ} (hc : 0 < c) (hck : c ≤ κ) :
    IsCATKappaSpace κ (SpaceForm.SphereSpace n c) := by
  have h1 := isCATKappaSpace_one_sphereSpace_one n
  have hr : 0 < 1 / Real.sqrt c := div_pos one_pos (Real.sqrt_pos.2 hc)
  let e : SpaceForm.SphereSpace n 1 ≃ SpaceForm.SphereSpace n c :=
    ⟨fun x ↦ ⟨x.val⟩, fun x ↦ ⟨x.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he : ∀ u v : SpaceForm.SphereSpace n 1, dist (e u) (e v) = (1 / Real.sqrt c) * dist u v :=
    fun u v ↦ by
      change dist (⟨u.val⟩ : SpaceForm.SphereSpace n c) ⟨v.val⟩ = _
      rw [SpaceForm.SphereSpace.dist_eq_of_pos hc, SpaceForm.SphereSpace.dist_eq_of_pos one_pos,
        Real.sqrt_one, div_one, one_div_mul_eq_div]
  have hc_space := h1.map_of_dist_eq_mul hr e he
  rw [show 1 / (1 / Real.sqrt c) ^ 2 = c by
    rw [one_div_pow, one_div_div, Real.sq_sqrt hc.le, div_one]] at hc_space
  exact hc_space.mono_of_le hck

/-- Sharpness: for $n \ge 1$, $c > 0$, and $\kappa < c$, `SpaceForm.SphereSpace n c` fails to be a
$\mathrm{CAT}(\kappa)$ space. -/
theorem not_isCATKappaSpace_sphereSpace_of_lt {n : ℕ} (hn : 1 ≤ n) {c κ : ℝ} (hc : 0 < c)
    (hk : κ < c) : ¬ IsCATKappaSpace κ (SpaceForm.SphereSpace n c) := by
  intro h
  -- Step 1: Rescale to unit curvature and raise to kappa'' = max (kappa / c) (1 / 2) < 1.
  have hsc : 0 < Real.sqrt c := Real.sqrt_pos.2 hc
  let e : SpaceForm.SphereSpace n c ≃ SpaceForm.SphereSpace n 1 :=
    ⟨fun x ↦ ⟨x.val⟩, fun x ↦ ⟨x.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he : ∀ u v : SpaceForm.SphereSpace n c, dist (e u) (e v) = Real.sqrt c * dist u v :=
    fun u v ↦ by
      change dist (⟨u.val⟩ : SpaceForm.SphereSpace n 1) ⟨v.val⟩ = _
      rw [SpaceForm.SphereSpace.dist_eq_of_pos hc, SpaceForm.SphereSpace.dist_eq_of_pos one_pos,
        Real.sqrt_one, div_one, mul_div_cancel₀ _ hsc.ne']
  set κ' := κ / Real.sqrt c ^ 2
  have hck' : κ' < 1 := by dsimp only [κ']; rw [Real.sq_sqrt hc.le, div_lt_one hc]; exact hk
  let κ'' := max κ' (1 / 2)
  have hκ''_pos : 0 < κ'' := lt_of_lt_of_le (by norm_num) (le_max_right _ _)
  have hck : κ'' < 1 := max_lt hck' (by norm_num)
  have h1 := (h.map_of_dist_eq_mul hsc e he).mono_of_le (le_max_left κ' (1 / 2))
  -- Step 2: Construct an equilateral 2*pi/3 triangle (p, x, y) on a great circle (n >= 1).
  let i0 : Fin (n + 1) := ⟨0, by omega⟩
  let i1 : Fin (n + 1) := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let u0 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i0 1
  let u1 : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single i1 1
  have hu0 : ‖u0‖ = 1 := by simp [u0]
  have hu1 : ‖u1‖ = 1 := by simp [u1]
  have hu01 : ⟪u0, u1⟫ = 0 := by simp [u0, u1, EuclideanSpace.inner_single_left, hi]
  have hu10 : ⟪u1, u0⟫ = 0 := by rw [real_inner_comm]; exact hu01
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  let pS : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 := ⟨u0, mem_sphere_zero_iff_norm.2 hu0⟩
  let xS : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨(-1 / 2 : ℝ) • u0 + (Real.sqrt 3 / 2) • u1, mem_sphere_zero_iff_norm.2
      (norm_smul_add_smul_eq_one hu0 hu1 hu01 (by nlinarith))⟩
  let yS : sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1 :=
    ⟨(-1 / 2 : ℝ) • u0 + (-Real.sqrt 3 / 2) • u1, mem_sphere_zero_iff_norm.2
      (norm_smul_add_smul_eq_one hu0 hu1 hu01 (by nlinarith))⟩
  let p : SpaceForm.SphereSpace n 1 := ⟨pS⟩
  let x : SpaceForm.SphereSpace n 1 := ⟨xS⟩
  let y : SpaceForm.SphereSpace n 1 := ⟨yS⟩
  have hcos_2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have harc_neg_half : Real.arccos (-1 / 2 : ℝ) = 2 * Real.pi / 3 := by
    rw [← hcos_2pi3, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
  have hinner_px : ⟪(pS : EuclideanSpace ℝ (Fin (n + 1))),
      (xS : EuclideanSpace ℝ (Fin (n + 1)))⟫ = -1 / 2 := by
    simp only [pS, xS, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu0, hu01]; ring
  have hinner_py : ⟪(pS : EuclideanSpace ℝ (Fin (n + 1))),
      (yS : EuclideanSpace ℝ (Fin (n + 1)))⟫ = -1 / 2 := by
    simp only [pS, yS, inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
      hu0, hu01]; ring
  have hinner_xy : ⟪(xS : EuclideanSpace ℝ (Fin (n + 1))),
      (yS : EuclideanSpace ℝ (Fin (n + 1)))⟫ = -1 / 2 := by
    simp only [xS, yS, inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hu01, hu10]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu0, hu1]; nlinarith
  have hpx : dist p x = 2 * Real.pi / 3 := by
    rw [sphereSpace_one_dist_eq]
    change Real.arccos ⟪(pS : EuclideanSpace ℝ (Fin (n + 1))),
      (xS : EuclideanSpace ℝ (Fin (n + 1)))⟫ = _
    rw [hinner_px, harc_neg_half]
  have hpy : dist p y = 2 * Real.pi / 3 := by
    rw [sphereSpace_one_dist_eq]
    change Real.arccos ⟪(pS : EuclideanSpace ℝ (Fin (n + 1))),
      (yS : EuclideanSpace ℝ (Fin (n + 1)))⟫ = _
    rw [hinner_py, harc_neg_half]
  have hxy : dist x y = 2 * Real.pi / 3 := by
    rw [sphereSpace_one_dist_eq]
    change Real.arccos ⟪(xS : EuclideanSpace ℝ (Fin (n + 1))),
      (yS : EuclideanSpace ℝ (Fin (n + 1)))⟫ = _
    rw [hinner_xy, harc_neg_half]
  -- Step 3: Apply the CAT(kappa'') hinge inequality at midpoints s = t = 1/2.
  have hpx_neg : pS ≠ -xS := sphereSpace_one_val_ne_neg_of_dist_lt_pi (a := p) (b := x)
    (by linarith [Real.pi_pos])
  have hpy_neg : pS ≠ -yS := sphereSpace_one_val_ne_neg_of_dist_lt_pi (a := p) (b := y)
    (by linarith [Real.pi_pos])
  have hγ := SpaceForm.SphereSpace.isGeodesicSegment_slerp (x := p) (y := x) hpx_neg
  have hσ := SpaceForm.SphereSpace.isGeodesicSegment_slerp (x := p) (y := y) hpy_neg
  have hsq_lt : Real.sqrt κ'' < 1 := by rw [Real.sqrt_lt' one_pos, one_pow]; exact hck
  have hperim : edist p x + edist p y + edist x y < 2 * catKappaDiameter κ'' :=
    edist_sum_lt_two_mul_catKappaDiameter_iff.2 fun _ ↦ by
      rw [hpx, hpy, hxy, mul_div_assoc]
      have hdiv : Real.pi < Real.pi / Real.sqrt κ'' :=
        (lt_div_iff₀ (Real.sqrt_pos.2 hκ''_pos)).2 (by nlinarith [Real.pi_pos])
      rw [mul_div_assoc]; linarith
  have hang := h1.2.2 p x y _ _ (fun e ↦ by rw [e, dist_self] at hpx; linarith [Real.pi_pos])
    (fun e ↦ by rw [e, dist_self] at hpy; linarith [Real.pi_pos]) hγ hσ hperim
    (1 / 2) ⟨by norm_num, by norm_num⟩ (1 / 2) ⟨by norm_num, by norm_num⟩
  -- Step 4: Compare midpoint comparison angle (= pi) against outer comparison angle (< pi).
  have hnorm_px : ‖(pS : EuclideanSpace ℝ (Fin (n + 1))) + xS‖ = 1 := by
    dsimp only [pS, xS]
    rw [show u0 + ((-1 / 2 : ℝ) • u0 + (Real.sqrt 3 / 2) • u1) =
        (1 / 2 : ℝ) • u0 + (Real.sqrt 3 / 2) • u1 by module]
    exact norm_smul_add_smul_eq_one hu0 hu1 hu01 (by nlinarith)
  have hnorm_py : ‖(pS : EuclideanSpace ℝ (Fin (n + 1))) + yS‖ = 1 := by
    dsimp only [pS, yS]
    rw [show u0 + ((-1 / 2 : ℝ) • u0 + (-Real.sqrt 3 / 2) • u1) =
        (1 / 2 : ℝ) • u0 + (-Real.sqrt 3 / 2) • u1 by module]
    exact norm_smul_add_smul_eq_one hu0 hu1 hu01 (by nlinarith)
  have hm1 : (slerp pS xS (1 / 2) : EuclideanSpace ℝ (Fin (n + 1))) =
      (1 / 2 : ℝ) • u0 + (Real.sqrt 3 / 2) • u1 := by
    rw [coe_slerp_half_eq_inv_norm_smul hpx_neg, hnorm_px, inv_one, one_smul]
    dsimp only [pS, xS]; module
  have hm2 : (slerp pS yS (1 / 2) : EuclideanSpace ℝ (Fin (n + 1))) =
      (1 / 2 : ℝ) • u0 + (-Real.sqrt 3 / 2) • u1 := by
    rw [coe_slerp_half_eq_inv_norm_smul hpy_neg, hnorm_py, inv_one, one_smul]
    dsimp only [pS, yS]; module
  have hdm1 : dist p (⟨slerp pS xS (1 / 2)⟩ : SpaceForm.SphereSpace n 1) = Real.pi / 3 := by
    rw [hγ.dist_source_apply ⟨by norm_num, by norm_num⟩, hpx]; ring
  have hdm2 : dist p (⟨slerp pS yS (1 / 2)⟩ : SpaceForm.SphereSpace n 1) = Real.pi / 3 := by
    rw [hσ.dist_source_apply ⟨by norm_num, by norm_num⟩, hpy]; ring
  have hdm12 : dist (⟨slerp pS xS (1 / 2)⟩ : SpaceForm.SphereSpace n 1)
      (⟨slerp pS yS (1 / 2)⟩ : SpaceForm.SphereSpace n 1) = 2 * Real.pi / 3 := by
    rw [sphereSpace_one_dist_eq]
    change Real.arccos ⟪(slerp pS xS (1 / 2) : EuclideanSpace ℝ (Fin (n + 1))),
      (slerp pS yS (1 / 2) : EuclideanSpace ℝ (Fin (n + 1)))⟫ = _
    rw [hm1, hm2]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right,
      hu01, hu10]
    rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hu0, hu1]
    norm_num [h3]
    rw [show (1 / 4 + -Real.sqrt 3 / 2 * (Real.sqrt 3 / 2) : ℝ) = -1 / 2 by nlinarith,
      harc_neg_half]
  have hcos_neg1 : comparisonCosK κ'' p (⟨slerp pS xS (1 / 2)⟩ : SpaceForm.SphereSpace n 1)
      ⟨slerp pS yS (1 / 2)⟩ = -1 := by
    rw [comparisonCosK_def, hdm1, hdm2, hdm12]
    simp only [not_lt.2 hκ''_pos.le, hκ''_pos.ne', ↓reduceIte]
    set α := Real.sqrt κ'' * (Real.pi / 3)
    have hα_pos : 0 < α := mul_pos (Real.sqrt_pos.2 hκ''_pos) (by positivity)
    have hα_lt : α < Real.pi := by
      calc α = Real.sqrt κ'' * (Real.pi / 3) := rfl
        _ < 1 * (Real.pi / 3) := mul_lt_mul_of_pos_right hsq_lt (by positivity)
        _ < Real.pi := by linarith [Real.pi_pos]
    have hsn : Real.sin α ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hα_pos hα_lt).ne'
    rw [show Real.sqrt κ'' * (2 * Real.pi / 3) = 2 * α by dsimp only [α]; ring, Real.cos_two_mul α]
    have hsq := Real.sin_sq_add_cos_sq α
    generalize Real.sin α = S at hsn hsq ⊢
    generalize Real.cos α = C at hsq ⊢
    field_simp [hsn]; linarith
  have hpi_ang : comparisonAngleK κ'' p (⟨slerp pS xS (1 / 2)⟩ : SpaceForm.SphereSpace n 1)
      ⟨slerp pS yS (1 / 2)⟩ = Real.pi := by
    rw [comparisonAngleK_def, hcos_neg1, Real.arccos_neg_one]
  rw [hpi_ang] at hang
  have hcos_lt : -1 < comparisonCosK κ'' p x y := by
    rw [comparisonCosK_def, hpx, hpy, hxy]
    simp only [not_lt.2 hκ''_pos.le, hκ''_pos.ne', ↓reduceIte]
    set θ := Real.sqrt κ'' * (2 * Real.pi / 3)
    have hθ_pos : 0 < θ := mul_pos (Real.sqrt_pos.2 hκ''_pos) (by positivity)
    have hθ_lt : θ < 2 * Real.pi / 3 := by
      calc θ = Real.sqrt κ'' * (2 * Real.pi / 3) := rfl
        _ < 1 * (2 * Real.pi / 3) := mul_lt_mul_of_pos_right hsq_lt (by positivity)
        _ = 2 * Real.pi / 3 := one_mul _
    have hsn_pos : 0 < Real.sin θ :=
      Real.sin_pos_of_pos_of_lt_pi hθ_pos (hθ_lt.trans (by linarith [Real.pi_pos]))
    have hcos_gt : -1 / 2 < Real.cos θ := hcos_2pi3 ▸
      Real.strictAntiOn_cos ⟨hθ_pos.le, hθ_lt.le.trans (by linarith [Real.pi_pos])⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_lt
    have hcos_lt1 : Real.cos θ < 1 := Real.cos_zero ▸
      Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩
        ⟨hθ_pos.le, hθ_lt.le.trans (by linarith [Real.pi_pos])⟩ hθ_pos
    have hsq := Real.sin_sq_add_cos_sq θ
    have hnum_pos : 0 < (Real.cos θ - Real.cos θ * Real.cos θ) + Real.sin θ * Real.sin θ := by
      rw [show (Real.cos θ - Real.cos θ * Real.cos θ) + Real.sin θ * Real.sin θ =
          (1 - Real.cos θ) * (1 + 2 * Real.cos θ) by linear_combination hsq]
      exact mul_pos (sub_pos.2 hcos_lt1) (by linarith)
    rw [← sub_pos, sub_neg_eq_add, show (Real.cos θ - Real.cos θ * Real.cos θ) /
        (Real.sin θ * Real.sin θ) + 1 =
        ((Real.cos θ - Real.cos θ * Real.cos θ) + Real.sin θ * Real.sin θ) /
          (Real.sin θ * Real.sin θ) by field_simp [hsn_pos.ne']]
    exact div_pos hnum_pos (mul_pos hsn_pos hsn_pos)
  have hlt_pi : comparisonAngleK κ'' p x y < Real.pi := by
    rw [comparisonAngleK_def, Real.arccos_lt_pi]; exact hcos_lt
  exact hlt_pi.not_ge hang

end SphereModel

end Metric

/-! ### 4. Hyperbolic Model Spaces `SpaceForm.HyperbolicSpace n c` -/

namespace SpaceForm.HyperbolicSpace

open Metric

/-- Every hyperbolic model space `SpaceForm.HyperbolicSpace n c` is a geodesic metric space. -/
instance instIsGeodesicSpace (n : ℕ) (c : ℝ) :
    TauCeti.IsGeodesicSpace (SpaceForm.HyperbolicSpace n c) where
  exists_isGeodesicSegment x y := by
    have hs := scale_pos c
    let e : Rescaled (scale c)⁻¹ (inv_pos.2 hs)
        (HyperboloidSpace (EuclideanSpace ℝ (Fin n))) ≃ᵢ SpaceForm.HyperbolicSpace n c :=
      { toFun := fun a ↦ ⟨Rescaled.ofRescaled a⟩
        invFun := fun p ↦ Rescaled.toRescaled _ _ p.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        isometry_toFun := Isometry.of_dist_eq fun a b ↦ by simp [dist_eq, div_eq_inv_mul] }
    exact (TauCeti.IsGeodesicSpace.of_isometryEquiv e).exists_isGeodesicSegment x y

end SpaceForm.HyperbolicSpace

namespace Metric

section HyperbolicModel

/-- **Hyperbolic $\mathrm{CAT}(\kappa)$ theorem**: for all $n \in \mathbb{N}$, $c < 0$, and
$\kappa \ge c$, `SpaceForm.HyperbolicSpace n c` is a $\mathrm{CAT}(\kappa)$ space. -/
theorem isCATKappaSpace_hyperbolicSpace {n : ℕ} {c κ : ℝ} (hc : c < 0) (hck : c ≤ κ) :
    IsCATKappaSpace κ (SpaceForm.HyperbolicSpace n c) := by
  have : CompleteSpace (SpaceForm.HyperbolicSpace n (-1)) := inferInstance
  have hcat_neg1 : IsCATKappaSpace (-1) (SpaceForm.HyperbolicSpace n (-1)) := by
    rw [isCATKappaSpace_of_neg_iff (by norm_num)]
    refine ⟨inferInstance, ?_⟩
    let e : HyperboloidSpace (EuclideanSpace ℝ (Fin n)) ≃ᵢ
        SpaceForm.HyperbolicSpace n (-1) :=
      { toFun := fun a ↦ ⟨a⟩
        invFun := fun p ↦ p.val
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        isometry_toFun := Isometry.of_dist_eq fun a b ↦ by
          simp [SpaceForm.HyperbolicSpace.dist_eq_of_neg (by norm_num : (-1 : ℝ) < 0)] }
    exact HyperboloidSpace.isCATSpace_neg_one.of_isometryEquiv e
  have hinv : 0 < 1 / Real.sqrt (-c) := div_pos one_pos (Real.sqrt_pos.2 (neg_pos.2 hc))
  let e : SpaceForm.HyperbolicSpace n (-1) ≃ SpaceForm.HyperbolicSpace n c :=
    ⟨fun p ↦ ⟨p.val⟩, fun p ↦ ⟨p.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he : ∀ u v : SpaceForm.HyperbolicSpace n (-1),
      dist (e u) (e v) = (1 / Real.sqrt (-c)) * dist u v := fun u v ↦ by
    change dist (⟨u.val⟩ : SpaceForm.HyperbolicSpace n c) ⟨v.val⟩ = _
    rw [SpaceForm.HyperbolicSpace.dist_eq_of_neg hc,
      SpaceForm.HyperbolicSpace.dist_eq_of_neg (by norm_num : (-1 : ℝ) < 0),
      neg_neg, Real.sqrt_one, div_one, one_div_mul_eq_div]
  have hc_space := hcat_neg1.map_of_dist_eq_mul hinv e he
  rw [show (-1 : ℝ) / (1 / Real.sqrt (-c)) ^ 2 = c by
    rw [one_div_pow, div_div_eq_mul_div, div_one, Real.sq_sqrt (neg_pos.2 hc).le]; ring] at hc_space
  exact hc_space.mono_of_le hck

private lemma hyperbolic_ray_geodesic {n : ℕ} {a : ℝ} (ha : 0 < a)
    {e : EuclideanSpace ℝ (Fin n)} (he : ‖e‖ = 1) :
    let x := (SpaceForm.HyperbolicSpace.homeomorphEuclidean n (-1)).symm (Real.sinh a • e)
    let φ : ℝ → SpaceForm.HyperbolicSpace n (-1) := fun u ↦
      (SpaceForm.HyperbolicSpace.homeomorphEuclidean n (-1)).symm (Real.sinh (u * a) • e)
    TauCeti.IsGeodesicSegment φ SpaceForm.HyperbolicSpace.origin x ∧
      ∀ u : ℝ, ((φ u).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
        (Real.cosh (u * a), Real.sinh (u * a) • e) := by
  intro x φ
  have hφ_toH (w : ℝ) : ((φ w).toHyperboloid : ℝ × EuclideanSpace ℝ (Fin n)) =
      (Real.cosh (w * a), Real.sinh (w * a) • e) := by
    dsimp only [φ]
    rw [SpaceForm.HyperbolicSpace.coe_homeomorphEuclidean_symm_apply]
    have hnorm : ‖Real.sinh (w * a) • e‖ = |Real.sinh (w * a)| := by
      rw [norm_smul, he, mul_one, Real.norm_eq_abs]
    rw [hnorm, sq_abs, show 1 + Real.sinh (w * a) ^ 2 = Real.cosh (w * a) ^ 2 by
      linarith [Real.cosh_sq_sub_sinh_sq (w * a)], Real.sqrt_sq (Real.cosh_pos _).le]
  have hpx : dist SpaceForm.HyperbolicSpace.origin x = a := by
    have hc_eq : Real.cosh (dist SpaceForm.HyperbolicSpace.origin x) = Real.cosh a := by
      rw [hyperbolicSpace_neg_one_cosh_dist_eq, TauCeti.lorentzForm_apply,
        SpaceForm.HyperbolicSpace.coe_toHyperboloid_origin]
      have hx1 := hφ_toH 1; dsimp only [φ] at hx1; rw [one_mul] at hx1; rw [hx1]; simp
    exact Real.cosh_injOn dist_nonneg ha.le hc_eq
  refine ⟨⟨dist_eq_zero.1 (Real.cosh_injOn dist_nonneg le_rfl (by
    rw [hyperbolicSpace_neg_one_cosh_dist_eq, TauCeti.lorentzForm_apply, hφ_toH 0,
      SpaceForm.HyperbolicSpace.coe_toHyperboloid_origin]; simp)), ?_, fun u _ v _ ↦ ?_⟩, hφ_toH⟩
  · dsimp only [φ]; rw [one_mul]
  · have hcosh_uv : Real.cosh (dist (φ u) (φ v)) = Real.cosh (|u - v| * a) := by
      rw [hyperbolicSpace_neg_one_cosh_dist_eq, TauCeti.lorentzForm_apply, hφ_toH u, hφ_toH v]
      simp only [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, he,
        one_pow, mul_one, neg_sub]
      have ha_abs : |a| = a := abs_of_nonneg ha.le
      rw [← ha_abs, ← abs_mul, ha_abs, Real.cosh_abs,
        show (u - v) * a = u * a - v * a by ring, Real.cosh_sub]; ring
    rw [hpx]; exact Real.cosh_injOn dist_nonneg (mul_nonneg (abs_nonneg _) ha.le) hcosh_uv

private lemma tendsto_self_div_sinh_gt_zero :
    Tendsto (fun u : ℝ ↦ u / Real.sinh u) (𝓝[>] 0) (𝓝 1) := by
  have hd : HasDerivAt Real.sinh 1 0 := by simpa [Real.cosh_zero] using Real.hasDerivAt_sinh 0
  rw [hasDerivAt_iff_tendsto_slope] at hd
  have hs : Tendsto (fun u : ℝ ↦ Real.sinh u / u) (𝓝[>] 0) (𝓝 1) :=
    (hd.mono_left (nhdsWithin_mono 0 fun _ hx ↦ ne_of_gt hx)).congr fun _ ↦ by
      simp [slope_def_field]
  simpa [inv_div] using hs.inv₀ one_ne_zero

/-- Sharpness: for $n \ge 2$ and $\kappa < c < 0$, `SpaceForm.HyperbolicSpace n c` fails to be a
$\mathrm{CAT}(\kappa)$ space. -/
theorem not_isCATKappaSpace_hyperbolicSpace_of_lt {n : ℕ} (hn : 2 ≤ n) {c κ : ℝ} (hc : c < 0)
    (hk : κ < c) : ¬ IsCATKappaSpace κ (SpaceForm.HyperbolicSpace n c) := by
  intro h
  -- Step 1: Rescale H^n(c) to H^n(-1) and set r = sqrt(-kappa') > 1, a = log(N)/2.
  have hsc : 0 < Real.sqrt (-c) := Real.sqrt_pos.2 (neg_pos.2 hc)
  let e : SpaceForm.HyperbolicSpace n c ≃ SpaceForm.HyperbolicSpace n (-1) :=
    ⟨fun p ↦ ⟨p.val⟩, fun p ↦ ⟨p.val⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have he : ∀ u v : SpaceForm.HyperbolicSpace n c,
      dist (e u) (e v) = Real.sqrt (-c) * dist u v := fun u v ↦ by
    change dist (⟨u.val⟩ : SpaceForm.HyperbolicSpace n (-1)) ⟨v.val⟩ = _
    rw [SpaceForm.HyperbolicSpace.dist_eq_of_neg hc,
      SpaceForm.HyperbolicSpace.dist_eq_of_neg (by norm_num : (-1 : ℝ) < 0),
      neg_neg, Real.sqrt_one, div_one, mul_div_cancel₀ _ hsc.ne']
  have h1 := h.map_of_dist_eq_mul hsc e he
  set κ' := κ / Real.sqrt (-c) ^ 2
  have hk' : κ' < -1 := by
    dsimp only [κ']; rw [Real.sq_sqrt (neg_pos.2 hc).le, div_lt_iff₀ (neg_pos.2 hc)]; linarith
  have hk'_neg : κ' < 0 := hk'.trans (by norm_num)
  set r := Real.sqrt (-κ')
  have hr_gt : 1 < r := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by linarith)
  have hr_pos : 0 < r := zero_lt_one.trans hr_gt
  have h2pow : 1 < (2 : ℝ) ^ (1 - 1 / r) :=
    Real.one_lt_rpow (by norm_num) (sub_pos.2 ((div_lt_one hr_pos).2 hr_gt))
  set δ := (2 : ℝ) ^ (1 - 1 / r) - 1
  have hδ : 0 < δ := sub_pos.2 h2pow
  obtain ⟨N, hN⟩ := exists_nat_gt (max (4 / δ) 2)
  set a : ℝ := Real.log (N : ℝ) / 2
  have hN_gt : (2 : ℝ) < N := (le_max_right _ _).trans_lt hN
  have hN_pos : (0 : ℝ) < N := by linarith
  have ha_pos : 0 < a := div_pos (Real.log_pos (by linarith)) two_pos
  have ha2_exp : Real.exp (2 * a) = (N : ℝ) := by
    dsimp only [a]; rw [mul_div_cancel₀ _ two_ne_zero, Real.exp_log hN_pos]
  -- Step 2: Construct orthogonal rays from origin and show comparisonCosK(p; x, y) > 0.
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hi : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let e0 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i0 1
  let e1 : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i1 1
  have he0 : ‖e0‖ = 1 := by simp [e0]
  have he1 : ‖e1‖ = 1 := by simp [e1]
  have hinner : ⟪e0, e1⟫ = 0 := by simp [e0, e1, EuclideanSpace.inner_single_left, hi]
  let p : SpaceForm.HyperbolicSpace n (-1) := SpaceForm.HyperbolicSpace.origin
  let x := (SpaceForm.HyperbolicSpace.homeomorphEuclidean n (-1)).symm (Real.sinh a • e0)
  let y := (SpaceForm.HyperbolicSpace.homeomorphEuclidean n (-1)).symm (Real.sinh a • e1)
  obtain ⟨hφ, hφ_eq⟩ := hyperbolic_ray_geodesic ha_pos he0
  obtain ⟨hψ, hψ_eq⟩ := hyperbolic_ray_geodesic ha_pos he1
  have hpx : dist p x = a := by
    have hc_eq : Real.cosh (dist p x) = Real.cosh a := by
      rw [hyperbolicSpace_neg_one_cosh_dist_eq, TauCeti.lorentzForm_apply,
        SpaceForm.HyperbolicSpace.coe_toHyperboloid_origin]
      have hx1 := hφ_eq 1; dsimp only at hx1; rw [one_mul] at hx1; rw [hx1]; simp
    exact Real.cosh_injOn dist_nonneg ha_pos.le hc_eq
  have hpy : dist p y = a := by
    have hc_eq : Real.cosh (dist p y) = Real.cosh a := by
      rw [hyperbolicSpace_neg_one_cosh_dist_eq, TauCeti.lorentzForm_apply,
        SpaceForm.HyperbolicSpace.coe_toHyperboloid_origin]
      have hy1 := hψ_eq 1; dsimp only at hy1; rw [one_mul] at hy1; rw [hy1]; simp
    exact Real.cosh_injOn dist_nonneg ha_pos.le hc_eq
  have hcosh_xy : Real.cosh (dist x y) = Real.cosh a ^ 2 := by
    have hx1 := hφ_eq 1; have hy1 := hψ_eq 1; dsimp only at hx1 hy1; rw [one_mul] at hx1 hy1
    rw [hyperbolicSpace_neg_one_cosh_dist_eq, TauCeti.lorentzForm_apply, hx1, hy1]
    simp [real_inner_smul_left, real_inner_smul_right, hinner, sq]
  have hcos_xy_pos : 0 < comparisonCosK κ' p x y := by
    rw [comparisonCosK_of_neg hk'_neg, hpx, hpy]
    refine div_pos (sub_pos.2 ?_) (mul_pos (Real.sinh_pos_iff.2 (mul_pos hr_pos ha_pos))
      (Real.sinh_pos_iff.2 (mul_pos hr_pos ha_pos)))
    have he_c : Real.exp (dist x y) < (N : ℝ) / 2 * (1 + 4 / (N : ℝ)) := by
      have h1' : Real.exp (dist x y) < 2 * Real.cosh (dist x y) := by
        rw [Real.cosh_eq]; linarith [Real.exp_pos (-dist x y)]
      have h2' : 2 * Real.cosh a ^ 2 = ((N : ℝ) + 2 + (N : ℝ)⁻¹) / 2 := by
        rw [Real.cosh_eq, div_pow, show (Real.exp a + Real.exp (-a)) ^ 2 =
            Real.exp (2 * a) + 2 + Real.exp (-(2 * a)) by
          rw [two_mul, Real.exp_add, neg_add, Real.exp_add, Real.exp_neg]
          field_simp [Real.exp_ne_zero a]; ring, Real.exp_neg, ha2_exp]; ring
      have h3' : ((N : ℝ) + 2 + (N : ℝ)⁻¹) / 2 ≤ (N : ℝ) / 2 * (1 + 4 / (N : ℝ)) := by
        have : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_iff₀.2 (Or.inr (by linarith))
        field_simp [hN_pos.ne']; linarith
      linarith
    have h4_le : 1 + 4 / (N : ℝ) ≤ (2 : ℝ) ^ (1 - 1 / r) := by
      have h1' : 4 < δ * (N : ℝ) := by
        have := (div_lt_iff₀ hδ).1 ((le_max_left _ _).trans_lt hN); linarith
      have h4 : 4 / (N : ℝ) < δ := (div_lt_iff₀ hN_pos).2 h1'
      linarith
    have hr_exp : Real.exp (r * dist x y) ≤ (N : ℝ) ^ r / 2 := by
      have hpow : (Real.exp (dist x y)) ^ r ≤ ((N : ℝ) / 2 * (1 + 4 / (N : ℝ))) ^ r :=
        Real.rpow_le_rpow (Real.exp_pos _).le he_c.le hr_pos.le
      rw [← Real.exp_mul, mul_comm] at hpow
      have hpow2 : (1 + 4 / (N : ℝ)) ^ r ≤ (2 : ℝ) ^ (r - 1) := calc
        (1 + 4 / (N : ℝ)) ^ r ≤ ((2 : ℝ) ^ (1 - 1 / r)) ^ r :=
          Real.rpow_le_rpow (by positivity) h4_le hr_pos.le
        _ = (2 : ℝ) ^ ((1 - 1 / r) * r) := by rw [← Real.rpow_mul zero_le_two]
        _ = (2 : ℝ) ^ (r - 1) := by congr 1; field_simp [hr_pos.ne']
      calc
        Real.exp (r * dist x y) ≤ ((N : ℝ) / 2 * (1 + 4 / (N : ℝ))) ^ r := hpow
        _ = (N : ℝ) ^ r / (2 : ℝ) ^ r * (1 + 4 / (N : ℝ)) ^ r := by
            rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow hN_pos.le zero_le_two]
        _ ≤ (N : ℝ) ^ r / (2 : ℝ) ^ r * (2 : ℝ) ^ (r - 1) :=
            mul_le_mul_of_nonneg_left hpow2 (by positivity)
        _ = (N : ℝ) ^ r / 2 := by
            rw [Real.rpow_sub zero_lt_two, Real.rpow_one]
            field_simp [(Real.rpow_pos_of_pos zero_lt_two r).ne']
    have hch_rc : Real.cosh (r * dist x y) ≤ (N : ℝ) ^ r / 4 + 1 / 2 := by
      rw [Real.cosh_eq]
      linarith [Real.exp_le_one_iff.2
        (neg_nonpos.2 (mul_nonneg hr_pos.le (dist_nonneg (x := x) (y := y))))]
    have hch_ra : (N : ℝ) ^ r / 4 + 1 / 2 < Real.cosh (r * a) ^ 2 := by
      have hsq : Real.cosh (r * a) ^ 2 =
          (Real.exp (2 * (r * a)) + 2 + Real.exp (-(2 * (r * a)))) / 4 := by
        rw [Real.cosh_eq, div_pow, two_mul, Real.exp_add, neg_add, Real.exp_add, Real.exp_neg]
        field_simp [Real.exp_ne_zero (r * a)]; ring
      have hexp_N : Real.exp (2 * (r * a)) = (N : ℝ) ^ r := by
        rw [show 2 * (r * a) = (2 * a) * r by ring, Real.exp_mul, ha2_exp,
          Real.rpow_def_of_pos hN_pos]
      rw [hsq, hexp_N]; linarith [Real.exp_pos (-(2 * (r * a)))]
    linarith
  -- Step 3: Show comparisonCosK(kappa', p, gamma s, sigma s) -> 0 as s -> 0+.
  have hx_ne : x ≠ p := fun e ↦ by rw [e, dist_self] at hpx; exact ha_pos.ne' hpx.symm
  have hy_ne : y ≠ p := fun e ↦ by rw [e, dist_self] at hpy; exact ha_pos.ne' hpy.symm
  obtain ⟨γ, hγ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p x
  obtain ⟨σ, hσ⟩ := TauCeti.IsGeodesicSpace.exists_isGeodesicSegment p y
  have : TauCeti.IsCATZeroSpace (SpaceForm.HyperbolicSpace n (-1)) :=
    IsCATSpace.toIsCATZeroSpace ((isCATKappaSpace_of_neg_iff (by norm_num)).1
      (isCATKappaSpace_hyperbolicSpace (by norm_num) le_rfl)).2
  have hperim_s (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) :
      Real.cosh (dist (γ s) (σ s)) = Real.cosh (s * a) ^ 2 := by
    rw [hγ.eqOn hφ hs, hσ.eqOn hψ hs, hyperbolicSpace_neg_one_cosh_dist_eq,
      TauCeti.lorentzForm_apply, hφ_eq s, hψ_eq s]
    simp [real_inner_smul_left, real_inner_smul_right, hinner, sq]
  have hev : (fun s : ℝ ↦ comparisonCosK κ' p (γ s) (σ s)) =ᶠ[𝓝[>] 0]
      fun s : ℝ ↦ 1 - 2 * (Real.sinh (r * dist (γ s) (σ s) / 2) / Real.sinh (r * (s * a))) ^ 2 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    rw [comparisonCosK_of_neg hk'_neg, hγ.dist_source_apply hsI, hσ.dist_source_apply hsI, hpx, hpy]
    have hsh_pos : Real.sinh (r * (s * a)) ≠ 0 :=
      (Real.sinh_pos_iff.2 (mul_pos hr_pos (mul_pos hs.1 ha_pos))).ne'
    have h1' : Real.cosh (r * (s * a)) * Real.cosh (r * (s * a)) =
        1 + Real.sinh (r * (s * a)) ^ 2 := by linarith [Real.cosh_sq_sub_sinh_sq (r * (s * a))]
    have h2' : Real.cosh (r * dist (γ s) (σ s)) =
        1 + 2 * Real.sinh (r * dist (γ s) (σ s) / 2) ^ 2 := by
      have h2c := Real.cosh_two_mul (r * dist (γ s) (σ s) / 2)
      rw [show 2 * (r * dist (γ s) (σ s) / 2) = r * dist (γ s) (σ s) by ring] at h2c
      linarith [Real.cosh_sq_sub_sinh_sq (r * dist (γ s) (σ s) / 2)]
    have hsr : Real.sqrt (-κ') = r := rfl
    rw [hsr, show r * (s * a) = s * a * r by ring]
    rw [show r * (s * a) = s * a * r by ring] at hsh_pos h1'
    rw [h1', h2']; field_simp [hsh_pos]
    rw [show s * a * r = r * (s * a) by ring]; ring
  have h_sa : Tendsto (fun s : ℝ ↦ s * a) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.mul_const a : Tendsto (fun s : ℝ ↦ s * a) (𝓝 (0 : ℝ)) (𝓝 (0 * a)))
  have hd_tend : Tendsto (fun s : ℝ ↦ dist (γ s) (σ s)) (𝓝[>] 0) (𝓝 0) := by
    have hγ_t : Tendsto (fun s : ℝ ↦ dist p (γ s)) (𝓝[>] 0) (𝓝 0) :=
      h_sa.congr' (by filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
                      rw [hγ.dist_source_apply ⟨hs.1.le, hs.2.le⟩, hpx])
    have hσ_t : Tendsto (fun s : ℝ ↦ dist p (σ s)) (𝓝[>] 0) (𝓝 0) :=
      h_sa.congr' (by filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
                      rw [hσ.dist_source_apply ⟨hs.1.le, hs.2.le⟩, hpy])
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hγ_t.add hσ_t) (fun _ ↦ dist_nonneg) (fun s ↦ ?_)
    simpa only [dist_comm (γ s) p] using dist_triangle (γ s) p (σ s)
  have hdist_pos_fn {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < dist (γ s) (σ s) := by
    rw [← abs_zero, ← abs_of_nonneg (dist_nonneg (x := γ s) (y := σ s)), ← Real.cosh_lt_cosh,
      Real.cosh_zero, hperim_s s ⟨hs.1.le, hs.2.le⟩]
    exact one_lt_pow₀ (Real.one_lt_cosh.2 (mul_pos hs.1 ha_pos).ne') two_ne_zero
  have hq_ev : (fun s : ℝ ↦ Real.sinh (r * dist (γ s) (σ s) / 2) / Real.sinh (r * (s * a)))
      =ᶠ[𝓝[>] 0] fun s : ℝ ↦
        ((Real.sinh (r * dist (γ s) (σ s) / 2) / (r * dist (γ s) (σ s) / 2)) *
          ((dist (γ s) (σ s) / 2) / Real.sinh (dist (γ s) (σ s) / 2))) *
        (Real.sinh (s * a) / (s * a)) * ((r * (s * a)) / Real.sinh (r * (s * a))) /
          Real.sqrt 2 := by
    filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
    have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1.le, hs.2.le⟩
    have hdist_pos := hdist_pos_fn hs
    have hsh_half : Real.sinh (dist (γ s) (σ s) / 2) = Real.sinh (s * a) / Real.sqrt 2 := by
      have h1' : 2 * Real.sinh (dist (γ s) (σ s) / 2) ^ 2 = Real.sinh (s * a) ^ 2 := by
        have h2c := Real.cosh_two_mul (dist (γ s) (σ s) / 2)
        rw [mul_div_cancel₀ _ two_ne_zero, hperim_s s hsI] at h2c
        linarith [Real.cosh_sq_sub_sinh_sq (dist (γ s) (σ s) / 2), Real.cosh_sq_sub_sinh_sq (s * a)]
      exact (sq_eq_sq₀ (Real.sinh_nonneg_iff.2 (half_pos hdist_pos).le)
        (div_nonneg (Real.sinh_nonneg_iff.2 (mul_pos hs.1 ha_pos).le) (Real.sqrt_nonneg 2))).1
        (by rw [div_pow, Real.sq_sqrt zero_le_two]; linarith)
    rw [hsh_half]
    have hsnh := (Real.sinh_pos_iff.2 (mul_pos hr_pos (mul_pos hs.1 ha_pos))).ne'
    have hmul_eq : Real.sinh (r * (s * a)) = Real.sinh (r * s * a) := by ring_nf
    rw [hmul_eq] at hsnh ⊢
    field_simp [(mul_pos hs.1 ha_pos).ne', (mul_pos hr_pos (mul_pos hs.1 ha_pos)).ne',
      (half_pos hdist_pos).ne', (div_pos (mul_pos hr_pos hdist_pos) two_pos).ne',
      (Real.sinh_pos_iff.2 (half_pos hdist_pos)).ne', hsnh, (Real.sqrt_pos.2 zero_lt_two).ne']
    exact (mul_inv_cancel₀ hs.1.ne').symm
  have h_inv_sinh {f : ℝ → ℝ} (hf : Tendsto f (𝓝[>] 0) (𝓝[>] 0)) :
      Tendsto (fun s ↦ Real.sinh (f s) / f s) (𝓝[>] 0) (𝓝 1) :=
    ((tendsto_self_div_sinh_gt_zero.inv₀ one_ne_zero).comp hf).congr (fun _ ↦ by simp [inv_div])
      |>.trans (by simp)
  have htend_d_gt : Tendsto (fun s : ℝ ↦ dist (γ s) (σ s) / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using hd_tend.div_const 2,
      by filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs; exact half_pos (hdist_pos_fn hs)⟩
  have htend_rd_gt : Tendsto (fun s : ℝ ↦ r * dist (γ s) (σ s) / 2) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using (hd_tend.const_mul r).div_const 2,
      by filter_upwards [Ioo_mem_nhdsGT one_pos] with s hs
         exact div_pos (mul_pos hr_pos (hdist_pos_fn hs)) two_pos⟩
  have htend_sa_gt : Tendsto (fun s : ℝ ↦ s * a) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨h_sa,
      by filter_upwards [self_mem_nhdsWithin] with s hs; exact mul_pos hs ha_pos⟩
  have htend_rsa_gt : Tendsto (fun s : ℝ ↦ r * (s * a)) (𝓝[>] 0) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨by simpa using h_sa.const_mul r,
      by filter_upwards [self_mem_nhdsWithin] with s hs; exact mul_pos hr_pos (mul_pos hs ha_pos)⟩
  have hq_lim : Tendsto (fun s : ℝ ↦ Real.sinh (r * dist (γ s) (σ s) / 2) / Real.sinh (r * (s * a)))
      (𝓝[>] 0) (𝓝 (1 / Real.sqrt 2)) := by
    have hprod :=
      ((((h_inv_sinh htend_rd_gt).mul (tendsto_self_div_sinh_gt_zero.comp htend_d_gt)).mul
      (h_inv_sinh htend_sa_gt)).mul (tendsto_self_div_sinh_gt_zero.comp htend_rsa_gt)).div_const
      (Real.sqrt 2) |>.congr' hq_ev.symm
    simpa using hprod
  have hcos_lim : Tendsto (fun s : ℝ ↦
      1 - 2 * (Real.sinh (r * dist (γ s) (σ s) / 2) / Real.sinh (r * (s * a))) ^ 2)
      (𝓝[>] 0) (𝓝 0) := by
    have hlim : Tendsto (fun s : ℝ ↦
        1 - 2 * (Real.sinh (r * dist (γ s) (σ s) / 2) / Real.sinh (r * (s * a))) ^ 2)
        (𝓝[>] 0) (𝓝 (1 - 2 * (1 / Real.sqrt 2) ^ 2)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (2 : ℝ))).mul (hq_lim.pow 2))
    rwa [show 1 - 2 * (1 / Real.sqrt 2) ^ 2 = 0 by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]; norm_num] at hlim
  have hcos_tend : Tendsto (fun s : ℝ ↦ comparisonCosK κ' p (γ s) (σ s)) (𝓝[>] 0) (𝓝 0) :=
    hcos_lim.congr' hev.symm
  -- Step 4: Choose s in (0, 1] violating the CAT(kappa') hinge inequality.
  have : Filter.NeBot (𝓝[>] (0 : ℝ)) := nhdsWithin_Ioi_neBot le_rfl
  obtain ⟨s, hs_lt, hs_gt, hs_le⟩ :=
    ((hcos_tend.eventually (gt_mem_nhds hcos_xy_pos)).and (Ioo_mem_nhdsGT one_pos)).exists
  have hang := h1.2.2 p x y γ σ hx_ne hy_ne hγ hσ
    (edist_sum_lt_two_mul_catKappaDiameter_iff.2 fun hk'p ↦ (hk'p.not_ge hk'_neg.le).elim)
    s ⟨hs_gt, hs_le.le⟩ s ⟨hs_gt, hs_le.le⟩
  have hcos_ge := Real.strictAntiOn_cos.antitoneOn
    ⟨comparisonAngleK_nonneg κ' p (γ s) (σ s), comparisonAngleK_le_pi κ' p (γ s) (σ s)⟩
    ⟨comparisonAngleK_nonneg κ' p x y, comparisonAngleK_le_pi κ' p x y⟩ hang
  rw [cos_comparisonAngleK_of_nonpos hk'_neg.le,
    cos_comparisonAngleK_of_nonpos hk'_neg.le] at hcos_ge
  linarith

end HyperbolicModel

end Metric
