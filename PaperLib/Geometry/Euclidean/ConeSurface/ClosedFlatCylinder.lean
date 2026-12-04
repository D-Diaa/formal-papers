/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Analysis.Normed.Group.AddCircle
public import Mathlib.Analysis.Normed.Lp.ProdLp
public import TauCeti.Topology.JordanCurve.Basic
public import TauCeti.Topology.MetricSpace.Length

/-!
# Compact Flat Euclidean Cylinders

This module defines the compact flat Euclidean cylinder
$(\mathbb{R}/L\mathbb{Z}) \times [0, h]$ (`PaperLib.PolyhedralSurface.ClosedFlatCylinder`) as the
$\ell^2$ metric product `WithLp 2 (AddCircle L × Set.Icc (0 : ℝ) h)`, and establishes its product
distance formulas, emptiness/nonemptiness and compactness criteria, boundary circle and vertical
generator isometric embeddings, topological Jordan curve properties for the boundary circles,
vertical reflection symmetry, existence of shortest geodesic segments (`TauCeti.IsGeodesicSegment`),
and height-$0$ isometric collapse onto `AddCircle L`, all under standard Lean axioms.

## Main definitions

- `PaperLib.PolyhedralSurface.ClosedFlatCylinder`: the compact flat Euclidean cylinder
  `WithLp 2 (AddCircle L × Set.Icc (0 : ℝ) h)`.
- `PaperLib.PolyhedralSurface.ClosedFlatCylinder.bottomCircle`,
  `PaperLib.PolyhedralSurface.ClosedFlatCylinder.topCircle`: bottom ($\cdot, 0$) and top
  ($\cdot, h$) boundary circle maps `AddCircle L → ClosedFlatCylinder L h` for $0 \le h$.
- `PaperLib.PolyhedralSurface.ClosedFlatCylinder.verticalSegment`: vertical generator map
  `Set.Icc (0 : ℝ) h → ClosedFlatCylinder L h` at fixed angle $\theta \in \mathbb{R}/L\mathbb{Z}$.
- `PaperLib.PolyhedralSurface.ClosedFlatCylinder.heightReflect`: vertical reflection
  $(\theta, t) \mapsto (\theta, h - t)$ as a global self-isometry `≃ᵢ`.

## Main results

- `PaperLib.PolyhedralSurface.closedFlatCylinder_dist_eq` and
  `PaperLib.PolyhedralSurface.closedFlatCylinder_dist_sq`: exact product distance and squared
  distance formulas.
- `PaperLib.PolyhedralSurface.closedFlatCylinder_isEmpty_of_neg`,
  `PaperLib.PolyhedralSurface.closedFlatCylinder_nonempty_of_nonneg`, and
  `PaperLib.PolyhedralSurface.closedFlatCylinder_compactSpace`: emptiness for $h < 0$,
  nonemptiness for $0 \le h$, and compactness for $0 < L$.
- `PaperLib.PolyhedralSurface.ClosedFlatCylinder.isometry_bottomCircle`,
  `PaperLib.PolyhedralSurface.ClosedFlatCylinder.isometry_topCircle`,
  `PaperLib.PolyhedralSurface.ClosedFlatCylinder.dist_bottomCircle_topCircle_self`,
  `PaperLib.PolyhedralSurface.ClosedFlatCylinder.disjoint_range_bottomCircle_topCircle`,
  `PaperLib.PolyhedralSurface.ClosedFlatCylinder.isJordanCurve_range_bottomCircle`,
  `PaperLib.PolyhedralSurface.ClosedFlatCylinder.isJordanCurve_range_topCircle`, and
  `PaperLib.PolyhedralSurface.ClosedFlatCylinder.isometry_verticalSegment`: boundary circle
  isometries, vertical separation, disjointness, Jordan-curve properties, and vertical-generator
  isometries.
- `PaperLib.PolyhedralSurface.ClosedFlatCylinder.heightReflect_bottomCircle`,
  `PaperLib.PolyhedralSurface.ClosedFlatCylinder.heightReflect_topCircle`,
  `PaperLib.PolyhedralSurface.ClosedFlatCylinder.heightReflect_symm`, and
  `PaperLib.PolyhedralSurface.ClosedFlatCylinder.exists_isGeodesicSegment`: reflection action on
  boundary circles, involutivity, and existence of shortest geodesic segments for $0 < L$.
- `PaperLib.PolyhedralSurface.closedFlatCylinder_zero_isometryEquiv`: height-$0$ isometric
  collapse `ClosedFlatCylinder L 0 ≃ᵢ AddCircle L`.

## References

- A. D. Aleksandrov and V. A. Zalgaller, *Intrinsic Geometry of Surfaces*, Translations of
  Mathematical Monographs, vol. 15, American Mathematical Society, Providence, RI, 1967.
- D. Burago, Yu. Burago, and S. Ivanov, *A Course in Metric Geometry*, Graduate Studies in
  Mathematics, vol. 33, American Mathematical Society, Providence, RI, 2001, Chapters 2--3.
-/

public section

namespace PaperLib.PolyhedralSurface

/-- Compact flat Euclidean cylinder $(\mathbb{R}/L\mathbb{Z}) \times [0, h]$ of circumference
`L` and height `h`, equipped with the $\ell^2$ product metric (`WithLp 2`). -/
abbrev ClosedFlatCylinder (L h : ℝ) : Type :=
  WithLp 2 (AddCircle L × Set.Icc (0 : ℝ) h)

/-- Exact Euclidean product distance formula on `ClosedFlatCylinder L h`:
$\mathrm{dist}(x, y) = \sqrt{\mathrm{dist}(x_1, y_1)^2 + (x_2 - y_2)^2}$. -/
theorem closedFlatCylinder_dist_eq {L h : ℝ} (x y : ClosedFlatCylinder L h) :
    dist x y = Real.sqrt (dist x.fst y.fst ^ 2 + ((x.snd : ℝ) - (y.snd : ℝ)) ^ 2) := by
  rw [WithLp.prod_dist_eq_add (by norm_num : (0 : ℝ) < (2 : ENNReal).toReal),
    Subtype.dist_eq, Real.dist_eq]
  simp only [ENNReal.toReal_ofNat, Real.rpow_two, sq_abs, Real.sqrt_eq_rpow]

/-- Squared Euclidean product distance formula on `ClosedFlatCylinder L h`:
$\mathrm{dist}(x, y)^2 = \mathrm{dist}(x_1, y_1)^2 + (x_2 - y_2)^2$. -/
theorem closedFlatCylinder_dist_sq {L h : ℝ} (x y : ClosedFlatCylinder L h) :
    dist x y ^ 2 = dist x.fst y.fst ^ 2 + ((x.snd : ℝ) - (y.snd : ℝ)) ^ 2 := by
  rw [closedFlatCylinder_dist_eq, Real.sq_sqrt (by positivity)]

/-- For negative height $h < 0$, the closed flat cylinder `ClosedFlatCylinder L h` is empty. -/
theorem closedFlatCylinder_isEmpty_of_neg (L : ℝ) {h : ℝ} (hh : h < 0) :
    IsEmpty (ClosedFlatCylinder L h) :=
  ⟨fun x ↦ by
    obtain ⟨ht0, hth⟩ := Set.mem_Icc.mp x.snd.property
    linarith⟩

/-- For nonnegative height $0 \le h$, the closed flat cylinder `ClosedFlatCylinder L h` is
nonempty. -/
theorem closedFlatCylinder_nonempty_of_nonneg (L : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Nonempty (ClosedFlatCylinder L h) :=
  ⟨WithLp.toLp 2 (0, ⟨0, le_rfl, hh⟩)⟩

/-- When $0 < L$, `ClosedFlatCylinder L h` is a compact topological space. -/
theorem closedFlatCylinder_compactSpace (L h : ℝ) [Fact (0 < L)] :
    CompactSpace (ClosedFlatCylinder L h) := by
  have hIcc : CompactSpace (Set.Icc (0 : ℝ) h) := isCompact_iff_compactSpace.mp isCompact_Icc
  exact (WithLp.homeomorphProd 2 (AddCircle L) (Set.Icc (0 : ℝ) h)).symm.compactSpace

namespace ClosedFlatCylinder

/-- Bottom boundary circle $(\mathbb{R}/L\mathbb{Z}) \times \{0\}$ of `ClosedFlatCylinder L h`
for $0 \le h$. -/
def bottomCircle (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (θ : AddCircle L) : ClosedFlatCylinder L h :=
  WithLp.toLp 2 (θ, ⟨0, le_rfl, hh⟩)

/-- First coordinate of `bottomCircle`. -/
@[simp]
theorem bottomCircle_fst (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (θ : AddCircle L) :
    (bottomCircle L hh θ).fst = θ := by rfl

/-- Second coordinate of `bottomCircle`. -/
@[simp]
theorem bottomCircle_snd (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (θ : AddCircle L) :
    (bottomCircle L hh θ).snd = ⟨0, le_rfl, hh⟩ := by rfl

private lemma coe_bottomCircle_snd (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (θ : AddCircle L) :
    ((bottomCircle L hh θ).snd : ℝ) = 0 := by rfl

/-- Top boundary circle $(\mathbb{R}/L\mathbb{Z}) \times \{h\}$ of `ClosedFlatCylinder L h`
for $0 \le h$. -/
def topCircle (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (θ : AddCircle L) : ClosedFlatCylinder L h :=
  WithLp.toLp 2 (θ, ⟨h, hh, le_rfl⟩)

/-- First coordinate of `topCircle`. -/
@[simp]
theorem topCircle_fst (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (θ : AddCircle L) :
    (topCircle L hh θ).fst = θ := by rfl

/-- Second coordinate of `topCircle`. -/
@[simp]
theorem topCircle_snd (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (θ : AddCircle L) :
    (topCircle L hh θ).snd = ⟨h, hh, le_rfl⟩ := by rfl

private lemma coe_topCircle_snd (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (θ : AddCircle L) :
    ((topCircle L hh θ).snd : ℝ) = h := by rfl

/-- For $0 \le h$, the bottom boundary circle $\theta \mapsto (\theta, 0)$ is an isometric
embedding `AddCircle L → ClosedFlatCylinder L h`. -/
theorem isometry_bottomCircle (L : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Isometry (bottomCircle L hh) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  simp only [closedFlatCylinder_dist_eq, bottomCircle_fst, coe_bottomCircle_snd]
  rw [show dist u v ^ 2 + ((0 : ℝ) - 0) ^ 2 = dist u v ^ 2 by ring, Real.sqrt_sq dist_nonneg]

/-- For $0 \le h$, the top boundary circle $\theta \mapsto (\theta, h)$ is an isometric embedding
`AddCircle L → ClosedFlatCylinder L h`. -/
theorem isometry_topCircle (L : ℝ) {h : ℝ} (hh : 0 ≤ h) :
    Isometry (topCircle L hh) := by
  refine Isometry.of_dist_eq fun u v ↦ ?_
  simp only [closedFlatCylinder_dist_eq, topCircle_fst, coe_topCircle_snd]
  rw [show dist u v ^ 2 + ((h : ℝ) - h) ^ 2 = dist u v ^ 2 by ring, Real.sqrt_sq dist_nonneg]

/-- For $0 \le h$, the distance between the bottom and top boundary points above any angle
$\theta \in \mathbb{R}/L\mathbb{Z}$ equals the cylinder height $h$. -/
theorem dist_bottomCircle_topCircle_self (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (θ : AddCircle L) :
    dist (bottomCircle L hh θ) (topCircle L hh θ) = h := by
  rw [closedFlatCylinder_dist_eq, bottomCircle_fst, topCircle_fst,
    coe_bottomCircle_snd, coe_topCircle_snd, dist_self]
  rw [show (0 : ℝ) ^ 2 + (0 - h) ^ 2 = h ^ 2 by ring, Real.sqrt_sq hh]

/-- For strictly positive height $0 < h$, the bottom and top boundary circles are disjoint. -/
theorem disjoint_range_bottomCircle_topCircle (L : ℝ) {h : ℝ} (hh : 0 < h) :
    Disjoint (Set.range (bottomCircle L hh.le)) (Set.range (topCircle L hh.le)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨θ₁, rfl⟩ ⟨θ₂, hEq⟩
  have hsnd := congrArg (fun x : ClosedFlatCylinder L h ↦ (x.snd : ℝ)) hEq
  rw [coe_bottomCircle_snd, coe_topCircle_snd] at hsnd
  linarith

private lemma isJordanCurve_range_of_isometry_addCircle {L : ℝ} [hL : Fact (0 < L)]
    {X : Type*} [MetricSpace X] {f : AddCircle L → X} (hf : Isometry f) :
    TauCeti.IsJordanCurve (Set.range f) := by
  have huniv : TauCeti.IsJordanCurve (Set.univ : Set (AddCircle L)) :=
    TauCeti.isJordanCurve_iff.mpr
      ⟨(Homeomorph.Set.univ (AddCircle L)).trans (AddCircle.homeomorphCircle hL.out.ne')⟩
  exact Set.image_univ (f := f) ▸ huniv.image hf.continuous.continuousOn hf.injective.injOn

/-- For $L > 0$ and $0 \le h$, the bottom boundary circle is a topological Jordan curve in
`ClosedFlatCylinder L h`. -/
theorem isJordanCurve_range_bottomCircle (L : ℝ) [Fact (0 < L)] {h : ℝ} (hh : 0 ≤ h) :
    TauCeti.IsJordanCurve (Set.range (bottomCircle L hh)) :=
  isJordanCurve_range_of_isometry_addCircle (isometry_bottomCircle L hh)

/-- For $L > 0$ and $0 \le h$, the top boundary circle is a topological Jordan curve in
`ClosedFlatCylinder L h`. -/
theorem isJordanCurve_range_topCircle (L : ℝ) [Fact (0 < L)] {h : ℝ} (hh : 0 ≤ h) :
    TauCeti.IsJordanCurve (Set.range (topCircle L hh)) :=
  isJordanCurve_range_of_isometry_addCircle (isometry_topCircle L hh)

/-- Vertical generator $\{\theta\} \times [0, h] \hookrightarrow \mathrm{ClosedFlatCylinder}\ L\ h$
at angular coordinate $\theta \in \mathbb{R}/L\mathbb{Z}$. -/
def verticalSegment (L h : ℝ) (θ : AddCircle L) (t : Set.Icc (0 : ℝ) h) :
    ClosedFlatCylinder L h :=
  WithLp.toLp 2 (θ, t)

/-- First coordinate of `verticalSegment`. -/
@[simp]
theorem verticalSegment_fst (L h : ℝ) (θ : AddCircle L) (t : Set.Icc (0 : ℝ) h) :
    (verticalSegment L h θ t).fst = θ := by rfl

/-- Second coordinate of `verticalSegment`. -/
@[simp]
theorem verticalSegment_snd (L h : ℝ) (θ : AddCircle L) (t : Set.Icc (0 : ℝ) h) :
    (verticalSegment L h θ t).snd = t := by rfl

/-- Every vertical generator $t \mapsto (\theta, t)$ is an isometric embedding
`Set.Icc (0 : ℝ) h → ClosedFlatCylinder L h`. -/
theorem isometry_verticalSegment (L h : ℝ) (θ : AddCircle L) :
    Isometry (verticalSegment L h θ) := by
  refine Isometry.of_dist_eq fun s t ↦ ?_
  simp only [closedFlatCylinder_dist_eq, verticalSegment_fst, verticalSegment_snd, dist_self]
  rw [show (0 : ℝ) ^ 2 + ((s : ℝ) - (t : ℝ)) ^ 2 = |(s : ℝ) - (t : ℝ)| ^ 2 by rw [sq_abs]; ring]
  rw [Real.sqrt_sq (abs_nonneg _), Subtype.dist_eq, Real.dist_eq]

/-- Vertical reflection $(\theta, t) \mapsto (\theta, h - t)$ as a global self-isometry of
`ClosedFlatCylinder L h`. -/
def heightReflect (L h : ℝ) : ClosedFlatCylinder L h ≃ᵢ ClosedFlatCylinder L h where
  toFun x := WithLp.toLp 2 (x.fst, ⟨h - (x.snd : ℝ),
    sub_nonneg.mpr (Set.mem_Icc.mp x.snd.property).right,
    sub_le_self h (Set.mem_Icc.mp x.snd.property).left⟩)
  invFun x := WithLp.toLp 2 (x.fst, ⟨h - (x.snd : ℝ),
    sub_nonneg.mpr (Set.mem_Icc.mp x.snd.property).right,
    sub_le_self h (Set.mem_Icc.mp x.snd.property).left⟩)
  left_inv x := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl (Subtype.ext ?_)
    change h - (h - (x.snd : ℝ)) = (x.snd : ℝ)
    exact sub_sub_cancel h (x.snd : ℝ)
  right_inv x := by
    apply WithLp.ofLp_injective 2
    refine Prod.ext rfl (Subtype.ext ?_)
    change h - (h - (x.snd : ℝ)) = (x.snd : ℝ)
    exact sub_sub_cancel h (x.snd : ℝ)
  isometry_toFun := by
    refine Isometry.of_dist_eq fun x y ↦ ?_
    rw [closedFlatCylinder_dist_eq, closedFlatCylinder_dist_eq]
    congr 1
    rw [WithLp.toLp_fst, WithLp.toLp_fst]
    congr 1
    change ((h - (x.snd : ℝ)) - (h - (y.snd : ℝ))) ^ 2 = ((x.snd : ℝ) - (y.snd : ℝ)) ^ 2
    ring

/-- First coordinate of `heightReflect`. -/
@[simp]
theorem heightReflect_fst (L h : ℝ) (x : ClosedFlatCylinder L h) :
    (heightReflect L h x).fst = x.fst := by rfl

/-- Second coordinate of `heightReflect` in $\mathbb{R}$. -/
@[simp]
theorem heightReflect_snd (L h : ℝ) (x : ClosedFlatCylinder L h) :
    ((heightReflect L h x).snd : ℝ) = h - (x.snd : ℝ) := by rfl

/-- `heightReflect` is its own inverse equivalence. -/
@[simp]
theorem heightReflect_symm (L h : ℝ) :
    (heightReflect L h).symm = heightReflect L h :=
  IsometryEquiv.ext fun _ ↦ rfl

/-- `heightReflect` is an involution. -/
@[simp]
theorem heightReflect_heightReflect (L h : ℝ) (x : ClosedFlatCylinder L h) :
    heightReflect L h (heightReflect L h x) = x :=
  (heightReflect L h).left_inv x

/-- `heightReflect` sends `bottomCircle` to `topCircle`. -/
@[simp]
theorem heightReflect_bottomCircle (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (θ : AddCircle L) :
    heightReflect L h (bottomCircle L hh θ) = topCircle L hh θ := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext rfl (Subtype.ext ?_)
  change h - 0 = h
  exact sub_zero h

/-- `heightReflect` sends `topCircle` to `bottomCircle`. -/
@[simp]
theorem heightReflect_topCircle (L : ℝ) {h : ℝ} (hh : 0 ≤ h) (θ : AddCircle L) :
    heightReflect L h (topCircle L hh θ) = bottomCircle L hh θ := by
  apply WithLp.ofLp_injective 2
  refine Prod.ext rfl (Subtype.ext ?_)
  change h - h = 0
  exact sub_self h

private lemma addCircle_exists_rep_sub_eq_dist {L : ℝ} [hL : Fact (0 < L)] (u v : AddCircle L) :
    ∃ δ : ℝ, |δ| ≤ L / 2 ∧ |δ| = dist u v ∧ u + (δ : AddCircle L) = v := by
  have hL_pos : 0 < L := hL.out
  obtain ⟨t, ht⟩ := QuotientAddGroup.mk_surjective (v - u)
  let k : ℤ := ⌊(t + L / 2) / L⌋
  let δ : ℝ := t - (k : ℝ) * L
  have hk_le : (k : ℝ) ≤ (t + L / 2) / L := Int.floor_le _
  have hk_lt : (t + L / 2) / L < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h1 : (k : ℝ) * L ≤ t + L / 2 := (le_div_iff₀ hL_pos).mp hk_le
  have h2 : t + L / 2 < ((k : ℝ) + 1) * L := (div_lt_iff₀ hL_pos).mp hk_lt
  have hδ_le : |δ| ≤ L / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hδ_abs : |δ| ≤ |L| / 2 := by
    rw [abs_of_pos hL_pos]
    exact hδ_le
  have hcoe_δ : (δ : AddCircle L) = v - u := by
    change QuotientAddGroup.mk δ = v - u
    rw [← ht, QuotientAddGroup.eq]
    refine ⟨k, ?_⟩
    dsimp only [δ]
    rw [zsmul_eq_mul]
    ring
  have hnorm_δ : ‖(δ : AddCircle L)‖ = |δ| :=
    (AddCircle.norm_coe_eq_abs_iff L hL_pos.ne').mpr hδ_abs
  refine ⟨δ, hδ_le, ?_, ?_⟩
  · rw [← hnorm_δ, hcoe_δ, ← dist_eq_norm, dist_comm]
  · rw [hcoe_δ]
    abel

/-- Every pair of points on `ClosedFlatCylinder L h` ($0 < L$) is joined by a constant-speed
shortest geodesic segment (`TauCeti.IsGeodesicSegment`). -/
theorem exists_isGeodesicSegment {L h : ℝ} [hL : Fact (0 < L)]
    (x y : ClosedFlatCylinder L h) :
    ∃ γ : ℝ → ClosedFlatCylinder L h, TauCeti.IsGeodesicSegment γ x y := by
  obtain ⟨δ, hδ_le, hδ_abs, hδ_add⟩ := addCircle_exists_rep_sub_eq_dist x.fst y.fst
  let τ : ℝ → ℝ := fun t ↦ max 0 (min 1 t)
  have hτ_mem (t : ℝ) : τ t ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨le_max_left 0 _, max_le zero_le_one (min_le_left 1 t)⟩
  have hτ_eq {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) : τ t = t := by
    obtain ⟨ht0, ht1⟩ := Set.mem_Icc.mp ht
    simp only [τ, min_eq_right ht1, max_eq_right ht0]
  have hmem (t : ℝ) : AffineMap.lineMap (x.snd : ℝ) (y.snd : ℝ) (τ t) ∈ Set.Icc (0 : ℝ) h := by
    rw [AffineMap.lineMap_apply_ring]
    obtain ⟨hx0, hxh⟩ := Set.mem_Icc.mp x.snd.property
    obtain ⟨hy0, hyh⟩ := Set.mem_Icc.mp y.snd.property
    obtain ⟨ht0, ht1⟩ := Set.mem_Icc.mp (hτ_mem t)
    exact ⟨by nlinarith, by nlinarith⟩
  let γ : ℝ → ClosedFlatCylinder L h := fun t ↦
    WithLp.toLp 2 (x.fst + ((τ t * δ : ℝ) : AddCircle L),
      ⟨AffineMap.lineMap (x.snd : ℝ) (y.snd : ℝ) (τ t), hmem t⟩)
  refine ⟨γ, {
    source := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ (Subtype.ext ?_)
      · have hτ0 : τ 0 = 0 := by simp only [τ, min_eq_right zero_le_one, max_self]
        change x.fst + ((τ 0 * δ : ℝ) : AddCircle L) = x.fst
        rw [hτ0, zero_mul, AddCircle.coe_zero, add_zero]
      · have hτ0 : τ 0 = 0 := by simp only [τ, min_eq_right zero_le_one, max_self]
        change AffineMap.lineMap (x.snd : ℝ) (y.snd : ℝ) (τ 0) = (x.snd : ℝ)
        rw [hτ0, AffineMap.lineMap_apply_zero]
    target := by
      apply WithLp.ofLp_injective 2
      refine Prod.ext ?_ (Subtype.ext ?_)
      · have hτ1 : τ 1 = 1 := by simp only [τ, min_self, max_eq_right zero_le_one]
        change x.fst + ((τ 1 * δ : ℝ) : AddCircle L) = y.fst
        rw [hτ1, one_mul, hδ_add]
      · have hτ1 : τ 1 = 1 := by simp only [τ, min_self, max_eq_right zero_le_one]
        change AffineMap.lineMap (x.snd : ℝ) (y.snd : ℝ) (τ 1) = (y.snd : ℝ)
        rw [hτ1, AffineMap.lineMap_apply_one]
    dist_eq := fun s hs t ht ↦ by
      obtain ⟨hs0, hs1⟩ := Set.mem_Icc.mp hs
      obtain ⟨ht0, ht1⟩ := Set.mem_Icc.mp ht
      have hfst : dist (γ s).fst (γ t).fst = |s - t| * dist x.fst y.fst := by
        have hsub : (γ s).fst - (γ t).fst = (((s - t) * δ : ℝ) : AddCircle L) := by
          change (x.fst + ((τ s * δ : ℝ) : AddCircle L)) -
              (x.fst + ((τ t * δ : ℝ) : AddCircle L)) =
            (((s - t) * δ : ℝ) : AddCircle L)
          rw [hτ_eq hs, hτ_eq ht,
            show x.fst + ((s * δ : ℝ) : AddCircle L) - (x.fst + ((t * δ : ℝ) : AddCircle L)) =
              ((s * δ : ℝ) : AddCircle L) - ((t * δ : ℝ) : AddCircle L) by abel,
            ← AddCircle.coe_sub, show s * δ - t * δ = (s - t) * δ by ring]
        have hst_le : |s - t| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
        have hprod_le : |(s - t) * δ| ≤ |L| / 2 := by
          rw [abs_mul, abs_of_pos hL.out]
          calc |s - t| * |δ|
            _ ≤ 1 * (L / 2) := mul_le_mul hst_le hδ_le (abs_nonneg δ) zero_le_one
            _ = L / 2 := one_mul _
        have hnorm : ‖(((s - t) * δ : ℝ) : AddCircle L)‖ = |(s - t) * δ| :=
          (AddCircle.norm_coe_eq_abs_iff L hL.out.ne').mpr hprod_le
        rw [dist_eq_norm, hsub, hnorm, abs_mul, hδ_abs]
      have hsnd : (((γ s).snd : ℝ) - ((γ t).snd : ℝ)) ^ 2 =
          |s - t| ^ 2 * ((x.snd : ℝ) - (y.snd : ℝ)) ^ 2 := by
        change (AffineMap.lineMap (x.snd : ℝ) (y.snd : ℝ) (τ s) -
            AffineMap.lineMap (x.snd : ℝ) (y.snd : ℝ) (τ t)) ^ 2 =
          |s - t| ^ 2 * ((x.snd : ℝ) - (y.snd : ℝ)) ^ 2
        rw [hτ_eq hs, hτ_eq ht, AffineMap.lineMap_apply_ring, AffineMap.lineMap_apply_ring,
          sq_abs]
        ring
      rw [closedFlatCylinder_dist_eq, hfst, hsnd, closedFlatCylinder_dist_eq,
        show (|s - t| * dist x.fst y.fst) ^ 2 + |s - t| ^ 2 * ((x.snd : ℝ) - (y.snd : ℝ)) ^ 2 =
            |s - t| ^ 2 * (dist x.fst y.fst ^ 2 + ((x.snd : ℝ) - (y.snd : ℝ)) ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg _)]
  }⟩

end ClosedFlatCylinder

/-- For every circumference $L \in \mathbb{R}$, the height-$0$ cylinder `ClosedFlatCylinder L 0` is
globally isometric to `AddCircle L`. -/
theorem closedFlatCylinder_zero_isometryEquiv (L : ℝ) :
    Nonempty (ClosedFlatCylinder L 0 ≃ᵢ AddCircle L) := by
  refine ⟨{
    toFun := fun x ↦ x.fst
    invFun := fun u ↦ WithLp.toLp 2 (u, ⟨0, le_rfl, le_rfl⟩)
    left_inv := fun x ↦ by
      apply WithLp.ofLp_injective 2
      refine Prod.ext rfl (Subtype.ext ?_)
      obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp x.snd.property
      change (0 : ℝ) = (x.snd : ℝ)
      exact (le_antisymm hx1 hx0).symm
    right_inv := fun _ ↦ rfl
    isometry_toFun := by
      refine Isometry.of_dist_eq fun x y ↦ ?_
      obtain ⟨hx0, hx1⟩ := Set.mem_Icc.mp x.snd.property
      obtain ⟨hy0, hy1⟩ := Set.mem_Icc.mp y.snd.property
      have hx : (x.snd : ℝ) = 0 := le_antisymm hx1 hx0
      have hy : (y.snd : ℝ) = 0 := le_antisymm hy1 hy0
      rw [closedFlatCylinder_dist_eq, hx, hy,
        show dist x.fst y.fst ^ 2 + ((0 : ℝ) - 0) ^ 2 = dist x.fst y.fst ^ 2 by ring,
        Real.sqrt_sq dist_nonneg]
  }⟩

end PaperLib.PolyhedralSurface
