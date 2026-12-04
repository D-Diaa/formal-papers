/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.Convex.Exposed
public import PaperLib.Optimization.Convex.PolyhedralErrorBound
public import PaperLib.Optimization.Combinatorial.PseudoBoolean.Decomposition
public import TauCeti.Analysis.Convex.Polyhedron.Boundary

import Mathlib.Analysis.Convex.KreinMilman
import TauCeti.Geometry.Convex.Cone.MinkowskiWeyl

/-!
# Set-Valued Lipschitz Continuity and Finite-Dimensional Polyhedral Face Geometry

Core variational-analytic definitions and finite-dimensional polyhedral geometry:
1. Multifunction restrictions (`VariationalAnalysis.restrictMultifunction`) over
   `MonotoneOperator.effectiveDomain` and `MonotoneOperator.graph`, and Pompeiu–Hausdorff
   set-valued Lipschitz continuity (`VariationalAnalysis.IsSetLipschitzWithOn`,
   `VariationalAnalysis.IsSetLipschitzOn`), including closed-ball Minkowski-sum inclusion
   equivalence and specialization to classical `LipschitzOnWith`.
2. Closure of `TauCeti.IsConvexPolyhedron` under linear and continuous affine images, coordinate
   projections, Minkowski sums, and finitely generated pointed cones in arbitrary
   finite-dimensional real normed spaces.
3. Active-constraint characterizations of relative interiors, affine spans, exposed faces, and
   extreme-point convex-hull representations of compact half-space polyhedra.

## Main declarations

- `VariationalAnalysis.restrictMultifunction`, `VariationalAnalysis.restrictMultifunction_def`,
  `VariationalAnalysis.mem_restrictMultifunction_iff`,
  `VariationalAnalysis.effectiveDomain_restrictMultifunction`,
  `VariationalAnalysis.graph_restrictMultifunction`, `VariationalAnalysis.IsSetLipschitzWithOn`,
  `VariationalAnalysis.isSetLipschitzWithOn_iff`,
  `VariationalAnalysis.isSetLipschitzWithOn_iff_subset_add_smul_closedBall`,
  `VariationalAnalysis.IsSetLipschitzWithOn.lipschitzOnWith_of_singleton`,
  `VariationalAnalysis.IsSetLipschitzWithOn.of_lipschitzOnWith`,
  `VariationalAnalysis.IsSetLipschitzOn`, `VariationalAnalysis.isSetLipschitzOn_iff`.
- `VariationalAnalysis.isConvexPolyhedron_linear_image`,
  `VariationalAnalysis.isConvexPolyhedron_continuousAffineMap_image`,
  `VariationalAnalysis.isConvexPolyhedron_fst_image_prod`,
  `VariationalAnalysis.isConvexPolyhedron_snd_image_prod`,
  `VariationalAnalysis.isConvexPolyhedron_add_finDim`,
  `VariationalAnalysis.isConvexPolyhedron_finsetSum_finDim`,
  `VariationalAnalysis.isConvexPolyhedron_of_pointedCone_fg`,
  `VariationalAnalysis.isConvexPolyhedron_pointedCone_hull`.
- `VariationalAnalysis.eq_zero_of_mem_intrinsicInterior_halfspace`,
  `VariationalAnalysis.lt_of_mem_intrinsicInterior_halfspace`,
  `VariationalAnalysis.affineSpan_halfspace_eq`,
  `VariationalAnalysis.isExposed_polyhedron_eq_tight`,
  `VariationalAnalysis.isExposed_polyhedron_iff_exists_active`,
  `VariationalAnalysis.intrinsicInterior_isExposed_polyhedron_eq`,
  `VariationalAnalysis.finite_extremePoints_polyhedron`,
  `VariationalAnalysis.convexHull_extremePoints_of_polyhedron_isCompact`.
-/

public section

open Set
open scoped Pointwise

namespace VariationalAnalysis

/-! ### Multifunction restrictions and set-valued Lipschitz continuity -/

section Multifunction

variable {E F : Type*}

/-- Restriction of a set-valued map `G : E → Set F` to `Ω : Set E`, returning `G x` on `Ω` and
`∅` outside `Ω`. -/
def restrictMultifunction (G : E → Set F) (Ω : Set E) (x : E) : Set F :=
  {y ∈ G x | x ∈ Ω}

/-- Definitional unfolding of `VariationalAnalysis.restrictMultifunction`. -/
theorem restrictMultifunction_def (G : E → Set F) (Ω : Set E) (x : E) :
    restrictMultifunction G Ω x = {y ∈ G x | x ∈ Ω} := by
  ext y; rfl

/-- Membership characterization for `VariationalAnalysis.restrictMultifunction`. -/
@[simp, grind =]
theorem mem_restrictMultifunction_iff {G : E → Set F} {Ω : Set E} {x : E} {y : F} :
    y ∈ restrictMultifunction G Ω x ↔ x ∈ Ω ∧ y ∈ G x := by
  simp [restrictMultifunction_def, and_comm]

/-- On `Ω`, `restrictMultifunction G Ω x` equals `G x`. -/
@[simp]
theorem restrictMultifunction_of_mem {G : E → Set F} {Ω : Set E} {x : E} (hx : x ∈ Ω) :
    restrictMultifunction G Ω x = G x := by
  ext y; simp [hx]

/-- Outside `Ω`, `restrictMultifunction G Ω x` is empty. -/
@[simp]
theorem restrictMultifunction_of_notMem {G : E → Set F} {Ω : Set E} {x : E} (hx : x ∉ Ω) :
    restrictMultifunction G Ω x = ∅ := by
  ext y; simp [hx]

/-- The effective domain of `restrictMultifunction G Ω` is
`Ω ∩ MonotoneOperator.effectiveDomain G`. -/
@[simp]
theorem effectiveDomain_restrictMultifunction (G : E → Set F) (Ω : Set E) :
    MonotoneOperator.effectiveDomain (restrictMultifunction G Ω) =
      Ω ∩ MonotoneOperator.effectiveDomain G := by
  ext x
  simp only [MonotoneOperator.mem_effectiveDomain_iff, mem_inter_iff]
  constructor
  · rintro ⟨y, hy⟩
    rw [mem_restrictMultifunction_iff] at hy
    exact ⟨hy.1, y, hy.2⟩
  · rintro ⟨hx, y, hy⟩
    exact ⟨y, mem_restrictMultifunction_iff.mpr ⟨hx, hy⟩⟩

/-- The graph of `restrictMultifunction G Ω` is `MonotoneOperator.graph G ∩ (Ω ×ˢ Set.univ)`. -/
theorem graph_restrictMultifunction (G : E → Set F) (Ω : Set E) :
    MonotoneOperator.graph (restrictMultifunction G Ω) =
      MonotoneOperator.graph G ∩ (Ω ×ˢ Set.univ) := by
  ext ⟨x, y⟩
  simp [and_comm]

end Multifunction

section SetLipschitz

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]

/-- A multifunction `G : E → Set F` is Lipschitz continuous on `X ⊆ E` with constant `κ ≥ 0`
if `G x` is nonempty and closed for every `x ∈ X`, and for all `x', x ∈ X` and `y' ∈ G x'`,
there exists `y ∈ G x` with `‖y' - y‖ ≤ κ * ‖x' - x‖`. -/
def IsSetLipschitzWithOn (G : E → Set F) (X : Set E) (κ : ℝ) : Prop :=
  0 ≤ κ ∧ (∀ x ∈ X, (G x).Nonempty ∧ IsClosed (G x)) ∧
    ∀ x' ∈ X, ∀ x ∈ X, ∀ y' ∈ G x', ∃ y ∈ G x, ‖y' - y‖ ≤ κ * ‖x' - x‖

/-- Definitional unfolding of `VariationalAnalysis.IsSetLipschitzWithOn`. -/
theorem isSetLipschitzWithOn_def (G : E → Set F) (X : Set E) (κ : ℝ) :
    IsSetLipschitzWithOn G X κ =
      (0 ≤ κ ∧ (∀ x ∈ X, (G x).Nonempty ∧ IsClosed (G x)) ∧
        ∀ x' ∈ X, ∀ x ∈ X, ∀ y' ∈ G x', ∃ y ∈ G x, ‖y' - y‖ ≤ κ * ‖x' - x‖) := by
  exact propext Iff.rfl

/-- Characterization of `VariationalAnalysis.IsSetLipschitzWithOn`. -/
@[simp, grind =]
theorem isSetLipschitzWithOn_iff {G : E → Set F} {X : Set E} {κ : ℝ} :
    IsSetLipschitzWithOn G X κ ↔
      0 ≤ κ ∧ (∀ x ∈ X, (G x).Nonempty ∧ IsClosed (G x)) ∧
        ∀ x' ∈ X, ∀ x ∈ X, ∀ y' ∈ G x', ∃ y ∈ G x, ‖y' - y‖ ≤ κ * ‖x' - x‖ := by
  rw [isSetLipschitzWithOn_def]

/-- Nonnegativity of the Lipschitz constant in `IsSetLipschitzWithOn`. -/
theorem IsSetLipschitzWithOn.nonneg {G : E → Set F} {X : Set E} {κ : ℝ}
    (h : IsSetLipschitzWithOn G X κ) : 0 ≤ κ := by exact h.1

/-- Nonemptiness of values on `X` from `IsSetLipschitzWithOn`. -/
theorem IsSetLipschitzWithOn.nonempty {G : E → Set F} {X : Set E} {κ : ℝ}
    (h : IsSetLipschitzWithOn G X κ) {x : E} (hx : x ∈ X) : (G x).Nonempty := by
  exact (h.2.1 x hx).1

/-- Closedness of values on `X` from `IsSetLipschitzWithOn`. -/
theorem IsSetLipschitzWithOn.isClosed {G : E → Set F} {X : Set E} {κ : ℝ}
    (h : IsSetLipschitzWithOn G X κ) {x : E} (hx : x ∈ X) : IsClosed (G x) := by
  exact (h.2.1 x hx).2

/-- Monotonicity of `IsSetLipschitzWithOn` in the constant `κ`. -/
theorem IsSetLipschitzWithOn.mono_const {G : E → Set F} {X : Set E} {κ₁ κ₂ : ℝ}
    (h : IsSetLipschitzWithOn G X κ₁) (hle : κ₁ ≤ κ₂) : IsSetLipschitzWithOn G X κ₂ := by
  exact ⟨h.1.trans hle, h.2.1, fun x' hx' x hx y' hy' ↦
    let ⟨y, hy, hdist⟩ := h.2.2 x' hx' x hx y' hy'
    ⟨y, hy, hdist.trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))⟩⟩

/-- Monotonicity of `IsSetLipschitzWithOn` under shrinking the domain `X`. -/
theorem IsSetLipschitzWithOn.mono_set {G : E → Set F} {X Y : Set E} {κ : ℝ}
    (h : IsSetLipschitzWithOn G Y κ) (hXY : X ⊆ Y) : IsSetLipschitzWithOn G X κ := by
  exact ⟨h.1, fun x hx ↦ h.2.1 x (hXY hx), fun x' hx' x hx ↦ h.2.2 x' (hXY hx') x (hXY hx)⟩

/-- On the empty set, any multifunction is Lipschitz with any nonnegative constant. -/
theorem isSetLipschitzWithOn_empty (G : E → Set F) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsSetLipschitzWithOn G ∅ κ := by
  exact ⟨hκ, fun _ hx ↦ hx.elim, fun _ hx ↦ hx.elim⟩

/-- Equivalence between `IsSetLipschitzWithOn` and the closed-ball Minkowski-sum inclusion
`G x' ⊆ G x + (κ * ‖x' - x‖) • Metric.closedBall 0 1`. -/
theorem isSetLipschitzWithOn_iff_subset_add_smul_closedBall [NormedSpace ℝ F]
    {G : E → Set F} {X : Set E} {κ : ℝ} :
    IsSetLipschitzWithOn G X κ ↔
      0 ≤ κ ∧ (∀ x ∈ X, (G x).Nonempty ∧ IsClosed (G x)) ∧
        ∀ x' ∈ X, ∀ x ∈ X, G x' ⊆ G x + (κ * ‖x' - x‖) • Metric.closedBall (0 : F) 1 := by
  rw [isSetLipschitzWithOn_def]
  refine and_congr_right fun hκ ↦ and_congr_right fun _ ↦ ?_
  have hball (r : ℝ) (hr : 0 ≤ r) (u : F) :
      u ∈ r • Metric.closedBall (0 : F) 1 ↔ ‖u‖ ≤ r := by
    rcases hr.eq_or_lt with rfl | hr_pos
    · simp [norm_le_zero_iff]
    · rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr_pos.ne', Metric.mem_closedBall, dist_zero_right,
        norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr), inv_mul_le_one₀ hr_pos]
  refine forall₄_congr fun x' _ x _ ↦ ⟨fun h y' hy' ↦ ?_, fun h y' hy' ↦ ?_⟩
  · obtain ⟨y, hy, hle⟩ := h y' hy'
    refine ⟨y, hy, y' - y, (hball _ (mul_nonneg hκ (norm_nonneg _)) _).mpr hle, by abel_nf⟩
  · obtain ⟨y, hy, u, hu, hyu⟩ := h hy'
    refine ⟨y, hy, ?_⟩
    rw [← hyu, add_sub_cancel_left]
    exact (hball _ (mul_nonneg hκ (norm_nonneg _)) u).mp hu

/-- Forward closed-ball inclusion from `IsSetLipschitzWithOn`. -/
theorem IsSetLipschitzWithOn.subset_add_smul_closedBall [NormedSpace ℝ F]
    {G : E → Set F} {X : Set E} {κ : ℝ} (h : IsSetLipschitzWithOn G X κ)
    {x' x : E} (hx' : x' ∈ X) (hx : x ∈ X) :
    G x' ⊆ G x + (κ * ‖x' - x‖) • Metric.closedBall (0 : F) 1 := by
  exact (isSetLipschitzWithOn_iff_subset_add_smul_closedBall.mp h).2.2 x' hx' x hx

/-- When `G` is single-valued on `X` with selector `f`, `IsSetLipschitzWithOn G X κ` implies
classical `LipschitzOnWith κ.toNNReal f X`. -/
theorem IsSetLipschitzWithOn.lipschitzOnWith_of_singleton {G : E → Set F} {X : Set E} {κ : ℝ}
    (h : IsSetLipschitzWithOn G X κ) {f : E → F} (hf : ∀ x ∈ X, G x = {f x}) :
    LipschitzOnWith κ.toNNReal f X := by
  refine LipschitzOnWith.of_dist_le_mul fun x' hx' x hx ↦ ?_
  obtain ⟨y, hy, hdist⟩ := h.2.2 x' hx' x hx (f x') (by rw [hf x' hx']; rfl)
  rw [hf x hx, Set.mem_singleton_iff] at hy
  subst hy
  simpa [dist_eq_norm, Real.coe_toNNReal _ h.1] using hdist

/-- Every classical `LipschitzOnWith K f X` function yields a singleton-valued
`IsSetLipschitzWithOn` multifunction with constant `(K : ℝ)`. -/
theorem IsSetLipschitzWithOn.of_lipschitzOnWith {f : E → F} {X : Set E} {K : NNReal}
    (h : LipschitzOnWith K f X) :
    IsSetLipschitzWithOn (fun x ↦ {f x}) X K := by
  refine ⟨K.2, fun x _ ↦ ⟨⟨f x, rfl⟩, isClosed_singleton⟩, fun x' hx' x hx y' hy' ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hy'
  subst hy'
  refine ⟨f x, rfl, ?_⟩
  simpa [dist_eq_norm] using h.dist_le_mul x' hx' x hx

/-- A multifunction `G : E → Set F` is Lipschitz continuous on `X ⊆ E` if there exists `κ ≥ 0`
witnessing `IsSetLipschitzWithOn G X κ`. -/
def IsSetLipschitzOn (G : E → Set F) (X : Set E) : Prop :=
  ∃ κ : ℝ, IsSetLipschitzWithOn G X κ

/-- Definitional unfolding of `VariationalAnalysis.IsSetLipschitzOn`. -/
theorem isSetLipschitzOn_def (G : E → Set F) (X : Set E) :
    IsSetLipschitzOn G X = ∃ κ : ℝ, IsSetLipschitzWithOn G X κ := by
  exact propext Iff.rfl

/-- Characterization of `VariationalAnalysis.IsSetLipschitzOn`. -/
@[simp, grind =]
theorem isSetLipschitzOn_iff {G : E → Set F} {X : Set E} :
    IsSetLipschitzOn G X ↔ ∃ κ : ℝ, IsSetLipschitzWithOn G X κ := by
  rw [isSetLipschitzOn_def]

/-- Witness constructor for `IsSetLipschitzOn`. -/
theorem IsSetLipschitzWithOn.isSetLipschitzOn {G : E → Set F} {X : Set E} {κ : ℝ}
    (h : IsSetLipschitzWithOn G X κ) : IsSetLipschitzOn G X := by exact ⟨κ, h⟩

/-- Monotonicity of `IsSetLipschitzOn` under shrinking the domain `X`. -/
theorem IsSetLipschitzOn.mono_set {G : E → Set F} {X Y : Set E}
    (h : IsSetLipschitzOn G Y) (hXY : X ⊆ Y) : IsSetLipschitzOn G X := by
  obtain ⟨κ, hκ⟩ := h; exact ⟨κ, hκ.mono_set hXY⟩

end SetLipschitz

/-! ### Finite-dimensional polyhedral images, Minkowski sums, and cones -/

section FiniteDimPolyhedra

private noncomputable def funEquiv (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : E ≃L[ℝ] (Fin (Module.finrank ℝ E) → ℝ) :=
  (Module.finBasis ℝ E).equivFun.toContinuousLinearEquiv

/-- In finite-dimensional real normed spaces, the image of a convex polyhedron under any
`ℝ`-linear map is a convex polyhedron. -/
theorem isConvexPolyhedron_linear_image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (L : E →ₗ[ℝ] F) {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (L '' P) := by
  let eE := funEquiv E
  let eF := funEquiv F
  let eEAff : (Fin (Module.finrank ℝ E) → ℝ) →ᴬ[ℝ] E :=
    eE.symm.toContinuousLinearMap.toContinuousAffineMap
  let eFAff : F →ᴬ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    eF.toContinuousLinearMap.toContinuousAffineMap
  let L₀ : (Fin (Module.finrank ℝ E) → ℝ) →ₗ[ℝ] (Fin (Module.finrank ℝ F) → ℝ) :=
    eF.toLinearMap.comp (L.comp eE.symm.toLinearMap)
  have hP₀ : TauCeti.IsConvexPolyhedron (eEAff ⁻¹' P) := hP.preimage eEAff
  have himg₀ : TauCeti.IsConvexPolyhedron (L₀ '' (eEAff ⁻¹' P)) :=
    PaperLib.Optimization.PseudoBoolean.isConvexPolyhedron_linearMap_image L₀ hP₀
  have hset : L '' P = eFAff ⁻¹' (L₀ '' (eEAff ⁻¹' P)) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, eFAff, eEAff,
      ContinuousLinearMap.coe_toContinuousAffineMap, ContinuousLinearEquiv.coe_coe,
      L₀, LinearMap.comp_apply]
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨eE x, by simpa using hx, by simp⟩
    · rintro ⟨u, hu, heq⟩
      exact ⟨eE.symm u, hu, eF.injective heq⟩
  rw [hset]
  exact himg₀.preimage eFAff

/-- In finite-dimensional real normed spaces, the image of a convex polyhedron under any
continuous affine map is a convex polyhedron. -/
theorem isConvexPolyhedron_continuousAffineMap_image {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (A : E →ᴬ[ℝ] F) {P : Set E} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (A '' P) := by
  let trans : F →ᴬ[ℝ] F :=
    (ContinuousLinearMap.id ℝ F).toContinuousAffineMap - ContinuousAffineMap.const ℝ F (A 0)
  have hlin : TauCeti.IsConvexPolyhedron (A.linear '' P) :=
    isConvexPolyhedron_linear_image A.linear hP
  have hA (x : E) : A x = A.linear x + A 0 := by
    have hsub : A.linear x = A x - A 0 := by
      simpa using A.toAffineMap.linear_apply_vsub x 0
    rw [hsub, sub_add_cancel]
  have htrans (y : F) : trans y = y - A 0 := rfl
  have hset : A '' P = trans ⁻¹' (A.linear '' P) := by
    ext y
    simp only [Set.mem_image, Set.mem_preimage, htrans]
    refine ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, ?_⟩, fun ⟨x, hx, hxy⟩ ↦ ⟨x, hx, ?_⟩⟩
    · rw [← hxy, hA x, add_sub_cancel_right]
    · rw [hA x, eq_sub_iff_add_eq.mp hxy]
  rw [hset]
  exact hlin.preimage trans

/-- Projecting a convex polyhedron in `E × F` onto `E` yields a convex polyhedron when `E` and `F`
are finite-dimensional real normed spaces. -/
theorem isConvexPolyhedron_fst_image_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set (E × F)} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (Prod.fst '' P) :=
  isConvexPolyhedron_linear_image (LinearMap.fst ℝ E F) hP

/-- Projecting a convex polyhedron in `E × F` onto `F` yields a convex polyhedron when `E` and `F`
are finite-dimensional real normed spaces. -/
theorem isConvexPolyhedron_snd_image_prod {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {P : Set (E × F)} (hP : TauCeti.IsConvexPolyhedron P) :
    TauCeti.IsConvexPolyhedron (Prod.snd '' P) :=
  isConvexPolyhedron_linear_image (LinearMap.snd ℝ E F) hP

/-- The Minkowski sum of two convex polyhedra in a finite-dimensional real normed space is a
convex polyhedron. -/
theorem isConvexPolyhedron_add_finDim {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {P Q : Set E} (hP : TauCeti.IsConvexPolyhedron P) (hQ : TauCeti.IsConvexPolyhedron Q) :
    TauCeti.IsConvexPolyhedron (P + Q) := by
  let fstAff := (ContinuousLinearMap.fst ℝ E E).toContinuousAffineMap
  let sndAff := (ContinuousLinearMap.snd ℝ E E).toContinuousAffineMap
  have hPQ : TauCeti.IsConvexPolyhedron (fstAff ⁻¹' P ∩ sndAff ⁻¹' Q) :=
    (hP.preimage fstAff).inter (hQ.preimage sndAff)
  have hset : P + Q = (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) ''
      (fstAff ⁻¹' P ∩ sndAff ⁻¹' Q) := by
    ext z
    simp only [Set.mem_add, Set.mem_image, Prod.exists, Set.mem_inter_iff, Set.mem_preimage,
      fstAff, sndAff, ContinuousLinearMap.coe_toContinuousAffineMap,
      ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', LinearMap.add_apply,
      LinearMap.fst_apply, LinearMap.snd_apply]
    exact ⟨fun ⟨x, hx, y, hy, hxy⟩ ↦ ⟨x, y, ⟨hx, hy⟩, hxy⟩,
      fun ⟨x, y, ⟨hx, hy⟩, hxy⟩ ↦ ⟨x, hx, y, hy, hxy⟩⟩
  rw [hset]
  exact isConvexPolyhedron_linear_image (LinearMap.fst ℝ E E + LinearMap.snd ℝ E E) hPQ

/-- Any finite Minkowski sum of convex polyhedra in a finite-dimensional real normed space is a
convex polyhedron. -/
theorem isConvexPolyhedron_finsetSum_finDim {α E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (s : Finset α) {P : α → Set E} (hP : ∀ a ∈ s, TauCeti.IsConvexPolyhedron (P a)) :
    TauCeti.IsConvexPolyhedron (∑ a ∈ s, P a) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    have hzero : (0 : Set E) = (0 : (Fin 0 → ℝ) →ₗ[ℝ] E) '' Set.univ := by
      ext y; simp
    rw [hzero]
    exact isConvexPolyhedron_linear_image 0 TauCeti.isConvexPolyhedron_univ
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isConvexPolyhedron_add_finDim (hP a (Finset.mem_insert_self a s))
      (ih fun b hb ↦ hP b (Finset.mem_insert_of_mem hb))

/-- Every finitely generated pointed cone in a finite-dimensional real normed space is a convex
polyhedron. -/
theorem isConvexPolyhedron_of_pointedCone_fg {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {C : PointedCone ℝ E} (hC : C.FG) : TauCeti.IsConvexPolyhedron (C : Set E) := by
  obtain ⟨s, hs⟩ := hC.cone_dualFG
  let g : s → (E →ᴬ[ℝ] ℝ) := fun f ↦ (-f.1).toContinuousLinearMap.toContinuousAffineMap
  have hset : (C : Set E) = {x : E | ∀ f : s, g f x ≤ 0} := by
    ext x
    have hmem : x ∈ C ↔ ∀ f ∈ s, 0 ≤ f x := by rw [← hs]; exact Iff.rfl
    simp only [SetLike.mem_coe, hmem, Set.mem_ofPred_eq, Subtype.forall, g,
      ContinuousLinearMap.coe_toContinuousAffineMap, LinearMap.coe_toContinuousLinearMap',
      LinearMap.neg_apply, neg_nonpos]
  rw [hset]
  exact TauCeti.isConvexPolyhedron_setOf_forall g

/-- The pointed cone hull of any finite subset of a finite-dimensional real normed space is a
convex polyhedron. -/
theorem isConvexPolyhedron_pointedCone_hull {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {s : Set E} (hs : s.Finite) : TauCeti.IsConvexPolyhedron (PointedCone.hull ℝ s : Set E) :=
  isConvexPolyhedron_of_pointedCone_fg (Submodule.fg_span hs)

end FiniteDimPolyhedra

/-! ### Active-row, affine-span, exposed-face, and extreme-point characterizations -/

section PolyhedralFaces

variable {E ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On a convex subset `C` of a half-space system `{x | ∀ i, g i x ≤ 0}`, a functional `g i`
vanishes at a relative interior point `x ∈ intrinsicInterior ℝ C` if and only if it vanishes
identically on `C`. -/
theorem eq_zero_of_mem_intrinsicInterior_halfspace {g : E →ᴬ[ℝ] ℝ} {C : Set E}
    (hC : ∀ y ∈ C, g y ≤ 0) {x : E} (hx : x ∈ intrinsicInterior ℝ C) :
    g x = 0 ↔ ∀ y ∈ C, g y = 0 := by
  refine ⟨fun hgx y hy ↦ ?_, fun h ↦ h x (intrinsicInterior_subset hx)⟩
  have hneg : ∀ y ∈ C, 0 ≤ (-g.toAffineMap) y := fun y hy ↦ neg_nonneg.mpr (hC y hy)
  have hzero := TauCeti.eq_zero_of_nonneg_of_mem_intrinsicInterior hneg hx (by simp [hgx]) hy
  simpa using hzero

/-- On a convex subset `C` of a half-space system `{x | ∀ i, g i x ≤ 0}`, `g x < 0` at a relative
interior point `x ∈ intrinsicInterior ℝ C` if and only if `g y < 0` for some `y ∈ C`. -/
theorem lt_of_mem_intrinsicInterior_halfspace {g : E →ᴬ[ℝ] ℝ} {C : Set E}
    (hC : ∀ y ∈ C, g y ≤ 0) {x : E} (hx : x ∈ intrinsicInterior ℝ C) :
    g x < 0 ↔ ∃ y ∈ C, g y < 0 := by
  have hxC : g x ≤ 0 := hC x (intrinsicInterior_subset hx)
  refine ⟨fun h ↦ ⟨x, intrinsicInterior_subset hx, h⟩, fun ⟨y, hy, hgy⟩ ↦ ?_⟩
  refine lt_of_le_of_ne hxC fun h0 ↦ ?_
  exact hgy.ne ((eq_zero_of_mem_intrinsicInterior_halfspace hC hx).mp h0 y hy)

/-- The affine hull of a nonempty half-space polyhedron `P = {x | ∀ i, g i x ≤ 0}` (`Finite ι`)
is cut out by the defining inequalities that vanish identically on `P`. -/
theorem affineSpan_halfspace_eq [FiniteDimensional ℝ E] [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ))
    {P : Set E} (hP : P = {x | ∀ i, g i x ≤ 0}) (hne : P.Nonempty) :
    (affineSpan ℝ P : Set E) = {x : E | ∀ i, (∀ y ∈ P, g i y = 0) → g i x = 0} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hPconv : Convex ℝ P := hP ▸ (TauCeti.isConvexPolyhedron_setOf_forall g).convex
  refine Subset.antisymm (fun x hx i hi ↦ ?_) fun x hx ↦ ?_
  · have heq : P.EqOn (g i).toAffineMap (0 : E →ᵃ[ℝ] ℝ) := hi
    exact AffineMap.eqOn_affineSpan heq hx
  · obtain ⟨x₀, hx₀⟩ := hne.intrinsicInterior hPconv
    have hx₀P : x₀ ∈ P := intrinsicInterior_subset hx₀
    have hg_lt : ∀ i, ¬ (∀ y ∈ P, g i y = 0) → g i x₀ < 0 := fun i hnot ↦ by
      push Not at hnot
      obtain ⟨y, hy, hne0⟩ := hnot
      have hle : g i y ≤ 0 := (hP ▸ hy) i
      exact (lt_of_mem_intrinsicInterior_halfspace (fun z hz ↦ (hP ▸ hz) i) hx₀).mpr
        ⟨y, hy, lt_of_le_of_ne hle hne0⟩
    let J : Finset ι := Finset.univ.filter fun i ↦ ¬ (∀ y ∈ P, g i y = 0)
    have hgx (i : ι) (t : ℝ) : g i (x₀ + t • (x - x₀)) = g i x₀ + t * (g i x - g i x₀) := by
      have hlin : (g i).contLinear (t • (x - x₀)) = g i (x₀ + t • (x - x₀)) - g i x₀ := by
        simpa using (g i).contLinear_apply_vsub (x₀ + t • (x - x₀)) x₀
      have hlin2 := (g i).contLinear_apply_vsub x x₀
      change (g i).contLinear (x - x₀) = g i x - g i x₀ at hlin2
      rw [map_smul, smul_eq_mul, hlin2] at hlin
      linarith
    have ht_exists : ∃ t : ℝ, 0 < t ∧ ∀ i ∈ J, g i x₀ + t * (g i x - g i x₀) ≤ 0 := by
      let M : ℝ := 1 + ∑ i ∈ J, |g i x - g i x₀|
      have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      rcases J.eq_empty_or_nonempty with hJe | hJne
      · exact ⟨1, zero_lt_one, fun i hi ↦ by simp [hJe] at hi⟩
      · have hδ_pos : 0 < J.inf' hJne fun i ↦ -g i x₀ :=
          (Finset.lt_inf'_iff hJne).mpr fun i hi ↦ neg_pos.mpr (hg_lt i (Finset.mem_filter.mp hi).2)
        refine ⟨(J.inf' hJne fun i ↦ -g i x₀) / M, div_pos hδ_pos hM_pos, fun i hi ↦ ?_⟩
        have hle1 : |g i x - g i x₀| ≤ M := by
          have := Finset.single_le_sum (fun j _ ↦ abs_nonneg (g j x - g j x₀)) hi
          dsimp [M]; linarith
        have hle2 : (J.inf' hJne fun j ↦ -g j x₀) ≤ -g i x₀ := Finset.inf'_le _ hi
        have ht_nn : 0 ≤ (J.inf' hJne fun j ↦ -g j x₀) / M := div_nonneg hδ_pos.le hM_pos.le
        have hmul : ((J.inf' hJne fun j ↦ -g j x₀) / M) * |g i x - g i x₀| ≤ -g i x₀ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hM_pos]
          calc (J.inf' hJne fun j ↦ -g j x₀) * |g i x - g i x₀|
              ≤ (-g i x₀) * M := mul_le_mul hle2 hle1 (abs_nonneg _) (by linarith)
            _ = (-g i x₀) * M := rfl
        have hprod : ((J.inf' hJne fun j ↦ -g j x₀) / M) * (g i x - g i x₀) ≤
            ((J.inf' hJne fun j ↦ -g j x₀) / M) * |g i x - g i x₀| :=
          mul_le_mul_of_nonneg_left (le_abs_self _) ht_nn
        linarith
    obtain ⟨t, ht_pos, htJ⟩ := ht_exists
    have hmemP : x₀ + t • (x - x₀) ∈ P := by
      rw [hP]
      intro i
      rw [hgx]
      by_cases hi : ∀ y ∈ P, g i y = 0
      · rw [hi x₀ hx₀P, hx i hi, sub_self, mul_zero, add_zero]
      · exact htJ i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
    have hline : x = AffineMap.lineMap x₀ (x₀ + t • (x - x₀)) t⁻¹ := by
      rw [AffineMap.lineMap_apply_module, smul_add, smul_smul, inv_mul_cancel₀ ht_pos.ne',
        one_smul, sub_smul, one_smul]
      abel_nf
    rw [hline]
    exact AffineMap.lineMap_mem t⁻¹ (subset_affineSpan ℝ P hx₀P) (subset_affineSpan ℝ P hmemP)

/-- Tight-inequality characterization of nonempty exposed faces of a half-space polyhedron
`P = {x | ∀ i, g i x ≤ 0}` (`Finite ι`). -/
theorem isExposed_polyhedron_eq_tight [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ)) {P F : Set E}
    (hP : P = {x | ∀ i, g i x ≤ 0}) (hF : IsExposed ℝ P F) (hFne : F.Nonempty) :
    F = {x ∈ P | ∀ i, (∀ y ∈ F, g i y = 0) → g i x = 0} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hFext : IsExtreme ℝ P F := hF.isExtreme
  obtain ⟨x₀, hx₀F⟩ := hFne
  obtain ⟨ℓ, hF_eq⟩ := hF ⟨x₀, hx₀F⟩
  have hFconv : Convex ℝ F := by
    have hPconv : Convex ℝ P := hP ▸ (TauCeti.isConvexPolyhedron_setOf_forall g).convex
    intro x hx y hy a b ha hb hab
    rw [hF_eq] at hx hy ⊢
    exact ⟨hPconv hx.1 hy.1 ha hb hab, fun z hz ↦ by
      simp only [map_add, map_smul, smul_eq_mul]
      calc ℓ z = a * ℓ z + b * ℓ z := by rw [← add_mul, hab, one_mul]
        _ ≤ a * ℓ x + b * ℓ y := add_le_add (mul_le_mul_of_nonneg_left (hx.2 z hz) ha)
            (mul_le_mul_of_nonneg_left (hy.2 z hz) hb)⟩
  have hleQ : ∀ x ∈ P, ∀ i, g i x ≤ 0 := fun x hx i ↦ by rw [hP] at hx; exact hx i
  have hg_lin (i : ι) (y : E) : g i y = (g i).contLinear y + g i 0 := by
    have h := (g i).contLinear_apply_vsub y 0
    change (g i).contLinear (y - 0) = g i y - g i 0 at h
    rw [sub_zero] at h; linarith
  refine Subset.antisymm (fun x hxF ↦ ⟨hFext.subset hxF, fun i hi ↦ hi x hxF⟩)
    fun x ⟨hxP, htight⟩ ↦ ?_
  let B : Finset ι := Finset.univ.filter (fun i ↦ ¬ ∀ y ∈ F, g i y = 0)
  have hB_ex : ∀ i ∈ B, ∃ y ∈ F, g i y < 0 := fun i hi ↦ by
    have hnot := (Finset.mem_filter.mp hi).2; push Not at hnot
    obtain ⟨y, hyF, hne⟩ := hnot
    exact ⟨y, hyF, lt_of_le_of_ne (hleQ y (hFext.subset hyF) i) hne⟩
  obtain ⟨q₀, hq₀F, hq₀_lt⟩ : ∃ q₀ ∈ F, ∀ i ∈ B, g i q₀ < 0 := by
    rcases B.eq_empty_or_nonempty with hBe | hBne
    · exact ⟨x₀, hx₀F, fun _ hi ↦ False.elim (by rw [hBe] at hi; exact Finset.notMem_empty _ hi)⟩
    · choose pts hptsF hpts_lt using hB_ex
      let p : ι → E := fun i ↦ if hi : i ∈ B then pts i hi else 0
      have hcard : (0 : ℝ) < B.card := Nat.cast_pos.mpr hBne.card_pos
      have hsum_w : ∑ _i ∈ B, (B.card : ℝ)⁻¹ = 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hcard.ne']
      refine ⟨∑ i ∈ B, (B.card : ℝ)⁻¹ • p i,
        hFconv.sum_mem (fun _ _ ↦ inv_nonneg.mpr hcard.le) hsum_w
          (fun i hi ↦ by simpa [p, hi] using hptsF i hi), fun j hj ↦ ?_⟩
      have hval : g j (∑ i ∈ B, (B.card : ℝ)⁻¹ • p i) =
          (B.card : ℝ)⁻¹ * ∑ i ∈ B, g j (p i) := by
        rw [hg_lin j (∑ i ∈ B, (B.card : ℝ)⁻¹ • p i), map_sum, Finset.mul_sum]
        have h1 : ∑ i ∈ B, (B.card : ℝ)⁻¹ * g j (p i) =
            ∑ i ∈ B, ((B.card : ℝ)⁻¹ * (g j).contLinear (p i) + (B.card : ℝ)⁻¹ * g j 0) :=
          Finset.sum_congr rfl fun i _ ↦ by rw [hg_lin j (p i), mul_add]
        rw [h1, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_w, one_mul]
        congr 1; exact Finset.sum_congr rfl fun i _ ↦ by rw [map_smul, smul_eq_mul]
      rw [hval]
      refine mul_neg_of_pos_of_neg (inv_pos.mpr hcard) ?_
      simpa using Finset.sum_lt_sum (s := B) (f := fun i ↦ g j (p i)) (g := fun _ ↦ (0 : ℝ))
        (fun i hi ↦ by simpa [p, hi] using hleQ _ (hFext.subset (hptsF i hi)) j)
        ⟨j, hj, by simpa [p, hj] using hpts_lt j hj⟩
  let M : ℝ := 1 + ∑ i ∈ B, |g i q₀ - g i x| / (-g i q₀)
  have hterm_nn : ∀ i ∈ B, 0 ≤ |g i q₀ - g i x| / (-g i q₀) := fun i hi ↦
    div_nonneg (abs_nonneg _) (neg_pos.mpr (hq₀_lt i hi)).le
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
  let ε : ℝ := M⁻¹; have hε_pos : 0 < ε := inv_pos.mpr hM_pos; let z : E := q₀ + ε • (q₀ - x)
  have hzP : z ∈ P := by
    rw [hP]; intro i
    rw [show g i z = g i q₀ + ε * (g i q₀ - g i x) by
      rw [hg_lin i z, hg_lin i q₀, hg_lin i x]
      simp only [z, map_add, map_smul, map_sub, smul_eq_mul]; ring]
    by_cases hi : i ∈ B
    · have hsingle : |g i q₀ - g i x| / (-g i q₀) ≤ M := by
        have := Finset.single_le_sum hterm_nn hi; dsimp [M]; linarith
      have hmul : ε * |g i q₀ - g i x| ≤ -g i q₀ := by
        rw [inv_mul_le_iff₀ hM_pos]
        rw [div_le_iff₀ (neg_pos.mpr (hq₀_lt i hi))] at hsingle; linarith
      nlinarith [le_abs_self (g i q₀ - g i x)]
    · have hall : ∀ y ∈ F, g i y = 0 := by
        by_contra hnot; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hnot⟩)
      rw [hall q₀ hq₀F, htight i hall, sub_self, mul_zero, add_zero]
  have h1e_pos : 0 < 1 + ε := by linarith
  exact hFext.right_mem_of_mem_openSegment hzP hxP hq₀F
    ⟨(1 + ε)⁻¹, ε * (1 + ε)⁻¹, inv_pos.mpr h1e_pos, mul_pos hε_pos (inv_pos.mpr h1e_pos),
      by field_simp, by
        simp only [z, smul_add, smul_sub, smul_smul]
        rw [← add_sub_assoc, ← add_smul, show (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 by field_simp,
          one_smul, mul_comm (1 + ε)⁻¹ ε, sub_add_cancel]⟩

/-- Active-row characterization of nonempty exposed faces of polyhedra (Schrijver p. 101):
a nonempty subset `F` of `P = {x | ∀ i, g i x ≤ 0}` (`Finite ι`) is exposed
(`F = argmax_{x ∈ P} ℓ x`) if and only if `F = {x ∈ P | ∀ j ∈ J, g j x = 0}` for some
`J : Set ι`. -/
theorem isExposed_polyhedron_iff_exists_active [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ)) {P F : Set E}
    (hP : P = {x | ∀ i, g i x ≤ 0}) (hFne : F.Nonempty) :
    IsExposed ℝ P F ↔ ∃ J : Set ι, F = {x ∈ P | ∀ j ∈ J, g j x = 0} := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  constructor
  · intro hF
    exact ⟨{i | ∀ y ∈ F, g i y = 0}, isExposed_polyhedron_eq_tight g hP hF hFne⟩
  · rintro ⟨J, rfl⟩ _
    let Jfin : Finset ι := Finset.univ.filter (· ∈ J)
    let ℓ : StrongDual ℝ E := ∑ j ∈ Jfin, (g j).contLinear
    have hg_eq (j : ι) (x : E) : (g j).contLinear x = g j x - g j 0 := by
      simpa using (g j).contLinear_apply_vsub x 0
    refine ⟨ℓ, ?_⟩
    ext x
    simp only [Set.mem_ofPred_eq]
    constructor
    · rintro ⟨hxP, hxJ⟩
      refine ⟨hxP, fun y hyP ↦ ?_⟩
      simp only [ℓ, FunLike.coe_sum, Finset.sum_apply, hg_eq]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjJ : j ∈ J := (Finset.mem_filter.mp hj).2
      have hgy : g j y ≤ 0 := (hP ▸ hyP) j
      rw [hxJ j hjJ]
      linarith
    · rintro ⟨hxP, hmax⟩
      refine ⟨hxP, fun j hj ↦ ?_⟩
      obtain ⟨x₀, hx₀P, hx₀J⟩ := hFne
      have hsum_le : ∑ k ∈ Jfin, g k x₀ ≤ ∑ k ∈ Jfin, g k x := by
        have hm := hmax x₀ hx₀P
        simp only [ℓ, FunLike.coe_sum, Finset.sum_apply, hg_eq] at hm
        linarith [Finset.sum_sub_distrib (f := fun k ↦ g k x₀) (g := fun k ↦ g k 0) (s := Jfin),
          Finset.sum_sub_distrib (f := fun k ↦ g k x) (g := fun k ↦ g k 0) (s := Jfin)]
      have hx₀_sum : ∑ k ∈ Jfin, g k x₀ = 0 :=
        Finset.sum_eq_zero fun k hk ↦ hx₀J k (Finset.mem_filter.mp hk).2
      rw [hx₀_sum] at hsum_le
      have hneg_sum : ∑ k ∈ Jfin, (-g k x) ≤ 0 := by
        rw [Finset.sum_neg_distrib]; exact neg_nonpos.mpr hsum_le
      have hnonneg (k : ι) (_ : k ∈ Jfin) : 0 ≤ -g k x := neg_nonneg.mpr ((hP ▸ hxP) k)
      have hzero_all : ∀ k ∈ Jfin, -g k x = 0 := fun k hk ↦
        (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp
          (le_antisymm hneg_sum (Finset.sum_nonneg hnonneg)) k hk
      exact neg_eq_zero.mp (hzero_all j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩))

/-- Relative interior formula for a nonempty exposed face `F` of a half-space polyhedron
`P = {x | ∀ i, g i x ≤ 0}` (`Finite ι`). -/
theorem intrinsicInterior_isExposed_polyhedron_eq [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ))
    {P F : Set E} (hP : P = {x | ∀ i, g i x ≤ 0}) (hF : IsExposed ℝ P F) (hFne : F.Nonempty) :
    intrinsicInterior ℝ F =
      {x ∈ P | (∀ i, (∀ y ∈ F, g i y = 0) → g i x = 0) ∧
        (∀ i, (∃ y ∈ F, g i y < 0) → g i x < 0)} := by
  classical
  have hF_tight := isExposed_polyhedron_eq_tight g hP hF hFne
  let gF : ι ⊕ {i : ι // ∀ y ∈ F, g i y = 0} → (E →ᴬ[ℝ] ℝ) :=
    Sum.elim g (fun i ↦ -g i.1)
  have hF_eq : F = {x : E | ∀ k, gF k x ≤ 0} := by
    have : {x ∈ P | ∀ i, (∀ z ∈ F, g i z = 0) → g i x = 0} = {x : E | ∀ k, gF k x ≤ 0} := by
      ext x
      simp only [Set.mem_ofPred_eq, hP, Sum.forall, gF, Sum.elim_inl, Sum.elim_inr,
        ContinuousAffineMap.neg_apply, neg_nonpos, Subtype.forall]
      exact ⟨fun ⟨hx, htight⟩ ↦ ⟨hx, fun i hi ↦ (htight i hi).ge⟩,
        fun ⟨hx, hge⟩ ↦ ⟨hx, fun i hi ↦ le_antisymm (hx i) (hge i hi)⟩⟩
    exact hF_tight.trans this
  ext x
  rw [TauCeti.mem_intrinsicInterior_iff_forall_lt gF hF_eq]
  simp only [Set.mem_ofPred_eq, Sum.forall, gF, Sum.elim_inl, Sum.elim_inr,
    ContinuousAffineMap.neg_apply, neg_lt_zero, Subtype.forall]
  constructor
  · rintro ⟨hxF, hlt, _⟩
    have hx_mem : x ∈ {y ∈ P | ∀ i, (∀ z ∈ F, g i z = 0) → g i y = 0} := hF_tight ▸ hxF
    exact ⟨hx_mem.1, hx_mem.2, fun i ⟨y, hyF, hy_lt⟩ ↦ hlt i ⟨y, hyF, hy_lt⟩⟩
  · rintro ⟨hxP, htight, hlt⟩
    have hxF : x ∈ F := by rw [hF_tight]; exact ⟨hxP, htight⟩
    refine ⟨hxF, fun i ⟨p, hpF, hp_lt⟩ ↦ hlt i ⟨p, hpF, hp_lt⟩, fun i hi ⟨p, hpF, hp_pos⟩ ↦ ?_⟩
    exact absurd (hi p hpF) hp_pos.ne'

/-- Every half-space polyhedron `P = {x | ∀ i, g i x ≤ 0}` (`Finite ι`) has finitely many extreme
points, because distinct extreme points determine distinct active constraint sets. -/
theorem finite_extremePoints_polyhedron [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ)) {P : Set E}
    (hP : P = {x | ∀ i, g i x ≤ 0}) : (P.extremePoints ℝ).Finite := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hg_lin (i : ι) (y : E) : g i y = (g i).contLinear y + g i 0 := by
    have h := (g i).contLinear_apply_vsub y 0
    change (g i).contLinear (y - 0) = g i y - g i 0 at h
    rw [sub_zero] at h; linarith
  refine Set.finite_coe_iff.mpr <| Finite.of_injective
    (fun x : P.extremePoints ℝ ↦ Finset.univ.filter fun i ↦ g i x.1 = 0)
    fun ⟨x, hx⟩ ⟨y, hy⟩ hact ↦ ?_
  ext1
  dsimp at hact ⊢
  have hxP : x ∈ P := hx.1
  have hyP : y ∈ P := hy.1
  let B : Finset ι := Finset.univ.filter fun i ↦ g i x ≠ 0
  have hlt (i : ι) (hi : i ∈ B) : g i x < 0 :=
    lt_of_le_of_ne ((hP ▸ hxP) i) (Finset.mem_filter.mp hi).2
  let M : ℝ := 1 + ∑ i ∈ B, |g i x - g i y| / (-g i x)
  have hterm_nn : ∀ i ∈ B, 0 ≤ |g i x - g i y| / (-g i x) := fun i hi ↦
    div_nonneg (abs_nonneg _) (neg_pos.mpr (hlt i hi)).le
  have hM_pos : 0 < M := add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg hterm_nn)
  let ε : ℝ := M⁻¹; have hε_pos : 0 < ε := inv_pos.mpr hM_pos; let z : E := x + ε • (x - y)
  have hzP : z ∈ P := by
    rw [hP]; intro i
    rw [show g i z = g i x + ε * (g i x - g i y) by
      rw [hg_lin i z, hg_lin i x, hg_lin i y]
      simp only [z, map_add, map_smul, map_sub, smul_eq_mul]; ring]
    by_cases hi : i ∈ B
    · have hsingle : |g i x - g i y| / (-g i x) ≤ M := by
        have := Finset.single_le_sum hterm_nn hi; dsimp [M]; linarith
      have hmul : ε * |g i x - g i y| ≤ -g i x := by
        rw [inv_mul_le_iff₀ hM_pos]
        rw [div_le_iff₀ (neg_pos.mpr (hlt i hi))] at hsingle; linarith
      nlinarith [le_abs_self (g i x - g i y)]
    · have hgx0 : g i x = 0 := by
        by_contra hne; exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
      have hgy0 : g i y = 0 := by
        have hmem : i ∈ Finset.univ.filter (fun j ↦ g j x = 0) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hgx0⟩
        rw [hact] at hmem
        exact (Finset.mem_filter.mp hmem).2
      rw [hgx0, hgy0, sub_self, mul_zero, add_zero]
  have h1e_pos : 0 < 1 + ε := by linarith
  have hseg : x ∈ openSegment ℝ z y :=
    ⟨(1 + ε)⁻¹, ε * (1 + ε)⁻¹, inv_pos.mpr h1e_pos, mul_pos hε_pos (inv_pos.mpr h1e_pos),
      by field_simp, by
        simp only [z, smul_add, smul_sub, smul_smul]
        rw [← add_sub_assoc, ← add_smul, show (1 + ε)⁻¹ + (1 + ε)⁻¹ * ε = 1 by field_simp,
          one_smul, mul_comm (1 + ε)⁻¹ ε, sub_add_cancel]⟩
  have hzx : z = x := hx.2 hzP hyP hseg
  have hsmul : ε • (x - y) = 0 := by simpa [z] using congrArg (fun v ↦ v - x) hzx
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_left hε_pos.ne')

/-- Any compact half-space polyhedron `P = {x | ∀ i, g i x ≤ 0}` (`Finite ι`) equals the convex
hull of its extreme points (Minkowski–Krein–Milman for polytopes). -/
theorem convexHull_extremePoints_of_polyhedron_isCompact [Finite ι] (g : ι → (E →ᴬ[ℝ] ℝ))
    {P : Set E} (hP : P = {x | ∀ i, g i x ≤ 0}) (hcomp : IsCompact P) :
    convexHull ℝ (P.extremePoints ℝ) = P := by
  have hPconv : Convex ℝ P := hP ▸ (TauCeti.isConvexPolyhedron_setOf_forall g).convex
  have hfin : (P.extremePoints ℝ).Finite := finite_extremePoints_polyhedron g hP
  have hclosed : IsClosed (convexHull ℝ (P.extremePoints ℝ)) :=
    (hfin.isCompact_convexHull (𝕜 := ℝ)).isClosed
  rw [← hclosed.closure_eq]
  exact closure_convexHull_extremePoints hcomp hPconv

end PolyhedralFaces

end VariationalAnalysis
