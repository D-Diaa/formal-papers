module

public import PaperLib.NumericalAnalysis.FiniteElement.MeshConditioning.TriangleGeom

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Uniform Diagonal-Split Triangulations on Axis-Aligned Planar Squares

Constructs and analyzes the uniform `N × N` diagonal-split triangulation `uniformSquareMesh` on any
axis-aligned planar square `(a₀, a₀ + L) × (a₁, a₁ + L)` (`0 < L`, `1 ≤ N`) in
`TaylorHood.Vec2 = EuclideanSpace ℝ (Fin 2)` by transporting `TaylorHood.uniformTriMesh` along the
affine scaling equivalence `squareScaleEquiv a hL : y ↦ a + L • y`. Establishes domain openness,
closure, Lebesgue volume, boundary null measure, mesh cardinality `2 * N ^ 2`, exact planar
conformity (`TaylorHood.IsConformingTriangulation2D`), closed-form triangle invariants (`triArea`,
`triPerimeter`, `Metric.diam`, `simplexInradius`, and aspect ratio `√2 - 1`), exact mesh diameter
`simplexMeshDiam = √2 * (L / N)`, `1`-quasi-uniformity, Ciarlet shape-regularity with constants
`√2 - 1` and `(2 - √2) / 2`, specializations to `(0, 1)²` and `(-1, 1)²`, and opposite-corner
triangle separation for `2 ≤ N` (with `N = 1` sharpness).

## Main declarations

* `squareOpen`, `squareClosed`, `isOpen_squareOpen`, `isClosed_squareClosed`, `closure_squareOpen`,
  `volume_squareOpen`, `volume_squareClosed`, `volume_squareClosed_diff_squareOpen`.
* `squareScaleEquiv`, `squareScaleTri`, `squareLowerTri`, `squareUpperTri`, `uniformSquareMesh`,
  `uniformSquareMesh_nonempty`, `card_uniformSquareMesh`,
  `isConformingTriangulation2D_uniformSquareMesh`.
* `triArea_of_mem_uniformSquareMesh`, `triPerimeter_of_mem_uniformSquareMesh`,
  `diam_closedInterior_of_mem_uniformSquareMesh`, `simplexInradius_of_mem_uniformSquareMesh`,
  `two_mul_simplexInradius_div_diam_of_mem_uniformSquareMesh`.
* `simplexMeshDiam_uniformSquareMesh`, `isQuasiUniformMesh2D_uniformSquareMesh`,
  `isShapeRegularMesh2D_uniformSquareMesh`, `isShapeRegularMesh2D_uniformSquareMesh_half`,
  `uniformSquareMesh_zero_one`, `isQuasiUniformMesh2D_uniformTriMesh`,
  `isShapeRegularMesh2D_uniformTriMesh`, `isShapeRegularMesh2D_uniformTriMesh_half`.
* `symSquareOpen`, `symSquareClosed`, `uniformSymSquareMesh`,
  `simplexMeshDiam_uniformSymSquareMesh`, `isQuasiUniformMesh2D_uniformSymSquareMesh`,
  `isShapeRegularMesh2D_uniformSymSquareMesh`, `isShapeRegularMesh2D_uniformSymSquareMesh_half`,
  `corners_not_mem_common_closedInterior_uniformSquareMesh`,
  `corners_mem_common_closedInterior_uniformSquareMesh_one`.
-/

public section

namespace FiniteElement

open MeasureTheory Set
open PaperLib.FiniteElement

/-! ### 1. Affine Square Domains and Scaled Uniform Triangulation -/

section SquareDomainAndMesh

/-- Open axis-aligned planar square `(a 0, a 0 + L) × (a 1, a 1 + L)` in `TaylorHood.Vec2`. -/
def squareOpen (a : TaylorHood.Vec2) (L : ℝ) : Set TaylorHood.Vec2 :=
  {x | x 0 ∈ Set.Ioo (a 0) (a 0 + L) ∧ x 1 ∈ Set.Ioo (a 1) (a 1 + L)}

theorem squareOpen_def (a : TaylorHood.Vec2) (L : ℝ) :
    squareOpen a L = {x | x 0 ∈ Set.Ioo (a 0) (a 0 + L) ∧ x 1 ∈ Set.Ioo (a 1) (a 1 + L)} := by
  rfl

@[simp, grind =] theorem mem_squareOpen_iff (a : TaylorHood.Vec2) (L : ℝ) (x : TaylorHood.Vec2) :
    x ∈ squareOpen a L ↔ x 0 ∈ Set.Ioo (a 0) (a 0 + L) ∧ x 1 ∈ Set.Ioo (a 1) (a 1 + L) := by
  rfl

/-- Closed axis-aligned planar square `[a 0, a 0 + L] × [a 1, a 1 + L]` in `TaylorHood.Vec2`. -/
def squareClosed (a : TaylorHood.Vec2) (L : ℝ) : Set TaylorHood.Vec2 :=
  {x | x 0 ∈ Set.Icc (a 0) (a 0 + L) ∧ x 1 ∈ Set.Icc (a 1) (a 1 + L)}

theorem squareClosed_def (a : TaylorHood.Vec2) (L : ℝ) :
    squareClosed a L = {x | x 0 ∈ Set.Icc (a 0) (a 0 + L) ∧ x 1 ∈ Set.Icc (a 1) (a 1 + L)} := by
  rfl

@[simp, grind =] theorem mem_squareClosed_iff (a : TaylorHood.Vec2) (L : ℝ) (x : TaylorHood.Vec2) :
    x ∈ squareClosed a L ↔ x 0 ∈ Set.Icc (a 0) (a 0 + L) ∧ x 1 ∈ Set.Icc (a 1) (a 1 + L) := by
  rfl

/-- Specialization of `squareOpen` at `a = 0, L = 1` to `TaylorHood.unitSquareOpen`. -/
theorem squareOpen_zero_one : squareOpen 0 1 = TaylorHood.unitSquareOpen := by
  ext x; simp [squareOpen_def]

/-- Specialization of `squareClosed` at `a = 0, L = 1` to `TaylorHood.unitSquareClosed`. -/
theorem squareClosed_zero_one : squareClosed 0 1 = TaylorHood.unitSquareClosed := by
  ext x; simp [squareClosed_def]

/-- Every open axis-aligned square `squareOpen a L` is open in `TaylorHood.Vec2`. -/
theorem isOpen_squareOpen (a : TaylorHood.Vec2) (L : ℝ) : IsOpen (squareOpen a L) :=
  (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
    (isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)))

/-- Every open axis-aligned square `squareOpen a L` is measurable in `TaylorHood.Vec2`. -/
theorem measurableSet_squareOpen (a : TaylorHood.Vec2) (L : ℝ) :
    MeasurableSet (squareOpen a L) := (isOpen_squareOpen a L).measurableSet

/-- Every closed axis-aligned square `squareClosed a L` is closed in `TaylorHood.Vec2`. -/
theorem isClosed_squareClosed (a : TaylorHood.Vec2) (L : ℝ) : IsClosed (squareClosed a L) :=
  (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (0 : Fin 2))).inter
    (isClosed_Icc.preimage (PiLp.continuous_apply 2 _ (1 : Fin 2)))

/-- Every closed axis-aligned square `squareClosed a L` is measurable in `TaylorHood.Vec2`. -/
theorem measurableSet_squareClosed (a : TaylorHood.Vec2) (L : ℝ) :
    MeasurableSet (squareClosed a L) := (isClosed_squareClosed a L).measurableSet

/-- Inclusion `squareOpen a L ⊆ squareClosed a L`. -/
theorem squareOpen_subset_squareClosed (a : TaylorHood.Vec2) (L : ℝ) :
    squareOpen a L ⊆ squareClosed a L :=
  fun _ hx ↦ ⟨Ioo_subset_Icc_self hx.1, Ioo_subset_Icc_self hx.2⟩

/-- Affine equivalence `TaylorHood.Vec2 ≃ᵃ[ℝ] TaylorHood.Vec2` sending `y ↦ a + L • y` (`0 < L`),
transporting `[0, 1]²` onto `squareClosed a L`. -/
noncomputable def squareScaleEquiv (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L) :
    TaylorHood.Vec2 ≃ᵃ[ℝ] TaylorHood.Vec2 :=
  AffineEquiv.mk' (fun y ↦ a + L • y)
    (Units.mk0 L hL.ne' • LinearEquiv.refl ℝ TaylorHood.Vec2) 0 (fun y ↦ by simp [add_comm])

@[simp, grind =] theorem squareScaleEquiv_apply (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (y : TaylorHood.Vec2) : squareScaleEquiv a hL y = a + L • y := by rfl

@[simp, grind =] theorem squareScaleEquiv_symm_apply (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (x : TaylorHood.Vec2) : (squareScaleEquiv a hL).symm x = L⁻¹ • (x - a) :=
  (squareScaleEquiv a hL).symm_apply_eq.mpr (by simp [smul_smul, mul_inv_cancel₀ hL.ne'])

@[simp, grind =] theorem squareScaleEquiv_linear_apply (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (v : TaylorHood.Vec2) : (squareScaleEquiv a hL).linear v = L • v := by rfl

theorem squareScaleEquiv_zero_one :
    squareScaleEquiv 0 zero_lt_one = AffineEquiv.refl ℝ TaylorHood.Vec2 := by ext y; simp

/-- `squareScaleEquiv a hL` maps `TaylorHood.unitSquareOpen` onto `squareOpen a L`. -/
theorem squareScaleEquiv_image_unitSquareOpen (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L) :
    squareScaleEquiv a hL '' TaylorHood.unitSquareOpen = squareOpen a L := by
  ext x; obtain ⟨y, rfl⟩ := (squareScaleEquiv a hL).surjective x
  rw [(squareScaleEquiv a hL).injective.mem_set_image]
  simp only [TaylorHood.mem_unitSquareOpen_iff, mem_squareOpen_iff, squareScaleEquiv_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Ioo, lt_add_iff_pos_right,
    mul_pos_iff_of_pos_left hL, add_lt_add_iff_left, mul_lt_iff_lt_one_right hL]

/-- `squareScaleEquiv a hL` maps `TaylorHood.unitSquareClosed` onto `squareClosed a L`. -/
theorem squareScaleEquiv_image_unitSquareClosed (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L) :
    squareScaleEquiv a hL '' TaylorHood.unitSquareClosed = squareClosed a L := by
  ext x; obtain ⟨y, rfl⟩ := (squareScaleEquiv a hL).surjective x
  rw [(squareScaleEquiv a hL).injective.mem_set_image]
  simp only [TaylorHood.mem_unitSquareClosed_iff, mem_squareClosed_iff, squareScaleEquiv_apply,
    PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mem_Icc, le_add_iff_nonneg_right,
    mul_nonneg_iff_of_pos_left hL, add_le_add_iff_left, mul_le_iff_le_one_right hL]

/-- For `0 < L`, the topological closure of `squareOpen a L` is `squareClosed a L`. -/
@[simp] theorem closure_squareOpen (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L) :
    closure (squareOpen a L) = squareClosed a L := by
  let H := (squareScaleEquiv a hL).toContinuousAffineEquiv.toHomeomorph
  rw [← squareScaleEquiv_image_unitSquareOpen a hL]
  change closure (H '' TaylorHood.unitSquareOpen) = squareClosed a L
  rw [← H.image_closure, TaylorHood.closure_unitSquareOpen]
  exact squareScaleEquiv_image_unitSquareClosed a hL

private lemma volume_coord_box_vec2 (s₀ s₁ : Set ℝ) (hs₀ : MeasurableSet s₀)
    (hs₁ : MeasurableSet s₁) :
    (volume : Measure TaylorHood.Vec2) {x | x 0 ∈ s₀ ∧ x 1 ∈ s₁} = volume s₀ * volume s₁ := by
  let rect : Set (Fin 2 → ℝ) := univ.pi fun i ↦ if i = 0 then s₀ else s₁
  have hpre : (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm ⁻¹' rect =
      {x : TaylorHood.Vec2 | x 0 ∈ s₀ ∧ x 1 ∈ s₁} := by ext x; simp [rect, Fin.forall_fin_two]
  have hm : MeasurableSet rect := MeasurableSet.univ_pi fun i ↦ by split_ifs <;> assumption
  rw [← hpre, (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2)).measure_preimage
    hm.nullMeasurableSet]
  change (Measure.pi fun _ : Fin 2 ↦ (volume : Measure ℝ)) rect = _
  rw [Measure.pi_pi]; simp [Fin.prod_univ_two]

/-- For `0 < L`, `squareOpen a L` has planar Lebesgue measure `ENNReal.ofReal (L ^ 2)`. -/
@[simp] theorem volume_squareOpen (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L) :
    (volume : Measure TaylorHood.Vec2) (squareOpen a L) = ENNReal.ofReal (L ^ 2) := by
  rw [squareOpen_def, volume_coord_box_vec2 _ _ measurableSet_Ioo measurableSet_Ioo,
    Real.volume_Ioo, Real.volume_Ioo, add_sub_cancel_left, add_sub_cancel_left,
    ← ENNReal.ofReal_mul hL.le, sq]

/-- For `0 < L`, `squareClosed a L` has planar Lebesgue measure `ENNReal.ofReal (L ^ 2)`. -/
@[simp] theorem volume_squareClosed (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L) :
    (volume : Measure TaylorHood.Vec2) (squareClosed a L) = ENNReal.ofReal (L ^ 2) := by
  rw [squareClosed_def, volume_coord_box_vec2 _ _ measurableSet_Icc measurableSet_Icc,
    Real.volume_Icc, Real.volume_Icc, add_sub_cancel_left, add_sub_cancel_left,
    ← ENNReal.ofReal_mul hL.le, sq]

/-- For `0 < L`, `squareClosed a L \ squareOpen a L` has planar Lebesgue measure zero. -/
theorem volume_squareClosed_diff_squareOpen (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L) :
    (volume : Measure TaylorHood.Vec2) (squareClosed a L \ squareOpen a L) = 0 := by
  rw [measure_sdiff (squareOpen_subset_squareClosed a L)
      (measurableSet_squareOpen a L).nullMeasurableSet
      (by rw [volume_squareOpen a hL]; exact ENNReal.ofReal_ne_top),
    volume_squareClosed a hL, volume_squareOpen a hL, tsub_self]

/-- Transport a planar affine triangle along `squareScaleEquiv a hL`. -/
noncomputable def squareScaleTri (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (T : Affine.Triangle ℝ TaylorHood.Vec2) : Affine.Triangle ℝ TaylorHood.Vec2 :=
  T.map (squareScaleEquiv a hL).toAffineMap
    (show Function.Injective (squareScaleEquiv a hL).toAffineMap from
      (squareScaleEquiv a hL).injective)

@[simp, grind =] theorem squareScaleTri_points (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (T : Affine.Triangle ℝ TaylorHood.Vec2) (k : Fin 3) :
    (squareScaleTri a hL T).points k = a + L • T.points k := by rfl

@[simp] theorem closedInterior_squareScaleTri (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    (squareScaleTri a hL T).closedInterior = squareScaleEquiv a hL '' T.closedInterior :=
  Affine.Simplex.closedInterior_map _ _

theorem squareScaleTri_injective (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L) :
    Function.Injective (squareScaleTri a hL) := fun _ _ h ↦
  Affine.Simplex.ext fun k ↦ (squareScaleEquiv a hL).injective (congrArg (fun T ↦ T.points k) h)

theorem squareScaleTri_zero_one (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    squareScaleTri 0 zero_lt_one T = T := Affine.Simplex.ext fun _ ↦ by simp

/-- Lower-right triangle of cell `(i, j)` in `uniformSquareMesh a hL N hN`. -/
noncomputable def squareLowerTri (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) : Affine.Triangle ℝ TaylorHood.Vec2 :=
  squareScaleTri a hL (TaylorHood.lowerTri N hN i j)

/-- Upper-left triangle of cell `(i, j)` in `uniformSquareMesh a hL N hN`. -/
noncomputable def squareUpperTri (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) : Affine.Triangle ℝ TaylorHood.Vec2 :=
  squareScaleTri a hL (TaylorHood.upperTri N hN i j)

@[simp] theorem squareLowerTri_points (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) (k : Fin 3) :
    (squareLowerTri a hL N hN i j).points k =
      a + L • (TaylorHood.lowerTri N hN i j).points k := by rfl

@[simp] theorem squareUpperTri_points (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) (i j : Fin N) (k : Fin 3) :
    (squareUpperTri a hL N hN i j).points k =
      a + L • (TaylorHood.upperTri N hN i j).points k := by rfl

/-- Uniform `N × N` diagonal-split triangulation of `squareOpen a L` (`0 < L`, `0 < N`),
transporting `TaylorHood.uniformTriMesh N hN` via `squareScaleEquiv a hL`. -/
noncomputable def uniformSquareMesh (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) : Finset (Affine.Triangle ℝ TaylorHood.Vec2) :=
  (TaylorHood.uniformTriMesh N hN).map ⟨squareScaleTri a hL, squareScaleTri_injective a hL⟩

theorem mem_uniformSquareMesh_iff (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) {K : Affine.Triangle ℝ TaylorHood.Vec2} :
    K ∈ uniformSquareMesh a hL N hN ↔
      ∃ T ∈ TaylorHood.uniformTriMesh N hN, squareScaleTri a hL T = K := by
  exact Finset.mem_map

theorem squareLowerTri_mem_uniformSquareMesh (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    squareLowerTri a hL N hN i j ∈ uniformSquareMesh a hL N hN :=
  (mem_uniformSquareMesh_iff a hL hN).mpr ⟨_, TaylorHood.lowerTri_mem_uniformTriMesh hN i j, rfl⟩

theorem squareUpperTri_mem_uniformSquareMesh (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) (i j : Fin N) :
    squareUpperTri a hL N hN i j ∈ uniformSquareMesh a hL N hN :=
  (mem_uniformSquareMesh_iff a hL hN).mpr ⟨_, TaylorHood.upperTri_mem_uniformTriMesh hN i j, rfl⟩

/-- Cell-decomposition characterization of membership in `uniformSquareMesh a hL N hN`. -/
theorem mem_uniformSquareMesh_iff_lower_or_upper (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    {N : ℕ} (hN : 0 < N) {K : Affine.Triangle ℝ TaylorHood.Vec2} :
    K ∈ uniformSquareMesh a hL N hN ↔
      ∃ i j : Fin N, K = squareLowerTri a hL N hN i j ∨ K = squareUpperTri a hL N hN i j := by
  rw [mem_uniformSquareMesh_iff]; constructor
  · rintro ⟨T, hT, rfl⟩
    obtain ⟨i, j, rfl | rfl⟩ := (TaylorHood.mem_uniformTriMesh_iff hN).mp hT
    exacts [⟨i, j, Or.inl rfl⟩, ⟨i, j, Or.inr rfl⟩]
  · rintro ⟨i, j, rfl | rfl⟩
    exacts [⟨_, TaylorHood.lowerTri_mem_uniformTriMesh hN i j, rfl⟩,
      ⟨_, TaylorHood.upperTri_mem_uniformTriMesh hN i j, rfl⟩]

end SquareDomainAndMesh

/-! ### 2. Conformity, Cardinality, and Exact Triangle Invariants -/

section ConformityAndInvariants

/-- `uniformSquareMesh a hL N hN` is nonempty whenever `0 < N`. -/
theorem uniformSquareMesh_nonempty (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) : (uniformSquareMesh a hL N hN).Nonempty :=
  Finset.map_nonempty.mpr (TaylorHood.uniformTriMesh_nonempty N hN)

/-- Exact triangle count: `uniformSquareMesh a hL N hN` has cardinality `2 * N ^ 2`. -/
@[simp] theorem card_uniformSquareMesh (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) : (uniformSquareMesh a hL N hN).card = 2 * N ^ 2 := by
  rw [uniformSquareMesh, Finset.card_map, TaylorHood.card_uniformTriMesh N hN]

private lemma image_squareScaleEquiv_segment (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (p q : TaylorHood.Vec2) :
    squareScaleEquiv a hL '' segment ℝ p q = segment ℝ (a + L • p) (a + L • q) := by
  rw [segment_eq_image, segment_eq_image, ← image_comp]
  refine congrArg (· '' Icc (0 : ℝ) 1) (funext fun t ↦ ?_)
  ext m; simp only [Function.comp_apply, squareScaleEquiv_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]; ring

private lemma interior_closedInterior_squareScaleTri (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (T : Affine.Triangle ℝ TaylorHood.Vec2) :
    interior (squareScaleTri a hL T).closedInterior =
      squareScaleEquiv a hL '' interior T.closedInterior := by
  let H := (squareScaleEquiv a hL).toContinuousAffineEquiv.toHomeomorph
  rw [closedInterior_squareScaleTri]; exact (H.image_interior T.closedInterior).symm

/-- **Conformity Theorem**: `uniformSquareMesh a hL N hN` is a conforming triangulation of
`squareOpen a L` for every `0 < L` and `0 < N`. -/
theorem isConformingTriangulation2D_uniformSquareMesh (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) :
    TaylorHood.IsConformingTriangulation2D (squareOpen a L) (uniformSquareMesh a hL N hN) := by
  obtain ⟨hcov, hdisj, hinter⟩ := TaylorHood.isConformingTriangulation2D_uniformTriMesh N hN
  have hinj := (squareScaleEquiv a hL).injective
  refine ⟨?_, ?_, ?_⟩
  · rw [closure_squareOpen a hL, ← squareScaleEquiv_image_unitSquareClosed a hL,
      ← TaylorHood.closure_unitSquareOpen, ← hcov]
    ext x; simp only [mem_iUnion, mem_image, mem_uniformSquareMesh_iff]
    exact ⟨fun ⟨_, ⟨T, hT, rfl⟩, hx⟩ ↦
        let ⟨y, hy, hyx⟩ := (closedInterior_squareScaleTri a hL T ▸ hx); ⟨y, ⟨T, hT, hy⟩, hyx⟩,
      fun ⟨y, ⟨T, hT, hy⟩, hyx⟩ ↦
        ⟨_, ⟨T, hT, rfl⟩, closedInterior_squareScaleTri a hL T ▸ ⟨y, hy, hyx⟩⟩⟩
  · intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨T₁, hT₁, rfl⟩ := (mem_uniformSquareMesh_iff a hL hN).mp hK₁
    obtain ⟨T₂, hT₂, rfl⟩ := (mem_uniformSquareMesh_iff a hL hN).mp hK₂
    rw [interior_closedInterior_squareScaleTri, interior_closedInterior_squareScaleTri]
    exact Set.disjoint_image_of_injective hinj
      (hdisj T₁ hT₁ T₂ hT₂ fun h ↦ hne (congrArg (squareScaleTri a hL) h))
  · intro K₁ hK₁ K₂ hK₂ hne
    obtain ⟨T₁, hT₁, rfl⟩ := (mem_uniformSquareMesh_iff a hL hN).mp hK₁
    obtain ⟨T₂, hT₂, rfl⟩ := (mem_uniformSquareMesh_iff a hL hN).mp hK₂
    have hTne : T₁ ≠ T₂ := fun h ↦ hne (congrArg (squareScaleTri a hL) h)
    have hcap : (squareScaleTri a hL T₁).closedInterior ∩
        (squareScaleTri a hL T₂).closedInterior =
        squareScaleEquiv a hL '' (T₁.closedInterior ∩ T₂.closedInterior) := by
      rw [closedInterior_squareScaleTri, closedInterior_squareScaleTri]
      exact (Set.image_inter hinj).symm
    rcases hinter T₁ hT₁ T₂ hT₂ hTne with hemp | ⟨i, j, hp, hsing⟩ |
      ⟨i₁, i₂, j₁, j₂, hi, hj, hp₁, hp₂, hseg⟩
    · exact Or.inl (by rw [hcap, hemp, image_empty])
    · exact Or.inr (Or.inl ⟨i, j, by simp [hp], by rw [hcap, hsing, image_singleton]; rfl⟩)
    · exact Or.inr (Or.inr ⟨i₁, i₂, j₁, j₂, hi, hj, by simp [hp₁], by simp [hp₂],
        by rw [hcap, hseg, image_squareScaleEquiv_segment]; rfl⟩)

private lemma edgeLength_squareScaleTri (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (T : Affine.Triangle ℝ TaylorHood.Vec2) (k : Fin 3) :
    edgeLength (squareScaleTri a hL T) k = L * edgeLength T k := by
  have hvec : edgeEnd (squareScaleTri a hL T) k - edgeStart (squareScaleTri a hL T) k =
      L • (edgeEnd T k - edgeStart T k) := by
    ext m
    simp only [edgeEnd_def, edgeStart_def, squareScaleTri_points, PiLp.sub_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]
    ring
  rw [edgeLength_def, hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hL, ← edgeLength_def]

private lemma norm_eq_of_sq_eq {u : TaylorHood.Vec2} {c : ℝ} (hc : 0 ≤ c) (h : ‖u‖ ^ 2 = c ^ 2) :
    ‖u‖ = c := by nlinarith [norm_nonneg u]

private lemma norm_gridPoint_sub {N : ℕ} (hN : 0 < N) (i₁ j₁ i₂ j₂ : ℕ) {c : ℝ} (hc : 0 ≤ c)
    (h : ((i₁ : ℝ) - i₂) ^ 2 + ((j₁ : ℝ) - j₂) ^ 2 = c ^ 2) :
    ‖TaylorHood.gridPoint N i₁ j₁ - TaylorHood.gridPoint N i₂ j₂‖ = c / N := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  refine norm_eq_of_sq_eq (div_nonneg hc hNpos.le) ?_
  rw [TaylorHood.norm_sq_eq_coord_sum, div_pow, ← h]
  simp only [PiLp.sub_apply, TaylorHood.gridPoint_zero, TaylorHood.gridPoint_one]
  field_simp [hNpos.ne']

private lemma triPerimeter_of_mem_uniformTriMesh {N : ℕ} {hN : 0 < N}
    {T : Affine.Triangle ℝ TaylorHood.Vec2} (hT : T ∈ TaylorHood.uniformTriMesh N hN) :
    triPerimeter T = (2 + Real.sqrt 2) / N := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  obtain ⟨i, j, rfl | rfl⟩ := (TaylorHood.mem_uniformTriMesh_iff hN).mp hT
  · rw [triPerimeter_def, Fin.sum_univ_three]
    simp only [edgeLength_def, edgeEnd_zero, edgeStart_zero, edgeEnd_one, edgeStart_one,
      edgeEnd_two, edgeStart_two]
    rw [TaylorHood.lowerTri_points_zero, TaylorHood.lowerTri_points_one,
      TaylorHood.lowerTri_points_two,
      norm_gridPoint_sub hN _ _ _ _ zero_le_one (by push_cast; ring),
      norm_gridPoint_sub hN _ _ _ _ (Real.sqrt_nonneg 2) (by rw [hs2]; push_cast; ring),
      norm_gridPoint_sub hN _ _ _ _ zero_le_one (by push_cast; ring)]; ring
  · rw [triPerimeter_def, Fin.sum_univ_three]
    simp only [edgeLength_def, edgeEnd_zero, edgeStart_zero, edgeEnd_one, edgeStart_one,
      edgeEnd_two, edgeStart_two]
    rw [TaylorHood.upperTri_points_zero, TaylorHood.upperTri_points_one,
      TaylorHood.upperTri_points_two,
      norm_gridPoint_sub hN _ _ _ _ zero_le_one (by push_cast; ring),
      norm_gridPoint_sub hN _ _ _ _ zero_le_one (by push_cast; ring),
      norm_gridPoint_sub hN _ _ _ _ (Real.sqrt_nonneg 2) (by rw [hs2]; push_cast; ring)]; ring

/-- Every triangle `K ∈ uniformSquareMesh a hL N hN` has area `L ^ 2 / (2 * N ^ 2)`. -/
theorem triArea_of_mem_uniformSquareMesh {a : TaylorHood.Vec2} {L : ℝ} {hL : 0 < L}
    {N : ℕ} {hN : 0 < N} {K : Affine.Triangle ℝ TaylorHood.Vec2}
    (hK : K ∈ uniformSquareMesh a hL N hN) : triArea K = L ^ 2 / (2 * (N : ℝ) ^ 2) := by
  obtain ⟨T, hT, rfl⟩ := (mem_uniformSquareMesh_iff a hL hN).mp hK
  have hs : TaylorHood.triSignedArea2D (squareScaleTri a hL T) =
      L ^ 2 * TaylorHood.triSignedArea2D T := by
    simp only [TaylorHood.triSignedArea2D_def, squareScaleTri_points, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul]; ring
  have hA : triArea T = 1 / (2 * (N : ℝ) ^ 2) := by
    obtain ⟨i, j, rfl | rfl⟩ := (TaylorHood.mem_uniformTriMesh_iff hN).mp hT <;>
      simp [triArea_eq_abs_triSignedArea2D]
  rw [triArea_eq_abs_triSignedArea2D, hs, abs_mul, abs_of_pos (sq_pos_of_pos hL),
    ← triArea_eq_abs_triSignedArea2D, hA]; ring

/-- Every triangle `K ∈ uniformSquareMesh a hL N hN` has perimeter `(2 + √2) * (L / N)`. -/
theorem triPerimeter_of_mem_uniformSquareMesh {a : TaylorHood.Vec2} {L : ℝ} {hL : 0 < L}
    {N : ℕ} {hN : 0 < N} {K : Affine.Triangle ℝ TaylorHood.Vec2}
    (hK : K ∈ uniformSquareMesh a hL N hN) : triPerimeter K = (2 + Real.sqrt 2) * (L / N) := by
  obtain ⟨T, hT, rfl⟩ := (mem_uniformSquareMesh_iff a hL hN).mp hK
  have hp : triPerimeter (squareScaleTri a hL T) = L * triPerimeter T := by
    simp only [triPerimeter_def, edgeLength_squareScaleTri a hL T, ← Finset.mul_sum]
  rw [hp, triPerimeter_of_mem_uniformTriMesh hT]; ring

/-- Every triangle `K ∈ uniformSquareMesh a hL N hN` has metric diameter `√2 * (L / N)`. -/
theorem diam_closedInterior_of_mem_uniformSquareMesh {a : TaylorHood.Vec2} {L : ℝ} {hL : 0 < L}
    {N : ℕ} {hN : 0 < N} {K : Affine.Triangle ℝ TaylorHood.Vec2}
    (hK : K ∈ uniformSquareMesh a hL N hN) :
    Metric.diam K.closedInterior = Real.sqrt 2 * (L / N) := by
  obtain ⟨T, hT, rfl⟩ := (mem_uniformSquareMesh_iff a hL hN).mp hK
  have hd : Metric.diam (squareScaleTri a hL T).closedInterior =
      L * Metric.diam T.closedInterior := by
    simp only [diam_closedInterior_eq_max_edgeLength, edgeLength_squareScaleTri a hL T,
      ← mul_max_of_nonneg _ _ hL.le]
  have hdT : Metric.diam T.closedInterior = Real.sqrt 2 / N := by
    obtain ⟨i, j, rfl | rfl⟩ := (TaylorHood.mem_uniformTriMesh_iff hN).mp hT <;> simp
  rw [hd, hdT]; ring

/-- Every triangle `K ∈ uniformSquareMesh a hL N hN` has inscribed-circle radius
`((2 - √2) / 2) * (L / N)`. -/
theorem simplexInradius_of_mem_uniformSquareMesh {a : TaylorHood.Vec2} {L : ℝ} {hL : 0 < L}
    {N : ℕ} {hN : 0 < N} {K : Affine.Triangle ℝ TaylorHood.Vec2}
    (hK : K ∈ uniformSquareMesh a hL N hN) :
    simplexInradius K = ((2 - Real.sqrt 2) / 2) * (L / N) := by
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have h2r : 2 * simplexInradius K = (2 - Real.sqrt 2) * (L / N) := by
    rw [two_mul_simplexInradius_eq]
    apply (div_eq_iff (triPerimeter_pos K).ne').mpr
    rw [triArea_of_mem_uniformSquareMesh hK, triPerimeter_of_mem_uniformSquareMesh hK]
    calc 4 * (L ^ 2 / (2 * (N : ℝ) ^ 2))
        = (4 - Real.sqrt 2 ^ 2) * (L / N) ^ 2 := by
            rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; field_simp [hNne]; ring
      _ = (2 - Real.sqrt 2) * (L / N) * ((2 + Real.sqrt 2) * (L / N)) := by ring
  rw [show simplexInradius K = (2 * simplexInradius K) / 2 by ring, h2r]; ring

/-- Every triangle `K ∈ uniformSquareMesh a hL N hN` has inscribed-diameter-to-diameter aspect
ratio `√2 - 1`. -/
theorem two_mul_simplexInradius_div_diam_of_mem_uniformSquareMesh {a : TaylorHood.Vec2}
    {L : ℝ} {hL : 0 < L} {N : ℕ} {hN : 0 < N} {K : Affine.Triangle ℝ TaylorHood.Vec2}
    (hK : K ∈ uniformSquareMesh a hL N hN) :
    (2 * simplexInradius K) / Metric.diam K.closedInterior = Real.sqrt 2 - 1 := by
  apply (div_eq_iff (diam_closedInterior_pos K).ne').mpr
  rw [simplexInradius_of_mem_uniformSquareMesh hK, diam_closedInterior_of_mem_uniformSquareMesh hK]
  calc 2 * (((2 - Real.sqrt 2) / 2) * (L / N))
      = (Real.sqrt 2 ^ 2 - Real.sqrt 2) * (L / N) := by
          rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
    _ = (Real.sqrt 2 - 1) * (Real.sqrt 2 * (L / N)) := by ring

end ConformityAndInvariants

/-! ### 3. Mesh Diameter, Quasi-Uniformity, Shape-Regularity, and Specializations -/

section RegularityAndSpecializations

/-- Exact mesh diameter `simplexMeshDiam` of `uniformSquareMesh a hL N hN`: `√2 * (L / N)`. -/
@[simp] theorem simplexMeshDiam_uniformSquareMesh (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) :
    simplexMeshDiam (uniformSquareMesh a hL N hN) = Real.sqrt 2 * (L / N) := by
  have hne := uniformSquareMesh_nonempty a hL N hN
  apply le_antisymm
    ((simplexMeshDiam_le_iff hne).mpr fun K hK ↦
      (diam_closedInterior_of_mem_uniformSquareMesh hK).le)
  obtain ⟨K, hK⟩ := hne
  rw [← diam_closedInterior_of_mem_uniformSquareMesh hK]; exact le_simplexMeshDiam hK

/-- `uniformSquareMesh a hL N hN` is `1`-quasi-uniform. -/
theorem isQuasiUniformMesh2D_uniformSquareMesh (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) :
    IsQuasiUniformMesh2D (uniformSquareMesh a hL N hN)
      (uniformSquareMesh_nonempty a hL N hN) 1 :=
  ⟨zero_lt_one, fun _ hK ↦ by
    rw [one_mul, simplexMeshDiam_uniformSquareMesh,
      diam_closedInterior_of_mem_uniformSquareMesh hK]⟩

private lemma sqrt_two_regularity_bounds :
    0 < Real.sqrt 2 - 1 ∧ 0 < (2 - Real.sqrt 2) / 2 ∧
      (2 - Real.sqrt 2) / 2 ≤ Real.sqrt 2 - 1 := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h9 : (3 * Real.sqrt 2) ^ 2 = 18 := by
    calc (3 * Real.sqrt 2) ^ 2 = 9 * Real.sqrt 2 ^ 2 := by ring
      _ = 18 := by rw [hsq]; norm_num
  exact ⟨by nlinarith [Real.sqrt_nonneg 2], by nlinarith [Real.sqrt_nonneg 2],
    by nlinarith [Real.sqrt_nonneg 2]⟩

/-- `uniformSquareMesh a hL N hN` is `(√2 - 1)`-shape-regular. -/
theorem isShapeRegularMesh2D_uniformSquareMesh (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) :
    IsShapeRegularMesh2D (uniformSquareMesh a hL N hN) (Real.sqrt 2 - 1) :=
  ⟨sqrt_two_regularity_bounds.1, fun _ hK ↦
    (two_mul_simplexInradius_div_diam_of_mem_uniformSquareMesh hK).ge⟩

/-- `uniformSquareMesh a hL N hN` is `((2 - √2) / 2)`-shape-regular. -/
theorem isShapeRegularMesh2D_uniformSquareMesh_half (a : TaylorHood.Vec2) {L : ℝ} (hL : 0 < L)
    (N : ℕ) (hN : 0 < N) :
    IsShapeRegularMesh2D (uniformSquareMesh a hL N hN) ((2 - Real.sqrt 2) / 2) :=
  ⟨sqrt_two_regularity_bounds.2.1, fun _ hK ↦
    sqrt_two_regularity_bounds.2.2.trans
      (two_mul_simplexInradius_div_diam_of_mem_uniformSquareMesh hK).ge⟩

/-- Specialization of `uniformSquareMesh` at `a = 0, L = 1` to `TaylorHood.uniformTriMesh`. -/
theorem uniformSquareMesh_zero_one (N : ℕ) (hN : 0 < N) :
    uniformSquareMesh 0 zero_lt_one N hN = TaylorHood.uniformTriMesh N hN := by
  ext K; rw [mem_uniformSquareMesh_iff]
  exact ⟨fun ⟨T, hT, hTK⟩ ↦ by rwa [← hTK, squareScaleTri_zero_one],
    fun hK ↦ ⟨K, hK, squareScaleTri_zero_one K⟩⟩

/-- `TaylorHood.uniformTriMesh N hN` on `[0, 1]²` is `1`-quasi-uniform. -/
theorem isQuasiUniformMesh2D_uniformTriMesh (N : ℕ) (hN : 0 < N) :
    IsQuasiUniformMesh2D (TaylorHood.uniformTriMesh N hN)
      (TaylorHood.uniformTriMesh_nonempty N hN) 1 := by
  simpa [uniformSquareMesh_zero_one] using
    isQuasiUniformMesh2D_uniformSquareMesh 0 zero_lt_one N hN

/-- `TaylorHood.uniformTriMesh N hN` on `[0, 1]²` is `(√2 - 1)`-shape-regular. -/
theorem isShapeRegularMesh2D_uniformTriMesh (N : ℕ) (hN : 0 < N) :
    IsShapeRegularMesh2D (TaylorHood.uniformTriMesh N hN) (Real.sqrt 2 - 1) := by
  simpa [uniformSquareMesh_zero_one] using
    isShapeRegularMesh2D_uniformSquareMesh 0 zero_lt_one N hN

/-- `TaylorHood.uniformTriMesh N hN` on `[0, 1]²` is `((2 - √2) / 2)`-shape-regular. -/
theorem isShapeRegularMesh2D_uniformTriMesh_half (N : ℕ) (hN : 0 < N) :
    IsShapeRegularMesh2D (TaylorHood.uniformTriMesh N hN) ((2 - Real.sqrt 2) / 2) := by
  simpa [uniformSquareMesh_zero_one] using
    isShapeRegularMesh2D_uniformSquareMesh_half 0 zero_lt_one N hN

/-- Open symmetric planar square `(-1, 1)²` in `TaylorHood.Vec2`. -/
def symSquareOpen : Set TaylorHood.Vec2 := squareOpen (TaylorHood.vec2 (-1) (-1)) 2

theorem symSquareOpen_def : symSquareOpen = squareOpen (TaylorHood.vec2 (-1) (-1)) 2 := by rfl

@[simp, grind =] theorem mem_symSquareOpen_iff (x : TaylorHood.Vec2) :
    x ∈ symSquareOpen ↔ x 0 ∈ Set.Ioo (-1 : ℝ) 1 ∧ x 1 ∈ Set.Ioo (-1 : ℝ) 1 := by
  simp [symSquareOpen_def, show (-1 : ℝ) + 2 = 1 by norm_num]

/-- Closed symmetric planar square `[-1, 1]²` in `TaylorHood.Vec2`. -/
def symSquareClosed : Set TaylorHood.Vec2 := squareClosed (TaylorHood.vec2 (-1) (-1)) 2

theorem symSquareClosed_def : symSquareClosed = squareClosed (TaylorHood.vec2 (-1) (-1)) 2 := by
  rfl

@[simp, grind =] theorem mem_symSquareClosed_iff (x : TaylorHood.Vec2) :
    x ∈ symSquareClosed ↔ x 0 ∈ Set.Icc (-1 : ℝ) 1 ∧ x 1 ∈ Set.Icc (-1 : ℝ) 1 := by
  simp [symSquareClosed_def, show (-1 : ℝ) + 2 = 1 by norm_num]

/-- `symSquareOpen` is open in `TaylorHood.Vec2`. -/
theorem isOpen_symSquareOpen : IsOpen symSquareOpen := isOpen_squareOpen _ _

/-- Topological closure of `symSquareOpen` is `symSquareClosed`. -/
@[simp] theorem closure_symSquareOpen : closure symSquareOpen = symSquareClosed :=
  closure_squareOpen _ two_pos

/-- Boundary `symSquareClosed \ symSquareOpen` of `(-1, 1)²` has planar Lebesgue measure zero. -/
theorem volume_symSquareClosed_diff_symSquareOpen :
    (volume : Measure TaylorHood.Vec2) (symSquareClosed \ symSquareOpen) = 0 :=
  volume_squareClosed_diff_squareOpen _ two_pos

/-- Uniform `N × N` diagonal-split triangulation on the symmetric square `(-1, 1)²`. -/
noncomputable def uniformSymSquareMesh (N : ℕ) (hN : 0 < N) :
    Finset (Affine.Triangle ℝ TaylorHood.Vec2) :=
  uniformSquareMesh (TaylorHood.vec2 (-1) (-1)) two_pos N hN

theorem uniformSymSquareMesh_def (N : ℕ) (hN : 0 < N) :
    uniformSymSquareMesh N hN = uniformSquareMesh (TaylorHood.vec2 (-1) (-1)) two_pos N hN := by
  rfl

/-- `uniformSymSquareMesh N hN` is nonempty whenever `0 < N`. -/
theorem uniformSymSquareMesh_nonempty (N : ℕ) (hN : 0 < N) :
    (uniformSymSquareMesh N hN).Nonempty := uniformSquareMesh_nonempty _ two_pos N hN

/-- `uniformSymSquareMesh N hN` contains `2 * N ^ 2` triangles. -/
@[simp] theorem card_uniformSymSquareMesh (N : ℕ) (hN : 0 < N) :
    (uniformSymSquareMesh N hN).card = 2 * N ^ 2 := card_uniformSquareMesh _ two_pos N hN

/-- `uniformSymSquareMesh N hN` is a conforming triangulation of `symSquareOpen`. -/
theorem isConformingTriangulation2D_uniformSymSquareMesh (N : ℕ) (hN : 0 < N) :
    TaylorHood.IsConformingTriangulation2D symSquareOpen (uniformSymSquareMesh N hN) :=
  isConformingTriangulation2D_uniformSquareMesh _ two_pos N hN

/-- Exact mesh diameter `2 * √2 / N` of `uniformSymSquareMesh N hN` on `[-1, 1]²`. -/
@[simp] theorem simplexMeshDiam_uniformSymSquareMesh (N : ℕ) (hN : 0 < N) :
    simplexMeshDiam (uniformSymSquareMesh N hN) = 2 * Real.sqrt 2 / N := by
  rw [uniformSymSquareMesh_def, simplexMeshDiam_uniformSquareMesh]; ring

/-- `uniformSymSquareMesh N hN` on `[-1, 1]²` is `1`-quasi-uniform. -/
theorem isQuasiUniformMesh2D_uniformSymSquareMesh (N : ℕ) (hN : 0 < N) :
    IsQuasiUniformMesh2D (uniformSymSquareMesh N hN) (uniformSymSquareMesh_nonempty N hN) 1 :=
  isQuasiUniformMesh2D_uniformSquareMesh _ two_pos N hN

/-- `uniformSymSquareMesh N hN` on `[-1, 1]²` is `(√2 - 1)`-shape-regular. -/
theorem isShapeRegularMesh2D_uniformSymSquareMesh (N : ℕ) (hN : 0 < N) :
    IsShapeRegularMesh2D (uniformSymSquareMesh N hN) (Real.sqrt 2 - 1) :=
  isShapeRegularMesh2D_uniformSquareMesh _ two_pos N hN

/-- `uniformSymSquareMesh N hN` on `[-1, 1]²` is `((2 - √2) / 2)`-shape-regular. -/
theorem isShapeRegularMesh2D_uniformSymSquareMesh_half (N : ℕ) (hN : 0 < N) :
    IsShapeRegularMesh2D (uniformSymSquareMesh N hN) ((2 - Real.sqrt 2) / 2) :=
  isShapeRegularMesh2D_uniformSquareMesh_half _ two_pos N hN

/-- **Opposite-corner separation (`2 ≤ N`)**: in `uniformSquareMesh a hL N hN`, the opposite
corners `a` and `a + L • TaylorHood.vec2 1 1` of `squareClosed a L` do not belong to any common
closed triangle whenever `2 ≤ N`. -/
theorem corners_not_mem_common_closedInterior_uniformSquareMesh (a : TaylorHood.Vec2) {L : ℝ}
    (hL : 0 < L) {N : ℕ} (hN : 0 < N) (hN2 : 2 ≤ N) :
    ∀ K ∈ uniformSquareMesh a hL N hN,
      ¬ (a ∈ K.closedInterior ∧ a + L • TaylorHood.vec2 1 1 ∈ K.closedInterior) := by
  intro K hK ⟨ha, hc⟩
  have hle : dist a (a + L • TaylorHood.vec2 1 1) ≤ Real.sqrt 2 * (L / N) := by
    rw [← diam_closedInterior_of_mem_uniformSquareMesh hK]
    exact Metric.dist_le_diam_of_mem K.isCompact_closedInterior.isBounded ha hc
  have hnorm11 : ‖TaylorHood.vec2 1 1‖ = Real.sqrt 2 := norm_eq_of_sq_eq (Real.sqrt_nonneg 2)
    (by rw [TaylorHood.norm_vec2_sq, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num)
  have hdist : dist a (a + L • TaylorHood.vec2 1 1) = Real.sqrt 2 * L := by
    rw [dist_eq_norm, show a - (a + L • TaylorHood.vec2 1 1) = -(L • TaylorHood.vec2 1 1) by abel,
      norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos hL, hnorm11, mul_comm]
  have hlt : L / N < L := div_lt_self hL (by exact_mod_cast hN2)
  have hsqrt_pos : 0 < Real.sqrt 2 := by linarith [sqrt_two_regularity_bounds.1]
  nlinarith

/-- **Sharpness at `N = 1`**: when `N = 1`, both opposite corners `a` and
`a + L • TaylorHood.vec2 1 1` lie in `(squareLowerTri a hL 1 zero_lt_one 0 0).closedInterior`. -/
theorem corners_mem_common_closedInterior_uniformSquareMesh_one (a : TaylorHood.Vec2) {L : ℝ}
    (hL : 0 < L) :
    ∃ K ∈ uniformSquareMesh a hL 1 zero_lt_one,
      a ∈ K.closedInterior ∧ a + L • TaylorHood.vec2 1 1 ∈ K.closedInterior := by
  let K₀ := squareLowerTri a hL 1 zero_lt_one 0 0
  refine ⟨K₀, squareLowerTri_mem_uniformSquareMesh a hL zero_lt_one 0 0, ?_, ?_⟩
  · have hmem := K₀.point_mem_closedInterior 0
    rwa [show K₀.points 0 = a by simp [K₀, squareLowerTri_points, TaylorHood.gridPoint_def]] at hmem
  · have hmem := K₀.point_mem_closedInterior 2
    rwa [show K₀.points 2 = a + L • TaylorHood.vec2 1 1 by
      simp [K₀, squareLowerTri_points, TaylorHood.gridPoint_def]] at hmem

end RegularityAndSpecializations

end FiniteElement

end
