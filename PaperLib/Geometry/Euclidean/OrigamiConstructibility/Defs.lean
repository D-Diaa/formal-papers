module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Projection

/-!
# Planar Lines, Reflections, and Straightedge-Compass / Origami Constructibility (`Defs`)

Canonical Euclidean planar foundations for classical straightedge-and-compass constructibility and
Huzita–Justin–Hatori straight-line origami constructibility (operations O1–O7) on the genuine
2-dimensional Euclidean carrier `EuclideanSpace ℝ (Fin 2)`:

1. **Planar coordinate helpers**: `PaperLib.EuclideanGeometry.planarPt`,
   `PaperLib.EuclideanGeometry.perpVec`, `PaperLib.EuclideanGeometry.planarDet`, and
   coordinate/inner-product/norm/distance simplification APIs.
2. **Planar lines and orthogonal reflections**: `PaperLib.EuclideanGeometry.PlanarLine` wrapping
   nonempty 1-dimensional `AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))` with
   `EuclideanGeometry.reflection`, normal-form lines
   `PaperLib.EuclideanGeometry.PlanarLine.ofNormal`, unit-normal existence
   `PaperLib.EuclideanGeometry.PlanarLine.exists_unit_normal`, the explicit reflection formula
   `PaperLib.EuclideanGeometry.PlanarLine.reflect_ofNormal_apply`, standard constructors
   (`PlanarLine.through`, `PlanarLine.perpBisector`, `PlanarLine.perpThrough`, `horizLine`,
   `vertLine`), and Cramér unique-intersection characterizations.
3. **Planar circles**: `PaperLib.EuclideanGeometry.PlanarCircle` and
   `PaperLib.EuclideanGeometry.PlanarCircle.through` with `SetLike` extensionality.
4. **Constructibility predicates**: classical `PaperLib.EuclideanGeometry.IsCompassPoint` and
   `PaperLib.Real.IsCompassConstructible`, and mutual Huzita–Justin–Hatori
   `PaperLib.EuclideanGeometry.IsOrigamiPoint`,
   `PaperLib.EuclideanGeometry.PlanarLine.IsOrigamiLine`, and
   `PaperLib.Real.IsOrigamiConstructible`.

## Main definitions

* `PaperLib.EuclideanGeometry.planarPt`, `PaperLib.EuclideanGeometry.perpVec`,
  `PaperLib.EuclideanGeometry.planarDet`.
* `PaperLib.EuclideanGeometry.PlanarLine`, `PaperLib.EuclideanGeometry.PlanarLine.reflect`,
  `PaperLib.EuclideanGeometry.PlanarLine.ofNormal`,
  `PaperLib.EuclideanGeometry.PlanarLine.through`,
  `PaperLib.EuclideanGeometry.PlanarLine.perpBisector`,
  `PaperLib.EuclideanGeometry.PlanarLine.perpThrough`,
  `PaperLib.EuclideanGeometry.horizLine`, `PaperLib.EuclideanGeometry.vertLine`.
* `PaperLib.EuclideanGeometry.PlanarCircle`, `PaperLib.EuclideanGeometry.PlanarCircle.through`.
* `PaperLib.EuclideanGeometry.IsCompassPoint`, `PaperLib.Real.IsCompassConstructible`,
  `PaperLib.EuclideanGeometry.IsOrigamiPoint`,
  `PaperLib.EuclideanGeometry.PlanarLine.IsOrigamiLine`,
  `PaperLib.Real.IsOrigamiConstructible`.

## Main results

* `PaperLib.EuclideanGeometry.planar_ext_iff`,
  `PaperLib.EuclideanGeometry.inner_eq_coord_mul_add`,
  `PaperLib.EuclideanGeometry.norm_sq_eq_coord_sq_add`,
  `PaperLib.EuclideanGeometry.dist_sq_eq_coord_sq_add`.
* `PaperLib.EuclideanGeometry.PlanarLine.exists_unit_normal`,
  `PaperLib.EuclideanGeometry.PlanarLine.reflect_ofNormal_apply`,
  `PaperLib.EuclideanGeometry.PlanarLine.existsUnique_mem_ofNormal_iff`,
  `PaperLib.EuclideanGeometry.PlanarLine.mem_ofNormal_and_mem_ofNormal_iff_of_planarDet_ne_zero`.
* `PaperLib.EuclideanGeometry.PlanarLine.reflect_eq_iff_eq_perpBisector`,
  `PaperLib.EuclideanGeometry.PlanarLine.ne_and_reflect_image_self_iff`,
  `PaperLib.EuclideanGeometry.PlanarLine.eq_perpThrough_iff_of_mem`.

## References

* R. C. Alperin, *A Mathematical Theory of Origami Constructions and Numbers*, New York Journal of
  Mathematics 6 (2000), 119–133.
* T. C. Hull, *Solving Cubics With Creases: The Work of Beloch and Lill*, The American Mathematical
  Monthly 118 (2011), no. 4, 307–315, DOI `10.4169/amer.math.monthly.118.04.307`.
* G. E. Martin, *Geometric Constructions*, Springer, New York, 1998,
  DOI `10.1007/978-1-4612-0629-3`.
* D. A. Cox, *Galois Theory*, 2nd ed., Wiley, 2012, DOI `10.1002/9781118218457`.
* R. Hartshorne, *Geometry: Euclid and Beyond*, Springer, New York, 2000,
  DOI `10.1007/978-0-387-22676-7`.
-/

public section

open AffineSubspace Set
open scoped RealInnerProductSpace

namespace PaperLib.EuclideanGeometry

noncomputable section

/-! ### 1. Planar coordinate, quarter-turn, and determinant helpers -/

/-- The point `(x, y)` in the Euclidean plane `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] def planarPt (x y : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[x, y]

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.planarPt`. -/
theorem planarPt_def (x y : ℝ) : planarPt x y = !₂[x, y] := rfl

@[simp, grind =] theorem planarPt_apply_zero (x y : ℝ) : planarPt x y 0 = x := rfl

@[simp, grind =] theorem planarPt_apply_one (x y : ℝ) : planarPt x y 1 = y := rfl

@[simp, grind =] theorem planarPt_eta (p : EuclideanSpace ℝ (Fin 2)) : planarPt (p 0) (p 1) = p :=
  by ext i; fin_cases i <;> rfl

@[simp, grind =]
theorem planarPt_ext_iff {x₁ y₁ x₂ y₂ : ℝ} :
    planarPt x₁ y₁ = planarPt x₂ y₂ ↔ x₁ = x₂ ∧ y₁ = y₂ := by
  refine ⟨fun h ↦ ⟨by simpa using congrArg (fun p ↦ p 0) h,
    by simpa using congrArg (fun p ↦ p 1) h⟩, ?_⟩
  rintro ⟨rfl, rfl⟩; rfl

/-- The origin `planarPt 0 0` equals `0` in `EuclideanSpace ℝ (Fin 2)`. -/
theorem planarPt_zero : planarPt 0 0 = 0 := by ext i; fin_cases i <;> rfl

theorem planarPt_eq_zero_iff {x y : ℝ} : planarPt x y = 0 ↔ x = 0 ∧ y = 0 := by
  rw [← planarPt_zero, planarPt_ext_iff]

theorem planarPt_ne_zero_iff {x y : ℝ} : planarPt x y ≠ 0 ↔ x ≠ 0 ∨ y ≠ 0 := by
  rw [ne_eq, planarPt_eq_zero_iff, not_and_or]

theorem planarPt_one_ne_zero (t : ℝ) : planarPt 1 t ≠ 0 :=
  planarPt_ne_zero_iff.mpr (Or.inl one_ne_zero)

theorem planarPt_ne_zero_of_snd_one (r : ℝ) : planarPt r 1 ≠ 0 :=
  planarPt_ne_zero_iff.mpr (Or.inr one_ne_zero)

@[simp, grind =] theorem planarPt_add (x₁ y₁ x₂ y₂ : ℝ) :
    planarPt x₁ y₁ + planarPt x₂ y₂ = planarPt (x₁ + x₂) (y₁ + y₂) := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem planarPt_sub (x₁ y₁ x₂ y₂ : ℝ) :
    planarPt x₁ y₁ - planarPt x₂ y₂ = planarPt (x₁ - x₂) (y₁ - y₂) := by ext i; fin_cases i <;> rfl

@[simp, grind =] theorem planarPt_neg (x y : ℝ) : -planarPt x y = planarPt (-x) (-y) := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem planarPt_smul (c x y : ℝ) :
    c • planarPt x y = planarPt (c * x) (c * y) := by ext i; fin_cases i <;> rfl

/-- Midpoint of two planar points in coordinates. -/
theorem midpoint_planarPt (x₁ y₁ x₂ y₂ : ℝ) :
    midpoint ℝ (planarPt x₁ y₁) (planarPt x₂ y₂) =
      planarPt ((x₁ + x₂) / 2) ((y₁ + y₂) / 2) := by
  ext i; fin_cases i <;> simp [midpoint_eq_smul_add] <;> ring

@[simp, grind =] theorem inner_planarPt (x₁ y₁ x₂ y₂ : ℝ) :
    inner ℝ (planarPt x₁ y₁) (planarPt x₂ y₂) = x₁ * x₂ + y₁ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Coordinate extensionality on `EuclideanSpace ℝ (Fin 2)`. -/
theorem planar_ext_iff {p q : EuclideanSpace ℝ (Fin 2)} : p = q ↔ p 0 = q 0 ∧ p 1 = q 1 := by
  refine ⟨fun h ↦ ⟨congrArg (· 0) h, congrArg (· 1) h⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
  ext i; fin_cases i <;> [exact h0; exact h1]

/-- Coordinate expansion of the Euclidean inner product on `EuclideanSpace ℝ (Fin 2)`. -/
theorem inner_eq_coord_mul_add (p q : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ p q = p 0 * q 0 + p 1 * q 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

/-- Squared Euclidean norm of `planarPt x y`. -/
theorem norm_sq_planarPt (x y : ℝ) : ‖planarPt x y‖ ^ 2 = x ^ 2 + y ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_planarPt]; ring

/-- Coordinate expansion of the squared Euclidean norm on `EuclideanSpace ℝ (Fin 2)`. -/
theorem norm_sq_eq_coord_sq_add (p : EuclideanSpace ℝ (Fin 2)) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_eq_coord_mul_add]; ring

/-- Euclidean norm of `planarPt x y`. -/
theorem norm_planarPt (x y : ℝ) : ‖planarPt x y‖ = √(x ^ 2 + y ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg _), norm_sq_planarPt]

/-- Squared Euclidean distance between `planarPt x₁ y₁` and `planarPt x₂ y₂`. -/
theorem dist_sq_planarPt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planarPt x₁ y₁) (planarPt x₂ y₂) ^ 2 = (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [dist_eq_norm, planarPt_sub, norm_sq_planarPt]

/-- Coordinate expansion of squared Euclidean distance on `EuclideanSpace ℝ (Fin 2)`. -/
theorem dist_sq_eq_coord_sq_add (p q : EuclideanSpace ℝ (Fin 2)) :
    dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [dist_eq_norm, norm_sq_eq_coord_sq_add]; rfl

@[simp, grind =] theorem dist_planarPt (x₁ y₁ x₂ y₂ : ℝ) :
    dist (planarPt x₁ y₁) (planarPt x₂ y₂) = √((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  rw [dist_eq_norm, planarPt_sub, norm_planarPt]

/-- Counterclockwise 90-degree rotation `(-v 1, v 0)` of a vector `v` in `ℝ²`. -/
@[expose] def perpVec (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planarPt (-v 1) (v 0)

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.perpVec`. -/
theorem perpVec_def (v : EuclideanSpace ℝ (Fin 2)) : perpVec v = planarPt (-v 1) (v 0) := rfl

@[simp, grind =] theorem perpVec_apply_zero (v : EuclideanSpace ℝ (Fin 2)) : perpVec v 0 = -v 1 :=
  rfl

@[simp, grind =] theorem perpVec_apply_one (v : EuclideanSpace ℝ (Fin 2)) : perpVec v 1 = v 0 :=
  rfl

@[simp, grind =] theorem perpVec_planarPt (x y : ℝ) :
    perpVec (planarPt x y) = planarPt (-y) x := rfl

@[simp, grind =] theorem norm_perpVec (v : EuclideanSpace ℝ (Fin 2)) : ‖perpVec v‖ = ‖v‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (perpVec v)), ← Real.sqrt_sq (norm_nonneg v),
    norm_sq_eq_coord_sq_add, norm_sq_eq_coord_sq_add, perpVec_apply_zero, perpVec_apply_one,
    neg_sq, add_comm]

@[simp, grind =] theorem perpVec_eq_zero_iff {v : EuclideanSpace ℝ (Fin 2)} :
    perpVec v = 0 ↔ v = 0 := by rw [← norm_eq_zero, norm_perpVec, norm_eq_zero]

@[simp, grind =] theorem inner_self_perpVec (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ v (perpVec v) = 0 := by rw [inner_eq_coord_mul_add]; simp; ring

@[simp, grind =] theorem inner_perpVec_self (v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (perpVec v) v = 0 := by rw [real_inner_comm, inner_self_perpVec]

/-- Two-dimensional determinant `u 0 * v 1 - u 1 * v 0` of planar vectors `u, v`. -/
@[expose] def planarDet (u v : EuclideanSpace ℝ (Fin 2)) : ℝ := u 0 * v 1 - u 1 * v 0

/-- Definitional unfolding of `PaperLib.EuclideanGeometry.planarDet`. -/
theorem planarDet_def (u v : EuclideanSpace ℝ (Fin 2)) :
    planarDet u v = u 0 * v 1 - u 1 * v 0 := rfl

@[simp, grind =] theorem planarDet_planarPt (x₁ y₁ x₂ y₂ : ℝ) :
    planarDet (planarPt x₁ y₁) (planarPt x₂ y₂) = x₁ * y₂ - y₁ * x₂ := rfl

theorem inner_perpVec_left (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ (perpVec u) v = planarDet u v := by
  rw [inner_eq_coord_mul_add, planarDet_def]; simp; ring

theorem inner_perpVec_right (u v : EuclideanSpace ℝ (Fin 2)) :
    inner ℝ u (perpVec v) = -planarDet u v := by
  rw [inner_eq_coord_mul_add, planarDet_def]; simp; ring

theorem planarDet_eq_zero_iff_exists_smul {u v : EuclideanSpace ℝ (Fin 2)} (hv : v ≠ 0) :
    planarDet u v = 0 ↔ ∃ r : ℝ, u = r • v := by
  constructor
  · intro hdet
    rw [planarDet_def, sub_eq_zero] at hdet
    by_cases hv0 : v 0 = 0
    · have hv1 : v 1 ≠ 0 := fun h1 ↦ hv (planar_ext_iff.mpr ⟨by simpa using hv0, by simpa using h1⟩)
      refine ⟨u 1 / v 1, ?_⟩
      ext i; fin_cases i
      · simp only [Fin.zero_eta, PiLp.smul_apply, smul_eq_mul]
        apply mul_left_cancel₀ hv1
        calc
          v 1 * u 0 = u 1 * v 0 := by linarith
          _ = v 1 * (u 1 / v 1 * v 0) := by field_simp [hv1]
      · simp [div_mul_cancel₀ _ hv1]
    · refine ⟨u 0 / v 0, ?_⟩
      ext i; fin_cases i
      · simp [div_mul_cancel₀ _ hv0]
      · simp only [Fin.mk_one, PiLp.smul_apply, smul_eq_mul]
        apply mul_left_cancel₀ hv0
        calc
          v 0 * u 1 = u 0 * v 1 := by linarith
          _ = v 0 * (u 0 / v 0 * v 1) := by field_simp [hv0]
  · rintro ⟨r, rfl⟩
    simp [planarDet_def]; ring

/-! ### 2. Planar lines, reflections, and normal form -/

private theorem finrank_euclideanSpace_two :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2 := by simp

private theorem finrank_orthogonal_eq_one {W : Submodule ℝ (EuclideanSpace ℝ (Fin 2))}
    (hW : Module.finrank ℝ W = 1) : Module.finrank ℝ Wᗮ = 1 := by
  have hsum := Submodule.finrank_add_finrank_orthogonal W
  rw [hW, finrank_euclideanSpace_two] at hsum; omega

private theorem finrank_orthogonal_span_singleton {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) :
    Module.finrank ℝ (ℝ ∙ u)ᗮ = 1 :=
  finrank_orthogonal_eq_one (finrank_span_singleton hu)

/-- A line in the Euclidean plane `ℝ²`, represented canonically as a nonempty 1-dimensional
affine subspace of `EuclideanSpace ℝ (Fin 2)`. -/
structure PlanarLine where
  /-- The underlying 1-dimensional affine subspace of `ℝ²`. -/
  toAffineSubspace : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))
  /-- A planar line is nonempty. -/
  nonempty : (toAffineSubspace : Set (EuclideanSpace ℝ (Fin 2))).Nonempty
  /-- The direction submodule of a planar line has real dimension `1`. -/
  finrank_direction : Module.finrank ℝ toAffineSubspace.direction = 1

namespace PlanarLine

/-- Injectivity of `PlanarLine.toAffineSubspace`. -/
theorem toAffineSubspace_injective : Function.Injective PlanarLine.toAffineSubspace := by
  rintro ⟨s₁, _, _⟩ ⟨s₂, _, _⟩ rfl; rfl

/-- Set-like membership of points on a planar line. -/
instance instSetLike : SetLike PlanarLine (EuclideanSpace ℝ (Fin 2)) where
  coe L := (L.toAffineSubspace : Set (EuclideanSpace ℝ (Fin 2)))
  coe_injective _ _ h := toAffineSubspace_injective (SetLike.coe_injective h)

@[ext] theorem ext {L₁ L₂ : PlanarLine} (h : ∀ p, p ∈ L₁ ↔ p ∈ L₂) : L₁ = L₂ := SetLike.ext h

@[simp, grind =] theorem mem_toAffineSubspace {L : PlanarLine} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ L.toAffineSubspace ↔ p ∈ L := Iff.rfl

@[simp] theorem coe_toAffineSubspace (L : PlanarLine) :
    (L.toAffineSubspace : Set (EuclideanSpace ℝ (Fin 2))) = (L : Set (EuclideanSpace ℝ (Fin 2))) :=
  rfl

/-- Every planar line has a nonempty underlying affine subspace subtype. -/
instance instNonemptyToAffineSubspace (L : PlanarLine) : Nonempty L.toAffineSubspace :=
  L.nonempty.to_subtype

/-- Every planar line is nonempty as a subtype. -/
instance instNonempty (L : PlanarLine) : Nonempty L := L.nonempty.to_subtype

/-- Two planar lines with `L₁.toAffineSubspace ≤ L₂.toAffineSubspace` are equal. -/
theorem eq_of_le_toAffineSubspace {L₁ L₂ : PlanarLine}
    (hle : L₁.toAffineSubspace ≤ L₂.toAffineSubspace) : L₁ = L₂ := by
  obtain ⟨p, hp⟩ := L₁.nonempty
  have hdir : L₁.toAffineSubspace.direction = L₂.toAffineSubspace.direction :=
    Submodule.eq_of_le_of_finrank_eq (direction_le hle)
      (L₁.finrank_direction.trans L₂.finrank_direction.symm)
  apply toAffineSubspace_injective
  rw [← AffineSubspace.mk'_eq hp, ← AffineSubspace.mk'_eq (hle hp), hdir]

/-- Euclidean orthogonal reflection across a planar line `L`. -/
def reflect (L : PlanarLine) : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  EuclideanGeometry.reflection L.toAffineSubspace

/-- Definitional unfolding of `PlanarLine.reflect`. -/
theorem reflect_def (L : PlanarLine) :
    L.reflect = EuclideanGeometry.reflection L.toAffineSubspace := by rfl

@[simp, grind =] theorem reflect_reflect (L : PlanarLine) (p : EuclideanSpace ℝ (Fin 2)) :
    L.reflect (L.reflect p) = p := EuclideanGeometry.reflection_reflection L.toAffineSubspace p

@[simp, grind =] theorem reflect_symm (L : PlanarLine) : L.reflect.symm = L.reflect :=
  EuclideanGeometry.reflection_symm L.toAffineSubspace

theorem reflect_involutive (L : PlanarLine) : Function.Involutive L.reflect := L.reflect_reflect

@[simp] theorem reflect_eq_self_iff {L : PlanarLine} {p : EuclideanSpace ℝ (Fin 2)} :
    L.reflect p = p ↔ p ∈ L := EuclideanGeometry.reflection_eq_self_iff p

theorem dist_reflect_eq_of_mem {L : PlanarLine} {q : EuclideanSpace ℝ (Fin 2)} (hq : q ∈ L)
    (p : EuclideanSpace ℝ (Fin 2)) : dist q (L.reflect p) = dist q p :=
  EuclideanGeometry.dist_reflection_eq_of_mem L.toAffineSubspace hq p

theorem reflect_image_eq_iff {L L₁ L₂ : PlanarLine} :
    L.reflect '' (L₁ : Set (EuclideanSpace ℝ (Fin 2))) = (L₂ : Set (EuclideanSpace ℝ (Fin 2))) ↔
      ∀ p, p ∈ L₂ ↔ L.reflect p ∈ L₁ := by
  constructor
  · intro h p
    rw [← SetLike.mem_coe, ← h]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ by simpa using hq,
      fun hp ↦ ⟨L.reflect p, hp, L.reflect_reflect p⟩⟩
  · intro h
    ext p
    simp only [Set.mem_image, SetLike.mem_coe, h]
    exact ⟨fun ⟨q, hq, hqp⟩ ↦ hqp ▸ by simpa using hq,
      fun hp ↦ ⟨L.reflect p, hp, L.reflect_reflect p⟩⟩

/-- The planar line `{p ∈ ℝ² | inner ℝ p u = c}` with nonzero normal vector `u` and offset `c`. -/
def ofNormal (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) (c : ℝ) : PlanarLine where
  toAffineSubspace := AffineSubspace.mk' ((c / ‖u‖ ^ 2) • u) (ℝ ∙ u)ᗮ
  nonempty := ⟨(c / ‖u‖ ^ 2) • u, AffineSubspace.self_mem_mk' _ _⟩
  finrank_direction := by
    rw [AffineSubspace.direction_mk']
    exact finrank_orthogonal_span_singleton hu

@[simp, grind =]
theorem direction_ofNormal (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) (c : ℝ) :
    (ofNormal u hu c).toAffineSubspace.direction = (ℝ ∙ u)ᗮ :=
  AffineSubspace.direction_mk' _ _

@[simp, grind =]
theorem mem_ofNormal {u : EuclideanSpace ℝ (Fin 2)} {hu : u ≠ 0} {c : ℝ}
    {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ ofNormal u hu c ↔ inner ℝ p u = c := by
  have hun : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  change p ∈ AffineSubspace.mk' ((c / ‖u‖ ^ 2) • u) (ℝ ∙ u)ᗮ ↔ inner ℝ p u = c
  rw [AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_orthogonal_singleton_iff_inner_right,
    real_inner_comm, inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
    div_mul_cancel₀ c hun, sub_eq_zero]

/-- Rescaling `(u, c)` by a nonzero real scalar defines the same planar line. -/
theorem ofNormal_smul {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0) {r : ℝ} (hr : r ≠ 0) (c : ℝ) :
    ofNormal (r • u) (smul_ne_zero hr hu) (r * c) = ofNormal u hu c := by
  ext p
  simp only [mem_ofNormal, inner_smul_right]
  exact mul_right_inj' hr

/-- Characterization of equality between two normal-form planar lines. -/
theorem ofNormal_eq_ofNormal_iff {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    {hu₁ : u₁ ≠ 0} {hu₂ : u₂ ≠ 0} {c₁ c₂ : ℝ} :
    ofNormal u₁ hu₁ c₁ = ofNormal u₂ hu₂ c₂ ↔
      ∃ r : ℝ, r ≠ 0 ∧ u₁ = r • u₂ ∧ c₁ = r * c₂ := by
  constructor
  · intro h
    have hdir : (ℝ ∙ u₁)ᗮ = (ℝ ∙ u₂)ᗮ := by
      simpa using congrArg (fun L : PlanarLine ↦ L.toAffineSubspace.direction) h
    have hspan : (ℝ ∙ u₁) = (ℝ ∙ u₂) := by
      have h1 := congrArg Submodule.orthogonal hdir
      simpa only [Submodule.orthogonal_orthogonal] using h1
    have hu₁_mem : u₁ ∈ (ℝ ∙ u₂) := hspan ▸ Submodule.mem_span_singleton_self u₁
    rw [Submodule.mem_span_singleton] at hu₁_mem
    obtain ⟨r, hr_eq⟩ := hu₁_mem
    have hr0 : r ≠ 0 := by rintro rfl; exact hu₁ (by simpa using hr_eq.symm)
    refine ⟨r, hr0, hr_eq.symm, ?_⟩
    obtain ⟨p, hp⟩ := (ofNormal u₂ hu₂ c₂).nonempty
    have hp₂ : inner ℝ p u₂ = c₂ := mem_ofNormal.mp hp
    have hp₁ : inner ℝ p u₁ = c₁ := mem_ofNormal.mp (h ▸ hp)
    rw [← hp₁, ← hr_eq, inner_smul_right, hp₂]
  · rintro ⟨r, hr, rfl, rfl⟩
    exact ofNormal_smul hu₂ hr c₂

/-- Every planar line admits a representation `ofNormal u hu c` with a unit normal `‖u‖ = 1`. -/
theorem exists_unit_normal (L : PlanarLine) :
    ∃ u : EuclideanSpace ℝ (Fin 2), ∃ hu : u ≠ 0, ∃ c : ℝ, ‖u‖ = 1 ∧ L = ofNormal u hu c := by
  have hfin : Module.finrank ℝ L.toAffineSubspace.directionᗮ = 1 :=
    finrank_orthogonal_eq_one L.finrank_direction
  have hne_bot : L.toAffineSubspace.directionᗮ ≠ ⊥ := by
    intro hbot; rw [hbot, finrank_bot] at hfin; omega
  obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
  have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  let u : EuclideanSpace ℝ (Fin 2) := ‖v‖⁻¹ • v
  have hu1 : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_norm, inv_mul_cancel₀ hvn]
  have hu0 : u ≠ 0 := by intro h0; rw [h0, norm_zero] at hu1; exact zero_ne_one hu1
  have hu_mem : u ∈ L.toAffineSubspace.directionᗮ := Submodule.smul_mem _ _ hv_mem
  have hspan : (ℝ ∙ u) = L.toAffineSubspace.directionᗮ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hu_mem))
      ((finrank_span_singleton hu0).trans hfin.symm)
  have hdir : L.toAffineSubspace.direction = (ℝ ∙ u)ᗮ := by
    rw [hspan, Submodule.orthogonal_orthogonal]
  obtain ⟨p₀, hp₀⟩ := L.nonempty
  refine ⟨u, hu0, inner ℝ p₀ u, hu1, ?_⟩
  apply eq_of_le_toAffineSubspace
  have hp₀_mem : p₀ ∈ (ofNormal u hu0 (inner ℝ p₀ u)).toAffineSubspace := by
    rw [mem_toAffineSubspace, mem_ofNormal]
  rw [← AffineSubspace.mk'_eq hp₀, ← AffineSubspace.mk'_eq hp₀_mem, direction_ofNormal, hdir]

/-- Explicit Euclidean reflection formula across `PlanarLine.ofNormal u hu c`. -/
theorem reflect_ofNormal_apply (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (ofNormal u hu c).reflect p = p + (2 * (c - inner ℝ p u) / ‖u‖ ^ 2) • u := by
  have hun : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hu)
  let p₀ : EuclideanSpace ℝ (Fin 2) := (c / ‖u‖ ^ 2) • u
  have hp₀ : p₀ ∈ (ofNormal u hu c).toAffineSubspace := by
    rw [mem_toAffineSubspace, mem_ofNormal]
    simp [p₀, real_inner_smul_left, div_mul_cancel₀ _ hun]
  rw [reflect_def, EuclideanGeometry.reflection_apply_of_mem _ p hp₀, direction_ofNormal,
    vsub_eq_sub, vadd_eq_add, Submodule.reflection_orthogonal_apply,
    Submodule.reflection_singleton_apply]
  have hinner : inner ℝ u (p - p₀) = inner ℝ p u - c := by
    rw [real_inner_comm, inner_sub_left]
    simp [p₀, real_inner_smul_left, div_mul_cancel₀ _ hun]
  rw [hinner]
  ext i
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
    RCLike.ofReal_real_eq_id, id_eq, p₀]
  ring

/-- Explicit Euclidean reflection formula across `ofNormal u hu c` when `‖u‖ = 1`. -/
theorem reflect_ofNormal_apply_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : u ≠ 0)
    (hu1 : ‖u‖ = 1) (c : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    (ofNormal u hu c).reflect p = p + (2 * (c - inner ℝ p u)) • u := by
  rw [reflect_ofNormal_apply, hu1, one_pow, div_one]

/-! ### 3. Standard planar line constructors and intersections -/

/-- The planar line passing through two distinct points `p ≠ q`. -/
def through {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) : PlanarLine where
  toAffineSubspace := line[ℝ, p, q]
  nonempty := ⟨p, left_mem_affineSpan_pair ℝ p q⟩
  finrank_direction := by
    rw [direction_affineSpan, vectorSpan_pair_rev]
    exact finrank_span_singleton (vsub_ne_zero.mpr hpq.symm)

theorem toAffineSubspace_through {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    (through hpq).toAffineSubspace = line[ℝ, p, q] := by rfl

theorem left_mem_through {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) : p ∈ through hpq :=
  left_mem_affineSpan_pair ℝ p q

theorem right_mem_through {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) : q ∈ through hpq :=
  right_mem_affineSpan_pair ℝ p q

theorem mem_through_iff {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    r ∈ through hpq ↔ ∃ t : ℝ, r = p + t • (q - p) := by
  have hp_mem : p ∈ (through hpq).toAffineSubspace := left_mem_through hpq
  have hdir : (through hpq).toAffineSubspace.direction = (ℝ ∙ (q - p)) := by
    rw [toAffineSubspace_through, direction_affineSpan, vectorSpan_pair_rev, vsub_eq_sub]
  rw [← mem_toAffineSubspace, ← AffineSubspace.mk'_eq hp_mem, AffineSubspace.mem_mk',
    vsub_eq_sub, hdir, Submodule.mem_span_singleton]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, eq_add_of_sub_eq' ht.symm⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht, add_sub_cancel_left]⟩⟩

/-- If a planar line `L` contains two distinct points `p ≠ q`, then `L = through hpq`. -/
theorem eq_through_of_mem {L : PlanarLine} {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q)
    (hp : p ∈ L) (hq : q ∈ L) : L = through hpq := by
  symm; apply eq_of_le_toAffineSubspace
  rw [toAffineSubspace_through, affineSpan_le]
  rintro x (rfl | rfl) <;> [exact hp; exact hq]

theorem through_comm {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    through hpq = through hpq.symm :=
  eq_through_of_mem hpq.symm (right_mem_through hpq) (left_mem_through hpq)

/-- Normal-form representation of `PlanarLine.through hpq`. -/
theorem through_eq_ofNormal {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    through hpq =
      ofNormal (perpVec (q - p)) (perpVec_eq_zero_iff.not.mpr (sub_ne_zero.mpr hpq.symm))
        (inner ℝ p (perpVec (q - p))) := by
  symm
  apply eq_through_of_mem hpq
  · rw [mem_ofNormal]
  · rw [mem_ofNormal]
    calc
      inner ℝ q (perpVec (q - p)) = inner ℝ (p + (q - p)) (perpVec (q - p)) := by
        rw [add_sub_cancel]
      _ = inner ℝ p (perpVec (q - p)) + inner ℝ (q - p) (perpVec (q - p)) :=
        inner_add_left _ _ _
      _ = inner ℝ p (perpVec (q - p)) := by rw [inner_self_perpVec, add_zero]

/-- The perpendicular bisector of the segment between two distinct points `p ≠ q`. -/
def perpBisector {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) : PlanarLine where
  toAffineSubspace := AffineSubspace.perpBisector p q
  nonempty := AffineSubspace.perpBisector_nonempty
  finrank_direction := by
    rw [AffineSubspace.direction_perpBisector]
    exact finrank_orthogonal_span_singleton (vsub_ne_zero.mpr hpq.symm)

theorem toAffineSubspace_perpBisector {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    (perpBisector hpq).toAffineSubspace = AffineSubspace.perpBisector p q := by rfl

@[simp, grind =] theorem mem_perpBisector_iff {p q r : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    r ∈ perpBisector hpq ↔ dist r p = dist r q := AffineSubspace.mem_perpBisector_iff_dist_eq

theorem midpoint_mem_perpBisector {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    midpoint ℝ p q ∈ perpBisector hpq := AffineSubspace.midpoint_mem_perpBisector p q

@[simp, grind =] theorem reflect_perpBisector_left {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    (perpBisector hpq).reflect p = q := EuclideanGeometry.reflection_perpBisector_left p q

@[simp, grind =] theorem reflect_perpBisector_right {p q : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) : (perpBisector hpq).reflect q = p :=
  EuclideanGeometry.reflection_perpBisector_right q p

/-- A planar line `L` reflects `p` to a distinct point `q` iff `L` is `perpBisector hpq`. -/
theorem reflect_eq_iff_eq_perpBisector {L : PlanarLine} {p q : EuclideanSpace ℝ (Fin 2)}
    (hpq : p ≠ q) : L.reflect p = q ↔ L = perpBisector hpq := by
  constructor
  · intro h
    apply eq_of_le_toAffineSubspace
    rw [toAffineSubspace_perpBisector, ← h]
    exact EuclideanGeometry.le_perpBisector_self_reflection L.toAffineSubspace p
  · rintro rfl; exact reflect_perpBisector_left hpq

/-- Normal-form representation of `PlanarLine.perpBisector hpq`. -/
theorem perpBisector_eq_ofNormal {p q : EuclideanSpace ℝ (Fin 2)} (hpq : p ≠ q) :
    perpBisector hpq =
      ofNormal (q - p) (sub_ne_zero.mpr hpq.symm) ((‖q‖ ^ 2 - ‖p‖ ^ 2) / 2) := by
  ext r
  rw [mem_perpBisector_iff, mem_ofNormal, ← sq_eq_sq₀ dist_nonneg dist_nonneg,
    dist_eq_norm, dist_eq_norm, norm_sq_eq_coord_sq_add, norm_sq_eq_coord_sq_add,
    norm_sq_eq_coord_sq_add, norm_sq_eq_coord_sq_add, inner_eq_coord_mul_add]
  simp only [PiLp.sub_apply]
  constructor <;> intro h <;> linarith

/-- The planar line passing through `p` and perpendicular to `L`. -/
def perpThrough (L : PlanarLine) (p : EuclideanSpace ℝ (Fin 2)) : PlanarLine where
  toAffineSubspace := AffineSubspace.mk' p L.toAffineSubspace.directionᗮ
  nonempty := ⟨p, AffineSubspace.self_mem_mk' p _⟩
  finrank_direction := by
    rw [AffineSubspace.direction_mk']; exact finrank_orthogonal_eq_one L.finrank_direction

@[simp] theorem self_mem_perpThrough (L : PlanarLine) (p : EuclideanSpace ℝ (Fin 2)) :
    p ∈ L.perpThrough p := AffineSubspace.self_mem_mk' p _

@[simp, grind =] theorem direction_perpThrough (L : PlanarLine) (p : EuclideanSpace ℝ (Fin 2)) :
    (L.perpThrough p).toAffineSubspace.direction = L.toAffineSubspace.directionᗮ :=
  AffineSubspace.direction_mk' p _

/-- Normal-form representation of `perpThrough` for `ofNormal u hu c`. -/
theorem perpThrough_ofNormal (u : EuclideanSpace ℝ (Fin 2)) (hu : u ≠ 0) (c : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    (ofNormal u hu c).perpThrough p =
      ofNormal (perpVec u) (perpVec_eq_zero_iff.not.mpr hu) (inner ℝ p (perpVec u)) := by
  apply eq_of_le_toAffineSubspace
  have hp : p ∈ (ofNormal (perpVec u) (perpVec_eq_zero_iff.not.mpr hu)
      (inner ℝ p (perpVec u))).toAffineSubspace := by
    rw [mem_toAffineSubspace, mem_ofNormal]
  have hmem : u ∈ (ℝ ∙ perpVec u)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_perpVec_self]
  have hspan : (ℝ ∙ u) = (ℝ ∙ perpVec u)ᗮ :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
      ((finrank_span_singleton hu).trans
        (finrank_orthogonal_span_singleton (perpVec_eq_zero_iff.not.mpr hu)).symm)
  rw [← AffineSubspace.mk'_eq (self_mem_perpThrough _ p), ← AffineSubspace.mk'_eq hp,
    direction_perpThrough, direction_ofNormal, direction_ofNormal, Submodule.orthogonal_orthogonal,
    hspan]

/-- A line `L ≠ L₁` reflects `L₁` onto itself iff `L` is orthogonal to `L₁`. -/
theorem ne_and_reflect_image_self_iff {L L₁ : PlanarLine} :
    L ≠ L₁ ∧ L.reflect '' (L₁ : Set (EuclideanSpace ℝ (Fin 2))) =
        (L₁ : Set (EuclideanSpace ℝ (Fin 2))) ↔
      L.toAffineSubspace.direction = L₁.toAffineSubspace.directionᗮ := by
  obtain ⟨u, hu, c, hu1, rfl⟩ := exists_unit_normal L
  obtain ⟨u₁, hu₁, c₁, hu₁1, rfl⟩ := exists_unit_normal L₁
  constructor
  · rintro ⟨hne, himg⟩
    rw [reflect_image_eq_iff] at himg
    let v : EuclideanSpace ℝ (Fin 2) := u₁ - (2 * inner ℝ u u₁) • u
    have hv_norm : ‖v‖ = 1 := by
      have hsq : ‖v‖ ^ 2 = 1 := by
        rw [← real_inner_self_eq_norm_sq]
        simp only [v, inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
          conj_trivial, real_inner_comm u₁ u, real_inner_self_eq_norm_sq, hu1, hu₁1]
        ring
      nlinarith [norm_nonneg v]
    have hv0 : v ≠ 0 := by intro h0; rw [h0, norm_zero] at hv_norm; exact zero_ne_one hv_norm
    have hline : ofNormal u₁ hu₁ c₁ = ofNormal v hv0 (c₁ - 2 * c * inner ℝ u u₁) := by
      ext p
      rw [himg, mem_ofNormal, mem_ofNormal, reflect_ofNormal_apply_of_norm_eq_one hu hu1]
      simp only [v, inner_add_left, inner_sub_right, inner_smul_left, inner_smul_right,
        conj_trivial]
      constructor <;> intro h <;> linarith
    obtain ⟨r, hr0, hru, hrc⟩ := ofNormal_eq_ofNormal_iff.mp hline.symm
    have hr_abs : |r| = 1 := by
      have := congrArg norm hru
      rwa [hv_norm, norm_smul, Real.norm_eq_abs, hu₁1, mul_one, eq_comm] at this
    rcases abs_eq (zero_le_one' ℝ) |>.mp hr_abs with rfl | rfl
    · simp only [one_smul, v] at hru
      have h0 : (2 * inner ℝ u u₁) • u = 0 := by
        have := congrArg (u₁ - ·) hru; simpa using this
      have hiu : inner ℝ u u₁ = 0 := by
        rcases smul_eq_zero.mp h0 with h2 | h0'
        · linarith
        · exact False.elim (hu h0')
      rw [direction_ofNormal, direction_ofNormal, Submodule.orthogonal_orthogonal]
      symm
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le, Set.singleton_subset_iff, SetLike.mem_coe,
          Submodule.mem_orthogonal_singleton_iff_inner_right]
        exact hiu
      · rw [finrank_span_singleton hu₁, finrank_orthogonal_span_singleton hu]
    · exfalso
      apply hne
      simp only [neg_smul, one_smul, v] at hru hrc
      set s : ℝ := inner ℝ u u₁
      have h2u : (2 * s) • u = (2 : ℝ) • u₁ := by
        ext i; have hi := congrArg (fun x ↦ x i) hru
        simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul] at hi ⊢
        linarith
      have hsu : s • u = u₁ := by
        ext i; have hi := congrArg (fun x ↦ x i) h2u
        simp only [PiLp.smul_apply, smul_eq_mul] at hi ⊢; linarith
      have hs0 : s ≠ 0 := by intro h0; rw [h0, zero_smul] at hsu; exact hu₁ hsu.symm
      have hc_eq : s * c = c₁ := by linarith
      rw [ofNormal_eq_ofNormal_iff]
      refine ⟨s⁻¹, inv_ne_zero hs0, ?_, ?_⟩
      · rw [← hsu, inv_smul_smul₀ hs0]
      · field_simp [hs0]; linarith [hc_eq]
  · intro hdir
    rw [direction_ofNormal, direction_ofNormal, Submodule.orthogonal_orthogonal] at hdir
    have hu₁_mem : u₁ ∈ (ℝ ∙ u)ᗮ := hdir ▸ Submodule.mem_span_singleton_self u₁
    have hiu : inner ℝ u u₁ = 0 := by
      rwa [Submodule.mem_orthogonal_singleton_iff_inner_right] at hu₁_mem
    refine ⟨?_, ?_⟩
    · intro heq
      have h1 : (ℝ ∙ u)ᗮ = (ℝ ∙ u₁)ᗮ := by
        simpa using congrArg (fun M : PlanarLine ↦ M.toAffineSubspace.direction) heq
      have hu₁_orth : u₁ ∈ (ℝ ∙ u₁)ᗮ := h1 ▸ hu₁_mem
      rw [Submodule.mem_orthogonal_singleton_iff_inner_right, inner_self_eq_zero] at hu₁_orth
      exact hu₁ hu₁_orth
    · rw [reflect_image_eq_iff]
      intro p
      rw [mem_ofNormal, mem_ofNormal, reflect_ofNormal_apply_of_norm_eq_one hu hu1,
        inner_add_left, inner_smul_left, conj_trivial, hiu, mul_zero, add_zero]

/-- Characterization of O4: for `p ∈ L`, `L ≠ L₁` and `L.reflect '' L₁ = L₁` iff
`L = L₁.perpThrough p`. -/
theorem eq_perpThrough_iff_of_mem {L L₁ : PlanarLine} {p : EuclideanSpace ℝ (Fin 2)}
    (hp : p ∈ L) :
    L ≠ L₁ ∧ L.reflect '' (L₁ : Set (EuclideanSpace ℝ (Fin 2))) =
        (L₁ : Set (EuclideanSpace ℝ (Fin 2))) ↔
      L = L₁.perpThrough p := by
  rw [ne_and_reflect_image_self_iff]
  constructor
  · intro hdir
    apply eq_of_le_toAffineSubspace
    rw [← AffineSubspace.mk'_eq hp, ← AffineSubspace.mk'_eq (self_mem_perpThrough L₁ p),
      direction_perpThrough, hdir]
  · rintro rfl
    exact direction_perpThrough L₁ p

end PlanarLine

/-- The horizontal line `{p ∈ ℝ² | p 1 = y}`. -/
def horizLine (y : ℝ) : PlanarLine :=
  PlanarLine.ofNormal (planarPt 0 1) (planarPt_ne_zero_of_snd_one 0) y

theorem horizLine_eq_ofNormal (y : ℝ) :
    horizLine y = PlanarLine.ofNormal (planarPt 0 1) (planarPt_ne_zero_of_snd_one 0) y := by rfl

@[simp, grind =]
theorem mem_horizLine {y : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ horizLine y ↔ p 1 = y := by
  rw [horizLine_eq_ofNormal, PlanarLine.mem_ofNormal, inner_eq_coord_mul_add]; simp

@[simp, grind =] theorem horizLine_inj {y₁ y₂ : ℝ} : horizLine y₁ = horizLine y₂ ↔ y₁ = y₂ :=
  ⟨fun h ↦ mem_horizLine.mp (h ▸ mem_horizLine.mpr (planarPt_apply_one 0 y₁)), fun h ↦ h ▸ rfl⟩

@[simp, grind =] theorem horizLine_reflect_planarPt (y x₀ y₀ : ℝ) :
    (horizLine y).reflect (planarPt x₀ y₀) = planarPt x₀ (2 * y - y₀) := by
  have hn : ‖planarPt 0 1‖ = 1 := by simp [norm_planarPt]
  rw [horizLine_eq_ofNormal,
    PlanarLine.reflect_ofNormal_apply_of_norm_eq_one _ hn, inner_planarPt]
  ext i; fin_cases i <;> [simp; (simp; ring)]

/-- The vertical line `{p ∈ ℝ² | p 0 = x}`. -/
def vertLine (x : ℝ) : PlanarLine :=
  PlanarLine.ofNormal (planarPt 1 0) (planarPt_one_ne_zero 0) x

theorem vertLine_eq_ofNormal (x : ℝ) :
    vertLine x = PlanarLine.ofNormal (planarPt 1 0) (planarPt_one_ne_zero 0) x := by rfl

@[simp, grind =] theorem mem_vertLine {x : ℝ} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ vertLine x ↔ p 0 = x := by
  rw [vertLine_eq_ofNormal, PlanarLine.mem_ofNormal, inner_eq_coord_mul_add]; simp

@[simp, grind =] theorem vertLine_inj {x₁ x₂ : ℝ} : vertLine x₁ = vertLine x₂ ↔ x₁ = x₂ :=
  ⟨fun h ↦ mem_vertLine.mp (h ▸ mem_vertLine.mpr (planarPt_apply_zero x₁ 0)), fun h ↦ h ▸ rfl⟩

theorem horizLine_ne_vertLine (y x : ℝ) : horizLine y ≠ vertLine x := fun h ↦ by
  have h1 : planarPt (x + 1) y ∈ horizLine y := by simp
  rw [h, mem_vertLine, planarPt_apply_zero] at h1; linarith

@[simp, grind =] theorem vertLine_reflect_planarPt (x x₀ y₀ : ℝ) :
    (vertLine x).reflect (planarPt x₀ y₀) = planarPt (2 * x - x₀) y₀ := by
  have hn : ‖planarPt 1 0‖ = 1 := by simp [norm_planarPt]
  rw [vertLine_eq_ofNormal,
    PlanarLine.reflect_ofNormal_apply_of_norm_eq_one _ hn, inner_planarPt]
  ext i; fin_cases i <;> [(simp; ring); simp]

theorem vertLine_reflect_image_horizLine (x y : ℝ) :
    (vertLine x).reflect '' (horizLine y : Set (EuclideanSpace ℝ (Fin 2))) =
      (horizLine y : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [PlanarLine.reflect_image_eq_iff]; intro p
  conv_rhs => rw [← planarPt_eta p]
  rw [vertLine_reflect_planarPt, mem_horizLine, mem_horizLine, planarPt_apply_one]

theorem horizLine_reflect_image_vertLine (y x : ℝ) :
    (horizLine y).reflect '' (vertLine x : Set (EuclideanSpace ℝ (Fin 2))) =
      (vertLine x : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [PlanarLine.reflect_image_eq_iff]; intro p
  conv_rhs => rw [← planarPt_eta p]
  rw [horizLine_reflect_planarPt, mem_vertLine, mem_vertLine, planarPt_apply_zero]

/-- Every planar line is either horizontal (`horizLine c`) or has normal `planarPt 1 t`. -/
theorem PlanarLine.exists_eq_horizLine_or_ofNormal_one (L : PlanarLine) :
    (∃ c : ℝ, L = horizLine c) ∨
      ∃ t c : ℝ, L = PlanarLine.ofNormal (planarPt 1 t) (planarPt_one_ne_zero t) c := by
  obtain ⟨u, hu, d, -, rfl⟩ := PlanarLine.exists_unit_normal L
  by_cases hu0 : u 0 = 0
  · left
    have hu1 : u 1 ≠ 0 := fun h1 ↦ hu (planar_ext_iff.mpr ⟨by simpa using hu0, by simpa using h1⟩)
    refine ⟨d / u 1, ?_⟩
    rw [horizLine_eq_ofNormal, PlanarLine.ofNormal_eq_ofNormal_iff]
    refine ⟨u 1, hu1, ?_, by field_simp [hu1]⟩
    ext i; fin_cases i <;> simp [hu0]
  · right
    refine ⟨u 1 / u 0, d / u 0, ?_⟩
    rw [PlanarLine.ofNormal_eq_ofNormal_iff]
    refine ⟨u 0, hu0, ?_, by field_simp [hu0]⟩
    ext i; fin_cases i <;> simp [mul_div_cancel₀ _ hu0]

/-- Two planar lines intersect in a unique point iff their directions are distinct. -/
theorem PlanarLine.existsUnique_mem_and_mem_iff_direction_ne {L₁ L₂ : PlanarLine} :
    (∃! p, p ∈ L₁ ∧ p ∈ L₂) ↔ L₁.toAffineSubspace.direction ≠ L₂.toAffineSubspace.direction := by
  constructor
  · rintro ⟨p, ⟨hp₁, hp₂⟩, huniq⟩ hdir
    have hne_bot : L₁.toAffineSubspace.direction ≠ ⊥ := by
      intro hbot
      have hfin := L₁.finrank_direction
      rw [hbot, finrank_bot] at hfin
      exact zero_ne_one hfin
    obtain ⟨v, hv_mem, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne_bot
    have hq₁ : v +ᵥ p ∈ L₁.toAffineSubspace := AffineSubspace.vadd_mem_of_mem_direction hv_mem hp₁
    have hq₂ : v +ᵥ p ∈ L₂.toAffineSubspace :=
      AffineSubspace.vadd_mem_of_mem_direction (hdir ▸ hv_mem) hp₂
    have hvp : v +ᵥ p = p := huniq (v +ᵥ p) ⟨hq₁, hq₂⟩
    exact hv0 (by simpa using hvp)
  · intro hne
    have hinf_bot : L₁.toAffineSubspace.direction ⊓ L₂.toAffineSubspace.direction = ⊥ := by
      have hle1 : Module.finrank ℝ
          (L₁.toAffineSubspace.direction ⊓ L₂.toAffineSubspace.direction : Submodule ℝ _) ≤ 1 :=
        L₁.finrank_direction ▸ Submodule.finrank_mono inf_le_left
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · exact Submodule.finrank_eq_zero.mp h0
      · exfalso
        have heq₁ := Submodule.eq_of_le_of_finrank_eq inf_le_left
          (h1.trans L₁.finrank_direction.symm)
        have heq₂ := Submodule.eq_of_le_of_finrank_eq inf_le_right
          (h1.trans L₂.finrank_direction.symm)
        exact hne (heq₁.symm.trans heq₂)
    have hsup_top : L₁.toAffineSubspace.direction ⊔ L₂.toAffineSubspace.direction = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      have hmod := Submodule.finrank_sup_add_finrank_inf_eq
        L₁.toAffineSubspace.direction L₂.toAffineSubspace.direction
      rw [hinf_bot, finrank_bot, add_zero, L₁.finrank_direction, L₂.finrank_direction] at hmod
      rw [hmod, finrank_euclideanSpace_two]
    have hcompl : IsCompl L₁.toAffineSubspace.direction L₂.toAffineSubspace.direction :=
      ⟨disjoint_iff.mpr hinf_bot, codisjoint_iff.mpr hsup_top⟩
    obtain ⟨p, hp⟩ := AffineSubspace.inter_eq_singleton_of_nonempty_of_isCompl
      L₁.nonempty L₂.nonempty hcompl
    rw [Set.eq_singleton_iff_unique_mem] at hp
    exact ⟨p, hp.1, fun q hq ↦ hp.2 q hq⟩

/-- Directions of two normal-form lines are distinct iff `planarDet u₁ u₂ ≠ 0`. -/
theorem PlanarLine.direction_ofNormal_ne_iff {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    {hu₁ : u₁ ≠ 0} {hu₂ : u₂ ≠ 0} {c₁ c₂ : ℝ} :
    (PlanarLine.ofNormal u₁ hu₁ c₁).toAffineSubspace.direction ≠
        (PlanarLine.ofNormal u₂ hu₂ c₂).toAffineSubspace.direction ↔
      planarDet u₁ u₂ ≠ 0 := by
  rw [PlanarLine.direction_ofNormal, PlanarLine.direction_ofNormal, ne_eq, ne_eq]
  refine not_congr ?_
  rw [planarDet_eq_zero_iff_exists_smul hu₂]
  constructor
  · intro hdir
    have hspan : (ℝ ∙ u₁) = (ℝ ∙ u₂) := by
      have h1 := congrArg Submodule.orthogonal hdir
      simpa only [Submodule.orthogonal_orthogonal] using h1
    have hu₁_mem : u₁ ∈ (ℝ ∙ u₂) := hspan ▸ Submodule.mem_span_singleton_self u₁
    rw [Submodule.mem_span_singleton] at hu₁_mem
    obtain ⟨r, hr⟩ := hu₁_mem
    exact ⟨r, hr.symm⟩
  · rintro ⟨r, rfl⟩
    have hr0 : r ≠ 0 := fun h0 ↦ hu₁ (by rw [h0, zero_smul])
    congr 1
    exact Submodule.span_singleton_smul_eq hr0.isUnit u₂

/-- Two normal-form lines intersect in a unique point iff `planarDet u₁ u₂ ≠ 0`. -/
theorem PlanarLine.existsUnique_mem_ofNormal_iff {u₁ u₂ : EuclideanSpace ℝ (Fin 2)}
    {hu₁ : u₁ ≠ 0} {hu₂ : u₂ ≠ 0} {c₁ c₂ : ℝ} :
    (∃! p, p ∈ PlanarLine.ofNormal u₁ hu₁ c₁ ∧ p ∈ PlanarLine.ofNormal u₂ hu₂ c₂) ↔
      planarDet u₁ u₂ ≠ 0 :=
  PlanarLine.existsUnique_mem_and_mem_iff_direction_ne.trans PlanarLine.direction_ofNormal_ne_iff

/-- Cramér's rule for the unique intersection point of two non-parallel normal-form lines. -/
theorem PlanarLine.mem_ofNormal_and_mem_ofNormal_iff_of_planarDet_ne_zero
    {u₁ u₂ : EuclideanSpace ℝ (Fin 2)} {hu₁ : u₁ ≠ 0} {hu₂ : u₂ ≠ 0} {c₁ c₂ : ℝ}
    (hdet : planarDet u₁ u₂ ≠ 0) {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ PlanarLine.ofNormal u₁ hu₁ c₁ ∧ p ∈ PlanarLine.ofNormal u₂ hu₂ c₂ ↔
      p = planarPt ((c₁ * u₂ 1 - c₂ * u₁ 1) / planarDet u₁ u₂)
        ((u₁ 0 * c₂ - u₂ 0 * c₁) / planarDet u₁ u₂) := by
  rw [PlanarLine.mem_ofNormal, PlanarLine.mem_ofNormal, inner_eq_coord_mul_add,
    inner_eq_coord_mul_add]
  constructor
  · rintro ⟨h₁, h₂⟩
    rw [← planarPt_eta p, planarPt_ext_iff]
    have hx : p 0 * planarDet u₁ u₂ = c₁ * u₂ 1 - c₂ * u₁ 1 := by
      rw [planarDet_def]; linarith [congrArg (· * u₂ 1) h₁, congrArg (· * u₁ 1) h₂]
    have hy : p 1 * planarDet u₁ u₂ = u₁ 0 * c₂ - u₂ 0 * c₁ := by
      rw [planarDet_def]; linarith [congrArg (u₁ 0 * ·) h₂, congrArg (u₂ 0 * ·) h₁]
    exact ⟨eq_div_of_mul_eq hdet hx, eq_div_of_mul_eq hdet hy⟩
  · rintro rfl
    simp only [planarPt_apply_zero, planarPt_apply_one]
    constructor
    · apply mul_right_cancel₀ hdet
      calc
        ((c₁ * u₂ 1 - c₂ * u₁ 1) / planarDet u₁ u₂ * u₁ 0 +
            (u₁ 0 * c₂ - u₂ 0 * c₁) / planarDet u₁ u₂ * u₁ 1) * planarDet u₁ u₂
          = (c₁ * u₂ 1 - c₂ * u₁ 1) * u₁ 0 + (u₁ 0 * c₂ - u₂ 0 * c₁) * u₁ 1 := by
            field_simp [hdet]
        _ = c₁ * planarDet u₁ u₂ := by rw [planarDet_def]; ring
    · apply mul_right_cancel₀ hdet
      calc
        ((c₁ * u₂ 1 - c₂ * u₁ 1) / planarDet u₁ u₂ * u₂ 0 +
            (u₁ 0 * c₂ - u₂ 0 * c₁) / planarDet u₁ u₂ * u₂ 1) * planarDet u₁ u₂
          = (c₁ * u₂ 1 - c₂ * u₁ 1) * u₂ 0 + (u₁ 0 * c₂ - u₂ 0 * c₁) * u₂ 1 := by
            field_simp [hdet]
        _ = c₂ * planarDet u₁ u₂ := by rw [planarDet_def]; ring

/-! ### 4. Planar circles -/

/-- A circle of positive radius in the Euclidean plane `ℝ²`. -/
structure PlanarCircle where
  /-- The center of the circle in `ℝ²`. -/
  center : EuclideanSpace ℝ (Fin 2)
  /-- The positive radius of the circle. -/
  radius : ℝ
  /-- Strict positivity of the radius. -/
  radius_pos : 0 < radius

namespace PlanarCircle

/-- Two planar circles with equal centers and radii are equal. -/
theorem eq_of_center_eq_of_radius_eq {C₁ C₂ : PlanarCircle}
    (hc : C₁.center = C₂.center) (hr : C₁.radius = C₂.radius) : C₁ = C₂ := by
  cases C₁; cases C₂; cases hc; cases hr; rfl

/-- Set-like membership of points on a planar circle. -/
instance instSetLike : SetLike PlanarCircle (EuclideanSpace ℝ (Fin 2)) where
  coe C := {p | dist p C.center = C.radius}
  coe_injective C₁ C₂ h := by
    have hmem : ∀ p, dist p C₁.center = C₁.radius ↔ dist p C₂.center = C₂.radius :=
      fun p ↦ Set.ext_iff.mp h p
    have hr₁ : 0 < C₁.radius := C₁.radius_pos
    set x₁ := C₁.center 0; set y₁ := C₁.center 1
    set x₂ := C₂.center 0; set y₂ := C₂.center 1
    have hc₁ : C₁.center = planarPt x₁ y₁ := (planarPt_eta C₁.center).symm
    have hc₂ : C₂.center = planarPt x₂ y₂ := (planarPt_eta C₂.center).symm
    have hxp : dist (planarPt (x₁ + C₁.radius) y₁) C₂.center ^ 2 = C₂.radius ^ 2 := by
      rw [(hmem _).mp (by rw [hc₁, dist_planarPt]; simp [Real.sqrt_sq hr₁.le])]
    have hxm : dist (planarPt (x₁ - C₁.radius) y₁) C₂.center ^ 2 = C₂.radius ^ 2 := by
      rw [(hmem _).mp (by rw [hc₁, dist_planarPt]; simp [Real.sqrt_sq hr₁.le])]
    have hyp : dist (planarPt x₁ (y₁ + C₁.radius)) C₂.center ^ 2 = C₂.radius ^ 2 := by
      rw [(hmem _).mp (by rw [hc₁, dist_planarPt]; simp [Real.sqrt_sq hr₁.le])]
    have hym : dist (planarPt x₁ (y₁ - C₁.radius)) C₂.center ^ 2 = C₂.radius ^ 2 := by
      rw [(hmem _).mp (by rw [hc₁, dist_planarPt]; simp [Real.sqrt_sq hr₁.le])]
    rw [hc₂, dist_sq_planarPt] at hxp hxm hyp hym
    have hx_eq : x₁ = x₂ := by nlinarith
    have hy_eq : y₁ = y₂ := by nlinarith
    have hcenter : C₁.center = C₂.center := by rw [hc₁, hc₂, hx_eq, hy_eq]
    have hrad : C₁.radius = C₂.radius := by
      have hp : dist (planarPt (x₁ + C₁.radius) y₁) C₁.center = C₁.radius := by
        rw [hc₁, dist_planarPt]; simp [Real.sqrt_sq hr₁.le]
      have hp₂ := (hmem _).mp hp
      rwa [← hcenter, hp] at hp₂
    exact eq_of_center_eq_of_radius_eq hcenter hrad

@[ext] theorem ext {C₁ C₂ : PlanarCircle} (h : ∀ p, p ∈ C₁ ↔ p ∈ C₂) : C₁ = C₂ := SetLike.ext h

@[simp, grind =] theorem mem_iff {C : PlanarCircle} {p : EuclideanSpace ℝ (Fin 2)} :
    p ∈ C ↔ dist p C.center = C.radius := Iff.rfl

/-- The planar circle centered at `c` passing through a point `p ≠ c`. -/
@[expose] def through {c p : EuclideanSpace ℝ (Fin 2)} (hcp : p ≠ c) : PlanarCircle where
  center := c
  radius := dist p c
  radius_pos := dist_pos.mpr hcp

@[simp, grind =] theorem center_through {c p : EuclideanSpace ℝ (Fin 2)} (hcp : p ≠ c) :
    (through hcp).center = c := rfl

@[simp, grind =] theorem radius_through {c p : EuclideanSpace ℝ (Fin 2)} (hcp : p ≠ c) :
    (through hcp).radius = dist p c := rfl

@[grind =] theorem mem_through_iff {c p r : EuclideanSpace ℝ (Fin 2)} (hcp : p ≠ c) :
    r ∈ through hcp ↔ dist r c = dist p c := Iff.rfl

theorem self_mem_through {c p : EuclideanSpace ℝ (Fin 2)} (hcp : p ≠ c) : p ∈ through hcp := rfl

end PlanarCircle

/-! ### 5. Classical straightedge-and-compass constructibility -/

/-- Inductive predicate characterizing points in `EuclideanSpace ℝ (Fin 2)` constructible by
classical straightedge and compass starting from `O = (0, 0)` and `U = (1, 0)`. -/
inductive IsCompassPoint : EuclideanSpace ℝ (Fin 2) → Prop where
  /-- The origin `(0, 0)` is compass-constructible. -/
  | origin : IsCompassPoint (planarPt 0 0)
  /-- The unit horizontal point `(1, 0)` is compass-constructible. -/
  | unitX : IsCompassPoint (planarPt 1 0)
  /-- Unique intersection of two lines through pairs of distinct compass-constructible points. -/
  | line_inter {p₁ p₂ q₁ q₂ r : EuclideanSpace ℝ (Fin 2)} :
      IsCompassPoint p₁ → IsCompassPoint p₂ → IsCompassPoint q₁ → IsCompassPoint q₂ →
      (hp : p₁ ≠ p₂) → (hq : q₁ ≠ q₂) →
      (∃! s, s ∈ PlanarLine.through hp ∧ s ∈ PlanarLine.through hq) →
      r ∈ PlanarLine.through hp → r ∈ PlanarLine.through hq → IsCompassPoint r
  /-- Intersection of a line through distinct compass points with a circle centered at a compass
  point through another compass point. -/
  | line_circle_inter {p₁ p₂ c q r : EuclideanSpace ℝ (Fin 2)} :
      IsCompassPoint p₁ → IsCompassPoint p₂ → IsCompassPoint c → IsCompassPoint q →
      (hp : p₁ ≠ p₂) → (hc : q ≠ c) →
      r ∈ PlanarLine.through hp → r ∈ PlanarCircle.through hc → IsCompassPoint r
  /-- Intersection of two distinct circles centered at compass points through compass points. -/
  | circle_inter {c₁ q₁ c₂ q₂ r : EuclideanSpace ℝ (Fin 2)} :
      IsCompassPoint c₁ → IsCompassPoint q₁ → IsCompassPoint c₂ → IsCompassPoint q₂ →
      (h₁ : q₁ ≠ c₁) → (h₂ : q₂ ≠ c₂) →
      PlanarCircle.through h₁ ≠ PlanarCircle.through h₂ →
      r ∈ PlanarCircle.through h₁ → r ∈ PlanarCircle.through h₂ → IsCompassPoint r

/-! ### 6. Huzita–Justin–Hatori straight-line origami constructibility (O1–O7) -/

mutual

/-- Mutual inductive predicate characterizing points in `EuclideanSpace ℝ (Fin 2)` constructible
from `(0, 0)` and `(1, 0)` by unique crease intersections and Huzita–Justin–Hatori folds O1–O7. -/
inductive IsOrigamiPoint : EuclideanSpace ℝ (Fin 2) → Prop where
  /-- The origin `(0, 0)` is origami-constructible. -/
  | origin : IsOrigamiPoint (planarPt 0 0)
  /-- The unit horizontal point `(1, 0)` is origami-constructible. -/
  | unitX : IsOrigamiPoint (planarPt 1 0)
  /-- Unique intersection point of two origami-constructible lines. -/
  | inter {L₁ L₂ : PlanarLine} {p : EuclideanSpace ℝ (Fin 2)} :
      PlanarLine.IsOrigamiLine L₁ → PlanarLine.IsOrigamiLine L₂ →
      (∃! q, q ∈ L₁ ∧ q ∈ L₂) → p ∈ L₁ → p ∈ L₂ → IsOrigamiPoint p

/-- Mutual inductive predicate characterizing planar lines constructible as creases from `(0, 0)`
and `(1, 0)` under the seven Huzita–Justin–Hatori origami operations O1–O7. -/
inductive PlanarLine.IsOrigamiLine : PlanarLine → Prop where
  /-- (O1) Crease passing through two distinct origami points. -/
  | o1 {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} :
      IsOrigamiPoint p₁ → IsOrigamiPoint p₂ → (h : p₁ ≠ p₂) →
      PlanarLine.IsOrigamiLine (PlanarLine.through h)
  /-- (O2) Crease folding an origami point `p₁` onto a distinct origami point `p₂`. -/
  | o2 {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {L : PlanarLine} :
      IsOrigamiPoint p₁ → IsOrigamiPoint p₂ → p₁ ≠ p₂ → L.reflect p₁ = p₂ →
      PlanarLine.IsOrigamiLine L
  /-- (O3) Crease folding an origami line `L₁` onto a distinct origami line `L₂`. -/
  | o3 {L₁ L₂ L : PlanarLine} :
      PlanarLine.IsOrigamiLine L₁ → PlanarLine.IsOrigamiLine L₂ → L₁ ≠ L₂ →
      L.reflect '' (L₁ : Set (EuclideanSpace ℝ (Fin 2))) =
        (L₂ : Set (EuclideanSpace ℝ (Fin 2))) →
      PlanarLine.IsOrigamiLine L
  /-- (O4) Crease through an origami point `p₁` folding `L₁` onto itself (`L ≠ L₁`). -/
  | o4 {p₁ : EuclideanSpace ℝ (Fin 2)} {L₁ L : PlanarLine} :
      IsOrigamiPoint p₁ → PlanarLine.IsOrigamiLine L₁ → p₁ ∈ L → L ≠ L₁ →
      L.reflect '' (L₁ : Set (EuclideanSpace ℝ (Fin 2))) =
        (L₁ : Set (EuclideanSpace ℝ (Fin 2))) →
      PlanarLine.IsOrigamiLine L
  /-- (O5) Crease through `p₂` folding a distinct origami point `p₁` onto `L₁`. -/
  | o5 {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {L₁ L : PlanarLine} :
      IsOrigamiPoint p₁ → IsOrigamiPoint p₂ → PlanarLine.IsOrigamiLine L₁ →
      p₁ ≠ p₂ → p₂ ∈ L → L.reflect p₁ ∈ L₁ → PlanarLine.IsOrigamiLine L
  /-- (O6, Beloch fold) Crease simultaneously folding `p₁ ∉ L₁` onto `L₁` and `p₂ ∉ L₂` onto `L₂`
  with `p₁ ≠ p₂ ∨ L₁ ≠ L₂`. -/
  | o6 {p₁ p₂ : EuclideanSpace ℝ (Fin 2)} {L₁ L₂ L : PlanarLine} :
      IsOrigamiPoint p₁ → IsOrigamiPoint p₂ →
      PlanarLine.IsOrigamiLine L₁ → PlanarLine.IsOrigamiLine L₂ →
      p₁ ∉ L₁ → p₂ ∉ L₂ → (p₁ ≠ p₂ ∨ L₁ ≠ L₂) →
      L.reflect p₁ ∈ L₁ → L.reflect p₂ ∈ L₂ → PlanarLine.IsOrigamiLine L
  /-- (O7, Hatori fold) Crease folding `p₁ ∉ L₁` onto `L₁` while reflecting a non-parallel line
  `L₂` onto itself (`L ≠ L₂`). -/
  | o7 {p₁ : EuclideanSpace ℝ (Fin 2)} {L₁ L₂ L : PlanarLine} :
      IsOrigamiPoint p₁ → PlanarLine.IsOrigamiLine L₁ → PlanarLine.IsOrigamiLine L₂ →
      p₁ ∉ L₁ → L₁.toAffineSubspace.direction ≠ L₂.toAffineSubspace.direction →
      L.reflect p₁ ∈ L₁ → L ≠ L₂ →
      L.reflect '' (L₂ : Set (EuclideanSpace ℝ (Fin 2))) =
        (L₂ : Set (EuclideanSpace ℝ (Fin 2))) →
      PlanarLine.IsOrigamiLine L

end
end
end PaperLib.EuclideanGeometry

namespace PaperLib.Real

open PaperLib.EuclideanGeometry

/-- A real number `x` is straightedge-and-compass constructible if `(x, 0)` is a
compass-constructible planar point. -/
def IsCompassConstructible (x : ℝ) : Prop :=
  IsCompassPoint (planarPt x 0)

/-- Definitional unfolding of `PaperLib.Real.IsCompassConstructible`. -/
theorem isCompassConstructible_def (x : ℝ) :
    IsCompassConstructible x ↔ IsCompassPoint (planarPt x 0) := Iff.rfl

/-- A real number `x` is origami-constructible (under Huzita–Justin–Hatori axioms O1–O7) if
`(x, 0)` is an origami-constructible planar point. -/
def IsOrigamiConstructible (x : ℝ) : Prop :=
  IsOrigamiPoint (planarPt x 0)

/-- Definitional unfolding of `PaperLib.Real.IsOrigamiConstructible`. -/
theorem isOrigamiConstructible_def (x : ℝ) :
    IsOrigamiConstructible x ↔ IsOrigamiPoint (planarPt x 0) := Iff.rfl

end PaperLib.Real
