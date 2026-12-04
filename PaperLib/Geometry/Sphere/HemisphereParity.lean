module

public import PaperLib.Geometry.Sphere.HemisphereGraph
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.LinearAlgebra.Matrix.Symmetric
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Horizontal Reflection and Even/Odd Parity on the Upper Hemisphere

This module develops the geometry of the closed upper unit hemisphere
`𝕊²₊ = {ω ∈ ℝ³ | ‖ω‖ = 1, ω₂ ≥ 0}`, its equatorial boundary `∂𝕊²₊`, the horizontal reflection
`r(ω₀, ω₁, ω₂) = (-ω₀, -ω₁, ω₂)` (and its general-dimension analogue `(u, z) ↦ (-u, z)` on
`WithLp 2 (E × ℝ)`), and the induced even/odd parity decomposition for functions on `𝕊²₊`.

## Main declarations

- `Hemisphere.prodReflection`, `Hemisphere.prodReflection_def`, `Hemisphere.prodReflection_fst`,
  `Hemisphere.prodReflection_snd`, `Hemisphere.prodReflection_involutive`,
  `Hemisphere.norm_prodReflection`, `Hemisphere.isometry_prodReflection`,
  `Hemisphere.prodReflection_mem_sphere_iff`, `Hemisphere.prodReflection_mem_sphere`,
  `Hemisphere.sphereProdReflection`, `Hemisphere.sphereProdReflection_def`,
  `Hemisphere.coe_sphereProdReflection`, `Hemisphere.sphereProdReflection_involutive`,
  `Hemisphere.sphereProdReflection_mem_prodCoordHemisphere_iff`,
  `Hemisphere.sphereProdReflection_mem_prodCoordHemisphere`: general-dimension horizontal
  reflection `(u, z) ↦ (-u, z)` on `WithLp 2 (E × ℝ)` and its restriction to the unit sphere and
  signed coordinate hemispheres.
- `Hemisphere.upperHemisphere`, `Hemisphere.hemisphereBoundary`,
  `Hemisphere.upperHemisphereSet`, `Hemisphere.openUpperHemisphereSet`,
  `Hemisphere.hemisphereBoundarySet`, `Hemisphere.hemisphereInnerConormal`,
  `Hemisphere.hemisphereBoundaryTangent` (with `_def` and `@[simp]` membership/evaluation API),
  `Hemisphere.isCompact_upperHemisphereSet`, `Hemisphere.isCompact_hemisphereBoundarySet`,
  `Hemisphere.hemisphereBoundarySet_subset_upperHemisphereSet`,
  `Hemisphere.hemisphereBoundary_subset_upperHemisphere`,
  `Hemisphere.inner_hemisphereBoundaryTangent_self_eq_zero`,
  `Hemisphere.norm_hemisphereBoundaryTangent_of_mem`,
  `Hemisphere.inner_hemisphereInnerConormal_tangent_eq_zero`,
  `Hemisphere.norm_hemisphereInnerConormal`: the upper hemisphere `𝕊²₊ ⊂ ℝ³`, its equatorial
  boundary, inward conormal, and unit tangent vector field.
- `Hemisphere.reflectionMatrix`, `Hemisphere.reflection`, `Hemisphere.reflectionLI`,
  `Hemisphere.sphereReflection`, `Hemisphere.reflectionMatrix_isSymm`,
  `Hemisphere.reflectionMatrix_mul_self`, `Hemisphere.reflectionMatrix_mem_orthogonalGroup`,
  `Hemisphere.reflection_involutive`, `Hemisphere.norm_reflection`,
  `Hemisphere.isometry_reflection`, `Hemisphere.reflection_mem_upperHemisphereSet_iff`,
  `Hemisphere.reflection_mem_hemisphereBoundarySet_iff`, `Hemisphere.sphereReflection_involutive`,
  `Hemisphere.sphereReflection_mem_upperHemisphere_iff`: horizontal reflection on `ℝ³` as a
  symmetric orthogonal involution and linear isometry equivalence preserving `𝕊²₊` and `∂𝕊²₊`.
- `Hemisphere.IsEven`, `Hemisphere.IsOdd`, `Hemisphere.evenPart`, `Hemisphere.oddPart`,
  `Hemisphere.isEven_evenPart`, `Hemisphere.isOdd_oddPart`,
  `Hemisphere.eq_evenPart_add_oddPart`, `Hemisphere.unique_even_odd_decomp`,
  `Hemisphere.isEven_and_isOdd_iff_eq_zero`, `Hemisphere.evenPart_add`, `Hemisphere.oddPart_add`,
  `Hemisphere.evenPart_smul`, `Hemisphere.oddPart_smul`, `Hemisphere.evenPart_zero`,
  `Hemisphere.oddPart_zero`, `Hemisphere.evenPart_of_isEven`, `Hemisphere.oddPart_of_isEven`,
  `Hemisphere.evenPart_of_isOdd`, `Hemisphere.oddPart_of_isOdd`,
  `Hemisphere.evenPart_evenPart`, `Hemisphere.oddPart_oddPart`, `Hemisphere.isEven_const`,
  `Hemisphere.isEven_coord_two`, `Hemisphere.isOdd_coord_zero`, `Hemisphere.isOdd_coord_one`,
  `Hemisphere.IsEven.mul`, `Hemisphere.IsOdd.mul`, `Hemisphere.IsEven.mul_odd`,
  `Hemisphere.IsOdd.mul_even`, `Hemisphere.integral_eq_zero_of_isOdd`: even/odd parity
  decomposition, algebraic closure, and integral vanishing for odd functions under
  reflection-invariant measures.
- `Hemisphere.northPole_mem_upperHemisphereSet`,
  `Hemisphere.equatorPoint_mem_hemisphereBoundarySet`, `Hemisphere.not_isEven_coord_zero`,
  `Hemisphere.not_isOdd_const_one`, `Hemisphere.exists_neither_isEven_nor_isOdd`: non-vacuity and
  negative parity witnesses.
-/

public section

noncomputable section

open Metric Set Topology MeasureTheory
open scoped RealInnerProductSpace

namespace Hemisphere

section ProdReflection

variable {E : Type*} [SeminormedAddCommGroup E]

/-- The horizontal reflection `(u, z) ↦ (-u, z)` on `WithLp 2 (E × ℝ)`. -/
def prodReflection (x : WithLp 2 (E × ℝ)) : WithLp 2 (E × ℝ) :=
  WithLp.toLp 2 (-x.fst, x.snd)

/-- Explicit formula for `Hemisphere.prodReflection`. -/
theorem prodReflection_def :
    (prodReflection (E := E)) = fun x ↦ WithLp.toLp 2 (-x.fst, x.snd) := by
  rfl

/-- Evaluation formula for `Hemisphere.prodReflection`. -/
theorem prodReflection_apply (x : WithLp 2 (E × ℝ)) :
    prodReflection x = WithLp.toLp 2 (-x.fst, x.snd) := by
  rfl

/-- First coordinate of `Hemisphere.prodReflection`. -/
@[simp, grind =]
theorem prodReflection_fst (x : WithLp 2 (E × ℝ)) :
    (prodReflection x).fst = -x.fst := by
  rfl

/-- Second coordinate of `Hemisphere.prodReflection`. -/
@[simp, grind =]
theorem prodReflection_snd (x : WithLp 2 (E × ℝ)) :
    (prodReflection x).snd = x.snd := by
  rfl

/-- `Hemisphere.prodReflection` is an involution. -/
theorem prodReflection_involutive : Function.Involutive (prodReflection (E := E)) := by
  intro x
  apply WithLp.ofLp_injective 2
  ext <;> simp

/-- Applying `Hemisphere.prodReflection` twice returns the original point. -/
@[simp]
theorem prodReflection_prodReflection (x : WithLp 2 (E × ℝ)) :
    prodReflection (prodReflection x) = x :=
  prodReflection_involutive x

/-- `Hemisphere.prodReflection` preserves the `ℓ²` norm on `WithLp 2 (E × ℝ)`. -/
@[simp]
theorem norm_prodReflection (x : WithLp 2 (E × ℝ)) : ‖prodReflection x‖ = ‖x‖ := by
  rw [WithLp.prod_norm_eq_of_L2, WithLp.prod_norm_eq_of_L2]
  simp [prodReflection_fst, prodReflection_snd]

/-- `Hemisphere.prodReflection` is an isometry of `WithLp 2 (E × ℝ)`. -/
theorem isometry_prodReflection : Isometry (prodReflection (E := E)) := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : prodReflection x - prodReflection y = prodReflection (x - y) := by
    apply WithLp.ofLp_injective 2
    apply Prod.ext
    · change -x.fst - -y.fst = -(x.fst - y.fst)
      abel
    · change x.snd - y.snd = x.snd - y.snd
      rfl
  rw [hsub, norm_prodReflection]

/-- `Hemisphere.prodReflection` preserves membership in any centered sphere. -/
theorem prodReflection_mem_sphere_iff {r : ℝ} {x : WithLp 2 (E × ℝ)} :
    prodReflection x ∈ sphere (0 : WithLp 2 (E × ℝ)) r ↔
      x ∈ sphere (0 : WithLp 2 (E × ℝ)) r := by
  simp

/-- `Hemisphere.prodReflection` maps any centered sphere into itself. -/
theorem prodReflection_mem_sphere {r : ℝ} {x : WithLp 2 (E × ℝ)}
    (hx : x ∈ sphere (0 : WithLp 2 (E × ℝ)) r) :
    prodReflection x ∈ sphere (0 : WithLp 2 (E × ℝ)) r :=
  prodReflection_mem_sphere_iff.mpr hx

/-- Restriction of `Hemisphere.prodReflection` to the unit sphere of `WithLp 2 (E × ℝ)`. -/
def sphereProdReflection (x : sphere (0 : WithLp 2 (E × ℝ)) 1) :
    sphere (0 : WithLp 2 (E × ℝ)) 1 :=
  ⟨prodReflection x, prodReflection_mem_sphere x.2⟩

/-- Explicit formula for `Hemisphere.sphereProdReflection`. -/
theorem sphereProdReflection_def :
    (sphereProdReflection (E := E)) =
      fun x ↦ ⟨prodReflection x, prodReflection_mem_sphere x.2⟩ := by
  rfl

/-- Coercion of `Hemisphere.sphereProdReflection` to `WithLp 2 (E × ℝ)`. -/
@[simp, grind =]
theorem coe_sphereProdReflection (x : sphere (0 : WithLp 2 (E × ℝ)) 1) :
    (sphereProdReflection x : WithLp 2 (E × ℝ)) = prodReflection x := by
  rfl

/-- `Hemisphere.sphereProdReflection` is an involution on the unit sphere. -/
theorem sphereProdReflection_involutive :
    Function.Involutive (sphereProdReflection (E := E)) := by
  intro x
  ext
  simp

/-- `Hemisphere.sphereProdReflection` preserves every signed coordinate hemisphere. -/
theorem sphereProdReflection_mem_prodCoordHemisphere_iff {c : ℝ}
    {x : sphere (0 : WithLp 2 (E × ℝ)) 1} :
    sphereProdReflection x ∈ TauCeti.prodCoordHemisphere E c ↔
      x ∈ TauCeti.prodCoordHemisphere E c := by
  simp [TauCeti.mem_prodCoordHemisphere]

/-- `Hemisphere.sphereProdReflection` maps each signed coordinate hemisphere into itself. -/
theorem sphereProdReflection_mem_prodCoordHemisphere {c : ℝ}
    {x : sphere (0 : WithLp 2 (E × ℝ)) 1} (hx : x ∈ TauCeti.prodCoordHemisphere E c) :
    sphereProdReflection x ∈ TauCeti.prodCoordHemisphere E c :=
  sphereProdReflection_mem_prodCoordHemisphere_iff.mpr hx

end ProdReflection

section UpperHemisphere

/-- The closed upper unit hemisphere `𝕊²₊` viewed as a subset of the unit `2`-sphere in `ℝ³`. -/
def upperHemisphere : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  TauCeti.euclideanCoordHemisphere 1

/-- Explicit definition of `Hemisphere.upperHemisphere`. -/
theorem upperHemisphere_def : upperHemisphere = TauCeti.euclideanCoordHemisphere 1 := by
  rfl

/-- Membership in `Hemisphere.upperHemisphere` is nonnegativity of the third coordinate. -/
@[simp, grind =]
theorem mem_upperHemisphere {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ upperHemisphere ↔ 0 ≤ (x : EuclideanSpace ℝ (Fin 3)) 2 := by
  change x ∈ TauCeti.euclideanCoordHemisphere 1 ↔ _
  simp [TauCeti.mem_euclideanCoordHemisphere]

/-- The equatorial boundary `∂𝕊²₊` viewed as a subset of the unit `2`-sphere in `ℝ³`. -/
def hemisphereBoundary : Set (sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  TauCeti.sphereEquator (EuclideanSpace.single 2 (1 : ℝ))

/-- Explicit definition of `Hemisphere.hemisphereBoundary`. -/
theorem hemisphereBoundary_def :
    hemisphereBoundary = TauCeti.sphereEquator (EuclideanSpace.single 2 (1 : ℝ)) := by
  rfl

/-- Membership in `Hemisphere.hemisphereBoundary` is vanishing of the third coordinate. -/
@[simp, grind =]
theorem mem_hemisphereBoundary {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    x ∈ hemisphereBoundary ↔ (x : EuclideanSpace ℝ (Fin 3)) 2 = 0 := by
  change x ∈ TauCeti.sphereEquator (EuclideanSpace.single 2 (1 : ℝ)) ↔ _
  rw [TauCeti.mem_sphereEquator, EuclideanSpace.inner_single_right]
  simp

/-- The closed upper unit hemisphere `𝕊²₊ = {x ∈ ℝ³ | ‖x‖ = 1 ∧ 0 ≤ x₂}` as a subset of `ℝ³`. -/
def upperHemisphereSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ = 1 ∧ 0 ≤ x 2}

/-- Explicit set-builder formula for `Hemisphere.upperHemisphereSet`. -/
theorem upperHemisphereSet_def :
    upperHemisphereSet = {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1 ∧ 0 ≤ x 2} := by
  rfl

/-- Membership characterization for `Hemisphere.upperHemisphereSet`. -/
@[simp, grind =]
theorem mem_upperHemisphereSet {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ upperHemisphereSet ↔ ‖x‖ = 1 ∧ 0 ≤ x 2 :=
  Iff.rfl

/-- The open upper unit hemisphere `{x ∈ ℝ³ | ‖x‖ = 1 ∧ 0 < x₂}` as a subset of `ℝ³`. -/
def openUpperHemisphereSet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ = 1 ∧ 0 < x 2}

/-- Explicit set-builder formula for `Hemisphere.openUpperHemisphereSet`. -/
theorem openUpperHemisphereSet_def :
    openUpperHemisphereSet = {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1 ∧ 0 < x 2} := by
  rfl

/-- Membership characterization for `Hemisphere.openUpperHemisphereSet`. -/
@[simp, grind =]
theorem mem_openUpperHemisphereSet {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ openUpperHemisphereSet ↔ ‖x‖ = 1 ∧ 0 < x 2 :=
  Iff.rfl

/-- The equatorial boundary `∂𝕊²₊ = {x ∈ ℝ³ | ‖x‖ = 1 ∧ x₂ = 0}` as a subset of `ℝ³`. -/
def hemisphereBoundarySet : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ = 1 ∧ x 2 = 0}

/-- Explicit set-builder formula for `Hemisphere.hemisphereBoundarySet`. -/
theorem hemisphereBoundarySet_def :
    hemisphereBoundarySet = {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1 ∧ x 2 = 0} := by
  rfl

/-- Membership characterization for `Hemisphere.hemisphereBoundarySet`. -/
@[simp, grind =]
theorem mem_hemisphereBoundarySet {x : EuclideanSpace ℝ (Fin 3)} :
    x ∈ hemisphereBoundarySet ↔ ‖x‖ = 1 ∧ x 2 = 0 :=
  Iff.rfl

/-- The constant inward unit conormal vector `e₃ = (0, 0, 1)` along `∂𝕊²₊`. -/
def hemisphereInnerConormal : EuclideanSpace ℝ (Fin 3) :=
  EuclideanSpace.single 2 1

/-- Explicit formula for `Hemisphere.hemisphereInnerConormal`. -/
theorem hemisphereInnerConormal_def :
    hemisphereInnerConormal = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
  rfl

/-- Coordinate evaluation of `Hemisphere.hemisphereInnerConormal`. -/
@[simp]
theorem hemisphereInnerConormal_apply (i : Fin 3) :
    hemisphereInnerConormal i = if i = 2 then 1 else 0 := by
  rw [hemisphereInnerConormal_def]
  simp [PiLp.single_apply]

/-- The unit inward conormal `Hemisphere.hemisphereInnerConormal` has unit norm. -/
@[simp]
theorem norm_hemisphereInnerConormal : ‖hemisphereInnerConormal‖ = 1 := by
  rw [hemisphereInnerConormal_def, PiLp.norm_single]
  simp

/-- The positively oriented equatorial tangent vector `(-ω₁, ω₀, 0)` at `ω ∈ ℝ³`. -/
def hemisphereBoundaryTangent (ω : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![-ω 1, ω 0, 0]

/-- Explicit formula for `Hemisphere.hemisphereBoundaryTangent`. -/
theorem hemisphereBoundaryTangent_def :
    hemisphereBoundaryTangent = fun ω : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![-ω 1, ω 0, 0] := by
  rfl

/-- Zeroth coordinate of `Hemisphere.hemisphereBoundaryTangent`. -/
@[simp]
theorem hemisphereBoundaryTangent_apply_zero (ω : EuclideanSpace ℝ (Fin 3)) :
    hemisphereBoundaryTangent ω 0 = -ω 1 := by
  rfl

/-- First coordinate of `Hemisphere.hemisphereBoundaryTangent`. -/
@[simp]
theorem hemisphereBoundaryTangent_apply_one (ω : EuclideanSpace ℝ (Fin 3)) :
    hemisphereBoundaryTangent ω 1 = ω 0 := by
  rfl

/-- Second coordinate of `Hemisphere.hemisphereBoundaryTangent`. -/
@[simp]
theorem hemisphereBoundaryTangent_apply_two (ω : EuclideanSpace ℝ (Fin 3)) :
    hemisphereBoundaryTangent ω 2 = 0 := by
  rfl

/-- The closed upper hemisphere `Hemisphere.upperHemisphereSet` is closed in `ℝ³`. -/
theorem isClosed_upperHemisphereSet : IsClosed upperHemisphereSet := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} :=
    isClosed_eq continuous_norm continuous_const
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin 3) | 0 ≤ x 2} :=
    isClosed_le continuous_const (PiLp.continuous_apply 2 _ 2)
  exact h1.inter h2

/-- The closed upper hemisphere `Hemisphere.upperHemisphereSet` is compact in `ℝ³`. -/
theorem isCompact_upperHemisphereSet : IsCompact upperHemisphereSet := by
  refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset
    isClosed_upperHemisphereSet ?_
  intro x hx
  rw [mem_sphere_zero_iff_norm]
  exact hx.1

/-- The equatorial boundary `Hemisphere.hemisphereBoundarySet` is closed in `ℝ³`. -/
theorem isClosed_hemisphereBoundarySet : IsClosed hemisphereBoundarySet := by
  have h1 : IsClosed {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ = 1} :=
    isClosed_eq continuous_norm continuous_const
  have h2 : IsClosed {x : EuclideanSpace ℝ (Fin 3) | x 2 = 0} :=
    isClosed_eq (PiLp.continuous_apply 2 _ 2) continuous_const
  exact h1.inter h2

/-- The equatorial boundary `Hemisphere.hemisphereBoundarySet` is compact in `ℝ³`. -/
theorem isCompact_hemisphereBoundarySet : IsCompact hemisphereBoundarySet := by
  refine (isCompact_sphere (0 : EuclideanSpace ℝ (Fin 3)) 1).of_isClosed_subset
    isClosed_hemisphereBoundarySet ?_
  intro x hx
  rw [mem_sphere_zero_iff_norm]
  exact hx.1

/-- The equatorial boundary `∂𝕊²₊` is a subset of the closed upper hemisphere `𝕊²₊`. -/
theorem hemisphereBoundarySet_subset_upperHemisphereSet :
    hemisphereBoundarySet ⊆ upperHemisphereSet := fun _ hx ↦ ⟨hx.1, hx.2.ge⟩

/-- The open upper hemisphere is a subset of the closed upper hemisphere `𝕊²₊`. -/
theorem openUpperHemisphereSet_subset_upperHemisphereSet :
    openUpperHemisphereSet ⊆ upperHemisphereSet := fun _ hx ↦ ⟨hx.1, hx.2.le⟩

/-- On the unit sphere, `Hemisphere.hemisphereBoundary` is contained in
`Hemisphere.upperHemisphere`. -/
theorem hemisphereBoundary_subset_upperHemisphere :
    hemisphereBoundary ⊆ upperHemisphere := by
  intro x hx
  rw [mem_upperHemisphere]
  exact (mem_hemisphereBoundary.mp hx).ge

/-- The equatorial tangent vector `(-ω₁, ω₀, 0)` is orthogonal to `ω`. -/
theorem inner_hemisphereBoundaryTangent_self_eq_zero (ω : EuclideanSpace ℝ (Fin 3)) :
    ⟪hemisphereBoundaryTangent ω, ω⟫ = 0 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three]
  ring

/-- Along the equatorial boundary `∂𝕊²₊`, the tangent vector `(-ω₁, ω₀, 0)` has unit norm. -/
theorem norm_hemisphereBoundaryTangent_of_mem {ω : EuclideanSpace ℝ (Fin 3)}
    (hω : ω ∈ hemisphereBoundarySet) : ‖hemisphereBoundaryTangent ω‖ = 1 := by
  have hsq : ‖hemisphereBoundaryTangent ω‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hnorm : ‖ω‖ ^ 2 = 1 := by rw [hω.1, one_pow]
    rw [EuclideanSpace.norm_sq_eq] at hnorm
    simp only [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      hemisphereBoundaryTangent_apply_zero, hemisphereBoundaryTangent_apply_one,
      hemisphereBoundaryTangent_apply_two, hω.2] at hnorm ⊢
    linarith
  nlinarith [norm_nonneg (hemisphereBoundaryTangent ω)]

/-- The inward conormal `e₃` is orthogonal to the equatorial tangent vector `(-ω₁, ω₀, 0)`. -/
theorem inner_hemisphereInnerConormal_tangent_eq_zero (ω : EuclideanSpace ℝ (Fin 3)) :
    ⟪hemisphereInnerConormal, hemisphereBoundaryTangent ω⟫ = 0 := by
  rw [hemisphereInnerConormal_def, EuclideanSpace.inner_single_left]
  simp

end UpperHemisphere

section HorizontalReflection

/-- The `3 × 3` diagonal matrix `diag(-1, -1, 1)` representing horizontal reflection on `ℝ³`. -/
def reflectionMatrix : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal (fun i : Fin 3 ↦ if i = 2 then (1 : ℝ) else -1)

/-- Explicit formula for `Hemisphere.reflectionMatrix`. -/
theorem reflectionMatrix_def :
    reflectionMatrix = Matrix.diagonal (fun i : Fin 3 ↦ if i = 2 then (1 : ℝ) else -1) := by
  rfl

/-- Entrywise evaluation of `Hemisphere.reflectionMatrix`. -/
@[simp]
theorem reflectionMatrix_apply (i j : Fin 3) :
    reflectionMatrix i j = if i = j then (if i = 2 then (1 : ℝ) else -1) else 0 := by
  rw [reflectionMatrix_def, Matrix.diagonal_apply]

/-- `Hemisphere.reflectionMatrix` is symmetric. -/
theorem reflectionMatrix_isSymm : reflectionMatrix.IsSymm := by
  rw [reflectionMatrix_def]
  exact Matrix.isSymm_diagonal _

/-- `Hemisphere.reflectionMatrix` squares to the identity matrix. -/
theorem reflectionMatrix_mul_self : reflectionMatrix * reflectionMatrix = 1 := by
  rw [reflectionMatrix_def, Matrix.diagonal_mul_diagonal]
  convert Matrix.diagonal_one with i
  fin_cases i <;> simp

/-- `Hemisphere.reflectionMatrix` belongs to the real orthogonal group `O(3)`. -/
theorem reflectionMatrix_mem_orthogonalGroup :
    reflectionMatrix ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']
  have hT : reflectionMatrix.transpose = reflectionMatrix := reflectionMatrix_isSymm
  rw [hT]
  exact reflectionMatrix_mul_self

/-- The horizontal reflection `r(ω₀, ω₁, ω₂) = (-ω₀, -ω₁, ω₂)` on `ℝ³`. -/
def reflection (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then x i else -x i)

/-- Explicit formula for `Hemisphere.reflection`. -/
theorem reflection_def :
    reflection = fun x : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 (fun i : Fin 3 ↦ if i = 2 then x i else -x i) := by
  rfl

/-- Coordinatewise formula for `Hemisphere.reflection`. -/
theorem reflection_apply (x : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    reflection x i = if i = 2 then x i else -x i := by
  rfl

/-- Zeroth coordinate of `Hemisphere.reflection`. -/
@[simp]
theorem reflection_apply_zero (x : EuclideanSpace ℝ (Fin 3)) : reflection x 0 = -x 0 := by
  simp [reflection_apply]

/-- First coordinate of `Hemisphere.reflection`. -/
@[simp]
theorem reflection_apply_one (x : EuclideanSpace ℝ (Fin 3)) : reflection x 1 = -x 1 := by
  simp [reflection_apply]

/-- Second coordinate of `Hemisphere.reflection`. -/
@[simp]
theorem reflection_apply_two (x : EuclideanSpace ℝ (Fin 3)) : reflection x 2 = x 2 := by
  simp [reflection_apply]

/-- `Hemisphere.reflection` acts via left multiplication by `Hemisphere.reflectionMatrix`. -/
theorem reflection_eq_mulVec (x : EuclideanSpace ℝ (Fin 3)) :
    (reflection x).ofLp = reflectionMatrix.mulVec x.ofLp := by
  ext i
  rw [reflectionMatrix_def, Matrix.mulVec_diagonal]
  fin_cases i <;> simp

/-- `Hemisphere.reflection` is an involution on `ℝ³`. -/
theorem reflection_involutive : Function.Involutive reflection := by
  intro x
  ext i
  fin_cases i <;> simp

/-- Applying `Hemisphere.reflection` twice returns the original vector. -/
@[simp]
theorem reflection_reflection (x : EuclideanSpace ℝ (Fin 3)) : reflection (reflection x) = x :=
  reflection_involutive x

/-- `Hemisphere.reflection` preserves the Euclidean norm on `ℝ³`. -/
@[simp]
theorem norm_reflection (x : EuclideanSpace ℝ (Fin 3)) : ‖reflection x‖ = ‖x‖ := by
  have hsq : ‖reflection x‖ ^ 2 = ‖x‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Real.norm_eq_abs, sq_abs,
      reflection_apply_zero, reflection_apply_one, reflection_apply_two, neg_sq]
  nlinarith [norm_nonneg (reflection x), norm_nonneg x]

/-- `Hemisphere.reflection` is an isometry of `ℝ³`. -/
theorem isometry_reflection : Isometry reflection := by
  rw [isometry_iff_dist_eq]
  intro x y
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : reflection x - reflection y = reflection (x - y) := by
    ext i
    fin_cases i <;> simp [sub_eq_add_neg, add_comm]
  rw [hsub, norm_reflection]

/-- `Hemisphere.reflection` bundled as a linear isometry equivalence of `ℝ³`. -/
def reflectionLI : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  { toFun := reflection
    invFun := reflection
    left_inv := reflection_involutive
    right_inv := reflection_involutive
    map_add' := fun x y ↦ by
      ext i
      fin_cases i <;> simp <;> ring
    map_smul' := fun c x ↦ by
      ext i
      fin_cases i <;> simp
    norm_map' := norm_reflection }

/-- Unfolding lemma for `Hemisphere.reflectionLI` as an underlying function. -/
theorem reflectionLI_def : (reflectionLI : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =
    reflection := by
  rfl

/-- Application of `Hemisphere.reflectionLI` agrees with `Hemisphere.reflection`. -/
@[simp]
theorem reflectionLI_apply (x : EuclideanSpace ℝ (Fin 3)) : reflectionLI x = reflection x := by
  rfl

/-- `Hemisphere.reflectionLI` is its own inverse. -/
@[simp]
theorem reflectionLI_symm : reflectionLI.symm = reflectionLI := by
  rfl

/-- `Hemisphere.reflection` preserves `Hemisphere.upperHemisphereSet`. -/
theorem reflection_mem_upperHemisphereSet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    reflection x ∈ upperHemisphereSet ↔ x ∈ upperHemisphereSet := by
  simp [mem_upperHemisphereSet]

/-- `Hemisphere.reflection` preserves `Hemisphere.openUpperHemisphereSet`. -/
theorem reflection_mem_openUpperHemisphereSet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    reflection x ∈ openUpperHemisphereSet ↔ x ∈ openUpperHemisphereSet := by
  simp [mem_openUpperHemisphereSet]

/-- `Hemisphere.reflection` preserves `Hemisphere.hemisphereBoundarySet`. -/
theorem reflection_mem_hemisphereBoundarySet_iff {x : EuclideanSpace ℝ (Fin 3)} :
    reflection x ∈ hemisphereBoundarySet ↔ x ∈ hemisphereBoundarySet := by
  simp [mem_hemisphereBoundarySet]

/-- Restriction of `Hemisphere.reflection` to the unit `2`-sphere in `ℝ³`. -/
def sphereReflection (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 :=
  ⟨reflection x, by
    rw [mem_sphere_zero_iff_norm, norm_reflection]
    exact mem_sphere_zero_iff_norm.mp x.2⟩

/-- Explicit formula for `Hemisphere.sphereReflection`. -/
theorem sphereReflection_def :
    sphereReflection = fun x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 ↦
      ⟨reflection x, by
        rw [mem_sphere_zero_iff_norm, norm_reflection]
        exact mem_sphere_zero_iff_norm.mp x.2⟩ := by
  rfl

/-- Coercion of `Hemisphere.sphereReflection` to `ℝ³`. -/
@[simp, grind =]
theorem coe_sphereReflection (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    (sphereReflection x : EuclideanSpace ℝ (Fin 3)) = reflection x := by
  rfl

/-- `Hemisphere.sphereReflection` is an involution on the unit `2`-sphere. -/
theorem sphereReflection_involutive : Function.Involutive sphereReflection := by
  intro x
  ext i
  simp

/-- Applying `Hemisphere.sphereReflection` twice returns the original point on `𝕊²`. -/
@[simp]
theorem sphereReflection_sphereReflection (x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    sphereReflection (sphereReflection x) = x :=
  sphereReflection_involutive x

/-- `Hemisphere.sphereReflection` preserves `Hemisphere.upperHemisphere`. -/
theorem sphereReflection_mem_upperHemisphere_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    sphereReflection x ∈ upperHemisphere ↔ x ∈ upperHemisphere := by
  simp [mem_upperHemisphere]

/-- `Hemisphere.sphereReflection` preserves `Hemisphere.hemisphereBoundary`. -/
theorem sphereReflection_mem_hemisphereBoundary_iff {x : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} :
    sphereReflection x ∈ hemisphereBoundary ↔ x ∈ hemisphereBoundary := by
  simp [mem_hemisphereBoundary]

end HorizontalReflection

section Parity

variable {F : Type*} [AddCommGroup F] [Module ℝ F]

/-- A function `u : ℝ³ → F` is even on `𝕊²₊` if `u(r(ω)) = u(ω)` for all `ω ∈ 𝕊²₊`. -/
def IsEven (u : EuclideanSpace ℝ (Fin 3) → F) : Prop :=
  ∀ ω ∈ upperHemisphereSet, u (reflection ω) = u ω

omit [AddCommGroup F] [Module ℝ F] in
/-- Explicit definition of `Hemisphere.IsEven`. -/
theorem isEven_def (u : EuclideanSpace ℝ (Fin 3) → F) :
    IsEven u = ∀ ω ∈ upperHemisphereSet, u (reflection ω) = u ω := by
  rfl

omit [AddCommGroup F] [Module ℝ F] in
/-- Unfolding lemma for `Hemisphere.IsEven`. -/
@[simp]
theorem isEven_iff {u : EuclideanSpace ℝ (Fin 3) → F} :
    IsEven u ↔ ∀ ω ∈ upperHemisphereSet, u (reflection ω) = u ω :=
  Iff.rfl

/-- A function `u : ℝ³ → F` is odd on `𝕊²₊` if `u(r(ω)) = -u(ω)` for all `ω ∈ 𝕊²₊`. -/
def IsOdd (u : EuclideanSpace ℝ (Fin 3) → F) : Prop :=
  ∀ ω ∈ upperHemisphereSet, u (reflection ω) = -u ω

omit [Module ℝ F] in
/-- Explicit definition of `Hemisphere.IsOdd`. -/
theorem isOdd_def (u : EuclideanSpace ℝ (Fin 3) → F) :
    IsOdd u = ∀ ω ∈ upperHemisphereSet, u (reflection ω) = -u ω := by
  rfl

omit [Module ℝ F] in
/-- Unfolding lemma for `Hemisphere.IsOdd`. -/
@[simp]
theorem isOdd_iff {u : EuclideanSpace ℝ (Fin 3) → F} :
    IsOdd u ↔ ∀ ω ∈ upperHemisphereSet, u (reflection ω) = -u ω :=
  Iff.rfl

/-- The even part `u₊(ω) = (1/2) • (u(ω) + u(r(ω)))` of `u : ℝ³ → F`. -/
def evenPart (u : EuclideanSpace ℝ (Fin 3) → F) (ω : EuclideanSpace ℝ (Fin 3)) : F :=
  (2 : ℝ)⁻¹ • (u ω + u (reflection ω))

/-- Explicit function-level formula for `Hemisphere.evenPart`. -/
theorem evenPart_def (u : EuclideanSpace ℝ (Fin 3) → F) :
    evenPart u = fun ω ↦ (2 : ℝ)⁻¹ • (u ω + u (reflection ω)) := by
  rfl

/-- Pointwise evaluation of `Hemisphere.evenPart`. -/
@[simp]
theorem evenPart_apply (u : EuclideanSpace ℝ (Fin 3) → F) (ω : EuclideanSpace ℝ (Fin 3)) :
    evenPart u ω = (2 : ℝ)⁻¹ • (u ω + u (reflection ω)) := by
  rfl

/-- The odd part `u₋(ω) = (1/2) • (u(ω) - u(r(ω)))` of `u : ℝ³ → F`. -/
def oddPart (u : EuclideanSpace ℝ (Fin 3) → F) (ω : EuclideanSpace ℝ (Fin 3)) : F :=
  (2 : ℝ)⁻¹ • (u ω - u (reflection ω))

/-- Explicit function-level formula for `Hemisphere.oddPart`. -/
theorem oddPart_def (u : EuclideanSpace ℝ (Fin 3) → F) :
    oddPart u = fun ω ↦ (2 : ℝ)⁻¹ • (u ω - u (reflection ω)) := by
  rfl

/-- Pointwise evaluation of `Hemisphere.oddPart`. -/
@[simp]
theorem oddPart_apply (u : EuclideanSpace ℝ (Fin 3) → F) (ω : EuclideanSpace ℝ (Fin 3)) :
    oddPart u ω = (2 : ℝ)⁻¹ • (u ω - u (reflection ω)) := by
  rfl

private lemma half_smul_add_self (a : F) : (2 : ℝ)⁻¹ • (a + a) = a := by
  rw [← two_smul ℝ a, smul_smul]
  norm_num

private lemma eq_zero_of_eq_neg {a : F} (h : a = -a) : a = 0 := by
  have h2 : (2 : ℝ) • a = 0 := by
    rw [two_smul]
    calc
      a + a = a + -a := congrArg (a + ·) h
      _ = 0 := add_neg_cancel a
  have h3 := congrArg ((2 : ℝ)⁻¹ • ·) h2
  rw [smul_smul, smul_zero] at h3
  simpa using h3

/-- The even part of any function is even on `𝕊²₊`. -/
theorem isEven_evenPart (u : EuclideanSpace ℝ (Fin 3) → F) : IsEven (evenPart u) := by
  intro ω _
  simp [add_comm]

/-- The odd part of any function is odd on `𝕊²₊`. -/
theorem isOdd_oddPart (u : EuclideanSpace ℝ (Fin 3) → F) : IsOdd (oddPart u) := by
  intro ω _
  simp [← smul_neg, neg_sub]

/-- Every function decomposes pointwise as the sum of its even and odd parts. -/
theorem eq_evenPart_add_oddPart (u : EuclideanSpace ℝ (Fin 3) → F)
    (ω : EuclideanSpace ℝ (Fin 3)) :
    u ω = evenPart u ω + oddPart u ω := by
  rw [evenPart_apply, oddPart_apply, ← smul_add]
  have h : u ω + u (reflection ω) + (u ω - u (reflection ω)) = u ω + u ω := by abel
  rw [h, half_smul_add_self]

/-- Uniqueness of the even/odd decomposition on `𝕊²₊`. -/
theorem unique_even_odd_decomp {u v w : EuclideanSpace ℝ (Fin 3) → F}
    (hv : IsEven v) (hw : IsOdd w) (h : ∀ ω ∈ upperHemisphereSet, u ω = v ω + w ω) :
    (∀ ω ∈ upperHemisphereSet, v ω = evenPart u ω) ∧
      (∀ ω ∈ upperHemisphereSet, w ω = oddPart u ω) := by
  constructor
  · intro ω hω
    have hrω : reflection ω ∈ upperHemisphereSet := reflection_mem_upperHemisphereSet_iff.mpr hω
    rw [evenPart_apply, h ω hω, h (reflection ω) hrω, hv ω hω, hw ω hω]
    have hsum : v ω + w ω + (v ω + -w ω) = v ω + v ω := by abel
    rw [hsum, half_smul_add_self]
  · intro ω hω
    have hrω : reflection ω ∈ upperHemisphereSet := reflection_mem_upperHemisphereSet_iff.mpr hω
    rw [oddPart_apply, h ω hω, h (reflection ω) hrω, hv ω hω, hw ω hω]
    have hdiff : v ω + w ω - (v ω + -w ω) = w ω + w ω := by abel
    rw [hdiff, half_smul_add_self]

/-- A function is both even and odd on `𝕊²₊` if and only if it vanishes identically on `𝕊²₊`. -/
theorem isEven_and_isOdd_iff_eq_zero {u : EuclideanSpace ℝ (Fin 3) → F} :
    (IsEven u ∧ IsOdd u) ↔ ∀ ω ∈ upperHemisphereSet, u ω = 0 := by
  constructor
  · rintro ⟨he, ho⟩ ω hω
    exact eq_zero_of_eq_neg ((he ω hω).symm.trans (ho ω hω))
  · intro hz
    refine ⟨fun ω hω ↦ ?_, fun ω hω ↦ ?_⟩
    · have hrω : reflection ω ∈ upperHemisphereSet := reflection_mem_upperHemisphereSet_iff.mpr hω
      rw [hz (reflection ω) hrω, hz ω hω]
    · have hrω : reflection ω ∈ upperHemisphereSet := reflection_mem_upperHemisphereSet_iff.mpr hω
      rw [hz (reflection ω) hrω, hz ω hω, neg_zero]

/-- `Hemisphere.evenPart` is additive. -/
theorem evenPart_add (u v : EuclideanSpace ℝ (Fin 3) → F) (ω : EuclideanSpace ℝ (Fin 3)) :
    evenPart (u + v) ω = evenPart u ω + evenPart v ω := by
  simp only [evenPart_apply, Pi.add_apply, ← smul_add]
  congr 1
  abel

/-- `Hemisphere.oddPart` is additive. -/
theorem oddPart_add (u v : EuclideanSpace ℝ (Fin 3) → F) (ω : EuclideanSpace ℝ (Fin 3)) :
    oddPart (u + v) ω = oddPart u ω + oddPart v ω := by
  simp only [oddPart_apply, Pi.add_apply, ← smul_add]
  congr 1
  abel

/-- `Hemisphere.evenPart` commutes with real scalar multiplication. -/
theorem evenPart_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3) → F) (ω : EuclideanSpace ℝ (Fin 3)) :
    evenPart (c • u) ω = c • evenPart u ω := by
  simp only [evenPart_apply, Pi.smul_apply, ← smul_add, smul_comm (2 : ℝ)⁻¹ c]

/-- `Hemisphere.oddPart` commutes with real scalar multiplication. -/
theorem oddPart_smul (c : ℝ) (u : EuclideanSpace ℝ (Fin 3) → F) (ω : EuclideanSpace ℝ (Fin 3)) :
    oddPart (c • u) ω = c • oddPart u ω := by
  simp only [oddPart_apply, Pi.smul_apply, ← smul_sub, smul_comm (2 : ℝ)⁻¹ c]

/-- The even part of the zero function is zero. -/
theorem evenPart_zero (ω : EuclideanSpace ℝ (Fin 3)) :
    evenPart (0 : EuclideanSpace ℝ (Fin 3) → F) ω = 0 := by
  simp

/-- The odd part of the zero function is zero. -/
theorem oddPart_zero (ω : EuclideanSpace ℝ (Fin 3)) :
    oddPart (0 : EuclideanSpace ℝ (Fin 3) → F) ω = 0 := by
  simp

/-- An even function agrees with its even part on `𝕊²₊`. -/
theorem evenPart_of_isEven {u : EuclideanSpace ℝ (Fin 3) → F} (hu : IsEven u)
    {ω : EuclideanSpace ℝ (Fin 3)} (hω : ω ∈ upperHemisphereSet) :
    evenPart u ω = u ω := by
  rw [evenPart_apply, hu ω hω, half_smul_add_self]

/-- The odd part of an even function vanishes on `𝕊²₊`. -/
theorem oddPart_of_isEven {u : EuclideanSpace ℝ (Fin 3) → F} (hu : IsEven u)
    {ω : EuclideanSpace ℝ (Fin 3)} (hω : ω ∈ upperHemisphereSet) :
    oddPart u ω = 0 := by
  rw [oddPart_apply, hu ω hω, sub_self, smul_zero]

/-- The even part of an odd function vanishes on `𝕊²₊`. -/
theorem evenPart_of_isOdd {u : EuclideanSpace ℝ (Fin 3) → F} (hu : IsOdd u)
    {ω : EuclideanSpace ℝ (Fin 3)} (hω : ω ∈ upperHemisphereSet) :
    evenPart u ω = 0 := by
  rw [evenPart_apply, hu ω hω, add_neg_cancel, smul_zero]

/-- An odd function agrees with its odd part on `𝕊²₊`. -/
theorem oddPart_of_isOdd {u : EuclideanSpace ℝ (Fin 3) → F} (hu : IsOdd u)
    {ω : EuclideanSpace ℝ (Fin 3)} (hω : ω ∈ upperHemisphereSet) :
    oddPart u ω = u ω := by
  rw [oddPart_apply, hu ω hω, sub_neg_eq_add, half_smul_add_self]

/-- Taking the even part is idempotent. -/
theorem evenPart_evenPart (u : EuclideanSpace ℝ (Fin 3) → F) (ω : EuclideanSpace ℝ (Fin 3)) :
    evenPart (evenPart u) ω = evenPart u ω := by
  rw [evenPart_apply, evenPart_apply, evenPart_apply, reflection_reflection,
    add_comm (u (reflection ω)) (u ω), half_smul_add_self]

/-- Taking the odd part is idempotent. -/
theorem oddPart_oddPart (u : EuclideanSpace ℝ (Fin 3) → F) (ω : EuclideanSpace ℝ (Fin 3)) :
    oddPart (oddPart u) ω = oddPart u ω := by
  rw [oddPart_apply, oddPart_apply, oddPart_apply, reflection_reflection]
  have h : (2 : ℝ)⁻¹ • (u (reflection ω) - u ω) = -((2 : ℝ)⁻¹ • (u ω - u (reflection ω))) := by
    rw [← smul_neg, neg_sub]
  rw [h, sub_neg_eq_add, half_smul_add_self]

omit [AddCommGroup F] [Module ℝ F] in
/-- Every constant function is even on `𝕊²₊`. -/
theorem isEven_const (c : F) : IsEven (fun _ : EuclideanSpace ℝ (Fin 3) ↦ c) :=
  fun _ _ ↦ rfl

/-- The vertical coordinate `ω ↦ ω 2` is even on `𝕊²₊`. -/
theorem isEven_coord_two : IsEven (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω 2) :=
  fun ω _ ↦ reflection_apply_two ω

/-- The zeroth coordinate `ω ↦ ω 0` is odd on `𝕊²₊`. -/
theorem isOdd_coord_zero : IsOdd (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω 0) :=
  fun ω _ ↦ reflection_apply_zero ω

/-- The first coordinate `ω ↦ ω 1` is odd on `𝕊²₊`. -/
theorem isOdd_coord_one : IsOdd (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω 1) :=
  fun ω _ ↦ reflection_apply_one ω

/-- The pointwise product of two even real-valued functions is even. -/
theorem IsEven.mul {u v : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsEven u) (hv : IsEven v) :
    IsEven (u * v) := fun ω hω ↦ by
  simp only [Pi.mul_apply, hu ω hω, hv ω hω]

/-- The pointwise product of two odd real-valued functions is even. -/
theorem IsOdd.mul {u v : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsOdd u) (hv : IsOdd v) :
    IsEven (u * v) := fun ω hω ↦ by
  simp only [Pi.mul_apply, hu ω hω, hv ω hω, neg_mul_neg]

/-- The pointwise product of an even function and an odd function is odd. -/
theorem IsEven.mul_odd {u v : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsEven u) (hv : IsOdd v) :
    IsOdd (u * v) := fun ω hω ↦ by
  simp only [Pi.mul_apply, hu ω hω, hv ω hω, mul_neg]

/-- The pointwise product of an odd function and an even function is odd. -/
theorem IsOdd.mul_even {u v : EuclideanSpace ℝ (Fin 3) → ℝ} (hu : IsOdd u) (hv : IsEven v) :
    IsOdd (u * v) := fun ω hω ↦ by
  simp only [Pi.mul_apply, hu ω hω, hv ω hω, neg_mul]

/-- The integral over `𝕊²₊` of any odd function with respect to a reflection-invariant measure
vanishes. -/
theorem integral_eq_zero_of_isOdd {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} (hμ : Measure.map reflection μ = μ)
    {u : EuclideanSpace ℝ (Fin 3) → G} (hu : IsOdd u) :
    ∫ ω in upperHemisphereSet, u ω ∂μ = 0 := by
  let e : EuclideanSpace ℝ (Fin 3) ≃ᵐ EuclideanSpace ℝ (Fin 3) :=
    reflectionLI.toHomeomorph.toMeasurableEquiv
  have he_coe : (e : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) = reflection := rfl
  have hpre : e ⁻¹' upperHemisphereSet = upperHemisphereSet := by
    ext ω
    simp [he_coe]
  have hneg : ∫ ω in upperHemisphereSet, u ω ∂μ = -(∫ ω in upperHemisphereSet, u ω ∂μ) := by
    calc
      ∫ ω in upperHemisphereSet, u ω ∂μ
          = ∫ ω in upperHemisphereSet, u ω ∂(Measure.map e μ) := by rw [he_coe, hμ]
      _ = ∫ ω in e ⁻¹' upperHemisphereSet, u (e ω) ∂μ :=
            setIntegral_map_equiv e u upperHemisphereSet
      _ = ∫ ω in upperHemisphereSet, u (reflection ω) ∂μ := by rw [hpre, he_coe]
      _ = ∫ ω in upperHemisphereSet, -u ω ∂μ := by
            refine setIntegral_congr_fun isClosed_upperHemisphereSet.measurableSet ?_
            intro ω hω
            exact hu ω hω
      _ = -(∫ ω in upperHemisphereSet, u ω ∂μ) := integral_neg u
  exact eq_zero_of_eq_neg hneg

end Parity

section Witnesses

/-- The north pole `e₃ = (0, 0, 1)` belongs to `Hemisphere.upperHemisphereSet`. -/
theorem northPole_mem_upperHemisphereSet :
    EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∈ upperHemisphereSet := by
  rw [mem_upperHemisphereSet, PiLp.norm_single]
  simp

/-- The equatorial point `e₁ = (1, 0, 0)` belongs to `Hemisphere.hemisphereBoundarySet`. -/
theorem equatorPoint_mem_hemisphereBoundarySet :
    EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∈ hemisphereBoundarySet := by
  rw [mem_hemisphereBoundarySet, PiLp.norm_single]
  simp

/-- The coordinate function `ω ↦ ω 0` is not even on `𝕊²₊`. -/
theorem not_isEven_coord_zero : ¬ IsEven (fun ω : EuclideanSpace ℝ (Fin 3) ↦ ω 0) := by
  intro he
  have h := he (EuclideanSpace.single 0 1)
    (hemisphereBoundarySet_subset_upperHemisphereSet equatorPoint_mem_hemisphereBoundarySet)
  simp at h
  norm_num at h

/-- The constant function `1` is not odd on `𝕊²₊`. -/
theorem not_isOdd_const_one : ¬ IsOdd (fun _ : EuclideanSpace ℝ (Fin 3) ↦ (1 : ℝ)) := by
  intro ho
  have h := ho (EuclideanSpace.single 2 1) northPole_mem_upperHemisphereSet
  norm_num at h

/-- There exists a real-valued function on `ℝ³` that is neither even nor odd on `𝕊²₊`. -/
theorem exists_neither_isEven_nor_isOdd :
    ∃ u : EuclideanSpace ℝ (Fin 3) → ℝ, ¬ IsEven u ∧ ¬ IsOdd u := by
  refine ⟨fun ω ↦ 1 + ω 0, ?_, ?_⟩
  · intro he
    have h := he (EuclideanSpace.single 0 1)
      (hemisphereBoundarySet_subset_upperHemisphereSet equatorPoint_mem_hemisphereBoundarySet)
    simp at h
    norm_num at h
  · intro ho
    have h := ho (EuclideanSpace.single 2 1) northPole_mem_upperHemisphereSet
    simp at h
    norm_num at h

end Witnesses

end Hemisphere
