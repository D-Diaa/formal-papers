module

public import PaperLib.Geometry.Integral.HadwigerValuation
public import PaperLib.Geometry.Sphere.Girard

/-!
# Three-Dimensional Affine Line and Plane Kinematic Measures

Working on three-dimensional Euclidean space `IntegralGeometry.E3` (`EuclideanSpace ℝ (Fin 3)`)
and its unit two-sphere `IntegralGeometry.S2` (`Metric.sphere (0 : E3) 1`), this module defines
unoriented affine line and plane carriers, their rigid-motion-invariant kinematic integrals, and
chart-independent planar Crofton perimeter on two-dimensional affine slices.

## Main declarations

- `IntegralGeometry.E3`, `IntegralGeometry.S2`: three-dimensional Euclidean space and unit
  two-sphere.
- `IntegralGeometry.lineSubspace3D`, `IntegralGeometry.planeSubspace3D`: affine line and plane
  carriers in `E3`, with antipodal, translation, and orthogonal equivariance API.
- `IntegralGeometry.lineLIntegral3D`, `IntegralGeometry.lineIntegral3D`,
  `IntegralGeometry.planeLIntegral3D`, `IntegralGeometry.planeIntegral3D`: rigid-motion-invariant
  unoriented kinematic integrals over affine lines and affine planes in `E3`.
- `IntegralGeometry.croftonPerimeter2D`: chart-independent two-dimensional Crofton perimeter on
  planar affine subspaces of `E3`, evaluated on equatorial slices of closed balls.
-/

public section

noncomputable section

open Filter MeasureTheory Metric Module Set
open scoped ENNReal InnerProductSpace Matrix Pointwise RealInnerProductSpace Topology

namespace IntegralGeometry

/-- Three-dimensional Euclidean space `ℝ³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The unit two-sphere `S² ⊆ ℝ³`. -/
abbrev S2 : Type := Metric.sphere (0 : E3) 1

section Carriers

/-- The affine line `p + ℝ u` in `ℝ³` through `p : E3` in unit direction `u : S2`. -/
def lineSubspace3D (u : S2) (p : E3) : AffineSubspace ℝ E3 :=
  AffineSubspace.mk' p (ℝ ∙ (u : E3))

/-- Definitional unfolding of `IntegralGeometry.lineSubspace3D`. -/
theorem lineSubspace3D_def (u : S2) (p : E3) :
    lineSubspace3D u p = AffineSubspace.mk' p (ℝ ∙ (u : E3)) := by
  unfold lineSubspace3D; rfl

/-- Membership characterization for `lineSubspace3D u p`. -/
@[simp, grind =]
theorem mem_lineSubspace3D_iff {u : S2} {p x : E3} :
    x ∈ lineSubspace3D u p ↔ ∃ t : ℝ, x = p + t • (u : E3) := by
  rw [lineSubspace3D_def, AffineSubspace.mem_mk', vsub_eq_sub, Submodule.mem_span_singleton]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, eq_add_of_sub_eq' ht.symm⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, by rw [ht, add_sub_cancel_left]⟩⟩

/-- Every basepoint `p` belongs to `lineSubspace3D u p`. -/
theorem self_mem_lineSubspace3D (u : S2) (p : E3) : p ∈ lineSubspace3D u p :=
  mem_lineSubspace3D_iff.mpr ⟨0, by simp⟩

/-- Direction submodule of `lineSubspace3D u p`. -/
@[simp]
theorem direction_lineSubspace3D (u : S2) (p : E3) :
    (lineSubspace3D u p).direction = ℝ ∙ (u : E3) := by
  rw [lineSubspace3D_def, AffineSubspace.direction_mk']

/-- Nonemptiness of `lineSubspace3D u p`. -/
instance instNonemptyLineSubspace3D (u : S2) (p : E3) : Nonempty (lineSubspace3D u p) :=
  ⟨⟨p, self_mem_lineSubspace3D u p⟩⟩

/-- Antipodal invariance of `lineSubspace3D`: `lineSubspace3D (-u) p = lineSubspace3D u p`. -/
@[simp, grind =]
theorem lineSubspace3D_neg (u : S2) (p : E3) :
    lineSubspace3D (-u) p = lineSubspace3D u p := by
  ext x
  simp only [mem_lineSubspace3D_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨-t, by simpa [neg_smul] using ht⟩,
    fun ⟨t, ht⟩ ↦ ⟨-t, by simpa [neg_smul] using ht⟩⟩

/-- Shifting the basepoint along the direction preserves `lineSubspace3D`. -/
@[simp, grind =]
theorem lineSubspace3D_add_smul (u : S2) (p : E3) (s : ℝ) :
    lineSubspace3D u (p + s • (u : E3)) = lineSubspace3D u p := by
  rw [lineSubspace3D_def, lineSubspace3D_def, AffineSubspace.mk'_eq_mk'_iff, vsub_eq_sub,
    add_sub_cancel_left]
  exact Submodule.smul_mem _ s (Submodule.subset_span (Set.mem_singleton _))

/-- Projecting the basepoint onto `(ℝ ∙ (u : E3))ᗮ` preserves `lineSubspace3D`. -/
theorem lineSubspace3D_starProjection_orth (u : S2) (p : E3) :
    lineSubspace3D u ((ℝ ∙ (u : E3))ᗮ.starProjection p) = lineSubspace3D u p := by
  rw [lineSubspace3D_def, lineSubspace3D_def, AffineSubspace.mk'_eq_mk'_iff, vsub_eq_sub,
    ← neg_mem_iff, neg_sub]
  have hmem := (ℝ ∙ (u : E3))ᗮ.sub_starProjection_mem_orthogonal p
  rwa [Submodule.orthogonal_orthogonal] at hmem

/-- Translation equivariance of `lineSubspace3D`. -/
@[simp]
theorem lineSubspace3D_vadd (a : E3) (u : S2) (p : E3) :
    a +ᵥ lineSubspace3D u p = lineSubspace3D u (a + p) := by
  ext x
  rw [← SetLike.mem_coe, AffineSubspace.coe_pointwise_vadd, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_add_eq_sub, SetLike.mem_coe, mem_lineSubspace3D_iff, mem_lineSubspace3D_iff]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, by rw [sub_eq_iff_eq_add'] at ht; rw [ht]; abel⟩,
    fun ⟨t, ht⟩ ↦ ⟨t, by rw [sub_eq_iff_eq_add', ht]; abel⟩⟩

/-- Linear-isometry equivariance of `lineSubspace3D`. -/
theorem lineSubspace3D_map_linearIsometryEquiv (U : E3 ≃ₗᵢ[ℝ] E3) (u : S2) (p : E3) :
    (lineSubspace3D u p).map U.toLinearMap.toAffineMap =
      lineSubspace3D (U.sphereEquiv 1 u) (U p) := by
  ext x
  simp only [AffineSubspace.mem_map, LinearMap.coe_toAffineMap, mem_lineSubspace3D_iff,
    LinearIsometryEquiv.coe_sphereEquiv_apply]
  constructor
  · rintro ⟨y, ⟨t, rfl⟩, rfl⟩
    exact ⟨t, by simp [map_add, map_smul]⟩
  · rintro ⟨t, rfl⟩
    refine ⟨p + t • (u : E3), ⟨t, rfl⟩, by simp [map_add, map_smul]⟩

/-- The affine plane `{x ∈ ℝ³ | ⟪v, x⟫ = t}` with unit normal `v : S2` and signed offset `t : ℝ`.
-/
def planeSubspace3D (v : S2) (t : ℝ) : AffineSubspace ℝ E3 :=
  AffineSubspace.mk' (t • (v : E3)) (ℝ ∙ (v : E3))ᗮ

/-- Definitional unfolding of `IntegralGeometry.planeSubspace3D`. -/
theorem planeSubspace3D_def (v : S2) (t : ℝ) :
    planeSubspace3D v t = AffineSubspace.mk' (t • (v : E3)) (ℝ ∙ (v : E3))ᗮ := by
  unfold planeSubspace3D; rfl

/-- Membership characterization for `planeSubspace3D v t`. -/
@[simp, grind =]
theorem mem_planeSubspace3D_iff {v : S2} {t : ℝ} {x : E3} :
    x ∈ planeSubspace3D v t ↔ ⟪(v : E3), x⟫_ℝ = t := by
  have hv : ‖(v : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  rw [planeSubspace3D_def, AffineSubspace.mem_mk', vsub_eq_sub,
    Submodule.mem_orthogonal_singleton_iff_inner_right, inner_sub_right, inner_smul_right,
    real_inner_self_eq_norm_sq, hv, one_pow, mul_one, sub_eq_zero]

/-- Orthogonal foot `t • v` belongs to `planeSubspace3D v t`. -/
theorem smul_mem_planeSubspace3D (v : S2) (t : ℝ) : t • (v : E3) ∈ planeSubspace3D v t := by
  have hv : ‖(v : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  rw [mem_planeSubspace3D_iff, inner_smul_right, real_inner_self_eq_norm_sq, hv, one_pow, mul_one]

/-- Direction submodule of `planeSubspace3D v t`. -/
@[simp]
theorem direction_planeSubspace3D (v : S2) (t : ℝ) :
    (planeSubspace3D v t).direction = (ℝ ∙ (v : E3))ᗮ := by
  rw [planeSubspace3D_def, AffineSubspace.direction_mk']

/-- The direction submodule of `planeSubspace3D v t` has dimension `2`. -/
@[simp]
theorem finrank_direction_planeSubspace3D (v : S2) (t : ℝ) :
    Module.finrank ℝ (planeSubspace3D v t).direction = 2 := by
  have hv : ‖(v : E3)‖ = 1 := mem_sphere_zero_iff_norm.mp v.2
  have hv0 : (v : E3) ≠ 0 := by rw [← norm_ne_zero_iff, hv]; exact one_ne_zero
  have h := (ℝ ∙ (v : E3)).finrank_add_finrank_orthogonal
  rw [finrank_span_singleton hv0, finrank_euclideanSpace_fin] at h
  rw [direction_planeSubspace3D]
  omega

/-- Nonemptiness of `planeSubspace3D v t`. -/
instance instNonemptyPlaneSubspace3D (v : S2) (t : ℝ) : Nonempty (planeSubspace3D v t) :=
  ⟨⟨t • (v : E3), smul_mem_planeSubspace3D v t⟩⟩

/-- Antipodal invariance of `planeSubspace3D`: `planeSubspace3D (-v) (-t) = planeSubspace3D v t`.
-/
@[simp, grind =]
theorem planeSubspace3D_neg (v : S2) (t : ℝ) :
    planeSubspace3D (-v) (-t) = planeSubspace3D v t := by
  ext x
  simp only [mem_planeSubspace3D_iff]
  change ⟪-(v : E3), x⟫_ℝ = -t ↔ ⟪(v : E3), x⟫_ℝ = t
  rw [inner_neg_left, neg_inj]

/-- Translation equivariance of `planeSubspace3D`. -/
@[simp]
theorem planeSubspace3D_vadd (a : E3) (v : S2) (t : ℝ) :
    a +ᵥ planeSubspace3D v t = planeSubspace3D v (t + ⟪(v : E3), a⟫_ℝ) := by
  ext x
  rw [← SetLike.mem_coe, AffineSubspace.coe_pointwise_vadd, Set.mem_vadd_set_iff_neg_vadd_mem,
    vadd_eq_add, neg_add_eq_sub, SetLike.mem_coe, mem_planeSubspace3D_iff, mem_planeSubspace3D_iff,
    inner_sub_right]
  constructor <;> intro h <;> linarith

/-- Linear-isometry equivariance of `planeSubspace3D`. -/
theorem planeSubspace3D_map_linearIsometryEquiv (U : E3 ≃ₗᵢ[ℝ] E3) (v : S2) (t : ℝ) :
    (planeSubspace3D v t).map U.toLinearMap.toAffineMap =
      planeSubspace3D (U.sphereEquiv 1 v) t := by
  ext x
  simp only [AffineSubspace.mem_map, LinearMap.coe_toAffineMap, mem_planeSubspace3D_iff,
    LinearIsometryEquiv.coe_sphereEquiv_apply]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change ⟪U (v : E3), U y⟫_ℝ = t
    rwa [U.inner_map_map]
  · intro hx
    refine ⟨U.symm x, ?_, U.apply_symm_apply x⟩
    rw [← U.inner_map_map (v : E3) (U.symm x), U.apply_symm_apply]
    exact hx

end Carriers

section KinematicIntegrals

private def orthComplEquiv (U : E3 ≃ₗᵢ[ℝ] E3) (u : S2) :
    (ℝ ∙ (u : E3))ᗮ ≃ₗᵢ[ℝ] (ℝ ∙ ((U.sphereEquiv 1 u : S2) : E3))ᗮ where
  toFun y := ⟨U y.1, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right,
      LinearIsometryEquiv.coe_sphereEquiv_apply, U.inner_map_map]
    exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp y.2⟩
  invFun z := ⟨U.symm z.1, by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right, ← U.inner_map_eq_flip]
    simpa [LinearIsometryEquiv.coe_sphereEquiv_apply] using
      Submodule.mem_orthogonal_singleton_iff_inner_right.mp z.2⟩
  left_inv y := Subtype.ext (U.symm_apply_apply y.1)
  right_inv z := Subtype.ext (U.apply_symm_apply z.1)
  map_add' y₁ y₂ := Subtype.ext (U.map_add y₁.1 y₂.1)
  map_smul' c y := Subtype.ext (U.map_smul c y.1)
  norm_map' y := U.norm_map y.1

private lemma sphereHomeomorph_eq_sphereEquiv (U : E3 ≃ₗᵢ[ℝ] E3) :
    (U.sphereHomeomorph 1 : S2 → S2) = U.sphereEquiv 1 :=
  funext fun x ↦ Subtype.ext (by simp)

/-- Extended-real unoriented kinematic integral over affine lines in `ℝ³`, normalized by `1 / 2`
so unoriented lines carry density `(1 / 2) dσ(u) dy`. -/
def lineLIntegral3D (f : AffineSubspace ℝ E3 → ℝ≥0∞) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∫⁻ u : S2, ∫⁻ y : (ℝ ∙ (u : E3))ᗮ,
    f (lineSubspace3D u (y : E3)) ∂volume ∂(volume : Measure E3).toSphere

/-- Definitional unfolding of `IntegralGeometry.lineLIntegral3D`. -/
theorem lineLIntegral3D_def (f : AffineSubspace ℝ E3 → ℝ≥0∞) :
    lineLIntegral3D f = (1 / 2 : ℝ≥0∞) * ∫⁻ u : S2, ∫⁻ y : (ℝ ∙ (u : E3))ᗮ,
      f (lineSubspace3D u (y : E3)) ∂volume ∂(volume : Measure E3).toSphere := by
  unfold lineLIntegral3D; rfl

/-- Real-valued unoriented kinematic integral over affine lines in `ℝ³`, normalized by `1 / 2`. -/
def lineIntegral3D (f : AffineSubspace ℝ E3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ u : S2, ∫ y : (ℝ ∙ (u : E3))ᗮ,
    f (lineSubspace3D u (y : E3)) ∂volume ∂(volume : Measure E3).toSphere

/-- Definitional unfolding of `IntegralGeometry.lineIntegral3D`. -/
theorem lineIntegral3D_def (f : AffineSubspace ℝ E3 → ℝ) :
    lineIntegral3D f = (1 / 2 : ℝ) * ∫ u : S2, ∫ y : (ℝ ∙ (u : E3))ᗮ,
      f (lineSubspace3D u (y : E3)) ∂volume ∂(volume : Measure E3).toSphere := by
  unfold lineIntegral3D; rfl

/-- Extended-real unoriented kinematic integral over affine planes in `ℝ³`, normalized by `1 / 2`
so unoriented planes carry density `(1 / 2) dσ(v) dt`. -/
def planeLIntegral3D (f : AffineSubspace ℝ E3 → ℝ≥0∞) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * ∫⁻ v : S2, ∫⁻ t : ℝ,
    f (planeSubspace3D v t) ∂volume ∂(volume : Measure E3).toSphere

/-- Definitional unfolding of `IntegralGeometry.planeLIntegral3D`. -/
theorem planeLIntegral3D_def (f : AffineSubspace ℝ E3 → ℝ≥0∞) :
    planeLIntegral3D f = (1 / 2 : ℝ≥0∞) * ∫⁻ v : S2, ∫⁻ t : ℝ,
      f (planeSubspace3D v t) ∂volume ∂(volume : Measure E3).toSphere := by
  unfold planeLIntegral3D; rfl

/-- Real-valued unoriented kinematic integral over affine planes in `ℝ³`, normalized by `1 / 2`. -/
def planeIntegral3D (f : AffineSubspace ℝ E3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∫ v : S2, ∫ t : ℝ,
    f (planeSubspace3D v t) ∂volume ∂(volume : Measure E3).toSphere

/-- Definitional unfolding of `IntegralGeometry.planeIntegral3D`. -/
theorem planeIntegral3D_def (f : AffineSubspace ℝ E3 → ℝ) :
    planeIntegral3D f = (1 / 2 : ℝ) * ∫ v : S2, ∫ t : ℝ,
      f (planeSubspace3D v t) ∂volume ∂(volume : Measure E3).toSphere := by
  unfold planeIntegral3D; rfl

@[simp]
theorem lineLIntegral3D_zero : lineLIntegral3D (0 : AffineSubspace ℝ E3 → ℝ≥0∞) = 0 := by
  simp [lineLIntegral3D_def]

@[simp]
theorem lineIntegral3D_zero : lineIntegral3D (0 : AffineSubspace ℝ E3 → ℝ) = 0 := by
  simp [lineIntegral3D_def]

@[simp]
theorem planeLIntegral3D_zero : planeLIntegral3D (0 : AffineSubspace ℝ E3 → ℝ≥0∞) = 0 := by
  simp [planeLIntegral3D_def]

@[simp]
theorem planeIntegral3D_zero : planeIntegral3D (0 : AffineSubspace ℝ E3 → ℝ) = 0 := by
  simp [planeIntegral3D_def]

/-- Monotonicity of `lineLIntegral3D`. -/
theorem lineLIntegral3D_mono {f g : AffineSubspace ℝ E3 → ℝ≥0∞} (h : ∀ G, f G ≤ g G) :
    lineLIntegral3D f ≤ lineLIntegral3D g := by
  rw [lineLIntegral3D_def, lineLIntegral3D_def]
  gcongr with u y
  exact h _

/-- Monotonicity of `planeLIntegral3D`. -/
theorem planeLIntegral3D_mono {f g : AffineSubspace ℝ E3 → ℝ≥0∞} (h : ∀ E, f E ≤ g E) :
    planeLIntegral3D f ≤ planeLIntegral3D g := by
  rw [planeLIntegral3D_def, planeLIntegral3D_def]
  gcongr with v t
  exact h _

/-- Constant scalar multiplication for `lineLIntegral3D`. -/
theorem lineLIntegral3D_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (f : AffineSubspace ℝ E3 → ℝ≥0∞) :
    lineLIntegral3D (fun G ↦ c * f G) = c * lineLIntegral3D f := by
  simp_rw [lineLIntegral3D_def]
  rw [lintegral_congr (fun u ↦ lintegral_const_mul' c _ hc), lintegral_const_mul' c _ hc]
  ring

/-- Constant scalar multiplication for `planeLIntegral3D`. -/
theorem planeLIntegral3D_const_mul {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (f : AffineSubspace ℝ E3 → ℝ≥0∞) :
    planeLIntegral3D (fun E ↦ c * f E) = c * planeLIntegral3D f := by
  simp_rw [planeLIntegral3D_def]
  rw [lintegral_congr (fun v ↦ lintegral_const_mul' c _ hc), lintegral_const_mul' c _ hc]
  ring

/-- Nonnegativity of `lineIntegral3D` for pointwise nonnegative integrands. -/
theorem lineIntegral3D_nonneg {f : AffineSubspace ℝ E3 → ℝ} (hf : ∀ G, 0 ≤ f G) :
    0 ≤ lineIntegral3D f := by
  rw [lineIntegral3D_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun u ↦ integral_nonneg fun y ↦ hf _)

/-- Nonnegativity of `planeIntegral3D` for pointwise nonnegative integrands. -/
theorem planeIntegral3D_nonneg {f : AffineSubspace ℝ E3 → ℝ} (hf : ∀ E, 0 ≤ f E) :
    0 ≤ planeIntegral3D f := by
  rw [planeIntegral3D_def]
  exact mul_nonneg (by norm_num) (integral_nonneg fun v ↦ integral_nonneg fun t ↦ hf _)

/-- Constant scalar multiplication for `lineIntegral3D`. -/
theorem lineIntegral3D_const_mul (c : ℝ) (f : AffineSubspace ℝ E3 → ℝ) :
    lineIntegral3D (fun G ↦ c * f G) = c * lineIntegral3D f := by
  simp_rw [lineIntegral3D_def, integral_const_mul]
  ring

/-- Constant scalar multiplication for `planeIntegral3D`. -/
theorem planeIntegral3D_const_mul (c : ℝ) (f : AffineSubspace ℝ E3 → ℝ) :
    planeIntegral3D (fun E ↦ c * f E) = c * planeIntegral3D f := by
  simp_rw [planeIntegral3D_def, integral_const_mul]
  ring

/-- Translation invariance of `lineLIntegral3D`. -/
theorem lineLIntegral3D_vadd (a : E3) (f : AffineSubspace ℝ E3 → ℝ≥0∞) :
    lineLIntegral3D (fun G ↦ f (a +ᵥ G)) = lineLIntegral3D f := by
  rw [lineLIntegral3D_def, lineLIntegral3D_def]
  congr 1
  refine lintegral_congr fun u ↦ ?_
  let p₀ : (ℝ ∙ (u : E3))ᗮ := ⟨(ℝ ∙ (u : E3))ᗮ.starProjection a,
    Submodule.starProjection_apply_mem _ a⟩
  have hshift : (fun y : (ℝ ∙ (u : E3))ᗮ ↦ f (a +ᵥ lineSubspace3D u (y : E3))) =
      fun y : (ℝ ∙ (u : E3))ᗮ ↦ f (lineSubspace3D u ((p₀ + y : (ℝ ∙ (u : E3))ᗮ) : E3)) := by
    funext y
    rw [lineSubspace3D_vadd]
    have horth := lineSubspace3D_starProjection_orth u (a + (y : E3))
    have hproj :
        (ℝ ∙ (u : E3))ᗮ.starProjection (a + (y : E3)) = ((p₀ + y : (ℝ ∙ (u : E3))ᗮ) : E3) := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr y.2]
      rfl
    rw [← horth, hproj]
  rw [hshift]
  exact lintegral_add_left_eq_self (fun y : (ℝ ∙ (u : E3))ᗮ ↦ f (lineSubspace3D u (y : E3))) p₀

/-- Translation invariance of `lineIntegral3D`. -/
theorem lineIntegral3D_vadd (a : E3) (f : AffineSubspace ℝ E3 → ℝ) :
    lineIntegral3D (fun G ↦ f (a +ᵥ G)) = lineIntegral3D f := by
  rw [lineIntegral3D_def, lineIntegral3D_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  let p₀ : (ℝ ∙ (u : E3))ᗮ := ⟨(ℝ ∙ (u : E3))ᗮ.starProjection a,
    Submodule.starProjection_apply_mem _ a⟩
  have hshift (y : (ℝ ∙ (u : E3))ᗮ) :
      f (a +ᵥ lineSubspace3D u (y : E3)) =
        f (lineSubspace3D u ((p₀ + y : (ℝ ∙ (u : E3))ᗮ) : E3)) := by
    rw [lineSubspace3D_vadd]
    have horth := lineSubspace3D_starProjection_orth u (a + (y : E3))
    have hproj :
        (ℝ ∙ (u : E3))ᗮ.starProjection (a + (y : E3)) = ((p₀ + y : (ℝ ∙ (u : E3))ᗮ) : E3) := by
      rw [map_add, Submodule.starProjection_eq_self_iff.mpr y.2]
      rfl
    rw [← horth, hproj]
  simp_rw [hshift]
  exact integral_add_left_eq_self (fun y : (ℝ ∙ (u : E3))ᗮ ↦ f (lineSubspace3D u (y : E3))) p₀

/-- Linear-isometry invariance of `lineLIntegral3D`. -/
theorem lineLIntegral3D_map_linearIsometryEquiv (U : E3 ≃ₗᵢ[ℝ] E3)
    (f : AffineSubspace ℝ E3 → ℝ≥0∞) :
    lineLIntegral3D (fun G ↦ f (G.map U.toLinearMap.toAffineMap)) = lineLIntegral3D f := by
  rw [lineLIntegral3D_def, lineLIntegral3D_def]
  congr 1
  let eS : S2 ≃ᵐ S2 := (U.sphereHomeomorph 1).toMeasurableEquiv
  have heS_eq : (eS : S2 → S2) = U.sphereEquiv 1 := sphereHomeomorph_eq_sphereEquiv U
  have hS : MeasurePreserving eS (volume : Measure E3).toSphere (volume : Measure E3).toSphere :=
    heS_eq ▸ InnerProductGeometry.measurePreserving_sphereEquiv_toSphere_volume U
  rw [← hS.lintegral_comp_emb eS.measurableEmbedding
    (fun u' : S2 ↦ ∫⁻ y' : (ℝ ∙ (u' : E3))ᗮ, f (lineSubspace3D u' (y' : E3)))]
  refine lintegral_congr fun u ↦ ?_
  let eW := orthComplEquiv U u
  have hW : MeasurePreserving eW.toMeasurableEquiv volume volume := eW.measurePreserving
  have heu : eS u = U.sphereEquiv 1 u := congrFun heS_eq u
  calc ∫⁻ y : (ℝ ∙ (u : E3))ᗮ, f ((lineSubspace3D u (y : E3)).map U.toLinearMap.toAffineMap)
      = ∫⁻ y : (ℝ ∙ (u : E3))ᗮ, f (lineSubspace3D (U.sphereEquiv 1 u) (U (y : E3))) := by
          refine lintegral_congr fun y ↦ ?_
          exact congrArg f (lineSubspace3D_map_linearIsometryEquiv U u (y : E3))
    _ = ∫⁻ y' : (ℝ ∙ (U.sphereEquiv 1 u : E3))ᗮ,
          f (lineSubspace3D (U.sphereEquiv 1 u) (y' : E3)) := by
          rw [← hW.lintegral_comp_emb eW.toMeasurableEquiv.measurableEmbedding
            (fun y' ↦ f (lineSubspace3D (U.sphereEquiv 1 u) (y' : E3)))]
          rfl
    _ = ∫⁻ y' : (ℝ ∙ (eS u : E3))ᗮ, f (lineSubspace3D (eS u) (y' : E3)) := by
          rw [heu]

/-- Linear-isometry invariance of `lineIntegral3D`. -/
theorem lineIntegral3D_map_linearIsometryEquiv (U : E3 ≃ₗᵢ[ℝ] E3)
    (f : AffineSubspace ℝ E3 → ℝ) :
    lineIntegral3D (fun G ↦ f (G.map U.toLinearMap.toAffineMap)) = lineIntegral3D f := by
  rw [lineIntegral3D_def, lineIntegral3D_def]
  congr 1
  let eS : S2 ≃ᵐ S2 := (U.sphereHomeomorph 1).toMeasurableEquiv
  have heS_eq : (eS : S2 → S2) = U.sphereEquiv 1 := sphereHomeomorph_eq_sphereEquiv U
  have hS : MeasurePreserving eS (volume : Measure E3).toSphere (volume : Measure E3).toSphere :=
    heS_eq ▸ InnerProductGeometry.measurePreserving_sphereEquiv_toSphere_volume U
  rw [← hS.integral_comp'
    (g := fun u' : S2 ↦ ∫ y' : (ℝ ∙ (u' : E3))ᗮ, f (lineSubspace3D u' (y' : E3)))]
  refine integral_congr_ae (ae_of_all _ fun u ↦ ?_)
  let eW := orthComplEquiv U u
  have hW : MeasurePreserving eW.toMeasurableEquiv volume volume := eW.measurePreserving
  have heu : eS u = U.sphereEquiv 1 u := congrFun heS_eq u
  calc ∫ y : (ℝ ∙ (u : E3))ᗮ, f ((lineSubspace3D u (y : E3)).map U.toLinearMap.toAffineMap)
      = ∫ y : (ℝ ∙ (u : E3))ᗮ, f (lineSubspace3D (U.sphereEquiv 1 u) (U (y : E3))) := by
          refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
          exact congrArg f (lineSubspace3D_map_linearIsometryEquiv U u (y : E3))
    _ = ∫ y' : (ℝ ∙ (U.sphereEquiv 1 u : E3))ᗮ,
          f (lineSubspace3D (U.sphereEquiv 1 u) (y' : E3)) := by
          rw [← hW.integral_comp'
            (g := fun y' ↦ f (lineSubspace3D (U.sphereEquiv 1 u) (y' : E3)))]
          rfl
    _ = ∫ y' : (ℝ ∙ (eS u : E3))ᗮ, f (lineSubspace3D (eS u) (y' : E3)) := by
          rw [heu]

/-- Translation invariance of `planeLIntegral3D`. -/
theorem planeLIntegral3D_vadd (a : E3) (f : AffineSubspace ℝ E3 → ℝ≥0∞) :
    planeLIntegral3D (fun E ↦ f (a +ᵥ E)) = planeLIntegral3D f := by
  rw [planeLIntegral3D_def, planeLIntegral3D_def]
  congr 1
  refine lintegral_congr fun v ↦ ?_
  simp_rw [planeSubspace3D_vadd]
  exact lintegral_add_right_eq_self (fun t : ℝ ↦ f (planeSubspace3D v t)) ⟪(v : E3), a⟫_ℝ

/-- Translation invariance of `planeIntegral3D`. -/
theorem planeIntegral3D_vadd (a : E3) (f : AffineSubspace ℝ E3 → ℝ) :
    planeIntegral3D (fun E ↦ f (a +ᵥ E)) = planeIntegral3D f := by
  rw [planeIntegral3D_def, planeIntegral3D_def]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  simp_rw [planeSubspace3D_vadd]
  exact integral_add_right_eq_self (fun t : ℝ ↦ f (planeSubspace3D v t)) ⟪(v : E3), a⟫_ℝ

/-- Linear-isometry invariance of `planeLIntegral3D`. -/
theorem planeLIntegral3D_map_linearIsometryEquiv (U : E3 ≃ₗᵢ[ℝ] E3)
    (f : AffineSubspace ℝ E3 → ℝ≥0∞) :
    planeLIntegral3D (fun E ↦ f (E.map U.toLinearMap.toAffineMap)) = planeLIntegral3D f := by
  rw [planeLIntegral3D_def, planeLIntegral3D_def]
  congr 1
  let eS : S2 ≃ᵐ S2 := (U.sphereHomeomorph 1).toMeasurableEquiv
  have heS_eq : (eS : S2 → S2) = U.sphereEquiv 1 := sphereHomeomorph_eq_sphereEquiv U
  have hS : MeasurePreserving eS (volume : Measure E3).toSphere (volume : Measure E3).toSphere :=
    heS_eq ▸ InnerProductGeometry.measurePreserving_sphereEquiv_toSphere_volume U
  rw [← hS.lintegral_comp_emb eS.measurableEmbedding
    (fun v' : S2 ↦ ∫⁻ t : ℝ, f (planeSubspace3D v' t))]
  refine lintegral_congr fun v ↦ ?_
  have hev : eS v = U.sphereEquiv 1 v := congrFun heS_eq v
  rw [hev]
  refine lintegral_congr fun t ↦ ?_
  exact congrArg f (planeSubspace3D_map_linearIsometryEquiv U v t)

/-- Linear-isometry invariance of `planeIntegral3D`. -/
theorem planeIntegral3D_map_linearIsometryEquiv (U : E3 ≃ₗᵢ[ℝ] E3)
    (f : AffineSubspace ℝ E3 → ℝ) :
    planeIntegral3D (fun E ↦ f (E.map U.toLinearMap.toAffineMap)) = planeIntegral3D f := by
  rw [planeIntegral3D_def, planeIntegral3D_def]
  congr 1
  let eS : S2 ≃ᵐ S2 := (U.sphereHomeomorph 1).toMeasurableEquiv
  have heS_eq : (eS : S2 → S2) = U.sphereEquiv 1 := sphereHomeomorph_eq_sphereEquiv U
  have hS : MeasurePreserving eS (volume : Measure E3).toSphere (volume : Measure E3).toSphere :=
    heS_eq ▸ InnerProductGeometry.measurePreserving_sphereEquiv_toSphere_volume U
  rw [← hS.integral_comp' (g := fun v' : S2 ↦ ∫ t : ℝ, f (planeSubspace3D v' t))]
  refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
  dsimp only
  have hev : eS v = U.sphereEquiv 1 v := congrFun heS_eq v
  rw [hev]
  refine integral_congr_ae (ae_of_all _ fun t ↦ ?_)
  exact congrArg f (planeSubspace3D_map_linearIsometryEquiv U v t)

/-- Two-dimensional Crofton perimeter of a subset `S ⊆ E3` on a `2`-dimensional affine subspace
`E : AffineSubspace ℝ E3` (returning `0` when `E` is empty or `finrank ℝ E.direction ≠ 2`). -/
def croftonPerimeter2D (E : AffineSubspace ℝ E3) (S : Set E3) : ℝ := by
  classical
  exact if h : Nonempty E ∧ Module.finrank ℝ E.direction = 2 then
    let p₀ : E3 := ((Classical.choice h.1 : E) : E3)
    let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E.direction :=
      ((stdOrthonormalBasis ℝ E.direction).reindex (finCongr h.2)).repr.symm
    croftonPerimeter {x : EuclideanSpace ℝ (Fin 2) | p₀ + (e x : E3) ∈ S}
  else 0

/-- Definitional unfolding of `IntegralGeometry.croftonPerimeter2D`. -/
theorem croftonPerimeter2D_def (E : AffineSubspace ℝ E3) (S : Set E3) :
    croftonPerimeter2D E S = by
      classical
      exact if h : Nonempty E ∧ Module.finrank ℝ E.direction = 2 then
        let p₀ : E3 := ((Classical.choice h.1 : E) : E3)
        let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E.direction :=
          ((stdOrthonormalBasis ℝ E.direction).reindex (finCongr h.2)).repr.symm
        croftonPerimeter {x : EuclideanSpace ℝ (Fin 2) | p₀ + (e x : E3) ∈ S}
      else 0 := by
  unfold croftonPerimeter2D; rfl

@[simp]
theorem croftonPerimeter2D_empty (E : AffineSubspace ℝ E3) :
    croftonPerimeter2D E ∅ = 0 := by
  classical
  rw [croftonPerimeter2D_def]
  split_ifs with h
  · simp [croftonPerimeter_empty]
  · rfl

/-- Chart-independence of `croftonPerimeter2D` on two-dimensional convex-ring slices. -/
theorem croftonPerimeter2D_eq_croftonPerimeter_of_isConvexRing2D
    {E : AffineSubspace ℝ E3} {S : Set E3} {p₀ : E3} (hp₀ : p₀ ∈ E)
    (e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E.direction)
    (hcr : IsConvexRing2D {x : EuclideanSpace ℝ (Fin 2) | p₀ + (e x : E3) ∈ S}) :
    croftonPerimeter2D E S =
      croftonPerimeter {x : EuclideanSpace ℝ (Fin 2) | p₀ + (e x : E3) ∈ S} := by
  classical
  have hne : Nonempty E := ⟨⟨p₀, hp₀⟩⟩
  have hfin : Module.finrank ℝ E.direction = 2 := by
    rw [← e.toLinearEquiv.finrank_eq, finrank_euclideanSpace_fin]
  have h : Nonempty E ∧ Module.finrank ℝ E.direction = 2 := ⟨hne, hfin⟩
  rw [croftonPerimeter2D_def, dite_eq_left_of_eq_true (eq_true h)]
  let p₁ : E := Classical.choice h.1
  let e₁ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E.direction :=
    ((stdOrthonormalBasis ℝ E.direction).reindex (finCongr h.2)).repr.symm
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) := e.trans e₁.symm
  let d : E.direction := ⟨p₀ - (p₁ : E3),
    (AffineSubspace.vsub_right_mem_direction_iff_mem p₁.2 p₀).mpr hp₀⟩
  let ψ : EuclideanSpace ℝ (Fin 2) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    L.toAffineIsometryEquiv.trans
      (AffineIsometryEquiv.constVAdd ℝ (EuclideanSpace ℝ (Fin 2)) (e₁.symm d))
  have hψ_apply : ∀ x, ψ x = e₁.symm d + e₁.symm (e x) := fun x ↦ by
    change e₁.symm d +ᵥ e₁.symm (e x) = _
    rw [vadd_eq_add]
  have himg : {x : EuclideanSpace ℝ (Fin 2) | (p₁ : E3) + (e₁ x : E3) ∈ S} =
      ψ '' {x : EuclideanSpace ℝ (Fin 2) | p₀ + (e x : E3) ∈ S} := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro hy
      let yd : E.direction := ⟨(p₁ : E3) - p₀,
        (AffineSubspace.vsub_right_mem_direction_iff_mem hp₀ (p₁ : E3)).mpr p₁.2⟩
      refine ⟨e.symm yd + L.symm y, ?_, ?_⟩
      · have hsum : p₀ + (e (e.symm yd + L.symm y) : E3) = (p₁ : E3) + (e₁ y : E3) := by
          have h1 : (e (e.symm yd) : E3) = (p₁ : E3) - p₀ := by simp [yd]
          have h2 : (e (L.symm y) : E3) = (e₁ y : E3) := by simp [L]
          rw [map_add, Submodule.coe_add, h1, h2]
          abel
        rwa [hsum]
      · rw [hψ_apply, map_add, e.apply_symm_apply, map_add]
        have hdd : d + yd = 0 := Subtype.ext (by dsimp [d, yd]; abel)
        have hLy : e₁.symm (e (L.symm y)) = y := by
          change L (L.symm y) = y
          exact L.apply_symm_apply y
        rw [hLy, ← add_assoc, ← map_add, hdd, map_zero, zero_add]
    · rintro ⟨x, hx, rfl⟩
      have hsum : (p₁ : E3) + (e₁ (ψ x) : E3) = p₀ + (e x : E3) := by
        rw [hψ_apply, map_add, Submodule.coe_add, e₁.apply_symm_apply, e₁.apply_symm_apply]
        dsimp [d]
        abel
      rwa [hsum]
  dsimp only
  rw [himg]
  exact croftonPerimeter_image_affineIsometryEquiv hcr ψ

/-- Nonnegativity of `croftonPerimeter2D` for closed ambient subsets. -/
theorem croftonPerimeter2D_nonneg_of_isClosed {E : AffineSubspace ℝ E3} {S : Set E3}
    (hS : IsClosed S) : 0 ≤ croftonPerimeter2D E S := by
  classical
  rw [croftonPerimeter2D_def]
  split_ifs with h
  · refine croftonPerimeter_nonneg_of_isClosed (hS.preimage ?_)
    let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] E.direction :=
      ((stdOrthonormalBasis ℝ E.direction).reindex (finCongr h.2)).repr.symm
    exact continuous_const.add (continuous_subtype_val.comp e.continuous)
  · exact le_rfl

/-- Intersecting `S` with the carrier of `E` leaves `croftonPerimeter2D E S` unchanged. -/
theorem croftonPerimeter2D_inter_self (E : AffineSubspace ℝ E3) (S : Set E3) :
    croftonPerimeter2D E (S ∩ (E : Set E3)) = croftonPerimeter2D E S := by
  classical
  rw [croftonPerimeter2D_def, croftonPerimeter2D_def]
  split_ifs with h
  · refine congrArg croftonPerimeter ?_
    ext x
    have hmem : ((Classical.choice h.1 : E) : E3) +
        ((((stdOrthonormalBasis ℝ E.direction).reindex (finCongr h.2)).repr.symm x :
          E.direction) : E3) ∈ (E : Set E3) := by
      have hp := (Classical.choice h.1).2
      have hv := ((((stdOrthonormalBasis ℝ E.direction).reindex (finCongr h.2)).repr.symm x :
        E.direction)).2
      rw [add_comm]
      exact E.vadd_mem_of_mem_direction hv hp
    exact ⟨fun hx ↦ hx.1, fun hx ↦ ⟨hx, SetLike.mem_coe.mp hmem⟩⟩
  · rfl

/-- Concrete evaluation of `croftonPerimeter2D` on an equatorial plane through the origin slicing a
closed ball `Metric.closedBall 0 r` (`0 ≤ r`), giving perimeter `2 * π * r`. -/
theorem croftonPerimeter2D_planeSubspace3D_zero_closedBall (v : S2) {r : ℝ} (hr : 0 ≤ r) :
    croftonPerimeter2D (planeSubspace3D v 0) (Metric.closedBall (0 : E3) r) =
      2 * Real.pi * r := by
  have hp₀ : (0 : E3) ∈ planeSubspace3D v 0 := by simp
  have hfin := finrank_direction_planeSubspace3D v 0
  let e : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] (planeSubspace3D v 0).direction :=
    ((stdOrthonormalBasis ℝ (planeSubspace3D v 0).direction).reindex (finCongr hfin)).repr.symm
  have hset : {x : EuclideanSpace ℝ (Fin 2) | (0 : E3) + (e x : E3) ∈ Metric.closedBall 0 r} =
      Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) r := by
    ext x
    simp only [Set.mem_ofPred_eq, zero_add, mem_closedBall_zero_iff]
    change ‖(e x : (planeSubspace3D v 0).direction)‖ ≤ r ↔ ‖x‖ ≤ r
    rw [e.norm_map]
  have hcr : IsConvexRing2D
      {x : EuclideanSpace ℝ (Fin 2) | (0 : E3) + (e x : E3) ∈ Metric.closedBall 0 r} := by
    rw [hset]
    exact isConvexRing_of_isCompact_convex (isCompact_closedBall 0 r) (convex_closedBall 0 r)
  rw [croftonPerimeter2D_eq_croftonPerimeter_of_isConvexRing2D hp₀ e hcr, hset,
    croftonPerimeter_closedBall 0 hr]

end KinematicIntegrals

end IntegralGeometry

end
