module

public import PaperLib.Geometry.Euclidean.DirectionalCone
public import PaperLib.Geometry.Euclidean.Ellipse

/-!
# Planar Sections of Circular Cones

Elliptic intersection geometry of closed directional cones `directionalCone A u γ` and affine
hyperplanes `{x : V | ⟪x - B, n⟫_ℝ = 0}` in real inner product spaces and three-dimensional
Euclidean spaces.

## Main declarations

- `EuclideanGeometry.directionalConeBoundary`, `EuclideanGeometry.conePlaneSection`,
  `EuclideanGeometry.conePlaneSectionBoundary`: cone boundary and cone-plane section loci with
  `_def` / `@[simp, grind =]` APIs, normal-sign invariance, closedness, and convexity.
- `EuclideanGeometry.coneSectionFarVertexDist`, `EuclideanGeometry.coneSectionNearVertexDist`,
  `EuclideanGeometry.coneSectionCenterOffset`, `EuclideanGeometry.coneSectionSemiMajor`,
  `EuclideanGeometry.coneSectionEccentricity`, `EuclideanGeometry.coneSectionSemiMinor`: vertex
  distances, center offset, semi-major axis, eccentricity, and semi-minor axis, with trigonometric
  identities, positivity, and strict inequalities.
- `EuclideanGeometry.planeEmbed`, `EuclideanGeometry.planeCoord`: affine planar isometric
  parametrization and coordinate projection relative to an orthonormal pair `(e₁, e₂)`.
- `EuclideanGeometry.mem_directionalCone_planeEmbed_iff`,
  `EuclideanGeometry.mem_directionalCone_add_smul_iff`,
  `EuclideanGeometry.mem_directionalConeBoundary_planeEmbed_iff`,
  `EuclideanGeometry.mem_directionalConeBoundary_add_smul_iff`,
  `EuclideanGeometry.preimage_planeEmbed_conePlaneSection`,
  `EuclideanGeometry.preimage_planeEmbed_conePlaneSectionBoundary`: exact equivalence between a
  tilted cone section and `axisEllipse` / `axisEllipseBoundary`.
- `EuclideanGeometry.exists_orthonormalBasis_conePlaneSection`,
  `EuclideanGeometry.image_planeEmbed_conePlaneSection`,
  `EuclideanGeometry.image_planeCoord_conePlaneSection`,
  `EuclideanGeometry.image_planeEmbed_conePlaneSectionBoundary`,
  `EuclideanGeometry.measureReal_preimage_conePlaneSection`,
  `EuclideanGeometry.measureReal_preimage_conePlaneSection_of_normal`,
  `EuclideanGeometry.isCompact_conePlaneSection`,
  `EuclideanGeometry.exists_orthonormalBasis_conePlaneSection_euclideanSpace_fin_three`: 3D
  adapted orthonormal frame existence, plane-to-ellipse bijection, area `π * α * β`, and
  compactness.
- `EuclideanGeometry.conePlaneSection_parameters_witness`,
  `EuclideanGeometry.conePlaneSection_membership_witness`,
  `EuclideanGeometry.conePlaneSection_circular_witness`: concrete non-degenerate witnesses on
  `EuclideanSpace ℝ (Fin 3)`.
-/

public section

open MeasureTheory Set
open scoped Real InnerProductSpace

namespace EuclideanGeometry

private lemma inner_self_eq_one {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x : V} (hx : ‖x‖ = 1) : ⟪x, x⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, hx, one_pow]

private lemma norm_sq_fin_two (q : EuclideanSpace ℝ (Fin 2)) : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs]

private lemma norm_sq_smul_add_smul {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hxy : ⟪x, y⟫_ℝ = 0) (a b : ℝ) :
    ‖a • x + b • y‖ ^ 2 = a ^ 2 + b ^ 2 := by
  rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hx, hy, mul_one,
    mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hxy]; ring

private lemma sin_pos_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.sin θ :=
  Real.sin_pos_of_pos_of_lt_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])

private lemma sin_nonneg_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) : 0 ≤ Real.sin θ :=
  Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 (by linarith [Real.pi_pos, hθ.2])

private lemma cos_pos_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩

private lemma cos_pos_Ico {θ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) : 0 < Real.cos θ :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1], hθ.2⟩

/-! ### Cone Boundaries and Cone-Plane Sections -/

section ConePlaneSets

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Lateral boundary `{x : V | ‖x - p‖ * Real.cos θ = ⟪u, x - p⟫_ℝ}` of `directionalCone`. -/
def directionalConeBoundary (p u : V) (θ : ℝ) : Set V :=
  {x : V | ‖x - p‖ * Real.cos θ = ⟪u, x - p⟫_ℝ}

/-- Definitional unfolding of `EuclideanGeometry.directionalConeBoundary`. -/
theorem directionalConeBoundary_def (p u : V) (θ : ℝ) :
    directionalConeBoundary p u θ = {x : V | ‖x - p‖ * Real.cos θ = ⟪u, x - p⟫_ℝ} := by rfl

/-- Membership characterization of `EuclideanGeometry.directionalConeBoundary`. -/
@[simp, grind =]
theorem mem_directionalConeBoundary_iff {p u : V} {θ : ℝ} {x : V} :
    x ∈ directionalConeBoundary p u θ ↔ ‖x - p‖ * Real.cos θ = ⟪u, x - p⟫_ℝ := by rfl

/-- The boundary `directionalConeBoundary p u θ` is contained in `directionalCone p u θ`. -/
theorem directionalConeBoundary_subset_directionalCone (p u : V) (θ : ℝ) :
    directionalConeBoundary p u θ ⊆ directionalCone p u θ :=
  fun _ hx ↦ mem_directionalCone_iff.mpr (le_of_eq (mem_directionalConeBoundary_iff.mp hx))

/-- The apex `p` belongs to `directionalConeBoundary p u θ`. -/
@[grind .]
theorem self_mem_directionalConeBoundary (p u : V) (θ : ℝ) :
    p ∈ directionalConeBoundary p u θ := by simp

/-- Every directional cone boundary is topologically closed. -/
theorem isClosed_directionalConeBoundary (p u : V) (θ : ℝ) :
    IsClosed (directionalConeBoundary p u θ) := isClosed_eq (by fun_prop) (by fun_prop)

/-- Nonnegative ray dilation about `p` preserves `directionalConeBoundary p u θ`. -/
theorem add_smul_sub_mem_directionalConeBoundary {p u x : V} {θ t : ℝ}
    (hx : x ∈ directionalConeBoundary p u θ) (ht : 0 ≤ t) :
    p + t • (x - p) ∈ directionalConeBoundary p u θ := by
  rw [mem_directionalConeBoundary_iff] at hx ⊢
  rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht, mul_assoc, real_inner_smul_right, hx]

/-- For unit `u` and `θ ∈ (0, π / 2)`, `‖v‖ * Real.cos θ = ⟪u, v⟫_ℝ` iff
`‖orthComplProj u v‖ = Real.tan θ * ⟪u, v⟫_ℝ`. -/
theorem norm_mul_cos_eq_inner_iff {u : V} (hu : ‖u‖ = 1) {θ : ℝ}
    (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2)) (v : V) :
    ‖v‖ * Real.cos θ = ⟪u, v⟫_ℝ ↔ ‖orthComplProj u v‖ = Real.tan θ * ⟪u, v⟫_ℝ := by
  have hle := norm_mul_cos_le_inner_iff hu hθ v
  have hlt := norm_mul_cos_lt_inner_iff_norm_orthComplProj_lt hu hθ v
  exact ⟨fun h ↦ le_antisymm (hle.mp h.le) (not_lt.mp fun hc ↦ (hlt.mpr hc).ne h),
    fun h ↦ le_antisymm (hle.mpr h.le) (not_lt.mp fun hc ↦ (hlt.mp hc).ne h)⟩

/-- Intersection of `directionalCone A u γ` with `{x : V | ⟪x - B, n⟫_ℝ = 0}`. -/
def conePlaneSection (A u : V) (γ : ℝ) (B n : V) : Set V :=
  directionalCone A u γ ∩ {x : V | ⟪x - B, n⟫_ℝ = 0}

/-- Definitional unfolding of `EuclideanGeometry.conePlaneSection`. -/
theorem conePlaneSection_def (A u : V) (γ : ℝ) (B n : V) :
    conePlaneSection A u γ B n = directionalCone A u γ ∩ {x : V | ⟪x - B, n⟫_ℝ = 0} := by rfl

/-- Membership characterization of `EuclideanGeometry.conePlaneSection`. -/
@[simp, grind =]
theorem mem_conePlaneSection_iff {A u : V} {γ : ℝ} {B n x : V} :
    x ∈ conePlaneSection A u γ B n ↔ x ∈ directionalCone A u γ ∧ ⟪x - B, n⟫_ℝ = 0 := by rfl

/-- Reversing the normal `n` preserves `conePlaneSection A u γ B n`. -/
@[simp, grind =]
theorem conePlaneSection_neg_normal (A u : V) (γ : ℝ) (B n : V) :
    conePlaneSection A u γ B (-n) = conePlaneSection A u γ B n := by ext x; simp

/-- Every cone-plane section `conePlaneSection A u γ B n` is topologically closed. -/
theorem isClosed_conePlaneSection (A u : V) (γ : ℝ) (B n : V) :
    IsClosed (conePlaneSection A u γ B n) :=
  (isClosed_directionalCone A u γ).inter (isClosed_eq (by fun_prop) continuous_const)

/-- For `γ ∈ [0, π / 2]`, `conePlaneSection A u γ B n` is convex over `ℝ`. -/
theorem convex_conePlaneSection (A u : V) {γ : ℝ} (hγ : γ ∈ Set.Icc 0 (Real.pi / 2))
    (B n : V) : Convex ℝ (conePlaneSection A u γ B n) := by
  refine (convex_directionalCone A u hγ).inter ?_
  intro x hx y hy a b _ _ hab
  have hsub : a • x + b • y - B = a • (x - B) + b • (y - B) := by
    calc a • x + b • y - B = a • x + b • y - (a + b) • B := by rw [hab, one_smul]
      _ = a • (x - B) + b • (y - B) := by rw [add_smul, smul_sub, smul_sub]; abel
  rw [Set.mem_ofPred_eq, hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx, hy,
    mul_zero, mul_zero, add_zero]

/-- Boundary curve `directionalConeBoundary A u γ ∩ {x : V | ⟪x - B, n⟫_ℝ = 0}`. -/
def conePlaneSectionBoundary (A u : V) (γ : ℝ) (B n : V) : Set V :=
  directionalConeBoundary A u γ ∩ {x : V | ⟪x - B, n⟫_ℝ = 0}

/-- Definitional unfolding of `EuclideanGeometry.conePlaneSectionBoundary`. -/
theorem conePlaneSectionBoundary_def (A u : V) (γ : ℝ) (B n : V) :
    conePlaneSectionBoundary A u γ B n =
      directionalConeBoundary A u γ ∩ {x : V | ⟪x - B, n⟫_ℝ = 0} := by rfl

/-- Membership characterization of `EuclideanGeometry.conePlaneSectionBoundary`. -/
@[simp, grind =]
theorem mem_conePlaneSectionBoundary_iff {A u : V} {γ : ℝ} {B n x : V} :
    x ∈ conePlaneSectionBoundary A u γ B n ↔
      x ∈ directionalConeBoundary A u γ ∧ ⟪x - B, n⟫_ℝ = 0 := by rfl

/-- The section boundary is contained in the closed cone-plane section. -/
theorem conePlaneSectionBoundary_subset_conePlaneSection (A u : V) (γ : ℝ) (B n : V) :
    conePlaneSectionBoundary A u γ B n ⊆ conePlaneSection A u γ B n :=
  fun _ ⟨hx₁, hx₂⟩ ↦ ⟨directionalConeBoundary_subset_directionalCone A u γ hx₁, hx₂⟩

/-- Reversing the normal `n` preserves `conePlaneSectionBoundary A u γ B n`. -/
@[simp, grind =]
theorem conePlaneSectionBoundary_neg_normal (A u : V) (γ : ℝ) (B n : V) :
    conePlaneSectionBoundary A u γ B (-n) = conePlaneSectionBoundary A u γ B n := by ext x; simp

/-- Every cone-plane section boundary is topologically closed. -/
theorem isClosed_conePlaneSectionBoundary (A u : V) (γ : ℝ) (B n : V) :
    IsClosed (conePlaneSectionBoundary A u γ B n) :=
  (isClosed_directionalConeBoundary A u γ).inter (isClosed_eq (by fun_prop) continuous_const)

end ConePlaneSets

/-! ### Conic Section Geometric Parameters and Identities -/

section SectionParameters

/-- Far major-vertex distance from `B = A + r • u`: `r * Real.sin γ / Real.cos (θ + γ)`. -/
noncomputable def coneSectionFarVertexDist (r θ γ : ℝ) : ℝ := r * Real.sin γ / Real.cos (θ + γ)

/-- Definitional unfolding of `EuclideanGeometry.coneSectionFarVertexDist`. -/
theorem coneSectionFarVertexDist_def (r θ γ : ℝ) :
    coneSectionFarVertexDist r θ γ = r * Real.sin γ / Real.cos (θ + γ) := by rfl

/-- Near major-vertex distance from `B = A + r • u`: `r * Real.sin γ / Real.cos (θ - γ)`. -/
noncomputable def coneSectionNearVertexDist (r θ γ : ℝ) : ℝ := r * Real.sin γ / Real.cos (θ - γ)

/-- Definitional unfolding of `EuclideanGeometry.coneSectionNearVertexDist`. -/
theorem coneSectionNearVertexDist_def (r θ γ : ℝ) :
    coneSectionNearVertexDist r θ γ = r * Real.sin γ / Real.cos (θ - γ) := by rfl

/-- Center offset from `B = A + r • u`. -/
noncomputable def coneSectionCenterOffset (r θ γ : ℝ) : ℝ :=
  r * Real.sin γ ^ 2 * Real.sin θ / (Real.cos γ ^ 2 - Real.sin θ ^ 2)

/-- Definitional unfolding of `EuclideanGeometry.coneSectionCenterOffset`. -/
theorem coneSectionCenterOffset_def (r θ γ : ℝ) : coneSectionCenterOffset r θ γ =
    r * Real.sin γ ^ 2 * Real.sin θ / (Real.cos γ ^ 2 - Real.sin θ ^ 2) := by rfl

/-- Semi-major axis of the elliptic cone section. -/
noncomputable def coneSectionSemiMajor (r θ γ : ℝ) : ℝ :=
  r * Real.sin γ * Real.cos γ * Real.cos θ / (Real.cos γ ^ 2 - Real.sin θ ^ 2)

/-- Definitional unfolding of `EuclideanGeometry.coneSectionSemiMajor`. -/
theorem coneSectionSemiMajor_def (r θ γ : ℝ) : coneSectionSemiMajor r θ γ =
    r * Real.sin γ * Real.cos γ * Real.cos θ / (Real.cos γ ^ 2 - Real.sin θ ^ 2) := by rfl

/-- Eccentricity `Real.sin θ / Real.cos γ` of the cone section. -/
noncomputable def coneSectionEccentricity (θ γ : ℝ) : ℝ := Real.sin θ / Real.cos γ

/-- Definitional unfolding of `EuclideanGeometry.coneSectionEccentricity`. -/
theorem coneSectionEccentricity_def (θ γ : ℝ) :
    coneSectionEccentricity θ γ = Real.sin θ / Real.cos γ := by rfl

/-- Semi-minor axis
`coneSectionSemiMajor r θ γ * Real.sqrt (1 - coneSectionEccentricity θ γ ^ 2)`. -/
noncomputable def coneSectionSemiMinor (r θ γ : ℝ) : ℝ :=
  coneSectionSemiMajor r θ γ * Real.sqrt (1 - coneSectionEccentricity θ γ ^ 2)

/-- Definitional unfolding of `EuclideanGeometry.coneSectionSemiMinor`. -/
theorem coneSectionSemiMinor_def (r θ γ : ℝ) : coneSectionSemiMinor r θ γ =
    coneSectionSemiMajor r θ γ * Real.sqrt (1 - coneSectionEccentricity θ γ ^ 2) := by rfl

/-- Product-to-difference identity `cos (θ + γ) * cos (θ - γ) = cos γ ^ 2 - sin θ ^ 2`. -/
theorem cos_add_mul_cos_sub (θ γ : ℝ) :
    Real.cos (θ + γ) * Real.cos (θ - γ) = Real.cos γ ^ 2 - Real.sin θ ^ 2 := by
  rw [Real.cos_add, Real.cos_sub]
  linear_combination Real.cos γ ^ 2 * Real.cos_sq_add_sin_sq θ -
    Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq γ

/-- Positivity of `Real.cos (θ + γ)` for `θ ∈ [0, π / 2)`, `γ ∈ (0, π / 2)`, `θ + γ < π / 2`. -/
theorem cos_add_pos_of_mem {θ γ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) (hsum : θ + γ < Real.pi / 2) : 0 < Real.cos (θ + γ) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos, hθ.1, hγ.1], hsum⟩

/-- Positivity of `Real.cos (θ - γ)` for `θ ∈ [0, π / 2)` and `γ ∈ (0, π / 2)`. -/
theorem cos_sub_pos_of_mem {θ γ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < Real.cos (θ - γ) :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1, hγ.2], by linarith [hθ.2, hγ.1]⟩

/-- Positivity of `Real.cos γ ^ 2 - Real.sin θ ^ 2` for `θ ∈ [0, π / 2)`, `γ ∈ (0, π / 2)`,
`θ + γ < π / 2`. -/
theorem cos_sq_sub_sin_sq_pos {θ γ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) (hsum : θ + γ < Real.pi / 2) :
    0 < Real.cos γ ^ 2 - Real.sin θ ^ 2 := by
  rw [← cos_add_mul_cos_sub]
  exact mul_pos (cos_add_pos_of_mem hθ hγ hsum) (cos_sub_pos_of_mem hθ hγ)

/-- At `θ = 0`, `coneSectionEccentricity 0 γ = 0`. -/
@[simp]
theorem coneSectionEccentricity_zero_left (γ : ℝ) : coneSectionEccentricity 0 γ = 0 := by
  simp [coneSectionEccentricity_def]

/-- At `θ = 0`, `coneSectionCenterOffset r 0 γ = 0`. -/
@[simp]
theorem coneSectionCenterOffset_zero_mid (r γ : ℝ) : coneSectionCenterOffset r 0 γ = 0 := by
  simp [coneSectionCenterOffset_def]

/-- At `θ = 0` with `Real.cos γ ≠ 0`, `coneSectionSemiMajor r 0 γ = r * Real.tan γ`. -/
theorem coneSectionSemiMajor_zero_mid (r : ℝ) {γ : ℝ} (hcos : Real.cos γ ≠ 0) :
    coneSectionSemiMajor r 0 γ = r * Real.tan γ := by
  rw [coneSectionSemiMajor_def, Real.sin_zero, Real.cos_zero, Real.tan_eq_sin_div_cos]
  field_simp [hcos]; ring

/-- At `θ = 0` with `Real.cos γ ≠ 0`, `coneSectionSemiMinor r 0 γ = r * Real.tan γ`. -/
theorem coneSectionSemiMinor_zero_mid (r : ℝ) {γ : ℝ} (hcos : Real.cos γ ≠ 0) :
    coneSectionSemiMinor r 0 γ = r * Real.tan γ := by
  rw [coneSectionSemiMinor_def, coneSectionEccentricity_zero_left, sq, mul_zero, sub_zero,
    Real.sqrt_one, mul_one, coneSectionSemiMajor_zero_mid r hcos]

/-- `coneSectionCenterOffset r θ γ = (d_far - d_near) / 2`. -/
theorem coneSectionCenterOffset_eq_half_sub (r : ℝ) {θ γ : ℝ} (h₁ : Real.cos (θ + γ) ≠ 0)
    (h₂ : Real.cos (θ - γ) ≠ 0) : coneSectionCenterOffset r θ γ =
      (coneSectionFarVertexDist r θ γ - coneSectionNearVertexDist r θ γ) / 2 := by
  rw [coneSectionCenterOffset_def, coneSectionFarVertexDist_def, coneSectionNearVertexDist_def,
    ← cos_add_mul_cos_sub]
  have hdiff : Real.cos (θ - γ) = Real.cos (θ + γ) + 2 * Real.sin θ * Real.sin γ := by
    rw [Real.cos_sub, Real.cos_add]; ring
  field_simp [h₁, h₂]; rw [hdiff]; ring

/-- `coneSectionSemiMajor r θ γ = (d_far + d_near) / 2`. -/
theorem coneSectionSemiMajor_eq_half_add (r : ℝ) {θ γ : ℝ} (h₁ : Real.cos (θ + γ) ≠ 0)
    (h₂ : Real.cos (θ - γ) ≠ 0) : coneSectionSemiMajor r θ γ =
      (coneSectionFarVertexDist r θ γ + coneSectionNearVertexDist r θ γ) / 2 := by
  rw [coneSectionSemiMajor_def, coneSectionFarVertexDist_def, coneSectionNearVertexDist_def,
    ← cos_add_mul_cos_sub]
  have hsum : Real.cos (θ - γ) = 2 * Real.cos θ * Real.cos γ - Real.cos (θ + γ) := by
    rw [Real.cos_sub, Real.cos_add]; ring
  field_simp [h₁, h₂]; rw [hsum]; ring

/-- `coneSectionCenterOffset r θ γ + coneSectionSemiMajor r θ γ` equals
`coneSectionFarVertexDist r θ γ`. -/
theorem coneSectionCenterOffset_add_semiMajor (r : ℝ) {θ γ : ℝ} (h₁ : Real.cos (θ + γ) ≠ 0)
    (h₂ : Real.cos (θ - γ) ≠ 0) : coneSectionCenterOffset r θ γ + coneSectionSemiMajor r θ γ =
      coneSectionFarVertexDist r θ γ := by
  rw [coneSectionCenterOffset_eq_half_sub r h₁ h₂, coneSectionSemiMajor_eq_half_add r h₁ h₂]; ring

/-- `coneSectionSemiMajor r θ γ - coneSectionCenterOffset r θ γ` equals
`coneSectionNearVertexDist r θ γ`. -/
theorem coneSectionSemiMajor_sub_centerOffset (r : ℝ) {θ γ : ℝ} (h₁ : Real.cos (θ + γ) ≠ 0)
    (h₂ : Real.cos (θ - γ) ≠ 0) : coneSectionSemiMajor r θ γ - coneSectionCenterOffset r θ γ =
      coneSectionNearVertexDist r θ γ := by
  rw [coneSectionCenterOffset_eq_half_sub r h₁ h₂, coneSectionSemiMajor_eq_half_add r h₁ h₂]; ring

/-- Nonnegativity of `coneSectionEccentricity θ γ` for `θ ∈ [0, π / 2)` and `γ ∈ (0, π / 2)`. -/
theorem coneSectionEccentricity_nonneg {θ γ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) : 0 ≤ coneSectionEccentricity θ γ :=
  div_nonneg (sin_nonneg_Ico hθ) (cos_pos_Ioo hγ).le

/-- Strict positivity of `coneSectionEccentricity θ γ` for `θ, γ ∈ (0, π / 2)`. -/
theorem coneSectionEccentricity_pos {θ γ : ℝ} (hθ : θ ∈ Set.Ioo 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) : 0 < coneSectionEccentricity θ γ :=
  div_pos (sin_pos_Ioo hθ) (cos_pos_Ioo hγ)

/-- Strict upper bound `coneSectionEccentricity θ γ < 1`. -/
theorem coneSectionEccentricity_lt_one {θ γ : ℝ} (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) (hsum : θ + γ < Real.pi / 2) :
    coneSectionEccentricity θ γ < 1 :=
  (div_lt_one (cos_pos_Ioo hγ)).mpr ((sq_lt_sq₀ (sin_nonneg_Ico hθ) (cos_pos_Ioo hγ).le).mp
    (by linarith [cos_sq_sub_sin_sq_pos hθ hγ hsum]))

/-- Closed radical formula for `coneSectionSemiMinor`. -/
theorem coneSectionSemiMinor_eq_div_sqrt (r : ℝ) {θ γ : ℝ} (hcos : 0 < Real.cos γ)
    (hΔ : 0 < Real.cos γ ^ 2 - Real.sin θ ^ 2) : coneSectionSemiMinor r θ γ =
      r * Real.sin γ * Real.cos θ / Real.sqrt (Real.cos γ ^ 2 - Real.sin θ ^ 2) := by
  have hsqrt_pos : 0 < Real.sqrt (Real.cos γ ^ 2 - Real.sin θ ^ 2) := Real.sqrt_pos.mpr hΔ
  rw [coneSectionSemiMinor_def, coneSectionSemiMajor_def, coneSectionEccentricity_def,
    show 1 - (Real.sin θ / Real.cos γ) ^ 2 = (Real.cos γ ^ 2 - Real.sin θ ^ 2) / Real.cos γ ^ 2
      by field_simp [hcos.ne'], Real.sqrt_div hΔ.le, Real.sqrt_sq hcos.le]
  calc
    r * Real.sin γ * Real.cos γ * Real.cos θ / (Real.cos γ ^ 2 - Real.sin θ ^ 2) *
        (Real.sqrt (Real.cos γ ^ 2 - Real.sin θ ^ 2) / Real.cos γ)
      = r * Real.sin γ * Real.cos θ * Real.sqrt (Real.cos γ ^ 2 - Real.sin θ ^ 2) /
          (Real.cos γ ^ 2 - Real.sin θ ^ 2) := by
          field_simp [hcos.ne', hΔ.ne']
    _ = r * Real.sin γ * Real.cos θ * Real.sqrt (Real.cos γ ^ 2 - Real.sin θ ^ 2) /
          (Real.sqrt (Real.cos γ ^ 2 - Real.sin θ ^ 2) ^ 2) := by rw [Real.sq_sqrt hΔ.le]
    _ = r * Real.sin γ * Real.cos θ / Real.sqrt (Real.cos γ ^ 2 - Real.sin θ ^ 2) := by
          field_simp [hsqrt_pos.ne']

/-- Squared semi-minor axis identity whenever `Real.cos γ ≠ 0` and
`Real.sin θ ^ 2 ≤ Real.cos γ ^ 2`. -/
theorem coneSectionSemiMinor_sq_eq (r : ℝ) {θ γ : ℝ} (hcos : Real.cos γ ≠ 0)
    (hΔ : Real.sin θ ^ 2 ≤ Real.cos γ ^ 2) : coneSectionSemiMinor r θ γ ^ 2 =
      (r * Real.sin γ * Real.cos θ) ^ 2 / (Real.cos γ ^ 2 - Real.sin θ ^ 2) := by
  by_cases hzero : Real.cos γ ^ 2 - Real.sin θ ^ 2 = 0
  · simp [coneSectionSemiMinor_def, coneSectionSemiMajor_def, hzero]
  · have hpos := lt_of_le_of_ne (sub_nonneg.mpr hΔ) (Ne.symm hzero)
    have hnonneg : 0 ≤ 1 - coneSectionEccentricity θ γ ^ 2 := by
      rw [coneSectionEccentricity_def,
        show 1 - (Real.sin θ / Real.cos γ) ^ 2 =
          (Real.cos γ ^ 2 - Real.sin θ ^ 2) / Real.cos γ ^ 2 by field_simp [hcos]]
      exact div_nonneg hpos.le (sq_nonneg _)
    rw [coneSectionSemiMinor_def, mul_pow, Real.sq_sqrt hnonneg, coneSectionSemiMajor_def,
      coneSectionEccentricity_def]
    field_simp [hcos, hpos.ne']

/-- Standard ellipse semi-axis identity `α ^ 2 - β ^ 2 = (α * e) ^ 2`. -/
theorem coneSectionSemiMajor_sq_sub_semiMinor_sq (r : ℝ) {θ γ : ℝ}
    (he : coneSectionEccentricity θ γ ^ 2 ≤ 1) :
    coneSectionSemiMajor r θ γ ^ 2 - coneSectionSemiMinor r θ γ ^ 2 =
      (coneSectionSemiMajor r θ γ * coneSectionEccentricity θ γ) ^ 2 := by
  rw [coneSectionSemiMinor_def, mul_pow, Real.sq_sqrt (sub_nonneg.mpr he)]; ring

section ParameterBounds

variable {r θ γ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
  (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) (hsum : θ + γ < Real.pi / 2)

include hr hθ hγ hsum in
/-- Strict positivity of `coneSectionFarVertexDist r θ γ`. -/
theorem coneSectionFarVertexDist_pos : 0 < coneSectionFarVertexDist r θ γ :=
  div_pos (mul_pos hr (sin_pos_Ioo hγ)) (cos_add_pos_of_mem hθ hγ hsum)

include hr hθ hγ in
/-- Strict positivity of `coneSectionNearVertexDist r θ γ`. -/
theorem coneSectionNearVertexDist_pos : 0 < coneSectionNearVertexDist r θ γ :=
  div_pos (mul_pos hr (sin_pos_Ioo hγ)) (cos_sub_pos_of_mem hθ hγ)

include hr hθ hγ hsum in
/-- Nonnegativity of `coneSectionCenterOffset r θ γ`. -/
theorem coneSectionCenterOffset_nonneg : 0 ≤ coneSectionCenterOffset r θ γ :=
  div_nonneg (mul_nonneg (mul_nonneg hr.le (sq_nonneg _)) (sin_nonneg_Ico hθ))
    (cos_sq_sub_sin_sq_pos hθ hγ hsum).le

include hr hγ hsum in
/-- Strict positivity of `coneSectionCenterOffset r θ γ` when `θ ∈ (0, π / 2)`. -/
theorem coneSectionCenterOffset_pos (hθpos : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 < coneSectionCenterOffset r θ γ :=
  div_pos (mul_pos (mul_pos hr (sq_pos_of_pos (sin_pos_Ioo hγ))) (sin_pos_Ioo hθpos))
    (cos_sq_sub_sin_sq_pos ⟨hθpos.1.le, hθpos.2⟩ hγ hsum)

include hr hθ hγ hsum in
/-- On `θ ∈ [0, π / 2)`, `coneSectionCenterOffset r θ γ = 0 ↔ θ = 0`. -/
theorem coneSectionCenterOffset_eq_zero_iff : coneSectionCenterOffset r θ γ = 0 ↔ θ = 0 :=
  ⟨fun h ↦ by
    by_contra hne
    exact (coneSectionCenterOffset_pos hr hγ hsum ⟨lt_of_le_of_ne hθ.1 (Ne.symm hne), hθ.2⟩).ne' h,
   fun h ↦ h ▸ coneSectionCenterOffset_zero_mid r γ⟩

include hr hθ hγ hsum in
/-- Strict positivity of `coneSectionSemiMajor r θ γ`. -/
theorem coneSectionSemiMajor_pos : 0 < coneSectionSemiMajor r θ γ :=
  div_pos (mul_pos (mul_pos (mul_pos hr (sin_pos_Ioo hγ)) (cos_pos_Ioo hγ)) (cos_pos_Ico hθ))
    (cos_sq_sub_sin_sq_pos hθ hγ hsum)

include hr hθ hγ hsum in
/-- Strict positivity of `coneSectionSemiMinor r θ γ`. -/
theorem coneSectionSemiMinor_pos : 0 < coneSectionSemiMinor r θ γ := by
  have hΔ := cos_sq_sub_sin_sq_pos hθ hγ hsum
  rw [coneSectionSemiMinor_eq_div_sqrt r (cos_pos_Ioo hγ) hΔ]
  exact div_pos (mul_pos (mul_pos hr (sin_pos_Ioo hγ)) (cos_pos_Ico hθ)) (Real.sqrt_pos.mpr hΔ)

include hr hθ hγ hsum in
/-- Nonstrict semi-axis comparison `coneSectionSemiMinor r θ γ ≤ coneSectionSemiMajor r θ γ`. -/
theorem coneSectionSemiMinor_le_semiMajor :
    coneSectionSemiMinor r θ γ ≤ coneSectionSemiMajor r θ γ :=
  mul_le_of_le_one_right (coneSectionSemiMajor_pos hr hθ hγ hsum).le
    (Real.sqrt_le_iff.mpr ⟨zero_le_one, by linarith [sq_nonneg (coneSectionEccentricity θ γ)]⟩)

include hr hγ hsum in
/-- Strict semi-axis comparison `coneSectionSemiMinor r θ γ < coneSectionSemiMajor r θ γ`. -/
theorem coneSectionSemiMinor_lt_semiMajor (hθpos : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    coneSectionSemiMinor r θ γ < coneSectionSemiMajor r θ γ :=
  mul_lt_of_lt_one_right (coneSectionSemiMajor_pos hr ⟨hθpos.1.le, hθpos.2⟩ hγ hsum)
    ((Real.sqrt_lt' (by norm_num)).mpr
      (by linarith [sq_pos_of_pos (coneSectionEccentricity_pos hθpos hγ)]))

include hr hγ hsum in
/-- Strict inequality `coneSectionSemiMajor r θ γ < coneSectionFarVertexDist r θ γ`. -/
theorem coneSectionSemiMajor_lt_farVertexDist (hθpos : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    coneSectionSemiMajor r θ γ < coneSectionFarVertexDist r θ γ := by
  have hθ' : θ ∈ Set.Ico 0 (Real.pi / 2) := ⟨hθpos.1.le, hθpos.2⟩
  linarith [coneSectionCenterOffset_add_semiMajor r (cos_add_pos_of_mem hθ' hγ hsum).ne'
    (cos_sub_pos_of_mem hθ' hγ).ne', coneSectionCenterOffset_pos hr hγ hsum hθpos]

include hr hγ hsum in
/-- Strict inequality `coneSectionNearVertexDist r θ γ < coneSectionSemiMajor r θ γ`. -/
theorem coneSectionNearVertexDist_lt_semiMajor (hθpos : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    coneSectionNearVertexDist r θ γ < coneSectionSemiMajor r θ γ := by
  have hθ' : θ ∈ Set.Ico 0 (Real.pi / 2) := ⟨hθpos.1.le, hθpos.2⟩
  linarith [coneSectionSemiMajor_sub_centerOffset r (cos_add_pos_of_mem hθ' hγ hsum).ne'
    (cos_sub_pos_of_mem hθ' hγ).ne', coneSectionCenterOffset_pos hr hγ hsum hθpos]

include hr hγ hsum in
/-- Strict vertex distance asymmetry `d_near < d_far` for tilted planes (`θ ∈ (0, π / 2)`). -/
theorem coneSectionNearVertexDist_lt_farVertexDist (hθpos : θ ∈ Set.Ioo 0 (Real.pi / 2)) :
    coneSectionNearVertexDist r θ γ < coneSectionFarVertexDist r θ γ :=
  (coneSectionNearVertexDist_lt_semiMajor hr hγ hsum hθpos).trans
    (coneSectionSemiMajor_lt_farVertexDist hr hγ hsum hθpos)

end ParameterBounds

end SectionParameters

/-! ### Planar Coordinates and Exact Ellipse Equivalence -/

section PlanarEllipseEquivalence

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Affine embedding of `EuclideanSpace ℝ (Fin 2)` sending `(s, y)` to `B + s • e₁ + y • e₂`. -/
def planeEmbed (B e₁ e₂ : V) (q : EuclideanSpace ℝ (Fin 2)) : V := B + q 0 • e₁ + q 1 • e₂

/-- Definitional unfolding of `EuclideanGeometry.planeEmbed`. -/
theorem planeEmbed_def (B e₁ e₂ : V) (q : EuclideanSpace ℝ (Fin 2)) :
    planeEmbed B e₁ e₂ q = B + q 0 • e₁ + q 1 • e₂ := by rfl

/-- Evaluation of `planeEmbed` at the origin `0`. -/
@[simp, grind =]
theorem planeEmbed_zero (B e₁ e₂ : V) : planeEmbed B e₁ e₂ 0 = B := by simp [planeEmbed_def]

/-- Evaluation of `planeEmbed` on `WithLp.toLp 2 ![s, y]`. -/
@[simp, grind =]
theorem planeEmbed_toLp (B e₁ e₂ : V) (s y : ℝ) :
    planeEmbed B e₁ e₂ (WithLp.toLp 2 ![s, y]) = B + s • e₁ + y • e₂ := by simp [planeEmbed_def]

/-- Continuity of `planeEmbed B e₁ e₂`. -/
theorem continuous_planeEmbed (B e₁ e₂ : V) : Continuous (planeEmbed B e₁ e₂) := by
  have h0 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 0 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 0
  have h1 : Continuous fun q : EuclideanSpace ℝ (Fin 2) ↦ q 1 :=
    PiLp.continuous_apply 2 (fun _ : Fin 2 ↦ ℝ) 1
  exact (continuous_const.add (h0.smul continuous_const)).add (h1.smul continuous_const)

/-- Whenever `(e₁, e₂)` is orthonormal, `planeEmbed B e₁ e₂` is an isometric embedding. -/
theorem isometry_planeEmbed (B : V) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) : Isometry (planeEmbed B e₁ e₂) := by
  refine Isometry.of_dist_eq fun q₁ q₂ ↦ ?_
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : planeEmbed B e₁ e₂ q₁ - planeEmbed B e₁ e₂ q₂ =
      (q₁ 0 - q₂ 0) • e₁ + (q₁ 1 - q₂ 1) • e₂ := by
    rw [planeEmbed_def, planeEmbed_def, sub_smul, sub_smul]; abel
  have hsq₁ : ‖planeEmbed B e₁ e₂ q₁ - planeEmbed B e₁ e₂ q₂‖ ^ 2 =
      (q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2 := by
    rw [hsub]; exact norm_sq_smul_add_smul he₁ he₂ he₁₂ (q₁ 0 - q₂ 0) (q₁ 1 - q₂ 1)
  have hsq₂ : ‖q₁ - q₂‖ ^ 2 = (q₁ 0 - q₂ 0) ^ 2 + (q₁ 1 - q₂ 1) ^ 2 := by
    simpa [PiLp.sub_apply] using norm_sq_fin_two (q₁ - q₂)
  nlinarith [norm_nonneg (planeEmbed B e₁ e₂ q₁ - planeEmbed B e₁ e₂ q₂), norm_nonneg (q₁ - q₂)]

/-- If `e₁, e₂ ⊥ n`, then `planeEmbed B e₁ e₂ q` lies in `{x : V | ⟪x - B, n⟫_ℝ = 0}`. -/
theorem inner_planeEmbed_sub_eq_zero (B : V) {e₁ e₂ n : V} (he₁n : ⟪e₁, n⟫_ℝ = 0)
    (he₂n : ⟪e₂, n⟫_ℝ = 0) (q : EuclideanSpace ℝ (Fin 2)) :
    ⟪planeEmbed B e₁ e₂ q - B, n⟫_ℝ = 0 := by
  have hsub : planeEmbed B e₁ e₂ q - B = q 0 • e₁ + q 1 • e₂ := by rw [planeEmbed_def]; abel
  rw [hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left, he₁n, he₂n]; ring

/-- Planar coordinate projection: `WithLp.toLp 2 ![⟪x - B, e₁⟫_ℝ, ⟪x - B, e₂⟫_ℝ]`. -/
noncomputable def planeCoord (B e₁ e₂ : V) (x : V) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![⟪x - B, e₁⟫_ℝ, ⟪x - B, e₂⟫_ℝ]

/-- Definitional unfolding of `EuclideanGeometry.planeCoord`. -/
theorem planeCoord_def (B e₁ e₂ : V) (x : V) :
    planeCoord B e₁ e₂ x = WithLp.toLp 2 ![⟪x - B, e₁⟫_ℝ, ⟪x - B, e₂⟫_ℝ] := by rfl

/-- First coordinate of `planeCoord B e₁ e₂ x`. -/
@[simp, grind =]
theorem planeCoord_apply_zero (B e₁ e₂ x : V) : planeCoord B e₁ e₂ x 0 = ⟪x - B, e₁⟫_ℝ := by rfl

/-- Second coordinate of `planeCoord B e₁ e₂ x`. -/
@[simp, grind =]
theorem planeCoord_apply_one (B e₁ e₂ x : V) : planeCoord B e₁ e₂ x 1 = ⟪x - B, e₂⟫_ℝ := by rfl

/-- `planeCoord B e₁ e₂` maps `B` to `0`. -/
@[simp, grind =]
theorem planeCoord_self (B e₁ e₂ : V) : planeCoord B e₁ e₂ B = 0 := by
  ext i; fin_cases i <;> simp

/-- Left-inverse `planeCoord B e₁ e₂ (planeEmbed B e₁ e₂ q) = q` for orthonormal `(e₁, e₂)`. -/
theorem planeCoord_planeEmbed (B : V) {e₁ e₂ : V} (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (q : EuclideanSpace ℝ (Fin 2)) :
    planeCoord B e₁ e₂ (planeEmbed B e₁ e₂ q) = q := by
  have hsub : planeEmbed B e₁ e₂ q - B = q 0 • e₁ + q 1 • e₂ := by rw [planeEmbed_def]; abel
  have he₂₁ : ⟪e₂, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁₂]
  have h0 : planeCoord B e₁ e₂ (planeEmbed B e₁ e₂ q) 0 = q 0 := by
    rw [planeCoord_apply_zero, hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      inner_self_eq_one he₁, he₂₁]; ring
  have h1 : planeCoord B e₁ e₂ (planeEmbed B e₁ e₂ q) 1 = q 1 := by
    rw [planeCoord_apply_one, hsub, inner_add_left, real_inner_smul_left, real_inner_smul_left,
      he₁₂, inner_self_eq_one he₂]; ring
  ext i; fin_cases i
  · exact h0
  · exact h1

private lemma norm_smul_add_smul_eq_one {x y : V} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hxy : ⟪x, y⟫_ℝ = 0) {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) : ‖a • x + b • y‖ = 1 := by
  have hsq : ‖a • x + b • y‖ ^ 2 = 1 := (norm_sq_smul_add_smul hx hy hxy a b).trans hab
  nlinarith [norm_nonneg (a • x + b • y)]

/-- Derives cone-tilt inner product relations from `u = Real.cos θ • n + Real.sin θ • e₁`. -/
theorem orthonormal_frame_of_axis_tilt {e₁ e₂ n : V} (he₁ : ‖e₁‖ = 1) (hn : ‖n‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (he₁n : ⟪e₁, n⟫_ℝ = 0) (he₂n : ⟪e₂, n⟫_ℝ = 0) (θ : ℝ) :
    let u := Real.cos θ • n + Real.sin θ • e₁
    ‖u‖ = 1 ∧ ⟪u, e₁⟫_ℝ = Real.sin θ ∧ ⟪u, e₂⟫_ℝ = 0 ∧ ⟪u, n⟫_ℝ = Real.cos θ := by
  have hne₁ : ⟪n, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁n]
  have hne₂ : ⟪n, e₂⟫_ℝ = 0 := by rw [real_inner_comm, he₂n]
  refine ⟨norm_smul_add_smul_eq_one hn he₁ hne₁ (Real.cos_sq_add_sin_sq θ), ?_, ?_, ?_⟩
  · simp only [inner_add_left, real_inner_smul_left, hne₁, inner_self_eq_one he₁]; ring
  · simp only [inner_add_left, real_inner_smul_left, hne₂, he₁₂]; ring
  · simp only [inner_add_left, real_inner_smul_left, inner_self_eq_one hn, he₁n]; ring

/-- Variant of `orthonormal_frame_of_axis_tilt` for `u = -Real.cos θ • n + Real.sin θ • e₁`. -/
theorem orthonormal_frame_of_neg_axis_tilt {e₁ e₂ n : V} (he₁ : ‖e₁‖ = 1) (hn : ‖n‖ = 1)
    (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (he₁n : ⟪e₁, n⟫_ℝ = 0) (he₂n : ⟪e₂, n⟫_ℝ = 0) (θ : ℝ) :
    let u := -Real.cos θ • n + Real.sin θ • e₁
    ‖u‖ = 1 ∧ ⟪u, e₁⟫_ℝ = Real.sin θ ∧ ⟪u, e₂⟫_ℝ = 0 ∧ ⟪u, n⟫_ℝ = -Real.cos θ := by
  have h := orthonormal_frame_of_axis_tilt (n := -n) he₁ (by simpa using hn) he₁₂
    (by simpa using he₁n) (by simpa using he₂n) θ
  rw [smul_neg, ← neg_smul] at h
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  have hin : ⟪-Real.cos θ • n + Real.sin θ • e₁, -n⟫_ℝ =
      -⟪-Real.cos θ • n + Real.sin θ • e₁, n⟫_ℝ := inner_neg_right _ _
  linarith [h.2.2.2]

/-- Rotating an orthonormal pair `(u, w)` by `θ` produces unit `e₁, n` orthogonal to `e₂` with
`u = Real.cos θ • n + Real.sin θ • e₁` and `⟪u, n⟫_ℝ = Real.cos θ`. -/
theorem orthonormal_frame_of_orthogonal_tilt {u w e₂ : V} (hu : ‖u‖ = 1) (hw : ‖w‖ = 1)
    (huw : ⟪u, w⟫_ℝ = 0) (hue₂ : ⟪u, e₂⟫_ℝ = 0) (hwe₂ : ⟪w, e₂⟫_ℝ = 0) (θ : ℝ) :
    let n := Real.cos θ • u - Real.sin θ • w
    let e₁ := Real.sin θ • u + Real.cos θ • w
    ‖e₁‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧ ⟪e₁, n⟫_ℝ = 0 ∧ ⟪e₂, n⟫_ℝ = 0 ∧
      u = Real.cos θ • n + Real.sin θ • e₁ ∧ ⟪u, n⟫_ℝ = Real.cos θ := by
  have hwu : ⟪w, u⟫_ℝ = 0 := by rw [real_inner_comm, huw]
  have he₂u : ⟪e₂, u⟫_ℝ = 0 := by rw [real_inner_comm, hue₂]
  have he₂w : ⟪e₂, w⟫_ℝ = 0 := by rw [real_inner_comm, hwe₂]
  refine ⟨norm_smul_add_smul_eq_one hu hw huw (by linear_combination Real.cos_sq_add_sin_sq θ),
    (by
      rw [sub_eq_add_neg, ← neg_smul]
      exact norm_smul_add_smul_eq_one hu hw huw
        (by linear_combination Real.cos_sq_add_sin_sq θ)), ?_, ?_, ?_, ?_, ?_⟩
  · simp only [inner_add_left, real_inner_smul_left, hue₂, hwe₂]; ring
  · simp only [inner_add_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right,
      inner_self_eq_one hu, inner_self_eq_one hw, huw, hwu]; ring
  · simp only [inner_sub_right, real_inner_smul_right, he₂u, he₂w]; ring
  · calc u = (Real.cos θ ^ 2 + Real.sin θ ^ 2) • u := by rw [Real.cos_sq_add_sin_sq, one_smul]
      _ = Real.cos θ • (Real.cos θ • u - Real.sin θ • w) +
            Real.sin θ • (Real.sin θ • u + Real.cos θ • w) := by module
  · simp only [inner_sub_right, real_inner_smul_right, inner_self_eq_one hu, huw]; ring

private lemma cone_quad_inner_pos_of_ellipse {r θ γ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2))
    (hsum : θ + γ < Real.pi / 2) {s y : ℝ}
    (hs : ((s - coneSectionCenterOffset r θ γ) / coneSectionSemiMajor r θ γ) ^ 2 +
      (y / coneSectionSemiMinor r θ γ) ^ 2 ≤ 1) : 0 < r + s * Real.sin θ := by
  have hα_pos := coneSectionSemiMajor_pos hr hθ hγ hsum
  have hsq : ((s - coneSectionCenterOffset r θ γ) / coneSectionSemiMajor r θ γ) ^ 2 ≤ 1 := by
    linarith [sq_nonneg (y / coneSectionSemiMinor r θ γ)]
  have habs_div : |s - coneSectionCenterOffset r θ γ| / coneSectionSemiMajor r θ γ ≤ 1 :=
    (sq_le_sq₀ (div_nonneg (abs_nonneg _) hα_pos.le) zero_le_one).mp
      (by rw [div_pow, sq_abs, one_pow, ← div_pow]; exact hsq)
  have hge_sub : coneSectionCenterOffset r θ γ - coneSectionSemiMajor r θ γ ≤ s := by
    linarith [(abs_le.mp ((div_le_one hα_pos).mp habs_div)).1]
  have hnear := coneSectionSemiMajor_sub_centerOffset r (cos_add_pos_of_mem hθ hγ hsum).ne'
    (cos_sub_pos_of_mem hθ hγ).ne'
  have hmul : -coneSectionNearVertexDist r θ γ * Real.sin θ ≤ s * Real.sin θ :=
    mul_le_mul_of_nonneg_right (by linarith) (sin_nonneg_Ico hθ)
  have hcos_sub := cos_sub_pos_of_mem hθ hγ
  have hsub_trig : Real.cos (θ - γ) - Real.sin γ * Real.sin θ = Real.cos θ * Real.cos γ := by
    rw [Real.cos_sub]; ring
  have hval : r - coneSectionNearVertexDist r θ γ * Real.sin θ =
      r * Real.cos θ * Real.cos γ / Real.cos (θ - γ) := by
    rw [coneSectionNearVertexDist_def]
    calc r - r * Real.sin γ / Real.cos (θ - γ) * Real.sin θ
          = r * (Real.cos (θ - γ) - Real.sin γ * Real.sin θ) / Real.cos (θ - γ) := by
            field_simp [hcos_sub.ne']
      _ = r * Real.cos θ * Real.cos γ / Real.cos (θ - γ) := by rw [hsub_trig]; ring
  linarith [div_pos (mul_pos (mul_pos hr (cos_pos_Ico hθ)) (cos_pos_Ioo hγ)) hcos_sub]

private lemma cone_planeEmbed_quad_setup {A u e₁ e₂ : V} (hu : ‖u‖ = 1) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {r θ γ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2))
    (hsum : θ + γ < Real.pi / 2) (hue₁ : ⟪u, e₁⟫_ℝ = Real.sin θ) (hue₂ : ⟪u, e₂⟫_ℝ = 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    let v := planeEmbed (A + r • u) e₁ e₂ q - A
    let C := (r * Real.sin γ * Real.cos γ * Real.cos θ) ^ 2 / (Real.cos γ ^ 2 - Real.sin θ ^ 2)
    0 < C ∧ 0 < Real.cos γ ∧ ⟪u, v⟫_ℝ = r + q 0 * Real.sin θ ∧
      ⟪u, v⟫_ℝ ^ 2 - (‖v‖ * Real.cos γ) ^ 2 =
        C * (1 - ((q 0 - coneSectionCenterOffset r θ γ) / coneSectionSemiMajor r θ γ) ^ 2 -
          (q 1 / coneSectionSemiMinor r θ γ) ^ 2) := by
  set s := q 0; set y := q 1
  set s_c := coneSectionCenterOffset r θ γ; set α := coneSectionSemiMajor r θ γ
  set β := coneSectionSemiMinor r θ γ; set Δ := Real.cos γ ^ 2 - Real.sin θ ^ 2
  set C := (r * Real.sin γ * Real.cos γ * Real.cos θ) ^ 2 / Δ
  have hΔ_pos : 0 < Δ := cos_sq_sub_sin_sq_pos hθ hγ hsum
  have hΔ_ne : Real.cos γ ^ 2 - Real.sin θ ^ 2 ≠ 0 := hΔ_pos.ne'
  have hΔ_le : Real.sin θ ^ 2 ≤ Real.cos γ ^ 2 := by dsimp [Δ] at hΔ_pos; linarith
  have hcosγ := cos_pos_Ioo hγ; have hsinγ := sin_pos_Ioo hγ; have hcosθ := cos_pos_Ico hθ
  have hC : 0 < C := div_pos (sq_pos_of_pos (mul_pos (mul_pos (mul_pos hr hsinγ) hcosγ) hcosθ))
    hΔ_pos
  have hsub : planeEmbed (A + r • u) e₁ e₂ q - A = r • u + s • e₁ + y • e₂ := by
    rw [planeEmbed_def]; abel
  have hinner : ⟪u, r • u + s • e₁ + y • e₂⟫_ℝ = r + s * Real.sin θ := by
    simp only [inner_add_right, real_inner_smul_right, inner_self_eq_one hu, hue₁, hue₂]; ring
  have hv1_norm : ‖r • u + s • e₁‖ ^ 2 = r ^ 2 + 2 * r * s * Real.sin θ + s ^ 2 := by
    rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, hu, he₁,
      mul_one, mul_one, sq_abs, sq_abs, real_inner_smul_left, real_inner_smul_right, hue₁]; ring
  have hv_orth : ⟪r • u + s • e₁, y • e₂⟫_ℝ = 0 := by
    simp only [inner_add_left, real_inner_smul_left, real_inner_smul_right, hue₂, he₁₂]; ring
  have hv_norm : ‖r • u + s • e₁ + y • e₂‖ ^ 2 =
      r ^ 2 + 2 * r * s * Real.sin θ + s ^ 2 + y ^ 2 := by
    rw [norm_add_sq_real, hv1_norm, hv_orth, norm_smul, Real.norm_eq_abs, he₂, mul_one, sq_abs]
    ring
  have hquad : ⟪u, r • u + s • e₁ + y • e₂⟫_ℝ ^ 2 -
      (‖r • u + s • e₁ + y • e₂‖ * Real.cos γ) ^ 2 =
        r ^ 2 * Real.sin γ ^ 2 + 2 * r * Real.sin γ ^ 2 * Real.sin θ * s -
          Δ * s ^ 2 - Real.cos γ ^ 2 * y ^ 2 := by
    rw [hinner, mul_pow, hv_norm]
    linear_combination -(r ^ 2 + 2 * r * s * Real.sin θ) * Real.cos_sq_add_sin_sq γ
  have hs_term : C * ((s - s_c) / α) ^ 2 = Δ * (s - s_c) ^ 2 := by
    dsimp [C, α, Δ]; rw [coneSectionSemiMajor_def]
    field_simp [hΔ_ne, hr.ne', hsinγ.ne', hcosγ.ne', hcosθ.ne']
  have hy_term : C * (y / β) ^ 2 = Real.cos γ ^ 2 * y ^ 2 := by
    dsimp [C, β, Δ]; rw [div_pow, mul_div_left_comm, coneSectionSemiMinor_sq_eq r hcosγ.ne' hΔ_le]
    field_simp [hΔ_ne, hr.ne', hsinγ.ne', hcosθ.ne']
  have hsc_sq : Δ * s_c ^ 2 = (r * Real.sin γ ^ 2 * Real.sin θ) ^ 2 / Δ := by
    dsimp [s_c, Δ]; rw [coneSectionCenterOffset_def]; field_simp [hΔ_pos.ne']
  have hconst : C - Δ * s_c ^ 2 = r ^ 2 * Real.sin γ ^ 2 := by
    rw [hsc_sq]; dsimp [C]; rw [← sub_div, div_eq_iff hΔ_pos.ne']
    linear_combination r ^ 2 * Real.sin γ ^ 2 *
      (Real.cos γ ^ 2 * Real.cos_sq_add_sin_sq θ - Real.sin θ ^ 2 * Real.cos_sq_add_sin_sq γ)
  have hsc_mul : Δ * s_c = r * Real.sin γ ^ 2 * Real.sin θ := by
    dsimp [s_c, Δ]; rw [coneSectionCenterOffset_def]; exact mul_div_cancel₀ _ hΔ_pos.ne'
  have hell : r ^ 2 * Real.sin γ ^ 2 + 2 * r * Real.sin γ ^ 2 * Real.sin θ * s -
      Δ * s ^ 2 - Real.cos γ ^ 2 * y ^ 2 = C * (1 - ((s - s_c) / α) ^ 2 - (y / β) ^ 2) := by
    calc r ^ 2 * Real.sin γ ^ 2 + 2 * r * Real.sin γ ^ 2 * Real.sin θ * s -
          Δ * s ^ 2 - Real.cos γ ^ 2 * y ^ 2
          = (C - Δ * s_c ^ 2) + 2 * (Δ * s_c) * s - Δ * s ^ 2 - Real.cos γ ^ 2 * y ^ 2 := by
            rw [hconst, hsc_mul]; ring
      _ = C - C * ((s - s_c) / α) ^ 2 - C * (y / β) ^ 2 := by rw [hs_term, hy_term]; ring
      _ = C * (1 - ((s - s_c) / α) ^ 2 - (y / β) ^ 2) := by ring
  dsimp only; rw [hsub]
  exact ⟨hC, hcosγ, hinner, hquad.trans hell⟩

/-- Exact membership equivalence: `planeEmbed (A + r • u) e₁ e₂ q ∈ directionalCone A u γ` iff
`q ∈ axisEllipse (WithLp.toLp 2 ![s_c, 0]) α β`. -/
theorem mem_directionalCone_planeEmbed_iff {A u e₁ e₂ : V} (hu : ‖u‖ = 1) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {r θ γ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2))
    (hsum : θ + γ < Real.pi / 2) (hue₁ : ⟪u, e₁⟫_ℝ = Real.sin θ) (hue₂ : ⟪u, e₂⟫_ℝ = 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    planeEmbed (A + r • u) e₁ e₂ q ∈ directionalCone A u γ ↔
      q ∈ axisEllipse (WithLp.toLp 2 ![coneSectionCenterOffset r θ γ, 0])
        (coneSectionSemiMajor r θ γ) (coneSectionSemiMinor r θ γ) := by
  obtain ⟨hC, hcosγ, hinner, hdiff⟩ :=
    cone_planeEmbed_quad_setup (A := A) hu he₁ he₂ he₁₂ hr hθ hγ hsum hue₁ hue₂ q
  dsimp only at hinner hdiff
  simp only [mem_directionalCone_iff, mem_axisEllipse_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, ← div_pow]
  constructor
  · intro h
    have hsq := (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hcosγ.le)
      ((mul_nonneg (norm_nonneg _) hcosγ.le).trans h)).mpr h
    have hneg : 0 ≤ (r * Real.sin γ * Real.cos γ * Real.cos θ) ^ 2 /
        (Real.cos γ ^ 2 - Real.sin θ ^ 2) * (1 - ((q 0 - coneSectionCenterOffset r θ γ) /
          coneSectionSemiMajor r θ γ) ^ 2 - (q 1 / coneSectionSemiMinor r θ γ) ^ 2) := by
      linarith [hdiff, hsq]
    linarith [nonneg_of_mul_nonneg_right hneg hC]
  · intro h
    have h_inner_pos : 0 < ⟪u, planeEmbed (A + r • u) e₁ e₂ q - A⟫_ℝ := by
      rw [hinner]; exact cone_quad_inner_pos_of_ellipse hr hθ hγ hsum h
    have hC_nonneg : 0 ≤ (r * Real.sin γ * Real.cos γ * Real.cos θ) ^ 2 /
        (Real.cos γ ^ 2 - Real.sin θ ^ 2) * (1 - ((q 0 - coneSectionCenterOffset r θ γ) /
          coneSectionSemiMajor r θ γ) ^ 2 - (q 1 / coneSectionSemiMinor r θ γ) ^ 2) :=
      mul_nonneg hC.le (by linarith)
    exact (sq_le_sq₀ (mul_nonneg (norm_nonneg _) hcosγ.le) h_inner_pos.le).mp
      (by linarith [hdiff, hC_nonneg])

/-- Coordinate-sum form of `mem_directionalCone_planeEmbed_iff`. -/
theorem mem_directionalCone_add_smul_iff {A u e₁ e₂ : V} (hu : ‖u‖ = 1) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {r θ γ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2))
    (hsum : θ + γ < Real.pi / 2) (hue₁ : ⟪u, e₁⟫_ℝ = Real.sin θ) (hue₂ : ⟪u, e₂⟫_ℝ = 0)
    (s y : ℝ) :
    A + r • u + s • e₁ + y • e₂ ∈ directionalCone A u γ ↔
      ((s - coneSectionCenterOffset r θ γ) / coneSectionSemiMajor r θ γ) ^ 2 +
        (y / coneSectionSemiMinor r θ γ) ^ 2 ≤ 1 := by
  have h := mem_directionalCone_planeEmbed_iff (A := A) hu he₁ he₂ he₁₂ hr hθ hγ hsum hue₁ hue₂
    (WithLp.toLp 2 ![s, y])
  rw [planeEmbed_toLp] at h; simpa [mem_axisEllipse_iff, div_pow] using h

/-- Exact boundary equivalence: `planeEmbed (A + r • u) e₁ e₂ q ∈ directionalConeBoundary A u γ`
iff `q ∈ axisEllipseBoundary (WithLp.toLp 2 ![s_c, 0]) α β`. -/
theorem mem_directionalConeBoundary_planeEmbed_iff {A u e₁ e₂ : V} (hu : ‖u‖ = 1)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {r θ γ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2))
    (hsum : θ + γ < Real.pi / 2) (hue₁ : ⟪u, e₁⟫_ℝ = Real.sin θ) (hue₂ : ⟪u, e₂⟫_ℝ = 0)
    (q : EuclideanSpace ℝ (Fin 2)) :
    planeEmbed (A + r • u) e₁ e₂ q ∈ directionalConeBoundary A u γ ↔
      q ∈ axisEllipseBoundary (WithLp.toLp 2 ![coneSectionCenterOffset r θ γ, 0])
        (coneSectionSemiMajor r θ γ) (coneSectionSemiMinor r θ γ) := by
  obtain ⟨hC, hcosγ, hinner, hdiff⟩ :=
    cone_planeEmbed_quad_setup (A := A) hu he₁ he₂ he₁₂ hr hθ hγ hsum hue₁ hue₂ q
  dsimp only at hinner hdiff
  simp only [mem_directionalConeBoundary_iff, mem_axisEllipseBoundary_iff, Matrix.cons_val_zero,
    Matrix.cons_val_one, sub_zero, ← div_pow]
  constructor
  · intro h
    have hsq : (‖planeEmbed (A + r • u) e₁ e₂ q - A‖ * Real.cos γ) ^ 2 =
        ⟪u, planeEmbed (A + r • u) e₁ e₂ q - A⟫_ℝ ^ 2 := by rw [h]
    have hz : ⟪u, planeEmbed (A + r • u) e₁ e₂ q - A⟫_ℝ ^ 2 -
        (‖planeEmbed (A + r • u) e₁ e₂ q - A‖ * Real.cos γ) ^ 2 = 0 := by linarith [hsq]
    rw [hdiff] at hz
    rcases mul_eq_zero.mp hz with hC0 | h10
    · exact absurd hC0 hC.ne'
    · linarith
  · intro h
    have h_inner_pos : 0 < ⟪u, planeEmbed (A + r • u) e₁ e₂ q - A⟫_ℝ := by
      rw [hinner]; exact cone_quad_inner_pos_of_ellipse hr hθ hγ hsum h.le
    have hC0 : (r * Real.sin γ * Real.cos γ * Real.cos θ) ^ 2 /
        (Real.cos γ ^ 2 - Real.sin θ ^ 2) * (1 - ((q 0 - coneSectionCenterOffset r θ γ) /
          coneSectionSemiMajor r θ γ) ^ 2 - (q 1 / coneSectionSemiMinor r θ γ) ^ 2) = 0 := by
      rw [show 1 - ((q 0 - coneSectionCenterOffset r θ γ) / coneSectionSemiMajor r θ γ) ^ 2 -
        (q 1 / coneSectionSemiMinor r θ γ) ^ 2 = 0 by linarith, mul_zero]
    exact (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) hcosγ.le) h_inner_pos.le).mp
      (by linarith [hdiff, hC0])

/-- Coordinate-sum form of `mem_directionalConeBoundary_planeEmbed_iff`. -/
theorem mem_directionalConeBoundary_add_smul_iff {A u e₁ e₂ : V} (hu : ‖u‖ = 1) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) {r θ γ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2))
    (hsum : θ + γ < Real.pi / 2) (hue₁ : ⟪u, e₁⟫_ℝ = Real.sin θ) (hue₂ : ⟪u, e₂⟫_ℝ = 0)
    (s y : ℝ) :
    A + r • u + s • e₁ + y • e₂ ∈ directionalConeBoundary A u γ ↔
      ((s - coneSectionCenterOffset r θ γ) / coneSectionSemiMajor r θ γ) ^ 2 +
        (y / coneSectionSemiMinor r θ γ) ^ 2 = 1 := by
  have h := mem_directionalConeBoundary_planeEmbed_iff (A := A) hu he₁ he₂ he₁₂ hr hθ hγ hsum
    hue₁ hue₂ (WithLp.toLp 2 ![s, y])
  rw [planeEmbed_toLp] at h; simpa [mem_axisEllipseBoundary_iff, div_pow] using h

/-- Preimage characterization of `conePlaneSection` under `planeEmbed (A + r • u) e₁ e₂`. -/
theorem preimage_planeEmbed_conePlaneSection {A u e₁ e₂ n : V} (hu : ‖u‖ = 1) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (he₁n : ⟪e₁, n⟫_ℝ = 0) (he₂n : ⟪e₂, n⟫_ℝ = 0)
    {r θ γ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) (hsum : θ + γ < Real.pi / 2)
    (hue₁ : ⟪u, e₁⟫_ℝ = Real.sin θ) (hue₂ : ⟪u, e₂⟫_ℝ = 0) :
    planeEmbed (A + r • u) e₁ e₂ ⁻¹' conePlaneSection A u γ (A + r • u) n =
      axisEllipse (WithLp.toLp 2 ![coneSectionCenterOffset r θ γ, 0])
        (coneSectionSemiMajor r θ γ) (coneSectionSemiMinor r θ γ) := by
  ext q; simp only [Set.mem_preimage, mem_conePlaneSection_iff]
  exact ⟨fun ⟨hq, _⟩ ↦
      (mem_directionalCone_planeEmbed_iff hu he₁ he₂ he₁₂ hr hθ hγ hsum hue₁ hue₂ q).mp hq,
    fun hq ↦ ⟨(mem_directionalCone_planeEmbed_iff hu he₁ he₂ he₁₂ hr hθ hγ hsum hue₁ hue₂ q).mpr
      hq, inner_planeEmbed_sub_eq_zero (A + r • u) he₁n he₂n q⟩⟩

/-- Preimage characterization of `conePlaneSectionBoundary` under `planeEmbed`. -/
theorem preimage_planeEmbed_conePlaneSectionBoundary {A u e₁ e₂ n : V} (hu : ‖u‖ = 1)
    (he₁ : ‖e₁‖ = 1) (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (he₁n : ⟪e₁, n⟫_ℝ = 0)
    (he₂n : ⟪e₂, n⟫_ℝ = 0) {r θ γ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) (hsum : θ + γ < Real.pi / 2)
    (hue₁ : ⟪u, e₁⟫_ℝ = Real.sin θ) (hue₂ : ⟪u, e₂⟫_ℝ = 0) :
    planeEmbed (A + r • u) e₁ e₂ ⁻¹' conePlaneSectionBoundary A u γ (A + r • u) n =
      axisEllipseBoundary (WithLp.toLp 2 ![coneSectionCenterOffset r θ γ, 0])
        (coneSectionSemiMajor r θ γ) (coneSectionSemiMinor r θ γ) := by
  ext q; simp only [Set.mem_preimage, mem_conePlaneSectionBoundary_iff]
  exact ⟨fun ⟨hq, _⟩ ↦
      (mem_directionalConeBoundary_planeEmbed_iff hu he₁ he₂ he₁₂ hr hθ hγ hsum hue₁ hue₂ q).mp
        hq,
    fun hq ↦ ⟨(mem_directionalConeBoundary_planeEmbed_iff hu he₁ he₂ he₁₂ hr hθ hγ hsum
      hue₁ hue₂ q).mpr hq, inner_planeEmbed_sub_eq_zero (A + r • u) he₁n he₂n q⟩⟩

end PlanarEllipseEquivalence

/-! ### Three-Dimensional Orthonormal Frame Existence, Area, and Compactness -/

section ThreeDimSectionArea

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Right-inverse `planeEmbed B (b 0) (b 1) (planeCoord B (b 0) (b 1) x) = x` on
`{x : V | ⟪x - B, b 2⟫_ℝ = 0}` for `b : OrthonormalBasis (Fin 3) ℝ V`. -/
theorem planeEmbed_planeCoord (b : OrthonormalBasis (Fin 3) ℝ V) (B : V) {x : V}
    (hx : ⟪x - B, b 2⟫_ℝ = 0) : planeEmbed B (b 0) (b 1) (planeCoord B (b 0) (b 1) x) = x := by
  have hsum := b.sum_repr' (x - B); rw [Fin.sum_univ_three] at hsum
  have h2 : ⟪b 2, x - B⟫_ℝ = 0 := by rw [real_inner_comm, hx]
  have h0 : ⟪x - B, b 0⟫_ℝ = ⟪b 0, x - B⟫_ℝ := real_inner_comm _ _
  have h1 : ⟪x - B, b 1⟫_ℝ = ⟪b 1, x - B⟫_ℝ := real_inner_comm _ _
  rw [planeEmbed_def, planeCoord_apply_zero, planeCoord_apply_one, h0, h1]
  calc B + ⟪b 0, x - B⟫_ℝ • b 0 + ⟪b 1, x - B⟫_ℝ • b 1
        = B + (⟪b 0, x - B⟫_ℝ • b 0 + ⟪b 1, x - B⟫_ℝ • b 1 +
            ⟪b 2, x - B⟫_ℝ • b 2) := by rw [h2, zero_smul, add_zero, add_assoc]
    _ = B + (x - B) := by rw [hsum]
    _ = x := add_sub_cancel B x

/-- Existence of an adapted orthonormal basis `b : OrthonormalBasis (Fin 3) ℝ V` with `b 2 = n` and
`u = Real.cos θ • n + Real.sin θ • b 0`. -/
theorem exists_orthonormalBasis_conePlaneSection [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 3) {u n : V} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) {θ : ℝ}
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) (hun : ⟪u, n⟫_ℝ = Real.cos θ) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ V, b 2 = n ∧ u = Real.cos θ • n + Real.sin θ • b 0 := by
  have hcard : Module.finrank ℝ V = Fintype.card (Fin 3) := by simpa using hdim
  by_cases hθ0 : θ = 0
  · subst hθ0
    have hun1 : ⟪u, n⟫_ℝ = 1 := by simpa using hun
    have hdiff_sq : ‖u - n‖ ^ 2 = 0 := by rw [norm_sub_sq_real, hu, hn, hun1]; norm_num
    have hu_eq : u = n := sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hdiff_sq))
    let v : Fin 3 → V := ![0, 0, n]; let s : Set (Fin 3) := {2}
    have hv : Orthonormal ℝ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [s, Set.mem_singleton_iff] at hi hj; subst hi hj; simp [v, hn]
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
    exact ⟨b, by simpa [v] using hb 2 (Set.mem_singleton (2 : Fin 3)), by simp [hu_eq]⟩
  · have hsin := sin_pos_Ioo ⟨lt_of_le_of_ne hθ.1 (Ne.symm hθ0), hθ.2⟩
    set e₁ : V := (Real.sin θ)⁻¹ • (u - Real.cos θ • n)
    have he₁n : ⟪e₁, n⟫_ℝ = 0 := by
      dsimp [e₁]; rw [real_inner_smul_left, inner_sub_left, real_inner_smul_left,
        inner_self_eq_one hn, hun]; ring
    have hne₁ : ⟪n, e₁⟫_ℝ = 0 := by rw [real_inner_comm, he₁n]
    have he₁_sq : ‖e₁‖ ^ 2 = 1 := by
      dsimp [e₁]
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hsin.le), mul_pow, norm_sub_sq_real,
        norm_smul, Real.norm_eq_abs, hu, hn, mul_one, sq_abs, real_inner_smul_right, hun]
      have hsub : 1 ^ 2 - 2 * (Real.cos θ * Real.cos θ) + Real.cos θ ^ 2 = Real.sin θ ^ 2 := by
        linear_combination -Real.cos_sq_add_sin_sq θ
      rw [hsub, inv_pow, inv_mul_cancel₀ (sq_pos_of_pos hsin).ne']
    have he₁ : ‖e₁‖ = 1 := by nlinarith [norm_nonneg e₁]
    let v : Fin 3 → V := ![e₁, 0, n]; let s : Set (Fin 3) := {0, 2}
    have hv : Orthonormal ℝ (s.domRestrict v) := by
      rw [orthonormal_iff_ite]; rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [s, Set.mem_insert_iff, Set.mem_singleton_iff] at hi hj
      rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
      · simp [v, he₁]
      · simp [v, he₁n]
      · simp [v, hne₁]
      · simp [v, hn]
    obtain ⟨b, hb⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq hcard hv
    refine ⟨b, by simpa [v] using hb 2 (by simp [s]), ?_⟩
    have hb0 : b 0 = e₁ := by simpa [v] using hb 0 (by simp [s])
    rw [hb0]; dsimp [e₁]; rw [smul_smul, mul_inv_cancel₀ hsin.ne', one_smul]; abel

private lemma cone_tilt_basis_inners (b : OrthonormalBasis (Fin 3) ℝ V) {u n : V} {θ : ℝ}
    (hb2 : b 2 = n) (hu_eq : u = Real.cos θ • n + Real.sin θ • b 0) :
    ‖b 0‖ = 1 ∧ ‖b 1‖ = 1 ∧ ⟪b 0, b 1⟫_ℝ = 0 ∧ ⟪b 0, n⟫_ℝ = 0 ∧ ⟪b 1, n⟫_ℝ = 0 ∧
      ⟪u, b 0⟫_ℝ = Real.sin θ ∧ ⟪u, b 1⟫_ℝ = 0 := by
  have he₁ := b.orthonormal.1 0; have hb01 := b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
  have hb0n : ⟪b 0, n⟫_ℝ = 0 := by rw [← hb2]; exact b.orthonormal.2 (by decide)
  have hb1n : ⟪b 1, n⟫_ℝ = 0 := by rw [← hb2]; exact b.orthonormal.2 (by decide)
  have hnb0 : ⟪n, b 0⟫_ℝ = 0 := by rw [real_inner_comm, hb0n]
  have hnb1 : ⟪n, b 1⟫_ℝ = 0 := by rw [real_inner_comm, hb1n]
  refine ⟨he₁, b.orthonormal.1 1, hb01, hb0n, hb1n, ?_, ?_⟩
  · simp only [hu_eq, inner_add_left, real_inner_smul_left, hnb0, inner_self_eq_one he₁]; ring
  · simp only [hu_eq, inner_add_left, real_inner_smul_left, hnb1, hb01]; ring

private lemma image_planeEmbed_of_preimage (b : OrthonormalBasis (Fin 3) ℝ V) (B : V)
    {S : Set V} {E : Set (EuclideanSpace ℝ (Fin 2))}
    (hS : ∀ x ∈ S, ⟪x - B, b 2⟫_ℝ = 0) (hpre : planeEmbed B (b 0) (b 1) ⁻¹' S = E) :
    planeEmbed B (b 0) (b 1) '' E = S := by
  ext x
  refine ⟨fun ⟨q, hq, hqx⟩ ↦ by rw [← hpre] at hq; exact hqx ▸ hq, fun hx ↦ ?_⟩
  refine ⟨planeCoord B (b 0) (b 1) x, ?_, planeEmbed_planeCoord b B (hS x hx)⟩
  rw [← hpre, Set.mem_preimage, planeEmbed_planeCoord b B (hS x hx)]; exact hx

/-- Image of `axisEllipse` under `planeEmbed (A + r • u) (b 0) (b 1)` equals
`conePlaneSection A u γ (A + r • u) (b 2)`. -/
theorem image_planeEmbed_conePlaneSection (b : OrthonormalBasis (Fin 3) ℝ V) {A u : V}
    (hu : ‖u‖ = 1) {r θ γ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) (hsum : θ + γ < Real.pi / 2)
    (hue₁ : ⟪u, b 0⟫_ℝ = Real.sin θ) (hue₂ : ⟪u, b 1⟫_ℝ = 0) :
    planeEmbed (A + r • u) (b 0) (b 1) ''
        axisEllipse (WithLp.toLp 2 ![coneSectionCenterOffset r θ γ, 0])
          (coneSectionSemiMajor r θ γ) (coneSectionSemiMinor r θ γ) =
      conePlaneSection A u γ (A + r • u) (b 2) :=
  image_planeEmbed_of_preimage b (A + r • u) (fun _ hx ↦ (mem_conePlaneSection_iff.mp hx).2)
    (preimage_planeEmbed_conePlaneSection hu (b.orthonormal.1 0) (b.orthonormal.1 1)
      (b.orthonormal.2 (by decide)) (b.orthonormal.2 (by decide)) (b.orthonormal.2 (by decide))
      hr hθ hγ hsum hue₁ hue₂)

/-- Image of `conePlaneSection A u γ (A + r • u) (b 2)` under `planeCoord` equals `axisEllipse`. -/
theorem image_planeCoord_conePlaneSection (b : OrthonormalBasis (Fin 3) ℝ V) {A u : V}
    (hu : ‖u‖ = 1) {r θ γ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) (hsum : θ + γ < Real.pi / 2)
    (hue₁ : ⟪u, b 0⟫_ℝ = Real.sin θ) (hue₂ : ⟪u, b 1⟫_ℝ = 0) :
    planeCoord (A + r • u) (b 0) (b 1) '' conePlaneSection A u γ (A + r • u) (b 2) =
      axisEllipse (WithLp.toLp 2 ![coneSectionCenterOffset r θ γ, 0])
        (coneSectionSemiMajor r θ γ) (coneSectionSemiMinor r θ γ) := by
  have he₁ := b.orthonormal.1 0; have he₂ := b.orthonormal.1 1
  have he₁₂ := b.orthonormal.2 (by decide : (0 : Fin 3) ≠ 1)
  rw [← image_planeEmbed_conePlaneSection b hu hr hθ hγ hsum hue₁ hue₂, Set.image_image]; ext q
  exact ⟨fun ⟨p, hp, hpq⟩ ↦ by
      dsimp only at hpq; rw [planeCoord_planeEmbed (A + r • u) he₁ he₂ he₁₂ p] at hpq
      exact hpq ▸ hp,
    fun hq ↦ ⟨q, hq, planeCoord_planeEmbed (A + r • u) he₁ he₂ he₁₂ q⟩⟩

/-- Image of `axisEllipseBoundary` under `planeEmbed (A + r • u) (b 0) (b 1)` equals
`conePlaneSectionBoundary A u γ (A + r • u) (b 2)`. -/
theorem image_planeEmbed_conePlaneSectionBoundary (b : OrthonormalBasis (Fin 3) ℝ V) {A u : V}
    (hu : ‖u‖ = 1) {r θ γ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) (hsum : θ + γ < Real.pi / 2)
    (hue₁ : ⟪u, b 0⟫_ℝ = Real.sin θ) (hue₂ : ⟪u, b 1⟫_ℝ = 0) :
    planeEmbed (A + r • u) (b 0) (b 1) ''
        axisEllipseBoundary (WithLp.toLp 2 ![coneSectionCenterOffset r θ γ, 0])
          (coneSectionSemiMajor r θ γ) (coneSectionSemiMinor r θ γ) =
      conePlaneSectionBoundary A u γ (A + r • u) (b 2) :=
  image_planeEmbed_of_preimage b (A + r • u)
    (fun _ hx ↦ (mem_conePlaneSectionBoundary_iff.mp hx).2)
    (preimage_planeEmbed_conePlaneSectionBoundary hu (b.orthonormal.1 0) (b.orthonormal.1 1)
      (b.orthonormal.2 (by decide)) (b.orthonormal.2 (by decide)) (b.orthonormal.2 (by decide))
      hr hθ hγ hsum hue₁ hue₂)

/-- Exact planar Lebesgue area `π * α * β` of
`planeEmbed (A + r • u) e₁ e₂ ⁻¹' conePlaneSection A u γ (A + r • u) n`. -/
theorem measureReal_preimage_conePlaneSection {A u e₁ e₂ n : V} (hu : ‖u‖ = 1) (he₁ : ‖e₁‖ = 1)
    (he₂ : ‖e₂‖ = 1) (he₁₂ : ⟪e₁, e₂⟫_ℝ = 0) (he₁n : ⟪e₁, n⟫_ℝ = 0) (he₂n : ⟪e₂, n⟫_ℝ = 0)
    {r θ γ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) (hsum : θ + γ < Real.pi / 2)
    (hue₁ : ⟪u, e₁⟫_ℝ = Real.sin θ) (hue₂ : ⟪u, e₂⟫_ℝ = 0) :
    volume.real (planeEmbed (A + r • u) e₁ e₂ ⁻¹' conePlaneSection A u γ (A + r • u) n) =
      Real.pi * coneSectionSemiMajor r θ γ * coneSectionSemiMinor r θ γ := by
  rw [preimage_planeEmbed_conePlaneSection hu he₁ he₂ he₁₂ he₁n he₂n hr hθ hγ hsum hue₁ hue₂,
    measureReal_axisEllipse _ (coneSectionSemiMajor_pos hr hθ hγ hsum)
      (coneSectionSemiMinor_pos hr hθ hγ hsum)]

private lemma planeEmbed_orth_eq (b b' : OrthonormalBasis (Fin 3) ℝ V) (hn : b' 2 = b 2)
    (q : EuclideanSpace ℝ (Fin 2)) :
    planeEmbed 0 (b 0) (b 1) (planeCoord 0 (b 0) (b 1) (q 0 • b' 0 + q 1 • b' 1)) =
      q 0 • b' 0 + q 1 • b' 1 := by
  refine planeEmbed_planeCoord b 0 ?_
  rw [sub_zero, ← hn, inner_add_left, real_inner_smul_left, real_inner_smul_left,
    b'.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2),
    b'.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)]; ring

private noncomputable def planeChangeLinearIsometryEquiv
    (b b' : OrthonormalBasis (Fin 3) ℝ V) (hn : b' 2 = b 2) :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun q := planeCoord 0 (b 0) (b 1) (q 0 • b' 0 + q 1 • b' 1)
  invFun p := planeCoord 0 (b' 0) (b' 1) (p 0 • b 0 + p 1 • b 1)
  map_add' q₁ q₂ := by
    ext i; fin_cases i <;>
      simp [planeCoord_apply_zero, planeCoord_apply_one, add_smul, inner_add_left] <;> ring
  map_smul' c q := by
    ext i; fin_cases i <;>
      simp [planeCoord_apply_zero, planeCoord_apply_one, inner_add_left, real_inner_smul_left] <;>
      ring
  left_inv q := by
    dsimp only; have h0 := planeEmbed_orth_eq b b' hn q; rw [planeEmbed_def, zero_add] at h0
    rw [h0]; simpa [planeEmbed_def] using planeCoord_planeEmbed 0 (b'.orthonormal.1 0)
      (b'.orthonormal.1 1) (b'.orthonormal.2 (by decide)) q
  right_inv p := by
    dsimp only; have h0 := planeEmbed_orth_eq b' b hn.symm p; rw [planeEmbed_def, zero_add] at h0
    rw [h0]; simpa [planeEmbed_def] using planeCoord_planeEmbed 0 (b.orthonormal.1 0)
      (b.orthonormal.1 1) (b.orthonormal.2 (by decide)) p
  norm_map' q := by
    change ‖planeCoord 0 (b 0) (b 1) (q 0 • b' 0 + q 1 • b' 1)‖ = ‖q‖
    set v : V := q 0 • b' 0 + q 1 • b' 1
    have hv2 : ⟪v, b 2⟫_ℝ = 0 := by
      rw [← hn]; simp [v, inner_add_left, real_inner_smul_left,
        b'.orthonormal.2 (by decide : (0 : Fin 3) ≠ 2),
        b'.orthonormal.2 (by decide : (1 : Fin 3) ≠ 2)]
    have hsq_b : ‖planeCoord 0 (b 0) (b 1) v‖ ^ 2 = ‖v‖ ^ 2 := by
      have h1 : ‖planeCoord 0 (b 0) (b 1) v‖ ^ 2 = ⟪v, b 0⟫_ℝ ^ 2 + ⟪v, b 1⟫_ℝ ^ 2 := by
        simpa using norm_sq_fin_two (planeCoord 0 (b 0) (b 1) v)
      have h2 : ‖v‖ ^ 2 = ∑ i : Fin 3, ‖b.repr v i‖ ^ 2 := by
        rw [← b.repr.norm_map v, EuclideanSpace.norm_sq_eq]
      have hr0 : ‖b.repr v 0‖ ^ 2 = ⟪v, b 0⟫_ℝ ^ 2 := by
        rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs, real_inner_comm]
      have hr1 : ‖b.repr v 1‖ ^ 2 = ⟪v, b 1⟫_ℝ ^ 2 := by
        rw [b.repr_apply_apply, Real.norm_eq_abs, sq_abs, real_inner_comm]
      have hr2 : ‖b.repr v 2‖ ^ 2 = 0 := by
        rw [b.repr_apply_apply, real_inner_comm, hv2, norm_zero, sq, mul_zero]
      rw [h1, h2, Fin.sum_univ_three, hr0, hr1, hr2, add_zero]
    have hsq_q : ‖v‖ ^ 2 = ‖q‖ ^ 2 := by
      rw [norm_sq_fin_two q]; exact norm_sq_smul_add_smul (b'.orthonormal.1 0)
        (b'.orthonormal.1 1) (b'.orthonormal.2 (by decide)) (q 0) (q 1)
    nlinarith [norm_nonneg (planeCoord 0 (b 0) (b 1) v), norm_nonneg q]

/-- Frame-invariant 2D planar area theorem in any 3-dimensional real inner product space `V`:
every orthonormal basis `b'` with `b' 2 = n` yields
`volume.real (planeEmbed (A + r • u) (b' 0) (b' 1) ⁻¹' conePlaneSection A u γ (A + r • u) n) =`
`Real.pi * α * β`. -/
theorem measureReal_preimage_conePlaneSection_of_normal [FiniteDimensional ℝ V]
    (hdim : Module.finrank ℝ V = 3) {A u n : V} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1)
    {r θ γ : ℝ} (hr : 0 < r) (hθ : θ ∈ Set.Ico 0 (Real.pi / 2))
    (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2)) (hsum : θ + γ < Real.pi / 2)
    (hun : ⟪u, n⟫_ℝ = Real.cos θ) (b' : OrthonormalBasis (Fin 3) ℝ V) (hb' : b' 2 = n) :
    volume.real (planeEmbed (A + r • u) (b' 0) (b' 1) ⁻¹'
        conePlaneSection A u γ (A + r • u) n) =
      Real.pi * coneSectionSemiMajor r θ γ * coneSectionSemiMinor r θ γ := by
  obtain ⟨b, hb2, hu_eq⟩ := exists_orthonormalBasis_conePlaneSection hdim hu hn hθ hun
  obtain ⟨he₁, he₂, hb01, hb0n, hb1n, hue₁, hue₂⟩ := cone_tilt_basis_inners b hb2 hu_eq
  let R := planeChangeLinearIsometryEquiv b b' (hb'.trans hb2.symm)
  have hcompat : ∀ q : EuclideanSpace ℝ (Fin 2),
      planeEmbed (A + r • u) (b' 0) (b' 1) q = planeEmbed (A + r • u) (b 0) (b 1) (R q) := by
    intro q
    have h0 := planeEmbed_orth_eq b b' (hb'.trans hb2.symm) q
    rw [planeEmbed_def, zero_add] at h0
    rw [planeEmbed_def, planeEmbed_def, add_assoc (A + r • u), add_assoc (A + r • u)]
    congr 1; exact h0.symm
  have hpre_eq :
      planeEmbed (A + r • u) (b' 0) (b' 1) ⁻¹' conePlaneSection A u γ (A + r • u) n =
        R ⁻¹' (planeEmbed (A + r • u) (b 0) (b 1) ⁻¹' conePlaneSection A u γ (A + r • u) n) := by
    ext q; simp only [Set.mem_preimage, hcompat q]
  rw [hpre_eq, preimage_planeEmbed_conePlaneSection hu he₁ he₂ hb01 hb0n hb1n hr hθ hγ hsum hue₁
    hue₂, measureReal_def, R.measurePreserving.measure_preimage
    (measurableSet_axisEllipse _ _ _).nullMeasurableSet, ← measureReal_def,
    measureReal_axisEllipse _ (coneSectionSemiMajor_pos hr hθ hγ hsum)
      (coneSectionSemiMinor_pos hr hθ hγ hsum)]

/-- Compactness of `conePlaneSection A u γ (A + r • u) n` in any 3-dimensional real inner
product space `V`. -/
theorem isCompact_conePlaneSection [FiniteDimensional ℝ V] (hdim : Module.finrank ℝ V = 3)
    {A u n : V} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) {r θ γ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2))
    (hsum : θ + γ < Real.pi / 2) (hun : ⟪u, n⟫_ℝ = Real.cos θ) :
    IsCompact (conePlaneSection A u γ (A + r • u) n) := by
  obtain ⟨b, hb2, hu_eq⟩ := exists_orthonormalBasis_conePlaneSection hdim hu hn hθ hun
  obtain ⟨_, _, _, _, _, hue₁, hue₂⟩ := cone_tilt_basis_inners b hb2 hu_eq
  rw [← hb2, ← image_planeEmbed_conePlaneSection b hu hr hθ hγ hsum hue₁ hue₂]
  exact (isCompact_axisEllipse _ (coneSectionSemiMajor_pos hr hθ hγ hsum)
    (coneSectionSemiMinor_pos hr hθ hγ hsum)).image (continuous_planeEmbed (A + r • u) (b 0) (b 1))

/-- Specialization to `EuclideanSpace ℝ (Fin 3)`: adapted basis, ellipse bijection, and area
`π * α * β`. -/
theorem exists_orthonormalBasis_conePlaneSection_euclideanSpace_fin_three
    {A u n : EuclideanSpace ℝ (Fin 3)} (hu : ‖u‖ = 1) (hn : ‖n‖ = 1) {r θ γ : ℝ} (hr : 0 < r)
    (hθ : θ ∈ Set.Ico 0 (Real.pi / 2)) (hγ : γ ∈ Set.Ioo 0 (Real.pi / 2))
    (hsum : θ + γ < Real.pi / 2) (hun : ⟪u, n⟫_ℝ = Real.cos θ) :
    ∃ b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3)),
      b 2 = n ∧ u = Real.cos θ • n + Real.sin θ • b 0 ∧
        planeEmbed (A + r • u) (b 0) (b 1) ''
            axisEllipse (WithLp.toLp 2 ![coneSectionCenterOffset r θ γ, 0])
              (coneSectionSemiMajor r θ γ) (coneSectionSemiMinor r θ γ) =
          conePlaneSection A u γ (A + r • u) n ∧
        planeCoord (A + r • u) (b 0) (b 1) '' conePlaneSection A u γ (A + r • u) n =
          axisEllipse (WithLp.toLp 2 ![coneSectionCenterOffset r θ γ, 0])
            (coneSectionSemiMajor r θ γ) (coneSectionSemiMinor r θ γ) ∧
        volume.real (planeEmbed (A + r • u) (b 0) (b 1) ⁻¹'
            conePlaneSection A u γ (A + r • u) n) =
          Real.pi * coneSectionSemiMajor r θ γ * coneSectionSemiMinor r θ γ := by
  obtain ⟨b, hb2, hu_eq⟩ := exists_orthonormalBasis_conePlaneSection
    (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 3)) hu hn hθ hun
  obtain ⟨he₁, he₂, hb01, hb0n, hb1n, hue₁, hue₂⟩ := cone_tilt_basis_inners b hb2 hu_eq
  exact ⟨b, hb2, hu_eq,
    hb2 ▸ image_planeEmbed_conePlaneSection b hu hr hθ hγ hsum hue₁ hue₂,
    hb2 ▸ image_planeCoord_conePlaneSection b hu hr hθ hγ hsum hue₁ hue₂,
    measureReal_preimage_conePlaneSection hu he₁ he₂ hb01 hb0n hb1n hr hθ hγ hsum hue₁ hue₂⟩

end ThreeDimSectionArea

/-! ### Concrete Non-Degenerate Witnesses -/

section Witnesses

private lemma stdBasis3_orth :
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let n : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    ‖e₁‖ = 1 ∧ ‖e₂‖ = 1 ∧ ‖n‖ = 1 ∧ ⟪e₁, e₂⟫_ℝ = 0 ∧ ⟪e₁, n⟫_ℝ = 0 ∧ ⟪e₂, n⟫_ℝ = 0 := by
  refine ⟨by simp [PiLp.norm_single], by simp [PiLp.norm_single], by simp [PiLp.norm_single], ?_,
    ?_, ?_⟩ <;> simp [EuclideanSpace.inner_single_right]

private lemma inner_self_add_smul_orth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u e₂ : V} (hu : ‖u‖ = 1) (hue₂ : ⟪u, e₂⟫_ℝ = 0) (c : ℝ) : ⟪u, u + c • e₂⟫_ℝ = 1 := by
  rw [inner_add_right, real_inner_smul_right, inner_self_eq_one hu, hue₂, mul_zero, add_zero]

private lemma norm_sq_add_smul_orth {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {u e₂ : V} (hu : ‖u‖ = 1) (he₂ : ‖e₂‖ = 1) (hue₂ : ⟪u, e₂⟫_ℝ = 0) (c : ℝ) :
    ‖u + c • e₂‖ ^ 2 = 1 + c ^ 2 := by
  simpa using norm_sq_smul_add_smul hu he₂ hue₂ 1 c

/-- Non-degenerate parameter witness at `(r, θ, γ) = (1, π / 6, π / 12)`. -/
theorem conePlaneSection_parameters_witness :
    let θ := Real.pi / 6; let γ := Real.pi / 12
    0 < coneSectionFarVertexDist 1 θ γ ∧ 0 < coneSectionNearVertexDist 1 θ γ ∧
      0 < coneSectionCenterOffset 1 θ γ ∧
      coneSectionSemiMajor 1 θ γ < coneSectionFarVertexDist 1 θ γ ∧
      0 < coneSectionSemiMinor 1 θ γ ∧
      coneSectionSemiMinor 1 θ γ < coneSectionSemiMajor 1 θ γ ∧
      coneSectionEccentricity θ γ ∈ Set.Ioo 0 1 := by
  have hθ : Real.pi / 6 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hθ' : Real.pi / 6 ∈ Set.Ico 0 (Real.pi / 2) := ⟨hθ.1.le, hθ.2⟩
  have hγ : Real.pi / 12 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsum : Real.pi / 6 + Real.pi / 12 < Real.pi / 2 := by linarith [Real.pi_pos]
  exact ⟨coneSectionFarVertexDist_pos one_pos hθ' hγ hsum,
    coneSectionNearVertexDist_pos one_pos hθ' hγ,
    coneSectionCenterOffset_pos one_pos hγ hsum hθ,
    coneSectionSemiMajor_lt_farVertexDist one_pos hγ hsum hθ,
    coneSectionSemiMinor_pos one_pos hθ' hγ hsum,
    coneSectionSemiMinor_lt_semiMajor one_pos hγ hsum hθ,
    coneSectionEccentricity_pos hθ hγ, coneSectionEccentricity_lt_one hθ' hγ hsum⟩

/-- Non-degenerate positive, boundary, negative, and area witnesses on `EuclideanSpace ℝ (Fin 3)`
at `θ = π / 6`, `γ = π / 12`, `r = 1`. -/
theorem conePlaneSection_membership_witness :
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let n : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let u : EuclideanSpace ℝ (Fin 3) := Real.cos (Real.pi / 6) • n + Real.sin (Real.pi / 6) • e₁
    let B : EuclideanSpace ℝ (Fin 3) := 0 + (1 : ℝ) • u
    B ∈ conePlaneSection 0 u (Real.pi / 12) B n ∧
      B + (1 / 4 : ℝ) • e₂ ∈ conePlaneSection 0 u (Real.pi / 12) B n ∧
      B + coneSectionFarVertexDist 1 (Real.pi / 6) (Real.pi / 12) • e₁ ∈
        conePlaneSectionBoundary 0 u (Real.pi / 12) B n ∧
      B + (1 : ℝ) • e₂ ∉ conePlaneSection 0 u (Real.pi / 12) B n ∧
      B + u ∉ conePlaneSection 0 u (Real.pi / 12) B n ∧
      volume.real (planeEmbed B e₁ e₂ ⁻¹' conePlaneSection 0 u (Real.pi / 12) B n) =
        Real.pi * coneSectionSemiMajor 1 (Real.pi / 6) (Real.pi / 12) *
          coneSectionSemiMinor 1 (Real.pi / 6) (Real.pi / 12) ∧
      0 < volume.real (planeEmbed B e₁ e₂ ⁻¹' conePlaneSection 0 u (Real.pi / 12) B n) := by
  dsimp only
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  set n : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  set u : EuclideanSpace ℝ (Fin 3) := Real.cos (Real.pi / 6) • n + Real.sin (Real.pi / 6) • e₁
  set B : EuclideanSpace ℝ (Fin 3) := 0 + (1 : ℝ) • u
  obtain ⟨he₁, he₂, hn, he₁₂, he₁n, he₂n⟩ := stdBasis3_orth
  obtain ⟨hu, hue₁, hue₂, hun⟩ :=
    orthonormal_frame_of_axis_tilt he₁ hn he₁₂ he₁n he₂n (Real.pi / 6)
  have hθ : Real.pi / 6 ∈ Set.Ico 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hγ : Real.pi / 12 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsum : Real.pi / 6 + Real.pi / 12 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcosγ := cos_pos_Ioo hγ
  have hcos_sq : Real.cos (Real.pi / 12) ^ 2 = (2 + Real.sqrt 3) / 4 := by
    have h2 : Real.cos (Real.pi / 6) = 2 * Real.cos (Real.pi / 12) ^ 2 - 1 := by
      rw [show Real.pi / 6 = 2 * (Real.pi / 12) by ring, Real.cos_two_mul]
    rw [Real.cos_pi_div_six] at h2; linarith
  have hB_eq : B = u := by dsimp only [B]; rw [zero_add, one_smul]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact ⟨add_smul_self_mem_directionalCone hu 0 (Real.pi / 12) (t := 1) zero_le_one, by simp⟩
  · rw [mem_conePlaneSection_iff]
    refine ⟨?_, by rw [add_sub_cancel_left, real_inner_smul_left, he₂n, mul_zero]⟩
    rw [mem_directionalCone_iff, sub_zero, hB_eq, inner_self_add_smul_orth hu hue₂ (1 / 4)]
    have hsqrt3 : Real.sqrt 3 < 30 / 17 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 30 / 17)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hprod_sq : (‖u + (1 / 4 : ℝ) • e₂‖ * Real.cos (Real.pi / 12)) ^ 2 < 1 ^ 2 := by
      rw [mul_pow, norm_sq_add_smul_orth hu he₂ hue₂ (1 / 4), hcos_sq]; linarith
    exact ((sq_lt_sq₀ (mul_nonneg (norm_nonneg _) hcosγ.le) zero_le_one).mp hprod_sq).le
  · have hfar_eq := (coneSectionCenterOffset_add_semiMajor 1 (cos_add_pos_of_mem hθ hγ hsum).ne'
      (cos_sub_pos_of_mem hθ hγ).ne').symm
    have hpt : B + coneSectionFarVertexDist 1 (Real.pi / 6) (Real.pi / 12) • e₁ =
        planeEmbed (0 + (1 : ℝ) • u) e₁ e₂ (WithLp.toLp 2
          ![coneSectionCenterOffset 1 (Real.pi / 6) (Real.pi / 12) +
            coneSectionSemiMajor 1 (Real.pi / 6) (Real.pi / 12), 0]) := by
      rw [planeEmbed_toLp, zero_smul, add_zero, hfar_eq]
    rw [hpt, mem_conePlaneSectionBoundary_iff]
    refine ⟨(mem_directionalConeBoundary_planeEmbed_iff hu he₁ he₂ he₁₂ one_pos hθ hγ hsum
      hue₁ hue₂ _).mpr ?_, inner_planeEmbed_sub_eq_zero B he₁n he₂n _⟩
    simp [mem_axisEllipseBoundary_iff, (coneSectionSemiMajor_pos one_pos hθ hγ hsum).ne']
  · intro h
    have hcone := (mem_conePlaneSection_iff.mp h).1
    rw [mem_directionalCone_iff, sub_zero, hB_eq, inner_self_add_smul_orth hu hue₂ 1] at hcone
    have hsqrt3_pos : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hprod_sq : 1 ^ 2 < (‖u + (1 : ℝ) • e₂‖ * Real.cos (Real.pi / 12)) ^ 2 := by
      rw [mul_pow, norm_sq_add_smul_orth hu he₂ hue₂ 1, hcos_sq]; linarith
    linarith [(sq_lt_sq₀ zero_le_one (mul_nonneg (norm_nonneg _) hcosγ.le)).mp hprod_sq]
  · intro h
    have hplane := (mem_conePlaneSection_iff.mp h).2
    rw [add_sub_cancel_left, hun, Real.cos_pi_div_six] at hplane
    linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 3)]
  · exact measureReal_preimage_conePlaneSection hu he₁ he₂ he₁₂ he₁n he₂n one_pos hθ hγ hsum
      hue₁ hue₂
  · rw [measureReal_preimage_conePlaneSection hu he₁ he₂ he₁₂ he₁n he₂n one_pos hθ hγ hsum
      hue₁ hue₂]
    exact mul_pos (mul_pos Real.pi_pos (coneSectionSemiMajor_pos one_pos hθ hγ hsum))
      (coneSectionSemiMinor_pos one_pos hθ hγ hsum)

/-- Perpendicular circular section witness at `θ = 0`, `γ = π / 4`, `r = 1`. -/
theorem conePlaneSection_circular_witness :
    let e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
    let e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
    let n : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
    let B : EuclideanSpace ℝ (Fin 3) := 0 + (1 : ℝ) • n
    coneSectionCenterOffset 1 0 (Real.pi / 4) = 0 ∧
      coneSectionSemiMajor 1 0 (Real.pi / 4) = 1 ∧
      coneSectionSemiMinor 1 0 (Real.pi / 4) = 1 ∧
      volume.real (planeEmbed B e₁ e₂ ⁻¹' conePlaneSection 0 n (Real.pi / 4) B n) = Real.pi := by
  dsimp only
  set e₁ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 0 1
  set e₂ : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 1 1
  set n : EuclideanSpace ℝ (Fin 3) := EuclideanSpace.single 2 1
  set B : EuclideanSpace ℝ (Fin 3) := 0 + (1 : ℝ) • n
  obtain ⟨he₁, he₂, hn, he₁₂, he₁n, he₂n⟩ := stdBasis3_orth
  have hθ : (0 : ℝ) ∈ Set.Ico 0 (Real.pi / 2) := ⟨le_rfl, by positivity⟩
  have hγ : Real.pi / 4 ∈ Set.Ioo 0 (Real.pi / 2) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have hsum : (0 : ℝ) + Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hcos : Real.cos (Real.pi / 4) ≠ 0 := by rw [Real.cos_pi_div_four]; positivity
  have hα : coneSectionSemiMajor 1 0 (Real.pi / 4) = 1 := by
    rw [coneSectionSemiMajor_zero_mid 1 hcos, Real.tan_pi_div_four, mul_one]
  have hβ : coneSectionSemiMinor 1 0 (Real.pi / 4) = 1 := by
    rw [coneSectionSemiMinor_zero_mid 1 hcos, Real.tan_pi_div_four, mul_one]
  refine ⟨coneSectionCenterOffset_zero_mid 1 (Real.pi / 4), hα, hβ, ?_⟩
  have hue₁ : ⟪n, e₁⟫_ℝ = Real.sin 0 := by rw [real_inner_comm, he₁n, Real.sin_zero]
  have hue₂ : ⟪n, e₂⟫_ℝ = 0 := by rw [real_inner_comm, he₂n]
  rw [measureReal_preimage_conePlaneSection hn he₁ he₂ he₁₂ he₁n he₂n one_pos hθ hγ hsum
    hue₁ hue₂, hα, hβ, mul_one, mul_one]

end Witnesses

end EuclideanGeometry
