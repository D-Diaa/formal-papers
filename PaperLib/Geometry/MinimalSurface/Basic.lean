module

public import PaperLib.Geometry.MeanCurvatureBernstein.GraphicalHypersurface

/-!
# Ambient Euclidean Projections, Cylindrical Radius, and Vertical Reflection

Baseline Euclidean ambient-space infrastructure on `ℝ³ = EuclideanSpace ℝ (Fin 3)` and the
horizontal base plane `ℝ² = EuclideanSpace ℝ (Fin 2)` for minimal surface theory in `ℝ³`, built
with bundled Mathlib continuous linear maps and linear isometries and bridged to
`TauCeti.graphImmersion`, `TauCeti.graphUpwardNormal`, and `TauCeti.graphAreaElement`.

## Main declarations

- `MinimalSurface.horizontalProj`: orthogonal projection `ℝ³ →L[ℝ] ℝ²`, `(x₀, x₁, x₂) ↦ (x₀, x₁)`.
- `MinimalSurface.heightCoord`: vertical coordinate functional `ℝ³ →L[ℝ] ℝ`, `x ↦ x 2`.
- `MinimalSurface.horizontalIncl`: isometric inclusion `ℝ² →ₗᵢ[ℝ] ℝ³`, `(x₀, x₁) ↦ (x₀, x₁, 0)`.
- `MinimalSurface.heightReflection`: involutive vertical reflection `ℝ³ ≃ₗᵢ[ℝ] ℝ³`,
  `(x₀, x₁, x₂) ↦ (x₀, x₁, -x₂)`.
- `MinimalSurface.cylindricalRadius`: horizontal distance `r(x) = ‖horizontalProj x‖` from the
  vertical `x₂`-axis, with Pythagorean decomposition
  `norm_sq_eq_cylindricalRadius_sq_add_heightCoord_sq`, scaling, reflection invariance, zero-locus
  characterization, and continuity.
- `MinimalSurface.eq_iff_horizontalProj_and_heightCoord`,
  `MinimalSurface.eq_horizontalIncl_add_heightCoord`: cylindrical extensionality and orthogonal
  decomposition in `ℝ³`.
- `MinimalSurface.graphImmersion_zero_of_eq_zero`: origin preservation for
  `TauCeti.graphImmersion u` when `u 0 = 0`.
- `MinimalSurface.witness_vertical_axis`, `MinimalSurface.witness_horizontal_plane`: nontrivial
  separating witnesses on `ℝ³`.
-/

public section

namespace MinimalSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Horizontal projection `ℝ³ →L[ℝ] ℝ²` -/

/-- Orthogonal projection `ℝ³ →L[ℝ] ℝ²` onto the horizontal `(x₀, x₁)`-plane. -/
noncomputable def horizontalProj : ℝ³ →L[ℝ] ℝ² :=
  LinearMap.mkContinuous
    { toFun := fun x ↦ WithLp.toLp 2 fun i : Fin 2 ↦ x i.castSucc
      map_add' := fun _ _ ↦ by ext i; rfl
      map_smul' := fun _ _ ↦ by ext i; rfl }
    1
    fun x ↦ by
      rw [one_mul]
      refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_three]
      exact le_add_of_nonneg_right (sq_nonneg (x 2))

/-- Unfolding identity for `horizontalProj` at `x : ℝ³`. -/
theorem horizontalProj_def (x : ℝ³) :
    horizontalProj x = WithLp.toLp 2 fun i : Fin 2 ↦ x i.castSucc := by rfl

/-- General coordinate evaluation of `horizontalProj`. -/
theorem horizontalProj_apply (x : ℝ³) (i : Fin 2) : horizontalProj x i = x i.castSucc := by rfl

/-- First coordinate of `horizontalProj x`. -/
@[simp, grind =] theorem horizontalProj_apply_zero (x : ℝ³) : horizontalProj x 0 = x 0 := by rfl

/-- Second coordinate of `horizontalProj x`. -/
@[simp, grind =] theorem horizontalProj_apply_one (x : ℝ³) : horizontalProj x 1 = x 1 := by rfl

/-- Orthogonal projection contracts Euclidean norm: `‖horizontalProj x‖ ≤ ‖x‖`. -/
theorem norm_horizontalProj_le (x : ℝ³) : ‖horizontalProj x‖ ≤ ‖x‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_two, Fin.sum_univ_three]
  simp only [horizontalProj_apply_zero, horizontalProj_apply_one]
  exact le_add_of_nonneg_right (sq_nonneg (x 2))

/-- Horizontal projection of the `e₀` basis vector in `ℝ³`. -/
@[simp, grind =] theorem horizontalProj_single_zero (a : ℝ) :
    horizontalProj (EuclideanSpace.single 0 a) = EuclideanSpace.single 0 a := by
  ext i; fin_cases i <;> simp [horizontalProj_apply]

/-- Horizontal projection of the `e₁` basis vector in `ℝ³`. -/
@[simp, grind =] theorem horizontalProj_single_one (a : ℝ) :
    horizontalProj (EuclideanSpace.single 1 a) = EuclideanSpace.single 1 a := by
  ext i; fin_cases i <;> simp [horizontalProj_apply]

/-- Horizontal projection annihilates the vertical `e₂` basis vector in `ℝ³`. -/
@[simp, grind =] theorem horizontalProj_single_two (a : ℝ) :
    horizontalProj (EuclideanSpace.single 2 a) = 0 := by
  ext i; fin_cases i <;> simp [horizontalProj_apply]

/-- The operator norm of `horizontalProj` equals `1`. -/
theorem opNorm_horizontalProj : ‖horizontalProj‖ = 1 := by
  refine le_antisymm (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_) ?_
  · simpa only [one_mul] using norm_horizontalProj_le x
  · have h := horizontalProj.le_opNorm (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    simpa [PiLp.norm_single] using h

/-- `horizontalProj` is left-inverse to `TauCeti.graphImmersion u`. -/
@[simp, grind =] theorem horizontalProj_graphImmersion (u : ℝ² → ℝ) (x : ℝ²) :
    horizontalProj (TauCeti.graphImmersion u x) = x := by
  ext i; rw [horizontalProj_apply, TauCeti.graphImmersion_castSucc]

/-- Continuity of `horizontalProj`. -/
theorem continuous_horizontalProj : Continuous horizontalProj := horizontalProj.continuous

/-- Smoothness (`C^n`) of `horizontalProj` for every order `n : WithTop ℕ∞`. -/
theorem contDiff_horizontalProj {n : WithTop ℕ∞} : ContDiff ℝ n horizontalProj :=
  horizontalProj.contDiff

/-! ### Vertical height coordinate `ℝ³ →L[ℝ] ℝ` -/

/-- Vertical height coordinate functional `x ↦ x 2` on `ℝ³`. -/
noncomputable def heightCoord : ℝ³ →L[ℝ] ℝ := EuclideanSpace.proj (2 : Fin 3)

/-- Unfolding identity for `heightCoord`. -/
theorem heightCoord_def : heightCoord = EuclideanSpace.proj (2 : Fin 3) := by rfl

/-- Evaluation formula for `heightCoord`. -/
@[simp, grind =] theorem heightCoord_apply (x : ℝ³) : heightCoord x = x 2 := by rfl

/-- `heightCoord` vanishes on the `e₀` basis vector. -/
theorem heightCoord_single_zero (a : ℝ) : heightCoord (EuclideanSpace.single 0 a) = 0 := by simp

/-- `heightCoord` vanishes on the `e₁` basis vector. -/
theorem heightCoord_single_one (a : ℝ) : heightCoord (EuclideanSpace.single 1 a) = 0 := by simp

/-- `heightCoord` extracts the coefficient on the vertical `e₂` basis vector. -/
theorem heightCoord_single_two (a : ℝ) : heightCoord (EuclideanSpace.single 2 a) = a := by simp

/-- `heightCoord` recovers `u x` on `TauCeti.graphImmersion u x`. -/
theorem heightCoord_graphImmersion (u : ℝ² → ℝ) (x : ℝ²) :
    heightCoord (TauCeti.graphImmersion u x) = u x := by
  rw [heightCoord_apply]; exact TauCeti.graphImmersion_last u x

/-- Vertical component of `TauCeti.graphUpwardNormal u x`. -/
theorem heightCoord_graphUpwardNormal (u : ℝ² → ℝ) (x : ℝ²) :
    heightCoord (TauCeti.graphUpwardNormal u x) = (TauCeti.graphAreaElement u x)⁻¹ := by
  rw [heightCoord_apply]; exact TauCeti.graphUpwardNormal_last u x

/-- The upward normal to any graph `X_u` in `ℝ³` has strictly positive vertical component. -/
theorem heightCoord_graphUpwardNormal_pos (u : ℝ² → ℝ) (x : ℝ²) :
    0 < heightCoord (TauCeti.graphUpwardNormal u x) := by
  rw [heightCoord_graphUpwardNormal]; exact inv_pos.mpr (TauCeti.graphAreaElement_pos u x)

/-- Absolute value of `heightCoord x` is bounded by `‖x‖`. -/
theorem abs_heightCoord_le_norm (x : ℝ³) : |heightCoord x| ≤ ‖x‖ := by
  simpa only [heightCoord_apply, Real.norm_eq_abs] using PiLp.norm_apply_le x 2

/-- Continuity of `heightCoord`. -/
theorem continuous_heightCoord : Continuous heightCoord := heightCoord.continuous

/-- Smoothness (`C^n`) of `heightCoord` for every order `n : WithTop ℕ∞`. -/
theorem contDiff_heightCoord {n : WithTop ℕ∞} : ContDiff ℝ n heightCoord := heightCoord.contDiff

/-- Two points in `ℝ³` coincide iff their horizontal projections and heights coincide. -/
theorem eq_iff_horizontalProj_and_heightCoord {x y : ℝ³} :
    x = y ↔ horizontalProj x = horizontalProj y ∧ heightCoord x = heightCoord y := by
  refine ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨hp, hh⟩ ↦ ?_⟩
  ext j; fin_cases j
  · exact congrArg (fun v : ℝ² ↦ v 0) hp
  · exact congrArg (fun v : ℝ² ↦ v 1) hp
  · exact hh

/-- If `u 0 = 0`, then `TauCeti.graphImmersion u 0 = 0`. -/
theorem graphImmersion_zero_of_eq_zero {u : ℝ² → ℝ} (hu0 : u 0 = 0) :
    TauCeti.graphImmersion u 0 = 0 := by
  rw [eq_iff_horizontalProj_and_heightCoord]
  exact ⟨by rw [horizontalProj_graphImmersion, map_zero],
    by rw [heightCoord_graphImmersion, hu0, map_zero]⟩

/-! ### Horizontal linear isometry `ℝ² →ₗᵢ[ℝ] ℝ³` -/

/-- Isometric inclusion `ℝ² →ₗᵢ[ℝ] ℝ³` sending `(x₀, x₁)` to `(x₀, x₁, 0)`. -/
noncomputable def horizontalIncl : ℝ² →ₗᵢ[ℝ] ℝ³ where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, 0]
      map_add' := fun x y ↦ by ext j; fin_cases j <;> simp
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp }
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_two]
    simp

/-- Unfolding identity for `horizontalIncl` at `x : ℝ²`. -/
theorem horizontalIncl_def (x : ℝ²) : horizontalIncl x = WithLp.toLp 2 ![x 0, x 1, 0] := by rfl

/-- First coordinate of `horizontalIncl x`. -/
@[simp, grind =] theorem horizontalIncl_apply_zero (x : ℝ²) : horizontalIncl x 0 = x 0 := by rfl

/-- Second coordinate of `horizontalIncl x`. -/
@[simp, grind =] theorem horizontalIncl_apply_one (x : ℝ²) : horizontalIncl x 1 = x 1 := by rfl

/-- Third coordinate of `horizontalIncl x` vanishes. -/
@[simp, grind =] theorem horizontalIncl_apply_two (x : ℝ²) : horizontalIncl x 2 = 0 := by rfl

/-- `horizontalIncl` is right-inverse to `horizontalProj`. -/
@[simp, grind =] theorem horizontalProj_horizontalIncl (x : ℝ²) :
    horizontalProj (horizontalIncl x) = x := by ext i; fin_cases i <;> simp

/-- `horizontalIncl x` lies in the horizontal plane `{x₂ = 0}`. -/
theorem heightCoord_horizontalIncl (x : ℝ²) : heightCoord (horizontalIncl x) = 0 := by simp

/-- `horizontalIncl` preserves Euclidean norm. -/
theorem norm_horizontalIncl (x : ℝ²) : ‖horizontalIncl x‖ = ‖x‖ := horizontalIncl.norm_map x

/-- Evaluation of `horizontalIncl` coerced to a continuous linear map. -/
theorem horizontalIncl_toCLM (x : ℝ²) :
    horizontalIncl.toContinuousLinearMap x = horizontalIncl x := rfl

/-! ### Vertical reflection `ℝ³ ≃ₗᵢ[ℝ] ℝ³` -/

/-- Isometric vertical reflection `ℝ³ ≃ₗᵢ[ℝ] ℝ³` sending `(x₀, x₁, x₂)` to `(x₀, x₁, -x₂)`. -/
noncomputable def heightReflection : ℝ³ ≃ₗᵢ[ℝ] ℝ³ where
  toLinearMap :=
    { toFun := fun x ↦ WithLp.toLp 2 ![x 0, x 1, -x 2]
      map_add' := fun x y ↦ by
        ext j; fin_cases j
        · rfl
        · rfl
        · exact neg_add (x 2) (y 2)
      map_smul' := fun c x ↦ by ext j; fin_cases j <;> simp }
  invFun x := WithLp.toLp 2 ![x 0, x 1, -x 2]
  left_inv x := by ext j; fin_cases j <;> simp
  right_inv x := by ext j; fin_cases j <;> simp
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three, Fin.sum_univ_three]
    simp

/-- Unfolding identity for `heightReflection` at `x : ℝ³`. -/
theorem heightReflection_def (x : ℝ³) :
    heightReflection x = WithLp.toLp 2 ![x 0, x 1, -x 2] := by rfl

/-- First coordinate of `heightReflection x`. -/
@[simp, grind =] theorem heightReflection_apply_zero (x : ℝ³) :
    heightReflection x 0 = x 0 := by rfl

/-- Second coordinate of `heightReflection x`. -/
@[simp, grind =] theorem heightReflection_apply_one (x : ℝ³) :
    heightReflection x 1 = x 1 := by rfl

/-- Third coordinate of `heightReflection x` negates `x 2`. -/
@[simp, grind =] theorem heightReflection_apply_two (x : ℝ³) :
    heightReflection x 2 = -x 2 := by rfl

/-- `heightReflection` is self-inverse as a linear isometry equivalence. -/
@[simp, grind =] theorem heightReflection_symm : heightReflection.symm = heightReflection := by
  ext x j; rfl

/-- Applying `heightReflection` twice returns the original vector. -/
@[simp, grind =] theorem heightReflection_heightReflection (x : ℝ³) :
    heightReflection (heightReflection x) = x := by
  simpa only [heightReflection_symm] using heightReflection.symm_apply_apply x

/-- `heightReflection` is an involution on `ℝ³`. -/
theorem heightReflection_involutive : Function.Involutive heightReflection :=
  heightReflection_heightReflection

/-- `horizontalProj` is invariant under `heightReflection`. -/
@[simp, grind =] theorem horizontalProj_heightReflection (x : ℝ³) :
    horizontalProj (heightReflection x) = horizontalProj x := by ext i; fin_cases i <;> simp

/-- `heightCoord` changes sign under `heightReflection`. -/
theorem heightCoord_heightReflection (x : ℝ³) :
    heightCoord (heightReflection x) = -heightCoord x := by simp

/-- `heightReflection` fixes every point of the horizontal plane `horizontalIncl x`. -/
@[simp, grind =] theorem heightReflection_horizontalIncl (x : ℝ²) :
    heightReflection (horizontalIncl x) = horizontalIncl x := by ext j; fin_cases j <;> simp

/-- `heightReflection` sends the graph of `u` to the graph of `-u`. -/
@[simp, grind =] theorem heightReflection_graphImmersion (u : ℝ² → ℝ) (x : ℝ²) :
    heightReflection (TauCeti.graphImmersion u x) = TauCeti.graphImmersion (-u) x := by
  rw [eq_iff_horizontalProj_and_heightCoord]
  exact ⟨by simp, by
    rw [heightCoord_heightReflection, heightCoord_graphImmersion, heightCoord_graphImmersion]
    rfl⟩

/-- `heightReflection` preserves Euclidean norm. -/
theorem norm_heightReflection (x : ℝ³) : ‖heightReflection x‖ = ‖x‖ := heightReflection.norm_map x

/-! ### Cylindrical radius `r(x) = ‖horizontalProj x‖` -/

/-- Horizontal distance `r(x) = ‖horizontalProj x‖` from `x ∈ ℝ³` to the vertical `x₂`-axis. -/
noncomputable def cylindricalRadius (x : ℝ³) : ℝ := ‖horizontalProj x‖

/-- Unfolding identity for `cylindricalRadius`. -/
theorem cylindricalRadius_def (x : ℝ³) : cylindricalRadius x = ‖horizontalProj x‖ := by rfl

/-- `cylindricalRadius x` is always nonnegative. -/
@[simp] theorem cylindricalRadius_nonneg (x : ℝ³) : 0 ≤ cylindricalRadius x :=
  norm_nonneg (horizontalProj x)

/-- Squared cylindrical radius in coordinates: `r(x)² = x₀² + x₁²`. -/
theorem cylindricalRadius_sq (x : ℝ³) : cylindricalRadius x ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [cylindricalRadius_def, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Explicit square-root formula `r(x) = √(x₀² + x₁²)`. -/
theorem cylindricalRadius_eq_sqrt (x : ℝ³) : cylindricalRadius x = √(x 0 ^ 2 + x 1 ^ 2) := by
  rw [← cylindricalRadius_sq x, Real.sqrt_sq (cylindricalRadius_nonneg x)]

/-- `cylindricalRadius` is even under negation. -/
@[simp, grind =] theorem cylindricalRadius_neg (x : ℝ³) :
    cylindricalRadius (-x) = cylindricalRadius x := by simp [cylindricalRadius_def]

/-- Positive homogeneity of `cylindricalRadius` under real scalar multiplication. -/
@[simp, grind =] theorem cylindricalRadius_smul (c : ℝ) (x : ℝ³) :
    cylindricalRadius (c • x) = |c| * cylindricalRadius x := by
  simp [cylindricalRadius_def, norm_smul]

/-- `cylindricalRadius` is invariant under vertical reflection. -/
@[simp, grind =] theorem cylindricalRadius_heightReflection (x : ℝ³) :
    cylindricalRadius (heightReflection x) = cylindricalRadius x := by simp [cylindricalRadius_def]

/-- `cylindricalRadius` of a graph point `(x, u(x))` equals `‖x‖`. -/
@[simp, grind =] theorem cylindricalRadius_graphImmersion (u : ℝ² → ℝ) (x : ℝ²) :
    cylindricalRadius (TauCeti.graphImmersion u x) = ‖x‖ := by simp [cylindricalRadius_def]

/-- `cylindricalRadius` of a horizontally embedded point `(x, 0)` equals `‖x‖`. -/
@[simp, grind =] theorem cylindricalRadius_horizontalIncl (x : ℝ²) :
    cylindricalRadius (horizontalIncl x) = ‖x‖ := by simp [cylindricalRadius_def]

/-- `cylindricalRadius` vanishes at the origin. -/
@[simp, grind =] theorem cylindricalRadius_zero : cylindricalRadius 0 = 0 := by
  simp [cylindricalRadius_def]

/-- `cylindricalRadius` on the `e₀` basis vector. -/
@[simp, grind =] theorem cylindricalRadius_single_zero (a : ℝ) :
    cylindricalRadius (EuclideanSpace.single 0 a) = |a| := by
  simp [cylindricalRadius_def, PiLp.norm_single]

/-- `cylindricalRadius` on the `e₁` basis vector. -/
@[simp, grind =] theorem cylindricalRadius_single_one (a : ℝ) :
    cylindricalRadius (EuclideanSpace.single 1 a) = |a| := by
  simp [cylindricalRadius_def, PiLp.norm_single]

/-- `cylindricalRadius` vanishes along the vertical `e₂`-axis. -/
@[simp, grind =] theorem cylindricalRadius_single_two (a : ℝ) :
    cylindricalRadius (EuclideanSpace.single 2 a) = 0 := by simp [cylindricalRadius_def]

/-- Pythagorean decomposition of Euclidean norm in cylindrical coordinates. -/
theorem norm_sq_eq_cylindricalRadius_sq_add_heightCoord_sq (x : ℝ³) :
    ‖x‖ ^ 2 = cylindricalRadius x ^ 2 + heightCoord x ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, cylindricalRadius_sq, heightCoord_apply]

/-- `cylindricalRadius x` is bounded above by the ambient Euclidean norm `‖x‖`. -/
theorem cylindricalRadius_le_norm (x : ℝ³) : cylindricalRadius x ≤ ‖x‖ := norm_horizontalProj_le x

/-- Continuity of `cylindricalRadius`. -/
theorem continuous_cylindricalRadius : Continuous cylindricalRadius :=
  continuous_norm.comp continuous_horizontalProj

/-- `cylindricalRadius x = 0` holds precisely on the vertical axis `{x₀ = x₁ = 0}`. -/
theorem cylindricalRadius_eq_zero_iff (x : ℝ³) :
    cylindricalRadius x = 0 ↔ x 0 = 0 ∧ x 1 = 0 := by
  rw [cylindricalRadius_def, norm_eq_zero, PiLp.ext_iff]
  exact ⟨fun h ↦ ⟨by simpa using h 0, by simpa using h 1⟩,
    fun ⟨h0, h1⟩ i ↦ by fin_cases i <;> simp [h0, h1]⟩

/-! ### Orthogonal decomposition and separating witnesses -/

/-- Orthogonal cylindrical decomposition `x = (x₀, x₁, 0) + x₂ • e₂` in `ℝ³`. -/
theorem eq_horizontalIncl_add_heightCoord (x : ℝ³) :
    x = horizontalIncl (horizontalProj x) + heightCoord x • EuclideanSpace.single 2 1 := by
  ext j; fin_cases j <;> simp

/-- Separating witness on the vertical axis: `e₂` has vanishing cylindrical radius, unit height,
and is moved by `heightReflection`. -/
theorem witness_vertical_axis :
    cylindricalRadius (EuclideanSpace.single 2 (1 : ℝ)) = 0 ∧
      heightCoord (EuclideanSpace.single 2 (1 : ℝ)) = 1 ∧
      heightReflection (EuclideanSpace.single 2 (1 : ℝ)) ≠
        EuclideanSpace.single 2 (1 : ℝ) := by
  refine ⟨cylindricalRadius_single_two 1, heightCoord_single_two 1, fun h ↦ ?_⟩
  have h2 := congrArg (fun v : ℝ³ ↦ v 2) h
  rw [heightReflection_apply_two, PiLp.single_apply] at h2
  norm_num at h2

/-- Separating witness on the horizontal plane: `e₀` has unit cylindrical radius, vanishing
height, and is fixed by `heightReflection`. -/
theorem witness_horizontal_plane :
    cylindricalRadius (EuclideanSpace.single 0 (1 : ℝ)) = 1 ∧
      heightCoord (EuclideanSpace.single 0 (1 : ℝ)) = 0 ∧
      heightReflection (EuclideanSpace.single 0 (1 : ℝ)) =
        EuclideanSpace.single 0 (1 : ℝ) := by
  refine ⟨by simp, heightCoord_single_zero 1, ?_⟩
  ext j; fin_cases j <;> simp

end MinimalSurface
