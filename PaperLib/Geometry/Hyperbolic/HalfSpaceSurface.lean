module

public import PaperLib.Geometry.MinimalSurface.MinimalGraph
public import TauCeti.Geometry.Manifold.Riemannian.Hyperbolic.UpperHalfSpace.Connection

/-!
# Surfaces and Hyperbolic Mean Curvature in the Upper Half-Space Model

Extrinsic differential geometry of smooth oriented surfaces $\sigma : \Omega \to \mathbb{H}^3$ in
the upper half-space model of hyperbolic $3$-space, bridging
`TauCeti.UpperHalfSpace (EuclideanSpace ℝ (Fin 2))`, `ParametricSurface`, and `MinimalSurface`:

1. **Coordinate isometry, vertical field, and hyperbolic metric**: `euclid3Equiv`, `verticalVec`,
   `hypInner`, metric identification with `TauCeti.UpperHalfSpace ℝ²`, and the conformal Killing
   derivative along the vertical flow.
2. **Hyperbolic Levi-Civita covariant derivative and fundamental forms**: `hypCovDeriv` bridged to
   `TauCeti.UpperHalfSpace.leviCivitaConnection_const_apply`, `hypUnitNormal`, `hypFirstFundForm`,
   `hypSecondFundFormMat`, `hypWeingartenMatrix`, `hypMeanCurvature`, and the conformal relation
   `hypMeanCurvature σ p = σ p 2 * ParametricSurface.meanCurvature σ p +
   ParametricSurface.unitNormal σ p 2`.
3. **Hyperbolic isometry invariance**: horizontal translations, vertical-axis rotations, and
   Euclidean homotheties (hyperbolic translations), including the `c⁻¹` scaling of the vertical
   normal pairing.
4. **Canonical surface families**: graphs `TauCeti.graphImmersion u`, horospheres
   `horosphereParam`, vertical planes `verticalPlaneParam`, radial cones `radialConeParam`, ruled
   parabolic surfaces `parabolicRuledParam`, and spherical rotational surfaces `sphericalRotParam`
   (with radial rotational graphs `sphericalRotGraphParam`).

## Main declarations

In `namespace HyperbolicSurface`:
- `euclid3Equiv`, `verticalVec`, `hypInner`, `hasDerivAt_hypInner_vertical`.
- `hypCovDeriv`, `hypUnitNormal`,
  `hypInner_hypUnitNormal_self`, `hypInner_hypUnitNormal_paramTangent`,
  `hypInner_hypUnitNormal_verticalVec`, `hypFirstFundForm`, `hypFirstFundForm_eq_smul`,
  `hypSecondFundFormMat`, `hypSecondFundFormMat_eq`, `hypWeingartenMatrix`,
  `hypWeingartenMatrix_eq`, `hypMeanCurvature`,
  `hypMeanCurvature_eq_mul_meanCurvature_add_unitNormal`.
- Hyperbolic isometries: `hypMeanCurvature_add_horizontal`,
  `hypInner_hypUnitNormal_verticalVec_add_horizontal`, `hypMeanCurvature_comp_rotationZ`,
  `hypInner_hypUnitNormal_verticalVec_comp_rotationZ`, `hypMeanCurvature_const_smul`,
  `hypInner_hypUnitNormal_verticalVec_const_smul`.
- Canonical families: `hypMeanCurvature_graphImmersion`,
  `hypInner_hypUnitNormal_verticalVec_graphImmersion`, `horosphereParam`,
  `hypMeanCurvature_horosphereParam`, `hypInner_hypUnitNormal_verticalVec_horosphereParam`,
  `verticalPlaneParam`, `unitNormal_verticalPlaneParam`, `hypMeanCurvature_verticalPlaneParam`,
  `hypInner_hypUnitNormal_verticalVec_verticalPlaneParam`, `radialConeParam`,
  `unitNormal_radialConeParam`, `meanCurvature_radialConeParam`,
  `hypMeanCurvature_radialConeParam`, `hypInner_hypUnitNormal_verticalVec_radialConeParam`,
  `parabolicRuledParam`, `unitNormal_parabolicRuledParam`, `meanCurvature_parabolicRuledParam`,
  `hypMeanCurvature_parabolicRuledParam`, `hypInner_hypUnitNormal_verticalVec_parabolicRuledParam`,
  `sphericalRotParam`, `unitNormal_sphericalRotParam`, `meanCurvature_sphericalRotParam`,
  `hypMeanCurvature_sphericalRotParam`, `hypInner_hypUnitNormal_verticalVec_sphericalRotParam`,
  `sphericalRotGraphParam`, `unitNormal_sphericalRotGraphParam`,
  `meanCurvature_sphericalRotGraphParam`, `hypMeanCurvature_sphericalRotGraphParam`,
  `hypInner_hypUnitNormal_verticalVec_sphericalRotGraphParam`.

In `namespace TauCeti.UpperHalfSpace` (extension lemmas on `TauCeti.UpperHalfSpace ℝ²`):
- `hypInner_eq_upperHalfSpace_inner`, `euclid3Equiv_leviCivitaConnection_const_apply`.
-/

@[expose] public section

open Bundle Manifold Matrix WithLp
open scoped ContDiff Manifold Matrix RealInnerProductSpace Topology

noncomputable section

namespace HyperbolicSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### Coordinate isometric equivalence, vertical field, and hyperbolic inner product -/

section CoordinateMetric

/-- Canonical linear isometry equivalence identifying `WithLp 2 (ℝ² × ℝ)` with `ℝ³` via
`((x, y), z) ↦ (x, y, z)`. -/
def euclid3Equiv : WithLp 2 (ℝ² × ℝ) ≃ₗᵢ[ℝ] ℝ³ where
  toFun p := !₂[p.fst 0, p.fst 1, p.snd]
  invFun x := WithLp.toLp 2 (!₂[x 0, x 1], x 2)
  left_inv p := by
    apply (WithLp.ext_iff 2).mpr
    refine Prod.ext ?_ rfl
    ext i; fin_cases i <;> rfl
  right_inv x := by ext i; fin_cases i <;> rfl
  map_add' p q := by ext i; fin_cases i <;> rfl
  map_smul' c p := by ext i; fin_cases i <;> rfl
  norm_map' p := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, WithLp.prod_norm_sq_eq_of_L2,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
    change p.fst 0 ^ 2 + p.fst 1 ^ 2 + p.snd ^ 2 = (p.fst 0 ^ 2 + p.fst 1 ^ 2) + p.snd ^ 2
    ring

@[simp] theorem euclid3Equiv_apply_zero (p : WithLp 2 (ℝ² × ℝ)) : euclid3Equiv p 0 = p.fst 0 := rfl

@[simp] theorem euclid3Equiv_apply_one (p : WithLp 2 (ℝ² × ℝ)) : euclid3Equiv p 1 = p.fst 1 := rfl

@[simp] theorem euclid3Equiv_apply_two (p : WithLp 2 (ℝ² × ℝ)) : euclid3Equiv p 2 = p.snd := rfl

@[simp] theorem euclid3Equiv_symm_fst_zero (x : ℝ³) : (euclid3Equiv.symm x).fst 0 = x 0 := rfl

@[simp] theorem euclid3Equiv_symm_fst_one (x : ℝ³) : (euclid3Equiv.symm x).fst 1 = x 1 := rfl

@[simp] theorem euclid3Equiv_symm_snd (x : ℝ³) : (euclid3Equiv.symm x).snd = x 2 := rfl

/-- The vertical coordinate basis vector `∂_z = (0, 0, 1)` in `ℝ³`. -/
def verticalVec : ℝ³ := EuclideanSpace.single 2 1

/-- Unfolding identity for `HyperbolicSurface.verticalVec`. -/
theorem verticalVec_def : verticalVec = EuclideanSpace.single 2 1 := rfl

@[simp] theorem verticalVec_zero : verticalVec 0 = 0 := by simp [verticalVec_def]

@[simp] theorem verticalVec_one : verticalVec 1 = 0 := by simp [verticalVec_def]

@[simp] theorem verticalVec_two : verticalVec 2 = 1 := by simp [verticalVec_def]

@[simp] theorem inner_verticalVec_right (u : ℝ³) : inner ℝ u verticalVec = u 2 := by
  rw [verticalVec_def, EuclideanSpace.inner_single_right]; simp

@[simp] theorem inner_verticalVec_left (u : ℝ³) : inner ℝ verticalVec u = u 2 := by
  rw [real_inner_comm, inner_verticalVec_right]

@[simp] theorem norm_verticalVec : ‖verticalVec‖ = 1 := by
  rw [verticalVec_def, PiLp.norm_single, norm_one]

@[simp] theorem euclid3Equiv_toLp_zero_one :
    euclid3Equiv (WithLp.toLp 2 ((0 : ℝ²), (1 : ℝ))) = verticalVec := by
  ext i; fin_cases i <;> simp

/-- The upper half-space hyperbolic inner product `⟨u, v⟩_{ℍ³} = ⟨u, v⟩ / z²` at height `z`. -/
def hypInner (z : ℝ) (u v : ℝ³) : ℝ := inner ℝ u v / z ^ 2

/-- Unfolding identity for `HyperbolicSurface.hypInner`. -/
theorem hypInner_def (z : ℝ) (u v : ℝ³) : hypInner z u v = inner ℝ u v / z ^ 2 := rfl

/-- Symmetry of `hypInner`. -/
theorem hypInner_comm (z : ℝ) (u v : ℝ³) : hypInner z u v = hypInner z v u := by
  rw [hypInner_def, hypInner_def, real_inner_comm]

@[simp] theorem hypInner_smul_left (z c : ℝ) (u v : ℝ³) :
    hypInner z (c • u) v = c * hypInner z u v := by
  rw [hypInner_def, hypInner_def, real_inner_smul_left, mul_div_assoc]

@[simp] theorem hypInner_smul_right (z c : ℝ) (u v : ℝ³) :
    hypInner z u (c • v) = c * hypInner z u v := by
  rw [hypInner_def, hypInner_def, real_inner_smul_right, mul_div_assoc]

@[simp] theorem hypInner_zero_left (z : ℝ) (v : ℝ³) : hypInner z 0 v = 0 := by
  rw [hypInner_def, inner_zero_left, zero_div]

@[simp] theorem hypInner_zero_right (z : ℝ) (u : ℝ³) : hypInner z u 0 = 0 := by
  rw [hypInner_def, inner_zero_right, zero_div]

/-- **Conformal Killing property of `∂_z`.** Along the vertical translation flow `t ↦ z + t`,
the hyperbolic metric tensor satisfies `d/dt|_{t=0} ⟨u, v⟩_{z+t} = -(2 / z) ⟨u, v⟩_z` for
every `z ≠ 0`. -/
theorem hasDerivAt_hypInner_vertical {z : ℝ} (hz : z ≠ 0) (u v : ℝ³) :
    HasDerivAt (fun t ↦ hypInner (z + t) u v) (-(2 / z) * hypInner z u v) 0 := by
  have hlin : HasDerivAt (fun t : ℝ ↦ z + t) (0 + 1) 0 :=
    (hasDerivAt_const (0 : ℝ) z).add (hasDerivAt_id (0 : ℝ))
  have hsq : HasDerivAt (fun t : ℝ ↦ (z + t) ^ 2) ((2 : ℕ) * (z + 0) ^ (2 - 1) * (0 + 1)) 0 :=
    hlin.fun_pow 2
  have hdiv := HasDerivAt.fun_div (hasDerivAt_const (0 : ℝ) (inner ℝ u v)) hsq
    (by simpa using pow_ne_zero 2 hz)
  have hval : (0 * (z + 0) ^ 2 - inner ℝ u v * ((2 : ℕ) * (z + 0) ^ (2 - 1) * (0 + 1))) /
      ((z + 0) ^ 2) ^ 2 = -(2 / z) * hypInner z u v := by
    rw [hypInner_def]; push_cast; field_simp [hz]; ring
  simpa only [hypInner_def, hval] using hdiv

end CoordinateMetric

/-! ### Hyperbolic Levi-Civita covariant derivative, fundamental forms, and mean curvature -/

section FundamentalForms

/-- The hyperbolic Levi-Civita covariant derivative in upper half-space coordinates at height `z`:
`hypCovDeriv z u v w = w + z⁻¹ • (⟨u, v⟩ e₂ - u₂ v - v₂ u)`, representing
`∇^{ℍ³}_u V = dV(u) + Γ^{ℍ³}(u, V)`. -/
def hypCovDeriv (z : ℝ) (u v w : ℝ³) : ℝ³ :=
  w + z⁻¹ • (inner ℝ u v • verticalVec - u 2 • v - v 2 • u)

/-- Unfolding identity for `HyperbolicSurface.hypCovDeriv`. -/
theorem hypCovDeriv_def (z : ℝ) (u v w : ℝ³) :
    hypCovDeriv z u v w = w + z⁻¹ • (inner ℝ u v • verticalVec - u 2 • v - v 2 • u) := rfl

/-- The hyperbolic unit normal `N^{ℍ³}(p) = σ(p)_2 • N^e(p)` of a parametrized surface
`σ : ℝ² → ℝ³` at `p`. -/
def hypUnitNormal (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ³ := σ p 2 • ParametricSurface.unitNormal σ p

/-- Unfolding identity for `HyperbolicSurface.hypUnitNormal`. -/
theorem hypUnitNormal_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypUnitNormal σ p = σ p 2 • ParametricSurface.unitNormal σ p := rfl

@[simp] theorem hypUnitNormal_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : ParametricSurface.normalCross σ p = 0) : hypUnitNormal σ p = 0 := by
  simp [hypUnitNormal_def, h]

/-- At any regular point (`normalCross σ p ≠ 0`) with nonzero height (`σ p 2 ≠ 0`),
`hypUnitNormal σ p` has unit hyperbolic length. -/
theorem hypInner_hypUnitNormal_self {σ : ℝ² → ℝ³} {p : ℝ²}
    (hnc : ParametricSurface.normalCross σ p ≠ 0) (hz : σ p 2 ≠ 0) :
    hypInner (σ p 2) (hypUnitNormal σ p) (hypUnitNormal σ p) = 1 := by
  rw [hypUnitNormal_def, hypInner_def, real_inner_smul_left, real_inner_smul_right,
    ParametricSurface.inner_self_unitNormal_of_ne_zero hnc]
  field_simp [hz]

/-- `hypUnitNormal σ p` is hyperbolically orthogonal to every coordinate tangent vector. -/
@[simp] theorem hypInner_hypUnitNormal_paramTangent (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    hypInner (σ p 2) (hypUnitNormal σ p) (ParametricSurface.paramTangent σ p i) = 0 := by
  rw [hypUnitNormal_def, hypInner_smul_left, hypInner_def,
    ParametricSurface.inner_unitNormal_paramTangent, zero_div, mul_zero]

@[simp] theorem hypInner_paramTangent_hypUnitNormal (σ : ℝ² → ℝ³) (p : ℝ²) (i : Fin 2) :
    hypInner (σ p 2) (ParametricSurface.paramTangent σ p i) (hypUnitNormal σ p) = 0 := by
  rw [hypInner_comm, hypInner_hypUnitNormal_paramTangent]

/-- Vertical pairing of the hyperbolic unit normal:
`⟨N^{ℍ³}(p), ∂_z⟩_{ℍ³} = (N^e(p))_2 / σ(p)_2`. -/
theorem hypInner_hypUnitNormal_verticalVec (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypInner (σ p 2) (hypUnitNormal σ p) verticalVec =
      ParametricSurface.unitNormal σ p 2 / σ p 2 := by
  rw [hypUnitNormal_def, hypInner_def, real_inner_smul_left, inner_verticalVec_right]
  by_cases hz : σ p 2 = 0
  · simp [hz]
  · field_simp [hz]

/-- The **hyperbolic first fundamental form** `I^{ℍ³}(p)` of `σ : ℝ² → ℝ³` at `p`, with entries
`I^{ℍ³}_{ij}(p) = ⟨∂_i σ(p), ∂_j σ(p)⟩_{ℍ³}`. -/
def hypFirstFundForm (σ : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    hypInner (σ p 2) (ParametricSurface.paramTangent σ p i) (ParametricSurface.paramTangent σ p j)

/-- Unfolding identity for `HyperbolicSurface.hypFirstFundForm`. -/
theorem hypFirstFundForm_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypFirstFundForm σ p = Matrix.of fun i j ↦
      hypInner (σ p 2) (ParametricSurface.paramTangent σ p i)
        (ParametricSurface.paramTangent σ p j) := rfl

@[simp] theorem hypFirstFundForm_apply (σ : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    hypFirstFundForm σ p i j = hypInner (σ p 2) (ParametricSurface.paramTangent σ p i)
      (ParametricSurface.paramTangent σ p j) := rfl

/-- `hypFirstFundForm σ p` is a symmetric `2 × 2` real matrix. -/
theorem hypFirstFundForm_isSymm (σ : ℝ² → ℝ³) (p : ℝ²) : (hypFirstFundForm σ p).IsSymm := by
  ext i j; simp [hypInner_comm]

/-- Conformal scaling: `I^{ℍ³}(p) = (σ(p)_2 ^ 2)⁻¹ • I^e(p)`. -/
theorem hypFirstFundForm_eq_smul (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypFirstFundForm σ p = (σ p 2 ^ 2)⁻¹ • ParametricSurface.firstFundForm σ p := by
  ext i j; simp [hypFirstFundForm_apply, hypInner_def, div_eq_inv_mul]

/-- The **hyperbolic second fundamental form matrix** `II^{ℍ³}(p)` of `σ : ℝ² → ℝ³` at `p`, with
entries `II^{ℍ³}_{ij}(p) = ⟨∇^{ℍ³}_{∂_i σ} ∂_j σ, N^{ℍ³}⟩_{ℍ³}`. -/
def hypSecondFundFormMat (σ : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ hypInner (σ p 2) (hypCovDeriv (σ p 2)
    (ParametricSurface.paramTangent σ p i) (ParametricSurface.paramTangent σ p j)
    (ParametricSurface.paramSecondDeriv σ p i j)) (hypUnitNormal σ p)

/-- Unfolding identity for `HyperbolicSurface.hypSecondFundFormMat`. -/
theorem hypSecondFundFormMat_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypSecondFundFormMat σ p = Matrix.of fun i j ↦ hypInner (σ p 2) (hypCovDeriv (σ p 2)
      (ParametricSurface.paramTangent σ p i) (ParametricSurface.paramTangent σ p j)
      (ParametricSurface.paramSecondDeriv σ p i j)) (hypUnitNormal σ p) := rfl

@[simp] theorem hypSecondFundFormMat_apply (σ : ℝ² → ℝ³) (p : ℝ²) (i j : Fin 2) :
    hypSecondFundFormMat σ p i j = hypInner (σ p 2) (hypCovDeriv (σ p 2)
      (ParametricSurface.paramTangent σ p i) (ParametricSurface.paramTangent σ p j)
      (ParametricSurface.paramSecondDeriv σ p i j)) (hypUnitNormal σ p) := rfl

/-- **Conformal transformation of the second fundamental form.** At any point with `σ p 2 ≠ 0`,
`II^{ℍ³}(p) = z⁻¹ • II^e(p) + ((N^e)_2 / z²) • I^e(p)`. -/
theorem hypSecondFundFormMat_eq {σ : ℝ² → ℝ³} {p : ℝ²} (hz : σ p 2 ≠ 0) :
    hypSecondFundFormMat σ p =
      (σ p 2)⁻¹ • ParametricSurface.secondFundFormMat σ p +
        (ParametricSurface.unitNormal σ p 2 / σ p 2 ^ 2) •
          ParametricSurface.firstFundForm σ p := by
  ext i j
  rw [hypSecondFundFormMat_apply, hypCovDeriv_def, hypUnitNormal_def, hypInner_def,
    inner_add_left, real_inner_smul_left, inner_sub_left, inner_sub_left,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    inner_verticalVec_left, ParametricSurface.inner_paramTangent_unitNormal,
    ParametricSurface.inner_paramTangent_unitNormal]
  simp only [Matrix.add_apply, Matrix.smul_apply, ParametricSurface.secondFundFormMat_apply,
    ParametricSurface.firstFundForm_apply, smul_eq_mul, mul_zero, sub_zero]
  field_simp [hz]

/-- The **hyperbolic Weingarten matrix** `W^{ℍ³}(p) = -(I^{ℍ³}(p))⁻¹ II^{ℍ³}(p)` of `σ` at `p`.
When `hypFirstFundForm σ p` is singular, `(hypFirstFundForm σ p)⁻¹ = 0` so `W^{ℍ³}(p) = 0`. -/
def hypWeingartenMatrix (σ : ℝ² → ℝ³) (p : ℝ²) : Matrix (Fin 2) (Fin 2) ℝ :=
  -((hypFirstFundForm σ p)⁻¹ * hypSecondFundFormMat σ p)

/-- Unfolding identity for `HyperbolicSurface.hypWeingartenMatrix`. -/
theorem hypWeingartenMatrix_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypWeingartenMatrix σ p = -((hypFirstFundForm σ p)⁻¹ * hypSecondFundFormMat σ p) := rfl

private lemma matrix_inv_smul_of_ne_zero {n : ℕ} {c : ℝ} (hc : c ≠ 0)
    (A : Matrix (Fin n) (Fin n) ℝ) : (c • A)⁻¹ = c⁻¹ • A⁻¹ := by
  by_cases hA : IsUnit A.det
  · refine Matrix.inv_eq_left_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, inv_mul_cancel₀ hc, one_smul,
      Matrix.nonsing_inv_mul _ hA]
  · have hcA : ¬ IsUnit (c • A).det := by
      rw [Matrix.det_smul, Fintype.card_fin]
      exact fun h ↦ hA (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul h.ne_zero))
    rw [Matrix.nonsing_inv_apply_not_isUnit _ hcA, Matrix.nonsing_inv_apply_not_isUnit _ hA,
      smul_zero]

@[simp] theorem hypWeingartenMatrix_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : ParametricSurface.normalCross σ p = 0) : hypWeingartenMatrix σ p = 0 := by
  have hdet0 : (ParametricSurface.firstFundForm σ p).det = 0 := by
    rw [ParametricSurface.firstFundForm_det_eq_norm_sq_normalCross, h, norm_zero,
      zero_pow two_ne_zero]
  have hnot : ¬ IsUnit (hypFirstFundForm σ p).det := by
    rw [hypFirstFundForm_eq_smul, Matrix.det_smul, hdet0, mul_zero]; exact not_isUnit_zero
  rw [hypWeingartenMatrix_def, Matrix.nonsing_inv_apply_not_isUnit _ hnot, Matrix.zero_mul,
    neg_zero]

/-- **Conformal transformation of the Weingarten matrix.** At any point with `σ p 2 ≠ 0`,
`W^{ℍ³}(p) = σ(p)_2 • W^e(p) - (N^e(p))_2 • I₂`. -/
theorem hypWeingartenMatrix_eq {σ : ℝ² → ℝ³} {p : ℝ²} (hz : σ p 2 ≠ 0) :
    hypWeingartenMatrix σ p =
      σ p 2 • ParametricSurface.weingartenMatrix σ p -
        ParametricSurface.unitNormal σ p 2 • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  by_cases hnc : ParametricSurface.normalCross σ p = 0
  · simp [hnc, ParametricSurface.weingartenMatrix_of_normalCross_eq_zero hnc]
  · have hI : IsUnit (ParametricSurface.firstFundForm σ p).det :=
      (ParametricSurface.isUnit_firstFundForm_det_iff σ p).mpr hnc
    have hz2 : (σ p 2 ^ 2)⁻¹ ≠ 0 := inv_ne_zero (pow_ne_zero 2 hz)
    rw [hypWeingartenMatrix_def, hypFirstFundForm_eq_smul, hypSecondFundFormMat_eq hz,
      matrix_inv_smul_of_ne_zero hz2, inv_inv, Matrix.mul_add, Matrix.smul_mul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.mul_smul, smul_smul, smul_smul,
      Matrix.nonsing_inv_mul _ hI, neg_add, ParametricSurface.weingartenMatrix_def,
      Matrix.neg_mul, smul_neg]
    have h1 : σ p 2 ^ 2 * (σ p 2)⁻¹ = σ p 2 := by field_simp [hz]
    have h2 : σ p 2 ^ 2 * (ParametricSurface.unitNormal σ p 2 / σ p 2 ^ 2) =
        ParametricSurface.unitNormal σ p 2 := by field_simp [hz]
    rw [h1, h2, sub_eq_add_neg]

/-- The **hyperbolic scalar mean curvature** `H^{ℍ³}(p) = -(1 / 2) tr(W^{ℍ³}(p))` of a
parametrized surface `σ : ℝ² → ℝ³` at `p`. -/
def hypMeanCurvature (σ : ℝ² → ℝ³) (p : ℝ²) : ℝ := -(1 / 2 : ℝ) * (hypWeingartenMatrix σ p).trace

/-- Unfolding identity for `HyperbolicSurface.hypMeanCurvature`. -/
theorem hypMeanCurvature_def (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypMeanCurvature σ p = -(1 / 2 : ℝ) * (hypWeingartenMatrix σ p).trace := rfl

@[simp] theorem hypMeanCurvature_of_normalCross_eq_zero {σ : ℝ² → ℝ³} {p : ℝ²}
    (h : ParametricSurface.normalCross σ p = 0) : hypMeanCurvature σ p = 0 := by
  simp [hypMeanCurvature_def, h]

/-- **Fundamental conformal mean curvature formula in `ℍ³`.** For any surface `σ : ℝ² → ℝ³` and
point `p : ℝ²` with `σ p 2 ≠ 0`,
`H^{ℍ³}(p) = σ(p)_2 * H^e(p) + (N^e(p))_2`. -/
theorem hypMeanCurvature_eq_mul_meanCurvature_add_unitNormal {σ : ℝ² → ℝ³} {p : ℝ²}
    (hz : σ p 2 ≠ 0) :
    hypMeanCurvature σ p =
      σ p 2 * ParametricSurface.meanCurvature σ p + ParametricSurface.unitNormal σ p 2 := by
  rw [hypMeanCurvature_def, hypWeingartenMatrix_eq hz, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, smul_eq_mul,
    ParametricSurface.meanCurvature_def]
  push_cast; ring

end FundamentalForms

/-! ### Invariance under hyperbolic isometries -/

section HyperbolicIsometries

private lemma hypUnitNormal_add_horizontal (σ : ℝ² → ℝ³) {c : ℝ³} (hc : c 2 = 0) (p : ℝ²) :
    hypUnitNormal (fun q ↦ σ q + c) p = hypUnitNormal σ p := by
  rw [hypUnitNormal_def, hypUnitNormal_def, ParametricSurface.unitNormal_add_const]
  change (σ p 2 + c 2) • _ = _; rw [hc, add_zero]

private lemma hypFirstFundForm_add_horizontal (σ : ℝ² → ℝ³) {c : ℝ³} (hc : c 2 = 0) (p : ℝ²) :
    hypFirstFundForm (fun q ↦ σ q + c) p = hypFirstFundForm σ p := by
  rw [hypFirstFundForm_eq_smul, hypFirstFundForm_eq_smul,
    ParametricSurface.firstFundForm_add_const]
  change ((σ p 2 + c 2) ^ 2)⁻¹ • _ = _; rw [hc, add_zero]

private lemma hypSecondFundFormMat_add_horizontal (σ : ℝ² → ℝ³) {c : ℝ³} (hc : c 2 = 0) (p : ℝ²) :
    hypSecondFundFormMat (fun q ↦ σ q + c) p = hypSecondFundFormMat σ p := by
  ext i j
  rw [hypSecondFundFormMat_apply, hypSecondFundFormMat_apply,
    ParametricSurface.paramTangent_add_const, ParametricSurface.paramTangent_add_const,
    ParametricSurface.paramSecondDeriv_add_const, hypUnitNormal_add_horizontal σ hc p]
  change hypInner (σ p 2 + c 2) (hypCovDeriv (σ p 2 + c 2) _ _ _) _ = _; rw [hc, add_zero]

/-- Horizontal translation (`c 2 = 0`) preserves `hypMeanCurvature`. -/
theorem hypMeanCurvature_add_horizontal (σ : ℝ² → ℝ³) {c : ℝ³} (hc : c 2 = 0) (p : ℝ²) :
    hypMeanCurvature (fun q ↦ σ q + c) p = hypMeanCurvature σ p := by
  rw [hypMeanCurvature_def, hypMeanCurvature_def, hypWeingartenMatrix_def,
    hypWeingartenMatrix_def, hypFirstFundForm_add_horizontal σ hc p,
    hypSecondFundFormMat_add_horizontal σ hc p]

/-- Horizontal translation (`c 2 = 0`) preserves the vertical normal pairing
`⟨N^{ℍ³}, ∂_z⟩_{ℍ³}`. -/
theorem hypInner_hypUnitNormal_verticalVec_add_horizontal (σ : ℝ² → ℝ³) {c : ℝ³} (hc : c 2 = 0)
    (p : ℝ²) :
    hypInner ((fun q ↦ σ q + c) p 2) (hypUnitNormal (fun q ↦ σ q + c) p) verticalVec =
      hypInner (σ p 2) (hypUnitNormal σ p) verticalVec := by
  rw [hypInner_hypUnitNormal_verticalVec (fun q ↦ σ q + c) p,
    hypInner_hypUnitNormal_verticalVec σ p, ParametricSurface.unitNormal_add_const]
  change _ / (σ p 2 + c 2) = _; rw [hc, add_zero]

private lemma rotationZ_verticalVec (θ : ℝ) :
    ParametricSurface.rotationZ θ verticalVec = verticalVec := by
  ext k; fin_cases k <;> simp

private lemma hypCovDeriv_rotationZ (θ z : ℝ) (u v w : ℝ³) :
    hypCovDeriv z (ParametricSurface.rotationZ θ u) (ParametricSurface.rotationZ θ v)
        (ParametricSurface.rotationZ θ w) =
      ParametricSurface.rotationZ θ (hypCovDeriv z u v w) := by
  rw [hypCovDeriv_def, hypCovDeriv_def, map_add, map_smul, map_sub, map_sub, map_smul, map_smul,
    map_smul, (ParametricSurface.rotationZ θ).inner_map_map, rotationZ_verticalVec,
    ParametricSurface.rotationZ_apply_two, ParametricSurface.rotationZ_apply_two]

private lemma hypUnitNormal_comp_rotationZ (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypUnitNormal (ParametricSurface.rotationZ θ ∘ σ) p =
      ParametricSurface.rotationZ θ (hypUnitNormal σ p) := by
  rw [hypUnitNormal_def, hypUnitNormal_def, Function.comp_apply,
    ParametricSurface.rotationZ_apply_two,
    ParametricSurface.unitNormal_comp_isometry (ParametricSurface.rotationZ θ)
      (ParametricSurface.rotationZ_preserves_cross θ), map_smul]

private lemma hypFirstFundForm_comp_rotationZ (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypFirstFundForm (ParametricSurface.rotationZ θ ∘ σ) p = hypFirstFundForm σ p := by
  rw [hypFirstFundForm_eq_smul, hypFirstFundForm_eq_smul, Function.comp_apply,
    ParametricSurface.rotationZ_apply_two, ParametricSurface.firstFundForm_comp_isometry]

private lemma hypSecondFundFormMat_comp_rotationZ (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypSecondFundFormMat (ParametricSurface.rotationZ θ ∘ σ) p = hypSecondFundFormMat σ p := by
  ext i j
  rw [hypSecondFundFormMat_apply, hypSecondFundFormMat_apply, Function.comp_apply,
    ParametricSurface.rotationZ_apply_two, ParametricSurface.paramTangent_comp_isometry,
    ParametricSurface.paramTangent_comp_isometry, ParametricSurface.paramSecondDeriv_comp_isometry,
    hypUnitNormal_comp_rotationZ, hypCovDeriv_rotationZ, hypInner_def, hypInner_def,
    (ParametricSurface.rotationZ θ).inner_map_map]

/-- Vertical-axis rotation preserves `hypMeanCurvature`. -/
theorem hypMeanCurvature_comp_rotationZ (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypMeanCurvature (ParametricSurface.rotationZ θ ∘ σ) p = hypMeanCurvature σ p := by
  rw [hypMeanCurvature_def, hypMeanCurvature_def, hypWeingartenMatrix_def,
    hypWeingartenMatrix_def, hypFirstFundForm_comp_rotationZ, hypSecondFundFormMat_comp_rotationZ]

/-- Vertical-axis rotation preserves the vertical normal pairing `⟨N^{ℍ³}, ∂_z⟩_{ℍ³}`. -/
theorem hypInner_hypUnitNormal_verticalVec_comp_rotationZ (θ : ℝ) (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypInner ((ParametricSurface.rotationZ θ ∘ σ) p 2)
        (hypUnitNormal (ParametricSurface.rotationZ θ ∘ σ) p) verticalVec =
      hypInner (σ p 2) (hypUnitNormal σ p) verticalVec := by
  rw [hypInner_hypUnitNormal_verticalVec (ParametricSurface.rotationZ θ ∘ σ) p,
    hypInner_hypUnitNormal_verticalVec σ p, Function.comp_apply,
    ParametricSurface.rotationZ_apply_two, ParametricSurface.unitNormal_comp_rotationZ_two]

private lemma hypCovDeriv_const_smul {c : ℝ} (hc : c ≠ 0) (z : ℝ) (u v w : ℝ³) :
    hypCovDeriv (c * z) (c • u) (c • v) (c • w) = c • hypCovDeriv z u v w := by
  rw [hypCovDeriv_def, hypCovDeriv_def, smul_add, real_inner_smul_left, real_inner_smul_right]
  congr 1; ext k
  simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, mul_inv]; field_simp [hc]

private lemma hypUnitNormal_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypUnitNormal (fun q ↦ c • σ q) p = c • hypUnitNormal σ p := by
  rw [hypUnitNormal_def, hypUnitNormal_def, ParametricSurface.unitNormal_const_smul hc, smul_smul]
  rfl

private lemma hypFirstFundForm_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypFirstFundForm (fun q ↦ c • σ q) p = hypFirstFundForm σ p := by
  rw [hypFirstFundForm_eq_smul, hypFirstFundForm_eq_smul,
    ParametricSurface.firstFundForm_const_smul hc, smul_smul]
  have hscalar : ((c • σ p) 2 ^ 2)⁻¹ * c ^ 2 = (σ p 2 ^ 2)⁻¹ := by
    change ((c * σ p 2) ^ 2)⁻¹ * c ^ 2 = (σ p 2 ^ 2)⁻¹
    rw [mul_pow, mul_inv, mul_comm (c ^ 2)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc),
      mul_one]
  rw [hscalar]

private lemma hypSecondFundFormMat_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypSecondFundFormMat (fun q ↦ c • σ q) p = hypSecondFundFormMat σ p := by
  ext i j
  rw [hypSecondFundFormMat_apply, hypSecondFundFormMat_apply,
    ParametricSurface.paramTangent_const_smul hc, ParametricSurface.paramTangent_const_smul hc,
    ParametricSurface.paramSecondDeriv_const_smul hc, hypUnitNormal_const_smul hc]
  change hypInner (c * σ p 2) (hypCovDeriv (c * σ p 2) _ _ _) _ = _
  rw [hypCovDeriv_const_smul hc, hypInner_def, hypInner_def, real_inner_smul_left,
    real_inner_smul_right, mul_pow]
  by_cases hz : σ p 2 = 0
  · simp [hz]
  · field_simp [hc, hz]

/-- **Hyperbolic translation invariance of hyperbolic mean curvature.** Nonzero Euclidean
homothety `c • σ` preserves `hypMeanCurvature`. -/
theorem hypMeanCurvature_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³) (p : ℝ²) :
    hypMeanCurvature (fun q ↦ c • σ q) p = hypMeanCurvature σ p := by
  rw [hypMeanCurvature_def, hypMeanCurvature_def, hypWeingartenMatrix_def,
    hypWeingartenMatrix_def, hypFirstFundForm_const_smul hc, hypSecondFundFormMat_const_smul hc]

/-- **Inverse scaling of the vertical normal pairing under homotheties.** Euclidean homothety
`c • σ` scales `⟨N^{ℍ³}, ∂_z⟩_{ℍ³}` by `c⁻¹`. -/
theorem hypInner_hypUnitNormal_verticalVec_const_smul {c : ℝ} (hc : c ≠ 0) (σ : ℝ² → ℝ³)
    (p : ℝ²) :
    hypInner ((fun q ↦ c • σ q) p 2) (hypUnitNormal (fun q ↦ c • σ q) p) verticalVec =
      c⁻¹ * hypInner (σ p 2) (hypUnitNormal σ p) verticalVec := by
  rw [hypInner_hypUnitNormal_verticalVec (fun q ↦ c • σ q) p,
    hypInner_hypUnitNormal_verticalVec σ p, ParametricSurface.unitNormal_const_smul hc]
  change _ / (c * σ p 2) = _
  rw [div_mul_eq_div_div, div_eq_inv_mul]; ring

end HyperbolicIsometries

/-! ### Private coordinate-calculus helpers for parametrized families -/

section ParamHelpers

private def proj0 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)

private def proj1 : ℝ² →L[ℝ] ℝ := EuclideanSpace.proj (1 : Fin 2)

@[simp] private lemma proj0_apply (p : ℝ²) : proj0 p = p 0 := rfl

@[simp] private lemma proj1_apply (p : ℝ²) : proj1 p = p 1 := rfl

private lemma proj0_single_zero : proj0 (EuclideanSpace.single 0 1) = 1 := by simp [proj0]

private lemma proj0_single_one : proj0 (EuclideanSpace.single 1 1) = 0 := by simp [proj0]

private lemma proj1_single_zero : proj1 (EuclideanSpace.single 0 1) = 0 := by simp [proj1]

private lemma proj1_single_one : proj1 (EuclideanSpace.single 1 1) = 1 := by simp [proj1]

private lemma hasFDerivAt_comp_proj0 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {p : ℝ²} (hf : HasDerivAt f f' (p 0)) :
    HasFDerivAt (fun q : ℝ² ↦ f (q 0)) (proj0.smulRight f') p := by
  have h : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ f') (proj0 p) := hf.hasFDerivAt
  have hc := h.comp p proj0.hasFDerivAt
  have hclm : (ContinuousLinearMap.toSpanSingleton ℝ f').comp proj0 = proj0.smulRight f' := by
    ext v; rfl
  rwa [hclm] at hc

private lemma hasFDerivAt_comp_proj1 {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} {f' : F} {p : ℝ²} (hf : HasDerivAt f f' (p 1)) :
    HasFDerivAt (fun q : ℝ² ↦ f (q 1)) (proj1.smulRight f') p := by
  have h : HasFDerivAt f (ContinuousLinearMap.toSpanSingleton ℝ f') (proj1 p) := hf.hasFDerivAt
  have hc := h.comp p proj1.hasFDerivAt
  have hclm : (ContinuousLinearMap.toSpanSingleton ℝ f').comp proj1 = proj1.smulRight f' := by
    ext v; rfl
  rwa [hclm] at hc

private lemma hasFDerivAt_toLp_fin3 {f₀ f₁ f₂ : ℝ² → ℝ} {L₀ L₁ L₂ : ℝ² →L[ℝ] ℝ} {p : ℝ²}
    (h₀ : HasFDerivAt f₀ L₀ p) (h₁ : HasFDerivAt f₁ L₁ p) (h₂ : HasFDerivAt f₂ L₂ p) :
    HasFDerivAt (fun q : ℝ² ↦ !₂[f₀ q, f₁ q, f₂ q])
      ((EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.comp
        (ContinuousLinearMap.pi ![L₀, L₁, L₂])) p := by
  have hpi : HasFDerivAt (fun q : ℝ² ↦ ![f₀ q, f₁ q, f₂ q])
      (ContinuousLinearMap.pi ![L₀, L₁, L₂]) p := by
    rw [hasFDerivAt_pi]
    intro i; fin_cases i <;> [exact h₀; exact h₁; exact h₂]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).symm.toContinuousLinearMap.hasFDerivAt.comp p hpi

private lemma paramTangent_of_hasFDerivAt_fin3 {f₀ f₁ f₂ : ℝ² → ℝ} {L₀ L₁ L₂ : ℝ² →L[ℝ] ℝ}
    {p : ℝ²} (h₀ : HasFDerivAt f₀ L₀ p) (h₁ : HasFDerivAt f₁ L₁ p) (h₂ : HasFDerivAt f₂ L₂ p)
    (i : Fin 2) :
    ParametricSurface.paramTangent (fun q : ℝ² ↦ !₂[f₀ q, f₁ q, f₂ q]) p i =
      !₂[L₀ (EuclideanSpace.single i 1), L₁ (EuclideanSpace.single i 1),
        L₂ (EuclideanSpace.single i 1)] := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_toLp_fin3 h₀ h₁ h₂).fderiv]
  ext k; fin_cases k <;> rfl

private lemma fderiv_of_eventuallyEq_toLp_fin3 {g : ℝ² → ℝ³} {f₀ f₁ f₂ : ℝ² → ℝ}
    {L₀ L₁ L₂ : ℝ² →L[ℝ] ℝ} {p : ℝ²}
    (hev : g =ᶠ[𝓝 p] fun q ↦ !₂[f₀ q, f₁ q, f₂ q])
    (h₀ : HasFDerivAt f₀ L₀ p) (h₁ : HasFDerivAt f₁ L₁ p) (h₂ : HasFDerivAt f₂ L₂ p)
    (i : Fin 2) :
    fderiv ℝ g p (EuclideanSpace.single i 1) =
      !₂[L₀ (EuclideanSpace.single i 1), L₁ (EuclideanSpace.single i 1),
        L₂ (EuclideanSpace.single i 1)] := by
  rw [hev.fderiv_eq, (hasFDerivAt_toLp_fin3 h₀ h₁ h₂).fderiv]
  ext k; fin_cases k <;> rfl

private lemma inner_toLp3 (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    inner ℝ (!₂[a₀, a₁, a₂] : ℝ³) (!₂[b₀, b₁, b₂] : ℝ³) =
      b₀ * a₀ + b₁ * a₁ + b₂ * a₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  change (![b₀, b₁, b₂] ⬝ᵥ ![a₀, a₁, a₂]) = _
  simp [add_assoc]

private lemma meanCurvature_of_orthogonal_firstFundForm {σ : ℝ² → ℝ³} {p : ℝ²}
    {E G e g : ℝ} (hnc : ParametricSurface.normalCross σ p ≠ 0)
    (hI00 : ParametricSurface.firstFundForm σ p 0 0 = E)
    (hI01 : ParametricSurface.firstFundForm σ p 0 1 = 0)
    (hI11 : ParametricSurface.firstFundForm σ p 1 1 = G)
    (hII00 : ParametricSurface.secondFundFormMat σ p 0 0 = e)
    (hII11 : ParametricSurface.secondFundFormMat σ p 1 1 = g) :
    ParametricSurface.meanCurvature σ p = (e * G + g * E) / (2 * (E * G)) := by
  have h := ParametricSurface.meanCurvature_eq_div hnc
  change ParametricSurface.meanCurvature σ p =
    (ParametricSurface.secondFundFormMat σ p 0 0 * ParametricSurface.firstFundForm σ p 1 1 -
      (ParametricSurface.secondFundFormMat σ p 0 1 +
        ParametricSurface.secondFundFormMat σ p 1 0) * ParametricSurface.firstFundForm σ p 0 1 +
      ParametricSurface.secondFundFormMat σ p 1 1 * ParametricSurface.firstFundForm σ p 0 0) /
    (2 * (ParametricSurface.firstFundForm σ p 0 0 * ParametricSurface.firstFundForm σ p 1 1 -
      ParametricSurface.firstFundForm σ p 0 1 ^ 2)) at h
  rw [h, hI00, hI01, hI11, hII00, hII11]
  ring

private lemma inner_deriv_eq_zero_of_eventually_norm_eq_one {α : ℝ → ℝ³} {s : ℝ}
    (hα_diff : DifferentiableAt ℝ α s) (hα_norm : ∀ᶠ u in 𝓝 s, ‖α u‖ = 1) :
    inner ℝ (α s) (deriv α s) = 0 := by
  have hd := hα_diff.hasDerivAt.inner ℝ hα_diff.hasDerivAt
  have hev : (fun u ↦ inner ℝ (α u) (α u)) =ᶠ[𝓝 s] fun _ ↦ (1 : ℝ) :=
    hα_norm.mono fun u hu ↦ by
      change inner ℝ (α u) (α u) = 1
      rw [real_inner_self_eq_norm_sq, hu, one_pow]
  have h0 : inner ℝ (α s) (deriv α s) + inner ℝ (deriv α s) (α s) = 0 :=
    hd.unique ((hasDerivAt_const s (1 : ℝ)).congr_of_eventuallyEq hev)
  have hcomm : inner ℝ (deriv α s) (α s) = inner ℝ (α s) (deriv α s) := real_inner_comm _ _
  linarith

private lemma norm_cross_of_orthonormal {u v : ℝ³} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (huv : inner ℝ v u = 0) : ‖toLp 2 (ofLp u ⨯₃ ofLp v)‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
    cross_dot_cross]
  have h1 : ofLp u ⬝ᵥ ofLp u = 1 := by
    have h := real_inner_self_eq_norm_sq u
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hu, one_pow] at h; exact h
  have h2 : ofLp v ⬝ᵥ ofLp v = 1 := by
    have h := real_inner_self_eq_norm_sq v
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, hv, one_pow] at h; exact h
  have h12 : ofLp u ⬝ᵥ ofLp v = 0 := by
    have h := huv
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h; exact h
  rw [h1, h2, h12]; ring

end ParamHelpers

/-! ### Graphs, horospheres, and vertical planes -/

section GraphsHorospheresPlanes

/-- **Hyperbolic mean curvature of a `C²` graph.** For `u : ℝ² → ℝ` twice continuously
differentiable at `x` with `u x ≠ 0`,
`H^{ℍ³}(X_u)(x) = (u(x) / 2) * (minimalGraphOp u x / W(x)³) + 1 / W(x)`. -/
theorem hypMeanCurvature_graphImmersion {u : ℝ² → ℝ} {x : ℝ²}
    (hu : ContDiffAt ℝ 2 u x) (hux : u x ≠ 0) :
    hypMeanCurvature (TauCeti.graphImmersion u) x =
      (u x / 2) * (MinimalSurface.minimalGraphOp u x / TauCeti.graphAreaElement u x ^ 3) +
        1 / TauCeti.graphAreaElement u x := by
  have hdiff : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hz : TauCeti.graphImmersion u x 2 = u x := TauCeti.graphImmersion_last u x
  have hN2 : ParametricSurface.unitNormal (TauCeti.graphImmersion u) x 2 =
      1 / TauCeti.graphAreaElement u x := by
    rw [MinimalSurface.unitNormal_graphImmersion hdiff,
      show (2 : Fin 3) = Fin.last 2 from rfl, TauCeti.graphUpwardNormal_last, one_div]
  rw [hypMeanCurvature_eq_mul_meanCurvature_add_unitNormal (hz ▸ hux), hz, hN2,
    MinimalSurface.meanCurvature_graphImmersion hu]
  ring

/-- **Vertical normal pairing of a differentiable graph.** For `u : ℝ² → ℝ` differentiable at `x`,
`⟨N^{ℍ³}(X_u), ∂_z⟩_{ℍ³} = 1 / (u(x) * W(x))`. -/
theorem hypInner_hypUnitNormal_verticalVec_graphImmersion {u : ℝ² → ℝ} {x : ℝ²}
    (hu : DifferentiableAt ℝ u x) :
    hypInner (u x) (hypUnitNormal (TauCeti.graphImmersion u) x) verticalVec =
      1 / (u x * TauCeti.graphAreaElement u x) := by
  have hz : TauCeti.graphImmersion u x 2 = u x := TauCeti.graphImmersion_last u x
  have h := hypInner_hypUnitNormal_verticalVec (TauCeti.graphImmersion u) x
  rw [hz, MinimalSurface.unitNormal_graphImmersion hu,
    show (2 : Fin 3) = Fin.last 2 from rfl, TauCeti.graphUpwardNormal_last, inv_eq_one_div,
    div_div, mul_comm] at h
  exact h

/-- Parametrization `p ↦ (p 0, p 1, c)` of the horizontal horosphere at height `c`. -/
def horosphereParam (c : ℝ) (p : ℝ²) : ℝ³ := !₂[p 0, p 1, c]

/-- Unfolding identity for `HyperbolicSurface.horosphereParam`. -/
theorem horosphereParam_def (c : ℝ) (p : ℝ²) : horosphereParam c p = !₂[p 0, p 1, c] := rfl

@[simp] theorem horosphereParam_apply_zero (c : ℝ) (p : ℝ²) : horosphereParam c p 0 = p 0 := rfl

@[simp] theorem horosphereParam_apply_one (c : ℝ) (p : ℝ²) : horosphereParam c p 1 = p 1 := rfl

@[simp] theorem horosphereParam_apply_two (c : ℝ) (p : ℝ²) : horosphereParam c p 2 = c := rfl

/-- The horosphere parametrization coincides with the constant graph `TauCeti.graphImmersion`. -/
theorem horosphereParam_eq_graphImmersion (c : ℝ) :
    horosphereParam c = TauCeti.graphImmersion (fun _ : ℝ² ↦ c) := by
  funext p; ext k; fin_cases k
  · exact (TauCeti.graphImmersion_castSucc (fun _ : ℝ² ↦ c) p 0).symm
  · exact (TauCeti.graphImmersion_castSucc (fun _ : ℝ² ↦ c) p 1).symm
  · exact (TauCeti.graphImmersion_last (fun _ : ℝ² ↦ c) p).symm

/-- The Euclidean unit normal of a horosphere is the upward vertical vector `verticalVec`. -/
theorem unitNormal_horosphereParam (c : ℝ) (p : ℝ²) :
    ParametricSurface.unitNormal (horosphereParam c) p = verticalVec := by
  rw [horosphereParam_eq_graphImmersion,
    MinimalSurface.unitNormal_graphImmersion (differentiableAt_const c)]
  have hW : TauCeti.graphAreaElement (fun _ : ℝ² ↦ c) p = 1 := by
    rw [MinimalSurface.graphAreaElement_eq_sqrt_partials]; simp
  ext k; fin_cases k
  · change TauCeti.graphUpwardNormal (fun _ : ℝ² ↦ c) p (0 : Fin 2).castSucc = verticalVec 0
    rw [TauCeti.graphUpwardNormal_castSucc, ← MinimalSurface.partialX_eq_gradient]; simp
  · change TauCeti.graphUpwardNormal (fun _ : ℝ² ↦ c) p (1 : Fin 2).castSucc = verticalVec 1
    rw [TauCeti.graphUpwardNormal_castSucc, ← MinimalSurface.partialY_eq_gradient]; simp
  · change TauCeti.graphUpwardNormal (fun _ : ℝ² ↦ c) p (Fin.last 2) = verticalVec 2
    rw [TauCeti.graphUpwardNormal_last, hW, inv_one, verticalVec_two]

/-- Every horosphere at height `c ≠ 0` has constant hyperbolic mean curvature `1`. -/
theorem hypMeanCurvature_horosphereParam {c : ℝ} (hc : c ≠ 0) (p : ℝ²) :
    hypMeanCurvature (horosphereParam c) p = 1 := by
  rw [horosphereParam_eq_graphImmersion, hypMeanCurvature_graphImmersion contDiffAt_const hc,
    MinimalSurface.minimalGraphOp_const, MinimalSurface.graphAreaElement_eq_sqrt_partials]
  simp

/-- Vertical normal pairing of the horosphere at height `c`: `⟨N^{ℍ³}, ∂_z⟩_{ℍ³} = 1 / c`. -/
theorem hypInner_hypUnitNormal_verticalVec_horosphereParam (c : ℝ) (p : ℝ²) :
    hypInner c (hypUnitNormal (horosphereParam c) p) verticalVec = 1 / c := by
  have h := hypInner_hypUnitNormal_verticalVec (horosphereParam c) p
  rw [horosphereParam_apply_two, unitNormal_horosphereParam, verticalVec_two] at h
  exact h

/-- Parametrization `p ↦ (x₀ + a p 0, y₀ + b p 0, p 1)` of a vertical Euclidean half-plane
(a totally geodesic hyperbolic plane in `ℍ³`). -/
def verticalPlaneParam (x₀ y₀ a b : ℝ) (p : ℝ²) : ℝ³ := !₂[x₀ + a * p 0, y₀ + b * p 0, p 1]

/-- Unfolding identity for `HyperbolicSurface.verticalPlaneParam`. -/
theorem verticalPlaneParam_def (x₀ y₀ a b : ℝ) (p : ℝ²) :
    verticalPlaneParam x₀ y₀ a b p = !₂[x₀ + a * p 0, y₀ + b * p 0, p 1] := rfl

@[simp] theorem verticalPlaneParam_apply_zero (x₀ y₀ a b : ℝ) (p : ℝ²) :
    verticalPlaneParam x₀ y₀ a b p 0 = x₀ + a * p 0 := rfl

@[simp] theorem verticalPlaneParam_apply_one (x₀ y₀ a b : ℝ) (p : ℝ²) :
    verticalPlaneParam x₀ y₀ a b p 1 = y₀ + b * p 0 := rfl

@[simp] theorem verticalPlaneParam_apply_two (x₀ y₀ a b : ℝ) (p : ℝ²) :
    verticalPlaneParam x₀ y₀ a b p 2 = p 1 := rfl

private lemma paramTangent_verticalPlaneParam_zero (x₀ y₀ a b : ℝ) (p : ℝ²) :
    ParametricSurface.paramTangent (verticalPlaneParam x₀ y₀ a b) p 0 = !₂[a, b, 0] := by
  have h₀ : HasFDerivAt (fun q : ℝ² ↦ x₀ + a * q 0) (a • proj0) p :=
    (proj0.hasFDerivAt.const_mul a).const_add x₀
  have h₁ : HasFDerivAt (fun q : ℝ² ↦ y₀ + b * q 0) (b • proj0) p :=
    (proj0.hasFDerivAt.const_mul b).const_add y₀
  have h₂ : HasFDerivAt (fun q : ℝ² ↦ q 1) proj1 p := proj1.hasFDerivAt
  rw [show verticalPlaneParam x₀ y₀ a b = fun q ↦ !₂[x₀ + a * q 0, y₀ + b * q 0, q 1] from rfl,
    paramTangent_of_hasFDerivAt_fin3 h₀ h₁ h₂ 0]
  ext k; fin_cases k <;> simp

private lemma paramTangent_verticalPlaneParam_one (x₀ y₀ a b : ℝ) (p : ℝ²) :
    ParametricSurface.paramTangent (verticalPlaneParam x₀ y₀ a b) p 1 = !₂[0, 0, 1] := by
  have h₀ : HasFDerivAt (fun q : ℝ² ↦ x₀ + a * q 0) (a • proj0) p :=
    (proj0.hasFDerivAt.const_mul a).const_add x₀
  have h₁ : HasFDerivAt (fun q : ℝ² ↦ y₀ + b * q 0) (b • proj0) p :=
    (proj0.hasFDerivAt.const_mul b).const_add y₀
  have h₂ : HasFDerivAt (fun q : ℝ² ↦ q 1) proj1 p := proj1.hasFDerivAt
  rw [show verticalPlaneParam x₀ y₀ a b = fun q ↦ !₂[x₀ + a * q 0, y₀ + b * q 0, q 1] from rfl,
    paramTangent_of_hasFDerivAt_fin3 h₀ h₁ h₂ 1]
  ext k; fin_cases k <;> simp

/-- Cross-product normal of a vertical plane: `(b, -a, 0)`. -/
theorem normalCross_verticalPlaneParam (x₀ y₀ a b : ℝ) (p : ℝ²) :
    ParametricSurface.normalCross (verticalPlaneParam x₀ y₀ a b) p = !₂[b, -a, 0] := by
  rw [ParametricSurface.normalCross_def, paramTangent_verticalPlaneParam_zero,
    paramTangent_verticalPlaneParam_one]
  ext k; fin_cases k <;> simp [cross_apply]

/-- Euclidean unit normal of a unit-direction vertical plane (`a² + b² = 1`): `(b, -a, 0)`. -/
theorem unitNormal_verticalPlaneParam {a b : ℝ} (hab : a ^ 2 + b ^ 2 = 1) (x₀ y₀ : ℝ) (p : ℝ²) :
    ParametricSurface.unitNormal (verticalPlaneParam x₀ y₀ a b) p = !₂[b, -a, 0] := by
  have hnorm : ‖ParametricSurface.normalCross (verticalPlaneParam x₀ y₀ a b) p‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [normalCross_verticalPlaneParam, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change b ^ 2 + (-a) ^ 2 + 0 ^ 2 = 1 ^ 2
    linarith
  rw [ParametricSurface.unitNormal_def, hnorm, inv_one, one_smul, normalCross_verticalPlaneParam]

/-- The vertical component of the unit normal of any vertical plane vanishes. -/
theorem unitNormal_verticalPlaneParam_two (x₀ y₀ a b : ℝ) (p : ℝ²) :
    ParametricSurface.unitNormal (verticalPlaneParam x₀ y₀ a b) p 2 = 0 := by
  rw [ParametricSurface.unitNormal_def, normalCross_verticalPlaneParam]; simp

/-- Every vertical plane has vanishing hyperbolic mean curvature (it is totally geodesic). -/
theorem hypMeanCurvature_verticalPlaneParam (x₀ y₀ a b : ℝ) (p : ℝ²) :
    hypMeanCurvature (verticalPlaneParam x₀ y₀ a b) p = 0 := by
  have hII : ParametricSurface.secondFundFormMat (verticalPlaneParam x₀ y₀ a b) p = 0 := by
    ext i j
    have hconst : (fun q ↦ ParametricSurface.paramTangent (verticalPlaneParam x₀ y₀ a b) q j) =
        Function.const ℝ² (ParametricSurface.paramTangent (verticalPlaneParam x₀ y₀ a b) p j) := by
      funext q; fin_cases j
      · exact (paramTangent_verticalPlaneParam_zero x₀ y₀ a b q).trans
          (paramTangent_verticalPlaneParam_zero x₀ y₀ a b p).symm
      · exact (paramTangent_verticalPlaneParam_one x₀ y₀ a b q).trans
          (paramTangent_verticalPlaneParam_one x₀ y₀ a b p).symm
    rw [ParametricSurface.secondFundFormMat_apply, ParametricSurface.paramSecondDeriv_def, hconst,
      fderiv_const]; simp
  by_cases hz : p 1 = 0
  · have hI : hypFirstFundForm (verticalPlaneParam x₀ y₀ a b) p = 0 := by
      rw [hypFirstFundForm_eq_smul, verticalPlaneParam_apply_two, hz]; simp
    rw [hypMeanCurvature_def, hypWeingartenMatrix_def, hI, Matrix.inv_zero, Matrix.zero_mul,
      neg_zero, Matrix.trace_zero, mul_zero]
  · rw [hypMeanCurvature_eq_mul_meanCurvature_add_unitNormal (by simpa using hz),
      unitNormal_verticalPlaneParam_two, ParametricSurface.meanCurvature_def,
      ParametricSurface.weingartenMatrix_def, hII, Matrix.mul_zero, Matrix.trace_zero]
    ring

/-- The vertical normal pairing of any vertical plane vanishes identically. -/
theorem hypInner_hypUnitNormal_verticalVec_verticalPlaneParam (x₀ y₀ a b : ℝ) (p : ℝ²) :
    hypInner (p 1) (hypUnitNormal (verticalPlaneParam x₀ y₀ a b) p) verticalVec = 0 := by
  have h := hypInner_hypUnitNormal_verticalVec (verticalPlaneParam x₀ y₀ a b) p
  rw [verticalPlaneParam_apply_two, unitNormal_verticalPlaneParam_two, zero_div] at h
  exact h

end GraphsHorospheresPlanes

/-! ### Hyperbolic-translation invariant radial cones -/

section RadialCone

/-- Parametrization `p ↦ p 1 • α (p 0)` of a radial cone over a spherical curve `α : ℝ → ℝ³`
(a surface invariant under the hyperbolic translations `x ↦ c • x`). -/
def radialConeParam (α : ℝ → ℝ³) (p : ℝ²) : ℝ³ :=
  p 1 • α (p 0)

/-- Unfolding identity for `HyperbolicSurface.radialConeParam`. -/
theorem radialConeParam_def (α : ℝ → ℝ³) (p : ℝ²) : radialConeParam α p = p 1 • α (p 0) := rfl

@[simp]
theorem radialConeParam_apply (α : ℝ → ℝ³) (p : ℝ²) : radialConeParam α p = p 1 • α (p 0) := rfl

private lemma hasFDerivAt_radialConeParam {α : ℝ → ℝ³} {p : ℝ²}
    (hα : DifferentiableAt ℝ α (p 0)) :
    HasFDerivAt (radialConeParam α)
      (p 1 • proj0.smulRight (deriv α (p 0)) + proj1.smulRight (α (p 0))) p :=
  (proj1.hasFDerivAt : HasFDerivAt (fun q : ℝ² ↦ q 1) proj1 p).smul
    (hasFDerivAt_comp_proj0 hα.hasDerivAt)

/-- First coordinate tangent vector of a radial cone: `∂_0 (p 1 • α (p 0)) = p 1 • α'(p 0)`. -/
theorem paramTangent_radialConeParam_zero {α : ℝ → ℝ³} {p : ℝ²}
    (hα : DifferentiableAt ℝ α (p 0)) :
    ParametricSurface.paramTangent (radialConeParam α) p 0 = p 1 • deriv α (p 0) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_radialConeParam hα).fderiv]; simp

/-- Second coordinate tangent vector of a radial cone: `∂_1 (p 1 • α (p 0)) = α (p 0)`. -/
theorem paramTangent_radialConeParam_one {α : ℝ → ℝ³} {p : ℝ²}
    (hα : DifferentiableAt ℝ α (p 0)) :
    ParametricSurface.paramTangent (radialConeParam α) p 1 = α (p 0) := by
  rw [ParametricSurface.paramTangent_def, (hasFDerivAt_radialConeParam hα).fderiv]; simp

/-- Euclidean unit normal of a radial cone over a unit-speed spherical curve `α` at `p 1 > 0`:
`N^e = α'(p 0) × α(p 0)`. -/
theorem unitNormal_radialConeParam {α : ℝ → ℝ³} {p : ℝ²}
    (hα_diff : DifferentiableAt ℝ α (p 0)) (hα_norm : ∀ᶠ u in 𝓝 (p 0), ‖α u‖ = 1)
    (hα'_norm : ‖deriv α (p 0)‖ = 1) (ht : 0 < p 1) :
    ParametricSurface.unitNormal (radialConeParam α) p =
      toLp 2 (ofLp (deriv α (p 0)) ⨯₃ ofLp (α (p 0))) := by
  have hnc : ParametricSurface.normalCross (radialConeParam α) p =
      p 1 • toLp 2 (ofLp (deriv α (p 0)) ⨯₃ ofLp (α (p 0))) := by
    rw [ParametricSurface.normalCross_def, paramTangent_radialConeParam_zero hα_diff,
      paramTangent_radialConeParam_one hα_diff]
    ext k; fin_cases k <;> simp [cross_apply, mul_sub]
  have hcross_norm := norm_cross_of_orthonormal hα'_norm hα_norm.self_of_nhds
    (inner_deriv_eq_zero_of_eventually_norm_eq_one hα_diff hα_norm)
  rw [ParametricSurface.unitNormal_def, hnc, norm_smul, Real.norm_of_nonneg ht.le, hcross_norm,
    mul_one, smul_smul, inv_mul_cancel₀ ht.ne', one_smul]

/-- Euclidean scalar mean curvature of a radial cone over a `C²` unit-speed spherical curve `α`:
`H^e(p) = (1 / 2) * ⟨α'(p 0) × α(p 0), α''(p 0)⟩ / p 1`. -/
theorem meanCurvature_radialConeParam {α : ℝ → ℝ³} {p : ℝ²}
    (hα : ContDiffAt ℝ 2 α (p 0)) (hα_norm : ∀ᶠ u in 𝓝 (p 0), ‖α u‖ = 1)
    (hα'_norm : ‖deriv α (p 0)‖ = 1) (ht : 0 < p 1) :
    ParametricSurface.meanCurvature (radialConeParam α) p =
      (1 / 2 : ℝ) *
        inner ℝ (toLp 2 (ofLp (deriv α (p 0)) ⨯₃ ofLp (α (p 0)))) (deriv (deriv α) (p 0)) /
          p 1 := by
  have hα_diff : DifferentiableAt ℝ α (p 0) := hα.differentiableAt (by norm_num)
  have hα1 : ‖α (p 0)‖ = 1 := hα_norm.self_of_nhds
  have horth := inner_deriv_eq_zero_of_eventually_norm_eq_one hα_diff hα_norm
  have hN := unitNormal_radialConeParam hα_diff hα_norm hα'_norm ht
  have hcross_norm := norm_cross_of_orthonormal hα'_norm hα1 horth
  have hnc : ParametricSurface.normalCross (radialConeParam α) p ≠ 0 := by
    intro h0
    have h1 := ParametricSurface.unitNormal_of_normalCross_eq_zero h0
    rw [hN] at h1
    have : (1 : ℝ) = 0 := by rw [← hcross_norm, h1, norm_zero]
    exact one_ne_zero this
  have hI00 : ParametricSurface.firstFundForm (radialConeParam α) p 0 0 = p 1 ^ 2 := by
    rw [ParametricSurface.firstFundForm_apply, paramTangent_radialConeParam_zero hα_diff,
      real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hα'_norm]; ring
  have hI01 : ParametricSurface.firstFundForm (radialConeParam α) p 0 1 = 0 := by
    rw [ParametricSurface.firstFundForm_apply, paramTangent_radialConeParam_zero hα_diff,
      paramTangent_radialConeParam_one hα_diff, real_inner_smul_left, real_inner_comm, horth,
      mul_zero]
  have hI11 : ParametricSurface.firstFundForm (radialConeParam α) p 1 1 = 1 := by
    rw [ParametricSurface.firstFundForm_apply, paramTangent_radialConeParam_one hα_diff,
      real_inner_self_eq_norm_sq, hα1, one_pow]
  have hα_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ α (q 0) :=
    proj0.continuous.continuousAt.eventually
      ((hα.eventually (by simp)).mono fun u hu ↦ hu.differentiableAt (by norm_num))
  have hα'_diff : DifferentiableAt ℝ (deriv α) (p 0) :=
    (hα.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hev0 : (fun q ↦ ParametricSurface.paramTangent (radialConeParam α) q 0) =ᶠ[𝓝 p]
      fun q ↦ q 1 • deriv α (q 0) :=
    hα_ev.mono fun q hq ↦ paramTangent_radialConeParam_zero hq
  have hev1 : (fun q ↦ ParametricSurface.paramTangent (radialConeParam α) q 1) =ᶠ[𝓝 p]
      fun q ↦ α (q 0) :=
    hα_ev.mono fun q hq ↦ paramTangent_radialConeParam_one hq
  have hD00 : ParametricSurface.paramSecondDeriv (radialConeParam α) p 0 0 =
      p 1 • deriv (deriv α) (p 0) := by
    have hd : HasFDerivAt (fun q : ℝ² ↦ q 1 • deriv α (q 0))
        (p 1 • proj0.smulRight (deriv (deriv α) (p 0)) + proj1.smulRight (deriv α (p 0))) p :=
      (proj1.hasFDerivAt : HasFDerivAt (fun q : ℝ² ↦ q 1) proj1 p).smul
        (hasFDerivAt_comp_proj0 hα'_diff.hasDerivAt)
    rw [ParametricSurface.paramSecondDeriv_def, hev0.fderiv_eq, hd.fderiv]; simp
  have hD11 : ParametricSurface.paramSecondDeriv (radialConeParam α) p 1 1 = 0 := by
    rw [ParametricSurface.paramSecondDeriv_def, hev1.fderiv_eq,
      (hasFDerivAt_comp_proj0 hα_diff.hasDerivAt).fderiv]; simp
  have hII00 : ParametricSurface.secondFundFormMat (radialConeParam α) p 0 0 =
      p 1 * inner ℝ (toLp 2 (ofLp (deriv α (p 0)) ⨯₃ ofLp (α (p 0)))) (deriv (deriv α) (p 0)) := by
    rw [ParametricSurface.secondFundFormMat_apply, hD00, hN, real_inner_smul_left, real_inner_comm]
  have hII11 : ParametricSurface.secondFundFormMat (radialConeParam α) p 1 1 = 0 := by
    rw [ParametricSurface.secondFundFormMat_apply, hD11, inner_zero_left]
  rw [meanCurvature_of_orthogonal_firstFundForm hnc hI00 hI01 hI11 hII00 hII11]
  have ht_ne : p 1 ≠ 0 := ht.ne'
  field_simp [ht_ne]; ring

/-- **Hyperbolic mean curvature of a radial cone.** For a `C²` unit-speed spherical curve `α`
with `α (p 0) 2 ≠ 0` and `p 1 > 0`, `hypMeanCurvature (radialConeParam α) p` is independent of
the radial parameter `p 1`:
`H^{ℍ³}(p) = (1 / 2) * α(p 0)_2 * ⟨α'(p 0) × α(p 0), α''(p 0)⟩ + (α'(p 0) × α(p 0))_2`. -/
theorem hypMeanCurvature_radialConeParam {α : ℝ → ℝ³} {p : ℝ²}
    (hα : ContDiffAt ℝ 2 α (p 0)) (hα_norm : ∀ᶠ u in 𝓝 (p 0), ‖α u‖ = 1)
    (hα'_norm : ‖deriv α (p 0)‖ = 1) (hz : α (p 0) 2 ≠ 0) (ht : 0 < p 1) :
    hypMeanCurvature (radialConeParam α) p =
      (1 / 2 : ℝ) * α (p 0) 2 *
          inner ℝ (toLp 2 (ofLp (deriv α (p 0)) ⨯₃ ofLp (α (p 0)))) (deriv (deriv α) (p 0)) +
        toLp 2 (ofLp (deriv α (p 0)) ⨯₃ ofLp (α (p 0))) 2 := by
  have hα_diff : DifferentiableAt ℝ α (p 0) := hα.differentiableAt (by norm_num)
  have hpt : radialConeParam α p 2 ≠ 0 := mul_ne_zero ht.ne' hz
  rw [hypMeanCurvature_eq_mul_meanCurvature_add_unitNormal hpt,
    meanCurvature_radialConeParam hα hα_norm hα'_norm ht,
    unitNormal_radialConeParam hα_diff hα_norm hα'_norm ht]
  change p 1 * α (p 0) 2 * _ + _ = _
  field_simp [ht.ne']

/-- Vertical normal pairing of a radial cone:
`⟨N^{ℍ³}, ∂_z⟩_{ℍ³} = (α'(p 0) × α(p 0))_2 / (p 1 * α(p 0)_2)`. -/
theorem hypInner_hypUnitNormal_verticalVec_radialConeParam {α : ℝ → ℝ³} {p : ℝ²}
    (hα_diff : DifferentiableAt ℝ α (p 0)) (hα_norm : ∀ᶠ u in 𝓝 (p 0), ‖α u‖ = 1)
    (hα'_norm : ‖deriv α (p 0)‖ = 1) (ht : 0 < p 1) :
    hypInner (radialConeParam α p 2) (hypUnitNormal (radialConeParam α) p) verticalVec =
      toLp 2 (ofLp (deriv α (p 0)) ⨯₃ ofLp (α (p 0))) 2 / (p 1 * α (p 0) 2) := by
  rw [hypInner_hypUnitNormal_verticalVec, unitNormal_radialConeParam hα_diff hα_norm hα'_norm ht]
  rfl

end RadialCone

/-! ### Ruled parabolic surfaces -/

section ParabolicRuled

/-- Parametrization `p ↦ (x (p 0), p 1, z (p 0))` of a parabolic ruled surface invariant under
horizontal translations along the `y`-axis. -/
def parabolicRuledParam (x z : ℝ → ℝ) (p : ℝ²) : ℝ³ := !₂[x (p 0), p 1, z (p 0)]

/-- Unfolding identity for `HyperbolicSurface.parabolicRuledParam`. -/
theorem parabolicRuledParam_def (x z : ℝ → ℝ) (p : ℝ²) :
    parabolicRuledParam x z p = !₂[x (p 0), p 1, z (p 0)] := rfl

@[simp] theorem parabolicRuledParam_apply_zero (x z : ℝ → ℝ) (p : ℝ²) :
    parabolicRuledParam x z p 0 = x (p 0) := rfl

@[simp] theorem parabolicRuledParam_apply_one (x z : ℝ → ℝ) (p : ℝ²) :
    parabolicRuledParam x z p 1 = p 1 := rfl

@[simp] theorem parabolicRuledParam_apply_two (x z : ℝ → ℝ) (p : ℝ²) :
    parabolicRuledParam x z p 2 = z (p 0) := rfl

private lemma paramTangent_parabolicRuledParam_zero {x z : ℝ → ℝ} {x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) :
    ParametricSurface.paramTangent (parabolicRuledParam x z) p 0 = !₂[x', 0, z'] := by
  have h₁ : HasFDerivAt (fun q : ℝ² ↦ q 1) proj1 p := proj1.hasFDerivAt
  rw [show parabolicRuledParam x z = fun q ↦ !₂[x (q 0), q 1, z (q 0)] from rfl,
    paramTangent_of_hasFDerivAt_fin3 (hasFDerivAt_comp_proj0 hx) h₁ (hasFDerivAt_comp_proj0 hz) 0]
  ext k; fin_cases k <;> simp

private lemma paramTangent_parabolicRuledParam_one {x z : ℝ → ℝ} {x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) :
    ParametricSurface.paramTangent (parabolicRuledParam x z) p 1 = !₂[0, 1, 0] := by
  have h₁ : HasFDerivAt (fun q : ℝ² ↦ q 1) proj1 p := proj1.hasFDerivAt
  rw [show parabolicRuledParam x z = fun q ↦ !₂[x (q 0), q 1, z (q 0)] from rfl,
    paramTangent_of_hasFDerivAt_fin3 (hasFDerivAt_comp_proj0 hx) h₁ (hasFDerivAt_comp_proj0 hz) 1]
  ext k; fin_cases k <;> simp

/-- Euclidean unit normal of a hyperbolic-arclength parabolic ruled surface (`x' = z cos θ`,
`z' = z sin θ`, `z > 0`): `N^e = (-sin θ, 0, cos θ)`. -/
theorem unitNormal_parabolicRuledParam {x z θ : ℝ → ℝ} {p : ℝ²}
    (hx : HasDerivAt x (z (p 0) * Real.cos (θ (p 0))) (p 0))
    (hz : HasDerivAt z (z (p 0) * Real.sin (θ (p 0))) (p 0))
    (hz_pos : 0 < z (p 0)) :
    ParametricSurface.unitNormal (parabolicRuledParam x z) p =
      !₂[-Real.sin (θ (p 0)), 0, Real.cos (θ (p 0))] := by
  have hnc : ParametricSurface.normalCross (parabolicRuledParam x z) p =
      z (p 0) • !₂[-Real.sin (θ (p 0)), 0, Real.cos (θ (p 0))] := by
    rw [ParametricSurface.normalCross_def, paramTangent_parabolicRuledParam_zero hx hz,
      paramTangent_parabolicRuledParam_one hx hz]
    ext k; fin_cases k <;> simp [cross_apply]
  have hunit : ‖(!₂[-Real.sin (θ (p 0)), 0, Real.cos (θ (p 0))] : ℝ³)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (-Real.sin (θ (p 0))) ^ 2 + 0 ^ 2 + Real.cos (θ (p 0)) ^ 2 = 1 ^ 2
    linear_combination Real.sin_sq_add_cos_sq (θ (p 0))
  rw [ParametricSurface.unitNormal_def, hnc, norm_smul, Real.norm_of_nonneg hz_pos.le, hunit,
    mul_one, smul_smul, inv_mul_cancel₀ hz_pos.ne', one_smul]

/-- Euclidean scalar mean curvature of a parabolic ruled surface with `x' = z cos θ`,
`z' = z sin θ` near `p 0`, `θ' = deriv θ (p 0)`, and `z (p 0) > 0`:
`H^e(p) = θ' / (2 z(p 0))`. -/
theorem meanCurvature_parabolicRuledParam {x z θ : ℝ → ℝ} {θ' : ℝ} {p : ℝ²}
    (hx : ∀ᶠ u in 𝓝 (p 0), HasDerivAt x (z u * Real.cos (θ u)) u)
    (hz : ∀ᶠ u in 𝓝 (p 0), HasDerivAt z (z u * Real.sin (θ u)) u)
    (hθ : HasDerivAt θ θ' (p 0)) (hz_pos : 0 < z (p 0)) :
    ParametricSurface.meanCurvature (parabolicRuledParam x z) p = θ' / (2 * z (p 0)) := by
  have hx0 := hx.self_of_nhds
  have hz0 := hz.self_of_nhds
  have hN := unitNormal_parabolicRuledParam hx0 hz0 hz_pos
  have hnc : ParametricSurface.normalCross (parabolicRuledParam x z) p ≠ 0 := by
    intro h0
    have h1 := ParametricSurface.unitNormal_of_normalCross_eq_zero h0
    rw [hN] at h1
    have c0 : -Real.sin (θ (p 0)) = 0 := congrArg (fun v : ℝ³ ↦ v 0) h1
    have c2 : Real.cos (θ (p 0)) = 0 := congrArg (fun v : ℝ³ ↦ v 2) h1
    have hsq : (-Real.sin (θ (p 0))) ^ 2 + Real.cos (θ (p 0)) ^ 2 = 0 := by rw [c0, c2]; ring
    linarith [Real.sin_sq_add_cos_sq (θ (p 0))]
  have hI00 : ParametricSurface.firstFundForm (parabolicRuledParam x z) p 0 0 = z (p 0) ^ 2 := by
    rw [ParametricSurface.firstFundForm_apply, paramTangent_parabolicRuledParam_zero hx0 hz0,
      inner_toLp3]
    linear_combination z (p 0) ^ 2 * Real.cos_sq_add_sin_sq (θ (p 0))
  have hI01 : ParametricSurface.firstFundForm (parabolicRuledParam x z) p 0 1 = 0 := by
    rw [ParametricSurface.firstFundForm_apply, paramTangent_parabolicRuledParam_zero hx0 hz0,
      paramTangent_parabolicRuledParam_one hx0 hz0, inner_toLp3]; ring
  have hI11 : ParametricSurface.firstFundForm (parabolicRuledParam x z) p 1 1 = 1 := by
    rw [ParametricSurface.firstFundForm_apply, paramTangent_parabolicRuledParam_one hx0 hz0,
      inner_toLp3]; ring
  have hev0 : (fun q ↦ ParametricSurface.paramTangent (parabolicRuledParam x z) q 0) =ᶠ[𝓝 p]
      fun q ↦ !₂[z (q 0) * Real.cos (θ (q 0)), 0, z (q 0) * Real.sin (θ (q 0))] :=
    ((proj0.continuous.continuousAt.eventually hx).and
      (proj0.continuous.continuousAt.eventually hz)).mono fun q ⟨hqx, hqz⟩ ↦
        paramTangent_parabolicRuledParam_zero hqx hqz
  have hev1 : (fun q ↦ ParametricSurface.paramTangent (parabolicRuledParam x z) q 1) =ᶠ[𝓝 p]
      Function.const ℝ² (!₂[0, 1, 0] : ℝ³) :=
    ((proj0.continuous.continuousAt.eventually hx).and
      (proj0.continuous.continuousAt.eventually hz)).mono fun q ⟨hqx, hqz⟩ ↦
        paramTangent_parabolicRuledParam_one hqx hqz
  have hdx' : HasDerivAt (fun u ↦ z u * Real.cos (θ u))
      (z (p 0) * Real.sin (θ (p 0)) * Real.cos (θ (p 0)) +
        z (p 0) * (-Real.sin (θ (p 0)) * θ')) (p 0) :=
    hz0.mul ((Real.hasDerivAt_cos (θ (p 0))).comp (p 0) hθ)
  have hdz' : HasDerivAt (fun u ↦ z u * Real.sin (θ u))
      (z (p 0) * Real.sin (θ (p 0)) * Real.sin (θ (p 0)) +
        z (p 0) * (Real.cos (θ (p 0)) * θ')) (p 0) :=
    hz0.mul ((Real.hasDerivAt_sin (θ (p 0))).comp (p 0) hθ)
  have hD00 : ParametricSurface.paramSecondDeriv (parabolicRuledParam x z) p 0 0 =
      !₂[z (p 0) * Real.sin (θ (p 0)) * Real.cos (θ (p 0)) +
          z (p 0) * (-Real.sin (θ (p 0)) * θ'), 0,
        z (p 0) * Real.sin (θ (p 0)) * Real.sin (θ (p 0)) +
          z (p 0) * (Real.cos (θ (p 0)) * θ')] := by
    rw [ParametricSurface.paramSecondDeriv_def,
      fderiv_of_eventuallyEq_toLp_fin3 hev0 (hasFDerivAt_comp_proj0 hdx') (hasFDerivAt_const 0 p)
        (hasFDerivAt_comp_proj0 hdz') 0]
    ext k; fin_cases k <;> simp
  have hD11 : ParametricSurface.paramSecondDeriv (parabolicRuledParam x z) p 1 1 = 0 := by
    rw [ParametricSurface.paramSecondDeriv_def, hev1.fderiv_eq, fderiv_const]; simp
  have hII00 : ParametricSurface.secondFundFormMat (parabolicRuledParam x z) p 0 0 =
      z (p 0) * θ' := by
    rw [ParametricSurface.secondFundFormMat_apply, hD00, hN, inner_toLp3]
    linear_combination (z (p 0) * θ') * Real.sin_sq_add_cos_sq (θ (p 0))
  have hII11 : ParametricSurface.secondFundFormMat (parabolicRuledParam x z) p 1 1 = 0 := by
    rw [ParametricSurface.secondFundFormMat_apply, hD11, inner_zero_left]
  rw [meanCurvature_of_orthogonal_firstFundForm hnc hI00 hI01 hI11 hII00 hII11]
  have hz_ne : z (p 0) ≠ 0 := hz_pos.ne'
  field_simp [hz_ne]; ring

/-- **Hyperbolic mean curvature of a parabolic ruled surface:**
`H^{ℍ³}(p) = θ' / 2 + cos(θ(p 0))`. -/
theorem hypMeanCurvature_parabolicRuledParam {x z θ : ℝ → ℝ} {θ' : ℝ} {p : ℝ²}
    (hx : ∀ᶠ u in 𝓝 (p 0), HasDerivAt x (z u * Real.cos (θ u)) u)
    (hz : ∀ᶠ u in 𝓝 (p 0), HasDerivAt z (z u * Real.sin (θ u)) u)
    (hθ : HasDerivAt θ θ' (p 0)) (hz_pos : 0 < z (p 0)) :
    hypMeanCurvature (parabolicRuledParam x z) p = θ' / 2 + Real.cos (θ (p 0)) := by
  rw [hypMeanCurvature_eq_mul_meanCurvature_add_unitNormal (by simpa using hz_pos.ne'),
    parabolicRuledParam_apply_two, meanCurvature_parabolicRuledParam hx hz hθ hz_pos,
    unitNormal_parabolicRuledParam hx.self_of_nhds hz.self_of_nhds hz_pos]
  change z (p 0) * (θ' / (2 * z (p 0))) + Real.cos (θ (p 0)) = _
  field_simp [hz_pos.ne']

/-- Vertical normal pairing of a parabolic ruled surface:
`⟨N^{ℍ³}, ∂_z⟩_{ℍ³} = cos(θ(p 0)) / z(p 0)`. -/
theorem hypInner_hypUnitNormal_verticalVec_parabolicRuledParam {x z θ : ℝ → ℝ} {p : ℝ²}
    (hx : HasDerivAt x (z (p 0) * Real.cos (θ (p 0))) (p 0))
    (hz : HasDerivAt z (z (p 0) * Real.sin (θ (p 0))) (p 0))
    (hz_pos : 0 < z (p 0)) :
    hypInner (z (p 0)) (hypUnitNormal (parabolicRuledParam x z) p) verticalVec =
      Real.cos (θ (p 0)) / z (p 0) := by
  have h := hypInner_hypUnitNormal_verticalVec (parabolicRuledParam x z) p
  rw [parabolicRuledParam_apply_two, unitNormal_parabolicRuledParam hx hz hz_pos] at h
  exact h

end ParabolicRuled

/-! ### Spherical rotational surfaces and radial rotational graphs -/

section SphericalRotational

/-- Parametrization `p ↦ (x (p 0) cos (p 1), x (p 0) sin (p 1), z (p 0))` of a rotational
surface about the vertical `z`-axis in `ℍ³`. -/
def sphericalRotParam (x z : ℝ → ℝ) (p : ℝ²) : ℝ³ :=
  !₂[x (p 0) * Real.cos (p 1), x (p 0) * Real.sin (p 1), z (p 0)]

/-- Unfolding identity for `HyperbolicSurface.sphericalRotParam`. -/
theorem sphericalRotParam_def (x z : ℝ → ℝ) (p : ℝ²) :
    sphericalRotParam x z p = !₂[x (p 0) * Real.cos (p 1), x (p 0) * Real.sin (p 1), z (p 0)] := rfl

@[simp] theorem sphericalRotParam_apply_zero (x z : ℝ → ℝ) (p : ℝ²) :
    sphericalRotParam x z p 0 = x (p 0) * Real.cos (p 1) := rfl

@[simp] theorem sphericalRotParam_apply_one (x z : ℝ → ℝ) (p : ℝ²) :
    sphericalRotParam x z p 1 = x (p 0) * Real.sin (p 1) := rfl

@[simp] theorem sphericalRotParam_apply_two (x z : ℝ → ℝ) (p : ℝ²) :
    sphericalRotParam x z p 2 = z (p 0) := rfl

private lemma hasFDerivAt_mul_cos {f : ℝ → ℝ} {f' : ℝ} {p : ℝ²}
    (hf : HasDerivAt f f' (p 0)) :
    HasFDerivAt (fun q : ℝ² ↦ f (q 0) * Real.cos (q 1))
      (f (p 0) • proj1.smulRight (-Real.sin (p 1)) +
        Real.cos (p 1) • proj0.smulRight f') p :=
  (hasFDerivAt_comp_proj0 hf).mul (hasFDerivAt_comp_proj1 (Real.hasDerivAt_cos (p 1)))

private lemma hasFDerivAt_mul_sin {f : ℝ → ℝ} {f' : ℝ} {p : ℝ²}
    (hf : HasDerivAt f f' (p 0)) :
    HasFDerivAt (fun q : ℝ² ↦ f (q 0) * Real.sin (q 1))
      (f (p 0) • proj1.smulRight (Real.cos (p 1)) +
        Real.sin (p 1) • proj0.smulRight f') p :=
  (hasFDerivAt_comp_proj0 hf).mul (hasFDerivAt_comp_proj1 (Real.hasDerivAt_sin (p 1)))

private lemma paramTangent_sphericalRotParam_zero {x z : ℝ → ℝ} {x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) :
    ParametricSurface.paramTangent (sphericalRotParam x z) p 0 =
      !₂[x' * Real.cos (p 1), x' * Real.sin (p 1), z'] := by
  rw [show sphericalRotParam x z = fun q ↦ !₂[x (q 0) * Real.cos (q 1), x (q 0) * Real.sin (q 1),
      z (q 0)] from rfl,
    paramTangent_of_hasFDerivAt_fin3 (hasFDerivAt_mul_cos hx) (hasFDerivAt_mul_sin hx)
      (hasFDerivAt_comp_proj0 hz) 0]
  ext k; fin_cases k <;> simp [mul_comm]

private lemma paramTangent_sphericalRotParam_one {x z : ℝ → ℝ} {x' z' : ℝ} {p : ℝ²}
    (hx : HasDerivAt x x' (p 0)) (hz : HasDerivAt z z' (p 0)) :
    ParametricSurface.paramTangent (sphericalRotParam x z) p 1 =
      !₂[-x (p 0) * Real.sin (p 1), x (p 0) * Real.cos (p 1), 0] := by
  rw [show sphericalRotParam x z = fun q ↦ !₂[x (q 0) * Real.cos (q 1), x (q 0) * Real.sin (q 1),
      z (q 0)] from rfl,
    paramTangent_of_hasFDerivAt_fin3 (hasFDerivAt_mul_cos hx) (hasFDerivAt_mul_sin hx)
      (hasFDerivAt_comp_proj0 hz) 1]
  ext k; fin_cases k <;> simp

/-- Euclidean unit normal of an arclength-parametrized rotational surface (`x' = cos θ`,
`z' = sin θ`, `x > 0`): `N^e = (-sin θ cos t, -sin θ sin t, cos θ)`. -/
theorem unitNormal_sphericalRotParam {x z θ : ℝ → ℝ} {p : ℝ²}
    (hx : HasDerivAt x (Real.cos (θ (p 0))) (p 0))
    (hz : HasDerivAt z (Real.sin (θ (p 0))) (p 0))
    (hx_pos : 0 < x (p 0)) :
    ParametricSurface.unitNormal (sphericalRotParam x z) p =
      !₂[-Real.sin (θ (p 0)) * Real.cos (p 1), -Real.sin (θ (p 0)) * Real.sin (p 1),
        Real.cos (θ (p 0))] := by
  have hnc : ParametricSurface.normalCross (sphericalRotParam x z) p =
      x (p 0) • !₂[-Real.sin (θ (p 0)) * Real.cos (p 1), -Real.sin (θ (p 0)) * Real.sin (p 1),
        Real.cos (θ (p 0))] := by
    rw [ParametricSurface.normalCross_def, paramTangent_sphericalRotParam_zero hx hz,
      paramTangent_sphericalRotParam_one hx hz]
    ext k; fin_cases k
    · simp [cross_apply]; ring
    · simp [cross_apply]; ring
    · simp [cross_apply]
      linear_combination (x (p 0) * Real.cos (θ (p 0))) * Real.cos_sq_add_sin_sq (p 1)
  have hunit : ‖(!₂[-Real.sin (θ (p 0)) * Real.cos (p 1), -Real.sin (θ (p 0)) * Real.sin (p 1),
      Real.cos (θ (p 0))] : ℝ³)‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three]
    change (-Real.sin (θ (p 0)) * Real.cos (p 1)) ^ 2 +
        (-Real.sin (θ (p 0)) * Real.sin (p 1)) ^ 2 + Real.cos (θ (p 0)) ^ 2 = 1 ^ 2
    linear_combination Real.sin (θ (p 0)) ^ 2 * Real.cos_sq_add_sin_sq (p 1) +
      Real.sin_sq_add_cos_sq (θ (p 0))
  rw [ParametricSurface.unitNormal_def, hnc, norm_smul, Real.norm_of_nonneg hx_pos.le, hunit,
    mul_one, smul_smul, inv_mul_cancel₀ hx_pos.ne', one_smul]

/-- Euclidean scalar mean curvature of an arclength-parametrized rotational surface
(`x' = cos θ`, `z' = sin θ` near `p 0`, `θ' = deriv θ (p 0)`, `x (p 0) > 0`):
`H^e(p) = (1 / 2) * (θ' + sin(θ(p 0)) / x(p 0))`. -/
theorem meanCurvature_sphericalRotParam {x z θ : ℝ → ℝ} {θ' : ℝ} {p : ℝ²}
    (hx : ∀ᶠ u in 𝓝 (p 0), HasDerivAt x (Real.cos (θ u)) u)
    (hz : ∀ᶠ u in 𝓝 (p 0), HasDerivAt z (Real.sin (θ u)) u)
    (hθ : HasDerivAt θ θ' (p 0)) (hx_pos : 0 < x (p 0)) :
    ParametricSurface.meanCurvature (sphericalRotParam x z) p =
      (1 / 2 : ℝ) * (θ' + Real.sin (θ (p 0)) / x (p 0)) := by
  have hx0 := hx.self_of_nhds
  have hz0 := hz.self_of_nhds
  have hN := unitNormal_sphericalRotParam hx0 hz0 hx_pos
  have hnc : ParametricSurface.normalCross (sphericalRotParam x z) p ≠ 0 := by
    intro h0
    have h1 := ParametricSurface.unitNormal_of_normalCross_eq_zero h0
    rw [hN] at h1
    have c0 : -Real.sin (θ (p 0)) * Real.cos (p 1) = 0 := congrArg (fun v : ℝ³ ↦ v 0) h1
    have c1 : -Real.sin (θ (p 0)) * Real.sin (p 1) = 0 := congrArg (fun v : ℝ³ ↦ v 1) h1
    have c2 : Real.cos (θ (p 0)) = 0 := congrArg (fun v : ℝ³ ↦ v 2) h1
    have hsq : (-Real.sin (θ (p 0)) * Real.cos (p 1)) ^ 2 +
        (-Real.sin (θ (p 0)) * Real.sin (p 1)) ^ 2 + Real.cos (θ (p 0)) ^ 2 = 0 := by
      rw [c0, c1, c2]; ring
    have h1' : (-Real.sin (θ (p 0)) * Real.cos (p 1)) ^ 2 +
        (-Real.sin (θ (p 0)) * Real.sin (p 1)) ^ 2 + Real.cos (θ (p 0)) ^ 2 = 1 := by
      linear_combination Real.sin (θ (p 0)) ^ 2 * Real.cos_sq_add_sin_sq (p 1) +
        Real.sin_sq_add_cos_sq (θ (p 0))
    linarith
  have hI00 : ParametricSurface.firstFundForm (sphericalRotParam x z) p 0 0 = 1 := by
    rw [ParametricSurface.firstFundForm_apply, paramTangent_sphericalRotParam_zero hx0 hz0,
      inner_toLp3]
    linear_combination Real.cos (θ (p 0)) ^ 2 * Real.cos_sq_add_sin_sq (p 1) +
      Real.cos_sq_add_sin_sq (θ (p 0))
  have hI01 : ParametricSurface.firstFundForm (sphericalRotParam x z) p 0 1 = 0 := by
    rw [ParametricSurface.firstFundForm_apply, paramTangent_sphericalRotParam_zero hx0 hz0,
      paramTangent_sphericalRotParam_one hx0 hz0, inner_toLp3]; ring
  have hI11 : ParametricSurface.firstFundForm (sphericalRotParam x z) p 1 1 = x (p 0) ^ 2 := by
    rw [ParametricSurface.firstFundForm_apply, paramTangent_sphericalRotParam_one hx0 hz0,
      inner_toLp3]
    linear_combination x (p 0) ^ 2 * Real.sin_sq_add_cos_sq (p 1)
  have hev0 : (fun q ↦ ParametricSurface.paramTangent (sphericalRotParam x z) q 0) =ᶠ[𝓝 p]
      fun q ↦ !₂[(Real.cos ∘ θ) (q 0) * Real.cos (q 1), (Real.cos ∘ θ) (q 0) * Real.sin (q 1),
        (Real.sin ∘ θ) (q 0)] :=
    ((proj0.continuous.continuousAt.eventually hx).and
      (proj0.continuous.continuousAt.eventually hz)).mono fun q ⟨hqx, hqz⟩ ↦
        paramTangent_sphericalRotParam_zero hqx hqz
  have hev1 : (fun q ↦ ParametricSurface.paramTangent (sphericalRotParam x z) q 1) =ᶠ[𝓝 p]
      fun q ↦ !₂[(-x) (q 0) * Real.sin (q 1), x (q 0) * Real.cos (q 1), 0] :=
    ((proj0.continuous.continuousAt.eventually hx).and
      (proj0.continuous.continuousAt.eventually hz)).mono fun q ⟨hqx, hqz⟩ ↦ by
        simpa [Pi.neg_apply] using paramTangent_sphericalRotParam_one hqx hqz
  have hD00 : ParametricSurface.paramSecondDeriv (sphericalRotParam x z) p 0 0 =
      !₂[-Real.sin (θ (p 0)) * θ' * Real.cos (p 1), -Real.sin (θ (p 0)) * θ' * Real.sin (p 1),
        Real.cos (θ (p 0)) * θ'] := by
    have hcθ : HasDerivAt (Real.cos ∘ θ) (-Real.sin (θ (p 0)) * θ') (p 0) :=
      (Real.hasDerivAt_cos (θ (p 0))).comp (p 0) hθ
    have hsθ : HasDerivAt (Real.sin ∘ θ) (Real.cos (θ (p 0)) * θ') (p 0) :=
      (Real.hasDerivAt_sin (θ (p 0))).comp (p 0) hθ
    rw [ParametricSurface.paramSecondDeriv_def,
      fderiv_of_eventuallyEq_toLp_fin3 hev0 (hasFDerivAt_mul_cos hcθ) (hasFDerivAt_mul_sin hcθ)
        (hasFDerivAt_comp_proj0 hsθ) 0]
    ext k; fin_cases k <;> simp [mul_comm, mul_left_comm]
  have hD11 : ParametricSurface.paramSecondDeriv (sphericalRotParam x z) p 1 1 =
      !₂[-x (p 0) * Real.cos (p 1), -x (p 0) * Real.sin (p 1), 0] := by
    have hnx : HasDerivAt (-x) (-Real.cos (θ (p 0))) (p 0) := hx0.neg
    rw [ParametricSurface.paramSecondDeriv_def,
      fderiv_of_eventuallyEq_toLp_fin3 hev1 (hasFDerivAt_mul_sin hnx) (hasFDerivAt_mul_cos hx0)
        (hasFDerivAt_const 0 p) 1]
    ext k; fin_cases k <;> simp
  have hII00 : ParametricSurface.secondFundFormMat (sphericalRotParam x z) p 0 0 = θ' := by
    rw [ParametricSurface.secondFundFormMat_apply, hD00, hN, inner_toLp3]
    linear_combination (θ' * Real.sin (θ (p 0)) ^ 2) * Real.cos_sq_add_sin_sq (p 1) +
      θ' * Real.sin_sq_add_cos_sq (θ (p 0))
  have hII11 : ParametricSurface.secondFundFormMat (sphericalRotParam x z) p 1 1 =
      x (p 0) * Real.sin (θ (p 0)) := by
    rw [ParametricSurface.secondFundFormMat_apply, hD11, hN, inner_toLp3]
    linear_combination (x (p 0) * Real.sin (θ (p 0))) * Real.cos_sq_add_sin_sq (p 1)
  rw [meanCurvature_of_orthogonal_firstFundForm hnc hI00 hI01 hI11 hII00 hII11]
  field_simp [hx_pos.ne']

/-- **Hyperbolic mean curvature of a spherical rotational surface:**
`H^{ℍ³}(p) = (z(p 0) / 2) * (θ' + sin(θ(p 0)) / x(p 0)) + cos(θ(p 0))`. -/
theorem hypMeanCurvature_sphericalRotParam {x z θ : ℝ → ℝ} {θ' : ℝ} {p : ℝ²}
    (hx : ∀ᶠ u in 𝓝 (p 0), HasDerivAt x (Real.cos (θ u)) u)
    (hz : ∀ᶠ u in 𝓝 (p 0), HasDerivAt z (Real.sin (θ u)) u)
    (hθ : HasDerivAt θ θ' (p 0)) (hx_pos : 0 < x (p 0)) (hz_pos : 0 < z (p 0)) :
    hypMeanCurvature (sphericalRotParam x z) p =
      (z (p 0) / 2) * (θ' + Real.sin (θ (p 0)) / x (p 0)) + Real.cos (θ (p 0)) := by
  rw [hypMeanCurvature_eq_mul_meanCurvature_add_unitNormal (by simpa using hz_pos.ne'),
    sphericalRotParam_apply_two, meanCurvature_sphericalRotParam hx hz hθ hx_pos,
    unitNormal_sphericalRotParam hx.self_of_nhds hz.self_of_nhds hx_pos]
  change z (p 0) * ((1 / 2 : ℝ) * (θ' + Real.sin (θ (p 0)) / x (p 0))) + Real.cos (θ (p 0)) = _
  ring

/-- Vertical normal pairing of a spherical rotational surface:
`⟨N^{ℍ³}, ∂_z⟩_{ℍ³} = cos(θ(p 0)) / z(p 0)`. -/
theorem hypInner_hypUnitNormal_verticalVec_sphericalRotParam {x z θ : ℝ → ℝ} {p : ℝ²}
    (hx : HasDerivAt x (Real.cos (θ (p 0))) (p 0))
    (hz : HasDerivAt z (Real.sin (θ (p 0))) (p 0))
    (hx_pos : 0 < x (p 0)) :
    hypInner (z (p 0)) (hypUnitNormal (sphericalRotParam x z) p) verticalVec =
      Real.cos (θ (p 0)) / z (p 0) := by
  have h := hypInner_hypUnitNormal_verticalVec (sphericalRotParam x z) p
  rw [sphericalRotParam_apply_two, unitNormal_sphericalRotParam hx hz hx_pos] at h
  exact h

/-- Parametrization `p ↦ (p 0 cos (p 1), p 0 sin (p 1), z (p 0))` of a rotationally symmetric
radial graph over the horizontal plane in `ℍ³`. -/
def sphericalRotGraphParam (z : ℝ → ℝ) (p : ℝ²) : ℝ³ :=
  !₂[p 0 * Real.cos (p 1), p 0 * Real.sin (p 1), z (p 0)]

/-- Unfolding identity for `HyperbolicSurface.sphericalRotGraphParam`. -/
theorem sphericalRotGraphParam_def (z : ℝ → ℝ) (p : ℝ²) :
    sphericalRotGraphParam z p = !₂[p 0 * Real.cos (p 1), p 0 * Real.sin (p 1), z (p 0)] := rfl

@[simp] theorem sphericalRotGraphParam_apply_zero (z : ℝ → ℝ) (p : ℝ²) :
    sphericalRotGraphParam z p 0 = p 0 * Real.cos (p 1) := rfl

@[simp] theorem sphericalRotGraphParam_apply_one (z : ℝ → ℝ) (p : ℝ²) :
    sphericalRotGraphParam z p 1 = p 0 * Real.sin (p 1) := rfl

@[simp] theorem sphericalRotGraphParam_apply_two (z : ℝ → ℝ) (p : ℝ²) :
    sphericalRotGraphParam z p 2 = z (p 0) := rfl

/-- `sphericalRotGraphParam z` is the specialization `sphericalRotParam id z`. -/
theorem sphericalRotGraphParam_eq_sphericalRotParam (z : ℝ → ℝ) :
    sphericalRotGraphParam z = sphericalRotParam id z := rfl

/-- Euclidean unit normal of a radial rotational graph at `r = p 0 > 0`:
`N^e = W⁻¹ • (-z'(r) cos t, -z'(r) sin t, 1)` where `W = √(1 + z'(r)²)`. -/
theorem unitNormal_sphericalRotGraphParam {z : ℝ → ℝ} {p : ℝ²}
    (hz : DifferentiableAt ℝ z (p 0)) (hr : 0 < p 0) :
    let W := √(1 + deriv z (p 0) ^ 2)
    ParametricSurface.unitNormal (sphericalRotGraphParam z) p =
      !₂[-deriv z (p 0) * Real.cos (p 1) / W, -deriv z (p 0) * Real.sin (p 1) / W, 1 / W] := by
  intro W
  have hW_pos : 0 < W := Real.sqrt_pos.mpr (by positivity)
  have hnc : ParametricSurface.normalCross (sphericalRotGraphParam z) p =
      p 0 • !₂[-deriv z (p 0) * Real.cos (p 1), -deriv z (p 0) * Real.sin (p 1), 1] := by
    rw [sphericalRotGraphParam_eq_sphericalRotParam, ParametricSurface.normalCross_def,
      paramTangent_sphericalRotParam_zero (hasDerivAt_id (p 0)) hz.hasDerivAt,
      paramTangent_sphericalRotParam_one (hasDerivAt_id (p 0)) hz.hasDerivAt]
    ext k; fin_cases k
    · simp [cross_apply]; ring
    · simp [cross_apply]; ring
    · simp [cross_apply]; linear_combination p 0 * Real.cos_sq_add_sin_sq (p 1)
  have hv_norm : ‖(!₂[-deriv z (p 0) * Real.cos (p 1), -deriv z (p 0) * Real.sin (p 1), 1] : ℝ³)‖ =
      W := by
    refine (sq_eq_sq₀ (norm_nonneg _) hW_pos.le).mp ?_
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Real.sq_sqrt (by positivity)]
    change (-deriv z (p 0) * Real.cos (p 1)) ^ 2 + (-deriv z (p 0) * Real.sin (p 1)) ^ 2 + 1 ^ 2 =
      1 + deriv z (p 0) ^ 2
    linear_combination deriv z (p 0) ^ 2 * Real.cos_sq_add_sin_sq (p 1)
  have hscalar : (p 0 * W)⁻¹ * p 0 = W⁻¹ := by field_simp [hr.ne']
  rw [ParametricSurface.unitNormal_def, hnc, norm_smul, Real.norm_of_nonneg hr.le, hv_norm,
    smul_smul, hscalar]
  ext k; fin_cases k <;> simp [div_eq_inv_mul]

/-- Euclidean scalar mean curvature of a `C²` radial rotational graph at `r = p 0 > 0`:
`H^e(p) = (1 / 2) * (z''(r) / W³ + z'(r) / (r W))` where `W = √(1 + z'(r)²)`. -/
theorem meanCurvature_sphericalRotGraphParam {z : ℝ → ℝ} {p : ℝ²}
    (hz : ContDiffAt ℝ 2 z (p 0)) (hr : 0 < p 0) :
    let W := √(1 + deriv z (p 0) ^ 2)
    ParametricSurface.meanCurvature (sphericalRotGraphParam z) p =
      (1 / 2 : ℝ) * (deriv (deriv z) (p 0) / W ^ 3 + deriv z (p 0) / (p 0 * W)) := by
  intro W
  have hW_pos : 0 < W := Real.sqrt_pos.mpr (by positivity)
  have hW_sq : W ^ 2 = 1 + deriv z (p 0) ^ 2 := Real.sq_sqrt (by positivity)
  have hz0 : DifferentiableAt ℝ z (p 0) := hz.differentiableAt (by norm_num)
  have hz'0 : DifferentiableAt ℝ (deriv z) (p 0) :=
    (hz.derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hN := unitNormal_sphericalRotGraphParam hz0 hr
  dsimp only at hN
  have hnc : ParametricSurface.normalCross (sphericalRotGraphParam z) p ≠ 0 := by
    intro h0
    have h1 := ParametricSurface.unitNormal_of_normalCross_eq_zero h0
    rw [hN] at h1
    exact (one_div_ne_zero hW_pos.ne') (congrArg (fun v : ℝ³ ↦ v 2) h1)
  have hI00 : ParametricSurface.firstFundForm (sphericalRotGraphParam z) p 0 0 = W ^ 2 := by
    rw [sphericalRotGraphParam_eq_sphericalRotParam, ParametricSurface.firstFundForm_apply,
      paramTangent_sphericalRotParam_zero (hasDerivAt_id (p 0)) hz0.hasDerivAt, inner_toLp3, hW_sq]
    linear_combination Real.cos_sq_add_sin_sq (p 1)
  have hI01 : ParametricSurface.firstFundForm (sphericalRotGraphParam z) p 0 1 = 0 := by
    rw [sphericalRotGraphParam_eq_sphericalRotParam, ParametricSurface.firstFundForm_apply,
      paramTangent_sphericalRotParam_zero (hasDerivAt_id (p 0)) hz0.hasDerivAt,
      paramTangent_sphericalRotParam_one (hasDerivAt_id (p 0)) hz0.hasDerivAt, inner_toLp3]
    simp; ring
  have hI11 : ParametricSurface.firstFundForm (sphericalRotGraphParam z) p 1 1 = p 0 ^ 2 := by
    rw [sphericalRotGraphParam_eq_sphericalRotParam, ParametricSurface.firstFundForm_apply,
      paramTangent_sphericalRotParam_one (hasDerivAt_id (p 0)) hz0.hasDerivAt, inner_toLp3]
    simp; linear_combination p 0 ^ 2 * Real.sin_sq_add_cos_sq (p 1)
  have hz_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ z (q 0) :=
    proj0.continuous.continuousAt.eventually
      ((hz.eventually (by simp)).mono fun _ hu ↦ hu.differentiableAt (by norm_num))
  have hev0 : (fun q ↦ ParametricSurface.paramTangent (sphericalRotGraphParam z) q 0) =ᶠ[𝓝 p]
      fun q ↦ !₂[Real.cos (q 1), Real.sin (q 1), deriv z (q 0)] := hz_ev.mono fun q hq ↦ by
    change ParametricSurface.paramTangent (sphericalRotParam id z) q 0 = _
    rw [paramTangent_sphericalRotParam_zero (hasDerivAt_id (q 0)) hq.hasDerivAt]; simp
  have hev1 : (fun q ↦ ParametricSurface.paramTangent (sphericalRotGraphParam z) q 1) =ᶠ[𝓝 p]
      fun q ↦ !₂[(-id) (q 0) * Real.sin (q 1), id (q 0) * Real.cos (q 1), 0] :=
    hz_ev.mono fun q hq ↦ by
      change ParametricSurface.paramTangent (sphericalRotParam id z) q 1 = _
      simpa [Pi.neg_apply] using
        paramTangent_sphericalRotParam_one (hasDerivAt_id (q 0)) hq.hasDerivAt
  have hD00 : ParametricSurface.paramSecondDeriv (sphericalRotGraphParam z) p 0 0 =
      !₂[0, 0, deriv (deriv z) (p 0)] := by
    rw [ParametricSurface.paramSecondDeriv_def, fderiv_of_eventuallyEq_toLp_fin3 hev0
      (hasFDerivAt_comp_proj1 (Real.hasDerivAt_cos (p 1)))
      (hasFDerivAt_comp_proj1 (Real.hasDerivAt_sin (p 1)))
      (hasFDerivAt_comp_proj0 hz'0.hasDerivAt) 0]
    ext k; fin_cases k <;> simp
  have hD11 : ParametricSurface.paramSecondDeriv (sphericalRotGraphParam z) p 1 1 =
      !₂[-p 0 * Real.cos (p 1), -p 0 * Real.sin (p 1), 0] := by
    rw [ParametricSurface.paramSecondDeriv_def, fderiv_of_eventuallyEq_toLp_fin3 hev1
      (hasFDerivAt_mul_sin (hasDerivAt_id (p 0)).neg)
      (hasFDerivAt_mul_cos (hasDerivAt_id (p 0))) (hasFDerivAt_const 0 p) 1]
    ext k; fin_cases k <;> simp
  have hII00 : ParametricSurface.secondFundFormMat (sphericalRotGraphParam z) p 0 0 =
      deriv (deriv z) (p 0) / W := by
    rw [ParametricSurface.secondFundFormMat_apply, hD00, hN, inner_toLp3]
    change _ = deriv (deriv z) (p 0) / √(1 + deriv z (p 0) ^ 2); ring
  have hII11 : ParametricSurface.secondFundFormMat (sphericalRotGraphParam z) p 1 1 =
      p 0 * deriv z (p 0) / W := by
    rw [ParametricSurface.secondFundFormMat_apply, hD11, hN, inner_toLp3]
    change _ = p 0 * deriv z (p 0) / √(1 + deriv z (p 0) ^ 2)
    linear_combination
      (p 0 * deriv z (p 0) / √(1 + deriv z (p 0) ^ 2)) * Real.cos_sq_add_sin_sq (p 1)
  rw [meanCurvature_of_orthogonal_firstFundForm hnc hI00 hI01 hI11 hII00 hII11]
  field_simp [hr.ne', hW_pos.ne']

/-- **Hyperbolic mean curvature of a `C²` radial rotational graph:** for `r = p 0 > 0` and
`z r > 0`, with `W = √(1 + z'(r)²)`,
`H^{ℍ³}(p) = (z(r) / 2) * (z''(r) / W³ + z'(r) / (r W)) + 1 / W`. -/
theorem hypMeanCurvature_sphericalRotGraphParam {z : ℝ → ℝ} {p : ℝ²}
    (hz : ContDiffAt ℝ 2 z (p 0)) (hr : 0 < p 0) (hz_pos : 0 < z (p 0)) :
    let W := √(1 + deriv z (p 0) ^ 2)
    hypMeanCurvature (sphericalRotGraphParam z) p =
      (z (p 0) / 2) * (deriv (deriv z) (p 0) / W ^ 3 + deriv z (p 0) / (p 0 * W)) + 1 / W := by
  intro W
  rw [hypMeanCurvature_eq_mul_meanCurvature_add_unitNormal (by simpa using hz_pos.ne'),
    sphericalRotGraphParam_apply_two, meanCurvature_sphericalRotGraphParam hz hr,
    unitNormal_sphericalRotGraphParam (hz.differentiableAt (by norm_num)) hr]
  change z (p 0) *
    ((1 / 2 : ℝ) * (deriv (deriv z) (p 0) / W ^ 3 + deriv z (p 0) / (p 0 * W))) + 1 / W = _
  ring

/-- Vertical normal pairing of a radial rotational graph at `r = p 0 > 0`:
`⟨N^{ℍ³}, ∂_z⟩_{ℍ³} = 1 / (z(r) √(1 + z'(r)²))`. -/
theorem hypInner_hypUnitNormal_verticalVec_sphericalRotGraphParam {z : ℝ → ℝ} {p : ℝ²}
    (hz : DifferentiableAt ℝ z (p 0)) (hr : 0 < p 0) :
    hypInner (z (p 0)) (hypUnitNormal (sphericalRotGraphParam z) p) verticalVec =
      1 / (z (p 0) * √(1 + deriv z (p 0) ^ 2)) := by
  have h := hypInner_hypUnitNormal_verticalVec (sphericalRotGraphParam z) p
  rw [sphericalRotGraphParam_apply_two, unitNormal_sphericalRotGraphParam hz hr] at h
  refine h.trans ?_
  change (1 / √(1 + deriv z (p 0) ^ 2)) / z (p 0) = _; rw [div_div, mul_comm]

end SphericalRotational

end HyperbolicSurface

namespace TauCeti.UpperHalfSpace

open HyperbolicSurface

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- **Bridge to `TauCeti.UpperHalfSpace` Riemannian metric.** Under `euclid3Equiv`, the
Riemannian inner product on `TangentSpace 𝓘(ℝ, WithLp 2 (ℝ² × ℝ)) p` agrees with
`hypInner (height p)`. -/
theorem hypInner_eq_upperHalfSpace_inner (p : UpperHalfSpace ℝ²)
    (u v : TangentSpace 𝓘(ℝ, WithLp 2 (ℝ² × ℝ)) p) :
    inner ℝ u v =
      hypInner (height p)
        (euclid3Equiv (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ² × ℝ)) p u))
        (euclid3Equiv (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ² × ℝ)) p v)) := by
  rw [TauCeti.UpperHalfSpace.inner_def, hypInner_def, euclid3Equiv.inner_map_map]

/-- **Bridge to `TauCeti.UpperHalfSpace.leviCivitaConnection_const_apply`.** Under `euclid3Equiv`,
the Levi-Civita covariant derivative of a constant coordinate vector field `constantField v` in
direction `u` equals `hypCovDeriv (height x) (euclid3Equiv u) (euclid3Equiv v) 0`. -/
theorem euclid3Equiv_leviCivitaConnection_const_apply (x : UpperHalfSpace ℝ²)
    (u v : WithLp 2 (ℝ² × ℝ)) :
    euclid3Equiv (tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ² × ℝ)) x
      (CovariantDerivative.leviCivitaConnection 𝓘(ℝ, WithLp 2 (ℝ² × ℝ)) (UpperHalfSpace ℝ²)
        (constantField v) x
        ((tangentSpaceCastModel 𝓘(ℝ, WithLp 2 (ℝ² × ℝ)) x).symm u))) =
      hypCovDeriv (height x) (euclid3Equiv u) (euclid3Equiv v) 0 := by
  rw [leviCivitaConnection_const_apply, hypCovDeriv_def, zero_add, map_smul, map_sub, map_sub,
    map_smul, map_smul, map_smul, euclid3Equiv_toLp_zero_one, euclid3Equiv.inner_map_map,
    euclid3Equiv_apply_two, euclid3Equiv_apply_two]

end TauCeti.UpperHalfSpace
