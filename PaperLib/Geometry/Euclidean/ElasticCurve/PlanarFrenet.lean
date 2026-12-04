module

public import PaperLib.Geometry.DifferentialGeometry.FrenetSerret
public import PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Oriented Planar Frames and Signed Frenet Calculus

Building on the general inner-product-space Frenet apparatus in
`PaperLib.Geometry.DifferentialGeometry.FrenetSerret` and the complex angular velocity
`TauCeti.angleDeriv` in `PaperLib.Geometry.MeanCurvatureBernstein.HopfUmlaufsatz`, this
module develops the oriented Frenet calculus for planar curves
$\gamma : \mathbb{R} \to \mathbb{R}^2$ on the canonical Euclidean carrier
`EuclideanSpace ℝ (Fin 2)`:

1. **Quarter-turn rotation and planar signed area determinant**: we construct the counterclockwise
   quarter-turn `PaperLib.InnerProductGeometry.planarRot90` on `EuclideanSpace ℝ (Fin 2)` and the
   signed area form `PaperLib.InnerProductGeometry.planarDet2`, establishing involution,
   orthogonality, orthonormal basis expansion, Lagrange's identity, linear-map determinant
   equivariance, differentiation, and compatibility with `Complex.orthonormalBasisOneI`.
2. **Oriented normal, signed curvature, and planar Frenet equations**: we define the oriented unit
   normal `PaperLib.InnerProductGeometry.planarNormal` and signed curvature
   `PaperLib.InnerProductGeometry.signedCurvature`, prove $|\kappa_\gamma^{\mathrm{sgn}}| =
   \kappa_\gamma$ and the arbitrary-speed planar Frenet equations (valid across inflection points),
   decompose the acceleration $\gamma''(t)$ into tangential and normal components, and identify
   $\kappa_\gamma^{\mathrm{sgn}}(t) \|\gamma'(t)\|$ with `TauCeti.angleDeriv`.
3. **Symmetries, straight-line rigidity, and circular benchmarks**: we establish translation
   invariance, `O(2)` linear-isometry equivariance via `LinearMap.det`, orientation-preserving
   reparametrization invariance, the unit-speed vanishing-curvature characterization of lines, and
   exact positive/negative signed curvatures $\pm R^{-1}$ on counterclockwise and clockwise circles.

## Main definitions

- `PaperLib.InnerProductGeometry.planarRot90`, `PaperLib.InnerProductGeometry.planarDet2`:
  counterclockwise quarter-turn isometry and signed area form on `EuclideanSpace ℝ (Fin 2)`.
- `PaperLib.InnerProductGeometry.planarNormal`, `PaperLib.InnerProductGeometry.signedCurvature`:
  oriented unit normal and signed curvature of a planar curve.

## Main results

- `PaperLib.InnerProductGeometry.abs_signedCurvature_eq_frenetCurvature`,
  `PaperLib.InnerProductGeometry.hasDerivAt_curveTangent_planar`,
  `PaperLib.InnerProductGeometry.hasDerivAt_planarNormal`,
  `PaperLib.InnerProductGeometry.deriv_second_eq_planar_frenet`: relation to unsigned Frenet
  curvature, planar Frenet differential system, and tangential-normal acceleration decomposition.
- `PaperLib.InnerProductGeometry.signedCurvature_mul_norm_deriv_eq_angleDeriv`: identity bridging
  signed curvature and speed to `TauCeti.angleDeriv`.
- `PaperLib.InnerProductGeometry.signedCurvature_rigidMotion`,
  `PaperLib.InnerProductGeometry.signedCurvature_comp_of_pos`,
  `PaperLib.InnerProductGeometry.signedCurvature_eq_zero_on_Ioo_iff_eq_line`,
  `PaperLib.InnerProductGeometry.signedCurvature_circle_ccw`,
  `PaperLib.InnerProductGeometry.signedCurvature_circle_cw`: rigid-motion and reparametrization
  laws, straight-line characterization, and oriented circular benchmarks.

## References

- Richard L. Bishop, "There is More than One Way to Frame a Curve", *Amer. Math. Monthly* **82**
  (1975), 246–251, DOI `10.1080/00029890.1975.11993807`.
- Wolfgang Kühnel, *Differential Geometry: Curves - Surfaces - Manifolds*, Student Mathematical
  Library **77**, AMS (2015), DOI `10.1090/stml/077`.
- Laurent Younes, Peter W. Michor, Jayant Shah, and David Mumford, "A metric on shape space with
  explicit geodesics", *Rend. Lincei Mat. Appl.* **19** (2008), 25–57, DOI `10.4171/rlm/506`.
- Anuj Srivastava and Eric P. Klassen, *Functional and Shape Data Analysis*, Springer (2016),
  DOI `10.1007/978-1-4939-4020-2`.
-/

public section

open Set WithLp InnerProductGeometry
open scoped EuclideanSpace Matrix RealInnerProductSpace

namespace PaperLib.InnerProductGeometry

section PlanarAlgebra

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

private lemma inner_fin_two (u v : ℝ²) : ⟪u, v⟫ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial]
  ring

private lemma norm_sq_fin_two (u : ℝ²) : ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_fin_two]
  ring

private lemma hasDerivAt_fin_two {f₀ f₁ : ℝ → ℝ} {a₀ a₁ t : ℝ}
    (h₀ : HasDerivAt f₀ a₀ t) (h₁ : HasDerivAt f₁ a₁ t) :
    HasDerivAt (fun s ↦ (!₂[f₀ s, f₁ s] : ℝ²)) !₂[a₀, a₁] t := by
  rw [← hasDerivWithinAt_univ, hasDerivWithinAt_iff_hasFDerivWithinAt,
    hasFDerivWithinAt_euclidean]
  intro i
  have hclm : PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) i ∘L
      ContinuousLinearMap.toSpanSingleton ℝ (!₂[a₀, a₁] : ℝ²) =
      ContinuousLinearMap.toSpanSingleton ℝ ((![a₀, a₁] : Fin 2 → ℝ) i) := by
    ext
    simp
  rw [hclm, ← hasDerivWithinAt_iff_hasFDerivWithinAt, hasDerivWithinAt_univ]
  fin_cases i
  · exact h₀
  · exact h₁

private lemma deriv_linearIsometryEquiv_apply {E F : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    (L : E ≃ₗᵢ[ℝ] F) (f : ℝ → E) (t : ℝ) :
    deriv (fun s ↦ L (f s)) t = L (deriv f t) := by
  by_cases hf : DifferentiableAt ℝ f t
  · exact (L.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t
      hf.hasDerivAt).deriv
  · have hnf : ¬ DifferentiableAt ℝ (fun s ↦ L (f s)) t := by
      intro hcomp
      have hback : DifferentiableAt ℝ (fun s ↦ L.symm (L (f s))) t :=
        L.symm.toLinearIsometry.toContinuousLinearMap.differentiableAt.comp t hcomp
      exact hf (hback.congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s ↦ (L.symm_apply_apply (f s)).symm))
    rw [deriv_zero_of_not_differentiableAt hnf, deriv_zero_of_not_differentiableAt hf, map_zero]

/-- Counterclockwise quarter-turn rotation $J(x, y) = (-y, x)$ on `EuclideanSpace ℝ (Fin 2)` as a
linear isometry equivalence. -/
noncomputable def planarRot90 : ℝ² ≃ₗᵢ[ℝ] ℝ² where
  toFun v := !₂[-v 1, v 0]
  invFun v := !₂[v 1, -v 0]
  map_add' u v := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c v := by ext i; fin_cases i <;> simp
  left_inv v := by ext i; fin_cases i <;> simp
  right_inv v := by ext i; fin_cases i <;> simp
  norm_map' v := by
    let w : ℝ² := !₂[-v 1, v 0]
    change ‖w‖ = ‖v‖
    refine (sq_eq_sq₀ (norm_nonneg w) (norm_nonneg v)).mp ?_
    rw [norm_sq_fin_two, norm_sq_fin_two]
    change (-v 1) ^ 2 + (v 0) ^ 2 = (v 0) ^ 2 + (v 1) ^ 2
    ring

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.planarRot90`. -/
lemma planarRot90_def (v : ℝ²) : planarRot90 v = !₂[-v 1, v 0] := by
  rfl

/-- First coordinate of `PaperLib.InnerProductGeometry.planarRot90 v`. -/
@[simp, grind =]
lemma planarRot90_apply_zero (v : ℝ²) : planarRot90 v 0 = -v 1 := by
  rfl

/-- Second coordinate of `PaperLib.InnerProductGeometry.planarRot90 v`. -/
@[simp, grind =]
lemma planarRot90_apply_one (v : ℝ²) : planarRot90 v 1 = v 0 := by
  rfl

/-- First coordinate of `PaperLib.InnerProductGeometry.planarRot90.symm v`. -/
@[grind =]
lemma planarRot90_symm_apply_zero (v : ℝ²) : planarRot90.symm v 0 = v 1 := by
  rfl

/-- Second coordinate of `PaperLib.InnerProductGeometry.planarRot90.symm v`. -/
@[grind =]
lemma planarRot90_symm_apply_one (v : ℝ²) : planarRot90.symm v 1 = -v 0 := by
  rfl

/-- Applying `PaperLib.InnerProductGeometry.planarRot90` twice negates every vector. -/
@[simp, grind =]
theorem planarRot90_planarRot90 (v : ℝ²) : planarRot90 (planarRot90 v) = -v := by
  ext i
  fin_cases i <;> simp

/-- The inverse quarter-turn `planarRot90.symm` equals negation of `planarRot90`. -/
@[simp, grind =]
theorem planarRot90_symm_eq_neg (v : ℝ²) : planarRot90.symm v = -planarRot90 v := by
  ext i
  fin_cases i
  · simp [planarRot90_symm_apply_zero]
  · simp [planarRot90_symm_apply_one]

/-- Every vector $v \in \mathbb{R}^2$ is orthogonal to $J v$. -/
@[simp, grind =]
theorem inner_self_planarRot90 (v : ℝ²) : ⟪v, planarRot90 v⟫ = 0 := by
  rw [inner_fin_two, planarRot90_apply_zero, planarRot90_apply_one]
  ring

/-- The quarter-turn $J v$ is orthogonal to $v$ for every $v \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem inner_planarRot90_self (v : ℝ²) : ⟪planarRot90 v, v⟫ = 0 := by
  rw [real_inner_comm, inner_self_planarRot90]

/-- For any unit vector $u \in \mathbb{R}^2$ ($\|u\| = 1$), the pair $(u, J u)$ is orthonormal. -/
theorem orthonormal_planarRot90 {u : ℝ²} (hu : ‖u‖ = 1) :
    Orthonormal ℝ ![u, planarRot90 u] := by
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hu, planarRot90.norm_map]

/-- Coordinate expansion in the oriented orthonormal basis $(u, J u)$ whenever $\|u\| = 1$. -/
theorem eq_inner_smul_add_planarRot90 {u : ℝ²} (hu : ‖u‖ = 1) (w : ℝ²) :
    w = ⟪w, u⟫ • u + ⟪w, planarRot90 u⟫ • planarRot90 u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    rw [← norm_sq_fin_two, hu, one_pow]
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_fin_two, planarRot90_apply_zero, planarRot90_apply_one]
    linear_combination -w 0 * hsq
  · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      inner_fin_two, planarRot90_apply_zero, planarRot90_apply_one]
    linear_combination -w 1 * hsq

/-- Under the canonical isometric identification `Complex.orthonormalBasisOneI.repr.symm`,
`PaperLib.InnerProductGeometry.planarRot90` corresponds to multiplication by $i$ on
$\mathbb{C}$. -/
theorem coe_planarRot90_toComplex (v : ℝ²) :
    Complex.orthonormalBasisOneI.repr.symm (planarRot90 v) =
      Complex.I * Complex.orthonormalBasisOneI.repr.symm v := by
  rw [Complex.orthonormalBasisOneI_repr_symm_apply, Complex.orthonormalBasisOneI_repr_symm_apply]
  apply Complex.ext <;> simp [planarRot90_apply_zero, planarRot90_apply_one]

/-- Differentiating $s \mapsto J(f(s))$ yields $J(f'(t))$ whenever $f$ has derivative $f'(t)$ at
$t$. -/
theorem hasDerivAt_planarRot90 {f : ℝ → ℝ²} {f' : ℝ²} {t : ℝ} (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s ↦ planarRot90 (f s)) (planarRot90 f') t :=
  planarRot90.toLinearIsometry.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hf

/-- Derivative of $s \mapsto J(f(s))$ at any parameter $t \in \mathbb{R}$. -/
theorem deriv_planarRot90 (f : ℝ → ℝ²) (t : ℝ) :
    deriv (fun s ↦ planarRot90 (f s)) t = planarRot90 (deriv f t) :=
  deriv_linearIsometryEquiv_apply planarRot90 f t

/-- Planar signed area form (two-dimensional determinant) $\det(u, v) = \langle J u, v \rangle$. -/
noncomputable def planarDet2 (u v : ℝ²) : ℝ :=
  ⟪planarRot90 u, v⟫

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.planarDet2`. -/
lemma planarDet2_def (u v : ℝ²) : planarDet2 u v = ⟪planarRot90 u, v⟫ := by
  rfl

/-- Coordinate formula $\det(u, v) = u_0 v_1 - u_1 v_0$ for
`PaperLib.InnerProductGeometry.planarDet2`. -/
theorem planarDet2_eq_coords (u v : ℝ²) : planarDet2 u v = u 0 * v 1 - u 1 * v 0 := by
  rw [planarDet2_def, inner_fin_two, planarRot90_apply_zero, planarRot90_apply_one]
  ring

/-- The signed area of $(u, u)$ vanishes for every $u \in \mathbb{R}^2$. -/
@[simp, grind =]
theorem planarDet2_self (u : ℝ²) : planarDet2 u u = 0 := by
  rw [planarDet2_def, inner_planarRot90_self]

/-- Left zero cancellation for `PaperLib.InnerProductGeometry.planarDet2`. -/
@[simp, grind =]
theorem planarDet2_zero_left (v : ℝ²) : planarDet2 0 v = 0 := by
  simp [planarDet2_def]

/-- Right zero cancellation for `PaperLib.InnerProductGeometry.planarDet2`. -/
@[simp, grind =]
theorem planarDet2_zero_right (u : ℝ²) : planarDet2 u 0 = 0 := by
  simp [planarDet2_def]

/-- Left additivity of `PaperLib.InnerProductGeometry.planarDet2`. -/
@[simp, grind =]
theorem planarDet2_add_left (u₁ u₂ v : ℝ²) :
    planarDet2 (u₁ + u₂) v = planarDet2 u₁ v + planarDet2 u₂ v := by
  simp [planarDet2_def, inner_add_left]

/-- Right additivity of `PaperLib.InnerProductGeometry.planarDet2`. -/
@[simp, grind =]
theorem planarDet2_add_right (u v₁ v₂ : ℝ²) :
    planarDet2 u (v₁ + v₂) = planarDet2 u v₁ + planarDet2 u v₂ := by
  simp [planarDet2_def, inner_add_right]

/-- Left homogeneity of `PaperLib.InnerProductGeometry.planarDet2`. -/
@[simp, grind =]
theorem planarDet2_smul_left (c : ℝ) (u v : ℝ²) :
    planarDet2 (c • u) v = c * planarDet2 u v := by
  simp [planarDet2_def, real_inner_smul_left]

/-- Right homogeneity of `PaperLib.InnerProductGeometry.planarDet2`. -/
@[simp, grind =]
theorem planarDet2_smul_right (c : ℝ) (u v : ℝ²) :
    planarDet2 u (c • v) = c * planarDet2 u v := by
  simp [planarDet2_def, real_inner_smul_right]

/-- Left negation of `PaperLib.InnerProductGeometry.planarDet2`. -/
@[simp, grind =]
theorem planarDet2_neg_left (u v : ℝ²) : planarDet2 (-u) v = -planarDet2 u v := by
  simp [planarDet2_def]

/-- Right negation of `PaperLib.InnerProductGeometry.planarDet2`. -/
@[simp, grind =]
theorem planarDet2_neg_right (u v : ℝ²) : planarDet2 u (-v) = -planarDet2 u v := by
  simp [planarDet2_def]

/-- Evaluation of `PaperLib.InnerProductGeometry.planarDet2` with `planarRot90` in the left
slot: $\det(J u, v) = -\langle u, v \rangle$. -/
@[simp, grind =]
theorem planarDet2_planarRot90_left (u v : ℝ²) : planarDet2 (planarRot90 u) v = -⟪u, v⟫ := by
  simp [planarDet2_def]

/-- Evaluation of `PaperLib.InnerProductGeometry.planarDet2` with `planarRot90` in the right
slot: $\det(u, J v) = \langle u, v \rangle$. -/
@[simp, grind =]
theorem planarDet2_planarRot90_right (u v : ℝ²) : planarDet2 u (planarRot90 v) = ⟪u, v⟫ := by
  rw [planarDet2_def, planarRot90.inner_map_map]

/-- Skew-symmetry of `PaperLib.InnerProductGeometry.planarDet2`: $\det(v, u) = -\det(u, v)$. -/
theorem planarDet2_swap (u v : ℝ²) : planarDet2 v u = -planarDet2 u v := by
  rw [planarDet2_eq_coords, planarDet2_eq_coords]
  ring

/-- **Planar Lagrange identity**: $\langle u, v \rangle^2 + \det(u, v)^2 = \|u\|^2 \|v\|^2$. -/
theorem sq_inner_add_sq_planarDet2 (u v : ℝ²) :
    ⟪u, v⟫ ^ 2 + planarDet2 u v ^ 2 = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  rw [inner_fin_two, planarDet2_eq_coords, norm_sq_fin_two, norm_sq_fin_two]
  ring

/-- Complex representation of `PaperLib.InnerProductGeometry.planarDet2`:
$\det(u, v) = \mathrm{Im}(\overline{\iota(u)} \cdot \iota(v))$. -/
theorem planarDet2_toComplex (u v : ℝ²) :
    planarDet2 u v =
      (starRingEnd ℂ (Complex.orthonormalBasisOneI.repr.symm u) *
        Complex.orthonormalBasisOneI.repr.symm v).im := by
  rw [planarDet2_eq_coords, Complex.orthonormalBasisOneI_repr_symm_apply,
    Complex.orthonormalBasisOneI_repr_symm_apply]
  simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I, Complex.mul_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im]
  ring

/-- Determinant equivariance under arbitrary linear endomorphisms of `EuclideanSpace ℝ (Fin 2)`:
$\det(L u, L v) = (\det L) \det(u, v)$. -/
theorem planarDet2_linearMap (L : ℝ² →ₗ[ℝ] ℝ²) (u v : ℝ²) :
    planarDet2 (L u) (L v) = LinearMap.det L * planarDet2 u v := by
  let b : Module.Basis (Fin 2) ℝ ℝ² := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hu : u = u 0 • b 0 + u 1 • b 1 := by
    have h := (b.sum_repr u).symm
    rw [Fin.sum_univ_two] at h
    simpa [b] using h
  have hv : v = v 0 • b 0 + v 1 • b 1 := by
    have h := (b.sum_repr v).symm
    rw [Fin.sum_univ_two] at h
    simpa [b] using h
  have hLu0 : (L u) 0 = u 0 * (L (b 0)) 0 + u 1 * (L (b 1)) 0 := by
    nth_rw 1 [hu]
    simp [map_add, map_smul]
  have hLu1 : (L u) 1 = u 0 * (L (b 0)) 1 + u 1 * (L (b 1)) 1 := by
    nth_rw 1 [hu]
    simp [map_add, map_smul]
  have hLv0 : (L v) 0 = v 0 * (L (b 0)) 0 + v 1 * (L (b 1)) 0 := by
    nth_rw 1 [hv]
    simp [map_add, map_smul]
  have hLv1 : (L v) 1 = v 0 * (L (b 0)) 1 + v 1 * (L (b 1)) 1 := by
    nth_rw 1 [hv]
    simp [map_add, map_smul]
  have hdet : LinearMap.det L =
      (L (b 0)) 0 * (L (b 1)) 1 - (L (b 1)) 0 * (L (b 0)) 1 := by
    rw [← LinearMap.det_toMatrix b L, Matrix.det_fin_two]
    simp [b, LinearMap.toMatrix_apply]
  rw [planarDet2_eq_coords, planarDet2_eq_coords, hdet, hLu0, hLu1, hLv0, hLv1]
  ring

/-- Any linear isometry equivalence of `EuclideanSpace ℝ (Fin 2)` has determinant $\pm 1$, i.e.,
$(\det L)^2 = 1$. -/
theorem sq_det_linearIsometryEquiv (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) :
    LinearMap.det (L.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) ^ 2 = 1 := by
  let b := EuclideanSpace.basisFun (Fin 2) ℝ
  have h01 : ⟪b 0, b 1⟫ = 0 := by simp [b, inner_fin_two]
  have h0 : ‖b 0‖ = 1 := by simp [b]
  have h1 : ‖b 1‖ = 1 := by simp [b]
  have hdet01 : planarDet2 (b 0) (b 1) = 1 := by
    simp [b, planarDet2_eq_coords]
  have hL := sq_inner_add_sq_planarDet2 (L (b 0)) (L (b 1))
  rw [L.inner_map_map, L.norm_map, L.norm_map, h01, h0, h1] at hL
  have hdetL : planarDet2 (L (b 0)) (L (b 1)) =
      LinearMap.det (L.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) * planarDet2 (b 0) (b 1) :=
    planarDet2_linearMap (L.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) (b 0) (b 1)
  rw [hdetL, hdet01] at hL
  linarith

end PlanarAlgebra

section PlanarFrenetCalculus

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)

/-- The oriented unit normal vector $N_\gamma(t) = J(T_\gamma(t))$ of a planar curve
$\gamma : \mathbb{R} \to \mathbb{R}^2$ at parameter $t \in \mathbb{R}$ (equal to $0$ when
$\gamma'(t) = 0$). -/
noncomputable def planarNormal (γ : ℝ → ℝ²) (t : ℝ) : ℝ² :=
  planarRot90 (curveTangent γ t)

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.planarNormal`. -/
lemma planarNormal_def (γ : ℝ → ℝ²) (t : ℝ) :
    planarNormal γ t = planarRot90 (curveTangent γ t) := by
  rfl

/-- The oriented unit normal of a constant planar curve vanishes at every parameter. -/
@[simp]
lemma planarNormal_const (x : ℝ²) (t : ℝ) : planarNormal (fun _ ↦ x) t = 0 := by
  simp [planarNormal_def]

/-- At any regular parameter ($\gamma'(t) \neq 0$), the oriented unit normal $N_\gamma(t)$ has
norm $1$. -/
theorem norm_planarNormal {γ : ℝ → ℝ²} {t : ℝ} (hreg : deriv γ t ≠ 0) :
    ‖planarNormal γ t‖ = 1 := by
  rw [planarNormal_def, planarRot90.norm_map, norm_curveTangent hreg]

/-- The unit tangent $T_\gamma(t)$ and oriented unit normal $N_\gamma(t)$ are orthogonal
everywhere. -/
@[simp, grind =]
theorem inner_curveTangent_planarNormal (γ : ℝ → ℝ²) (t : ℝ) :
    ⟪curveTangent γ t, planarNormal γ t⟫ = 0 := by
  rw [planarNormal_def, inner_self_planarRot90]

/-- The oriented unit normal $N_\gamma(t)$ is orthogonal to the unit tangent $T_\gamma(t)$. -/
@[simp, grind =]
theorem inner_planarNormal_curveTangent (γ : ℝ → ℝ²) (t : ℝ) :
    ⟪planarNormal γ t, curveTangent γ t⟫ = 0 := by
  rw [real_inner_comm, inner_curveTangent_planarNormal]

/-- At any regular parameter ($\gamma'(t) \neq 0$), $(T_\gamma(t), N_\gamma(t))$ is positively
oriented: $\det(T_\gamma(t), N_\gamma(t)) = 1$. -/
theorem planarDet2_curveTangent_planarNormal {γ : ℝ → ℝ²} {t : ℝ} (hreg : deriv γ t ≠ 0) :
    planarDet2 (curveTangent γ t) (planarNormal γ t) = 1 := by
  rw [planarNormal_def, planarDet2_planarRot90_right, real_inner_self_eq_norm_sq,
    norm_curveTangent hreg, one_pow]

/-- The signed curvature
$\kappa_\gamma^{\mathrm{sgn}}(t) = \det(\gamma'(t), \gamma''(t)) / \|\gamma'(t)\|^3$ of a planar
curve $\gamma : \mathbb{R} \to \mathbb{R}^2$ at parameter $t \in \mathbb{R}$ (equal to $0$ when
$\gamma'(t) = 0$). -/
noncomputable def signedCurvature (γ : ℝ → ℝ²) (t : ℝ) : ℝ :=
  planarDet2 (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 3

/-- Definitional unfolding of `PaperLib.InnerProductGeometry.signedCurvature`. -/
lemma signedCurvature_def (γ : ℝ → ℝ²) (t : ℝ) :
    signedCurvature γ t = planarDet2 (deriv γ t) (deriv (deriv γ) t) / ‖deriv γ t‖ ^ 3 := by
  rfl

/-- The signed curvature of a constant planar curve vanishes at every parameter. -/
@[simp]
lemma signedCurvature_const (x : ℝ²) (t : ℝ) : signedCurvature (fun _ ↦ x) t = 0 := by
  simp [signedCurvature_def]

/-- At any regular parameter ($\gamma'(t) \neq 0$), the normal acceleration equals
$\|\gamma'(t)\|^2 \kappa_\gamma^{\mathrm{sgn}}(t) N_\gamma(t)$. -/
theorem curveNormalAccel_eq_planarNormal {γ : ℝ → ℝ²} {t : ℝ} (hreg : deriv γ t ≠ 0) :
    curveNormalAccel γ t = (‖deriv γ t‖ ^ 2 * signedCurvature γ t) • planarNormal γ t := by
  have hT := eq_inner_smul_add_planarRot90 (norm_curveTangent hreg) (curveNormalAccel γ t)
  have h1 : ⟪curveNormalAccel γ t, curveTangent γ t⟫ = 0 := by
    rw [curveTangent_def, real_inner_smul_right, inner_curveNormalAccel_deriv, mul_zero]
  have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have h2 : ⟪curveNormalAccel γ t, planarNormal γ t⟫ = ‖deriv γ t‖ ^ 2 * signedCurvature γ t := by
    rw [planarNormal_def, curveTangent_def, map_smul, real_inner_smul_right, curveNormalAccel_def,
      inner_sub_left, real_inner_smul_left, real_inner_smul_left, inner_self_planarRot90,
      mul_zero, mul_zero, sub_zero, real_inner_comm, ← planarDet2_def, signedCurvature_def]
    field_simp [hn0]
  rw [hT, h1, zero_smul, zero_add, ← planarNormal_def, h2]

/-- The absolute value of the signed planar curvature equals the unsigned Frenet curvature at
every parameter $t \in \mathbb{R}$ (including singular parameters $\gamma'(t) = 0$). -/
theorem abs_signedCurvature_eq_frenetCurvature (γ : ℝ → ℝ²) (t : ℝ) :
    |signedCurvature γ t| = frenetCurvature γ t := by
  by_cases hreg : deriv γ t = 0
  · simp [signedCurvature_def, frenetCurvature_def, hreg]
  · have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    rw [frenetCurvature_def, curveNormalAccel_eq_planarNormal hreg, norm_smul,
      norm_planarNormal hreg, mul_one, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (sq_nonneg ‖deriv γ t‖)]
    field_simp [hn0]

/-- **Derivative of speed**: for any curve $\gamma : \mathbb{R} \to E$ in a real inner product
space whose velocity $\gamma'$ is differentiable at $t$ with $\gamma'(t) \neq 0$, the speed
$s \mapsto \|\gamma'(s)\|$ has derivative $\langle T_\gamma(t), \gamma''(t) \rangle$ at $t$. -/
theorem hasDerivAt_norm_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {γ : ℝ → E} {t : ℝ} (hd : DifferentiableAt ℝ (deriv γ) t)
    (hreg : deriv γ t ≠ 0) :
    HasDerivAt (fun s ↦ ‖deriv γ s‖) ⟪curveTangent γ t, deriv (deriv γ) t⟫ t := by
  have hsq := hd.hasDerivAt.norm_sq.sqrt (pow_ne_zero 2 (norm_ne_zero_iff.mpr hreg))
  have heq : (fun s ↦ √(‖deriv γ s‖ ^ 2)) = fun s ↦ ‖deriv γ s‖ :=
    funext fun _ ↦ Real.sqrt_sq (norm_nonneg _)
  rw [heq, Real.sqrt_sq (norm_nonneg _), mul_div_mul_left _ _ two_ne_zero] at hsq
  refine hsq.congr_deriv ?_
  rw [curveTangent_def, real_inner_smul_left, div_eq_inv_mul]

/-- **First planar Frenet equation** (`HasDerivAt` form): for a planar curve
$\gamma : \mathbb{R} \to \mathbb{R}^2$ that is $C^2$ at $t$ with $\gamma'(t) \neq 0$ (including
inflection points), $T_\gamma$ has derivative
$(\|\gamma'(t)\| \kappa_\gamma^{\mathrm{sgn}}(t)) N_\gamma(t)$ at $t$. -/
theorem hasDerivAt_curveTangent_planar {γ : ℝ → ℝ²} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    HasDerivAt (curveTangent γ)
      ((‖deriv γ t‖ * signedCurvature γ t) • planarNormal γ t) t := by
  refine (hasDerivAt_curveTangent_eq_curveNormalAccel hγ hreg).congr_deriv ?_
  have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [curveNormalAccel_eq_planarNormal hreg, smul_smul]
  congr 1
  field_simp [hn0]

/-- **First planar Frenet equation**: for a planar curve $\gamma : \mathbb{R} \to \mathbb{R}^2$
that is $C^2$ at $t$ with $\gamma'(t) \neq 0$,
$T'_\gamma(t) = (\|\gamma'(t)\| \kappa_\gamma^{\mathrm{sgn}}(t)) N_\gamma(t)$. -/
theorem deriv_curveTangent_planar {γ : ℝ → ℝ²} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    deriv (curveTangent γ) t =
      (‖deriv γ t‖ * signedCurvature γ t) • planarNormal γ t :=
  (hasDerivAt_curveTangent_planar hγ hreg).deriv

/-- **Second planar Frenet equation** (`HasDerivAt` form): for a planar curve
$\gamma : \mathbb{R} \to \mathbb{R}^2$ that is $C^2$ at $t$ with $\gamma'(t) \neq 0$ (including
inflection points), $N_\gamma$ has derivative
$-(\|\gamma'(t)\| \kappa_\gamma^{\mathrm{sgn}}(t)) T_\gamma(t)$ at $t$. -/
theorem hasDerivAt_planarNormal {γ : ℝ → ℝ²} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    HasDerivAt (planarNormal γ)
      (-(‖deriv γ t‖ * signedCurvature γ t) • curveTangent γ t) t := by
  refine (hasDerivAt_planarRot90 (hasDerivAt_curveTangent_planar hγ hreg)).congr_deriv ?_
  rw [map_smul, planarNormal_def, planarRot90_planarRot90, smul_neg, neg_smul]

/-- **Second planar Frenet equation**: for a planar curve $\gamma : \mathbb{R} \to \mathbb{R}^2$
that is $C^2$ at $t$ with $\gamma'(t) \neq 0$,
$N'_\gamma(t) = -(\|\gamma'(t)\| \kappa_\gamma^{\mathrm{sgn}}(t)) T_\gamma(t)$. -/
theorem deriv_planarNormal {γ : ℝ → ℝ²} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    deriv (planarNormal γ) t =
      -(‖deriv γ t‖ * signedCurvature γ t) • curveTangent γ t :=
  (hasDerivAt_planarNormal hγ hreg).deriv

/-- **Planar acceleration decomposition**: for a planar curve $\gamma : \mathbb{R} \to \mathbb{R}^2$
that is $C^2$ at $t$ with $\gamma'(t) \neq 0$,
$\gamma''(t) = (\frac{\mathrm{d}}{\mathrm{d}t}\|\gamma'(t)\|)\, T_\gamma(t) +
(\|\gamma'(t)\|^2 \kappa_\gamma^{\mathrm{sgn}}(t))\, N_\gamma(t)$. -/
theorem deriv_second_eq_planar_frenet {γ : ℝ → ℝ²} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ t) (hreg : deriv γ t ≠ 0) :
    deriv (deriv γ) t =
      deriv (fun s ↦ ‖deriv γ s‖) t • curveTangent γ t +
        (‖deriv γ t‖ ^ 2 * signedCurvature γ t) • planarNormal γ t := by
  have hd : DifferentiableAt ℝ (deriv γ) t :=
    (hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hspeed := (hasDerivAt_norm_deriv hd hreg).deriv
  have hexp := eq_inner_smul_add_planarRot90 (norm_curveTangent hreg) (deriv (deriv γ) t)
  have htan : ⟪deriv (deriv γ) t, curveTangent γ t⟫ = deriv (fun s ↦ ‖deriv γ s‖) t := by
    rw [real_inner_comm, hspeed]
  have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  have hnor : ⟪deriv (deriv γ) t, planarNormal γ t⟫ =
      ‖deriv γ t‖ ^ 2 * signedCurvature γ t := by
    rw [planarNormal_def, curveTangent_def, map_smul, real_inner_smul_right, real_inner_comm,
      ← planarDet2_def, signedCurvature_def]
    field_simp [hn0]
  rw [hexp, htan, ← planarNormal_def, hnor]

/-- **Complex angular-velocity bridge**: at every parameter $t \in \mathbb{R}$,
$\kappa_\gamma^{\mathrm{sgn}}(t)\,\|\gamma'(t)\|$ coincides with `TauCeti.angleDeriv` applied to
the complexified velocity $s \mapsto \iota(\gamma'(s))$. -/
theorem signedCurvature_mul_norm_deriv_eq_angleDeriv (γ : ℝ → ℝ²) (t : ℝ) :
    signedCurvature γ t * ‖deriv γ t‖ =
      TauCeti.angleDeriv (fun s ↦ Complex.orthonormalBasisOneI.repr.symm (deriv γ s)) t := by
  let e : ℝ² ≃ₗᵢ[ℝ] ℂ := Complex.orthonormalBasisOneI.repr.symm
  have hd_eq : deriv (fun s ↦ e (deriv γ s)) t = e (deriv (deriv γ) t) :=
    deriv_linearIsometryEquiv_apply e (deriv γ) t
  rw [TauCeti.angleDeriv_apply, hd_eq, ← planarDet2_toComplex, e.norm_map, signedCurvature_def]
  by_cases hreg : deriv γ t = 0
  · simp [hreg]
  · have hn0 : ‖deriv γ t‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
    field_simp [hn0]

/-- Translation invariance of `PaperLib.InnerProductGeometry.signedCurvature`. -/
theorem signedCurvature_add_const (γ : ℝ → ℝ²) (p₀ : ℝ²) (t : ℝ) :
    signedCurvature (fun s ↦ γ s + p₀) t = signedCurvature γ t := by
  have hd : deriv (fun s ↦ γ s + p₀) = deriv γ := deriv_add_const' p₀
  rw [signedCurvature_def, signedCurvature_def, hd]

/-- Orthogonal-group (`O(2)`) rigid-motion equivariance of
`PaperLib.InnerProductGeometry.signedCurvature`: for any linear isometry equivalence
$L : \mathbb{R}^2 \simeq_{\mathrm{li}} \mathbb{R}^2$ and translation $p_0 \in \mathbb{R}^2$,
$\kappa_{L \circ \gamma + p_0}^{\mathrm{sgn}}(t) =
(\det L)\, \kappa_\gamma^{\mathrm{sgn}}(t)$. -/
theorem signedCurvature_rigidMotion (γ : ℝ → ℝ²) (L : ℝ² ≃ₗᵢ[ℝ] ℝ²) (p₀ : ℝ²) (t : ℝ) :
    signedCurvature (fun s ↦ L (γ s) + p₀) t =
      LinearMap.det (L.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) * signedCurvature γ t := by
  have hd : deriv (fun s ↦ L (γ s) + p₀) = fun s ↦ L (deriv γ s) :=
    funext fun s ↦ (deriv_add_const p₀).trans (deriv_linearIsometryEquiv_apply L γ s)
  have hdetL : planarDet2 (L (deriv γ t)) (L (deriv (deriv γ) t)) =
      LinearMap.det (L.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) *
        planarDet2 (deriv γ t) (deriv (deriv γ) t) :=
    planarDet2_linearMap (L.toLinearEquiv : ℝ² →ₗ[ℝ] ℝ²) (deriv γ t) (deriv (deriv γ) t)
  rw [signedCurvature_def, signedCurvature_def, hd,
    deriv_linearIsometryEquiv_apply L (deriv γ) t, L.norm_map]
  change planarDet2 (L (deriv γ t)) (L (deriv (deriv γ) t)) / ‖deriv γ t‖ ^ 3 = _
  rw [hdetL, mul_div_assoc]

/-- Orientation-preserving reparametrization invariance of
`PaperLib.InnerProductGeometry.signedCurvature`: for $C^2$ $\gamma$ at $\varphi(t)$ and $C^2$
$\varphi : \mathbb{R} \to \mathbb{R}$ at $t$ with $\varphi'(t) > 0$,
$\kappa_{\gamma \circ \varphi}^{\mathrm{sgn}}(t) =
\kappa_\gamma^{\mathrm{sgn}}(\varphi(t))$. -/
theorem signedCurvature_comp_of_pos {γ : ℝ → ℝ²} {φ : ℝ → ℝ} {t : ℝ}
    (hγ : ContDiffAt ℝ 2 γ (φ t)) (hφ : ContDiffAt ℝ 2 φ t) (hφ' : 0 < deriv φ t) :
    signedCurvature (γ ∘ φ) t = signedCurvature γ (φ t) := by
  have hφ_cont : ContinuousAt φ t := hφ.continuousAt
  have hγ_ev : ∀ᶠ s in nhds t, DifferentiableAt ℝ γ (φ s) := by
    have hmem : ∀ᶠ y in nhds (φ t), ContDiffAt ℝ 2 γ y := hγ.eventually (by simp)
    exact (hφ_cont.eventually hmem).mono fun _ hy ↦ hy.differentiableAt (by norm_num)
  have hφ_ev : ∀ᶠ s in nhds t, DifferentiableAt ℝ φ s :=
    (hφ.eventually (by simp)).mono fun _ hs ↦ hs.differentiableAt (by norm_num)
  have hd_ev : deriv (γ ∘ φ) =ᶠ[nhds t] fun s ↦ deriv φ s • deriv γ (φ s) := by
    filter_upwards [hγ_ev, hφ_ev] with s hγs hφs
    exact (hγs.hasDerivAt.scomp s hφs.hasDerivAt).deriv
  have hdφ : HasDerivAt (deriv φ) (deriv (deriv φ) t) t :=
    ((hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hdγ : HasDerivAt (deriv γ) (deriv (deriv γ) (φ t)) (φ t) :=
    ((hγ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasDerivAt
  have hdd : deriv (deriv (γ ∘ φ)) t =
      deriv (deriv φ) t • deriv γ (φ t) +
        (deriv φ t ^ 2) • deriv (deriv γ) (φ t) := by
    have hprod := hdφ.smul (hdγ.scomp t (hφ.differentiableAt (by norm_num)).hasDerivAt)
    have hdd_eq := (hprod.congr_of_eventuallyEq hd_ev).deriv
    dsimp only [Function.comp_apply] at hdd_eq
    rw [hdd_eq, smul_smul, pow_two, add_comm]
  have hd1 : deriv (γ ∘ φ) t = deriv φ t • deriv γ (φ t) := hd_ev.self_of_nhds
  rw [signedCurvature_def, signedCurvature_def, hd1, hdd]
  simp only [planarDet2_add_right, planarDet2_smul_left, planarDet2_smul_right,
    planarDet2_self, mul_zero, zero_add, norm_smul, Real.norm_eq_abs, abs_of_pos hφ', mul_pow]
  have hp : deriv φ t ^ 3 ≠ 0 := pow_ne_zero 3 hφ'.ne'
  rw [show deriv φ t ^ 2 * (deriv φ t * planarDet2 (deriv γ (φ t)) (deriv (deriv γ) (φ t))) =
    deriv φ t ^ 3 * planarDet2 (deriv γ (φ t)) (deriv (deriv γ) (φ t)) by ring]
  exact mul_div_mul_left _ _ hp

/-- **Vanishing-curvature characterization of lines**: for a $C^2$ unit-speed planar curve
$\gamma : \mathbb{R} \to \mathbb{R}^2$ on an open interval $(a, b)$ containing $t_0$,
$\kappa_\gamma^{\mathrm{sgn}}(t) = 0$ for all $t \in (a, b)$ if and only if
$\gamma(t) = \gamma(t_0) + (t - t_0)\gamma'(t_0)$ for all $t \in (a, b)$. -/
theorem signedCurvature_eq_zero_on_Ioo_iff_eq_line {γ : ℝ → ℝ²} {a b t₀ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (hγ : ContDiffOn ℝ 2 γ (Ioo a b))
    (hunit : ∀ t ∈ Ioo a b, ‖deriv γ t‖ = 1) :
    (∀ t ∈ Ioo a b, signedCurvature γ t = 0) ↔
      ∀ t ∈ Ioo a b, γ t = γ t₀ + (t - t₀) • deriv γ t₀ := by
  have hiff : (∀ t ∈ Ioo a b, signedCurvature γ t = 0) ↔
      ∀ t ∈ Ioo a b, frenetCurvature γ t = 0 := by
    refine forall₂_congr fun t _ ↦ ?_
    rw [← abs_signedCurvature_eq_frenetCurvature, abs_eq_zero]
  exact hiff.trans (frenetCurvature_eq_zero_on_Ioo_iff_eq_line ht₀ hγ hunit)

private lemma signedCurvature_circle_aux (p₀ : ℝ²) {R ω : ℝ} (hR : 0 < R) (hω : 0 < ω)
    (ε : ℝ) (hε : ε ^ 2 = 1) (t : ℝ) :
    signedCurvature (fun s ↦ p₀ + !₂[R * Real.cos (ω * s), ε * R * Real.sin (ω * s)]) t =
      ε * R⁻¹ := by
  let c : ℝ → ℝ² := fun s ↦ !₂[R * Real.cos (ω * s), ε * R * Real.sin (ω * s)]
  have htr : signedCurvature (fun s ↦ p₀ + c s) t = signedCurvature c t := by
    simpa [add_comm] using signedCurvature_add_const c p₀ t
  rw [htr]
  have hd : ∀ s : ℝ, deriv c s =
      !₂[-R * ω * Real.sin (ω * s), ε * R * ω * Real.cos (ω * s)] := fun s ↦ by
    have h0 : HasDerivAt (fun u ↦ R * Real.cos (ω * u)) (-R * ω * Real.sin (ω * s)) s := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((Real.hasDerivAt_cos (ω * s)).scomp s ((hasDerivAt_id' s).const_mul ω)).const_mul R
    have h1 : HasDerivAt (fun u ↦ ε * R * Real.sin (ω * u))
        (ε * R * ω * Real.cos (ω * s)) s := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using
        ((Real.hasDerivAt_sin (ω * s)).scomp s ((hasDerivAt_id' s).const_mul ω)).const_mul (ε * R)
    exact (hasDerivAt_fin_two h0 h1).deriv
  have hdd : deriv (deriv c) t =
      !₂[-R * ω ^ 2 * Real.cos (ω * t), -(ε * R * ω ^ 2 * Real.sin (ω * t))] := by
    rw [funext hd]
    have h0 : HasDerivAt (fun u ↦ -R * ω * Real.sin (ω * u))
        (-R * ω ^ 2 * Real.cos (ω * t)) t := by
      simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using
        ((Real.hasDerivAt_sin (ω * t)).scomp t ((hasDerivAt_id' t).const_mul ω)).const_mul
          (-R * ω)
    have h1 : HasDerivAt (fun u ↦ ε * R * ω * Real.cos (ω * u))
        (-(ε * R * ω ^ 2 * Real.sin (ω * t))) t := by
      simpa [pow_two, mul_assoc, mul_comm, mul_left_comm] using
        ((Real.hasDerivAt_cos (ω * t)).scomp t ((hasDerivAt_id' t).const_mul ω)).const_mul
          (ε * R * ω)
    exact (hasDerivAt_fin_two h0 h1).deriv
  have hnorm : ‖deriv c t‖ = R * ω := by
    refine (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp ?_
    rw [norm_sq_fin_two, hd t]
    change (-R * ω * Real.sin (ω * t)) ^ 2 + (ε * R * ω * Real.cos (ω * t)) ^ 2 = (R * ω) ^ 2
    linear_combination R ^ 2 * ω ^ 2 * Real.cos (ω * t) ^ 2 * hε +
      R ^ 2 * ω ^ 2 * Real.sin_sq_add_cos_sq (ω * t)
  have hdet : planarDet2 (deriv c t) (deriv (deriv c) t) = ε * R ^ 2 * ω ^ 3 := by
    rw [planarDet2_eq_coords, hd t, hdd]
    change (-R * ω * Real.sin (ω * t)) * (-(ε * R * ω ^ 2 * Real.sin (ω * t))) -
        (ε * R * ω * Real.cos (ω * t)) * (-R * ω ^ 2 * Real.cos (ω * t)) =
      ε * R ^ 2 * ω ^ 3
    linear_combination ε * R ^ 2 * ω ^ 3 * Real.sin_sq_add_cos_sq (ω * t)
  rw [signedCurvature_def, hdet, hnorm]
  field_simp [hR.ne', hω.ne']

/-- **Positive circle benchmark**: for $R > 0$ and $\omega > 0$, the counterclockwise circle
$s \mapsto p_0 + (R\cos(\omega s), R\sin(\omega s))$ has constant signed curvature $R^{-1}$. -/
theorem signedCurvature_circle_ccw (p₀ : ℝ²) {R ω : ℝ} (hR : 0 < R) (hω : 0 < ω) (t : ℝ) :
    signedCurvature (fun s ↦ p₀ + !₂[R * Real.cos (ω * s), R * Real.sin (ω * s)]) t = R⁻¹ := by
  simpa using signedCurvature_circle_aux p₀ hR hω 1 (by norm_num) t

/-- **Negative circle benchmark**: for $R > 0$ and $\omega > 0$, the clockwise circle
$s \mapsto p_0 + (R\cos(\omega s), -R\sin(\omega s))$ has constant signed curvature $-R^{-1}$. -/
theorem signedCurvature_circle_cw (p₀ : ℝ²) {R ω : ℝ} (hR : 0 < R) (hω : 0 < ω) (t : ℝ) :
    signedCurvature (fun s ↦ p₀ + !₂[R * Real.cos (ω * s), -R * Real.sin (ω * s)]) t = -R⁻¹ := by
  simpa [neg_mul] using signedCurvature_circle_aux p₀ hR hω (-1) (by norm_num) t

end PlanarFrenetCalculus

end PaperLib.InnerProductGeometry
