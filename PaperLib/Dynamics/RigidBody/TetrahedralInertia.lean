module

public import PaperLib.Geometry.Euclidean.TripleCross
public import PaperLib.NumericalAnalysis.SimplexSpline.Volumetric

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import TauCeti.MeasureTheory.Function.Jacobian

/-!
# Tetrahedral Inertia Tensors, Affine Simplex Integrals, and Closed-Surface Origin Invariance

Three-dimensional tetrahedral geometry and solid-body inertia theory over `ℝ^3`, connecting
homogeneous $4 \times 4$ determinants, Tonon's exact vertex-coordinate inertia formulas, exact
Lebesgue integrals over affine $3$-simplices, and apex-origin invariance and nested-cavity signed
cancellation for closed oriented triangulated surfaces:

1. **Homogeneous $4 \times 4$ determinant, signed volume, and centroid (`Dynamics.tetDet4x4`,
   `Dynamics.tetSignedVolDet`, `Dynamics.tetCentroid`)**: equality with the scalar triple product
   `(a 0 - a 1) ⬝ᵥ ((a 2 - a 1) ⨯₃ (a 3 - a 1))`, sign positivity criterion, bridge to
   `EuclideanGeometry.signedTetVolume`, and translation behavior.
2. **Tonon's exact vertex moment & inertia formulas (`Dynamics.tononSymmQuadSum`,
   `Dynamics.tononA`, `Dynamics.tononB`, `Dynamics.tononC`, `Dynamics.tononA'`,
   `Dynamics.tononB'`, `Dynamics.tononC'`, `Dynamics.tononInertiaMatrix`)**: explicit expanded
   vertex-coordinate polynomial formulas, symmetry, vertex-permutation invariance, and bilinearity
   in density and signed volume.
3. **Exact Lebesgue integral equivalences on any affine $3$-simplex**: change-of-variables
   (`Dynamics.setIntegral_closedSimplex_eq`, `Dynamics.setIntegral_closedSimplex_eq_smul`),
   nondegeneracy `Dynamics.det_coordLinear_ne_zero`, Jacobian determinant identification with
   `tetDet4x4` and `SimplexSpline.volume_real_closedSimplex`, exact barycentric-weight moments on
   `TauCeti.fullSimplex 3` via `TauCeti.setIntegral_fullSimplex_eq_iterated` and
   `TauCeti.simplexMapAmbient`, and exact identification of `Dynamics.tononInertiaMatrix` with
   the continuous inertia integral over `σ.closedSimplex`.
4. **Closed triangulated surface origin-invariance and signed double-sweep cancellation**:
   `Dynamics.triOriginTet`, `Dynamics.surfaceSignedVolume`, `Dynamics.surfaceSignedFirstMoment`,
   `Dynamics.surfaceSignedInertiaTensor`, exact apex-$O$-independence on any
   `EuclideanGeometry.IsClosedTriSurface` via
   `EuclideanGeometry.sum_skewEdge_eq_zero_of_isClosedTriSurface`, single-tetrahedron boundary
   bridge via `EuclideanGeometry.tetFaceVertices`, orientation-reversal negation and
   nested-cavity subtraction, and concrete unit-simplex and triangulation examples.

## Main declarations

- **Det & centroid**: `Dynamics.tetDet4x4`, `Dynamics.tetDet4x4_eq_dotProduct_cross`,
  `Dynamics.tetDet4x4_pos_iff_dotProduct_cross_pos`,
  `Dynamics.tetDet4x4_eq_neg_six_signedTetVolume`, `Dynamics.tetDet4x4_add_const`,
  `Dynamics.tetDet4x4_swap_two_three`, `Dynamics.tetSignedVolDet`,
  `Dynamics.tetSignedVolDet_eq_neg_signedTetVolume`, `Dynamics.tetCentroid`,
  `Dynamics.tetCentroid_apply`, `Dynamics.tetCentroid_add_const`, `Dynamics.tetCentroid_comp_perm`.
- **Tonon**: `Dynamics.tononSymmQuadSum`, `Dynamics.tononSymmQuadSum_comm`,
  `Dynamics.tononSymmQuadSum_eq_expanded`, `Dynamics.tononSymmQuadSum_comp_perm`, `Dynamics.tononA`,
  `Dynamics.tononB`, `Dynamics.tononC`, `Dynamics.tononA'`, `Dynamics.tononB'`, `Dynamics.tononC'`,
  `Dynamics.tononA_eq`, `Dynamics.tononB_eq`, `Dynamics.tononC_eq`, `Dynamics.tononA'_eq`,
  `Dynamics.tononB'_eq`, `Dynamics.tononC'_eq`, `Dynamics.tononInertiaMatrix`,
  `Dynamics.tononInertiaMatrix_apply`, `Dynamics.tononInertiaMatrix_apply_eq_symmQuadSum`,
  `Dynamics.tononInertiaMatrix_transpose`, `Dynamics.tononInertiaMatrix_add_vol`,
  `Dynamics.tononInertiaMatrix_smul_vol`, `Dynamics.tononInertiaMatrix_add_rho`,
  `Dynamics.tononInertiaMatrix_smul_rho`, `Dynamics.tononInertiaMatrix_comp_perm`.
- **Simplex integrals**: `Dynamics.det_coordLinear_ne_zero`,
  `Dynamics.setIntegral_closedSimplex_eq_smul`, `Dynamics.setIntegral_closedSimplex_eq`,
  `Dynamics.det_coordLinear_eq_neg_tetDet4x4`, `Dynamics.abs_tetDet4x4_eq_abs_det_coordLinear`,
  `Dynamics.abs_tetSignedVolDet_eq_volume_real`, `Dynamics.abs_signedTetVolume_eq_volume_real`,
  `Dynamics.setIntegral_fullSimplex_coordBarycentric_pow`,
  `Dynamics.setIntegral_fullSimplex_coordBarycentric`,
  `Dynamics.setIntegral_fullSimplex_coordBarycentric_mul`, `Dynamics.setIntegral_closedSimplex_id`,
  `Dynamics.setIntegral_closedSimplex_coord_mul`, `Dynamics.tononInertiaMatrix_eq_integral`.
- **Closed surfaces & cancellation**: `Dynamics.triOriginTet`, `Dynamics.surfaceSignedVolume`,
  `Dynamics.surfaceSignedFirstMoment`, `Dynamics.surfaceSignedInertiaTensor`,
  `Dynamics.surfaceSignedVolume_eq_zero`, `Dynamics.surfaceSignedFirstMoment_eq_zero`,
  `Dynamics.surfaceSignedInertiaTensor_eq_zero`, `Dynamics.surfaceSignedVolume_tetFaces`,
  `Dynamics.surfaceSignedFirstMoment_tetFaces`, `Dynamics.surfaceSignedInertiaTensor_tetFaces`,
  `Dynamics.signedTetVolume_swap_two_three`, `Dynamics.surfaceSignedVolume_map_flip`,
  `Dynamics.surfaceSignedFirstMoment_map_flip`, `Dynamics.surfaceSignedInertiaTensor_map_flip`,
  `Dynamics.isClosedTriSurface_map_flip`, `Dynamics.isClosedTriSurface_append`,
  `Dynamics.surfaceSignedVolume_append_flip`, `Dynamics.surfaceSignedFirstMoment_append_flip`,
  `Dynamics.surfaceSignedInertiaTensor_append_flip`, `Dynamics.surfaceSignedVolume_self_cancel`,
  `Dynamics.surfaceSignedFirstMoment_self_cancel`,
  `Dynamics.surfaceSignedInertiaTensor_self_cancel`.
- **Witnesses**: `Dynamics.witness_unitSimplex_tonon`,
  `Dynamics.witness_closedSurface_origin_indep`, `Dynamics.witness_nonClosedSurface_not_indep`.
-/

@[expose] public section

noncomputable section

namespace Dynamics

open EuclideanGeometry MeasureTheory
open scoped Matrix

/-! ### 1. Homogeneous 4x4 Determinant, Signed Volume, and Centroid -/

section HomogeneousDet

/-- The homogeneous $4 \times 4$ determinant of a tetrahedron with vertices
`a : Fin 4 → Fin 3 → ℝ`, having rows `(x_i, y_i, z_i, 1)`. -/
def tetDet4x4 (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  Matrix.det (Matrix.of fun i j : Fin 4 ↦ if h : j.val < 3 then a i ⟨j.val, h⟩ else 1)

/-- Definitional unfolding of `Dynamics.tetDet4x4`. -/
theorem tetDet4x4_def (a : Fin 4 → Fin 3 → ℝ) :
    tetDet4x4 a =
      Matrix.det (Matrix.of fun i j : Fin 4 ↦ if h : j.val < 3 then a i ⟨j.val, h⟩ else 1) :=
  rfl

private lemma det3_of_fn (u v w : Fin 3 → ℝ) :
    Matrix.det ![u, v, w] = u 0 * v 1 * w 2 - u 0 * v 2 * w 1 - u 1 * v 0 * w 2
      + u 1 * v 2 * w 0 + u 2 * v 0 * w 1 - u 2 * v 1 * w 0 :=
  Matrix.det_fin_three (Matrix.of ![u, v, w])

private lemma fin3_cases {P : Fin 3 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) : ∀ x, P x
  | 0 => h0
  | 1 => h1
  | 2 => h2

private lemma tetDet4x4_expanded (a : Fin 4 → Fin 3 → ℝ) :
    tetDet4x4 a =
      a 0 0 * Matrix.det ![![a 1 1, a 1 2, 1], ![a 2 1, a 2 2, 1], ![a 3 1, a 3 2, 1]]
      - a 0 1 * Matrix.det ![![a 1 0, a 1 2, 1], ![a 2 0, a 2 2, 1], ![a 3 0, a 3 2, 1]]
      + a 0 2 * Matrix.det ![![a 1 0, a 1 1, 1], ![a 2 0, a 2 1, 1], ![a 3 0, a 3 1, 1]]
      - Matrix.det ![![a 1 0, a 1 1, a 1 2], ![a 2 0, a 2 1, a 2 2], ![a 3 0, a 3 1, a 3 2]] := by
  rw [tetDet4x4_def, Matrix.det_succ_row_zero, Fin.sum_univ_four]
  have hsub (j : Fin 4) :=
    Matrix.det_fin_three
      ((Matrix.of fun i k : Fin 4 ↦
        if h : k.val < 3 then a i ⟨k.val, h⟩ else (1 : ℝ)).submatrix Fin.succ j.succAbove)
  rw [hsub 0, hsub 1, hsub 2, hsub 3, det3_of_fn, det3_of_fn, det3_of_fn, det3_of_fn]
  have hs : (1 : Fin 4).succAbove 0 = 0 ∧ (1 : Fin 4).succAbove 1 = 2 ∧
      (1 : Fin 4).succAbove 2 = 3 ∧ (2 : Fin 4).succAbove 0 = 0 ∧
      (2 : Fin 4).succAbove 1 = 1 ∧ (2 : Fin 4).succAbove 2 = 3 ∧
      (3 : Fin 4).succAbove 0 = 0 ∧ (3 : Fin 4).succAbove 1 = 1 ∧
      (3 : Fin 4).succAbove 2 = 2 ∧ Fin.succ (2 : Fin 3) = 3 ∧ ((3 : Fin 4) : ℕ) = 3 :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  simp only [Matrix.submatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one,
    Fin.zero_succAbove, Fin.succ_zero_eq_one, Fin.succ_one_eq_two, hs]
  norm_num [Fin.isValue]
  ring

/-- **Triple-product identity for `tetDet4x4`**: the homogeneous $4 \times 4$ determinant equals
`(a 0 - a 1) ⬝ᵥ ((a 2 - a 1) ⨯₃ (a 3 - a 1))`. In particular, `tetDet4x4 a > 0` precisely when
the outward face normal `(a 2 - a 1) ⨯₃ (a 3 - a 1)` points into the half-space containing
`a 0`. -/
theorem tetDet4x4_eq_dotProduct_cross (a : Fin 4 → Fin 3 → ℝ) :
    tetDet4x4 a = (a 0 - a 1) ⬝ᵥ ((a 2 - a 1) ⨯₃ (a 3 - a 1)) := by
  rw [tetDet4x4_expanded, det3_of_fn, det3_of_fn, det3_of_fn, det3_of_fn]
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Positivity criterion:
`0 < tetDet4x4 a ↔ 0 < (a 0 - a 1) ⬝ᵥ ((a 2 - a 1) ⨯₃ (a 3 - a 1))`. -/
theorem tetDet4x4_pos_iff_dotProduct_cross_pos (a : Fin 4 → Fin 3 → ℝ) :
    0 < tetDet4x4 a ↔ 0 < (a 0 - a 1) ⬝ᵥ ((a 2 - a 1) ⨯₃ (a 3 - a 1)) := by
  rw [tetDet4x4_eq_dotProduct_cross]

/-- Exact relation between `Dynamics.tetDet4x4` and `EuclideanGeometry.signedTetVolume`:
`tetDet4x4 a = -(6 * EuclideanGeometry.signedTetVolume a)`. -/
theorem tetDet4x4_eq_neg_six_signedTetVolume (a : Fin 4 → Fin 3 → ℝ) :
    tetDet4x4 a = -(6 * signedTetVolume a) := by
  rw [tetDet4x4_eq_dotProduct_cross, signedTetVolume_def, det3_of_fn]
  simp only [dotProduct, Fin.sum_univ_three, cross_apply, Pi.sub_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

/-- Translation invariance of `Dynamics.tetDet4x4`. -/
@[simp] theorem tetDet4x4_add_const (a : Fin 4 → Fin 3 → ℝ) (c : Fin 3 → ℝ) :
    tetDet4x4 (fun i ↦ a i + c) = tetDet4x4 a := by
  simp only [tetDet4x4_eq_dotProduct_cross, add_sub_add_right_eq_sub]

/-- Swapping vertices `2` and `3` negates `Dynamics.tetDet4x4`. -/
theorem tetDet4x4_swap_two_three (a : Fin 4 → Fin 3 → ℝ) :
    tetDet4x4 ![a 0, a 1, a 3, a 2] = -tetDet4x4 a := by
  simp only [tetDet4x4_eq_dotProduct_cross, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  rw [← cross_anticomm (a 2 - a 1) (a 3 - a 1), dotProduct_neg]

/-- Signed volume `(1 / 6) * tetDet4x4 a` from the homogeneous $4 \times 4$ determinant. -/
def tetSignedVolDet (a : Fin 4 → Fin 3 → ℝ) : ℝ := (1 / 6 : ℝ) * tetDet4x4 a

/-- Definitional unfolding of `Dynamics.tetSignedVolDet`. -/
theorem tetSignedVolDet_def (a : Fin 4 → Fin 3 → ℝ) :
    tetSignedVolDet a = (1 / 6 : ℝ) * tetDet4x4 a := rfl

/-- Exact sign bridge: `tetSignedVolDet a = -EuclideanGeometry.signedTetVolume a`. -/
theorem tetSignedVolDet_eq_neg_signedTetVolume (a : Fin 4 → Fin 3 → ℝ) :
    tetSignedVolDet a = -signedTetVolume a := by
  rw [tetSignedVolDet_def, tetDet4x4_eq_neg_six_signedTetVolume]; ring

/-- Translation invariance of `Dynamics.tetSignedVolDet`. -/
@[simp] theorem tetSignedVolDet_add_const (a : Fin 4 → Fin 3 → ℝ) (c : Fin 3 → ℝ) :
    tetSignedVolDet (fun i ↦ a i + c) = tetSignedVolDet a := by
  rw [tetSignedVolDet_def, tetDet4x4_add_const, tetSignedVolDet_def]

/-- Swapping vertices `2` and `3` negates `Dynamics.tetSignedVolDet`. -/
theorem tetSignedVolDet_swap_two_three (a : Fin 4 → Fin 3 → ℝ) :
    tetSignedVolDet ![a 0, a 1, a 3, a 2] = -tetSignedVolDet a := by
  rw [tetSignedVolDet_def, tetDet4x4_swap_two_three, tetSignedVolDet_def]; ring

/-- Centroid `(1 / 4) • (a 0 + a 1 + a 2 + a 3)` of a tetrahedron with vertices `a`. -/
def tetCentroid (a : Fin 4 → Fin 3 → ℝ) : Fin 3 → ℝ := (1 / 4 : ℝ) • (a 0 + a 1 + a 2 + a 3)

/-- Definitional unfolding of `Dynamics.tetCentroid`. -/
theorem tetCentroid_def (a : Fin 4 → Fin 3 → ℝ) :
    tetCentroid a = (1 / 4 : ℝ) • (a 0 + a 1 + a 2 + a 3) := rfl

/-- Coordinatewise evaluation of `Dynamics.tetCentroid`. -/
@[simp, grind =] theorem tetCentroid_apply (a : Fin 4 → Fin 3 → ℝ) (k : Fin 3) :
    tetCentroid a k = (1 / 4 : ℝ) * (a 0 k + a 1 k + a 2 k + a 3 k) := rfl

/-- Sum characterization `tetCentroid a = (1 / 4) • ∑ i : Fin 4, a i`. -/
theorem tetCentroid_eq_sum (a : Fin 4 → Fin 3 → ℝ) :
    tetCentroid a = (1 / 4 : ℝ) • ∑ i : Fin 4, a i := by
  rw [tetCentroid_def, Fin.sum_univ_four]

/-- Translation equivariance of `Dynamics.tetCentroid`: translating all vertices by `c` shifts
the centroid by `c`. -/
theorem tetCentroid_add_const (a : Fin 4 → Fin 3 → ℝ) (c : Fin 3 → ℝ) :
    tetCentroid (fun i ↦ a i + c) = tetCentroid a + c := by
  ext k; simp only [tetCentroid_apply, Pi.add_apply]; ring

/-- Permutation invariance of `Dynamics.tetCentroid`. -/
theorem tetCentroid_comp_perm (a : Fin 4 → Fin 3 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    tetCentroid (a ∘ σ) = tetCentroid a := by
  rw [tetCentroid_eq_sum, tetCentroid_eq_sum]
  simp only [Function.comp_apply, Equiv.sum_comp σ a]

end HomogeneousDet

/-! ### 2. Tonon's Exact Vertex Moment and Inertia Formulas -/

section TononInertia

/-- Symmetric bilinear vertex quadratic form
`∑ i, 2 * (u i * v i) + ∑ i, ∑ j ∈ univ.erase i, u i * v j` underlying Tonon's tetrahedral
second-moment formulas. -/
def tononSymmQuadSum (u v : Fin 4 → ℝ) : ℝ :=
  ∑ i : Fin 4, 2 * (u i * v i) + ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, u i * v j

/-- Definitional unfolding of `Dynamics.tononSymmQuadSum`. -/
theorem tononSymmQuadSum_def (u v : Fin 4 → ℝ) :
    tononSymmQuadSum u v =
      ∑ i : Fin 4, 2 * (u i * v i) + ∑ i : Fin 4, ∑ j ∈ Finset.univ.erase i, u i * v j := rfl

/-- Explicit $16$-term expansion of `Dynamics.tononSymmQuadSum`. -/
theorem tononSymmQuadSum_eq_expanded (u v : Fin 4 → ℝ) :
    tononSymmQuadSum u v =
      2 * u 0 * v 0 + u 1 * v 0 + u 2 * v 0 + u 3 * v 0
      + u 0 * v 1 + 2 * u 1 * v 1 + u 2 * v 1 + u 3 * v 1
      + u 0 * v 2 + u 1 * v 2 + 2 * u 2 * v 2 + u 3 * v 2
      + u 0 * v 3 + u 1 * v 3 + u 2 * v 3 + 2 * u 3 * v 3 := by
  rw [tononSymmQuadSum_def, Fin.sum_univ_four]
  have he (i : Fin 4) :
      ∑ j ∈ Finset.univ.erase i, u i * v j = (∑ j : Fin 4, u i * v j) - u i * v i := by
    rw [Finset.sum_erase_eq_sub (Finset.mem_univ i)]
  simp_rw [he, Fin.sum_univ_four]
  ring

/-- Symmetry of `Dynamics.tononSymmQuadSum` in its two arguments. -/
theorem tononSymmQuadSum_comm (u v : Fin 4 → ℝ) :
    tononSymmQuadSum u v = tononSymmQuadSum v u := by
  rw [tononSymmQuadSum_eq_expanded, tononSymmQuadSum_eq_expanded]; ring

/-- Diagonal quadratic expansion of `Dynamics.tononSymmQuadSum u u`. -/
theorem tononSymmQuadSum_self_eq (u : Fin 4 → ℝ) :
    tononSymmQuadSum u u =
      2 * (u 0 ^ 2 + u 0 * u 1 + u 1 ^ 2 + u 0 * u 2 + u 1 * u 2 + u 2 ^ 2
        + u 0 * u 3 + u 1 * u 3 + u 2 * u 3 + u 3 ^ 2) := by
  rw [tononSymmQuadSum_eq_expanded]; ring

/-- Vertex-permutation invariance of `Dynamics.tononSymmQuadSum`. -/
theorem tononSymmQuadSum_comp_perm (u v : Fin 4 → ℝ) (σ : Equiv.Perm (Fin 4)) :
    tononSymmQuadSum (u ∘ σ) (v ∘ σ) = tononSymmQuadSum u v := by
  simp only [tononSymmQuadSum_def, Function.comp_apply]
  rw [Equiv.sum_comp σ fun i ↦ 2 * (u i * v i)]
  congr 1
  rw [← Equiv.sum_comp σ fun i ↦ ∑ j ∈ Finset.univ.erase i, u i * v j]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_bij (fun j _ ↦ σ j) (fun j hj ↦ ?_)
    (fun _ _ _ _ h ↦ σ.injective h) (fun k hk ↦ ⟨σ.symm k, ?_, σ.apply_symm_apply k⟩)
    (fun _ _ ↦ rfl)
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hj ⊢
    exact σ.injective.ne hj
  · simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk ⊢
    exact fun h ↦ hk (by simpa using congrArg σ h)

/-- Tonon's `a` diagonal inertia moment (about the $x$-axis) for signed volume `V` and
vertices `a`. -/
def tononA (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  V * (tononSymmQuadSum (fun i ↦ a i 1) (fun i ↦ a i 1)
    + tononSymmQuadSum (fun i ↦ a i 2) (fun i ↦ a i 2)) / 20

/-- Definitional unfolding of `Dynamics.tononA`. -/
theorem tononA_def (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononA V a = V * (tononSymmQuadSum (fun i ↦ a i 1) (fun i ↦ a i 1)
      + tononSymmQuadSum (fun i ↦ a i 2) (fun i ↦ a i 2)) / 20 := rfl

/-- Tonon's `b` diagonal inertia moment (about the $y$-axis) for signed volume `V` and
vertices `a`. -/
def tononB (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  V * (tononSymmQuadSum (fun i ↦ a i 0) (fun i ↦ a i 0)
    + tononSymmQuadSum (fun i ↦ a i 2) (fun i ↦ a i 2)) / 20

/-- Definitional unfolding of `Dynamics.tononB`. -/
theorem tononB_def (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononB V a = V * (tononSymmQuadSum (fun i ↦ a i 0) (fun i ↦ a i 0)
      + tononSymmQuadSum (fun i ↦ a i 2) (fun i ↦ a i 2)) / 20 := rfl

/-- Tonon's `c` diagonal inertia moment (about the $z$-axis) for signed volume `V` and
vertices `a`. -/
def tononC (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  V * (tononSymmQuadSum (fun i ↦ a i 0) (fun i ↦ a i 0)
    + tononSymmQuadSum (fun i ↦ a i 1) (fun i ↦ a i 1)) / 20

/-- Definitional unfolding of `Dynamics.tononC`. -/
theorem tononC_def (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononC V a = V * (tononSymmQuadSum (fun i ↦ a i 0) (fun i ↦ a i 0)
      + tononSymmQuadSum (fun i ↦ a i 1) (fun i ↦ a i 1)) / 20 := rfl

/-- Tonon's `a'` off-diagonal product moment ($yz$-couple) for signed volume `V` and
vertices `a`. -/
def tononA' (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  V * tononSymmQuadSum (fun i ↦ a i 1) (fun i ↦ a i 2) / 20

/-- Definitional unfolding of `Dynamics.tononA'`. -/
theorem tononA'_def (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononA' V a = V * tononSymmQuadSum (fun i ↦ a i 1) (fun i ↦ a i 2) / 20 := rfl

/-- Tonon's `b'` off-diagonal product moment ($xz$-couple) for signed volume `V` and
vertices `a`. -/
def tononB' (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  V * tononSymmQuadSum (fun i ↦ a i 0) (fun i ↦ a i 2) / 20

/-- Definitional unfolding of `Dynamics.tononB'`. -/
theorem tononB'_def (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononB' V a = V * tononSymmQuadSum (fun i ↦ a i 0) (fun i ↦ a i 2) / 20 := rfl

/-- Tonon's `c'` off-diagonal product moment ($xy$-couple) for signed volume `V` and
vertices `a`. -/
def tononC' (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) : ℝ :=
  V * tononSymmQuadSum (fun i ↦ a i 0) (fun i ↦ a i 1) / 20

/-- Definitional unfolding of `Dynamics.tononC'`. -/
theorem tononC'_def (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononC' V a = V * tononSymmQuadSum (fun i ↦ a i 0) (fun i ↦ a i 1) / 20 := rfl

/-- Explicit expanded vertex-coordinate polynomial formula for `Dynamics.tononA`. -/
theorem tononA_eq (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononA V a = V * (a 0 1 ^ 2 + a 0 1 * a 1 1 + a 1 1 ^ 2 + a 0 1 * a 2 1
      + a 1 1 * a 2 1 + a 2 1 ^ 2 + a 0 1 * a 3 1 + a 1 1 * a 3 1 + a 2 1 * a 3 1 + a 3 1 ^ 2
      + a 0 2 ^ 2 + a 0 2 * a 1 2 + a 1 2 ^ 2 + a 0 2 * a 2 2 + a 1 2 * a 2 2 + a 2 2 ^ 2
      + a 0 2 * a 3 2 + a 1 2 * a 3 2 + a 2 2 * a 3 2 + a 3 2 ^ 2) / 10 := by
  rw [tononA_def, tononSymmQuadSum_self_eq, tononSymmQuadSum_self_eq]; ring

/-- Explicit expanded vertex-coordinate polynomial formula for `Dynamics.tononB`. -/
theorem tononB_eq (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononB V a = V * (a 0 0 ^ 2 + a 0 0 * a 1 0 + a 1 0 ^ 2 + a 0 0 * a 2 0
      + a 1 0 * a 2 0 + a 2 0 ^ 2 + a 0 0 * a 3 0 + a 1 0 * a 3 0 + a 2 0 * a 3 0 + a 3 0 ^ 2
      + a 0 2 ^ 2 + a 0 2 * a 1 2 + a 1 2 ^ 2 + a 0 2 * a 2 2 + a 1 2 * a 2 2 + a 2 2 ^ 2
      + a 0 2 * a 3 2 + a 1 2 * a 3 2 + a 2 2 * a 3 2 + a 3 2 ^ 2) / 10 := by
  rw [tononB_def, tononSymmQuadSum_self_eq, tononSymmQuadSum_self_eq]; ring

/-- Explicit expanded vertex-coordinate polynomial formula for `Dynamics.tononC`. -/
theorem tononC_eq (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononC V a = V * (a 0 0 ^ 2 + a 0 0 * a 1 0 + a 1 0 ^ 2 + a 0 0 * a 2 0
      + a 1 0 * a 2 0 + a 2 0 ^ 2 + a 0 0 * a 3 0 + a 1 0 * a 3 0 + a 2 0 * a 3 0 + a 3 0 ^ 2
      + a 0 1 ^ 2 + a 0 1 * a 1 1 + a 1 1 ^ 2 + a 0 1 * a 2 1 + a 1 1 * a 2 1 + a 2 1 ^ 2
      + a 0 1 * a 3 1 + a 1 1 * a 3 1 + a 2 1 * a 3 1 + a 3 1 ^ 2) / 10 := by
  rw [tononC_def, tononSymmQuadSum_self_eq, tononSymmQuadSum_self_eq]; ring

/-- Explicit expanded vertex-coordinate polynomial formula for `Dynamics.tononA'`. -/
theorem tononA'_eq (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononA' V a = V * (2 * a 0 1 * a 0 2 + a 1 1 * a 0 2 + a 2 1 * a 0 2 + a 3 1 * a 0 2
      + a 0 1 * a 1 2 + 2 * a 1 1 * a 1 2 + a 2 1 * a 1 2 + a 3 1 * a 1 2
      + a 0 1 * a 2 2 + a 1 1 * a 2 2 + 2 * a 2 1 * a 2 2 + a 3 1 * a 2 2
      + a 0 1 * a 3 2 + a 1 1 * a 3 2 + a 2 1 * a 3 2 + 2 * a 3 1 * a 3 2) / 20 := by
  rw [tononA'_def, tononSymmQuadSum_eq_expanded]

/-- Explicit expanded vertex-coordinate polynomial formula for `Dynamics.tononB'`. -/
theorem tononB'_eq (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononB' V a = V * (2 * a 0 0 * a 0 2 + a 1 0 * a 0 2 + a 2 0 * a 0 2 + a 3 0 * a 0 2
      + a 0 0 * a 1 2 + 2 * a 1 0 * a 1 2 + a 2 0 * a 1 2 + a 3 0 * a 1 2
      + a 0 0 * a 2 2 + a 1 0 * a 2 2 + 2 * a 2 0 * a 2 2 + a 3 0 * a 2 2
      + a 0 0 * a 3 2 + a 1 0 * a 3 2 + a 2 0 * a 3 2 + 2 * a 3 0 * a 3 2) / 20 := by
  rw [tononB'_def, tononSymmQuadSum_eq_expanded]

/-- Explicit expanded vertex-coordinate polynomial formula for `Dynamics.tononC'`. -/
theorem tononC'_eq (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononC' V a = V * (2 * a 0 0 * a 0 1 + a 1 0 * a 0 1 + a 2 0 * a 0 1 + a 3 0 * a 0 1
      + a 0 0 * a 1 1 + 2 * a 1 0 * a 1 1 + a 2 0 * a 1 1 + a 3 0 * a 1 1
      + a 0 0 * a 2 1 + a 1 0 * a 2 1 + 2 * a 2 0 * a 2 1 + a 3 0 * a 2 1
      + a 0 0 * a 3 1 + a 1 0 * a 3 1 + a 2 0 * a 3 1 + 2 * a 3 0 * a 3 1) / 20 := by
  rw [tononC'_def, tononSymmQuadSum_eq_expanded]

/-- Tonon's $3 \times 3$ tetrahedral inertia matrix with density `ρ` and signed volume `V` about
the origin, having diagonal `(a, b, c)` and symmetric off-diagonals `(-c', -b')`, `(-c', -a')`,
`(-b', -a')`. -/
def tononInertiaMatrix (ρ V : ℝ) (a : Fin 4 → Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun p q : Fin 3 ↦ match p, q with
    | 0, 0 => ρ * tononA V a
    | 1, 1 => ρ * tononB V a
    | 2, 2 => ρ * tononC V a
    | 0, 1 | 1, 0 => -(ρ * tononC' V a)
    | 0, 2 | 2, 0 => -(ρ * tononB' V a)
    | 1, 2 | 2, 1 => -(ρ * tononA' V a)

/-- Definitional unfolding of `Dynamics.tononInertiaMatrix`. -/
theorem tononInertiaMatrix_def (ρ V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononInertiaMatrix ρ V a = Matrix.of fun p q : Fin 3 ↦ match p, q with
      | 0, 0 => ρ * tononA V a
      | 1, 1 => ρ * tononB V a
      | 2, 2 => ρ * tononC V a
      | 0, 1 | 1, 0 => -(ρ * tononC' V a)
      | 0, 2 | 2, 0 => -(ρ * tononB' V a)
      | 1, 2 | 2, 1 => -(ρ * tononA' V a) := rfl

/-- Entry `(p, q)` of `Dynamics.tononInertiaMatrix`. -/
@[simp, grind =]
theorem tononInertiaMatrix_apply (ρ V : ℝ) (a : Fin 4 → Fin 3 → ℝ) (p q : Fin 3) :
    tononInertiaMatrix ρ V a p q = match p, q with
      | 0, 0 => ρ * tononA V a
      | 1, 1 => ρ * tononB V a
      | 2, 2 => ρ * tononC V a
      | 0, 1 | 1, 0 => -(ρ * tononC' V a)
      | 0, 2 | 2, 0 => -(ρ * tononB' V a)
      | 1, 2 | 2, 1 => -(ρ * tononA' V a) := rfl

/-- Uniform entry formula for `Dynamics.tononInertiaMatrix` in terms of `Dynamics.tononSymmQuadSum`.
-/
theorem tononInertiaMatrix_apply_eq_symmQuadSum (ρ V : ℝ) (a : Fin 4 → Fin 3 → ℝ) (p q : Fin 3) :
    tononInertiaMatrix ρ V a p q =
      ρ * (V * ((if p = q then ∑ k : Fin 3, tononSymmQuadSum (fun i ↦ a i k) (fun i ↦ a i k)
        else 0) - tononSymmQuadSum (fun i ↦ a i p) (fun i ↦ a i q)) / 20) := by
  induction p using fin3_cases <;> induction q using fin3_cases <;>
    simp only [tononInertiaMatrix_apply, Fin.sum_univ_three, tononA_def, tononB_def, tononC_def,
      tononA'_def, tononB'_def, tononC'_def] <;>
    split_ifs with h <;>
    first | exact absurd h (by decide) | ring1 | (rw [tononSymmQuadSum_comm]; ring1)

/-- Symmetry of `Dynamics.tononInertiaMatrix` under transpose. -/
@[simp] theorem tononInertiaMatrix_transpose (ρ V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    (tononInertiaMatrix ρ V a)ᵀ = tononInertiaMatrix ρ V a := by
  ext p q; fin_cases p <;> fin_cases q <;> rfl

/-- `Dynamics.tononInertiaMatrix` is symmetric (`Matrix.IsSymm`). -/
theorem isSymm_tononInertiaMatrix (ρ V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    (tononInertiaMatrix ρ V a).IsSymm := tononInertiaMatrix_transpose ρ V a

/-- `Dynamics.tononInertiaMatrix` vanishes when the signed volume is `0`. -/
@[simp] theorem tononInertiaMatrix_zero_vol (ρ : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononInertiaMatrix ρ 0 a = 0 := by
  ext p q; rw [tononInertiaMatrix_apply_eq_symmQuadSum]; simp

/-- `Dynamics.tononInertiaMatrix` is additive in the signed volume `V`. -/
theorem tononInertiaMatrix_add_vol (ρ V₁ V₂ : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononInertiaMatrix ρ (V₁ + V₂) a =
      tononInertiaMatrix ρ V₁ a + tononInertiaMatrix ρ V₂ a := by
  ext p q; simp only [Matrix.add_apply, tononInertiaMatrix_apply_eq_symmQuadSum]; ring

/-- `Dynamics.tononInertiaMatrix` scales linearly in the signed volume `V`. -/
theorem tononInertiaMatrix_smul_vol (ρ c V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononInertiaMatrix ρ (c * V) a = c • tononInertiaMatrix ρ V a := by
  ext p q; simp only [Matrix.smul_apply, smul_eq_mul, tononInertiaMatrix_apply_eq_symmQuadSum]; ring

/-- Negating the signed volume `V` negates `Dynamics.tononInertiaMatrix`. -/
@[simp] theorem tononInertiaMatrix_neg_vol (ρ V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononInertiaMatrix ρ (-V) a = -tononInertiaMatrix ρ V a := by
  ext p q; simp only [Matrix.neg_apply, tononInertiaMatrix_apply_eq_symmQuadSum]; ring

/-- `Dynamics.tononInertiaMatrix` vanishes when the density `ρ` is `0`. -/
@[simp] theorem tononInertiaMatrix_zero_rho (V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononInertiaMatrix 0 V a = 0 := by
  ext p q; rw [tononInertiaMatrix_apply_eq_symmQuadSum]; simp

/-- `Dynamics.tononInertiaMatrix` is additive in the density `ρ`. -/
theorem tononInertiaMatrix_add_rho (ρ₁ ρ₂ V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononInertiaMatrix (ρ₁ + ρ₂) V a =
      tononInertiaMatrix ρ₁ V a + tononInertiaMatrix ρ₂ V a := by
  ext p q; simp only [Matrix.add_apply, tononInertiaMatrix_apply_eq_symmQuadSum]; ring

/-- `Dynamics.tononInertiaMatrix` scales linearly in the density `ρ`. -/
theorem tononInertiaMatrix_smul_rho (c ρ V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononInertiaMatrix (c * ρ) V a = c • tononInertiaMatrix ρ V a := by
  ext p q; simp only [Matrix.smul_apply, smul_eq_mul, tononInertiaMatrix_apply_eq_symmQuadSum]; ring

/-- Negating the density `ρ` negates `Dynamics.tononInertiaMatrix`. -/
@[simp] theorem tononInertiaMatrix_neg_rho (ρ V : ℝ) (a : Fin 4 → Fin 3 → ℝ) :
    tononInertiaMatrix (-ρ) V a = -tononInertiaMatrix ρ V a := by
  ext p q; simp only [Matrix.neg_apply, tononInertiaMatrix_apply_eq_symmQuadSum]; ring

/-- Vertex-permutation invariance of `Dynamics.tononInertiaMatrix`. -/
theorem tononInertiaMatrix_comp_perm (ρ V : ℝ) (a : Fin 4 → Fin 3 → ℝ)
    (σ : Equiv.Perm (Fin 4)) :
    tononInertiaMatrix ρ V (a ∘ σ) = tononInertiaMatrix ρ V a := by
  have hq (r s : Fin 3) :
      tononSymmQuadSum (fun i ↦ (a ∘ σ) i r) (fun i ↦ (a ∘ σ) i s) =
        tononSymmQuadSum (fun i ↦ a i r) (fun i ↦ a i s) :=
    tononSymmQuadSum_comp_perm (fun i ↦ a i r) (fun i ↦ a i s) σ
  ext p q
  simp only [tononInertiaMatrix_apply_eq_symmQuadSum, hq]

end TononInertia

/-! ### 3. Exact Lebesgue Integral Equivalence on Any Affine 3-Simplex -/

section SimplexIntegrals

open Affine.Simplex TauCeti

/-- For any full-dimensional $n$-simplex `σ` in `EuclideanSpace ℝ (Fin n)`, the edge-vector linear
map `σ.coordLinear` has nonzero determinant. -/
theorem det_coordLinear_ne_zero {n : ℕ} (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n) :
    LinearMap.det σ.coordLinear ≠ 0 :=
  ((LinearMap.isUnit_iff_isUnit_det _).mp ((Module.End.isUnit_iff _).mpr
    ⟨σ.coordLinear_injective,
      LinearMap.injective_iff_surjective.mp σ.coordLinear_injective⟩)).ne_zero

/-- Vector-valued change of variables for Bochner integrals over `σ.closedSimplex` via
`σ.coordMap` on `TauCeti.fullSimplex n`. -/
theorem setIntegral_closedSimplex_eq_smul {n : ℕ} {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (g : EuclideanSpace ℝ (Fin n) → F) :
    ∫ z in σ.closedSimplex, g z =
      |LinearMap.det σ.coordLinear| • ∫ u in fullSimplex n, g (σ.coordMap u) := by
  rw [← σ.image_coordMap_fullSimplex,
    integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_fullSimplex n)
      (fun u _ ↦ (σ.hasFDerivAt_coordMap u).hasFDerivWithinAt) σ.coordMap_injective.injOn g]
  change ∫ u in fullSimplex n, |LinearMap.det σ.coordLinear| • g (σ.coordMap u) = _
  exact integral_smul |LinearMap.det σ.coordLinear| (fun u ↦ g (σ.coordMap u))

/-- Scalar-valued change of variables for Lebesgue integrals over `σ.closedSimplex` via
`σ.coordMap` on `TauCeti.fullSimplex n`. -/
theorem setIntegral_closedSimplex_eq {n : ℕ}
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n)
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ z in σ.closedSimplex, g z =
      |LinearMap.det σ.coordLinear| * ∫ u in fullSimplex n, g (σ.coordMap u) := by
  simpa only [smul_eq_mul] using setIntegral_closedSimplex_eq_smul σ g

/-- Exact determinant identification: for any $3$-simplex `σ` in `ℝ^3`,
`LinearMap.det σ.coordLinear = -tetDet4x4 (fun i ↦ (σ.points i).ofLp)`. -/
theorem det_coordLinear_eq_neg_tetDet4x4 (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    LinearMap.det σ.coordLinear = -tetDet4x4 (fun i ↦ (σ.points i).ofLp) := by
  let b := PiLp.basisFun 2 ℝ (Fin 3)
  rw [← LinearMap.det_toMatrix b, ← Matrix.det_transpose, tetDet4x4_eq_neg_six_signedTetVolume,
    signedTetVolume_def]
  have hmat : (LinearMap.toMatrix b b σ.coordLinear)ᵀ =
      ![fun k ↦ (σ.points 1).ofLp k - (σ.points 0).ofLp k,
        fun k ↦ (σ.points 2).ofLp k - (σ.points 0).ofLp k,
        fun k ↦ (σ.points 3).ofLp k - (σ.points 0).ofLp k] := by
    ext i j
    rw [Matrix.transpose_apply, LinearMap.toMatrix_apply, PiLp.basisFun_apply,
      PiLp.basisFun_repr]
    change (σ.coordLinear (EuclideanSpace.single i (1 : ℝ))).ofLp j = _
    rw [σ.coordLinear_single i 1, one_smul]
    fin_cases i <;> rfl
  rw [hmat, det3_of_fn, det3_of_fn]
  simp only [Pi.sub_apply]
  ring

/-- Absolute determinant identity `|tetDet4x4 (fun i ↦ (σ.points i).ofLp)| =
|LinearMap.det σ.coordLinear|`. -/
theorem abs_tetDet4x4_eq_abs_det_coordLinear
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    |tetDet4x4 (fun i ↦ (σ.points i).ofLp)| = |LinearMap.det σ.coordLinear| := by
  rw [det_coordLinear_eq_neg_tetDet4x4, abs_neg]

/-- Exact volume identity `|tetSignedVolDet (fun i ↦ (σ.points i).ofLp)| =
MeasureTheory.volume.real σ.closedSimplex`. -/
theorem abs_tetSignedVolDet_eq_volume_real
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    |tetSignedVolDet (fun i ↦ (σ.points i).ofLp)| = volume.real σ.closedSimplex := by
  rw [tetSignedVolDet_def, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 6),
    abs_tetDet4x4_eq_abs_det_coordLinear, SimplexSpline.volume_real_closedSimplex]
  norm_num [Nat.factorial]; ring

/-- Exact volume identity `|EuclideanGeometry.signedTetVolume (fun i ↦ (σ.points i).ofLp)| =
MeasureTheory.volume.real σ.closedSimplex`. -/
theorem abs_signedTetVolume_eq_volume_real
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    |signedTetVolume (fun i ↦ (σ.points i).ofLp)| = volume.real σ.closedSimplex := by
  rw [← abs_neg, ← tetSignedVolDet_eq_neg_signedTetVolume]
  exact abs_tetSignedVolDet_eq_volume_real σ

private lemma coordBarycentric_simplexMapAmbient {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin (n + 1)) :
    coordBarycentric (simplexMapAmbient σ x) i = coordBarycentric x (σ.symm i) := by
  have hs (j : Fin n) : simplexMapAmbient σ x j = coordBarycentric x (σ.symm j.succ) := by
    rw [simplexMapAmbient_apply_of_injective σ.injective x (σ.apply_symm_apply j.succ)]
    cases σ.symm j.succ using Fin.cases <;> simp
  cases i using Fin.cases with
  | succ j => rw [coordBarycentric_succ, hs j]
  | zero =>
      rw [coordBarycentric_zero]; simp_rw [hs]
      have hsum : ∑ k : Fin (n + 1), coordBarycentric x (σ.symm k) = 1 := by
        rw [Equiv.sum_comp σ.symm (coordBarycentric x), sum_coordBarycentric]
      rw [Fin.sum_univ_succ] at hsum; linarith

private lemma setIntegral_fullSimplex_perm {n : ℕ} (σ : Equiv.Perm (Fin (n + 1)))
    (g : EuclideanSpace ℝ (Fin n) → ℝ) :
    ∫ x in fullSimplex n, g (simplexMapAmbient σ x) = ∫ x in fullSimplex n, g x :=
  (simplexMapAmbient σ).setIntegral_comp_of_image_eq volume
    (isCompact_fullSimplex n).measure_lt_top.ne (image_simplexMapAmbient_perm σ) g

private lemma continuous_coordBarycentric (n : ℕ) (a : Fin (n + 1)) :
    Continuous (fun x : EuclideanSpace ℝ (Fin n) ↦ coordBarycentric x a) := by
  cases a using Fin.cases with
  | zero =>
      exact continuous_const.sub (continuous_finsetSum _ fun _ _ ↦ PiLp.continuous_apply 2 _ _)
  | succ j => exact PiLp.continuous_apply 2 _ j

private lemma setIntegral_fullSimplex_zero_pow :
    ∀ (p m : ℕ), ∫ x in fullSimplex p, coordBarycentric x 0 ^ m =
      (m.factorial : ℝ) / ((p + m).factorial : ℝ)
  | 0, m => by
      have hvol : volume.real (fullSimplex 0) = 1 := by
        rw [volume_real_fullSimplex, Nat.factorial_zero, Nat.cast_one, inv_one]
      have hfn : (fun x : EuclideanSpace ℝ (Fin 0) ↦ coordBarycentric x 0 ^ m) = fun _ ↦ 1 := by
        ext x; simp [coordBarycentric_zero]
      rw [hfn, setIntegral_const, smul_eq_mul, mul_one, hvol, zero_add,
        div_self (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  | p + 1, m => by
      have hswap : ∫ x in fullSimplex (p + 1), coordBarycentric x 0 ^ m =
          ∫ x in fullSimplex (p + 1), x 0 ^ m := by
        have h := setIntegral_fullSimplex_perm (Equiv.swap (0 : Fin (p + 2)) (Fin.succ 0))
          (fun x ↦ coordBarycentric x 0 ^ m)
        simp_rw [coordBarycentric_simplexMapAmbient, Equiv.symm_swap,
          Equiv.swap_apply_left, coordBarycentric_succ] at h
        exact h.symm
      have hint : IntegrableOn (fun x : EuclideanSpace ℝ (Fin (p + 1)) ↦ x 0 ^ m)
          (fullSimplex (p + 1)) :=
        ((PiLp.continuous_apply 2 _ (0 : Fin (p + 1))).pow m).continuousOn.integrableOn_compact
          (isCompact_fullSimplex (p + 1))
      rw [hswap, setIntegral_fullSimplex_eq_iterated hint (0 : Fin (p + 1)),
        setIntegral_congr_fun (isClosed_coordinateSimplex _).measurableSet fun y hy ↦ by
          have hL : 0 ≤ 1 - ∑ k, y k := sub_nonneg.2 ((mem_coordinateSimplex _ _).1 hy).2
          rw [show (fun t : ℝ ↦ (WithLp.toLp 2
              ((0 : Fin (p + 1)).insertNth (α := fun _ ↦ ℝ) t y) 0) ^ m) = fun t ↦ t ^ m by
              ext; simp, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hL,
            integral_pow, zero_pow (Nat.succ_ne_zero m), sub_zero],
        integral_div, show ∫ y in coordinateSimplex (Fin p), (1 - ∑ k, y k) ^ (m + 1) =
          ∫ x in fullSimplex p, coordBarycentric x 0 ^ (m + 1) by
          simp_rw [coordBarycentric_zero]
          rw [← show WithLp.ofLp ⁻¹' coordinateSimplex (Fin p) = fullSimplex p by ext; simp]
          exact ((PiLp.volume_preserving_ofLp (Fin p)).setIntegral_preimage_emb
            (MeasurableEquiv.toLp 2 (Fin p → ℝ)).symm.measurableEmbedding _ _).symm,
        setIntegral_fullSimplex_zero_pow p (m + 1), show p + (m + 1) = p + 1 + m by omega,
        Nat.factorial_succ m]
      push_cast
      field_simp [Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (p + 1 + m)),
        show (m : ℝ) + 1 ≠ 0 by positivity]

/-- Exact $m$-th moment of any barycentric coordinate `Affine.Simplex.coordBarycentric u i` on
`TauCeti.fullSimplex n`: `m! / (n + m)!`. -/
theorem setIntegral_fullSimplex_coordBarycentric_pow (n m : ℕ) (i : Fin (n + 1)) :
    ∫ u in fullSimplex n, coordBarycentric u i ^ m =
      (m.factorial : ℝ) / ((n + m).factorial : ℝ) := by
  have h := setIntegral_fullSimplex_perm (Equiv.swap (0 : Fin (n + 1)) i)
    (fun u ↦ coordBarycentric u 0 ^ m)
  simp_rw [coordBarycentric_simplexMapAmbient, Equiv.symm_swap, Equiv.swap_apply_left] at h
  exact h.trans (setIntegral_fullSimplex_zero_pow n m)

/-- Exact first moment of each barycentric coordinate on `TauCeti.fullSimplex 3`: `1 / 24`. -/
theorem setIntegral_fullSimplex_coordBarycentric (i : Fin 4) :
    ∫ u in fullSimplex 3, coordBarycentric u i = 1 / 24 := by
  simpa [pow_one, Nat.factorial] using setIntegral_fullSimplex_coordBarycentric_pow 3 1 i

/-- Exact second moment of pairs of barycentric coordinates on `TauCeti.fullSimplex 3`:
`1 / 60` when `i = j` and `1 / 120` when `i ≠ j`. -/
theorem setIntegral_fullSimplex_coordBarycentric_mul (i j : Fin 4) :
    ∫ u in fullSimplex 3, coordBarycentric u i * coordBarycentric u j =
      if i = j then 1 / 60 else 1 / 120 := by
  have hdiag (a : Fin 4) :
      ∫ u in fullSimplex 3, coordBarycentric u a * coordBarycentric u a = 1 / 60 := by
    simp_rw [← sq]
    rw [setIntegral_fullSimplex_coordBarycentric_pow 3 2 a]
    norm_num [Nat.factorial]
  by_cases hij : i = j
  · subst hij; simpa using hdiag i
  · simp only [hij, ↓reduceIte]
    have hint (k : Fin 4) : IntegrableOn (fun u : EuclideanSpace ℝ (Fin 3) ↦
        coordBarycentric u i * coordBarycentric u k) (fullSimplex 3) :=
      ((continuous_coordBarycentric 3 i).mul (continuous_coordBarycentric 3 k)).continuousOn
        |>.integrableOn_compact (isCompact_fullSimplex 3)
    have hsum : ∑ k : Fin 4, ∫ u in fullSimplex 3,
        coordBarycentric u i * coordBarycentric u k = 1 / 24 := by
      rw [← integral_finsetSum _ fun k _ ↦ hint k]
      simp_rw [← Finset.mul_sum, sum_coordBarycentric, mul_one]
      exact setIntegral_fullSimplex_coordBarycentric i
    have hsplit : ∑ k : Fin 4, ∫ u in fullSimplex 3,
        coordBarycentric u i * coordBarycentric u k =
        1 / 60 + 3 * ∫ u in fullSimplex 3, coordBarycentric u i * coordBarycentric u j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), hdiag i,
        Finset.sum_congr rfl fun k hk ↦ by
          have h := setIntegral_fullSimplex_perm (Equiv.swap j k)
            (fun u ↦ coordBarycentric u i * coordBarycentric u j)
          simp_rw [coordBarycentric_simplexMapAmbient] at h
          simpa [Equiv.swap_apply_of_ne_of_ne hij (Finset.ne_of_mem_erase hk).symm] using h,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      norm_num
    linarith

/-- Exact first moment (center-of-mass integral) over any $3$-simplex `σ` in `ℝ^3`. -/
theorem setIntegral_closedSimplex_id (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    ∫ x in σ.closedSimplex, x =
      volume.real σ.closedSimplex • WithLp.toLp 2 (tetCentroid fun i ↦ (σ.points i).ofLp) := by
  rw [show (∫ x in σ.closedSimplex, x) = ∫ x in σ.closedSimplex, id x from rfl,
    setIntegral_closedSimplex_eq_smul σ id]
  have hint (i : Fin 4) : IntegrableOn (fun u : EuclideanSpace ℝ (Fin 3) ↦
      coordBarycentric u i • σ.points i) (fullSimplex 3) :=
    ((continuous_coordBarycentric 3 i).smul continuous_const).continuousOn.integrableOn_compact
      (isCompact_fullSimplex 3)
  have hmap : ∫ u in fullSimplex 3, σ.coordMap u =
      ∑ i : Fin 4, (1 / 24 : ℝ) • σ.points i := by
    simp_rw [σ.coordMap_eq_sum_coordBarycentric]
    rw [integral_finsetSum _ fun i _ ↦ hint i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_smul_const, setIntegral_fullSimplex_coordBarycentric i]
  simp only [id_eq, hmap]
  have hvol : |LinearMap.det σ.coordLinear| = 6 * volume.real σ.closedSimplex := by
    rw [SimplexSpline.volume_real_closedSimplex]; norm_num [Nat.factorial]; ring
  rw [hvol, ← Finset.smul_sum, smul_smul]
  ext k
  simp only [PiLp.smul_apply, smul_eq_mul, Fin.sum_univ_four, PiLp.add_apply, tetCentroid_apply]
  ring

/-- Exact coordinatewise second moment `∫ x in σ.closedSimplex, x p * x q` over any
$3$-simplex `σ` in `ℝ^3`, expressed via `Dynamics.tononSymmQuadSum`. -/
theorem setIntegral_closedSimplex_coord_mul
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) (p q : Fin 3) :
    ∫ x in σ.closedSimplex, x p * x q =
      volume.real σ.closedSimplex *
        tononSymmQuadSum (fun i ↦ σ.points i p) (fun i ↦ σ.points i q) / 20 := by
  rw [setIntegral_closedSimplex_eq σ (fun x ↦ x p * x q)]
  have hint (i j : Fin 4) : IntegrableOn (fun u : EuclideanSpace ℝ (Fin 3) ↦
      (coordBarycentric u i * coordBarycentric u j) * (σ.points i p * σ.points j q))
      (fullSimplex 3) :=
    (((continuous_coordBarycentric 3 i).mul (continuous_coordBarycentric 3 j)).mul
      continuous_const).continuousOn.integrableOn_compact (isCompact_fullSimplex 3)
  have hexp : ∫ u in fullSimplex 3, σ.coordMap u p * σ.coordMap u q =
      ∑ i : Fin 4, ∑ j : Fin 4,
        (∫ u in fullSimplex 3, coordBarycentric u i * coordBarycentric u j) *
          (σ.points i p * σ.points j q) := by
    have heval (u : EuclideanSpace ℝ (Fin 3)) (r : Fin 3) :
        σ.coordMap u r = ∑ i : Fin 4, coordBarycentric u i * (σ.points i).ofLp r := by
      rw [σ.coordMap_eq_sum_coordBarycentric, Fin.sum_univ_four, Fin.sum_univ_four]
      simp [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hfun : (fun u : EuclideanSpace ℝ (Fin 3) ↦ σ.coordMap u p * σ.coordMap u q) =
        fun u ↦ ∑ i : Fin 4, ∑ j : Fin 4,
          (coordBarycentric u i * coordBarycentric u j) * (σ.points i p * σ.points j q) := by
      ext u
      rw [heval u p, heval u q, Fin.sum_univ_four, Fin.sum_univ_four]
      simp_rw [Fin.sum_univ_four]; ring
    rw [hfun, integral_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint i j]
    refine Finset.sum_congr rfl fun j _ ↦ by rw [integral_mul_const]
  rw [hexp]
  simp_rw [setIntegral_fullSimplex_coordBarycentric_mul]
  have hsum : ∑ i : Fin 4, ∑ j : Fin 4,
      (if i = j then (1 / 60 : ℝ) else 1 / 120) * (σ.points i p * σ.points j q) =
      tononSymmQuadSum (fun i ↦ σ.points i p) (fun i ↦ σ.points i q) / 120 := by
    rw [tononSymmQuadSum_eq_expanded, Fin.sum_univ_four]
    simp_rw [Fin.sum_univ_four]
    norm_num; ring
  have hvol : |LinearMap.det σ.coordLinear| = 6 * volume.real σ.closedSimplex := by
    rw [SimplexSpline.volume_real_closedSimplex]; norm_num [Nat.factorial]; ring
  rw [hsum, hvol]; ring

/-- **Exact Inertia Integral Equivalence**: for any affine $3$-simplex `σ` in `ℝ^3` and density `ρ`,
`tononInertiaMatrix ρ (volume.real σ.closedSimplex) (fun i ↦ (σ.points i).ofLp)` equals the exact
Lebesgue inertia integral over `σ.closedSimplex`. -/
theorem tononInertiaMatrix_eq_integral (ρ : ℝ)
    (σ : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin 3)) 3) :
    tononInertiaMatrix ρ (volume.real σ.closedSimplex) (fun i ↦ (σ.points i).ofLp) =
      Matrix.of fun p q : Fin 3 ↦
        ρ * ∫ x in σ.closedSimplex, (if p = q then ‖x‖ ^ 2 else 0) - x p * x q := by
  ext p q
  rw [Matrix.of_apply, tononInertiaMatrix_apply_eq_symmQuadSum]
  have hcoord_int (r s : Fin 3) :
      IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ x r * x s) σ.closedSimplex :=
    ((PiLp.continuous_apply 2 _ r).mul (PiLp.continuous_apply 2 _ s)).continuousOn
      |>.integrableOn_compact σ.isCompact_closedSimplex
  have hnorm_int : IntegrableOn (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) σ.closedSimplex :=
    (continuous_norm.pow 2).continuousOn.integrableOn_compact σ.isCompact_closedSimplex
  have hnorm_eq : (fun x : EuclideanSpace ℝ (Fin 3) ↦ ‖x‖ ^ 2) =
      fun x ↦ ∑ k : Fin 3, x k * x k := by
    ext x
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs, sq]
  have hI_norm : ∫ x in σ.closedSimplex, ‖x‖ ^ 2 =
      ∑ k : Fin 3, ∫ x in σ.closedSimplex, x k * x k := by
    rw [hnorm_eq, integral_finsetSum _ fun k _ ↦ hcoord_int k k]
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, integral_sub hnorm_int (hcoord_int p p), hI_norm,
      setIntegral_closedSimplex_coord_mul]
    simp only [← Finset.mul_sum, ← Finset.sum_div]
    ring
  · simp only [hpq, ↓reduceIte, zero_sub, integral_neg,
      setIntegral_closedSimplex_coord_mul]
    ring

end SimplexIntegrals

/-! ### 4. Closed Triangulated Surface Origin-Independence and Signed Cancellation -/

section ClosedSurface

/-- Tetrahedron formed by joining an apex `O` to the vertices `(pos (f 0), pos (f 1), pos (f 2))`
of a triangular face `f`. -/
def triOriginTet {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) (f : Fin 3 → ι) :
    Fin 4 → Fin 3 → ℝ := ![O, pos (f 0), pos (f 1), pos (f 2)]

/-- Definitional unfolding of `Dynamics.triOriginTet`. -/
theorem triOriginTet_def {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) (f : Fin 3 → ι) :
    triOriginTet pos O f = ![O, pos (f 0), pos (f 1), pos (f 2)] := rfl

/-- Zeroth vertex of `triOriginTet pos O f` is the apex `O`. -/
@[simp, grind =] theorem triOriginTet_zero {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ)
    (f : Fin 3 → ι) : triOriginTet pos O f 0 = O := rfl

/-- First vertex of `triOriginTet pos O f` is `pos (f 0)`. -/
@[simp, grind =] theorem triOriginTet_one {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ)
    (f : Fin 3 → ι) : triOriginTet pos O f 1 = pos (f 0) := rfl

/-- Second vertex of `triOriginTet pos O f` is `pos (f 1)`. -/
@[simp, grind =] theorem triOriginTet_two {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ)
    (f : Fin 3 → ι) : triOriginTet pos O f 2 = pos (f 1) := rfl

/-- Third vertex of `triOriginTet pos O f` is `pos (f 2)`. -/
@[simp, grind =] theorem triOriginTet_three {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ)
    (f : Fin 3 → ι) : triOriginTet pos O f 3 = pos (f 2) := rfl

/-- Total signed volume enclosed by a triangulated surface `faces` with vertex positions `pos`
computed by summing `EuclideanGeometry.signedTetVolume` over cones from apex `O`. -/
def surfaceSignedVolume {ι : Type*} (faces : List (Fin 3 → ι)) (pos : ι → Fin 3 → ℝ)
    (O : Fin 3 → ℝ) : ℝ :=
  (faces.map fun f ↦ signedTetVolume (triOriginTet pos O f)).sum

/-- Definitional unfolding of `Dynamics.surfaceSignedVolume`. -/
theorem surfaceSignedVolume_def {ι : Type*} (faces : List (Fin 3 → ι)) (pos : ι → Fin 3 → ℝ)
    (O : Fin 3 → ℝ) :
    surfaceSignedVolume faces pos O =
      (faces.map fun f ↦ signedTetVolume (triOriginTet pos O f)).sum := rfl

/-- Bridge from `surfaceSignedVolume` to negated `tetSignedVolDet`. -/
theorem surfaceSignedVolume_eq_neg_tetSignedVolDet {ι : Type*} (faces : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedVolume faces pos O =
      -(faces.map fun f ↦ tetSignedVolDet (triOriginTet pos O f)).sum := by
  induction faces with
  | nil => simp [surfaceSignedVolume_def]
  | cons f fs ih =>
    simp only [surfaceSignedVolume_def, List.map_cons, List.sum_cons] at ih ⊢
    rw [← neg_eq_iff_eq_neg.mpr (tetSignedVolDet_eq_neg_signedTetVolume (triOriginTet pos O f)), ih]
    ring

/-- At `O = 0`, `surfaceSignedVolume` coincides with the sum of `signedTriOriginVol (pos ∘ f)`. -/
theorem surfaceSignedVolume_at_zero_eq_signedTriOriginVol {ι : Type*}
    (faces : List (Fin 3 → ι)) (pos : ι → Fin 3 → ℝ) :
    surfaceSignedVolume faces pos 0 =
      (faces.map fun f ↦ signedTriOriginVol (pos ∘ f)).sum := by
  rw [surfaceSignedVolume_def]; congr 1
  refine List.map_congr_left fun f _ ↦ ?_
  rw [signedTetVolume_def, signedTriOriginVol_def]; simp

/-- Total signed first moment `∑_f V_f • c_f` of a triangulated surface `faces` computed from
apex `O`. -/
def surfaceSignedFirstMoment {ι : Type*} (faces : List (Fin 3 → ι)) (pos : ι → Fin 3 → ℝ)
    (O : Fin 3 → ℝ) : Fin 3 → ℝ :=
  (faces.map fun f ↦
    signedTetVolume (triOriginTet pos O f) • tetCentroid (triOriginTet pos O f)).sum

/-- Definitional unfolding of `Dynamics.surfaceSignedFirstMoment`. -/
theorem surfaceSignedFirstMoment_def {ι : Type*} (faces : List (Fin 3 → ι)) (pos : ι → Fin 3 → ℝ)
    (O : Fin 3 → ℝ) :
    surfaceSignedFirstMoment faces pos O =
      (faces.map fun f ↦
        signedTetVolume (triOriginTet pos O f) • tetCentroid (triOriginTet pos O f)).sum := rfl

/-- Total signed Tonon inertia tensor of a triangulated surface `faces` with uniform density `ρ`,
vertex positions `pos`, and apex `O`. -/
def surfaceSignedInertiaTensor {ι : Type*} (ρ : ℝ) (faces : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (faces.map fun f ↦
    tononInertiaMatrix ρ (signedTetVolume (triOriginTet pos O f)) (triOriginTet pos O f)).sum

/-- Definitional unfolding of `Dynamics.surfaceSignedInertiaTensor`. -/
theorem surfaceSignedInertiaTensor_def {ι : Type*} (ρ : ℝ) (faces : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedInertiaTensor ρ faces pos O =
      (faces.map fun f ↦
        tononInertiaMatrix ρ (signedTetVolume (triOriginTet pos O f)) (triOriginTet pos O f)).sum :=
  rfl

/-- `surfaceSignedVolume` of the empty face list is `0`. -/
@[simp] theorem surfaceSignedVolume_nil {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedVolume [] pos O = 0 := rfl

/-- `surfaceSignedFirstMoment` of the empty face list is `0`. -/
@[simp] theorem surfaceSignedFirstMoment_nil {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedFirstMoment [] pos O = 0 := rfl

/-- `surfaceSignedInertiaTensor` of the empty face list is `0`. -/
@[simp] theorem surfaceSignedInertiaTensor_nil {ι : Type*} (ρ : ℝ) (pos : ι → Fin 3 → ℝ)
    (O : Fin 3 → ℝ) : surfaceSignedInertiaTensor ρ [] pos O = 0 := rfl

/-- Additivity of `Dynamics.surfaceSignedVolume` under face-list concatenation. -/
theorem surfaceSignedVolume_append {ι : Type*} (f₁ f₂ : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedVolume (f₁ ++ f₂) pos O =
      surfaceSignedVolume f₁ pos O + surfaceSignedVolume f₂ pos O := by
  simp [surfaceSignedVolume_def]

/-- Additivity of `Dynamics.surfaceSignedFirstMoment` under face-list concatenation. -/
theorem surfaceSignedFirstMoment_append {ι : Type*} (f₁ f₂ : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedFirstMoment (f₁ ++ f₂) pos O =
      surfaceSignedFirstMoment f₁ pos O + surfaceSignedFirstMoment f₂ pos O := by
  simp [surfaceSignedFirstMoment_def]

/-- Additivity of `Dynamics.surfaceSignedInertiaTensor` under face-list concatenation. -/
theorem surfaceSignedInertiaTensor_append {ι : Type*} (ρ : ℝ) (f₁ f₂ : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedInertiaTensor ρ (f₁ ++ f₂) pos O =
      surfaceSignedInertiaTensor ρ f₁ pos O + surfaceSignedInertiaTensor ρ f₂ pos O := by
  simp [surfaceSignedInertiaTensor_def]

/-- Symmetry of `Dynamics.surfaceSignedInertiaTensor` under transpose. -/
@[simp]
theorem surfaceSignedInertiaTensor_transpose {ι : Type*} (ρ : ℝ) (faces : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    (surfaceSignedInertiaTensor ρ faces pos O)ᵀ = surfaceSignedInertiaTensor ρ faces pos O := by
  induction faces with
  | nil => simp
  | cons f fs ih =>
    simp only [surfaceSignedInertiaTensor_def, List.map_cons, List.sum_cons,
      Matrix.transpose_add, tononInertiaMatrix_transpose] at ih ⊢
    rw [ih]

private lemma list_sum_map_sub {α G : Type*} [AddCommGroup G] (l : List α) (f g : α → G) :
    (l.map f).sum - (l.map g).sum = (l.map fun x ↦ f x - g x).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ← ih]; abel

private lemma list_sum_map_neg {α G : Type*} [AddCommGroup G] (l : List α) (f : α → G) :
    (l.map fun x ↦ -f x).sum = -(l.map f).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons, List.sum_cons, ih, neg_add]

private lemma det_sub_const_eq (a b c O : Fin 3 → ℝ) :
    Matrix.det ![a - O, b - O, c - O] - Matrix.det ![a, b, c] =
      -(O ⬝ᵥ (a ⨯₃ b) + O ⬝ᵥ (b ⨯₃ c) + O ⬝ᵥ (c ⨯₃ a)) := by
  rw [det3_of_fn, det3_of_fn]
  simp only [Pi.sub_apply, dotProduct, Fin.sum_univ_three, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  ring

private lemma det_mul_coord (a b c O : Fin 3 → ℝ) (r : Fin 3) :
    Matrix.det ![a, b, c] * O r =
      a r * (O ⬝ᵥ (b ⨯₃ c)) + b r * (O ⬝ᵥ (c ⨯₃ a)) + c r * (O ⬝ᵥ (a ⨯₃ b)) := by
  rw [det3_of_fn]
  simp only [dotProduct, Fin.sum_univ_three, cross_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  induction r using fin3_cases <;> ring

private def volEdgeFn {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) (a b : ι) : ℝ :=
  -(1 / 6 : ℝ) * (O ⬝ᵥ (pos a ⨯₃ pos b))

private lemma volEdgeFn_skew {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) (a b : ι) :
    volEdgeFn pos O a b = -volEdgeFn pos O b a := by
  dsimp [volEdgeFn]; rw [← cross_anticomm (pos a) (pos b), dotProduct_neg]; ring

/-- **Origin-Invariance of Closed-Surface Signed Volume**: on any closed oriented triangulated
surface `EuclideanGeometry.IsClosedTriSurface faces`, `surfaceSignedVolume faces pos O` is
independent of the apex `O` and equals `surfaceSignedVolume faces pos 0`. -/
theorem surfaceSignedVolume_eq_zero {ι : Type*} [DecidableEq ι]
    {faces : List (Fin 3 → ι)} (hclosed : IsClosedTriSurface faces)
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedVolume faces pos O = surfaceSignedVolume faces pos 0 := by
  apply sub_eq_zero.mp
  rw [surfaceSignedVolume_def, surfaceSignedVolume_def, list_sum_map_sub]
  have hface (f : Fin 3 → ι) :
      signedTetVolume (triOriginTet pos O f) - signedTetVolume (triOriginTet pos 0 f) =
        volEdgeFn pos O (f 0) (f 1) + volEdgeFn pos O (f 1) (f 2)
          + volEdgeFn pos O (f 2) (f 0) := by
    rw [signedTetVolume_def, signedTetVolume_def]
    simp only [triOriginTet_def, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      sub_zero]
    have hd := det_sub_const_eq (pos (f 0)) (pos (f 1)) (pos (f 2)) O
    dsimp [volEdgeFn]
    linarith
  simp_rw [hface]
  exact sum_skewEdge_eq_zero_of_isClosedTriSurface hclosed (volEdgeFn pos O)
    (volEdgeFn_skew pos O)

/-- Apex-`O` independence of `Dynamics.surfaceSignedVolume` for arbitrary pairs `(O₁, O₂)`. -/
theorem surfaceSignedVolume_eq {ι : Type*} [DecidableEq ι]
    {faces : List (Fin 3 → ι)} (hclosed : IsClosedTriSurface faces)
    (pos : ι → Fin 3 → ℝ) (O₁ O₂ : Fin 3 → ℝ) :
    surfaceSignedVolume faces pos O₁ = surfaceSignedVolume faces pos O₂ :=
  (surfaceSignedVolume_eq_zero hclosed pos O₁).trans
    (surfaceSignedVolume_eq_zero hclosed pos O₂).symm

private def firstMomentEdgeFn {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) (a b : ι) :
    Fin 3 → ℝ :=
  (-(1 / 24 : ℝ) * (O ⬝ᵥ (pos a ⨯₃ pos b))) • (pos a + pos b + O)

private lemma firstMomentEdgeFn_skew {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ)
    (a b : ι) : firstMomentEdgeFn pos O a b = -firstMomentEdgeFn pos O b a := by
  dsimp [firstMomentEdgeFn]
  rw [← cross_anticomm (pos a) (pos b), dotProduct_neg]
  ext r; simp only [Pi.neg_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul]; ring

/-- **Origin-Invariance of Closed-Surface Signed First Moment**: on any closed oriented
triangulated surface `EuclideanGeometry.IsClosedTriSurface faces`,
`surfaceSignedFirstMoment faces pos O` is independent of the apex `O` and equals
`surfaceSignedFirstMoment faces pos 0`. -/
theorem surfaceSignedFirstMoment_eq_zero {ι : Type*} [DecidableEq ι]
    {faces : List (Fin 3 → ι)} (hclosed : IsClosedTriSurface faces)
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedFirstMoment faces pos O = surfaceSignedFirstMoment faces pos 0 := by
  apply sub_eq_zero.mp
  rw [surfaceSignedFirstMoment_def, surfaceSignedFirstMoment_def, list_sum_map_sub]
  have hface (f : Fin 3 → ι) :
      signedTetVolume (triOriginTet pos O f) • tetCentroid (triOriginTet pos O f) -
        signedTetVolume (triOriginTet pos 0 f) • tetCentroid (triOriginTet pos 0 f) =
        firstMomentEdgeFn pos O (f 0) (f 1) + firstMomentEdgeFn pos O (f 1) (f 2)
          + firstMomentEdgeFn pos O (f 2) (f 0) := by
    ext r
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, signedTetVolume_def,
      tetCentroid_apply, triOriginTet_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, sub_zero, Pi.zero_apply, zero_add, firstMomentEdgeFn]
    have hd := det_sub_const_eq (pos (f 0)) (pos (f 1)) (pos (f 2)) O
    have hdetO := det_mul_coord (pos (f 0)) (pos (f 1)) (pos (f 2)) O r
    set D0 := Matrix.det ![pos (f 0), pos (f 1), pos (f 2)]
    set DO := Matrix.det ![pos (f 0) - O, pos (f 1) - O, pos (f 2) - O]
    set c01 := O ⬝ᵥ (pos (f 0) ⨯₃ pos (f 1))
    set c12 := O ⬝ᵥ (pos (f 1) ⨯₃ pos (f 2))
    set c20 := O ⬝ᵥ (pos (f 2) ⨯₃ pos (f 0))
    have hDO : DO = D0 - (c01 + c12 + c20) := by linarith [hd]
    have hmul : D0 * O r = pos (f 0) r * c12 + pos (f 1) r * c20 + pos (f 2) r * c01 := hdetO
    rw [hDO]
    linear_combination (1 / 24 : ℝ) * hmul
  simp_rw [hface]
  exact sum_skewEdge_eq_zero_of_isClosedTriSurface hclosed (firstMomentEdgeFn pos O)
    (firstMomentEdgeFn_skew pos O)

/-- Apex-`O` independence of `Dynamics.surfaceSignedFirstMoment` for arbitrary `(O₁, O₂)`. -/
theorem surfaceSignedFirstMoment_eq {ι : Type*} [DecidableEq ι]
    {faces : List (Fin 3 → ι)} (hclosed : IsClosedTriSurface faces)
    (pos : ι → Fin 3 → ℝ) (O₁ O₂ : Fin 3 → ℝ) :
    surfaceSignedFirstMoment faces pos O₁ = surfaceSignedFirstMoment faces pos O₂ :=
  (surfaceSignedFirstMoment_eq_zero hclosed pos O₁).trans
    (surfaceSignedFirstMoment_eq_zero hclosed pos O₂).symm

private def quadMomentEdge (O u v : Fin 3 → ℝ) (r s : Fin 3) : ℝ :=
  -(O ⬝ᵥ (u ⨯₃ v)) *
    (2 * u r * u s + 2 * v r * v s + u r * v s + v r * u s
      + O r * (u s + v s + O s) + O s * (u r + v r + O r))

private lemma quadMomentEdge_skew (O u v : Fin 3 → ℝ) (r s : Fin 3) :
    quadMomentEdge O u v r s = -quadMomentEdge O v u r s := by
  dsimp [quadMomentEdge]
  rw [← cross_anticomm u v, dotProduct_neg]; ring

private lemma quadMoment_face_diff (O p₀ p₁ p₂ : Fin 3 → ℝ) (r s : Fin 3) :
    Matrix.det ![p₀ - O, p₁ - O, p₂ - O] *
        tononSymmQuadSum ![O r, p₀ r, p₁ r, p₂ r] ![O s, p₀ s, p₁ s, p₂ s] -
      Matrix.det ![p₀, p₁, p₂] *
        tononSymmQuadSum ![0, p₀ r, p₁ r, p₂ r] ![0, p₀ s, p₁ s, p₂ s] =
      quadMomentEdge O p₀ p₁ r s + quadMomentEdge O p₁ p₂ r s + quadMomentEdge O p₂ p₀ r s := by
  have hd := det_sub_const_eq p₀ p₁ p₂ O
  have hOr := det_mul_coord p₀ p₁ p₂ O r
  have hOs := det_mul_coord p₀ p₁ p₂ O s
  rw [tononSymmQuadSum_eq_expanded, tononSymmQuadSum_eq_expanded]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, quadMomentEdge]
  set D0 := Matrix.det ![p₀, p₁, p₂]
  set DO := Matrix.det ![p₀ - O, p₁ - O, p₂ - O]
  set c01 := O ⬝ᵥ (p₀ ⨯₃ p₁)
  set c12 := O ⬝ᵥ (p₁ ⨯₃ p₂)
  set c20 := O ⬝ᵥ (p₂ ⨯₃ p₀)
  have hDO : DO = D0 - (c01 + c12 + c20) := by linarith [hd]
  have hmul_r : D0 * O r = p₀ r * c12 + p₁ r * c20 + p₂ r * c01 := hOr
  have hmul_s : D0 * O s = p₀ s * c12 + p₁ s * c20 + p₂ s * c01 := hOs
  rw [hDO]
  linear_combination
    (O s + p₀ s + p₁ s + p₂ s) * hmul_r + (O r + p₀ r + p₁ r + p₂ r) * hmul_s

private def inertiaEdgeFn {ι : Type*} (ρ : ℝ) (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ)
    (a b : ι) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun p q : Fin 3 ↦
    ρ * ((if p = q then ∑ k : Fin 3, quadMomentEdge O (pos a) (pos b) k k else 0) -
      quadMomentEdge O (pos a) (pos b) p q) / 120

private lemma inertiaEdgeFn_skew {ι : Type*} (ρ : ℝ) (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ)
    (a b : ι) : inertiaEdgeFn ρ pos O a b = -inertiaEdgeFn ρ pos O b a := by
  ext p q
  simp only [inertiaEdgeFn, Matrix.of_apply, Matrix.neg_apply]
  simp_rw [quadMomentEdge_skew O (pos a) (pos b)]
  split_ifs <;> simp [Finset.sum_neg_distrib] <;> ring

/-- **Origin-Invariance of Closed-Surface Signed Inertia Tensor**: on any closed oriented
triangulated surface `EuclideanGeometry.IsClosedTriSurface faces`,
`surfaceSignedInertiaTensor ρ faces pos O` is independent of the apex `O` and equals
`surfaceSignedInertiaTensor ρ faces pos 0`. -/
theorem surfaceSignedInertiaTensor_eq_zero {ι : Type*} [DecidableEq ι]
    {faces : List (Fin 3 → ι)} (hclosed : IsClosedTriSurface faces)
    (ρ : ℝ) (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedInertiaTensor ρ faces pos O = surfaceSignedInertiaTensor ρ faces pos 0 := by
  apply sub_eq_zero.mp
  rw [surfaceSignedInertiaTensor_def, surfaceSignedInertiaTensor_def, list_sum_map_sub]
  have hface (f : Fin 3 → ι) :
      tononInertiaMatrix ρ (signedTetVolume (triOriginTet pos O f)) (triOriginTet pos O f) -
        tononInertiaMatrix ρ (signedTetVolume (triOriginTet pos 0 f)) (triOriginTet pos 0 f) =
        inertiaEdgeFn ρ pos O (f 0) (f 1) + inertiaEdgeFn ρ pos O (f 1) (f 2)
          + inertiaEdgeFn ρ pos O (f 2) (f 0) := by
    ext p q
    simp only [Matrix.sub_apply, Matrix.add_apply, tononInertiaMatrix_apply_eq_symmQuadSum,
      signedTetVolume_def, inertiaEdgeFn, Matrix.of_apply]
    have hq (r s : Fin 3) :
        Matrix.det ![pos (f 0) - O, pos (f 1) - O, pos (f 2) - O] *
            tononSymmQuadSum (fun i ↦ triOriginTet pos O f i r)
              (fun i ↦ triOriginTet pos O f i s) -
          Matrix.det ![pos (f 0), pos (f 1), pos (f 2)] *
            tononSymmQuadSum (fun i ↦ triOriginTet pos 0 f i r)
              (fun i ↦ triOriginTet pos 0 f i s) =
          quadMomentEdge O (pos (f 0)) (pos (f 1)) r s +
            quadMomentEdge O (pos (f 1)) (pos (f 2)) r s +
            quadMomentEdge O (pos (f 2)) (pos (f 0)) r s := by
      have hvec (x : Fin 3 → ℝ) (t : Fin 3) :
          (fun i : Fin 4 ↦ triOriginTet pos x f i t) =
            ![x t, pos (f 0) t, pos (f 1) t, pos (f 2) t] := by
        ext i; fin_cases i <;> rfl
      rw [hvec O r, hvec O s, hvec 0 r, hvec 0 s]
      simpa using quadMoment_face_diff O (pos (f 0)) (pos (f 1)) (pos (f 2)) r s
    have hdetO :
        ![triOriginTet pos O f 1 - triOriginTet pos O f 0,
          triOriginTet pos O f 2 - triOriginTet pos O f 0,
          triOriginTet pos O f 3 - triOriginTet pos O f 0] =
        ![pos (f 0) - O, pos (f 1) - O, pos (f 2) - O] := by
      ext i k; fin_cases i <;> rfl
    have hdet0 :
        ![triOriginTet pos 0 f 1 - triOriginTet pos 0 f 0,
          triOriginTet pos 0 f 2 - triOriginTet pos 0 f 0,
          triOriginTet pos 0 f 3 - triOriginTet pos 0 f 0] =
        ![pos (f 0), pos (f 1), pos (f 2)] := by
      ext i k; fin_cases i <;> simp
    rw [hdetO, hdet0]
    by_cases hpq : p = q
    · subst hpq
      simp only [↓reduceIte, Fin.sum_univ_three]
      linear_combination (ρ / 120 : ℝ) *
        (hq 0 0 + hq 1 1 + hq 2 2 - hq p p)
    · simp only [hpq, ↓reduceIte, zero_sub]
      linear_combination -(ρ / 120 : ℝ) * hq p q
  simp_rw [hface]
  exact sum_skewEdge_eq_zero_of_isClosedTriSurface hclosed (inertiaEdgeFn ρ pos O)
    (inertiaEdgeFn_skew ρ pos O)

/-- Apex-`O` independence of `Dynamics.surfaceSignedInertiaTensor` for arbitrary `(O₁, O₂)`. -/
theorem surfaceSignedInertiaTensor_eq {ι : Type*} [DecidableEq ι]
    {faces : List (Fin 3 → ι)} (hclosed : IsClosedTriSurface faces)
    (ρ : ℝ) (pos : ι → Fin 3 → ℝ) (O₁ O₂ : Fin 3 → ℝ) :
    surfaceSignedInertiaTensor ρ faces pos O₁ = surfaceSignedInertiaTensor ρ faces pos O₂ :=
  (surfaceSignedInertiaTensor_eq_zero hclosed ρ pos O₁).trans
    (surfaceSignedInertiaTensor_eq_zero hclosed ρ pos O₂).symm

/-- For any tetrahedron `P`, `surfaceSignedVolume` over its four outward boundary faces
`List.ofFn EuclideanGeometry.tetFaceVertices` equals `EuclideanGeometry.signedTetVolume P` for any
apex `O`. -/
theorem surfaceSignedVolume_tetFaces (P : Fin 4 → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedVolume (List.ofFn tetFaceVertices) P O = signedTetVolume P := by
  rw [surfaceSignedVolume_eq_zero isClosedTriSurface_tetFaces P O,
    surfaceSignedVolume_at_zero_eq_signedTriOriginVol, List.map_ofFn, Fin.sum_ofFn]
  exact sum_signedTriOriginVol_tetFaceVertices P

/-- For any tetrahedron `P`, `surfaceSignedFirstMoment` over its four outward boundary faces
equals `signedTetVolume P • tetCentroid P` for any apex `O`. -/
theorem surfaceSignedFirstMoment_tetFaces (P : Fin 4 → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedFirstMoment (List.ofFn tetFaceVertices) P O =
      signedTetVolume P • tetCentroid P := by
  rw [surfaceSignedFirstMoment_eq isClosedTriSurface_tetFaces P O (P 0),
    surfaceSignedFirstMoment_def, List.map_ofFn, Fin.sum_ofFn, Fin.sum_univ_four]
  have h1 : signedTetVolume (triOriginTet P (P 0) (tetFaceVertices 1)) = 0 := by
    rw [signedTetVolume_def, det3_of_fn]
    simp [tetFaceVertices_def]
  have h2 : signedTetVolume (triOriginTet P (P 0) (tetFaceVertices 2)) = 0 := by
    rw [signedTetVolume_def, det3_of_fn]
    simp [tetFaceVertices_def]
  have h3 : signedTetVolume (triOriginTet P (P 0) (tetFaceVertices 3)) = 0 := by
    rw [signedTetVolume_def, det3_of_fn]
    simp [tetFaceVertices_def]
  have h0 : triOriginTet P (P 0) (tetFaceVertices 0) = P := by
    ext i k; fin_cases i <;> rfl
  simp [h0, h1, h2, h3]

/-- For any tetrahedron `P`, `surfaceSignedInertiaTensor` over its four outward boundary faces
equals `tononInertiaMatrix ρ (signedTetVolume P) P` for any apex `O`. -/
theorem surfaceSignedInertiaTensor_tetFaces (ρ : ℝ) (P : Fin 4 → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedInertiaTensor ρ (List.ofFn tetFaceVertices) P O =
      tononInertiaMatrix ρ (signedTetVolume P) P := by
  rw [surfaceSignedInertiaTensor_eq isClosedTriSurface_tetFaces ρ P O (P 0),
    surfaceSignedInertiaTensor_def, List.map_ofFn, Fin.sum_ofFn, Fin.sum_univ_four]
  have h1 : signedTetVolume (triOriginTet P (P 0) (tetFaceVertices 1)) = 0 := by
    rw [signedTetVolume_def, det3_of_fn]; simp [tetFaceVertices_def]
  have h2 : signedTetVolume (triOriginTet P (P 0) (tetFaceVertices 2)) = 0 := by
    rw [signedTetVolume_def, det3_of_fn]; simp [tetFaceVertices_def]
  have h3 : signedTetVolume (triOriginTet P (P 0) (tetFaceVertices 3)) = 0 := by
    rw [signedTetVolume_def, det3_of_fn]; simp [tetFaceVertices_def]
  have h0 : triOriginTet P (P 0) (tetFaceVertices 0) = P := by
    ext i k; fin_cases i <;> rfl
  simp [h0, h1, h2, h3]

/-- Swapping vertices `2` and `3` negates `EuclideanGeometry.signedTetVolume`. -/
theorem signedTetVolume_swap_two_three (P : Fin 4 → Fin 3 → ℝ) :
    signedTetVolume ![P 0, P 1, P 3, P 2] = -signedTetVolume P := by
  rw [signedTetVolume_def, signedTetVolume_def, det3_of_fn, det3_of_fn]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply]; ring

/-- Reversing triangle orientation `f ↦ ![f 0, f 2, f 1]` negates `signedTetVolume` on
`triOriginTet`. -/
theorem signedTetVolume_triOriginTet_flip {ι : Type*} (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ)
    (f : Fin 3 → ι) :
    signedTetVolume (triOriginTet pos O ![f 0, f 2, f 1]) =
      -signedTetVolume (triOriginTet pos O f) := by
  have h : triOriginTet pos O ![f 0, f 2, f 1] =
      ![triOriginTet pos O f 0, triOriginTet pos O f 1,
        triOriginTet pos O f 3, triOriginTet pos O f 2] := by
    ext i k; fin_cases i <;> rfl
  rw [h, signedTetVolume_swap_two_three]

/-- Reversing triangle orientation across a surface negates `surfaceSignedVolume`. -/
theorem surfaceSignedVolume_map_flip {ι : Type*} (faces : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedVolume (faces.map fun f ↦ ![f 0, f 2, f 1]) pos O =
      -surfaceSignedVolume faces pos O := by
  rw [surfaceSignedVolume_def, surfaceSignedVolume_def, List.map_map]
  simp_rw [Function.comp_def, signedTetVolume_triOriginTet_flip, list_sum_map_neg]

/-- Reversing triangle orientation across a surface negates `surfaceSignedFirstMoment`. -/
theorem surfaceSignedFirstMoment_map_flip {ι : Type*} (faces : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedFirstMoment (faces.map fun f ↦ ![f 0, f 2, f 1]) pos O =
      -surfaceSignedFirstMoment faces pos O := by
  rw [surfaceSignedFirstMoment_def, surfaceSignedFirstMoment_def, List.map_map]
  have hterm (f : Fin 3 → ι) :
      signedTetVolume (triOriginTet pos O ![f 0, f 2, f 1]) •
          tetCentroid (triOriginTet pos O ![f 0, f 2, f 1]) =
        -(signedTetVolume (triOriginTet pos O f) • tetCentroid (triOriginTet pos O f)) := by
    have hc : tetCentroid (triOriginTet pos O ![f 0, f 2, f 1]) =
        tetCentroid (triOriginTet pos O f) := by
      ext k; simp only [tetCentroid_apply, triOriginTet_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    rw [hc, signedTetVolume_triOriginTet_flip, neg_smul]
  simp_rw [Function.comp_def, hterm, list_sum_map_neg]

/-- Reversing triangle orientation across a surface negates `surfaceSignedInertiaTensor`. -/
theorem surfaceSignedInertiaTensor_map_flip {ι : Type*} (ρ : ℝ) (faces : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedInertiaTensor ρ (faces.map fun f ↦ ![f 0, f 2, f 1]) pos O =
      -surfaceSignedInertiaTensor ρ faces pos O := by
  rw [surfaceSignedInertiaTensor_def, surfaceSignedInertiaTensor_def, List.map_map]
  have hterm (f : Fin 3 → ι) :
      tononInertiaMatrix ρ (signedTetVolume (triOriginTet pos O ![f 0, f 2, f 1]))
          (triOriginTet pos O ![f 0, f 2, f 1]) =
        -tononInertiaMatrix ρ (signedTetVolume (triOriginTet pos O f))
          (triOriginTet pos O f) := by
    have hperm : triOriginTet pos O ![f 0, f 2, f 1] =
        (triOriginTet pos O f) ∘ Equiv.swap (2 : Fin 4) 3 := by
      ext i k; fin_cases i <;> rfl
    rw [signedTetVolume_triOriginTet_flip, hperm, tononInertiaMatrix_comp_perm,
      tononInertiaMatrix_neg_vol]
  simp_rw [Function.comp_def, hterm, list_sum_map_neg]

private lemma count_edges_map_flip {ι : Type*} [DecidableEq ι] (faces : List (Fin 3 → ι))
    (a b : ι) :
    ((faces.map fun f ↦ ![f 0, f 2, f 1]).flatMap
        fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (a, b) =
      (faces.flatMap fun f ↦ [(f 0, f 1), (f 1, f 2), (f 2, f 0)]).count (b, a) := by
  induction faces with
  | nil => simp
  | cons f fs ih =>
    simp only [List.map_cons, List.flatMap_cons, List.count_append, List.count_cons,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, beq_iff_eq, Prod.mk.injEq,
      List.count_nil, zero_add] at ih ⊢
    rw [ih]
    simp_rw [and_comm (a := f 1 = a), and_comm (a := f 2 = a), and_comm (a := f 0 = a)]
    omega

/-- Reversing the orientation of every face preserves `EuclideanGeometry.IsClosedTriSurface`. -/
theorem isClosedTriSurface_map_flip {ι : Type*} [DecidableEq ι] {faces : List (Fin 3 → ι)}
    (hclosed : IsClosedTriSurface faces) :
    IsClosedTriSurface (faces.map fun f ↦ ![f 0, f 2, f 1]) := by
  rw [isClosedTriSurface_iff] at hclosed ⊢
  intro a b
  rw [count_edges_map_flip, count_edges_map_flip, hclosed b a]

/-- Appending two closed oriented triangulated surfaces yields a closed oriented triangulated
surface. -/
theorem isClosedTriSurface_append {ι : Type*} [DecidableEq ι] {f₁ f₂ : List (Fin 3 → ι)}
    (h₁ : IsClosedTriSurface f₁) (h₂ : IsClosedTriSurface f₂) :
    IsClosedTriSurface (f₁ ++ f₂) := by
  rw [isClosedTriSurface_iff] at h₁ h₂ ⊢
  intro a b
  simp only [List.flatMap_append, List.count_append, h₁ a b, h₂ a b]

/-- **Nested-cavity signed volume subtraction**: appending an oppositely oriented inner shell
`inner` subtracts its signed volume from `outer`. -/
theorem surfaceSignedVolume_append_flip {ι : Type*} (outer inner : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedVolume (outer ++ inner.map fun f ↦ ![f 0, f 2, f 1]) pos O =
      surfaceSignedVolume outer pos O - surfaceSignedVolume inner pos O := by
  rw [surfaceSignedVolume_append, surfaceSignedVolume_map_flip, sub_eq_add_neg]

/-- **Nested-cavity signed first-moment subtraction**: appending an oppositely oriented inner
shell `inner` subtracts its signed first moment from `outer`. -/
theorem surfaceSignedFirstMoment_append_flip {ι : Type*} (outer inner : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedFirstMoment (outer ++ inner.map fun f ↦ ![f 0, f 2, f 1]) pos O =
      surfaceSignedFirstMoment outer pos O - surfaceSignedFirstMoment inner pos O := by
  rw [surfaceSignedFirstMoment_append, surfaceSignedFirstMoment_map_flip, sub_eq_add_neg]

/-- **Nested-cavity signed inertia subtraction**: appending an oppositely oriented inner shell
`inner` subtracts its signed inertia tensor from `outer`. -/
theorem surfaceSignedInertiaTensor_append_flip {ι : Type*} (ρ : ℝ)
    (outer inner : List (Fin 3 → ι)) (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedInertiaTensor ρ (outer ++ inner.map fun f ↦ ![f 0, f 2, f 1]) pos O =
      surfaceSignedInertiaTensor ρ outer pos O - surfaceSignedInertiaTensor ρ inner pos O := by
  rw [surfaceSignedInertiaTensor_append, surfaceSignedInertiaTensor_map_flip, sub_eq_add_neg]

/-- **Double-sweep self-cancellation for volume**: sweeping a surface and its orientation-reversal
produces exact zero volume. -/
theorem surfaceSignedVolume_self_cancel {ι : Type*} (faces : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedVolume (faces ++ faces.map fun f ↦ ![f 0, f 2, f 1]) pos O = 0 := by
  rw [surfaceSignedVolume_append_flip, sub_self]

/-- **Double-sweep self-cancellation for first moment**: sweeping a surface and its
orientation-reversal produces exact zero first moment. -/
theorem surfaceSignedFirstMoment_self_cancel {ι : Type*} (faces : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedFirstMoment (faces ++ faces.map fun f ↦ ![f 0, f 2, f 1]) pos O = 0 := by
  rw [surfaceSignedFirstMoment_append_flip, sub_self]

/-- **Double-sweep self-cancellation for inertia tensor**: sweeping a surface and its
orientation-reversal produces exact zero inertia tensor. -/
theorem surfaceSignedInertiaTensor_self_cancel {ι : Type*} (ρ : ℝ) (faces : List (Fin 3 → ι))
    (pos : ι → Fin 3 → ℝ) (O : Fin 3 → ℝ) :
    surfaceSignedInertiaTensor ρ (faces ++ faces.map fun f ↦ ![f 0, f 2, f 1]) pos O = 0 := by
  rw [surfaceSignedInertiaTensor_append_flip, sub_self]

end ClosedSurface

/-! ### 5. Positive and Negative Non-Vacuity Witnesses -/

section Witnesses

/-- **Positive witness**: on the canonical unit corner $3$-simplex `stdEuclideanSimplex 3`,
Tonon's formula and the Lebesgue integral agree with explicit diagonal `1 / 30` and off-diagonal
`-1 / 120`, volume `1 / 6`, and first moment `(1 / 24, 1 / 24, 1 / 24)`. -/
theorem witness_unitSimplex_tonon :
    let σ := Affine.Simplex.stdEuclideanSimplex 3
    volume.real σ.closedSimplex = 1 / 6 ∧
      (∫ x in σ.closedSimplex, x) = (1 / 24 : ℝ) • WithLp.toLp 2 ![1, 1, 1] ∧
      tononInertiaMatrix 1 (volume.real σ.closedSimplex) (fun i ↦ (σ.points i).ofLp) =
        Matrix.of fun p q : Fin 3 ↦ if p = q then (1 / 30 : ℝ) else -(1 / 120 : ℝ) := by
  intro σ
  have hp0 : (σ.points 0).ofLp = 0 := by
    rw [Affine.Simplex.stdEuclideanSimplex_points_zero]; rfl
  have hp1 : (σ.points 1).ofLp = Pi.single 0 1 := by
    rw [show (1 : Fin 4) = Fin.succ 0 from rfl,
      Affine.Simplex.stdEuclideanSimplex_points_succ]; rfl
  have hp2 : (σ.points 2).ofLp = Pi.single 1 1 := by
    rw [show (2 : Fin 4) = Fin.succ 1 from rfl,
      Affine.Simplex.stdEuclideanSimplex_points_succ]; rfl
  have hp3 : (σ.points 3).ofLp = Pi.single 2 1 := by
    rw [show (3 : Fin 4) = Fin.succ 2 from rfl,
      Affine.Simplex.stdEuclideanSimplex_points_succ]; rfl
  have hvol : volume.real σ.closedSimplex = 1 / 6 := by
    rw [← abs_signedTetVolume_eq_volume_real, signedTetVolume_def, det3_of_fn]
    simp [hp0, hp1, hp2, hp3]
  refine ⟨hvol, ?_, ?_⟩
  · rw [setIntegral_closedSimplex_id, hvol]
    ext k
    fin_cases k <;> simp [tetCentroid_apply, hp0, hp1, hp2, hp3] <;> norm_num
  · ext p q
    rw [hvol]
    fin_cases p <;> fin_cases q <;>
      simp [tononInertiaMatrix_apply, tononA_eq, tononB_eq, tononC_eq, tononA'_eq,
        tononB'_eq, tononC'_eq, hp0, hp1, hp2, hp3] <;> norm_num

/-- **Positive closed-surface witness**: on the boundary triangulation of the unit corner
tetrahedron with non-zero apex `O = ![2, -3, 5]`, `IsClosedTriSurface` holds and volume, first
moment, and inertia tensor match `O = 0` with nonzero entries. -/
theorem witness_closedSurface_origin_indep :
    let P : Fin 4 → Fin 3 → ℝ := ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1] ]
    let faces : List (Fin 3 → Fin 4) := List.ofFn tetFaceVertices
    let O : Fin 3 → ℝ := ![2, -3, 5]
    IsClosedTriSurface faces ∧
      surfaceSignedVolume faces P O = 1 / 6 ∧
      surfaceSignedVolume faces P O = surfaceSignedVolume faces P 0 ∧
      surfaceSignedFirstMoment faces P O = surfaceSignedFirstMoment faces P 0 ∧
      surfaceSignedInertiaTensor 1 faces P O = surfaceSignedInertiaTensor 1 faces P 0 ∧
      surfaceSignedInertiaTensor 1 faces P O 0 0 = 1 / 30 := by
  intro P faces O
  have hvolP : signedTetVolume P = 1 / 6 := by
    rw [signedTetVolume_def, det3_of_fn]; dsimp [P]; norm_num
  refine ⟨isClosedTriSurface_tetFaces, ?_,
    surfaceSignedVolume_eq_zero isClosedTriSurface_tetFaces P O,
    surfaceSignedFirstMoment_eq_zero isClosedTriSurface_tetFaces P O,
    surfaceSignedInertiaTensor_eq_zero isClosedTriSurface_tetFaces 1 P O, ?_⟩
  · rw [surfaceSignedVolume_tetFaces, hvolP]
  · rw [surfaceSignedInertiaTensor_tetFaces, hvolP, tononInertiaMatrix_apply, tononA_eq]
    dsimp [P]; norm_num

/-- **Negative sharpness witness**: on a single unclosed triangle `[![0, 1, 2]]`,
`¬IsClosedTriSurface` holds and origin-independence fails strictly for signed volume, signed first
moment, and signed inertia tensor. -/
theorem witness_nonClosedSurface_not_indep :
    let faces : List (Fin 3 → Fin 3) := [![0, 1, 2]]
    let pos : Fin 3 → Fin 3 → ℝ := ![ ![0, 0, 0], ![1, 0, 0], ![0, 1, 0] ]
    let O : Fin 3 → ℝ := ![0, 0, 1]
    ¬IsClosedTriSurface faces ∧
      surfaceSignedVolume faces pos O ≠ surfaceSignedVolume faces pos 0 ∧
      surfaceSignedFirstMoment faces pos O ≠ surfaceSignedFirstMoment faces pos 0 ∧
      surfaceSignedInertiaTensor 1 faces pos O ≠ surfaceSignedInertiaTensor 1 faces pos 0 := by
  intro faces pos O
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isClosedTriSurface_iff]; intro h; have h01 := h 0 1; simp [faces] at h01
  · intro h
    have hO : surfaceSignedVolume faces pos O = -1 / 6 := by
      simp only [faces, surfaceSignedVolume_def, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, signedTetVolume_def, det3_of_fn, triOriginTet_def,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, pos, O]
      norm_num
    have h0 : surfaceSignedVolume faces pos 0 = 0 := by
      simp [faces, surfaceSignedVolume_def, signedTetVolume_def, det3_of_fn, triOriginTet_def,
        pos]
    linarith
  · intro h
    have h2 := congrFun h 2
    have hO : surfaceSignedFirstMoment faces pos O 2 = -1 / 24 := by
      simp only [faces, surfaceSignedFirstMoment_def, List.map_cons, List.map_nil, List.sum_cons,
        List.sum_nil, add_zero, Pi.smul_apply, smul_eq_mul, signedTetVolume_def, det3_of_fn,
        tetCentroid_apply, triOriginTet_def, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.sub_apply, pos, O]
      norm_num
    have h0 : surfaceSignedFirstMoment faces pos 0 2 = 0 := by
      simp [faces, surfaceSignedFirstMoment_def, signedTetVolume_def, det3_of_fn,
        triOriginTet_def, pos]
    linarith
  · intro h
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h
    have hO : surfaceSignedInertiaTensor 1 faces pos O 0 0 = -1 / 30 := by
      simp only [faces, surfaceSignedInertiaTensor_def, List.map_cons, List.map_nil,
        List.sum_cons, List.sum_nil, add_zero, tononInertiaMatrix_apply, tononA_eq,
        signedTetVolume_def, det3_of_fn, triOriginTet_def, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Pi.sub_apply, pos, O]
      norm_num
    have h0 : surfaceSignedInertiaTensor 1 faces pos 0 0 0 = 0 := by
      simp [faces, surfaceSignedInertiaTensor_def, signedTetVolume_def, det3_of_fn,
        triOriginTet_def, pos]
    linarith

end Witnesses

end Dynamics

end
