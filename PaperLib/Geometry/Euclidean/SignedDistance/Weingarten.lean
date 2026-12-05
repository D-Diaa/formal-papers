module

public import PaperLib.Geometry.Euclidean.SignedDistance.Differential
public import Mathlib.Analysis.Matrix.Normed

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.FDeriv.Adjugate
import TauCeti.Analysis.Calculus.FDeriv.Matrix

/-!
# Weingarten Maps, Reciprocity, Principal Frames, and Piola Divergence

Weingarten retraction and shift matrices $W^\mp_{\varphi,h} = I \mp h H_\varphi$ along parallel
level sets of an eikonal signed-distance function, their reciprocity and higher regularity on open
tubes, principal-curvature spectral theory (including the three-dimensional principal frame), the
tube Jacobian $J_\varphi(x) = \det(I - \varphi(x) H_\varphi(x))$, and the exact Piola divergence
identities for Weingarten pushforward vector fields.

## Main declarations

- `EuclideanGeometry.weingartenRetractMatrix`, `EuclideanGeometry.weingartenShiftMatrix`:
  Weingarten retraction matrix $I - h H_\varphi(x)$ and shift matrix $I + h H_\varphi(y)$.
- `EuclideanGeometry.fderiv_levelRetractMap_eq`, `EuclideanGeometry.fderiv_levelShiftMap_eq`,
  `EuclideanGeometry.fderiv_closestPointMap_eq_matVecMul_tangentProj`: Fréchet derivatives of the
  normal-ray maps and Weingarten factorization of $DP_\varphi$.
- `EuclideanGeometry.weingartenRetractMatrix_mul_weingartenShiftMatrix`,
  `EuclideanGeometry.weingartenShiftMatrix_mul_weingartenRetractMatrix`,
  `EuclideanGeometry.weingartenRetractMatrix_inv_eq_weingartenShiftMatrix`,
  `EuclideanGeometry.weingartenShiftMatrix_inv_eq_weingartenRetractMatrix`: Weingarten reciprocity
  and exact inverse formulas along normal rays in an open $C^2$ eikonal tube.
- `EuclideanGeometry.contDiffOn_weingartenRetractMatrix_self`,
  `EuclideanGeometry.contDiffOn_weingartenRetractMatrix_self_inv`: higher regularity of
  $I - \varphi H_\varphi$ and its inverse on an open $C^{n+2}$ eikonal tube.
- `EuclideanGeometry.exists_principal_orthonormalBasis`,
  `EuclideanGeometry.exists_principalFrame_fin3`: principal-curvature orthonormal frames and
  spectral decomposition of Weingarten matrices in general dimension and in $\mathbb{R}^3$.
- `EuclideanGeometry.tubeJacobian`, `EuclideanGeometry.tubeJacobian_pos`,
  `EuclideanGeometry.pushforwardField`,
  `EuclideanGeometry.euclideanDiv_tubeJacobian_smul_pushforwardField`,
  `EuclideanGeometry.euclideanDiv_pushforwardField_eq`: tube Jacobian, Weingarten pushforward
  field, and exact Piola and unweighted divergence identities.
- `EuclideanGeometry.weingartenRetractMatrix_coordSignedDist`,
  `EuclideanGeometry.tubeJacobian_coordSignedDist`,
  `EuclideanGeometry.det_weingartenRetractMatrix_sphereSignedDist`,
  `EuclideanGeometry.tubeJacobian_sphereSignedDist`,
  `EuclideanGeometry.tubeJacobian_sphereSignedDist_one_fin2`,
  `EuclideanGeometry.tubeJacobian_sphereSignedDist_one_fin3`: hyperplane and sphere models.
-/

@[expose] public section

open Filter Set
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace EuclideanGeometry

/-! ### Weingarten retraction and shift matrices, derivatives, and reciprocity -/

section WeingartenMatrices

variable {d : ℕ}

/-- The Weingarten retraction matrix $W^-_{\varphi,h}(x) = I - h H_\varphi(x)$ associated to
`levelRetractMap φ h`. -/
noncomputable def weingartenRetractMatrix (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  1 - h • euclideanHessian φ x

lemma weingartenRetractMatrix_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    weingartenRetractMatrix φ h x = 1 - h • euclideanHessian φ x := rfl

lemma weingartenRetractMatrix_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    weingartenRetractMatrix φ h x i j =
      (if i = j then (1 : ℝ) else 0) - h * euclideanHessian φ x i j := by
  simp [weingartenRetractMatrix_def, Matrix.one_apply]

@[simp, grind =] lemma weingartenRetractMatrix_zero (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : weingartenRetractMatrix φ 0 x = 1 := by
  simp [weingartenRetractMatrix_def]

/-- The Weingarten shift matrix $W^+_{\varphi,h}(y) = I + h H_\varphi(y)$ associated to
`levelShiftMap φ h`. -/
noncomputable def weingartenShiftMatrix (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : Matrix (Fin d) (Fin d) ℝ :=
  1 + h • euclideanHessian φ y

lemma weingartenShiftMatrix_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    weingartenShiftMatrix φ h y = 1 + h • euclideanHessian φ y := rfl

lemma weingartenShiftMatrix_apply (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) (i j : Fin d) :
    weingartenShiftMatrix φ h y i j =
      (if i = j then (1 : ℝ) else 0) + h * euclideanHessian φ y i j := by
  simp [weingartenShiftMatrix_def, Matrix.one_apply]

@[simp, grind =] lemma weingartenShiftMatrix_zero (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : weingartenShiftMatrix φ 0 y = 1 := by
  simp [weingartenShiftMatrix_def]

lemma weingartenRetractMatrix_neg (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    weingartenRetractMatrix φ (-h) x = weingartenShiftMatrix φ h x := by
  simp [weingartenRetractMatrix_def, weingartenShiftMatrix_def, sub_neg_eq_add]

lemma weingartenShiftMatrix_neg (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    weingartenShiftMatrix φ (-h) y = weingartenRetractMatrix φ h y := by
  simp [weingartenRetractMatrix_def, weingartenShiftMatrix_def, sub_eq_add_neg]

lemma matVecMul_weingartenRetractMatrix (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (x v : EuclideanSpace ℝ (Fin d)) :
    matVecMul (weingartenRetractMatrix φ h x) v = v - h • matVecMul (euclideanHessian φ x) v := by
  simp [weingartenRetractMatrix_def]

lemma matVecMul_weingartenShiftMatrix (φ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (y v : EuclideanSpace ℝ (Fin d)) :
    matVecMul (weingartenShiftMatrix φ h y) v = v + h • matVecMul (euclideanHessian φ y) v := by
  simp [weingartenShiftMatrix_def]

variable {φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- For a $C^2$ function $\varphi$ at $x$, `weingartenRetractMatrix φ h x` is symmetric. -/
theorem weingartenRetractMatrix_isSymm {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ x) (h : ℝ) : (weingartenRetractMatrix φ h x).IsSymm := by
  rw [weingartenRetractMatrix_def]
  exact Matrix.isSymm_one.sub ((euclideanHessian_isSymm hφ).smul h)

/-- For a $C^2$ function $\varphi$ at $y$, `weingartenShiftMatrix φ h y` is symmetric. -/
theorem weingartenShiftMatrix_isSymm {y : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ y) (h : ℝ) : (weingartenShiftMatrix φ h y).IsSymm := by
  rw [weingartenShiftMatrix_def]; exact Matrix.isSymm_one.add ((euclideanHessian_isSymm hφ).smul h)

/-- On an open $C^2$ eikonal set $U$,
$(I - h H_\varphi(x))\,\nabla\varphi(x) = \nabla\varphi(x)$. -/
theorem matVecMul_weingartenRetractMatrix_gradient_eq {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (h : ℝ) :
    matVecMul (weingartenRetractMatrix φ h x) (gradient φ x) = gradient φ x := by
  rw [matVecMul_weingartenRetractMatrix,
    matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx, smul_zero, sub_zero]

/-- On an open $C^2$ eikonal set $U$,
$(I + h H_\varphi(x))\,\nabla\varphi(x) = \nabla\varphi(x)$. -/
theorem matVecMul_weingartenShiftMatrix_gradient_eq {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (h : ℝ) :
    matVecMul (weingartenShiftMatrix φ h x) (gradient φ x) = gradient φ x := by
  rw [matVecMul_weingartenShiftMatrix,
    matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx, smul_zero, add_zero]

/-- On an open $C^2$ eikonal set,
$\langle (I - h H_\varphi(x)) v, \nabla\varphi(x) \rangle
  = \langle v, \nabla\varphi(x) \rangle$. -/
theorem inner_matVecMul_weingartenRetractMatrix_gradient_eq {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (h : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪matVecMul (weingartenRetractMatrix φ h x) v, gradient φ x⟫ = ⟪v, gradient φ x⟫ := by
  rw [inner_matVecMul_of_isSymm
      (weingartenRetractMatrix_isSymm ((hC2 x hx).contDiffAt (hU.mem_nhds hx)) h),
    matVecMul_weingartenRetractMatrix_gradient_eq hU hC2 heik hx h]

/-- On an open $C^2$ eikonal set,
$\langle (I + h H_\varphi(x)) v, \nabla\varphi(x) \rangle = \langle v, \nabla\varphi(x) \rangle$. -/
theorem inner_matVecMul_weingartenShiftMatrix_gradient_eq {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (h : ℝ) (v : EuclideanSpace ℝ (Fin d)) :
    ⟪matVecMul (weingartenShiftMatrix φ h x) v, gradient φ x⟫ = ⟪v, gradient φ x⟫ := by
  rw [inner_matVecMul_of_isSymm
      (weingartenShiftMatrix_isSymm ((hC2 x hx).contDiffAt (hU.mem_nhds hx)) h),
    matVecMul_weingartenShiftMatrix_gradient_eq hU hC2 heik hx h]

private lemma contDiffAt_gradient_of_contDiffAt {x : EuclideanSpace ℝ (Fin d)} {n : ℕ}
    (hφ : ContDiffAt ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ x) :
    ContDiffAt ℝ (n : WithTop ℕ∞) (gradient φ) x := by
  let L := (InnerProductSpace.toDual ℝ
    (EuclideanSpace ℝ (Fin d))).symm.toLinearIsometry.toContinuousLinearMap
  exact L.contDiff.contDiffAt.comp x (hφ.fderiv_right (m := (n : WithTop ℕ∞)) (by norm_cast))

private lemma differentiableAt_gradient_of_contDiffAt_two {x : EuclideanSpace ℝ (Fin d)}
    (hφ : ContDiffAt ℝ 2 φ x) : DifferentiableAt ℝ (gradient φ) x :=
  (contDiffAt_gradient_of_contDiffAt (n := 1) (by simpa using hφ)).differentiableAt one_ne_zero

private lemma fderiv_eq_inner_gradient {x : EuclideanSpace ℝ (Fin d)}
    (hφ : DifferentiableAt ℝ φ x) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ φ x v = ⟪gradient φ x, v⟫ := by
  rw [hφ.hasGradientAt.hasFDerivAt.fderiv]; rfl

/-- The Fréchet derivative of `levelRetractMap φ h` at `x` is left multiplication by
`weingartenRetractMatrix φ h x`. -/
theorem hasFDerivAt_levelRetractMap {x : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ (gradient φ) x) (h : ℝ) :
    HasFDerivAt (levelRetractMap φ h)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (weingartenRetractMatrix φ h x)) x := by
  rw [show levelRetractMap φ h = fun y ↦ y - h • gradient φ y from funext (levelRetractMap_def φ h)]
  refine ((hasFDerivAt_id x).sub (hg.hasFDerivAt.const_smul h)).congr_fderiv ?_
  ext v; simp only [sub_apply, ContinuousLinearMap.id_apply, smul_apply,
    fderiv_gradient_eq_matVecMul_euclideanHessian hg, ← matVecMul_def,
    matVecMul_weingartenRetractMatrix]

/-- For a $C^2$ function $\varphi$ at $x$, `fderiv ℝ (levelRetractMap φ h) x` acts by
`weingartenRetractMatrix φ h x`. -/
theorem fderiv_levelRetractMap_eq {x : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ x) (h : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (levelRetractMap φ h) x v = matVecMul (weingartenRetractMatrix φ h x) v := by
  rw [(hasFDerivAt_levelRetractMap (differentiableAt_gradient_of_contDiffAt_two hφ) h).fderiv,
    matVecMul_def]

/-- The Fréchet derivative of `levelShiftMap φ h` at `y` is left multiplication by
`weingartenShiftMatrix φ h y`. -/
theorem hasFDerivAt_levelShiftMap {y : EuclideanSpace ℝ (Fin d)}
    (hg : DifferentiableAt ℝ (gradient φ) y) (h : ℝ) :
    HasFDerivAt (levelShiftMap φ h)
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (weingartenShiftMatrix φ h y)) y := by
  rw [show levelShiftMap φ h = fun z ↦ z + h • gradient φ z from funext (levelShiftMap_def φ h)]
  refine ((hasFDerivAt_id y).add (hg.hasFDerivAt.const_smul h)).congr_fderiv ?_
  ext v; simp only [add_apply, ContinuousLinearMap.id_apply, smul_apply,
    fderiv_gradient_eq_matVecMul_euclideanHessian hg, ← matVecMul_def,
    matVecMul_weingartenShiftMatrix]

/-- For a $C^2$ function $\varphi$ at $y$, `fderiv ℝ (levelShiftMap φ h) y` acts by
`weingartenShiftMatrix φ h y`. -/
theorem fderiv_levelShiftMap_eq {y : EuclideanSpace ℝ (Fin d)} (hφ : ContDiffAt ℝ 2 φ y) (h : ℝ)
    (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (levelShiftMap φ h) y v = matVecMul (weingartenShiftMatrix φ h y) v := by
  rw [(hasFDerivAt_levelShiftMap (differentiableAt_gradient_of_contDiffAt_two hφ) h).fderiv,
    matVecMul_def]

/-- On an open $C^2$ eikonal set, $DP_\varphi(x)$ factors through `weingartenRetractMatrix` and
`tangentProjMatrix`: $DP_\varphi(x)(v) = W^-_{\varphi,\varphi(x)}(x)\,P_\varphi(x)\,v$. -/
theorem fderiv_closestPointMap_eq_matVecMul_tangentProj {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (closestPointMap φ) x v =
      matVecMul (weingartenRetractMatrix φ (φ x) x) (matVecMul (tangentProjMatrix φ x) v) := by
  rw [fderiv_closestPointMap_eq ((hC2 x hx).contDiffAt (hU.mem_nhds hx)),
    matVecMul_tangentProjMatrix, matVecMul_sub, matVecMul_smul,
    matVecMul_weingartenRetractMatrix,
    matVecMul_weingartenRetractMatrix_gradient_eq hU hC2 heik hx]

section Reciprocity

variable {R : ℝ} (hcont : Continuous φ) (hC2 : ContDiffOn ℝ 2 φ (openTube φ R))
  (heik : IsEikonalOn φ (openTube φ R))
include hcont hC2 heik

lemma levelRetractMap_mem_openTube {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openTube φ R)
    {h : ℝ} (hh : |φ x - h| < R) : levelRetractMap φ h x ∈ openTube φ R := by
  rw [levelRetractMap_eq_normalRay]
  exact normalRay_mem_openTube hcont hC2 heik hx (t := -h)
    (by simpa [sub_eq_add_neg] using hh) (-h) right_mem_uIcc

lemma levelShiftMap_mem_openTube {y : EuclideanSpace ℝ (Fin d)} (hy : y ∈ openTube φ R)
    {h : ℝ} (hh : |φ y + h| < R) : levelShiftMap φ h y ∈ openTube φ R := by
  rw [levelShiftMap_eq_normalRay]
  exact normalRay_mem_openTube hcont hC2 heik hy (t := h) hh h right_mem_uIcc

lemma levelShiftMap_levelRetractMap_of_openTube {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openTube φ R) {h : ℝ} (hh : |φ x - h| < R) :
    levelShiftMap φ h (levelRetractMap φ h x) = x := by
  have hgrad : gradient φ (levelRetractMap φ h x) = gradient φ x := by
    rw [levelRetractMap_eq_normalRay]
    exact gradient_normalRay_eq (isOpen_openTube hcont R) hC2 heik
      (normalRay_mem_openTube hcont hC2 heik hx (t := -h) (by simpa [sub_eq_add_neg] using hh))
  rw [levelShiftMap_def, hgrad, levelRetractMap_def]; abel

lemma levelRetractMap_levelShiftMap_of_openTube {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ openTube φ R) {h : ℝ} (hh : |φ y + h| < R) :
    levelRetractMap φ h (levelShiftMap φ h y) = y := by
  have hgrad : gradient φ (levelShiftMap φ h y) = gradient φ y := by
    rw [levelShiftMap_eq_normalRay]
    exact gradient_normalRay_eq (isOpen_openTube hcont R) hC2 heik
      (normalRay_mem_openTube hcont hC2 heik hy (t := h) hh)
  rw [levelRetractMap_def, hgrad, levelShiftMap_def]; abel

/-- **Weingarten reciprocity (shift times retract)**: on an open $C^2$ eikonal tube, whenever
$x \in \mathrm{openTube}\,\varphi\,R$ and $|\varphi(x) - h| < R$,
$(I + h H_\varphi(R_{\varphi,h}(x)))(I - h H_\varphi(x)) = I$. -/
theorem weingartenShiftMatrix_mul_weingartenRetractMatrix {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openTube φ R) {h : ℝ} (hh : |φ x - h| < R) :
    weingartenShiftMatrix φ h (levelRetractMap φ h x) * weingartenRetractMatrix φ h x = 1 := by
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  have hV : IsOpen {z : EuclideanSpace ℝ (Fin d) | z ∈ openTube φ R ∧ |φ z - h| < R} :=
    hU.inter (isOpen_lt (hcont.sub continuous_const).abs continuous_const)
  have hev : (levelShiftMap φ h ∘ levelRetractMap φ h) =ᶠ[𝓝 x] id := by
    filter_upwards [hV.mem_nhds ⟨hx, hh⟩] with z hz
    exact levelShiftMap_levelRetractMap_of_openTube hcont hC2 heik hz.1 hz.2
  have hRx := levelRetractMap_mem_openTube hcont hC2 heik hx hh
  have hfdR := hasFDerivAt_levelRetractMap
    (differentiableAt_gradient_of_contDiffAt_two ((hC2 x hx).contDiffAt (hU.mem_nhds hx))) h
  have hfdS := hasFDerivAt_levelShiftMap
    (differentiableAt_gradient_of_contDiffAt_two ((hC2 _ hRx).contDiffAt (hU.mem_nhds hRx))) h
  have heq : (Matrix.toEuclideanCLM (𝕜 := ℝ)
        (weingartenShiftMatrix φ h (levelRetractMap φ h x))).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) (weingartenRetractMatrix φ h x)) =
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d)) := by
    rw [← (hfdS.comp x hfdR).fderiv, hev.fderiv_eq, fderiv_id]
  ext i j
  simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, ← matVecMul_def,
    ← matVecMul_mul, matVecMul_stdBasisVec_apply, stdBasisVec_apply, Matrix.one_apply, eq_comm]
    using congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) ↦
      L (stdBasisVec j) i) heq

/-- On an open $C^2$ eikonal tube, `weingartenRetractMatrix φ h x` has unit determinant whenever
$|\varphi(x) - h| < R$. -/
theorem isUnit_det_weingartenRetractMatrix {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openTube φ R) {h : ℝ} (hh : |φ x - h| < R) :
    IsUnit (weingartenRetractMatrix φ h x).det := by
  have hmul := congrArg Matrix.det
    (weingartenShiftMatrix_mul_weingartenRetractMatrix hcont hC2 heik hx hh)
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hmul)

/-- Exact inverse formula: $(I - h H_\varphi(x))^{-1} = I + h H_\varphi(R_{\varphi,h}(x))$. -/
theorem weingartenRetractMatrix_inv_eq_weingartenShiftMatrix {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openTube φ R) {h : ℝ} (hh : |φ x - h| < R) :
    (weingartenRetractMatrix φ h x)⁻¹ = weingartenShiftMatrix φ h (levelRetractMap φ h x) :=
  Matrix.inv_eq_left_inv (weingartenShiftMatrix_mul_weingartenRetractMatrix hcont hC2 heik hx hh)

/-- **Weingarten reciprocity (retract times shift)**:
$(I - h H_\varphi(x))(I + h H_\varphi(R_{\varphi,h}(x))) = I$. -/
theorem weingartenRetractMatrix_mul_weingartenShiftMatrix {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openTube φ R) {h : ℝ} (hh : |φ x - h| < R) :
    weingartenRetractMatrix φ h x * weingartenShiftMatrix φ h (levelRetractMap φ h x) = 1 := by
  rw [← weingartenRetractMatrix_inv_eq_weingartenShiftMatrix hcont hC2 heik hx hh]
  exact Matrix.mul_nonsing_inv _ (isUnit_det_weingartenRetractMatrix hcont hC2 heik hx hh)

/-- **Weingarten reciprocity at a shifted point (retract times shift)**:
$(I - h H_\varphi(S_{\varphi,h}(y)))(I + h H_\varphi(y)) = I$. -/
theorem weingartenRetractMatrix_mul_weingartenShiftMatrix_of_shift {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ openTube φ R) {h : ℝ} (hh : |φ y + h| < R) :
    weingartenRetractMatrix φ h (levelShiftMap φ h y) * weingartenShiftMatrix φ h y = 1 := by
  have hphi : φ (levelShiftMap φ h y) = φ y + h := by
    rw [levelShiftMap_eq_normalRay]
    exact signedDist_normalRay_eq (isOpen_openTube hcont R) hC2 heik
      (normalRay_mem_openTube hcont hC2 heik hy (t := h) hh)
  have hrecip := weingartenRetractMatrix_mul_weingartenShiftMatrix hcont hC2 heik
    (levelShiftMap_mem_openTube hcont hC2 heik hy hh) (by rw [hphi, add_sub_cancel_right]; exact hy)
  rwa [levelRetractMap_levelShiftMap_of_openTube hcont hC2 heik hy hh] at hrecip

/-- On an open $C^2$ eikonal tube, `weingartenShiftMatrix φ h y` has unit determinant whenever
$|\varphi(y) + h| < R$. -/
theorem isUnit_det_weingartenShiftMatrix {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ openTube φ R) {h : ℝ} (hh : |φ y + h| < R) :
    IsUnit (weingartenShiftMatrix φ h y).det := by
  have hmul := congrArg Matrix.det
    (weingartenRetractMatrix_mul_weingartenShiftMatrix_of_shift hcont hC2 heik hy hh)
  rw [Matrix.det_mul, Matrix.det_one] at hmul
  exact isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul_eq_one hmul)

/-- Exact inverse formula: $(I + h H_\varphi(y))^{-1} = I - h H_\varphi(S_{\varphi,h}(y))$. -/
theorem weingartenShiftMatrix_inv_eq_weingartenRetractMatrix {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ openTube φ R) {h : ℝ} (hh : |φ y + h| < R) :
    (weingartenShiftMatrix φ h y)⁻¹ = weingartenRetractMatrix φ h (levelShiftMap φ h y) :=
  Matrix.inv_eq_left_inv
    (weingartenRetractMatrix_mul_weingartenShiftMatrix_of_shift hcont hC2 heik hy hh)

/-- **Weingarten reciprocity at a shifted point (shift times retract)**:
$(I + h H_\varphi(y))(I - h H_\varphi(S_{\varphi,h}(y))) = I$. -/
theorem weingartenShiftMatrix_mul_weingartenRetractMatrix_of_shift {y : EuclideanSpace ℝ (Fin d)}
    (hy : y ∈ openTube φ R) {h : ℝ} (hh : |φ y + h| < R) :
    weingartenShiftMatrix φ h y * weingartenRetractMatrix φ h (levelShiftMap φ h y) = 1 := by
  rw [← weingartenShiftMatrix_inv_eq_weingartenRetractMatrix hcont hC2 heik hy hh]
  exact Matrix.mul_nonsing_inv _ (isUnit_det_weingartenShiftMatrix hcont hC2 heik hy hh)

/-- At every point $x$ of an open $C^2$ eikonal tube, `weingartenRetractMatrix φ (φ x) x` has unit
determinant. -/
theorem isUnit_det_weingartenRetractMatrix_self {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openTube φ R) : IsUnit (weingartenRetractMatrix φ (φ x) x).det :=
  isUnit_det_weingartenRetractMatrix hcont hC2 heik hx
    (by simpa using lt_of_le_of_lt (abs_nonneg (φ x)) hx)

/-- At every point $x$ of an open $C^2$ eikonal tube,
$(I - \varphi(x) H_\varphi(x))^{-1} = I + \varphi(x) H_\varphi(P_\varphi(x))$. -/
theorem weingartenRetractMatrix_inv_self_eq {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openTube φ R) :
    (weingartenRetractMatrix φ (φ x) x)⁻¹ =
      weingartenShiftMatrix φ (φ x) (closestPointMap φ x) := by
  simpa only [closestPointMap_def, levelRetractMap_def] using
    weingartenRetractMatrix_inv_eq_weingartenShiftMatrix hcont hC2 heik hx (h := φ x)
      (by simpa using lt_of_le_of_lt (abs_nonneg (φ x)) hx)

end Reciprocity

section Regularity

/-- If $\varphi$ is $C^{n+1}$ on an open set $U$, then $\nabla\varphi$ is $C^n$ on $U$. -/
theorem contDiffOn_gradient_of_contDiffOn {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ U) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (gradient φ) U := fun x hx ↦
  (contDiffAt_gradient_of_contDiffAt ((hφ x hx).contDiffAt (hU.mem_nhds hx))).contDiffWithinAt

/-- If $\varphi$ is $C^{n+1}$ on an open set $U$, then `closestPointMap φ` is $C^n$ on $U$. -/
theorem contDiffOn_closestPointMap {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) φ U) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (closestPointMap φ) U := by
  rw [show closestPointMap φ = fun x ↦ x - φ x • gradient φ x from funext (closestPointMap_def φ)]
  exact contDiffOn_id.sub
    ((hφ.of_le (by exact_mod_cast Nat.le_succ n)).smul (contDiffOn_gradient_of_contDiffOn hU hφ))

/-- If $\varphi$ is $C^{n+2}$ on an open set $U$, each entry of `euclideanHessian φ` is $C^n$. -/
theorem contDiffOn_euclideanHessian_apply {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) φ U) (i j : Fin d) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (fun x ↦ euclideanHessian φ x i j) U := by
  have hgi := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) i).contDiff.comp_contDiffOn
    (contDiffOn_gradient_of_contDiffOn hU hφ)
  intro x hx
  exact ((((hgi x hx).contDiffAt (hU.mem_nhds hx)).fderiv_right
    (m := (n : WithTop ℕ∞)) (by norm_cast)).clm_apply contDiffAt_const).contDiffWithinAt

/-- If $\varphi$ is $C^{n+2}$ on an open set $U$, each entry of
$x \mapsto W^-_{\varphi,\varphi(x)}(x)$ is $C^n$ on $U$. -/
theorem contDiffOn_weingartenRetractMatrix_self_apply {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) φ U) (i j : Fin d) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (fun x ↦ weingartenRetractMatrix φ (φ x) x i j) U := by
  rw [show (fun x ↦ weingartenRetractMatrix φ (φ x) x i j) =
      fun x ↦ (if i = j then (1 : ℝ) else 0) - φ x * euclideanHessian φ x i j from
    funext fun x ↦ weingartenRetractMatrix_apply φ (φ x) x i j]
  exact (contDiffOn_const (c := if i = j then (1 : ℝ) else 0)).sub
    ((hφ.of_le (by exact_mod_cast Nat.le_add_right n 2)).mul
      (contDiffOn_euclideanHessian_apply hU hφ i j))

/-- On an open $C^{n+2}$ eikonal tube, each entry of
$x \mapsto (I - \varphi(x) H_\varphi(x))^{-1}$ is $C^n$ via Weingarten reciprocity. -/
theorem contDiffOn_weingartenRetractMatrix_self_inv_apply {R : ℝ} {n : ℕ} (hcont : Continuous φ)
    (hφ : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) (i j : Fin d) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (fun x ↦ (weingartenRetractMatrix φ (φ x) x)⁻¹ i j)
      (openTube φ R) := by
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  have hC2 : ContDiffOn ℝ 2 φ (openTube φ R) := hφ.of_le (by exact_mod_cast Nat.le_add_left 2 n)
  have hP := contDiffOn_closestPointMap hU (hφ.of_le (by exact_mod_cast Nat.le_succ (n + 1)))
  have hmaps : MapsTo (closestPointMap φ) (openTube φ R) (openTube φ R) := fun x hx ↦ by
    have h0 := closestPointMap_mem_levelSet_zero hcont hC2 heik hx
    simpa [mem_openTube_iff, mem_levelSet_iff.mp h0] using lt_of_le_of_lt (abs_nonneg (φ x)) hx
  refine ((contDiffOn_const (c := if i = j then (1 : ℝ) else 0)).add
    ((hφ.of_le (by exact_mod_cast Nat.le_add_right n 2)).mul
      ((contDiffOn_euclideanHessian_apply hU hφ i j).comp hP hmaps))).congr fun x hx ↦ ?_
  rw [weingartenRetractMatrix_inv_self_eq hcont hC2 heik hx, weingartenShiftMatrix_apply]; rfl

section MatrixNormed
open scoped Matrix.Norms.Operator

private lemma contDiffOn_matrix_of_entries {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} {n : ℕ} {A : E → Matrix (Fin d) (Fin d) ℝ}
    (hA : ∀ i j, ContDiffOn ℝ (n : WithTop ℕ∞) (fun x ↦ A x i j) U) :
    ContDiffOn ℝ (n : WithTop ℕ∞) A U := by
  let rowsToMatrix : (Fin d → Fin d → ℝ) →L[ℝ] Matrix (Fin d) (Fin d) ℝ :=
    { toLinearMap := (Matrix.ofLinearEquiv ℝ).toLinearMap
      cont := by
        simpa only [LinearMap.toFun_eq_coe, LinearEquiv.coe_toLinearMap,
          Matrix.coe_ofLinearEquiv, id_eq] using
          (continuous_id : Continuous (fun M : Fin d → Fin d → ℝ ↦ M)).matrixOf }
  exact (rowsToMatrix.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ hA i j)).congr fun _ _ ↦ by ext i j; rfl

/-- Matrix-valued $C^n$ regularity of `euclideanHessian φ` on an open $C^{n+2}$ set. -/
theorem contDiffOn_euclideanHessian {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) φ U) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (euclideanHessian φ) U :=
  contDiffOn_matrix_of_entries (contDiffOn_euclideanHessian_apply hU hφ)

/-- Matrix-valued $C^n$ regularity of $x \mapsto I - \varphi(x) H_\varphi(x)$ on an open
$C^{n+2}$ set. -/
theorem contDiffOn_weingartenRetractMatrix_self {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ}
    (hU : IsOpen U) (hφ : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) φ U) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (fun x ↦ weingartenRetractMatrix φ (φ x) x) U :=
  contDiffOn_matrix_of_entries (contDiffOn_weingartenRetractMatrix_self_apply hU hφ)

/-- Matrix-valued $C^n$ regularity of $x \mapsto (I - \varphi(x) H_\varphi(x))^{-1}$ on an open
$C^{n+2}$ eikonal tube. -/
theorem contDiffOn_weingartenRetractMatrix_self_inv {R : ℝ} {n : ℕ} (hcont : Continuous φ)
    (hφ : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (fun x ↦ (weingartenRetractMatrix φ (φ x) x)⁻¹)
      (openTube φ R) :=
  contDiffOn_matrix_of_entries (contDiffOn_weingartenRetractMatrix_self_inv_apply hcont hφ heik)

end MatrixNormed
end Regularity
end WeingartenMatrices

/-! ### Spectral theory of Weingarten matrices and principal frames -/

section WeingartenSpectrum

variable {d : ℕ} {φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- If $H_\varphi(x) v = \kappa v$, then $(I - h H_\varphi(x)) v = (1 - h\kappa) v$. -/
theorem matVecMul_weingartenRetractMatrix_of_eigenvector {x v : EuclideanSpace ℝ (Fin d)} {h κ : ℝ}
    (hv : matVecMul (euclideanHessian φ x) v = κ • v) :
    matVecMul (weingartenRetractMatrix φ h x) v = (1 - h * κ) • v := by
  rw [matVecMul_weingartenRetractMatrix, hv, smul_smul, sub_smul, one_smul]

/-- If $H_\varphi(x) v = \kappa v$, then $(I + h H_\varphi(x)) v = (1 + h\kappa) v$. -/
theorem matVecMul_weingartenShiftMatrix_of_eigenvector {x v : EuclideanSpace ℝ (Fin d)} {h κ : ℝ}
    (hv : matVecMul (euclideanHessian φ x) v = κ • v) :
    matVecMul (weingartenShiftMatrix φ h x) v = (1 + h * κ) • v := by
  rw [matVecMul_weingartenShiftMatrix, hv, smul_smul, add_smul, one_smul]

/-- If `weingartenRetractMatrix φ h x` is invertible and $v \ne 0$ satisfies
$H_\varphi(x) v = \kappa v$, then $1 - h\kappa \ne 0$. -/
theorem one_sub_mul_ne_zero_of_isUnit_det_weingartenRetractMatrix {x v : EuclideanSpace ℝ (Fin d)}
    {h κ : ℝ} (hdet : IsUnit (weingartenRetractMatrix φ h x).det)
    (hv : matVecMul (euclideanHessian φ x) v = κ • v) (hv0 : v ≠ 0) : 1 - h * κ ≠ 0 := by
  intro hzero
  have hWv : matVecMul (weingartenRetractMatrix φ h x) v = 0 := by
    rw [matVecMul_weingartenRetractMatrix_of_eigenvector hv, hzero, zero_smul]
  exact hv0 (by rw [← matVecMul_inv_mul hdet v, hWv, matVecMul_zero])

/-- If $W^-_{\varphi,h}(x)$ is invertible, $H_\varphi(x) v = \kappa v$, and $1 - h\kappa \ne 0$,
then $(I - h H_\varphi(x))^{-1} v = (1 - h\kappa)^{-1} v$. -/
theorem matVecMul_weingartenRetractMatrix_inv_of_eigenvector {x v : EuclideanSpace ℝ (Fin d)}
    {h κ : ℝ} (hdet : IsUnit (weingartenRetractMatrix φ h x).det)
    (hv : matVecMul (euclideanHessian φ x) v = κ • v) (hκ : 1 - h * κ ≠ 0) :
    matVecMul (weingartenRetractMatrix φ h x)⁻¹ v = (1 - h * κ)⁻¹ • v := by
  have h1 := matVecMul_inv_mul hdet v
  rw [matVecMul_weingartenRetractMatrix_of_eigenvector hv, matVecMul_smul] at h1
  calc matVecMul (weingartenRetractMatrix φ h x)⁻¹ v
      = (1 - h * κ)⁻¹ • ((1 - h * κ) • matVecMul (weingartenRetractMatrix φ h x)⁻¹ v) := by
        rw [smul_smul, inv_mul_cancel₀ hκ, one_smul]
    _ = (1 - h * κ)⁻¹ • v := by rw [h1]

/-- On an open $C^2$ eikonal set, $(I - h H_\varphi(x))^{-1} \nabla\varphi(x) = \nabla\varphi(x)$
whenever $I - h H_\varphi(x)$ is invertible. -/
theorem matVecMul_weingartenRetractMatrix_inv_gradient_eq {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) {h : ℝ}
    (hdet : IsUnit (weingartenRetractMatrix φ h x).det) :
    matVecMul (weingartenRetractMatrix φ h x)⁻¹ (gradient φ x) = gradient φ x := by
  simpa using matVecMul_weingartenRetractMatrix_inv_of_eigenvector (κ := 0) hdet
    (by simpa using matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx) (by norm_num)

/-- General $(d+1)$-dimensional principal-curvature orthonormal frame: at any point $x$ of an open
$C^2$ eikonal set, there exist principal curvatures $\kappa \colon \mathrm{Fin}\,d \to \mathbb{R}$
and an orthonormal basis $b$ of $\mathbb{R}^{d+1}$ with $b(\mathrm{last}) = \nabla\varphi(x)$
diagonalizing $H_\varphi(x)$, yielding $\det(I - h H_\varphi(x)) = \prod_i (1 - h\kappa_i)$. -/
theorem exists_principal_orthonormalBasis {φ : EuclideanSpace ℝ (Fin (d + 1)) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin (d + 1)))} (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U)
    (heik : IsEikonalOn φ U) {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ U) :
    ∃ (κ : Fin d → ℝ) (b : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1)))),
      b (Fin.last d) = gradient φ x ∧
      (∀ i : Fin d, matVecMul (euclideanHessian φ x) (b i.castSucc) = κ i • b i.castSucc) ∧
      (∀ h : ℝ, (weingartenRetractMatrix φ h x).det = ∏ i : Fin d, (1 - h * κ i)) := by
  set n : EuclideanSpace ℝ (Fin (d + 1)) := gradient φ x
  have hn_norm : ‖n‖ = 1 := heik.2 x hx
  have hn_ne : n ≠ 0 := fun h0 ↦ by rw [h0, norm_zero] at hn_norm; norm_num at hn_norm
  set H := euclideanHessian φ x
  have hH_symm : H.IsSymm := euclideanHessian_isSymm ((hC2 x hx).contDiffAt (hU.mem_nhds hx))
  have hHn : matVecMul H n = 0 := matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin (d + 1))) := (ℝ ∙ n)ᗮ
  have hT_inv : ∀ v : T, matVecMul H (v : EuclideanSpace ℝ (Fin (d + 1))) ∈ T := fun v ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_matVecMul_of_isSymm hH_symm,
      hHn, inner_zero_right]
  let L_T : T →ₗ[ℝ] T :=
    { toFun := fun v ↦ ⟨matVecMul H v.1, hT_inv v⟩
      map_add' := fun u v ↦ Subtype.ext (matVecMul_add H u.1 v.1)
      map_smul' := fun c v ↦ Subtype.ext (matVecMul_smul H c v.1) }
  have hLT_symm : L_T.IsSymmetric := fun u v ↦ inner_matVecMul_of_isSymm hH_symm u.1 v.1
  have hfin_span : Module.finrank ℝ (ℝ ∙ n) = 1 := finrank_span_singleton hn_ne
  have hfin_add := Submodule.finrank_add_finrank_orthogonal (ℝ ∙ n)
  have hfin_E : Module.finrank ℝ (EuclideanSpace ℝ (Fin (d + 1))) = d + 1 := by simp
  have hfin_T : Module.finrank ℝ T = d := by change Module.finrank ℝ (ℝ ∙ n)ᗮ = d; omega
  set bT := hLT_symm.eigenvectorBasis hfin_T; set κ := hLT_symm.eigenvalues hfin_T
  let f : Fin (d + 1) → EuclideanSpace ℝ (Fin (d + 1)) :=
    Fin.snoc (fun i : Fin d ↦ (bT i : EuclideanSpace ℝ (Fin (d + 1)))) n
  have hf_orth : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]; intro i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [f, hn_norm]
    · have h0 : ⟪n, (bT j' : EuclideanSpace ℝ (Fin (d + 1)))⟫ = 0 := by
        rw [real_inner_comm]; exact (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (bT j').2
      simp [f, h0, (Fin.castSucc_ne_last j').symm]
    · have h0 := (Submodule.mem_orthogonal_singleton_iff_inner_left).mp (bT i').2
      simp [f, h0, Fin.castSucc_ne_last i']
    · simpa [f, Fin.castSucc_inj] using (orthonormal_iff_ite.mp bT.orthonormal) i' j'
  let b_lin := basisOfLinearIndependentOfCardEqFinrank hf_orth.linearIndependent (by simp [hfin_E])
  let b : OrthonormalBasis (Fin (d + 1)) ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    b_lin.toOrthonormalBasis
      (by simpa [b_lin, coe_basisOfLinearIndependentOfCardEqFinrank] using hf_orth)
  have hb_apply (k : Fin (d + 1)) : b k = f k := by
    simp [b, b_lin, Module.Basis.coe_toOrthonormalBasis,
      coe_basisOfLinearIndependentOfCardEqFinrank]
  have hb_last : b (Fin.last d) = n := by simp [hb_apply, f]
  have hb_cast (i : Fin d) : matVecMul H (b i.castSucc) = κ i • b i.castSucc := by
    simpa only [hb_apply, f, Fin.snoc_castSucc, L_T, LinearMap.coe_mk, AddHom.coe_mk,
      Submodule.coe_smul_of_tower, RCLike.ofReal_real_eq_id, id_eq] using
      congrArg Subtype.val (hLT_symm.apply_eigenvectorBasis hfin_T i)
  refine ⟨κ, b, hb_last, hb_cast, fun h ↦ ?_⟩
  let W := weingartenRetractMatrix φ h x
  let L_W : EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
    (Matrix.toEuclideanCLM (𝕜 := ℝ) W).toLinearMap
  let diagVals : Fin (d + 1) → ℝ := Fin.snoc (fun i : Fin d ↦ 1 - h * κ i) 1
  have hL_W (k : Fin (d + 1)) : L_W (b k) = diagVals k • b k := by
    refine Fin.lastCases ?_ (fun i ↦ ?_) k
    · change matVecMul W (b (Fin.last d)) = diagVals (Fin.last d) • b (Fin.last d)
      rw [hb_last, matVecMul_weingartenRetractMatrix_gradient_eq hU hC2 heik hx h]
      simp [diagVals, n]
    · change matVecMul W (b i.castSucc) = diagVals i.castSucc • b i.castSucc
      rw [matVecMul_weingartenRetractMatrix_of_eigenvector (hb_cast i)]; simp [diagVals]
  have hmat_b : LinearMap.toMatrix b.toBasis b.toBasis L_W = Matrix.diagonal diagVals := by
    ext j k
    rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis, hL_W,
      OrthonormalBasis.coe_toBasis_repr_apply, map_smul, PiLp.smul_apply, b.repr_self,
      PiLp.single_apply, smul_eq_mul, Matrix.diagonal_apply]
    by_cases hjk : j = k <;> simp [hjk]
  have hmat_std : LinearMap.toMatrix (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis
      (EuclideanSpace.basisFun (Fin (d + 1)) ℝ).toBasis L_W = W := by
    ext i j; simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr, L_W,
      ContinuousLinearMap.coe_coe, ← matVecMul_def, ← stdBasisVec_eq_basisFun,
      matVecMul_stdBasisVec_apply]
  have hdet_eq : W.det = (Matrix.diagonal diagVals).det := by
    rw [← hmat_std, LinearMap.det_toMatrix, ← LinearMap.det_toMatrix b.toBasis L_W, hmat_b]
  rw [hdet_eq, Matrix.det_diagonal, Fin.prod_univ_castSucc]; simp [diagVals]

/-- **Three-dimensional principal frame theorem**: at any point $x$ of an open $C^2$ eikonal set
in $\mathbb{R}^3$ where $W^-_{\varphi,h}(x) = I - h H_\varphi(x)$ is invertible, there exist
principal curvatures $\kappa_1, \kappa_2$, principal tangent directions $p_1, p_2$, and an
orthonormal basis $b$ with $(b_0, b_1, b_2) = (p_1, p_2, \nabla\varphi(x))$ diagonalizing
$H_\varphi(x)$ and $(I - h H_\varphi(x))^{-1}$, with $\det W^-_{\varphi,h}(x) =
(1 - h\kappa_1)(1 - h\kappa_2)$ and every real eigenvalue of $(I - h H_\varphi(x))^{-1}$ in
$\{(1 - h\kappa_1)^{-1}, (1 - h\kappa_2)^{-1}, 1\}$. -/
theorem exists_principalFrame_fin3 {φ : EuclideanSpace ℝ (Fin 3) → ℝ}
    {U : Set (EuclideanSpace ℝ (Fin 3))} (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U)
    (heik : IsEikonalOn φ U) {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ U) {h : ℝ}
    (hdet : IsUnit (weingartenRetractMatrix φ h x).det) :
    ∃ (κ₁ κ₂ : ℝ) (p₁ p₂ : EuclideanSpace ℝ (Fin 3))
      (b : OrthonormalBasis (Fin 3) ℝ (EuclideanSpace ℝ (Fin 3))),
      b 0 = p₁ ∧ b 1 = p₂ ∧ b 2 = gradient φ x ∧
      matVecMul (euclideanHessian φ x) p₁ = κ₁ • p₁ ∧
      matVecMul (euclideanHessian φ x) p₂ = κ₂ • p₂ ∧
      matVecMul (euclideanHessian φ x) (gradient φ x) = 0 ∧
      1 - h * κ₁ ≠ 0 ∧ 1 - h * κ₂ ≠ 0 ∧
      matVecMul (weingartenRetractMatrix φ h x)⁻¹ p₁ = (1 - h * κ₁)⁻¹ • p₁ ∧
      matVecMul (weingartenRetractMatrix φ h x)⁻¹ p₂ = (1 - h * κ₂)⁻¹ • p₂ ∧
      matVecMul (weingartenRetractMatrix φ h x)⁻¹ (gradient φ x) = gradient φ x ∧
      (weingartenRetractMatrix φ h x).det = (1 - h * κ₁) * (1 - h * κ₂) ∧
      (∀ (μ : ℝ) (v : EuclideanSpace ℝ (Fin 3)), v ≠ 0 →
        matVecMul (weingartenRetractMatrix φ h x)⁻¹ v = μ • v →
        μ = (1 - h * κ₁)⁻¹ ∨ μ = (1 - h * κ₂)⁻¹ ∨ μ = 1) := by
  obtain ⟨κ, b, hb_last, hb_eig, hdet_prod⟩ := exists_principal_orthonormalBasis hU hC2 heik hx
  have hb2 : b 2 = gradient φ x := hb_last
  have hp₁ : matVecMul (euclideanHessian φ x) (b 0) = κ 0 • b 0 := hb_eig 0
  have hp₂ : matVecMul (euclideanHessian φ x) (b 1) = κ 1 • b 1 := hb_eig 1
  have hκ₁ := one_sub_mul_ne_zero_of_isUnit_det_weingartenRetractMatrix hdet hp₁
    (b.orthonormal.ne_zero 0)
  have hκ₂ := one_sub_mul_ne_zero_of_isUnit_det_weingartenRetractMatrix hdet hp₂
    (b.orthonormal.ne_zero 1)
  have hinv₁ := matVecMul_weingartenRetractMatrix_inv_of_eigenvector hdet hp₁ hκ₁
  have hinv₂ := matVecMul_weingartenRetractMatrix_inv_of_eigenvector hdet hp₂ hκ₂
  have hinvn := matVecMul_weingartenRetractMatrix_inv_gradient_eq hU hC2 heik hx hdet
  refine ⟨κ 0, κ 1, b 0, b 1, b, rfl, rfl, hb2, hp₁, hp₂,
    matVecMul_euclideanHessian_gradient_eq_zero hU hC2 heik hx, hκ₁, hκ₂, hinv₁, hinv₂, hinvn,
    by simpa [Fin.prod_univ_two] using hdet_prod h, fun μ v hv0 hμ ↦ ?_⟩
  have hW_symm : (weingartenRetractMatrix φ h x)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv,
      (weingartenRetractMatrix_isSymm ((hC2 x hx).contDiffAt (hU.mem_nhds hx)) h).eq]
  have hcoeff (k : Fin 3) :
      ⟪matVecMul (weingartenRetractMatrix φ h x)⁻¹ (b k), v⟫ = μ * ⟪b k, v⟫ := by
    rw [inner_matVecMul_of_isSymm hW_symm, hμ, real_inner_smul_right]
  by_cases hc0 : ⟪b 0, v⟫ ≠ 0
  · have h0 := (hcoeff 0).symm; rw [hinv₁, real_inner_smul_left] at h0
    exact Or.inl (mul_right_cancel₀ hc0 h0)
  · by_cases hc1 : ⟪b 1, v⟫ ≠ 0
    · have h1 := (hcoeff 1).symm; rw [hinv₂, real_inner_smul_left] at h1
      exact Or.inr (Or.inl (mul_right_cancel₀ hc1 h1))
    · by_cases hc2 : ⟪b 2, v⟫ ≠ 0
      · have h2 := (hcoeff 2).symm; rw [hb2, hinvn] at h2
        exact Or.inr (Or.inr (mul_right_cancel₀ hc2 (by simpa [hb2] using h2)))
      · push Not at hc0 hc1 hc2; exfalso; apply hv0
        have hsum := b.sum_repr' v; rw [Fin.sum_univ_three, hc0, hc1, hc2] at hsum
        simpa using hsum.symm

end WeingartenSpectrum

/-! ### Tube Jacobian, Weingarten pushforward, and exact Piola divergence identities -/

section TubeJacobianAndPiola

variable {d : ℕ}

/-- The tube Jacobian $J_\varphi(x) = \det(I - \varphi(x) H_\varphi(x))$. -/
noncomputable def tubeJacobian (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (weingartenRetractMatrix φ (φ x) x).det

lemma tubeJacobian_def (φ : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    tubeJacobian φ x = (weingartenRetractMatrix φ (φ x) x).det := rfl

lemma tubeJacobian_of_mem_levelSet_zero {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ levelSet φ 0) : tubeJacobian φ x = 1 := by
  simp [tubeJacobian_def, mem_levelSet_iff.mp hx]

/-- The Weingarten pushforward vector field
$\widetilde{F}(x) = (I - \varphi(x) H_\varphi(x))^{-1} F(P_\varphi(x))$. -/
noncomputable def pushforwardField (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  matVecMul (weingartenRetractMatrix φ (φ x) x)⁻¹ (F (closestPointMap φ x))

lemma pushforwardField_def (φ : EuclideanSpace ℝ (Fin d) → ℝ)
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) (x : EuclideanSpace ℝ (Fin d)) :
    pushforwardField φ F x =
      matVecMul (weingartenRetractMatrix φ (φ x) x)⁻¹ (F (closestPointMap φ x)) := rfl

lemma pushforwardField_of_mem_levelSet_zero {φ : EuclideanSpace ℝ (Fin d) → ℝ}
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ levelSet φ 0) :
    pushforwardField φ F x = F x := by
  simp [pushforwardField_def, mem_levelSet_iff.mp hx, closestPointMap_of_mem_levelSet_zero hx]

variable {φ : EuclideanSpace ℝ (Fin d) → ℝ}

/-- On an open $C^2$ eikonal tube, `tubeJacobian φ x` is a unit (in particular nonzero). -/
theorem isUnit_tubeJacobian {R : ℝ} (hcont : Continuous φ) (hC2 : ContDiffOn ℝ 2 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openTube φ R) : IsUnit (tubeJacobian φ x) :=
  isUnit_det_weingartenRetractMatrix_self hcont hC2 heik hx

theorem tubeJacobian_ne_zero {R : ℝ} (hcont : Continuous φ) (hC2 : ContDiffOn ℝ 2 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openTube φ R) : tubeJacobian φ x ≠ 0 :=
  (isUnit_tubeJacobian hcont hC2 heik hx).ne_zero

open scoped Matrix.Norms.Operator in
/-- If $\varphi$ is $C^{n+2}$ on an open set $U$, then `tubeJacobian φ` is $C^n$ on $U$. -/
theorem contDiffOn_tubeJacobian {U : Set (EuclideanSpace ℝ (Fin d))} {n : ℕ} (hU : IsOpen U)
    (hφ : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) φ U) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (tubeJacobian φ) U := by
  rw [show tubeJacobian φ = fun x ↦ (weingartenRetractMatrix φ (φ x) x).det from
    funext (tubeJacobian_def φ)]
  exact Matrix.contDiff_det.comp_contDiffOn (contDiffOn_weingartenRetractMatrix_self hU hφ)

/-- On an open $C^2$ eikonal tube, `tubeJacobian φ x > 0` everywhere in the tube. -/
theorem tubeJacobian_pos {R : ℝ} (hcont : Continuous φ) (hC2 : ContDiffOn ℝ 2 φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R)) {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ openTube φ R) : 0 < tubeJacobian φ x := by
  have hJ_cont := (contDiffOn_tubeJacobian (n := 0) (isOpen_openTube hcont R) hC2).continuousOn
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun s ↦ normalRay φ x (-(s * φ x))
  have hγ_cont : Continuous γ := by
    rw [show γ = fun s ↦ x + (-(s * φ x)) • gradient φ x from funext fun s ↦ normalRay_def _ _ _]
    fun_prop
  have hseg := normalRay_mem_openTube hcont hC2 heik hx (t := -φ x)
    (by simpa using lt_of_le_of_lt (abs_nonneg (φ x)) hx)
  have hγ_maps : MapsTo γ (Icc 0 1) (openTube φ R) := fun s hs ↦ by
    apply hseg (-(s * φ x))
    by_cases hφx : 0 ≤ φ x
    · rw [uIcc_of_ge (by linarith)]; exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
    · push Not at hφx
      rw [uIcc_of_le (by linarith)]; exact ⟨by nlinarith [hs.1, hs.2], by nlinarith [hs.1, hs.2]⟩
  have h1 : (tubeJacobian φ ∘ γ) 1 = 1 := by
    change tubeJacobian φ (normalRay φ x (-(1 * φ x))) = 1
    rw [one_mul, ← closestPointMap_eq_normalRay]
    exact tubeJacobian_of_mem_levelSet_zero (closestPointMap_mem_levelSet_zero hcont hC2 heik hx)
  by_contra hle; push Not at hle
  obtain ⟨s, hs, hJs⟩ := intermediate_value_Icc (zero_le_one : (0 : ℝ) ≤ 1)
    (hJ_cont.comp hγ_cont.continuousOn hγ_maps)
    (show (0 : ℝ) ∈ Icc ((tubeJacobian φ ∘ γ) 0) ((tubeJacobian φ ∘ γ) 1) by
      rw [h1]; simpa [γ] using And.intro hle (zero_le_one : (0 : ℝ) ≤ 1))
  exact tubeJacobian_ne_zero hcont hC2 heik (hγ_maps hs) hJs

/-- Where `weingartenRetractMatrix φ (φ x) x` is invertible,
$J_\varphi(x)\,\widetilde{F}(x) = \mathrm{adj}(I - \varphi(x) H_\varphi(x))\,F(P_\varphi(x))$. -/
theorem tubeJacobian_smul_pushforwardField_eq_adjugate
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hdet : IsUnit (weingartenRetractMatrix φ (φ x) x).det) :
    tubeJacobian φ x • pushforwardField φ F x =
      matVecMul (weingartenRetractMatrix φ (φ x) x).adjugate (F (closestPointMap φ x)) := by
  rw [tubeJacobian_def, pushforwardField_def, ← smul_matVecMul]; congr 1
  exact (Matrix.adjugate_eq_det_smul_of_mul_eq_one (Matrix.mul_nonsing_inv _ hdet)).symm

/-- On an open $C^2$ eikonal tube, the Weingarten pushforward preserves the normal component. -/
theorem inner_pushforwardField_gradient_eq {R : ℝ} (hcont : Continuous φ)
    (hC2 : ContDiffOn ℝ 2 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    (F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ openTube φ R) :
    ⟪pushforwardField φ F x, gradient φ x⟫ =
      ⟪F (closestPointMap φ x), gradient φ (closestPointMap φ x)⟫ := by
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  have hW_symm : (weingartenRetractMatrix φ (φ x) x)⁻¹.IsSymm := by
    rw [Matrix.IsSymm, Matrix.transpose_nonsing_inv,
      (weingartenRetractMatrix_isSymm ((hC2 x hx).contDiffAt (hU.mem_nhds hx)) (φ x)).eq]
  rw [pushforwardField_def, inner_matVecMul_of_isSymm hW_symm,
    matVecMul_weingartenRetractMatrix_inv_gradient_eq hU hC2 heik hx
      (isUnit_det_weingartenRetractMatrix_self hcont hC2 heik hx),
    gradient_closestPointMap_eq hcont hC2 heik hx]

/-- On an open $C^{n+2}$ eikonal tube, if $F$ is $C^n$ on the tube, then `pushforwardField φ F` is
$C^n$ on the tube. -/
theorem contDiffOn_pushforwardField {R : ℝ} {n : ℕ} (hcont : Continuous φ)
    (hφ : ContDiffOn ℝ ((n + 2 : ℕ) : WithTop ℕ∞) φ (openTube φ R))
    (heik : IsEikonalOn φ (openTube φ R))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hF : ContDiffOn ℝ (n : WithTop ℕ∞) F (openTube φ R)) :
    ContDiffOn ℝ (n : WithTop ℕ∞) (pushforwardField φ F) (openTube φ R) := by
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  have hC2 : ContDiffOn ℝ 2 φ (openTube φ R) := hφ.of_le (by exact_mod_cast Nat.le_add_left 2 n)
  have hP := contDiffOn_closestPointMap hU (hφ.of_le (by exact_mod_cast Nat.le_succ (n + 1)))
  have hmaps : MapsTo (closestPointMap φ) (openTube φ R) (openTube φ R) := fun x hx ↦ by
    have h0 := closestPointMap_mem_levelSet_zero hcont hC2 heik hx
    simpa [mem_openTube_iff, mem_levelSet_iff.mp h0] using lt_of_le_of_lt (abs_nonneg (φ x)) hx
  have hFP := hF.comp hP hmaps
  have hcoord (i : Fin d) : ContDiffOn ℝ (n : WithTop ℕ∞)
      (fun x ↦ pushforwardField φ F x i) (openTube φ R) := by
    rw [show (fun x ↦ pushforwardField φ F x i) = fun x ↦
        ∑ j : Fin d, (weingartenRetractMatrix φ (φ x) x)⁻¹ i j * F (closestPointMap φ x) j
      from funext fun x ↦ by rw [pushforwardField_def, matVecMul_apply]]
    exact ContDiffOn.sum fun j _ ↦
      (contDiffOn_weingartenRetractMatrix_self_inv_apply hcont hφ heik i j).mul
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).contDiff.comp_contDiffOn hFP)
  let toLp := (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
  exact (toLp.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hcoord)).congr fun _ _ ↦ by ext i; rfl

private lemma matVecMul_adjugate_gradient_eq {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U) (heik : IsEikonalOn φ U)
    {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U) (t : ℝ) :
    matVecMul (weingartenRetractMatrix φ t x).adjugate (gradient φ x) =
      (weingartenRetractMatrix φ t x).det • gradient φ x := by
  calc matVecMul (weingartenRetractMatrix φ t x).adjugate (gradient φ x)
      = matVecMul ((weingartenRetractMatrix φ t x).adjugate * weingartenRetractMatrix φ t x)
          (gradient φ x) := by
        rw [matVecMul_mul, matVecMul_weingartenRetractMatrix_gradient_eq hU hC2 heik hx t]
    _ = (weingartenRetractMatrix φ t x).det • gradient φ x := by
        rw [Matrix.adjugate_mul, smul_matVecMul, matVecMul_one]

private lemma differentiableAt_weingartenRetractMatrix_apply {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hC3 : ContDiffOn ℝ 3 φ U) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U)
    (h : ℝ) (i j : Fin d) :
    DifferentiableAt ℝ (fun y ↦ weingartenRetractMatrix φ h y i j) x₀ := by
  have hdH := ((contDiffOn_euclideanHessian_apply (n := 1) hU hC3 i j x₀ hx₀).contDiffAt
    (hU.mem_nhds hx₀)).differentiableAt one_ne_zero
  rw [show (fun y ↦ weingartenRetractMatrix φ h y i j) =
      fun y ↦ (if i = j then (1 : ℝ) else 0) - h * euclideanHessian φ y i j from
    funext fun y ↦ weingartenRetractMatrix_apply φ h y i j]
  exact (differentiableAt_const _).fun_sub ((differentiableAt_const _).fun_mul hdH)

private lemma fderiv_euclideanHessian_comm {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hC3 : ContDiffOn ℝ 3 φ U) {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ U)
    (j k l : Fin d) :
    fderiv ℝ (fun y ↦ euclideanHessian φ y k l) x (stdBasisVec j) =
      fderiv ℝ (fun y ↦ euclideanHessian φ y j l) x (stdBasisVec k) := by
  have hC2 : ContDiffOn ℝ 2 φ U := hC3.of_le (by norm_num)
  have hev (a : Fin d) : (fun y ↦ euclideanHessian φ y a l) =ᶠ[𝓝 x]
      fun y ↦ fderiv ℝ (fun z ↦ gradient φ z l) y (stdBasisVec a) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [← (euclideanHessian_isSymm ((hC2 y hy).contDiffAt (hU.mem_nhds hy))).apply a l,
      euclideanHessian_apply, stdBasisVec_def]
  rw [(hev k).fderiv_eq, (hev j).fderiv_eq]
  let g_l : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ gradient φ z l
  have hg2 : ContDiffAt ℝ 2 g_l x :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) l).contDiff.contDiffAt.comp x
      (contDiffAt_gradient_of_contDiffAt (n := 2)
        (by simpa using (hC3 x hx).contDiffAt (hU.mem_nhds hx)))
  have hd_fd := (hg2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have heval (a b : Fin d) : fderiv ℝ (fun y ↦ fderiv ℝ g_l y (stdBasisVec a)) x (stdBasisVec b) =
      fderiv ℝ (fderiv ℝ g_l) x (stdBasisVec b) (stdBasisVec a) :=
    congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (stdBasisVec b))
      ((ContinuousLinearMap.apply ℝ ℝ (stdBasisVec a)).hasFDerivAt.comp x hd_fd.hasFDerivAt).fderiv
  rw [heval k j, heval j k]
  exact (hg2.isSymmSndFDerivAt (by simp)).eq (stdBasisVec j) (stdBasisVec k)

private lemma sum_fderiv_adjugate_weingartenRetractMatrix_eq_zero
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hC3 : ContDiffOn ℝ 3 φ U)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U) (h : ℝ) (j : Fin d) :
    ∑ i : Fin d, fderiv ℝ (fun y ↦ (weingartenRetractMatrix φ h y).adjugate i j) x₀
      (stdBasisVec i) = 0 := by
  have hC2 : ContDiffOn ℝ 2 φ U := hC3.of_le (by norm_num)
  have hcomm (a k l : Fin d) :
      fderiv ℝ (fun y ↦ weingartenRetractMatrix φ h y k l) x₀ (stdBasisVec a) =
        fderiv ℝ (fun y ↦ weingartenRetractMatrix φ h y a l) x₀ (stdBasisVec k) := by
    have hdH (b : Fin d) := ((contDiffOn_euclideanHessian_apply (n := 1) hU hC3 b l x₀
      hx₀).contDiffAt (hU.mem_nhds hx₀)).differentiableAt one_ne_zero
    have hrew (b : Fin d) : (fun y ↦ weingartenRetractMatrix φ h y b l) =
        fun y ↦ (if b = l then (1 : ℝ) else 0) - h * euclideanHessian φ y b l :=
      funext fun y ↦ weingartenRetractMatrix_apply φ h y b l
    rw [hrew k, hrew a, fderiv_const_sub, fderiv_const_sub, fderiv_const_mul (hdH k),
      fderiv_const_mul (hdH a)]
    simp only [neg_apply, smul_apply, smul_eq_mul, fderiv_euclideanHessian_comm hU hC3 hx₀ a k l]
  have hsymm_eq (i : Fin d) :
      fderiv ℝ (fun y ↦ (weingartenRetractMatrix φ h y).adjugate i j) x₀ (stdBasisVec i) =
        fderiv ℝ (fun y ↦ (weingartenRetractMatrix φ h y).adjugate j i) x₀ (stdBasisVec i) := by
    have hev : (fun y ↦ (weingartenRetractMatrix φ h y).adjugate i j) =ᶠ[𝓝 x₀]
        fun y ↦ (weingartenRetractMatrix φ h y).adjugate j i := by
      filter_upwards [hU.mem_nhds hx₀] with y hy
      have hadj : (weingartenRetractMatrix φ h y).adjugate.IsSymm := by
        rw [Matrix.IsSymm, Matrix.adjugate_transpose,
          (weingartenRetractMatrix_isSymm ((hC2 y hy).contDiffAt (hU.mem_nhds hy)) h).eq]
      exact (hadj.apply i j).symm
    rw [hev.fderiv_eq]
  simp_rw [hsymm_eq]
  exact Matrix.sum_fderiv_adjugate_eq_zero_of_comm (fun y ↦ weingartenRetractMatrix φ h y)
    stdBasisVec x₀ (differentiableAt_weingartenRetractMatrix_apply hU hC3 hx₀ h) hcomm j

private lemma tangentProjMatrix_comm_adjugate_weingartenRetractMatrix
    {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) (hC2 : ContDiffOn ℝ 2 φ U)
    (heik : IsEikonalOn φ U) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U) (h : ℝ) :
    tangentProjMatrix φ x₀ * (weingartenRetractMatrix φ h x₀).adjugate =
      (weingartenRetractMatrix φ h x₀).adjugate * tangentProjMatrix φ x₀ := by
  set W₀ := weingartenRetractMatrix φ h x₀; set n := gradient φ x₀
  have hadj_symm : W₀.adjugate.IsSymm := by
    rw [Matrix.IsSymm, Matrix.adjugate_transpose,
      (weingartenRetractMatrix_isSymm ((hC2 x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)) h).eq]
  have hadj_n (i : Fin d) : ∑ k : Fin d, W₀.adjugate i k * n k = W₀.det * n i := by
    simpa only [matVecMul_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun z : EuclideanSpace ℝ (Fin d) ↦ z i)
        (matVecMul_adjugate_gradient_eq hU hC2 heik hx₀ h)
  rw [tangentProjMatrix_def, outerProd_eq_vecMulVec, Matrix.sub_mul, Matrix.mul_sub,
    Matrix.one_mul, Matrix.mul_one]
  ext i j; simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.vecMulVec_apply]; congr 1
  calc ∑ k : Fin d, n i * n k * W₀.adjugate k j
      = n i * ∑ k : Fin d, W₀.adjugate j k * n k := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [hadj_symm.apply k j]; ring
    _ = (∑ k : Fin d, W₀.adjugate i k * n k) * n j := by rw [hadj_n j, hadj_n i]; ring
    _ = ∑ k : Fin d, W₀.adjugate i k * (n k * n j) := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ ↦ by ring

private lemma euclideanDiv_adjugate_varying_eq_fixed {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hC3 : ContDiffOn ℝ 3 φ U) (heik : IsEikonalOn φ U)
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U)
    {v : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hv : DifferentiableAt ℝ v x₀) (hv_tang : ⟪v x₀, gradient φ x₀⟫ = 0) :
    euclideanDiv (fun x ↦ matVecMul (weingartenRetractMatrix φ (φ x) x).adjugate (v x)) x₀ =
      euclideanDiv (fun x ↦ matVecMul (weingartenRetractMatrix φ (φ x₀) x).adjugate (v x)) x₀ := by
  have hC2 : ContDiffOn ℝ 2 φ U := hC3.of_le (by norm_num)
  have hdφ := ((hC3 x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)).differentiableAt (by norm_num)
  have hdH (i j : Fin d) := ((contDiffOn_euclideanHessian_apply (n := 1) hU hC3 i j x₀
    hx₀).contDiffAt (hU.mem_nhds hx₀)).differentiableAt one_ne_zero
  set h := φ x₀; set n := gradient φ x₀; set H₀ := euclideanHessian φ x₀
  have hdW (i j : Fin d) :
      DifferentiableAt ℝ (fun y ↦ weingartenRetractMatrix φ (φ y) y i j) x₀ := by
    rw [show (fun y ↦ weingartenRetractMatrix φ (φ y) y i j) =
        fun y ↦ (if i = j then (1 : ℝ) else 0) - φ y * euclideanHessian φ y i j from
      funext fun y ↦ weingartenRetractMatrix_apply φ (φ y) y i j]
    exact (differentiableAt_const _).fun_sub (hdφ.fun_mul (hdH i j))
  have hdAdj := Matrix.differentiableAt_adjugate_apply _ x₀ hdW
  have hdAdjh := Matrix.differentiableAt_adjugate_apply _ x₀
    (differentiableAt_weingartenRetractMatrix_apply hU hC3 hx₀ h)
  have hdv (j : Fin d) : DifferentiableAt ℝ (fun y ↦ v y j) x₀ :=
    (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).differentiableAt.comp x₀ hv
  let adjEntry (i j : Fin d) (p : ℝ × (Fin d → Fin d → ℝ)) : ℝ :=
    (1 - p.1 • Matrix.of p.2).adjugate i j
  have hd_adjEntry (i j : Fin d) : DifferentiableAt ℝ (adjEntry i j) (h, fun a b ↦ H₀ a b) := by
    refine Matrix.differentiableAt_adjugate_apply
      (fun p : ℝ × (Fin d → Fin d → ℝ) ↦ 1 - p.1 • Matrix.of p.2) _ (fun a b ↦ ?_) i j
    rw [show (fun p : ℝ × (Fin d → Fin d → ℝ) ↦ (1 - p.1 • Matrix.of p.2) a b) =
        fun p ↦ (if a = b then (1 : ℝ) else 0) - p.1 * p.2 a b from
      funext fun p ↦ by simp [Matrix.one_apply]]
    let coord : ℝ × (Fin d → Fin d → ℝ) →L[ℝ] ℝ :=
      (ContinuousLinearMap.proj (R := ℝ) b).comp ((ContinuousLinearMap.proj (R := ℝ) a).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin d → Fin d → ℝ)))
    exact (differentiableAt_const _).fun_sub (differentiableAt_fst.fun_mul coord.differentiableAt)
  let C : Matrix (Fin d) (Fin d) ℝ :=
    Matrix.of fun i j ↦ fderiv ℝ (adjEntry i j) (h, fun a b ↦ H₀ a b) (1, 0)
  have hline (i j : Fin d) :
      HasDerivAt (fun t : ℝ ↦ (weingartenRetractMatrix φ t x₀).adjugate i j) (C i j) h := by
    have hd := ((hd_adjEntry i j).hasFDerivAt.comp h
      ((hasFDerivAt_id (𝕜 := ℝ) h).prodMk (hasFDerivAt_const (fun a b ↦ H₀ a b) h))).hasDerivAt
    convert hd using 1
    · ext t; simp only [Function.comp_apply, adjEntry, weingartenRetractMatrix_def]; rfl
    · simp [C]
  have hd_Hpi : DifferentiableAt ℝ (fun y a b ↦ euclideanHessian φ y a b) x₀ :=
    differentiableAt_pi.mpr fun a ↦ differentiableAt_pi.mpr fun b ↦ hdH a b
  have hfderiv_diff (i j : Fin d) (w : EuclideanSpace ℝ (Fin d)) :
      fderiv ℝ (fun y ↦ (weingartenRetractMatrix φ (φ y) y).adjugate i j -
        (weingartenRetractMatrix φ h y).adjugate i j) x₀ w = ⟪n, w⟫ * C i j := by
    have h1 : HasFDerivAt (fun y ↦ (weingartenRetractMatrix φ (φ y) y).adjugate i j)
        ((fderiv ℝ (adjEntry i j) (h, fun a b ↦ H₀ a b)).comp
          ((fderiv ℝ φ x₀).prod (fderiv ℝ (fun y a b ↦ euclideanHessian φ y a b) x₀))) x₀ := by
      convert (hd_adjEntry i j).hasFDerivAt.comp x₀ (hdφ.hasFDerivAt.prodMk hd_Hpi.hasFDerivAt)
        using 1
      ext y; simp only [Function.comp_apply, adjEntry, weingartenRetractMatrix_def]; rfl
    have h2 : HasFDerivAt (fun y ↦ (weingartenRetractMatrix φ h y).adjugate i j)
        ((fderiv ℝ (adjEntry i j) (h, fun a b ↦ H₀ a b)).comp
          ((0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod
            (fderiv ℝ (fun y a b ↦ euclideanHessian φ y a b) x₀))) x₀ := by
      convert (hd_adjEntry i j).hasFDerivAt.comp x₀
        ((hasFDerivAt_const h x₀).prodMk hd_Hpi.hasFDerivAt) using 1
      ext y; simp only [Function.comp_apply, adjEntry, weingartenRetractMatrix_def]; rfl
    rw [(h1.fun_sub h2).fderiv]
    simp only [sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      zero_apply]
    rw [← map_sub, Prod.mk_sub_mk, sub_zero, sub_self, fderiv_eq_inner_gradient hdφ w]
    have hpair : (⟪n, w⟫, (0 : Fin d → Fin d → ℝ)) = ⟪n, w⟫ • (1, 0) := by simp
    rw [hpair, map_smul, smul_eq_mul]; rfl
  have hdiv_diff (i : Fin d) :
      fderiv ℝ (fun y ↦ matVecMul (weingartenRetractMatrix φ (φ y) y).adjugate (v y) i) x₀
          (stdBasisVec i) -
        fderiv ℝ (fun y ↦ matVecMul (weingartenRetractMatrix φ h y).adjugate (v y) i) x₀
          (stdBasisVec i) = n i * ∑ j : Fin d, C i j * v x₀ j := by
    have hda : DifferentiableAt ℝ (fun y ↦
        matVecMul (weingartenRetractMatrix φ (φ y) y).adjugate (v y) i) x₀ := by
      rw [show (fun y ↦ matVecMul (weingartenRetractMatrix φ (φ y) y).adjugate (v y) i) =
          fun y ↦ ∑ j : Fin d, (weingartenRetractMatrix φ (φ y) y).adjugate i j * v y j from
        funext fun y ↦ matVecMul_apply _ _ i]
      exact DifferentiableAt.fun_sum fun j _ ↦ (hdAdj i j).fun_mul (hdv j)
    have hdb : DifferentiableAt ℝ (fun y ↦
        matVecMul (weingartenRetractMatrix φ h y).adjugate (v y) i) x₀ := by
      rw [show (fun y ↦ matVecMul (weingartenRetractMatrix φ h y).adjugate (v y) i) =
          fun y ↦ ∑ j : Fin d, (weingartenRetractMatrix φ h y).adjugate i j * v y j from
        funext fun y ↦ matVecMul_apply _ _ i]
      exact DifferentiableAt.fun_sum fun j _ ↦ (hdAdjh i j).fun_mul (hdv j)
    rw [← sub_apply, ← (hda.hasFDerivAt.fun_sub hdb.hasFDerivAt).fderiv,
      show (fun y ↦ matVecMul (weingartenRetractMatrix φ (φ y) y).adjugate (v y) i -
          matVecMul (weingartenRetractMatrix φ h y).adjugate (v y) i) =
          fun y ↦ ∑ j : Fin d, ((weingartenRetractMatrix φ (φ y) y).adjugate i j -
            (weingartenRetractMatrix φ h y).adjugate i j) * v y j from
        funext fun y ↦ by simp only [matVecMul_apply, ← Finset.sum_sub_distrib, sub_mul],
      fderiv_fun_sum fun j _ ↦ ((hdAdj i j).fun_sub (hdAdjh i j)).fun_mul (hdv j)]
    simp only [sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [fderiv_fun_mul ((hdAdj i j).fun_sub (hdAdjh i j)) (hdv j)]
    simp only [add_apply, smul_apply, smul_eq_mul, h, sub_self, zero_mul,
      hfderiv_diff, inner_stdBasisVec_right]; ring
  have hsum_zero : ∑ i : Fin d, n i * ∑ j : Fin d, C i j * v x₀ j = 0 := by
    have hconst : (fun t : ℝ ↦
        ∑ i : Fin d, n i * ∑ j : Fin d, (weingartenRetractMatrix φ t x₀).adjugate i j * v x₀ j) =
        fun _ ↦ (0 : ℝ) := funext fun t ↦ by
      have hadj_symm : (weingartenRetractMatrix φ t x₀).adjugate.IsSymm := by
        rw [Matrix.IsSymm, Matrix.adjugate_transpose,
          (weingartenRetractMatrix_isSymm ((hC2 x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)) t).eq]
      calc ∑ i : Fin d, n i * ∑ j : Fin d, (weingartenRetractMatrix φ t x₀).adjugate i j * v x₀ j
          = ⟪n, matVecMul (weingartenRetractMatrix φ t x₀).adjugate (v x₀)⟫ := by
            rw [EuclideanSpace.inner_eq_star_dotProduct]
            simp only [dotProduct, star_trivial, matVecMul_apply, mul_comm]
        _ = 0 := by
            rw [real_inner_comm, inner_matVecMul_of_isSymm hadj_symm,
              matVecMul_adjugate_gradient_eq hU hC2 heik hx₀ t, real_inner_smul_right,
              hv_tang, mul_zero]
    have hderiv : HasDerivAt (fun t : ℝ ↦
        ∑ i : Fin d, n i * ∑ j : Fin d, (weingartenRetractMatrix φ t x₀).adjugate i j * v x₀ j)
        (∑ i : Fin d, n i * ∑ j : Fin d, C i j * v x₀ j) h :=
      HasDerivAt.fun_sum fun i _ ↦
        (HasDerivAt.fun_sum fun j _ ↦ (hline i j).mul_const (v x₀ j)).const_mul _
    simpa [hconst, deriv_const] using hderiv.deriv.symm
  rw [euclideanDiv_def, euclideanDiv_def]
  exact sub_eq_zero.mp <| by
    rw [← Finset.sum_sub_distrib]; simpa only [← stdBasisVec_def, hdiv_diff] using hsum_zero

/-- **Exact Piola divergence identity**: on an open $C^3$ eikonal tube, for any vector field $F$
differentiable and tangential at $P_\varphi(x_0)$,
$$\mathrm{div}\bigl(J_\varphi\,\widetilde{F}\bigr)(x_0)
  = J_\varphi(x_0)\,\mathrm{div}_\Gamma F(P_\varphi(x_0)).$$ -/
theorem euclideanDiv_tubeJacobian_smul_pushforwardField {R : ℝ} (hcont : Continuous φ)
    (hC3 : ContDiffOn ℝ 3 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ openTube φ R)
    (hF_diff : DifferentiableAt ℝ F (closestPointMap φ x₀))
    (hF_tang : ⟪F (closestPointMap φ x₀), gradient φ (closestPointMap φ x₀)⟫ = 0) :
    euclideanDiv (fun x ↦ tubeJacobian φ x • pushforwardField φ F x) x₀ =
      tubeJacobian φ x₀ * tangentialDiv φ F (closestPointMap φ x₀) := by
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  have hC2 : ContDiffOn ℝ 2 φ (openTube φ R) := hC3.of_le (by norm_num)
  set h := φ x₀; set P₀ := closestPointMap φ x₀
  have hdiv_congr : euclideanDiv (fun x ↦ tubeJacobian φ x • pushforwardField φ F x) x₀ =
      euclideanDiv (fun x ↦ matVecMul (weingartenRetractMatrix φ (φ x) x).adjugate
        (F (closestPointMap φ x))) x₀ := by
    rw [euclideanDiv_def, euclideanDiv_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hev_i : (fun y ↦ (tubeJacobian φ y • pushforwardField φ F y) i) =ᶠ[𝓝 x₀]
        fun y ↦ matVecMul (weingartenRetractMatrix φ (φ y) y).adjugate
          (F (closestPointMap φ y)) i := by
      filter_upwards [hU.mem_nhds hx₀] with y hy
      rw [tubeJacobian_smul_pushforwardField_eq_adjugate F
        (isUnit_det_weingartenRetractMatrix_self hcont hC2 heik hy)]
    rw [hev_i.fderiv_eq]
  have hdP := differentiableAt_closestPointMap ((hC2 x₀ hx₀).contDiffAt (hU.mem_nhds hx₀))
  have hdFP : DifferentiableAt ℝ (fun x ↦ F (closestPointMap φ x)) x₀ := hF_diff.comp x₀ hdP
  have htang_x₀ : ⟪F P₀, gradient φ x₀⟫ = 0 := by
    rwa [← gradient_closestPointMap_eq hcont hC2 heik hx₀]
  rw [hdiv_congr, euclideanDiv_adjugate_varying_eq_fixed hU hC3 heik hx₀ hdFP htang_x₀]
  have htrace := Matrix.sum_fderiv_mulVec_eq_trace_of_sum_fderiv_eq_zero
    (fun y ↦ (weingartenRetractMatrix φ h y).adjugate)
    (fun y j ↦ F (closestPointMap φ y) j) stdBasisVec x₀
    (Matrix.differentiableAt_adjugate_apply _ x₀
      (differentiableAt_weingartenRetractMatrix_apply hU hC3 hx₀ h))
    (fun j ↦ (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).differentiableAt.comp x₀ hdFP)
    (sum_fderiv_adjugate_weingartenRetractMatrix_eq_zero hU hC3 hx₀ h)
  have hlhs_eq :
      euclideanDiv (fun x ↦ matVecMul (weingartenRetractMatrix φ h x).adjugate
        (F (closestPointMap φ x))) x₀ =
        ∑ i : Fin d, fderiv ℝ (fun y ↦ ((weingartenRetractMatrix φ h y).adjugate *ᵥ
          fun j ↦ F (closestPointMap φ y) j) i) x₀ (stdBasisVec i) := by
    rw [euclideanDiv_def]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show (fun y ↦ matVecMul (weingartenRetractMatrix φ h y).adjugate
        (F (closestPointMap φ y)) i) = fun y ↦ ((weingartenRetractMatrix φ h y).adjugate *ᵥ
          fun j ↦ F (closestPointMap φ y) j) i from
      funext fun y ↦ by simp [matVecMul_apply, Matrix.mulVec, dotProduct], stdBasisVec_def]
  rw [hlhs_eq, htrace]
  set W₀ := weingartenRetractMatrix φ h x₀; set P_n := tangentProjMatrix φ x₀
  let M_F : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun j k ↦ fderiv ℝ F P₀ (stdBasisVec k) j
  have hJv_eq : Matrix.of (fun j i ↦
      fderiv ℝ (fun y ↦ F (closestPointMap φ y) j) x₀ (stdBasisVec i)) = M_F * (W₀ * P_n) := by
    ext j i
    have hcoord : fderiv ℝ (fun y ↦ F (closestPointMap φ y) j) x₀ (stdBasisVec i) =
        fderiv ℝ F P₀ (fderiv ℝ (closestPointMap φ) x₀ (stdBasisVec i)) j :=
      congrArg (fun L : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ ↦ L (stdBasisVec i))
        ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).hasFDerivAt.comp x₀
          (hF_diff.hasFDerivAt.comp x₀ hdP.hasFDerivAt)).fderiv
    rw [Matrix.of_apply, hcoord, fderiv_closestPointMap_eq_matVecMul_tangentProj hU hC2 heik hx₀,
      ← matVecMul_mul, ← inner_stdBasisVec_left]
    set u := matVecMul (W₀ * P_n) (stdBasisVec i)
    conv_lhs => rw [← sum_smul_stdBasisVec u]
    rw [map_sum, inner_sum, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, real_inner_smul_right, inner_stdBasisVec_left,
      show u k = (W₀ * P_n) k i from matVecMul_stdBasisVec_apply (W₀ * P_n) k i, mul_comm]; rfl
  have hcomm : P_n * W₀.adjugate = W₀.adjugate * P_n :=
    tangentProjMatrix_comm_adjugate_weingartenRetractMatrix hU hC2 heik hx₀ h
  have htrace_collapse : (W₀.adjugate * (M_F * (W₀ * P_n))).trace = W₀.det * (P_n * M_F).trace := by
    calc (W₀.adjugate * (M_F * (W₀ * P_n))).trace
        = ((W₀.adjugate * M_F) * (W₀ * P_n)).trace := by rw [Matrix.mul_assoc]
      _ = ((W₀ * P_n) * (W₀.adjugate * M_F)).trace := Matrix.trace_mul_comm _ _
      _ = ((W₀ * (P_n * W₀.adjugate)) * M_F).trace := by simp only [Matrix.mul_assoc]
      _ = (((W₀ * W₀.adjugate) * P_n) * M_F).trace := by
          rw [hcomm]; simp only [Matrix.mul_assoc]
      _ = W₀.det * (P_n * M_F).trace := by
          rw [Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul,
            Matrix.trace_smul, smul_eq_mul]
  rw [hJv_eq, htrace_collapse, tubeJacobian_def]; congr 1
  rw [tangentialDiv_eq_sum_inner hF_diff, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hP_eq : tangentProjMatrix φ P₀ = P_n := by
    change tangentProjMatrix φ (closestPointMap φ x₀) = tangentProjMatrix φ x₀
    rw [tangentProjMatrix_def, tangentProjMatrix_def,
      gradient_closestPointMap_eq hcont hC2 heik hx₀]
  rw [hP_eq, Matrix.diag_apply, Matrix.mul_apply,
    inner_matVecMul_of_isSymm (tangentProjMatrix_isSymm φ x₀), inner_stdBasisVec_left,
    matVecMul_apply]
  exact Finset.sum_congr rfl fun k _ ↦ by
    rw [show M_F k i = fderiv ℝ F P₀ (stdBasisVec i) k from rfl]

/-- **Exact unweighted divergence identity for the Weingarten pushforward**: on an open $C^3$
eikonal tube, for any vector field $F$ differentiable and tangential at $P_\varphi(x_0)$,
$$\mathrm{div}\,\widetilde{F}(x_0)
  = \mathrm{div}_\Gamma F(P_\varphi(x_0))
    - J_\varphi(x_0)^{-1}\,\langle \nabla J_\varphi(x_0), \widetilde{F}(x_0) \rangle.$$ -/
theorem euclideanDiv_pushforwardField_eq {R : ℝ} (hcont : Continuous φ)
    (hC3 : ContDiffOn ℝ 3 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ openTube φ R)
    (hF_diff : DifferentiableAt ℝ F (closestPointMap φ x₀))
    (hF_tang : ⟪F (closestPointMap φ x₀), gradient φ (closestPointMap φ x₀)⟫ = 0) :
    euclideanDiv (pushforwardField φ F) x₀ =
      tangentialDiv φ F (closestPointMap φ x₀) -
        (tubeJacobian φ x₀)⁻¹ * ⟪gradient (tubeJacobian φ) x₀, pushforwardField φ F x₀⟫ := by
  have hU : IsOpen (openTube φ R) := isOpen_openTube hcont R
  have hC2 : ContDiffOn ℝ 2 φ (openTube φ R) := hC3.of_le (by norm_num)
  have hJ_ne := tubeJacobian_ne_zero hcont hC2 heik hx₀
  have hJ_diff := ((contDiffOn_tubeJacobian (n := 1) hU hC3 x₀ hx₀).contDiffAt
    (hU.mem_nhds hx₀)).differentiableAt one_ne_zero
  have hdFP : DifferentiableAt ℝ (fun x ↦ F (closestPointMap φ x)) x₀ :=
    hF_diff.comp x₀ (differentiableAt_closestPointMap ((hC2 x₀ hx₀).contDiffAt (hU.mem_nhds hx₀)))
  have hFtilde_diff : DifferentiableAt ℝ (pushforwardField φ F) x₀ := by
    have hcoord (i : Fin d) : DifferentiableAt ℝ (fun x ↦ pushforwardField φ F x i) x₀ := by
      rw [show (fun x ↦ pushforwardField φ F x i) = fun x ↦
          ∑ j : Fin d, (weingartenRetractMatrix φ (φ x) x)⁻¹ i j * F (closestPointMap φ x) j
        from funext fun x ↦ by rw [pushforwardField_def, matVecMul_apply]]
      exact DifferentiableAt.fun_sum fun j _ ↦
        (((contDiffOn_weingartenRetractMatrix_self_inv_apply (n := 1) hcont hC3 heik i j x₀
          hx₀).contDiffAt (hU.mem_nhds hx₀)).differentiableAt one_ne_zero).fun_mul
          ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d ↦ ℝ) j).differentiableAt.comp x₀ hdFP)
    let toLp := (EuclideanSpace.equiv (Fin d) ℝ).symm.toContinuousLinearEquiv.toContinuousLinearMap
    exact toLp.differentiableAt.comp x₀ (differentiableAt_pi.mpr hcoord)
  have hpiola :=
    euclideanDiv_tubeJacobian_smul_pushforwardField hcont hC3 heik hx₀ hF_diff hF_tang
  rw [euclideanDiv_smul hJ_diff hFtilde_diff] at hpiola
  have hsolve : tubeJacobian φ x₀ * euclideanDiv (pushforwardField φ F) x₀ =
      tubeJacobian φ x₀ * tangentialDiv φ F (closestPointMap φ x₀) -
        ⟪gradient (tubeJacobian φ) x₀, pushforwardField φ F x₀⟫ := by linarith
  calc euclideanDiv (pushforwardField φ F) x₀
      = (tubeJacobian φ x₀)⁻¹ * (tubeJacobian φ x₀ * euclideanDiv (pushforwardField φ F) x₀) := by
        rw [inv_mul_cancel_left₀ hJ_ne]
    _ = tangentialDiv φ F (closestPointMap φ x₀) -
          (tubeJacobian φ x₀)⁻¹ * ⟪gradient (tubeJacobian φ) x₀, pushforwardField φ F x₀⟫ := by
        rw [hsolve, mul_sub, inv_mul_cancel_left₀ hJ_ne]

/-- Expanded form of `euclideanDiv_pushforwardField_eq` with explicit normal-derivative
subtraction. -/
theorem euclideanDiv_pushforwardField_eq_sub {R : ℝ} (hcont : Continuous φ)
    (hC3 : ContDiffOn ℝ 3 φ (openTube φ R)) (heik : IsEikonalOn φ (openTube φ R))
    {F : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ openTube φ R)
    (hF_diff : DifferentiableAt ℝ F (closestPointMap φ x₀))
    (hF_tang : ⟪F (closestPointMap φ x₀), gradient φ (closestPointMap φ x₀)⟫ = 0) :
    euclideanDiv (pushforwardField φ F) x₀ =
      (euclideanDiv F (closestPointMap φ x₀) -
        ⟪fderiv ℝ F (closestPointMap φ x₀) (gradient φ x₀), gradient φ x₀⟫) -
      (tubeJacobian φ x₀)⁻¹ * ⟪gradient (tubeJacobian φ) x₀, pushforwardField φ F x₀⟫ := by
  rw [euclideanDiv_pushforwardField_eq hcont hC3 heik hx₀ hF_diff hF_tang, tangentialDiv_def,
    gradient_closestPointMap_eq hcont (hC3.of_le (by norm_num)) heik hx₀]

end TubeJacobianAndPiola

/-! ### Canonical model computations and witnesses -/

section WeingartenWitnesses

@[simp, grind =] lemma weingartenRetractMatrix_coordSignedDist (d : ℕ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    weingartenRetractMatrix (coordSignedDist d) h x = 1 := by simp [weingartenRetractMatrix_def]

@[simp, grind =] lemma weingartenShiftMatrix_coordSignedDist (d : ℕ) (h : ℝ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    weingartenShiftMatrix (coordSignedDist d) h x = 1 := by simp [weingartenShiftMatrix_def]

@[simp, grind =] lemma tubeJacobian_coordSignedDist (d : ℕ)
    (x : EuclideanSpace ℝ (Fin (d + 1))) :
    tubeJacobian (coordSignedDist d) x = 1 := by simp [tubeJacobian_def]

/-- Determinant of the Weingarten retraction matrix of `sphereSignedDist r` on $\mathbb{R}^{d+1}$
at any $x \ne 0$: $\det(I - h H_{\varphi_r}(x)) = (1 - h / \|x\|)^d$. -/
theorem det_weingartenRetractMatrix_sphereSignedDist {d : ℕ} (r h : ℝ)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ≠ 0) :
    (weingartenRetractMatrix (sphereSignedDist r) h x).det = (1 - h / ‖x‖) ^ d := by
  have hC2 : ContDiffOn ℝ 2 (sphereSignedDist (d := d + 1) r) ({0}ᶜ) := fun y hy ↦
    ((contDiffAt_norm ℝ hy).sub contDiffAt_const).contDiffWithinAt
  have hC2_at : ContDiffAt ℝ 2 (sphereSignedDist r) x :=
    (hC2 x hx).contDiffAt (isOpen_compl_singleton.mem_nhds hx)
  obtain ⟨κ, b, hb_last, hb_eig, hdet_prod⟩ :=
    exists_principal_orthonormalBasis isOpen_compl_singleton hC2 (isEikonalOn_sphereSignedDist r) hx
  have hκ_eq (i : Fin d) : κ i = ‖x‖⁻¹ := by
    have horth : ⟪‖x‖⁻¹ • x, b i.castSucc⟫ = 0 := by
      rw [← gradient_sphereSignedDist r hx, ← hb_last]
      exact ((orthonormal_iff_ite.mp b.orthonormal) (Fin.last d) i.castSucc).trans
        (by simp [(Fin.castSucc_ne_last i).symm])
    have hH_apply : matVecMul (euclideanHessian (sphereSignedDist r) x) (b i.castSucc) =
        ‖x‖⁻¹ • b i.castSucc := by
      rw [← fderiv_gradient_eq_matVecMul_euclideanHessian
          (differentiableAt_gradient_of_contDiffAt_two hC2_at),
        fderiv_gradient_sphereSignedDist r hx, horth, zero_smul, sub_zero]
    exact smul_left_injective ℝ (b.orthonormal.ne_zero i.castSucc) ((hb_eig i).symm.trans hH_apply)
  rw [hdet_prod h]; simp [hκ_eq, div_eq_mul_inv]

/-- Explicit tube Jacobian of `sphereSignedDist r` on $\mathbb{R}^{d+1}$ at any $x \ne 0$:
$J_{\varphi_r}(x) = (r / \|x\|)^d$. -/
theorem tubeJacobian_sphereSignedDist {d : ℕ} (r : ℝ) {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hx : x ≠ 0) : tubeJacobian (sphereSignedDist r) x = (r / ‖x‖) ^ d := by
  rw [tubeJacobian_def, det_weingartenRetractMatrix_sphereSignedDist r _ hx, sphereSignedDist_apply]
  have hne : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  congr 1; field_simp [hne]; ring

/-- On `levelSet (sphereSignedDist 1) h` in $\mathbb{R}^{d+1}$ ($1 + h > 0$),
$J_{\varphi_1}(x) = (1 + h)^{-d}$. -/
theorem tubeJacobian_sphereSignedDist_one_of_mem_levelSet {d : ℕ} {h : ℝ} (hh : 0 < 1 + h)
    {x : EuclideanSpace ℝ (Fin (d + 1))} (hx : x ∈ levelSet (sphereSignedDist 1) h) :
    tubeJacobian (sphereSignedDist 1) x = ((1 + h) ^ d)⁻¹ := by
  have hnorm : ‖x‖ = 1 + h := by
    have h1 := mem_levelSet_iff.mp hx; rw [sphereSignedDist_apply] at h1; linarith
  rw [tubeJacobian_sphereSignedDist 1 (norm_pos_iff.mp (by linarith)), hnorm, one_div, inv_pow]

/-- Planar unit-circle witness ($d = 2$): on `levelSet (sphereSignedDist 1) h` ($1 + h > 0$),
$J_{\varphi_1}(x) = (1 + h)^{-1}$. -/
theorem tubeJacobian_sphereSignedDist_one_fin2 {h : ℝ} (hh : 0 < 1 + h)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ levelSet (sphereSignedDist 1) h) :
    tubeJacobian (sphereSignedDist 1) x = (1 + h)⁻¹ := by
  simpa using tubeJacobian_sphereSignedDist_one_of_mem_levelSet (d := 1) hh hx

/-- Spatial unit-sphere witness ($d = 3$): on `levelSet (sphereSignedDist 1) h` ($1 + h > 0$),
$J_{\varphi_1}(x) = (1 + h)^{-2}$. -/
theorem tubeJacobian_sphereSignedDist_one_fin3 {h : ℝ} (hh : 0 < 1 + h)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x ∈ levelSet (sphereSignedDist 1) h) :
    tubeJacobian (sphereSignedDist 1) x = ((1 + h) ^ 2)⁻¹ :=
  tubeJacobian_sphereSignedDist_one_of_mem_levelSet (d := 2) hh hx

end WeingartenWitnesses

end EuclideanGeometry
