module

public import PaperLib.Analysis.NonlinearKineticDecoupling.WavePacket
public import Mathlib.Analysis.InnerProductSpace.Adjoint

import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Matrix.Block
import TauCeti.Analysis.Fourier.ChangeOfVariables
import TauCeti.MeasureTheory.Function.Lp.Dilation

/-!
# Parabolic Rescaling and Orthogonal Lifting on Schwartz Space

This module provides coordinate identities for `euclidSnoc`/`euclidInit`/`euclidLast`, the
parabolic frequency rescaling `parabolicLinEquiv` and its inverse-adjoint spatial dual
`parabolicDualLinEquiv`, their exact determinants, Schwartz-space zoom operators
`parabolicZoomIn`/`parabolicZoomOut`, and orthogonal lifts `orthoLift`/`orthoLiftSchwartz`.

## Main declarations

* Coordinate identities: `MeasureTheory.euclidSnoc_init_last`, `MeasureTheory.inner_euclidSnoc`,
  `MeasureTheory.inner_eq_euclidInit_add_last`, `MeasureTheory.norm_sq_euclidSnoc`,
  `MeasureTheory.norm_sq_eq_euclidInit_add_last`, `MeasureTheory.norm_euclidInit_le`,
  `MeasureTheory.abs_euclidLast_le`.
* Parabolic linear and affine rescalings: `MeasureTheory.parabolicLinEquiv`,
  `MeasureTheory.parabolicDualLinEquiv`, `MeasureTheory.adjoint_parabolicLinEquiv_symm`,
  `MeasureTheory.adjoint_parabolicDualLinEquiv`, `MeasureTheory.det_parabolicLinEquiv`,
  `MeasureTheory.det_parabolicDualLinEquiv`, `MeasureTheory.det_parabolicDualLinEquiv_symm`,
  `MeasureTheory.parabolicAffine`, `MeasureTheory.parabolicAffineInv`,
  `MeasureTheory.parabolicAffine_offset`.
* Schwartz zoom operators and orthogonal lifts: `MeasureTheory.parabolicZoomIn`,
  `MeasureTheory.parabolicZoomOut`, `MeasureTheory.parabolicZoomOut_zoomIn`,
  `MeasureTheory.parabolicZoomIn_zoomOut`, `MeasureTheory.eLpNorm_parabolicZoomIn`,
  `MeasureTheory.fourier_parabolicZoomIn_apply`, `MeasureTheory.orthoLift`,
  `MeasureTheory.orthoLiftSchwartz`, `MeasureTheory.eLpNorm_orthoLiftSchwartz`,
  `MeasureTheory.fourier_orthoLiftSchwartz_apply`.
-/

@[expose] public section

open MeasureTheory Filter Complex ContinuousLinearMap FourierTransform
open scoped ENNReal NNReal SchwartzMap Convolution RealInnerProductSpace Real ContDiff

namespace MeasureTheory

section CoordinateIdentities

/-- Reassembling `euclidInit x` and `euclidLast x` via `euclidSnoc` recovers `x` for `0 < d`. -/
@[simp]
lemma euclidSnoc_init_last {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    euclidSnoc (euclidInit x) (euclidLast x) = x :=
  (bourgainDemeterEuclidSnocLIE hd).apply_symm_apply x

/-- `euclidSnoc` distributes over addition. -/
@[simp]
lemma euclidSnoc_add {d : ℕ} (x' y' : EuclideanSpace ℝ (Fin (d - 1))) (xd yd : ℝ) :
    euclidSnoc (x' + y') (xd + yd) = euclidSnoc x' xd + euclidSnoc y' yd := by
  ext i
  simp only [PiLp.add_apply, euclidSnoc_apply]
  split_ifs <;> simp

/-- `euclidSnoc` distributes over subtraction. -/
@[simp]
lemma euclidSnoc_sub {d : ℕ} (x' y' : EuclideanSpace ℝ (Fin (d - 1))) (xd yd : ℝ) :
    euclidSnoc (x' - y') (xd - yd) = euclidSnoc x' xd - euclidSnoc y' yd := by
  ext i
  simp only [PiLp.sub_apply, euclidSnoc_apply]
  split_ifs <;> simp

/-- `euclidSnoc` commutes with real scalar multiplication. -/
@[simp]
lemma euclidSnoc_smul {d : ℕ} (a : ℝ) (x' : EuclideanSpace ℝ (Fin (d - 1))) (xd : ℝ) :
    euclidSnoc (a • x') (a * xd) = a • euclidSnoc x' xd := by
  ext i
  simp only [PiLp.smul_apply, smul_eq_mul, euclidSnoc_apply]
  split_ifs <;> simp

/-- `euclidInit` preserves addition. -/
@[simp]
lemma euclidInit_add {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    euclidInit (x + y) = euclidInit x + euclidInit y := by
  ext i; simp [euclidInit_apply]

/-- `euclidInit` preserves subtraction. -/
@[simp]
lemma euclidInit_sub {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    euclidInit (x - y) = euclidInit x - euclidInit y := by
  ext i; simp [euclidInit_apply]

/-- `euclidInit` commutes with real scalar multiplication. -/
@[simp]
lemma euclidInit_smul {d : ℕ} (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidInit (a • x) = a • euclidInit x := by
  ext i; simp [euclidInit_apply]

/-- `euclidLast` preserves addition for `0 < d`. -/
@[simp]
lemma euclidLast_add {d : ℕ} (hd : 0 < d) (x y : EuclideanSpace ℝ (Fin d)) :
    euclidLast (x + y) = euclidLast x + euclidLast y := by
  simp [euclidLast_of_pos hd]

/-- `euclidLast` preserves subtraction for `0 < d`. -/
@[simp]
lemma euclidLast_sub {d : ℕ} (hd : 0 < d) (x y : EuclideanSpace ℝ (Fin d)) :
    euclidLast (x - y) = euclidLast x - euclidLast y := by
  simp [euclidLast_of_pos hd]

/-- `euclidLast` commutes with real scalar multiplication for `0 < d`. -/
@[simp]
lemma euclidLast_smul {d : ℕ} (hd : 0 < d) (a : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    euclidLast (a • x) = a * euclidLast x := by
  simp [euclidLast_of_pos hd]

/-- Inner product of two concatenated vectors `euclidSnoc x' xd` and `euclidSnoc y' yd`. -/
lemma inner_euclidSnoc {d : ℕ} (hd : 0 < d) (x' y' : EuclideanSpace ℝ (Fin (d - 1))) (xd yd : ℝ) :
    ⟪euclidSnoc x' xd, euclidSnoc y' yd⟫ = ⟪x', y'⟫ + xd * yd := by
  have h := (bourgainDemeterEuclidSnocLIE hd).inner_map_map
    (WithLp.toLp 2 (x', xd)) (WithLp.toLp 2 (y', yd))
  simpa [bourgainDemeterEuclidSnocLIE_apply, WithLp.prod_inner_apply, real_inner_eq_re_inner,
    mul_comm] using h

/-- Splits `⟪x, y⟫` into its `euclidInit` inner product and `euclidLast` product for `0 < d`. -/
lemma inner_eq_euclidInit_add_last {d : ℕ} (hd : 0 < d) (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪x, y⟫ = ⟪euclidInit x, euclidInit y⟫ + euclidLast x * euclidLast y := by
  conv_lhs => rw [← euclidSnoc_init_last hd x, ← euclidSnoc_init_last hd y]
  exact inner_euclidSnoc hd _ _ _ _

/-- Squared Euclidean norm of `euclidSnoc x' xd` for `0 < d`. -/
lemma norm_sq_euclidSnoc {d : ℕ} (hd : 0 < d) (x' : EuclideanSpace ℝ (Fin (d - 1))) (xd : ℝ) :
    ‖euclidSnoc x' xd‖ ^ 2 = ‖x'‖ ^ 2 + xd ^ 2 := by
  have h := congr_arg (fun r : ℝ ↦ r ^ 2)
    ((bourgainDemeterEuclidSnocLIE hd).norm_map (WithLp.toLp 2 (x', xd)))
  simpa [bourgainDemeterEuclidSnocLIE_apply, WithLp.prod_norm_sq_eq_of_L2] using h

/-- Splits `‖x‖ ^ 2` into `‖euclidInit x‖ ^ 2 + euclidLast x ^ 2` for `0 < d`. -/
lemma norm_sq_eq_euclidInit_add_last {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖x‖ ^ 2 = ‖euclidInit x‖ ^ 2 + euclidLast x ^ 2 := by
  conv_lhs => rw [← euclidSnoc_init_last hd x]
  exact norm_sq_euclidSnoc hd _ _

/-- The `euclidInit` projection is contractive: `‖euclidInit x‖ ≤ ‖x‖` for `0 < d`. -/
lemma norm_euclidInit_le {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    ‖euclidInit x‖ ≤ ‖x‖ := by
  have hsq : ‖euclidInit x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [norm_sq_eq_euclidInit_add_last hd x]; linarith [sq_nonneg (euclidLast x)]
  nlinarith [norm_nonneg (euclidInit x), norm_nonneg x]

/-- The last-coordinate projection is contractive: `|euclidLast x| ≤ ‖x‖` for `0 < d`. -/
lemma abs_euclidLast_le {d : ℕ} (hd : 0 < d) (x : EuclideanSpace ℝ (Fin d)) :
    |euclidLast x| ≤ ‖x‖ := by
  have hsq : |euclidLast x| ^ 2 ≤ ‖x‖ ^ 2 := by
    rw [sq_abs, norm_sq_eq_euclidInit_add_last hd x]; linarith [sq_nonneg ‖euclidInit x‖]
  nlinarith [abs_nonneg (euclidLast x), norm_nonneg x]

end CoordinateIdentities

section ParabolicRescaling

/-- Parabolic frequency-rescaling linear equivalence
`L_{c, σ}(ξ) = (σ⁻¹ ξ', σ⁻² (ξ_d - 2 ⟨ξ', c⟩))`. -/
noncomputable def parabolicLinEquiv {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun ξ ↦
        euclidSnoc (σ⁻¹ • euclidInit ξ) (σ⁻¹ ^ 2 * (euclidLast ξ - 2 * ⟪euclidInit ξ, c⟫))
      invFun := fun η ↦
        euclidSnoc (σ • euclidInit η) (σ ^ 2 * euclidLast η + 2 * σ * ⟪euclidInit η, c⟫)
      map_add' := fun ξ₁ ξ₂ ↦ by
        simp only [euclidInit_add, euclidLast_add hd, smul_add, inner_add_left, ← euclidSnoc_add]
        congr 1; ring
      map_smul' := fun a ξ ↦ by
        simp only [euclidInit_smul, euclidLast_smul hd, smul_comm a σ⁻¹, real_inner_smul_left,
          RingHom.id_apply, ← euclidSnoc_smul]
        congr 1; ring
      left_inv := fun ξ ↦ by
        simp only [euclidInit_euclidSnoc, euclidLast_euclidSnoc hd, smul_inv_smul₀ hσ.ne',
          real_inner_smul_left]
        have hlast : σ ^ 2 * (σ⁻¹ ^ 2 * (euclidLast ξ - 2 * ⟪euclidInit ξ, c⟫)) +
            2 * σ * (σ⁻¹ * ⟪euclidInit ξ, c⟫) = euclidLast ξ := by
          field_simp [hσ.ne']; ring
        rw [hlast, euclidSnoc_init_last hd]
      right_inv := fun η ↦ by
        simp only [euclidInit_euclidSnoc, euclidLast_euclidSnoc hd, inv_smul_smul₀ hσ.ne',
          real_inner_smul_left]
        have hlast : σ⁻¹ ^ 2 *
            (σ ^ 2 * euclidLast η + 2 * σ * ⟪euclidInit η, c⟫ - 2 * (σ * ⟪euclidInit η, c⟫)) =
            euclidLast η := by
          field_simp [hσ.ne']; ring
        rw [hlast, euclidSnoc_init_last hd] }

/-- Evaluation formula for the parabolic frequency rescaling `parabolicLinEquiv`. -/
@[simp]
lemma parabolicLinEquiv_apply {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (Fin d)) :
    parabolicLinEquiv hd c hσ ξ =
      euclidSnoc (σ⁻¹ • euclidInit ξ) (σ⁻¹ ^ 2 * (euclidLast ξ - 2 * ⟪euclidInit ξ, c⟫)) := rfl

/-- Evaluation formula for the inverse parabolic frequency rescaling
`(parabolicLinEquiv hd c hσ).symm`. -/
@[simp]
lemma parabolicLinEquiv_symm_apply {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (η : EuclideanSpace ℝ (Fin d)) :
    (parabolicLinEquiv hd c hσ).symm η =
      euclidSnoc (σ • euclidInit η) (σ ^ 2 * euclidLast η + 2 * σ * ⟪euclidInit η, c⟫) := rfl

/-- Spatial dual parabolic linear equivalence
`D_{c, σ}(x) = (σ (x' + 2 x_d c), σ² x_d)`, equal to `(L_{c, σ}⁻¹)*`. -/
noncomputable def parabolicDualLinEquiv {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) : EuclideanSpace ℝ (Fin d) ≃L[ℝ] EuclideanSpace ℝ (Fin d) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x ↦
        euclidSnoc (σ • (euclidInit x + (2 * euclidLast x) • c)) (σ ^ 2 * euclidLast x)
      invFun := fun y ↦
        euclidSnoc (σ⁻¹ • euclidInit y - (2 * σ⁻¹ ^ 2 * euclidLast y) • c)
          (σ⁻¹ ^ 2 * euclidLast y)
      map_add' := fun x₁ x₂ ↦ by
        simp only [euclidInit_add, euclidLast_add hd, ← euclidSnoc_add]
        congr 1
        · module
        · ring
      map_smul' := fun a x ↦ by
        simp only [euclidInit_smul, euclidLast_smul hd, RingHom.id_apply, ← euclidSnoc_smul]
        congr 1
        · module
        · ring
      left_inv := fun x ↦ by
        simp only [euclidInit_euclidSnoc, euclidLast_euclidSnoc hd, inv_smul_smul₀ hσ.ne']
        have h1 : 2 * σ⁻¹ ^ 2 * (σ ^ 2 * euclidLast x) = 2 * euclidLast x := by
          field_simp [hσ.ne']
        have h2 : σ⁻¹ ^ 2 * (σ ^ 2 * euclidLast x) = euclidLast x := by
          field_simp [hσ.ne']
        rw [h1, h2, add_sub_cancel_right, euclidSnoc_init_last hd]
      right_inv := fun y ↦ by
        simp only [euclidInit_euclidSnoc, euclidLast_euclidSnoc hd]
        have h1 : 2 * (σ⁻¹ ^ 2 * euclidLast y) = 2 * σ⁻¹ ^ 2 * euclidLast y := by ring
        have h2 : σ ^ 2 * (σ⁻¹ ^ 2 * euclidLast y) = euclidLast y := by
          field_simp [hσ.ne']
        rw [h1, sub_add_cancel, smul_inv_smul₀ hσ.ne', h2, euclidSnoc_init_last hd] }

/-- Evaluation formula for the spatial dual parabolic map `parabolicDualLinEquiv`. -/
@[simp]
lemma parabolicDualLinEquiv_apply {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (x : EuclideanSpace ℝ (Fin d)) :
    parabolicDualLinEquiv hd c hσ x =
      euclidSnoc (σ • (euclidInit x + (2 * euclidLast x) • c)) (σ ^ 2 * euclidLast x) := rfl

/-- Evaluation formula for the inverse spatial dual parabolic map
`(parabolicDualLinEquiv hd c hσ).symm`. -/
@[simp]
lemma parabolicDualLinEquiv_symm_apply {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (y : EuclideanSpace ℝ (Fin d)) :
    (parabolicDualLinEquiv hd c hσ).symm y =
      euclidSnoc (σ⁻¹ • euclidInit y - (2 * σ⁻¹ ^ 2 * euclidLast y) • c)
        (σ⁻¹ ^ 2 * euclidLast y) := rfl

/-- The adjoint of `(parabolicLinEquiv hd c hσ).symm` equals `parabolicDualLinEquiv hd c hσ`. -/
lemma adjoint_parabolicLinEquiv_symm {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) :
    ContinuousLinearMap.adjoint ((parabolicLinEquiv hd c hσ).symm :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      (parabolicDualLinEquiv hd c hσ :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
  symm
  rw [ContinuousLinearMap.eq_adjoint_iff]
  intro x η
  change ⟪parabolicDualLinEquiv hd c hσ x, η⟫ = ⟪x, (parabolicLinEquiv hd c hσ).symm η⟫
  rw [parabolicLinEquiv_symm_apply, parabolicDualLinEquiv_apply,
    inner_eq_euclidInit_add_last hd (euclidSnoc _ _) η,
    inner_eq_euclidInit_add_last hd x (euclidSnoc _ _),
    euclidInit_euclidSnoc, euclidLast_euclidSnoc hd,
    euclidInit_euclidSnoc, euclidLast_euclidSnoc hd,
    real_inner_smul_left, real_inner_smul_right, inner_add_left, real_inner_smul_left,
    real_inner_comm (euclidInit η) c]
  ring

/-- The adjoint of `parabolicDualLinEquiv hd c hσ` equals `(parabolicLinEquiv hd c hσ).symm`. -/
lemma adjoint_parabolicDualLinEquiv {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) :
    ContinuousLinearMap.adjoint (parabolicDualLinEquiv hd c hσ :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) =
      ((parabolicLinEquiv hd c hσ).symm :
        EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) := by
  rw [← adjoint_parabolicLinEquiv_symm hd c hσ, ContinuousLinearMap.adjoint_adjoint]

/-- Exact determinant of `parabolicLinEquiv hd c hσ`, equal to `σ⁻¹ ^ (d + 1)`. -/
lemma det_parabolicLinEquiv {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) :
    LinearMap.det ((parabolicLinEquiv hd c hσ :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) = σ⁻¹ ^ (d + 1) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  let M := LinearMap.toMatrix b b (parabolicLinEquiv hd c hσ :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  have hM : ∀ i j : Fin d, M i j = (parabolicLinEquiv hd c hσ (EuclideanSpace.single j 1)) i := by
    intro i j
    simp [M, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have htri : M.IsLowerTriangular := by
    intro i j hij
    have hlt : i.1 < j.1 := hij
    have hi : i.1 < d - 1 := by omega
    have hne : i ≠ j := ne_of_lt hij
    rw [hM, parabolicLinEquiv_apply, euclidSnoc_apply, dite_eq_left hi]
    simp [PiLp.smul_apply, euclidInit_apply,
      show (⟨i.1, by omega⟩ : Fin d) ≠ j from fun h ↦ hne (Fin.ext (congr_arg Fin.val h))]
  rw [Matrix.det_of_isLowerTriangular M htri]
  let iLast : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ iLast)]
  have hdiag_last : M iLast iLast = σ⁻¹ ^ 2 := by
    rw [hM, parabolicLinEquiv_apply, euclidSnoc_apply, dite_eq_right (by dsimp [iLast]; omega)]
    have hinit0 : euclidInit (EuclideanSpace.single iLast (1 : ℝ)) = 0 := by
      ext k
      simp [euclidInit_apply,
        show (⟨k.1, by omega⟩ : Fin d) ≠ iLast from fun h ↦ by
          have := congr_arg Fin.val h; dsimp [iLast] at this; omega]
    have hlast1 : euclidLast (EuclideanSpace.single iLast (1 : ℝ)) = 1 := by
      simp [euclidLast_of_pos hd, iLast]
    simp [hinit0, hlast1]
  have hdiag_other : ∀ i ∈ Finset.univ.erase iLast, M i i = σ⁻¹ := by
    intro i hi
    have hne : i ≠ iLast := (Finset.mem_erase.mp hi).1
    have hlt : i.1 < d - 1 := by
      have : i.1 ≠ d - 1 := fun h ↦ hne (Fin.ext h)
      omega
    rw [hM, parabolicLinEquiv_apply, euclidSnoc_apply, dite_eq_left hlt]
    simp [PiLp.smul_apply, euclidInit_apply]
  rw [hdiag_last, Finset.prod_congr rfl hdiag_other, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ iLast), Finset.card_fin, ← pow_add]
  congr 1
  omega

/-- Exact determinant of `parabolicDualLinEquiv hd c hσ`, equal to `σ ^ (d + 1)`. -/
lemma det_parabolicDualLinEquiv {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) :
    LinearMap.det ((parabolicDualLinEquiv hd c hσ :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) = σ ^ (d + 1) := by
  let b := (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
  rw [← LinearMap.det_toMatrix b]
  let M := LinearMap.toMatrix b b (parabolicDualLinEquiv hd c hσ :
    EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  have hM : ∀ i j : Fin d,
      M i j = (parabolicDualLinEquiv hd c hσ (EuclideanSpace.single j 1)) i := by
    intro i j
    simp [M, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_apply]
  have htri : M.IsUpperTriangular := by
    intro i j hij
    have hlt : j.1 < i.1 := hij
    have hj : j.1 < d - 1 := by omega
    have hne : j ≠ i := ne_of_lt hij
    rw [hM, parabolicDualLinEquiv_apply, euclidSnoc_apply]
    have hlast0 : euclidLast (EuclideanSpace.single j (1 : ℝ)) = 0 := by
      rw [euclidLast_of_pos hd, PiLp.single_apply, ite_eq_right]
      intro h
      have := congr_arg Fin.val h; dsimp at this; omega
    split_ifs with hi
    · simp [hlast0, PiLp.smul_apply, euclidInit_apply,
        show (⟨i.1, by omega⟩ : Fin d) ≠ j from fun h ↦ hne.symm (Fin.ext (congr_arg Fin.val h))]
    · simp [hlast0]
  rw [Matrix.det_of_isUpperTriangular htri]
  let iLast : Fin d := ⟨d - 1, Nat.sub_lt hd Nat.one_pos⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ iLast)]
  have hdiag_last : M iLast iLast = σ ^ 2 := by
    rw [hM, parabolicDualLinEquiv_apply, euclidSnoc_apply, dite_eq_right (by dsimp [iLast]; omega)]
    have hlast1 : euclidLast (EuclideanSpace.single iLast (1 : ℝ)) = 1 := by
      simp [euclidLast_of_pos hd, iLast]
    simp [hlast1]
  have hdiag_other : ∀ i ∈ Finset.univ.erase iLast, M i i = σ := by
    intro i hi
    have hne : i ≠ iLast := (Finset.mem_erase.mp hi).1
    have hlt : i.1 < d - 1 := by
      have : i.1 ≠ d - 1 := fun h ↦ hne (Fin.ext h)
      omega
    have hlast0 : euclidLast (EuclideanSpace.single i (1 : ℝ)) = 0 := by
      rw [euclidLast_of_pos hd, PiLp.single_apply, ite_eq_right]
      intro h; exact hne (Fin.ext (by simpa [iLast] using (congr_arg Fin.val h).symm))
    rw [hM, parabolicDualLinEquiv_apply, euclidSnoc_apply, dite_eq_left hlt]
    simp [hlast0, PiLp.smul_apply, euclidInit_apply]
  rw [hdiag_last, Finset.prod_congr rfl hdiag_other, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ iLast), Finset.card_fin, ← pow_add]
  congr 1
  omega

/-- Exact determinant of `(parabolicDualLinEquiv hd c hσ).symm`, equal to `σ⁻¹ ^ (d + 1)`. -/
lemma det_parabolicDualLinEquiv_symm {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) :
    LinearMap.det (((parabolicDualLinEquiv hd c hσ).symm :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) = σ⁻¹ ^ (d + 1) := by
  have hprod : LinearMap.det (((parabolicDualLinEquiv hd c hσ).symm :
      EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) *
      LinearMap.det ((parabolicDualLinEquiv hd c hσ :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) = 1 := by
    rw [← LinearMap.det_comp]
    have hcomp : (((parabolicDualLinEquiv hd c hσ).symm :
        EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d)).comp
        (parabolicDualLinEquiv hd c hσ :
          EuclideanSpace ℝ (Fin d) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))) = LinearMap.id := by
      ext x; simp
    rw [hcomp, LinearMap.det_id]
  rw [det_parabolicDualLinEquiv hd c hσ] at hprod
  rw [inv_pow]
  exact eq_inv_of_mul_eq_one_left hprod

/-- Parabolic affine frequency map `A_{c, σ}(ξ) = L_{c, σ}(ξ - (c, ‖c‖²))`. -/
noncomputable def parabolicAffine {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  parabolicLinEquiv hd c hσ (ξ - euclidSnoc c (‖c‖ ^ 2))

/-- Inverse of `parabolicAffine`: `A_{c, σ}⁻¹(η) = L_{c, σ}⁻¹(η) + (c, ‖c‖²)`. -/
noncomputable def parabolicAffineInv {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (η : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (parabolicLinEquiv hd c hσ).symm η + euclidSnoc c (‖c‖ ^ 2)

/-- Right-inverse cancellation for `parabolicAffine` and `parabolicAffineInv`. -/
@[simp]
lemma parabolicAffine_parabolicAffineInv {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (η : EuclideanSpace ℝ (Fin d)) :
    parabolicAffine hd c hσ (parabolicAffineInv hd c hσ η) = η := by
  simp only [parabolicAffine, parabolicAffineInv, add_sub_cancel_right,
    ContinuousLinearEquiv.apply_symm_apply]

/-- Left-inverse cancellation for `parabolicAffineInv` and `parabolicAffine`. -/
@[simp]
lemma parabolicAffineInv_parabolicAffine {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (Fin d)) :
    parabolicAffineInv hd c hσ (parabolicAffine hd c hσ ξ) = ξ := by
  simp only [parabolicAffine, parabolicAffineInv, ContinuousLinearEquiv.symm_apply_apply,
    sub_add_cancel]

/-- First `d - 1` coordinates of `parabolicAffine hd c hσ ξ`. -/
@[simp]
lemma euclidInit_parabolicAffine {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (Fin d)) :
    euclidInit (parabolicAffine hd c hσ ξ) = σ⁻¹ • (euclidInit ξ - c) := by
  simp [parabolicAffine]

/-- Exact paraboloid invariance under `parabolicAffine`. -/
lemma parabolicAffine_offset {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (ξ : EuclideanSpace ℝ (Fin d)) :
    euclidLast (parabolicAffine hd c hσ ξ) - ‖euclidInit (parabolicAffine hd c hσ ξ)‖ ^ 2 =
      σ⁻¹ ^ 2 * (euclidLast ξ - ‖euclidInit ξ‖ ^ 2) := by
  simp only [parabolicAffine, parabolicLinEquiv_apply, euclidLast_euclidSnoc hd,
    euclidInit_euclidSnoc, euclidInit_sub, euclidLast_sub hd, norm_smul, Real.norm_eq_abs,
    abs_inv, abs_of_pos hσ, mul_pow]
  have hsq : ‖euclidInit ξ‖ ^ 2 =
      ‖euclidInit ξ - c‖ ^ 2 + 2 * ⟪euclidInit ξ - c, c⟫ + ‖c‖ ^ 2 := by
    have h := norm_add_sq_real (euclidInit ξ - c) c
    simpa [sub_add_cancel] using h
  rw [hsq]
  ring

private lemma hasTemperateGrowth_fourierChar_inner {d : ℕ} (ζ : EuclideanSpace ℝ (Fin d)) :
    Function.HasTemperateGrowth (fun x : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪x, ζ⟫ : ℂ)) := by
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (𝐞 ⟪x, ζ⟫ : ℂ)) =
      (fun t : ℝ ↦ Complex.exp (t * Complex.I)) ∘ (fun x : EuclideanSpace ℝ (Fin d) ↦
        2 * π * ⟪x, ζ⟫) := by
    ext x
    simp [Real.fourierChar_apply, mul_assoc]
  rw [heq]
  exact Complex.hasTemperateGrowth_exp_mul_I.comp (by fun_prop)

/-- Parabolic zoom-in operator on Schwartz space:
`𝓕 (parabolicZoomIn hd c hσ f) η = 𝓕 f (parabolicAffineInv hd c hσ η)`. -/
noncomputable def parabolicZoomIn {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) •
    (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (parabolicDualLinEquiv hd c hσ).symm).comp
      (SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦
        (𝐞 ⟪x, -euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ))))

/-- Parabolic zoom-out operator on Schwartz space (inverse of `parabolicZoomIn`). -/
noncomputable def parabolicZoomOut {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  (((σ ^ (d + 1) : ℝ) : ℂ) •
    (SchwartzMap.smulLeftCLM ℂ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (𝐞 ⟪x, euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ))).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (parabolicDualLinEquiv hd c hσ)))

/-- Pointwise evaluation formula for `parabolicZoomIn hd c hσ f`. -/
@[simp]
lemma parabolicZoomIn_apply {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    parabolicZoomIn hd c hσ f x =
      ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) *
        (𝐞 ⟪(parabolicDualLinEquiv hd c hσ).symm x, -euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) *
          f ((parabolicDualLinEquiv hd c hσ).symm x) := by
  simp only [parabolicZoomIn, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner _)]
  ring

/-- Pointwise evaluation formula for `parabolicZoomOut hd c hσ g`. -/
@[simp]
lemma parabolicZoomOut_apply {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (x : EuclideanSpace ℝ (Fin d)) :
    parabolicZoomOut hd c hσ g x =
      ((σ ^ (d + 1) : ℝ) : ℂ) * (𝐞 ⟪x, euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) *
        g (parabolicDualLinEquiv hd c hσ x) := by
  simp only [parabolicZoomOut, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul,
    SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_fourierChar_inner _),
    SchwartzMap.compCLMOfContinuousLinearEquiv_apply, Function.comp_apply]
  ring

/-- Parabolic zoom-out is a left inverse to `parabolicZoomIn`. -/
@[simp]
lemma parabolicZoomOut_zoomIn {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    parabolicZoomOut hd c hσ (parabolicZoomIn hd c hσ f) = f := by
  ext x
  rw [parabolicZoomOut_apply, parabolicZoomIn_apply,
    ContinuousLinearEquiv.symm_apply_apply]
  have h1 : ((σ ^ (d + 1) : ℝ) : ℂ) * ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) = 1 := by
    norm_cast; rw [← mul_pow, mul_inv_cancel₀ hσ.ne', one_pow]
  have h2 : (𝐞 ⟪x, euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) * (𝐞 ⟪x, -euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_neg_right, add_neg_cancel,
      AddChar.map_zero_eq_one, Circle.coe_one]
  calc ((σ ^ (d + 1) : ℝ) : ℂ) * (𝐞 ⟪x, euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) *
        (((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) * (𝐞 ⟪x, -euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) * f x)
      = (((σ ^ (d + 1) : ℝ) : ℂ) * ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ)) *
          ((𝐞 ⟪x, euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) * (𝐞 ⟪x, -euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ)) * f x := by
        ring
    _ = f x := by rw [h1, h2]; ring

/-- Parabolic zoom-in is a left inverse to `parabolicZoomOut`. -/
@[simp]
lemma parabolicZoomIn_zoomOut {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (g : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    parabolicZoomIn hd c hσ (parabolicZoomOut hd c hσ g) = g := by
  ext x
  rw [parabolicZoomIn_apply, parabolicZoomOut_apply,
    ContinuousLinearEquiv.apply_symm_apply]
  have h1 : ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) * ((σ ^ (d + 1) : ℝ) : ℂ) = 1 := by
    norm_cast; rw [← mul_pow, inv_mul_cancel₀ hσ.ne', one_pow]
  have h2 : (𝐞 ⟪(parabolicDualLinEquiv hd c hσ).symm x, -euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) *
      (𝐞 ⟪(parabolicDualLinEquiv hd c hσ).symm x, euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) = 1 := by
    rw [← Circle.coe_mul, ← AddChar.map_add_eq_mul, inner_neg_right, neg_add_cancel,
      AddChar.map_zero_eq_one, Circle.coe_one]
  calc ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) *
        (𝐞 ⟪(parabolicDualLinEquiv hd c hσ).symm x, -euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) *
        (((σ ^ (d + 1) : ℝ) : ℂ) *
          (𝐞 ⟪(parabolicDualLinEquiv hd c hσ).symm x, euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) * g x)
      = (((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) * ((σ ^ (d + 1) : ℝ) : ℂ)) *
          ((𝐞 ⟪(parabolicDualLinEquiv hd c hσ).symm x, -euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ) *
            (𝐞 ⟪(parabolicDualLinEquiv hd c hσ).symm x, euclidSnoc c (‖c‖ ^ 2)⟫ : ℂ)) * g x := by
        ring
    _ = g x := by rw [h1, h2]; ring

/-- Exact `L^p` scaling identity for `parabolicZoomIn hd c hσ f`. -/
lemma eLpNorm_parabolicZoomIn {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (p : ℝ≥0∞) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (parabolicZoomIn hd c hσ f : EuclideanSpace ℝ (Fin d) → ℂ) p volume =
      ENNReal.ofReal (σ⁻¹ ^ (d + 1)) * ENNReal.ofReal (σ ^ (d + 1)) ^ (1 / p).toReal *
        eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) p volume := by
  have hnorm : ∀ x, ‖parabolicZoomIn hd c hσ f x‖ =
      ‖((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) * f ((parabolicDualLinEquiv hd c hσ).symm x)‖ := by
    intro x
    rw [parabolicZoomIn_apply, norm_mul, norm_mul, Circle.norm_coe, mul_one, norm_mul]
  have hmeas_g : AEStronglyMeasurable
      (fun x ↦ ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) * f ((parabolicDualLinEquiv hd c hσ).symm x)) volume :=
    (continuous_const.mul (f.continuous.comp (parabolicDualLinEquiv hd c hσ).symm.continuous)
      ).aestronglyMeasurable
  have heq : eLpNorm (parabolicZoomIn hd c hσ f : EuclideanSpace ℝ (Fin d) → ℂ) p volume =
      eLpNorm (fun x ↦ ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) *
        f ((parabolicDualLinEquiv hd c hσ).symm x)) p volume :=
    eLpNorm_congr_norm_ae (parabolicZoomIn hd c hσ f).continuous.aestronglyMeasurable
      hmeas_g (ae_of_all _ hnorm)
  rw [heq]
  have hsmul : (fun x ↦ ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) * f ((parabolicDualLinEquiv hd c hσ).symm x)) =
      ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) • (⇑f ∘ (parabolicDualLinEquiv hd c hσ).symm) := by
    ext x; simp [smul_eq_mul]
  rw [hsmul, eLpNorm_const_smul,
    Measure.eLpNorm_comp_continuousLinearEquiv volume (f : EuclideanSpace ℝ (Fin d) → ℂ)
      (parabolicDualLinEquiv hd c hσ).symm p,
    det_parabolicDualLinEquiv_symm hd c hσ, inv_pow, inv_inv, abs_of_pos (pow_pos hσ _),
    ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_assoc]

/-- Fourier transform intertwines `parabolicZoomIn hd c hσ` with pullback by
`parabolicAffineInv hd c hσ`. -/
lemma fourier_parabolicZoomIn_apply {d : ℕ} (hd : 0 < d) (c : EuclideanSpace ℝ (Fin (d - 1)))
    {σ : ℝ} (hσ : 0 < σ) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ))
    (η : EuclideanSpace ℝ (Fin d)) :
    (𝓕 (parabolicZoomIn hd c hσ f) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) η =
      (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (parabolicAffineInv hd c hσ η) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  let h : EuclideanSpace ℝ (Fin d) → ℂ := fun y ↦ 𝐞 ⟪y, -euclidSnoc c (‖c‖ ^ 2)⟫ • f y
  have hfun : (parabolicZoomIn hd c hσ f : EuclideanSpace ℝ (Fin d) → ℂ) =
      fun x ↦ ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) • (h ∘ (parabolicDualLinEquiv hd c hσ).symm) x := by
    ext x
    simp [h, parabolicZoomIn_apply, Circle.smul_def, smul_eq_mul, mul_assoc]
  rw [hfun]
  change 𝓕 (((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) • (h ∘ (parabolicDualLinEquiv hd c hσ).symm)) η = _
  rw [Real.fourier_eq, ← Real.fourier_eq]
  have hpull : 𝓕 (fun x ↦ ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) •
        (h ∘ (parabolicDualLinEquiv hd c hσ).symm) x) η =
      ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) • 𝓕 (h ∘ (parabolicDualLinEquiv hd c hσ).symm) η := by
    simp only [Real.fourier_eq]
    rw [← integral_smul]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp [Circle.smul_def, smul_eq_mul]; ring
  rw [show ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) • (h ∘ (parabolicDualLinEquiv hd c hσ).symm) =
      fun x ↦ ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) • (h ∘ (parabolicDualLinEquiv hd c hσ).symm) x from rfl,
    hpull, ContinuousLinearEquiv.fourier_comp (parabolicDualLinEquiv hd c hσ).symm h η]
  have hdet : |(parabolicDualLinEquiv hd c hσ).symm.toLinearEquiv.toLinearMap.det|⁻¹ =
      σ ^ (d + 1) := by
    rw [det_parabolicDualLinEquiv_symm hd c hσ, abs_of_pos (by positivity), inv_pow, inv_inv]
  have hadj : ContinuousLinearMap.adjoint (((parabolicDualLinEquiv hd c hσ).symm).symm :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) η =
      (parabolicLinEquiv hd c hσ).symm η := by
    change ContinuousLinearMap.adjoint (parabolicDualLinEquiv hd c hσ :
      EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d)) η = _
    rw [adjoint_parabolicDualLinEquiv hd c hσ]; rfl
  rw [hdet, hadj]
  have hmod : 𝓕 h ((parabolicLinEquiv hd c hσ).symm η) =
      𝓕 (f : EuclideanSpace ℝ (Fin d) → ℂ) (parabolicAffineInv hd c hσ η) := by
    dsimp only [h]
    rw [TauCeti.fourier_fourierChar_smul, sub_neg_eq_add]
    rfl
  rw [hmod, smul_eq_mul, Complex.real_smul, ← mul_assoc]
  have h1 : ((σ⁻¹ ^ (d + 1) : ℝ) : ℂ) * ((σ ^ (d + 1) : ℝ) : ℂ) = 1 := by
    norm_cast; rw [← mul_pow, inv_mul_cancel₀ hσ.ne', one_pow]
  rw [h1, one_mul]

/-- Lifting an orthogonal map `U` on `ℝ^{d-1}` to `ℝ^d` fixing the last coordinate. -/
noncomputable def orthoLift {d : ℕ} (hd : 0 < d)
    (U : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1))) :
    EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) where
  toFun x := euclidSnoc (U (euclidInit x)) (euclidLast x)
  invFun x := euclidSnoc (U.symm (euclidInit x)) (euclidLast x)
  map_add' x y := by simp [euclidInit_add, euclidLast_add hd]
  map_smul' a x := by simp [euclidInit_smul, euclidLast_smul hd]
  left_inv x := by simp [euclidLast_euclidSnoc hd, euclidSnoc_init_last hd]
  right_inv x := by simp [euclidLast_euclidSnoc hd, euclidSnoc_init_last hd]
  norm_map' x := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [norm_sq_euclidSnoc hd, norm_sq_eq_euclidInit_add_last hd, U.norm_map]

/-- Evaluation formula for the orthogonal lift `orthoLift hd U`. -/
@[simp]
lemma orthoLift_apply {d : ℕ} (hd : 0 < d)
    (U : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    orthoLift hd U x = euclidSnoc (U (euclidInit x)) (euclidLast x) := rfl

/-- Evaluation formula for the inverse orthogonal lift `(orthoLift hd U).symm`. -/
@[simp]
lemma orthoLift_symm_apply {d : ℕ} (hd : 0 < d)
    (U : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
    (x : EuclideanSpace ℝ (Fin d)) :
    (orthoLift hd U).symm x = euclidSnoc (U.symm (euclidInit x)) (euclidLast x) := rfl

/-- Action of `orthoLift hd U` on Schwartz functions by precomposition. -/
noncomputable def orthoLiftSchwartz {d : ℕ} (hd : 0 < d)
    (U : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1))) :
    𝓢(EuclideanSpace ℝ (Fin d), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin d), ℂ) :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (orthoLift hd U).toContinuousLinearEquiv

/-- Pointwise evaluation formula for `orthoLiftSchwartz hd U f`. -/
@[simp]
lemma orthoLiftSchwartz_apply {d : ℕ} (hd : 0 < d)
    (U : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (x : EuclideanSpace ℝ (Fin d)) :
    orthoLiftSchwartz hd U f x = f (orthoLift hd U x) := rfl

/-- `orthoLiftSchwartz hd U` preserves `L^p` norms for all `p : ℝ≥0∞`. -/
lemma eLpNorm_orthoLiftSchwartz {d : ℕ} (hd : 0 < d)
    (U : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
    (p : ℝ≥0∞) (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) :
    eLpNorm (orthoLiftSchwartz hd U f : EuclideanSpace ℝ (Fin d) → ℂ) p volume =
      eLpNorm (f : EuclideanSpace ℝ (Fin d) → ℂ) p volume :=
  eLpNorm_comp_measurePreserving f.continuous.aestronglyMeasurable
    (orthoLift hd U).measurePreserving

/-- Fourier transform commutes with `orthoLiftSchwartz hd U`. -/
lemma fourier_orthoLiftSchwartz_apply {d : ℕ} (hd : 0 < d)
    (U : EuclideanSpace ℝ (Fin (d - 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d - 1)))
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (ξ : EuclideanSpace ℝ (Fin d)) :
    (𝓕 (orthoLiftSchwartz hd U f) : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) ξ =
      (𝓕 f : 𝓢(EuclideanSpace ℝ (Fin d), ℂ)) (orthoLift hd U ξ) := by
  rw [SchwartzMap.fourier_coe, SchwartzMap.fourier_coe]
  exact Real.fourier_comp_linearIsometry (orthoLift hd U) (f : EuclideanSpace ℝ (Fin d) → ℂ) ξ

end ParabolicRescaling

end MeasureTheory
