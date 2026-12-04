module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import TauCeti.NumberTheory.Height.Arakelov.Basic
public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Covolume
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.LinearAlgebra.ExteriorPower.Plucker
import TauCeti.MeasureTheory.Group.GeometryOfNumbers

/-!
# Metric Frames, Saturated Covolumes, Dual Bundles, and Minkowski Short Dual Covectors

This module introduces Euclidean vector bundles `FramedLattice ι` over `Spec ℤ` modeled on `ℤ^ι`
via an invertible real frame matrix `E.frame : Matrix ι ι ℝ`, establishes positive definiteness and
explicit Loewner singular-value lower bounds for the Gram matrix `E.gram = E.frameᵀ * E.frame`,
defines the basis-independent saturated subbundle covolume `E.subspaceCovolume U` on rational
subspaces `U : Submodule ℚ (ι → ℚ)`, constructs the contragredient dual bundle `E.dual`, and proves
Huayi Chen's Minkowski cube-to-ball short dual integral covector existence theorem in terms of
`E.frameSlope = -Real.log |E.frame.det| / Fintype.card ι`.

## Main declarations

* `Arakelov.SymmetricTensorSlope.FramedLattice`, `FramedLattice.gram`,
  `FramedLattice.posDef_gram`, `FramedLattice.gram_det`, `FramedLattice.scale`,
  `FramedLattice.reindex`.
* `FramedLattice.lowerSingularScale`, `FramedLattice.lowerSingularScale_pos`,
  `FramedLattice.lowerSingularScale_le_one`,
  `FramedLattice.posSemidef_gram_sub_lowerSingularScale`.
* `FramedLattice.subspaceCovolume`, `FramedLattice.det_frameRowMatrix_basis_eq`,
  `FramedLattice.subspaceCovolume_eq_sqrt_det`, `FramedLattice.subspaceCovolume_pos`,
  `FramedLattice.subspaceCovolume_bot`, `FramedLattice.subspaceCovolume_top`,
  `FramedLattice.subspaceCovolume_of_frame_eq_one`.
* `FramedLattice.dual`, `FramedLattice.dual_gram`, `FramedLattice.dual_dual`,
  `FramedLattice.frameSlope`, `FramedLattice.frameSlope_dual`.
* `FramedLattice.exists_short_dual_intVector_exp_frameSlope`,
  `FramedLattice.exists_short_dual_intVector_frameSlope`,
  `FramedLattice.exists_short_dual_intVector_frameSlope_euclideanNorm`,
  `FramedLattice.exists_short_dual_intVector_frameSlope_card_one`.
* `Arakelov.SymmetricTensorSlope.trivialFramedLattice`,
  `Arakelov.SymmetricTensorSlope.isotropicScaledLattice`,
  `Arakelov.SymmetricTensorSlope.short_dual_bound_attained_rank_one`.

## Source correspondence

* Enrico Bombieri and Walter Gubler (2006), *Heights in Diophantine Geometry*,
  Cambridge University Press, §2.8.
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder MatrixOrder
open Module Set MeasureTheory

namespace Arakelov.SymmetricTensorSlope

/-! ### Euclidean Vector Bundles, Metric Frames, and Positive-Definite Gram Matrices -/

/-- A *Euclidean vector bundle* of finite rank over `Spec ℤ` modeled on the standard lattice
`ℤ^ι`, specified by an invertible real frame matrix `frame : Matrix ι ι ℝ` such that the Euclidean
norm of an integral section `z : ι → ℤ` is the standard `ℓ²` norm of `frame *ᵥ z`. -/
@[ext]
structure FramedLattice (ι : Type*) [Fintype ι] [DecidableEq ι] where
  /-- The real metric frame transforming lattice coordinates into orthonormal Euclidean
  coordinates. -/
  frame : Matrix ι ι ℝ
  /-- Nonsingularity of the metric frame: `frame.det` is a unit in `ℝ`. -/
  isUnit_det : IsUnit frame.det

namespace FramedLattice

section FrameAndGram

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : FramedLattice ι)

/-- The determinant of the frame of a Euclidean vector bundle is nonzero. -/
theorem det_ne_zero : E.frame.det ≠ 0 :=
  isUnit_iff_ne_zero.mp E.isUnit_det

/-- The absolute determinant of the frame of a Euclidean vector bundle is strictly positive. -/
theorem abs_det_pos : 0 < |E.frame.det| :=
  abs_pos.mpr E.det_ne_zero

/-- The frame matrix of a Euclidean vector bundle is a unit in `Matrix ι ι ℝ`. -/
theorem isUnit_frame : IsUnit E.frame :=
  (Matrix.isUnit_iff_isUnit_det E.frame).mpr E.isUnit_det

/-- Right-inverse identity `E.frame * E.frame⁻¹ = 1` for the metric frame. -/
@[simp]
theorem mul_inv_frame : E.frame * E.frame⁻¹ = 1 :=
  Matrix.mul_nonsing_inv E.frame E.isUnit_det

/-- Left-inverse identity `E.frame⁻¹ * E.frame = 1` for the metric frame. -/
@[simp]
theorem inv_mul_frame : E.frame⁻¹ * E.frame = 1 :=
  Matrix.nonsing_inv_mul E.frame E.isUnit_det

/-- Left-multiplication of column vectors by `E.frame` is injective. -/
theorem mulVec_injective : Function.Injective E.frame.mulVec := by
  intro u v huv
  have hleft := congrArg E.frame⁻¹.mulVec huv
  simpa only [Matrix.mulVec_mulVec, E.inv_mul_frame, Matrix.one_mulVec] using hleft

/-- Left-multiplication of column vectors by `E.frameᵀ` is injective. -/
theorem transpose_mulVec_injective : Function.Injective E.frameᵀ.mulVec := by
  intro u v huv
  have hinv : (E.frame⁻¹)ᵀ * E.frameᵀ = 1 := by
    rw [← Matrix.transpose_mul, E.mul_inv_frame, Matrix.transpose_one]
  have hleft := congrArg (E.frame⁻¹)ᵀ.mulVec huv
  simpa only [Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec] using hleft

/-- The kernel of `E.frame.mulVecLin` is trivial. -/
theorem ker_mulVecLin : LinearMap.ker E.frame.mulVecLin = ⊥ :=
  LinearMap.ker_eq_bot.mpr E.mulVec_injective

/-- The positive-definite *Gram matrix* `E.frameᵀ * E.frame` defining the Hermitian inner product
`⟨u, v⟩_E = u ⬝ᵥ (E.gram *ᵥ v)` on `ℝ^ι`. -/
def gram : Matrix ι ι ℝ :=
  E.frameᵀ * E.frame

/-- Definitional unfolding of `FramedLattice.gram`. -/
theorem gram_def : E.gram = E.frameᵀ * E.frame :=
  rfl

/-- Entrywise formula for `E.gram`: `E.gram i j = ∑ k, E.frame k i * E.frame k j`. -/
theorem gram_apply (i j : ι) : E.gram i j = ∑ k : ι, E.frame k i * E.frame k j := by
  simp [gram, Matrix.mul_apply]

/-- The Gram matrix of a Euclidean vector bundle is symmetric. -/
@[simp]
theorem gram_transpose : E.gramᵀ = E.gram := by
  simp [gram, Matrix.transpose_mul]

/-- The Gram matrix of a Euclidean vector bundle is Hermitian. -/
theorem isHermitian_gram : E.gram.IsHermitian := by
  simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
    E.gram_transpose

/-- The determinant of `E.gram` equals the square of the determinant of `E.frame`. -/
@[simp]
theorem gram_det : E.gram.det = E.frame.det ^ 2 := by
  rw [gram, Matrix.det_mul, Matrix.det_transpose, sq]

/-- The determinant of `E.gram` is strictly positive. -/
theorem gram_det_pos : 0 < E.gram.det := by
  rw [E.gram_det]
  exact sq_pos_of_ne_zero E.det_ne_zero

/-- The Gram matrix of a Euclidean vector bundle is positive semidefinite. -/
theorem posSemidef_gram : E.gram.PosSemidef := by
  have hEq : E.gram = E.frameᴴ * E.frame := by
    rw [gram, Matrix.conjTranspose_eq_transpose_of_trivial]
  rw [hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self E.frame

/-- The Gram matrix of a Euclidean vector bundle is strictly positive definite. -/
theorem posDef_gram : E.gram.PosDef :=
  E.posSemidef_gram.posDef_iff_det_ne_zero.mpr E.gram_det_pos.ne'

/-- Quadratic-form identity: `u ⬝ᵥ (E.gram *ᵥ v) = (E.frame *ᵥ u) ⬝ᵥ (E.frame *ᵥ v)`. -/
theorem dotProduct_gram_mulVec (u v : ι → ℝ) :
    u ⬝ᵥ (E.gram *ᵥ v) = (E.frame *ᵥ u) ⬝ᵥ (E.frame *ᵥ v) := by
  rw [gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

/-- Every nonzero real vector `v ≠ 0` has strictly positive `E`-quadratic form
`0 < v ⬝ᵥ (E.gram *ᵥ v)`. -/
theorem dotProduct_gram_mulVec_pos {v : ι → ℝ} (hv : v ≠ 0) :
    0 < v ⬝ᵥ (E.gram *ᵥ v) := by
  have hpd := Matrix.posDef_iff_dotProduct_mulVec.mp E.posDef_gram
  simpa only [star_trivial] using hpd.2 hv

/-- Uniformly scaling the metric frame of `E` by a nonzero real scalar `c`. -/
def scale (c : ℝ) (hc : c ≠ 0) (E : FramedLattice ι) : FramedLattice ι where
  frame := c • E.frame
  isUnit_det := by
    rw [Matrix.det_smul]
    exact IsUnit.mul (isUnit_iff_ne_zero.mpr (pow_ne_zero _ hc)) E.isUnit_det

@[simp]
theorem scale_frame (c : ℝ) (hc : c ≠ 0) : (E.scale c hc).frame = c • E.frame :=
  rfl

theorem scale_det (c : ℝ) (hc : c ≠ 0) :
    (E.scale c hc).frame.det = c ^ Fintype.card ι * E.frame.det :=
  Matrix.det_smul E.frame c

@[simp]
theorem scale_gram (c : ℝ) (hc : c ≠ 0) : (E.scale c hc).gram = c ^ 2 • E.gram := by
  simp [gram, scale, Matrix.transpose_smul, sq, smul_smul]

/-- Scaling by `1` acts as the identity on `FramedLattice ι`. -/
@[simp]
theorem scale_one : E.scale 1 one_ne_zero = E := by
  ext i j
  simp [scale]

/-- Iterated scaling composes multiplicatively. -/
theorem scale_scale (c₁ c₂ : ℝ) (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) :
    (E.scale c₂ hc₂).scale c₁ hc₁ = E.scale (c₁ * c₂) (mul_ne_zero hc₁ hc₂) := by
  ext i j
  simp [scale, mul_assoc]

/-- Reindexing the coordinate type of a Euclidean vector bundle along `e : ι ≃ ι'`. -/
def reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (E : FramedLattice ι) : FramedLattice ι' where
  frame := E.frame.submatrix e.symm e.symm
  isUnit_det := by
    rw [Matrix.det_submatrix_equiv_self]
    exact E.isUnit_det

@[simp]
theorem reindex_frame {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') :
    (E.reindex e).frame = E.frame.submatrix e.symm e.symm :=
  rfl

theorem reindex_det {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') :
    (E.reindex e).frame.det = E.frame.det :=
  Matrix.det_submatrix_equiv_self e.symm E.frame

@[simp]
theorem reindex_gram {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι') :
    (E.reindex e).gram = E.gram.submatrix e.symm e.symm := by
  ext i' j'
  simp only [gram, reindex_frame, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.submatrix_apply]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

end FrameAndGram

/-! ### Loewner Lower Singular-Value Scale of a Metric Frame -/

section SingularValueScale

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (E : FramedLattice ι)

/-- Explicit positive lower singular-value scale `(1 + ∑ i, ∑ j, (E.frame⁻¹ i j) ^ 2) ^ (-1/2)`
satisfying `0 < E.lowerSingularScale ≤ 1` and `E.lowerSingularScale ^ 2 • 1 ≤ E.gram` in the
Loewner order. -/
noncomputable def lowerSingularScale : ℝ :=
  (√(1 + ∑ i : ι, ∑ j : ι, (E.frame⁻¹ i j) ^ 2))⁻¹

/-- Strict positivity `0 < E.lowerSingularScale`. -/
theorem lowerSingularScale_pos : 0 < E.lowerSingularScale := by
  rw [lowerSingularScale, inv_pos, Real.sqrt_pos]
  have hsum : 0 ≤ ∑ i : ι, ∑ j : ι, (E.frame⁻¹ i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- Normalization upper bound `E.lowerSingularScale ≤ 1`. -/
theorem lowerSingularScale_le_one : E.lowerSingularScale ≤ 1 := by
  rw [lowerSingularScale]
  refine inv_le_one_of_one_le₀ ?_
  rw [Real.one_le_sqrt]
  have hsum : 0 ≤ ∑ i : ι, ∑ j : ι, (E.frame⁻¹ i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  linarith

/-- **Loewner singular-value lower bound**: `E.gram - E.lowerSingularScale ^ 2 • 1` is positive
semidefinite. -/
theorem posSemidef_gram_sub_lowerSingularScale :
    (E.gram - E.lowerSingularScale ^ 2 • (1 : Matrix ι ι ℝ)).PosSemidef := by
  have hdenom_pos : 0 < 1 + ∑ i : ι, ∑ j : ι, (E.frame⁻¹ i j) ^ 2 := by
    have hsum : 0 ≤ ∑ i : ι, ∑ j : ι, (E.frame⁻¹ i j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    linarith
  have hsq : E.lowerSingularScale ^ 2 = (1 + ∑ i : ι, ∑ j : ι, (E.frame⁻¹ i j) ^ 2)⁻¹ := by
    rw [lowerSingularScale, inv_pow, Real.sq_sqrt hdenom_pos.le]
  have hHerm : (E.gram - E.lowerSingularScale ^ 2 • (1 : Matrix ι ι ℝ)).IsHermitian := by
    refine E.isHermitian_gram.sub ?_
    simp [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg hHerm fun x ↦ ?_
  simp only [star_trivial, Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, E.dotProduct_gram_mulVec, sub_nonneg]
  set y : ι → ℝ := E.frame *ᵥ x
  have hx_eq : x = E.frame⁻¹ *ᵥ y := by
    simp [y, Matrix.mulVec_mulVec, E.inv_mul_frame]
  have hnorm_le : x ⬝ᵥ x ≤ (1 + ∑ i : ι, ∑ j : ι, (E.frame⁻¹ i j) ^ 2) * (y ⬝ᵥ y) := by
    have hy_nonneg : 0 ≤ y ⬝ᵥ y := by
      simp only [dotProduct]
      exact Finset.sum_nonneg fun j _ ↦ by nlinarith [sq_nonneg (y j)]
    have hsum_le : x ⬝ᵥ x ≤ (∑ i : ι, ∑ j : ι, (E.frame⁻¹ i j) ^ 2) * (y ⬝ᵥ y) := by
      rw [hx_eq, Finset.sum_mul]
      simp only [dotProduct, Matrix.mulVec]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ E.frame⁻¹ i j) y
      calc (∑ j : ι, E.frame⁻¹ i j * y j) * (∑ j : ι, E.frame⁻¹ i j * y j)
          = (∑ j : ι, E.frame⁻¹ i j * y j) ^ 2 := (sq _).symm
        _ ≤ (∑ j : ι, (E.frame⁻¹ i j) ^ 2) * ∑ j : ι, (y j) ^ 2 := hcs
        _ = (∑ j : ι, (E.frame⁻¹ i j) ^ 2) * ∑ j : ι, y j * y j := by
            congr 1
            refine Finset.sum_congr rfl fun j _ ↦ sq (y j)
    nlinarith
  rw [hsq]
  exact (inv_mul_le_iff₀ hdenom_pos).mpr hnorm_le

end SingularValueScale

/-! ### Saturated Subbundle Covolume and `ℤ`-Basis Independence -/

section SubspaceCovolume

variable {ι : Type*}

/-- Real row matrix associated to a family of integer vectors `v : κ → ι → ℤ`. -/
def intRowMatrix {κ : Type*} (v : κ → ι → ℤ) : Matrix κ ι ℝ :=
  Matrix.of fun i j ↦ (v i j : ℝ)

@[simp]
theorem intRowMatrix_apply {κ : Type*} (v : κ → ι → ℤ) (i : κ) (j : ι) :
    intRowMatrix v i j = (v i j : ℝ) :=
  rfl

variable [Fintype ι] [DecidableEq ι]

/-- Real row matrix whose `i`-th row is `E.frame *ᵥ (fun j ↦ (v i j : ℝ))`. -/
def frameRowMatrix (E : FramedLattice ι) {κ : Type*} (v : κ → ι → ℤ) : Matrix κ ι ℝ :=
  Matrix.of fun i ↦ E.frame *ᵥ fun j ↦ (v i j : ℝ)

/-- Definitional unfolding of `FramedLattice.frameRowMatrix`. -/
theorem frameRowMatrix_def (E : FramedLattice ι) {κ : Type*} (v : κ → ι → ℤ) :
    E.frameRowMatrix v = Matrix.of fun i ↦ E.frame *ᵥ fun j ↦ (v i j : ℝ) :=
  rfl

@[simp]
theorem frameRowMatrix_apply (E : FramedLattice ι) {κ : Type*} (v : κ → ι → ℤ) (i : κ)
    (j : ι) :
    E.frameRowMatrix v i j = (E.frame *ᵥ fun k ↦ (v i k : ℝ)) j :=
  rfl

/-- Factorization `frameRowMatrix E v = intRowMatrix v * E.frameᵀ`. -/
theorem frameRowMatrix_eq_mul_transpose (E : FramedLattice ι) {κ : Type*} (v : κ → ι → ℤ) :
    E.frameRowMatrix v = intRowMatrix v * E.frameᵀ := by
  ext i k
  simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]

/-- Gram matrix identity `(frameRowMatrix E v) * (frameRowMatrix E v)ᵀ =
intRowMatrix v * E.gram * (intRowMatrix v)ᵀ`. -/
theorem frameRowMatrix_mul_transpose (E : FramedLattice ι) {κ : Type*} (v : κ → ι → ℤ) :
    E.frameRowMatrix v * (E.frameRowMatrix v)ᵀ =
      intRowMatrix v * E.gram * (intRowMatrix v)ᵀ := by
  rw [E.frameRowMatrix_eq_mul_transpose v, Matrix.transpose_mul, Matrix.transpose_transpose]
  simp only [E.gram_def, Matrix.mul_assoc]

private lemma det_frameRowMatrix_reindex (E : FramedLattice ι) {κ₁ κ₂ : Type*}
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (e : κ₁ ≃ κ₂) (v : κ₂ → ι → ℤ) :
    (E.frameRowMatrix (v ∘ e) * (E.frameRowMatrix (v ∘ e))ᵀ).det =
      (E.frameRowMatrix v * (E.frameRowMatrix v)ᵀ).det := by
  have hsub : E.frameRowMatrix (v ∘ e) * (E.frameRowMatrix (v ∘ e))ᵀ =
      (E.frameRowMatrix v * (E.frameRowMatrix v)ᵀ).submatrix e e := by
    ext i₁ i₂
    simp [Matrix.mul_apply]
  rw [hsub, Matrix.det_submatrix_equiv_self]

/-- Linearly transforming an integer family `v` on the left by an integer matrix `A` multiplies
`frameRowMatrix E v` on the left by `A.map Int.cast`, hence scales the Gram determinant by
`(A.det : ℝ) ^ 2`. -/
theorem det_frameRowMatrix_sum_smul (E : FramedLattice ι) {κ : Type*} [Fintype κ]
    [DecidableEq κ] (A : Matrix κ κ ℤ) (v : κ → ι → ℤ) :
    (E.frameRowMatrix (fun i ↦ ∑ k, A i k • v k) *
        (E.frameRowMatrix (fun i ↦ ∑ k, A i k • v k))ᵀ).det =
      (A.det : ℝ) ^ 2 * (E.frameRowMatrix v * (E.frameRowMatrix v)ᵀ).det := by
  have hint : intRowMatrix (fun i ↦ ∑ k, A i k • v k) =
      A.map (Int.castRingHom ℝ) * intRowMatrix v := by
    ext i j
    simp [Matrix.mul_apply]
  have hframe : E.frameRowMatrix (fun i ↦ ∑ k, A i k • v k) =
      A.map (Int.castRingHom ℝ) * E.frameRowMatrix v := by
    rw [E.frameRowMatrix_eq_mul_transpose, E.frameRowMatrix_eq_mul_transpose, hint,
      Matrix.mul_assoc]
  have hprod : E.frameRowMatrix (fun i ↦ ∑ k, A i k • v k) *
        (E.frameRowMatrix (fun i ↦ ∑ k, A i k • v k))ᵀ =
      A.map (Int.castRingHom ℝ) * (E.frameRowMatrix v * (E.frameRowMatrix v)ᵀ) *
        (A.map (Int.castRingHom ℝ))ᵀ := by
    rw [hframe, Matrix.transpose_mul]
    simp only [Matrix.mul_assoc]
  have hdetA : (A.map ⇑(Int.castRingHom ℝ)).det = (A.det : ℝ) := by
    simpa only [RingHom.mapMatrix_apply, Int.coe_castRingHom] using
      (RingHom.map_det (Int.castRingHom ℝ) A).symm
  rw [hprod, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetA]
  ring

/-- **Basis-independence of the Gram determinant on `U.intPoints`**: any two `ℤ`-bases of
`U.intPoints` yield the exact same Gram determinant under `E.frame`, since the `ℤ`-change-of-basis
matrix is invertible over `ℤ` and hence has determinant `±1`. -/
theorem det_frameRowMatrix_basis_eq (E : FramedLattice ι) (U : Submodule ℚ (ι → ℚ))
    {κ₁ κ₂ : Type*} [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    (b₁ : Module.Basis κ₁ ℤ U.intPoints) (b₂ : Module.Basis κ₂ ℤ U.intPoints) :
    (E.frameRowMatrix (fun i ↦ (b₁ i : ι → ℤ)) *
        (E.frameRowMatrix (fun i ↦ (b₁ i : ι → ℤ)))ᵀ).det =
      (E.frameRowMatrix (fun i ↦ (b₂ i : ι → ℤ)) *
        (E.frameRowMatrix (fun i ↦ (b₂ i : ι → ℤ)))ᵀ).det := by
  have hcard : Fintype.card κ₁ = Fintype.card κ₂ := by
    rw [← Module.finrank_eq_card_basis b₁, ← Module.finrank_eq_card_basis b₂]
  let e : κ₁ ≃ κ₂ := Fintype.equivOfCardEq hcard
  let b₂' : Module.Basis κ₁ ℤ U.intPoints := b₂.reindex e.symm
  have hre : (E.frameRowMatrix (fun i ↦ (b₂' i : ι → ℤ)) *
        (E.frameRowMatrix (fun i ↦ (b₂' i : ι → ℤ)))ᵀ).det =
      (E.frameRowMatrix (fun i ↦ (b₂ i : ι → ℤ)) *
        (E.frameRowMatrix (fun i ↦ (b₂ i : ι → ℤ)))ᵀ).det := by
    have hfun : (fun i ↦ (b₂' i : ι → ℤ)) = (fun i ↦ (b₂ i : ι → ℤ)) ∘ e := by
      ext i j
      simp [b₂']
    rw [hfun]
    exact E.det_frameRowMatrix_reindex e (fun i ↦ (b₂ i : ι → ℤ))
  rw [← hre]
  let P : Matrix κ₁ κ₁ ℤ := b₂'.toMatrix b₁
  have hmul : P * b₁.toMatrix b₂' = 1 :=
    Module.Basis.toMatrix_mul_toMatrix_flip b₂' b₁
  have hdet_mul : P.det * (b₁.toMatrix b₂').det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have hsq : (P.det : ℝ) ^ 2 = 1 := by
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hdet_mul with h1 | hneg1
    · simp [h1]
    · simp [hneg1]
  have hcomb : (fun i ↦ (b₁ i : ι → ℤ)) =
      fun i ↦ ∑ k, Pᵀ i k • (b₂' k : ι → ℤ) := by
    ext i j
    have hb := b₂'.sum_repr (b₁ i)
    have hval := congrArg (fun u : U.intPoints ↦ (u : ι → ℤ) j) hb.symm
    simpa only [P, Matrix.transpose_apply, Module.Basis.toMatrix_apply, Submodule.coe_sum,
      Submodule.coe_smul_of_tower, Finset.sum_apply, Pi.smul_apply] using hval
  rw [hcomb, E.det_frameRowMatrix_sum_smul Pᵀ, Matrix.det_transpose, hsq, one_mul]

/-- For any `ℤ`-basis `b` of `U.intPoints`, the rows of `E.frameRowMatrix (fun i ↦ (b i : ι → ℤ))`
are `ℝ`-linearly independent. -/
theorem linearIndependent_frameRowMatrix_basis (E : FramedLattice ι)
    {U : Submodule ℚ (ι → ℚ)} {κ : Type*} (b : Module.Basis κ ℤ U.intPoints) :
    LinearIndependent ℝ (E.frameRowMatrix fun i ↦ (b i : ι → ℤ)).row := by
  have hlin := Submodule.linearIndependent_intCast_basis_intPoints b ℝ
  have hmap := hlin.map' E.frame.mulVecLin E.ker_mulVecLin
  have hfun : (E.frameRowMatrix fun i ↦ (b i : ι → ℤ)).row =
      ⇑E.frame.mulVecLin ∘ fun i j ↦ ((b i : ι → ℤ) j : ℝ) := by
    ext i j
    rfl
  rw [hfun]
  exact hmap

/-- For any finite `ℤ`-basis `b` of `U.intPoints`, the Gram determinant of `E.frame *ᵥ b` is
strictly positive. -/
theorem det_frameRowMatrix_basis_pos (E : FramedLattice ι) {U : Submodule ℚ (ι → ℚ)}
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ U.intPoints) :
    0 < (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)) *
        (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)))ᵀ).det :=
  Matrix.det_mul_transpose_pos_iff.mpr (E.linearIndependent_frameRowMatrix_basis b)

/-- Canonical `Fin (Module.finrank ℚ U)`-indexed `ℤ`-basis of `U.intPoints`. -/
noncomputable def canonicalIntBasis (U : Submodule ℚ (ι → ℚ)) :
    Module.Basis (Fin (Module.finrank ℚ U)) ℤ U.intPoints :=
  (Module.finBasis ℤ U.intPoints).reindex (finCongr U.finrank_intPoints)

/-- The *saturated subbundle covolume* of a rational subspace `U : Submodule ℚ (ι → ℚ)` in a
Euclidean vector bundle `E`, defined as `√det(M_b M_bᵀ)` where the rows of `M_b` are the images
under `E.frame *ᵥ ·` of a `ℤ`-basis `b : Basis (Fin (Module.finrank ℚ U)) ℤ U.intPoints`. -/
noncomputable def subspaceCovolume (E : FramedLattice ι) (U : Submodule ℚ (ι → ℚ)) : ℝ :=
  √(((Matrix.of fun i ↦
        E.frame *ᵥ fun j ↦ ((canonicalIntBasis U i : ι → ℤ) j : ℝ)) *
      (Matrix.of fun i ↦
        E.frame *ᵥ fun j ↦ ((canonicalIntBasis U i : ι → ℤ) j : ℝ))ᵀ).det)

/-- Explicit formula for `FramedLattice.subspaceCovolume` in terms of *any* `ℤ`-basis
`b : Module.Basis κ ℤ U.intPoints` indexed by a finite decidable type `κ` (in particular
`κ = Fin (Module.finrank ℚ U)`). -/
theorem subspaceCovolume_eq_sqrt_det (E : FramedLattice ι) (U : Submodule ℚ (ι → ℚ))
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ U.intPoints) :
    E.subspaceCovolume U =
      √(((Matrix.of fun i ↦ E.frame *ᵥ fun j ↦ ((b i : ι → ℤ) j : ℝ)) *
          (Matrix.of fun i ↦ E.frame *ᵥ fun j ↦ ((b i : ι → ℤ) j : ℝ))ᵀ).det) := by
  rw [subspaceCovolume]
  congr 1
  exact E.det_frameRowMatrix_basis_eq U (canonicalIntBasis U) b

/-- The saturated subbundle covolume of every rational subspace `U` is strictly positive. -/
theorem subspaceCovolume_pos (E : FramedLattice ι) (U : Submodule ℚ (ι → ℚ)) :
    0 < E.subspaceCovolume U := by
  rw [subspaceCovolume]
  exact Real.sqrt_pos.mpr (E.det_frameRowMatrix_basis_pos (canonicalIntBasis U))

/-- The squared covolume `E.subspaceCovolume U ^ 2` equals the Gram determinant on any `ℤ`-basis
`b` of `U.intPoints`. -/
theorem subspaceCovolume_sq (E : FramedLattice ι) (U : Submodule ℚ (ι → ℚ))
    {κ : Type*} [Fintype κ] [DecidableEq κ] (b : Module.Basis κ ℤ U.intPoints) :
    E.subspaceCovolume U ^ 2 =
      (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)) *
        (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)))ᵀ).det := by
  rw [E.subspaceCovolume_eq_sqrt_det U b]
  exact Real.sq_sqrt (E.det_frameRowMatrix_basis_pos b).le

/-- The covolume of the zero subspace `⊥` in any Euclidean vector bundle is `1`. -/
@[simp]
theorem subspaceCovolume_bot (E : FramedLattice ι) :
    E.subspaceCovolume ⊥ = 1 := by
  have hfin : Module.finrank ℚ (⊥ : Submodule ℚ (ι → ℚ)) = 0 := finrank_bot ℚ (ι → ℚ)
  let b0 : Module.Basis (Fin 0) ℤ (⊥ : Submodule ℚ (ι → ℚ)).intPoints :=
    (canonicalIntBasis (⊥ : Submodule ℚ (ι → ℚ))).reindex (finCongr hfin)
  rw [E.subspaceCovolume_eq_sqrt_det ⊥ b0, Matrix.det_isEmpty, Real.sqrt_one]

/-- The covolume of the ambient space `⊤` in a Euclidean bundle `E` equals `|E.frame.det|`. -/
@[simp]
theorem subspaceCovolume_top (E : FramedLattice ι) :
    E.subspaceCovolume ⊤ = |E.frame.det| := by
  have htop_eq : (⊤ : Submodule ℚ (ι → ℚ)).intPoints = ⊤ := by
    ext z
    simp
  let eTop : (ι → ℤ) ≃ₗ[ℤ] (⊤ : Submodule ℚ (ι → ℚ)).intPoints :=
    Submodule.topEquiv.symm.trans (LinearEquiv.ofEq _ _ htop_eq.symm)
  let bTop : Module.Basis ι ℤ (⊤ : Submodule ℚ (ι → ℚ)).intPoints :=
    (Pi.basisFun ℤ ι).map eTop
  rw [E.subspaceCovolume_eq_sqrt_det ⊤ bTop]
  have hint : intRowMatrix (fun i ↦ (bTop i : ι → ℤ)) = (1 : Matrix ι ι ℝ) := by
    ext i j
    simp [bTop, eTop, Pi.single_apply, Matrix.one_apply, eq_comm]
  have hmat : (Matrix.of fun i ↦ E.frame *ᵥ fun j ↦ ((bTop i : ι → ℤ) j : ℝ)) = E.frameᵀ := by
    change E.frameRowMatrix (fun i ↦ (bTop i : ι → ℤ)) = E.frameᵀ
    rw [E.frameRowMatrix_eq_mul_transpose, hint, Matrix.one_mul]
  rw [hmat, Matrix.transpose_transpose, ← E.gram_def, E.gram_det, Real.sqrt_sq_eq_abs]

/-- Scaling the metric frame by `c ≠ 0` multiplies `subspaceCovolume U` by `|c| ^ finrank ℚ U`. -/
theorem subspaceCovolume_scale (c : ℝ) (hc : c ≠ 0) (E : FramedLattice ι)
    (U : Submodule ℚ (ι → ℚ)) :
    (E.scale c hc).subspaceCovolume U = |c| ^ Module.finrank ℚ U * E.subspaceCovolume U := by
  let b := canonicalIntBasis U
  have hrow : (E.scale c hc).frameRowMatrix (fun i ↦ (b i : ι → ℤ)) =
      c • E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)) := by
    ext i j
    simp [Matrix.smul_mulVec]
  have hsq : ((E.scale c hc).subspaceCovolume U) ^ 2 =
      (|c| ^ Module.finrank ℚ U * E.subspaceCovolume U) ^ 2 := by
    rw [(E.scale c hc).subspaceCovolume_sq U b, hrow, Matrix.transpose_smul, Matrix.smul_mul,
      Matrix.mul_smul, smul_smul, Matrix.det_smul, Fintype.card_fin,
      ← E.subspaceCovolume_sq U b]
    have hcc : (c * c) ^ Module.finrank ℚ U = (|c| ^ Module.finrank ℚ U) ^ 2 := by
      rw [← sq, ← sq_abs, ← pow_mul, mul_comm, pow_mul]
    rw [hcc, ← mul_pow]
  have hpos_lhs := ((E.scale c hc).subspaceCovolume_pos U).le
  have hpos_rhs : 0 ≤ |c| ^ Module.finrank ℚ U * E.subspaceCovolume U :=
    mul_nonneg (pow_nonneg (abs_nonneg c) _) (E.subspaceCovolume_pos U).le
  exact (sq_eq_sq₀ hpos_lhs hpos_rhs).mp hsq

/-- Reindexing coordinates along `e : ι ≃ ι'` commutes with `subspaceCovolume` under the induced
coordinate equivalence `(ι → ℚ) ≃ₗ[ℚ] (ι' → ℚ)`. -/
theorem subspaceCovolume_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (E : FramedLattice ι) (U : Submodule ℚ (ι → ℚ)) :
    (E.reindex e).subspaceCovolume (U.map (LinearEquiv.funCongrLeft ℚ ℚ e.symm).toLinearMap) =
      E.subspaceCovolume U := by
  set φQ : (ι → ℚ) ≃ₗ[ℚ] (ι' → ℚ) := LinearEquiv.funCongrLeft ℚ ℚ e.symm
  set φZ : (ι → ℤ) ≃ₗ[ℤ] (ι' → ℤ) := LinearEquiv.funCongrLeft ℤ ℤ e.symm
  have hmem (z : ι → ℤ) : φZ z ∈ (U.map φQ.toLinearMap).intPoints ↔ z ∈ U.intPoints := by
    simp only [Submodule.mem_intPoints, Submodule.mem_map]
    refine ⟨fun ⟨u, hu, heq⟩ ↦ ?_, fun hz ↦ ⟨fun i ↦ (z i : ℚ), hz, ?_⟩⟩
    · have hu_eq : u = fun i ↦ (z i : ℚ) := by
        ext i
        have hval := congrFun heq (e i)
        simpa [φQ, φZ] using hval
      rwa [← hu_eq]
    · ext i'
      simp [φQ, φZ]
  let eInt : U.intPoints ≃ₗ[ℤ] (U.map φQ.toLinearMap).intPoints :=
    { toFun := fun u ↦ ⟨φZ u.1, (hmem u.1).mpr u.2⟩
      invFun := fun v ↦ ⟨φZ.symm v.1, (hmem (φZ.symm v.1)).mp (by simp [v.2])⟩
      left_inv := fun u ↦ Subtype.ext (φZ.symm_apply_apply u.1)
      right_inv := fun v ↦ Subtype.ext (φZ.apply_symm_apply v.1)
      map_add' := fun u₁ u₂ ↦ Subtype.ext (map_add φZ u₁.1 u₂.1)
      map_smul' := fun c u ↦ Subtype.ext (map_smul φZ c u.1) }
  let b := canonicalIntBasis U
  let b' := b.map eInt
  rw [(E.reindex e).subspaceCovolume_eq_sqrt_det _ b', E.subspaceCovolume_eq_sqrt_det U b]
  congr 2
  have hmat : (E.reindex e).frameRowMatrix (fun i ↦ (b' i : ι' → ℤ)) =
      (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ))).submatrix id e.symm := by
    ext i j'
    simp only [frameRowMatrix_apply, reindex_frame, Matrix.submatrix_apply, id_eq,
      Matrix.mulVec, dotProduct]
    refine Fintype.sum_equiv e.symm _ _ fun k' ↦ ?_
    simp [b', eInt, φZ]
  ext i₁ i₂
  change ((E.reindex e).frameRowMatrix (fun i ↦ (b' i : ι' → ℤ)) *
        ((E.reindex e).frameRowMatrix (fun i ↦ (b' i : ι' → ℤ)))ᵀ) i₁ i₂ =
      (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)) *
        (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)))ᵀ) i₁ i₂
  rw [hmat]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- When `E.frame = 1`, `E.subspaceCovolume U` coincides with the `ZLattice` covolume of
`U.intLattice` in `U.realSpan`. -/
theorem subspaceCovolume_eq_covolume_intLattice_of_frame_eq_one (E : FramedLattice ι)
    (hE : E.frame = 1) (U : Submodule ℚ (ι → ℚ)) :
    E.subspaceCovolume U = ZLattice.covolume U.intLattice := by
  let b := Module.finBasis ℤ U.intPoints
  have hcov_sq := ZLattice.covolume_sq_eq_det_gram U.intLattice (b.map U.intPointsEquivIntLattice)
  have hgram : Matrix.gram ℝ (fun i ↦ (b.map U.intPointsEquivIntLattice i : U.realSpan)) =
      E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)) *
        (E.frameRowMatrix (fun i ↦ (b i : ι → ℤ)))ᵀ := by
    ext i j
    simp [Matrix.gram_apply, hE, Matrix.mul_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm]
  have hsq : E.subspaceCovolume U ^ 2 = ZLattice.covolume U.intLattice ^ 2 := by
    rw [E.subspaceCovolume_sq U b, ← hgram, hcov_sq]
  exact (sq_eq_sq₀ (E.subspaceCovolume_pos U).le (ZLattice.covolume_pos _ _).le).mp hsq

/-- When `E.frame = 1`, `E.subspaceCovolume U` equals the absolute Euclidean subspace height
`U.subspaceHeight`, matching `Submodule.covolume_intLattice`. -/
theorem subspaceCovolume_of_frame_eq_one [LinearOrder ι] (E : FramedLattice ι)
    (hE : E.frame = 1) (U : Submodule ℚ (ι → ℚ)) :
    E.subspaceCovolume U = U.subspaceHeight := by
  rw [E.subspaceCovolume_eq_covolume_intLattice_of_frame_eq_one hE U,
    Submodule.covolume_intLattice]

end SubspaceCovolume

/-! ### Contragredient Dual Bundle and Minkowski Cube-to-Ball Short Dual Covector Theorem -/

section DualAndMinkowski

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The *dual Euclidean vector bundle* `E.dual`, equipped with the contragredient metric frame
`(E.frame⁻¹)ᵀ`. -/
noncomputable def dual (E : FramedLattice ι) : FramedLattice ι where
  frame := (E.frame⁻¹)ᵀ
  isUnit_det := by
    rw [Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero E.det_ne_zero)

@[simp]
theorem dual_frame (E : FramedLattice ι) : E.dual.frame = (E.frame⁻¹)ᵀ :=
  rfl

/-- The determinant of `E.dual.frame` is `(E.frame.det)⁻¹`. -/
theorem dual_det (E : FramedLattice ι) : E.dual.frame.det = (E.frame.det)⁻¹ := by
  rw [dual_frame, Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']

/-- Double duality `(E.dual).dual = E`. -/
@[simp]
theorem dual_dual (E : FramedLattice ι) : E.dual.dual = E := by
  ext i j
  have hinv : E.frame⁻¹⁻¹ = E.frame := Matrix.nonsing_inv_nonsing_inv E.frame E.isUnit_det
  have htr : ((E.frame⁻¹)ᵀ)⁻¹ = (E.frame⁻¹⁻¹)ᵀ := (Matrix.transpose_nonsing_inv E.frame⁻¹).symm
  simp [dual, htr, hinv]

/-- The Gram matrix of `E.dual` is the inverse of `E.gram`. -/
@[simp]
theorem dual_gram (E : FramedLattice ι) : E.dual.gram = E.gram⁻¹ := by
  have hmul : E.gram * E.dual.gram = 1 := by
    have hassoc : E.gram * E.dual.gram =
        E.frameᵀ * (E.frame * E.frame⁻¹) * (E.frame⁻¹)ᵀ := by
      simp only [gram, dual, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [hassoc, E.mul_inv_frame, Matrix.mul_one, Matrix.transpose_nonsing_inv]
    exact Matrix.mul_nonsing_inv E.frameᵀ (by simpa using E.isUnit_det)
  exact (Matrix.inv_eq_right_inv hmul).symm

/-- Pairing duality: for any `u, v : ι → ℝ`,
`(E.frame *ᵥ u) ⬝ᵥ (E.dual.frame *ᵥ v) = u ⬝ᵥ v`. -/
theorem dotProduct_frame_dual_frame (E : FramedLattice ι) (u v : ι → ℝ) :
    (E.frame *ᵥ u) ⬝ᵥ (E.dual.frame *ᵥ v) = u ⬝ᵥ v := by
  rw [dual_frame, Matrix.dotProduct_mulVec, Matrix.vecMul_mulVec, ← Matrix.transpose_mul,
    E.inv_mul_frame, Matrix.transpose_one, Matrix.vecMul_one]

/-- Dual of a scaled bundle: `(E.scale c hc).dual = E.dual.scale c⁻¹ (inv_ne_zero hc)`. -/
theorem dual_scale (c : ℝ) (hc : c ≠ 0) (E : FramedLattice ι) :
    (E.scale c hc).dual = E.dual.scale c⁻¹ (inv_ne_zero hc) := by
  have hinv : (c • E.frame)⁻¹ = c⁻¹ • E.frame⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_inv_cancel₀ hc, one_smul,
      E.mul_inv_frame]
  ext i j
  simp [dual, scale, hinv]

/-- The *metric frame slope* `-Real.log |E.frame.det| / Fintype.card ι` of a Euclidean vector
bundle `E`, which coincides with the Arakelov bundle slope `E.slope` (`slope_eq_frameSlope`). -/
noncomputable def frameSlope (E : FramedLattice ι) : ℝ :=
  -Real.log |E.frame.det| / (Fintype.card ι : ℝ)

/-- The frame slope of the dual bundle negates that of `E`: `E.dual.frameSlope = -E.frameSlope`. -/
@[simp]
theorem frameSlope_dual (E : FramedLattice ι) : E.dual.frameSlope = -E.frameSlope := by
  rw [frameSlope, E.dual_det, abs_inv, Real.log_inv, frameSlope]
  ring

/-- Frame slope under coordinate reindexing is invariant. -/
@[simp]
theorem frameSlope_reindex {ι' : Type*} [Fintype ι'] [DecidableEq ι'] (e : ι ≃ ι')
    (E : FramedLattice ι) :
    (E.reindex e).frameSlope = E.frameSlope := by
  simp [frameSlope, Fintype.card_congr e]

/-- Scaling the metric frame by `c ≠ 0` shifts `E.frameSlope` by `-Real.log |c|` when `ι` is
nonempty. -/
theorem frameSlope_scale [Nonempty ι] (c : ℝ) (hc : c ≠ 0) (E : FramedLattice ι) :
    (E.scale c hc).frameSlope = E.frameSlope - Real.log |c| := by
  have hcard : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_pos : 0 < |c| := abs_pos.mpr hc
  rw [frameSlope, E.scale_det c hc, abs_mul, abs_pow,
    Real.log_mul (pow_ne_zero _ hc_pos.ne') E.abs_det_pos.ne', Real.log_pow, frameSlope]
  field_simp
  ring

/-- **Multiplicative Minkowski Cube-to-Ball Short Dual Functional Theorem**: for any Euclidean
vector bundle `E` on a nonempty finite index type `ι`, there exists a nonzero integer covector
`ξ : ι → ℤ` (`ξ ≠ 0`) such that the Euclidean norm of `(E.frame⁻¹)ᵀ *ᵥ ξ` is strictly positive
and bounded above by `√(Fintype.card ι) * Real.exp E.frameSlope`. -/
theorem exists_short_dual_intVector_exp_frameSlope [Nonempty ι] (E : FramedLattice ι) :
    ∃ ξ : ι → ℤ, ξ ≠ 0 ∧
      0 < √(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2) ∧
      √(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2) ≤
        √(Fintype.card ι : ℝ) * Real.exp E.frameSlope := by
  set r := Fintype.card ι
  have hr_pos : 0 < (r : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  set c : ℝ := Real.exp E.frameSlope
  have hc_pos : 0 < c := Real.exp_pos E.frameSlope
  have hcr : c ^ r = |E.frame.det|⁻¹ := by
    rw [← Real.exp_nat_mul, frameSlope, mul_div_cancel₀ _ hr_pos.ne', Real.exp_neg,
      Real.exp_log E.abs_det_pos]
  let Q : Set (ι → ℝ) := Set.Icc (fun _ : ι ↦ -c) (fun _ : ι ↦ c)
  let L : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) := Matrix.toLin' (E.frame⁻¹)ᵀ
  let S : Set (ι → ℝ) := L ⁻¹' Q
  have hL_det : LinearMap.det L = (E.frame.det)⁻¹ := by
    rw [LinearMap.det_toLin', Matrix.det_transpose, Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hL_det_ne : LinearMap.det L ≠ 0 := by
    rw [hL_det]
    exact inv_ne_zero E.det_ne_zero
  have hS_symm : ∀ x ∈ S, -x ∈ S := by
    intro x hx
    simp only [S, Set.mem_preimage, map_neg, Q, Set.mem_Icc, Pi.le_def, Pi.neg_apply] at hx ⊢
    refine ⟨fun i ↦ ?_, fun i ↦ ?_⟩
    · linarith [hx.2 i]
    · linarith [hx.1 i]
  have hS_conv : Convex ℝ S := (convex_Icc _ _).linear_preimage L
  have hS_image : S = (Matrix.toLin' E.frameᵀ) '' Q := by
    ext x
    simp only [S, L, Set.mem_preimage, Set.mem_image, Matrix.toLin'_apply]
    refine ⟨fun hx ↦ ⟨(E.frame⁻¹)ᵀ *ᵥ x, hx, ?_⟩, fun ⟨y, hy, hyx⟩ ↦ ?_⟩
    · rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul, E.inv_mul_frame,
        Matrix.transpose_one, Matrix.one_mulVec]
    · rw [← hyx, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, E.mul_inv_frame,
        Matrix.transpose_one, Matrix.one_mulVec]
      exact hy
  have hS_cpt : IsCompact S := by
    rw [hS_image]
    exact isCompact_Icc.image (Matrix.toLin' E.frameᵀ).continuous_of_finiteDimensional
  have hS_vol : 2 ^ r ≤ volume S := by
    have hvolQ : volume Q = ENNReal.ofReal ((2 * c) ^ r) := by
      rw [Real.volume_Icc_pi]
      have hsub : (fun _ : ι ↦ ENNReal.ofReal (c - -c)) = fun _ : ι ↦ ENNReal.ofReal (2 * c) := by
        ext _
        ring_nf
      rw [hsub, Finset.prod_const, Finset.card_univ, ENNReal.ofReal_pow (by positivity)]
    have hvolS : volume S = 2 ^ r := by
      rw [Measure.addHaar_preimage_linearMap volume hL_det_ne Q, hL_det, inv_inv, hvolQ,
        ← ENNReal.ofReal_mul (abs_nonneg _), mul_pow, ← mul_assoc,
        mul_comm |E.frame.det| ((2 : ℝ) ^ r), mul_assoc, hcr,
        mul_inv_cancel₀ E.abs_det_pos.ne', mul_one, ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_ofNat]
    exact hvolS.ge
  obtain ⟨ξ, hξ_ne, hξ_mem⟩ := MeasureTheory.exists_ne_zero_int_vec_mem_of_two_pow_le_volume
    hS_symm hS_conv hS_cpt hS_vol
  set y : ι → ℝ := (E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)
  have hy_ne : y ≠ 0 := by
    intro hy0
    apply hξ_ne
    have hback : E.frameᵀ *ᵥ y = fun j ↦ (ξ j : ℝ) := by
      simp [y, Matrix.mulVec_mulVec, ← Matrix.transpose_mul, E.inv_mul_frame]
    rw [hy0, Matrix.mulVec_zero] at hback
    ext j
    have hj : (ξ j : ℝ) = 0 := congrFun hback.symm j
    exact Int.cast_eq_zero.mp hj
  have hy_pos : 0 < √(∑ i, (y i) ^ 2) := by
    rw [Real.sqrt_pos]
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy_ne
    have hsq_pos : 0 < (y i₀) ^ 2 := sq_pos_of_ne_zero hi₀
    have hle_sum : (y i₀) ^ 2 ≤ ∑ i, (y i) ^ 2 :=
      Finset.single_le_sum (fun i _ ↦ sq_nonneg (y i)) (Finset.mem_univ i₀)
    linarith
  have hy_bound : √(∑ i, (y i) ^ 2) ≤ √(r : ℝ) * c := by
    simp only [S, L, Q, Set.mem_preimage, Matrix.toLin'_apply, Set.mem_Icc, Pi.le_def] at hξ_mem
    have hsum_le : ∑ i, (y i) ^ 2 ≤ (r : ℝ) * c ^ 2 := by
      calc ∑ i, (y i) ^ 2
          ≤ ∑ _i : ι, c ^ 2 := by
            refine Finset.sum_le_sum fun i _ ↦ ?_
            have h1 := hξ_mem.1 i
            have h2 := hξ_mem.2 i
            nlinarith
        _ = (r : ℝ) * c ^ 2 := by simp [r]
    calc √(∑ i, (y i) ^ 2)
        ≤ √((r : ℝ) * c ^ 2) := Real.sqrt_le_sqrt hsum_le
      _ = √(r : ℝ) * c := by rw [Real.sqrt_mul hr_pos.le, Real.sqrt_sq hc_pos.le]
  exact ⟨ξ, hξ_ne, hy_pos, hy_bound⟩

/-- **Logarithmic Minkowski Cube-to-Ball Short Dual Functional Theorem** in terms of `E.frameSlope`
(Huayi Chen 2010, §3–§4): for `[Nonempty ι]`, there exists `ξ : ι → ℤ` with `ξ ≠ 0` such that
`Real.log (√(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) ≤
E.frameSlope + (1 / 2 : ℝ) * Real.log (Fintype.card ι)`. -/
theorem exists_short_dual_intVector_frameSlope [Nonempty ι] (E : FramedLattice ι) :
    ∃ ξ : ι → ℤ, ξ ≠ 0 ∧
      Real.log (√(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) ≤
        E.frameSlope + (1 / 2 : ℝ) * Real.log (Fintype.card ι) := by
  obtain ⟨ξ, hξ_ne, hy_pos, hy_le⟩ := E.exists_short_dual_intVector_exp_frameSlope
  have hr_pos : 0 < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < √(Fintype.card ι : ℝ) := Real.sqrt_pos.mpr hr_pos
  refine ⟨ξ, hξ_ne, ?_⟩
  have hlog := Real.log_le_log hy_pos hy_le
  rw [Real.log_mul hsqrt_pos.ne' (Real.exp_pos E.frameSlope).ne', Real.log_sqrt hr_pos.le,
    Real.log_exp] at hlog
  linarith

/-- `EuclideanSpace` norm form of `exists_short_dual_intVector_frameSlope`. -/
theorem exists_short_dual_intVector_frameSlope_euclideanNorm [Nonempty ι]
    (E : FramedLattice ι) :
    ∃ ξ : ι → ℤ, ξ ≠ 0 ∧
      Real.log ‖(EuclideanSpace.equiv ι ℝ).symm ((E.frame⁻¹)ᵀ *ᵥ fun i ↦ (ξ i : ℝ))‖ ≤
        E.frameSlope + (1 / 2 : ℝ) * Real.log (Fintype.card ι) := by
  obtain ⟨ξ, hξ_ne, hbound⟩ := E.exists_short_dual_intVector_frameSlope
  refine ⟨ξ, hξ_ne, ?_⟩
  have hnorm : ‖(EuclideanSpace.equiv ι ℝ).symm ((E.frame⁻¹)ᵀ *ᵥ fun i ↦ (ξ i : ℝ))‖ =
      √(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [Real.norm_eq_abs, sq_abs]
  rwa [hnorm]

/-- Rank-`1` exactness for `frameSlope`: when `Fintype.card ι = 1`, the `(1 / 2) * log (card ι)`
defect vanishes identically (`= 0`) and `exists_short_dual_intVector_frameSlope` gives
`Real.log (√(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) ≤ E.frameSlope`. -/
theorem exists_short_dual_intVector_frameSlope_card_one (E : FramedLattice ι)
    (hcard : Fintype.card ι = 1) :
    (1 / 2 : ℝ) * Real.log (Fintype.card ι) = 0 ∧
      ∃ ξ : ι → ℤ, ξ ≠ 0 ∧
        Real.log (√(∑ i, (((E.frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) ≤ E.frameSlope := by
  have _ : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hpen : (1 / 2 : ℝ) * Real.log (Fintype.card ι) = 0 := by
    simp [hcard]
  obtain ⟨ξ, hξ_ne, hbound⟩ := E.exists_short_dual_intVector_frameSlope
  rw [hpen, add_zero] at hbound
  exact ⟨hpen, ξ, hξ_ne, hbound⟩

end DualAndMinkowski

end FramedLattice

/-! ### Trivial and Isotropically Scaled Bundle Producers and Rank-1 Sharpness -/

section ConcreteFrameWitnesses

/-- The *trivial Euclidean vector bundle* on `ι`, with identity frame `1 : Matrix ι ι ℝ`. -/
def trivialFramedLattice (ι : Type*) [Fintype ι] [DecidableEq ι] : FramedLattice ι where
  frame := 1
  isUnit_det := by simp

@[simp]
theorem trivialFramedLattice_frame (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (trivialFramedLattice ι).frame = 1 :=
  rfl

theorem trivialFramedLattice_det (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (trivialFramedLattice ι).frame.det = 1 := by
  simp [trivialFramedLattice]

@[simp]
theorem trivialFramedLattice_gram (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (trivialFramedLattice ι).gram = 1 := by
  simp [FramedLattice.gram, trivialFramedLattice]

/-- The trivial Euclidean bundle is self-dual: `(trivialFramedLattice ι).dual =
trivialFramedLattice ι`. -/
@[simp]
theorem dual_trivialFramedLattice (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (trivialFramedLattice ι).dual = trivialFramedLattice ι := by
  ext i j
  simp [FramedLattice.dual, trivialFramedLattice]

@[simp]
theorem frameSlope_trivialFramedLattice (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (trivialFramedLattice ι).frameSlope = 0 := by
  simp [FramedLattice.frameSlope]

/-- Concrete unit short dual vector witness on `trivialFramedLattice ι`: for `[Nonempty ι]`,
choosing a standard basis vector `Pi.single i₀ 1` yields exact norm `1` and logarithmic norm `0`. -/
theorem exists_unit_dual_intVector_trivial (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ ξ : ι → ℤ, ξ ≠ 0 ∧
      Real.log (√(∑ i, ((((trivialFramedLattice ι).frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2)) =
        0 := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  refine ⟨Pi.single i₀ 1, ?_, ?_⟩
  · intro h0
    have hval := congrFun h0 i₀
    simp at hval
  · have hvec : (((trivialFramedLattice ι).frame⁻¹)ᵀ *ᵥ
        fun j ↦ ((Pi.single i₀ (1 : ℤ) : ι → ℤ) j : ℝ)) = Pi.single i₀ (1 : ℝ) := by
      ext j
      simp [trivialFramedLattice, Pi.single_apply]
    have hsum : ∑ i : ι, ((Pi.single i₀ (1 : ℝ) : ι → ℝ) i) ^ 2 = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp
      · intro j _ hj
        simp [hj]
      · intro hmem
        exact absurd (Finset.mem_univ i₀) hmem
    rw [hvec, hsum, Real.sqrt_one, Real.log_one]

/-- Isotropically scaled Euclidean bundle on `ι` with metric frame `exp(-t) • 1`, realizing any
prescribed real slope `t : ℝ`. -/
noncomputable def isotropicScaledLattice (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℝ) :
    FramedLattice ι :=
  (trivialFramedLattice ι).scale (Real.exp (-t)) (Real.exp_pos (-t)).ne'

@[simp]
theorem isotropicScaledLattice_frame (ι : Type*) [Fintype ι] [DecidableEq ι] (t : ℝ) :
    (isotropicScaledLattice ι t).frame = Real.exp (-t) • 1 :=
  rfl

/-- For `[Nonempty ι]`, `isotropicScaledLattice ι t` has exact frame slope `t`. -/
@[simp]
theorem frameSlope_isotropicScaledLattice (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    (t : ℝ) :
    (isotropicScaledLattice ι t).frameSlope = t := by
  rw [isotropicScaledLattice, FramedLattice.frameSlope_scale, frameSlope_trivialFramedLattice,
    abs_of_pos (Real.exp_pos (-t)), Real.log_exp]
  ring

/-- **Sharpness of Minkowski's short dual functional bound in rank `1`**: on `Fin 1`, for every
real slope `t : ℝ`, *every* nonzero integer covector `ξ : Fin 1 → ℤ` satisfies
`t ≤ Real.log (√(∑ i, ((((isotropicScaledLattice (Fin 1) t).frame⁻¹)ᵀ *ᵥ ξ) i) ^ 2))`, with exact
equality `= t = frameSlope + (1 / 2) * Real.log 1` attained at `ξ = ![1]`. -/
theorem short_dual_bound_attained_rank_one (t : ℝ) :
    (∀ ξ : Fin 1 → ℤ, ξ ≠ 0 →
      t ≤ Real.log (√(∑ i : Fin 1,
        ((((isotropicScaledLattice (Fin 1) t).frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2))) ∧
    Real.log (√(∑ i : Fin 1,
      ((((isotropicScaledLattice (Fin 1) t).frame⁻¹)ᵀ *ᵥ
        fun j ↦ (![(1 : ℤ)] j : ℝ)) i) ^ 2)) = t := by
  have hinv : ((isotropicScaledLattice (Fin 1) t).frame⁻¹)ᵀ =
      Real.exp t • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    have hmul : (Real.exp (-t) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *
        (Real.exp t • (1 : Matrix (Fin 1) (Fin 1) ℝ)) = 1 := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, ← Real.exp_add,
        neg_add_cancel, Real.exp_zero, one_smul]
    have hEq := (Matrix.inv_eq_right_inv hmul).symm
    calc ((isotropicScaledLattice (Fin 1) t).frame⁻¹)ᵀ
        = (Real.exp t • (1 : Matrix (Fin 1) (Fin 1) ℝ))ᵀ := by
          rw [isotropicScaledLattice_frame, ← hEq]
      _ = Real.exp t • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by simp
  refine ⟨fun ξ hξ ↦ ?_, ?_⟩
  · have hξ0 : ξ 0 ≠ 0 := by
      intro h0
      apply hξ
      ext i
      fin_cases i
      exact h0
    have habs : (1 : ℝ) ≤ |(ξ 0 : ℝ)| := by
      have hZ : (1 : ℤ) ≤ |ξ 0| := Int.one_le_abs hξ0
      exact_mod_cast hZ
    have hval : √(∑ i : Fin 1,
        ((((isotropicScaledLattice (Fin 1) t).frame⁻¹)ᵀ *ᵥ fun j ↦ (ξ j : ℝ)) i) ^ 2) =
        Real.exp t * |(ξ 0 : ℝ)| := by
      rw [hinv]
      simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, mul_pow]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos t).le, Real.sqrt_sq_eq_abs]
    rw [hval, Real.log_mul (Real.exp_pos t).ne' (by positivity), Real.log_exp]
    have hlog_nonneg : 0 ≤ Real.log |(ξ 0 : ℝ)| := Real.log_nonneg habs
    linarith
  · rw [hinv]
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton,
      Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
      Int.cast_one, mul_one]
    rw [Real.sqrt_sq (Real.exp_pos t).le, Real.log_exp]

end ConcreteFrameWitnesses

end Arakelov.SymmetricTensorSlope
