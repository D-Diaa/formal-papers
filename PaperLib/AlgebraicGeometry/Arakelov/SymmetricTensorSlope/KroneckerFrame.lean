module

public import Mathlib.LinearAlgebra.FreeModule.PID
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import TauCeti.Algebra.Module.ZLattice.RationalSubspace
public import TauCeti.NumberTheory.Height.Arakelov.Basic
public import TauCeti.NumberTheory.Height.Arakelov.Subspace.Covolume
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.LinearIndependent.BaseChange
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Kronecker Metric Frames, Frame Subspace Covolumes, and Pure-Tensor Multiplicativity

This module establishes the Kronecker frame algebra, rational-subspace Euclidean covolume theory,
saturated integer-point retractions, and exact pure-tensor subspace covolume multiplicativity
underlying the Bost--Chen tensor-product slope bound over `ℚ` (Jean-Benoît Bost, *Duke Math. J.*
**82** (1996), 21--70, Appendix A, Huayi Chen, *J. Algebraic Geom.* **19** (2010), 575--603,
§§3--4, and Enrico Bombieri and Walter Gubler, *Heights in Diophantine Geometry*, Cambridge
University Press (2006)).

Given real frame matrices `M₁ : Matrix ι₁ ι₁ ℝ` and `M₂ : Matrix ι₂ ι₂ ℝ`, the Kronecker metric
frame `kroneckerFrame M₁ M₂ := M₁ ⊗ₖ M₂` equips `(ι₁ × ι₂) → ℝ` with the tensor-product Euclidean
structure. For any rational subspace `U : Submodule ℚ (ι → ℚ)`, `frameSubspaceCovolume M U`
measures the covolume of `M` applied to the saturated integral lattice `U.intPoints = U ∩ ℤ^ι`
inside its real span via the square root of the Gram determinant of any `ℤ`-basis of `U.intPoints`.

The main results proved in this module are:

1. **Kronecker metric frame identities**: transpose, mixed-product, and Gram factorization
   `(kroneckerFrame M₁ M₂)ᵀ * kroneckerFrame M₁ M₂ = kroneckerFrame (M₁ᵀ * M₁) (M₂ᵀ * M₂)`,
   determinant and absolute-determinant formulas, unit preservation, nonsingular inversion, and
   action on pure tensor vectors.
2. **Frame subspace covolume theory**: `GL(ℤ)`-basis invariance of `frameSubspaceCovolume` across
   arbitrary finite index types, Gram-matrix formulations, boundary normalizations on `⊥` (`= 1`)
   and `⊤` (`= |M.det|`), strict positivity when `IsUnit M.det`, and agreement at `M = 1` with
   `ZLattice.covolume U.intLattice` and `U.subspaceHeight`.
3. **Pure-tensor subspaces and exact covolume multiplicativity**: Smith-normal-form `ℤ`-linear
   coordinate retractions on saturated lattices `U.intPoints`, construction of the saturated
   product `ℤ`-basis `pureTensorIntBasis` on `(pureTensorSubspace U₁ U₂).intPoints`, rank
   multiplicativity `finrank ℚ (pureTensorSubspace U₁ U₂) = finrank ℚ U₁ * finrank ℚ U₂`, and
   exact Kronecker covolume multiplicativity
   `frameSubspaceCovolume (kroneckerFrame M₁ M₂) (pureTensorSubspace U₁ U₂) =
     frameSubspaceCovolume M₁ U₁ ^ finrank ℚ U₂ * frameSubspaceCovolume M₂ U₂ ^ finrank ℚ U₁`.

## Main declarations

- `Arakelov.SymmetricTensorSlope.kroneckerFrame`,
  `Arakelov.SymmetricTensorSlope.transpose_mul_kroneckerFrame`,
  `Arakelov.SymmetricTensorSlope.det_kroneckerFrame`,
  `Arakelov.SymmetricTensorSlope.abs_det_kroneckerFrame`,
  `Arakelov.SymmetricTensorSlope.isUnit_det_kroneckerFrame`,
  `Arakelov.SymmetricTensorSlope.kroneckerFrame_inv`.
- `Arakelov.SymmetricTensorSlope.frameBasisMatrix`,
  `Arakelov.SymmetricTensorSlope.coe_finset_sum_intSubmodule`,
  `Arakelov.SymmetricTensorSlope.frameSubspaceCovolume`,
  `Arakelov.SymmetricTensorSlope.frameSubspaceCovolume_eq_of_basis`,
  `Arakelov.SymmetricTensorSlope.frameSubspaceCovolume_bot`,
  `Arakelov.SymmetricTensorSlope.frameSubspaceCovolume_top`,
  `Arakelov.SymmetricTensorSlope.frameSubspaceCovolume_pos`,
  `Arakelov.SymmetricTensorSlope.frameSubspaceCovolume_one_eq_covolume_intLattice`,
  `Arakelov.SymmetricTensorSlope.frameSubspaceCovolume_one_eq_subspaceHeight`.
- `Arakelov.SymmetricTensorSlope.pureTensorSubspace`,
  `Arakelov.SymmetricTensorSlope.exists_intPoints_coord_retraction`,
  `Arakelov.SymmetricTensorSlope.pureTensorIntBasis`,
  `Arakelov.SymmetricTensorSlope.span_pureTensor_intPoints`,
  `Arakelov.SymmetricTensorSlope.finrank_pureTensorSubspace`,
  `Arakelov.SymmetricTensorSlope.frameSubspaceCovolume_pureTensorSubspace`.
-/

@[expose] public section

open Matrix Module Submodule
open scoped InnerProductSpace Kronecker

namespace Arakelov.SymmetricTensorSlope

/-! ### 1. Kronecker Metric Frames and Algebraic Identities -/

/-- The Kronecker product metric frame `M₁ ⊗ₖ M₂` on `(ι₁ × ι₂) → ℝ` attached to real frame
matrices `M₁ : Matrix ι₁ ι₁ ℝ` and `M₂ : Matrix ι₂ ι₂ ℝ`. -/
def kroneckerFrame {ι₁ ι₂ : Type*} (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) :
    Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℝ :=
  Matrix.kroneckerMap (· * ·) M₁ M₂

/-- Entrywise evaluation of `kroneckerFrame M₁ M₂` on product indices. -/
@[simp]
theorem kroneckerFrame_apply {ι₁ ι₂ : Type*} (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ)
    (p q : ι₁ × ι₂) :
    kroneckerFrame M₁ M₂ p q = M₁ p.1 q.1 * M₂ p.2 q.2 :=
  rfl

/-- The Kronecker frame of two identity matrices is the identity matrix. -/
@[simp]
theorem kroneckerFrame_one {ι₁ ι₂ : Type*} [DecidableEq ι₁] [DecidableEq ι₂] :
    kroneckerFrame (1 : Matrix ι₁ ι₁ ℝ) (1 : Matrix ι₂ ι₂ ℝ) = 1 :=
  Matrix.one_kronecker_one

/-- Left-annihilation of `kroneckerFrame` by the zero matrix. -/
@[simp]
theorem kroneckerFrame_zero_left {ι₁ ι₂ : Type*} (M₂ : Matrix ι₂ ι₂ ℝ) :
    kroneckerFrame (0 : Matrix ι₁ ι₁ ℝ) M₂ = 0 :=
  Matrix.zero_kronecker M₂

/-- Right-annihilation of `kroneckerFrame` by the zero matrix. -/
@[simp]
theorem kroneckerFrame_zero_right {ι₁ ι₂ : Type*} (M₁ : Matrix ι₁ ι₁ ℝ) :
    kroneckerFrame M₁ (0 : Matrix ι₂ ι₂ ℝ) = 0 :=
  Matrix.kronecker_zero M₁

/-- Transpose commutes with `kroneckerFrame`. -/
theorem kroneckerFrame_transpose {ι₁ ι₂ : Type*} (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) :
    (kroneckerFrame M₁ M₂)ᵀ = kroneckerFrame M₁ᵀ M₂ᵀ :=
  (Matrix.kroneckerMap_transpose (· * ·) M₁ M₂).symm

/-- Mixed-product multiplicativity of `kroneckerFrame`. -/
theorem kroneckerFrame_mul {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M₁ N₁ : Matrix ι₁ ι₁ ℝ) (M₂ N₂ : Matrix ι₂ ι₂ ℝ) :
    kroneckerFrame (M₁ * N₁) (M₂ * N₂) = kroneckerFrame M₁ M₂ * kroneckerFrame N₁ N₂ :=
  Matrix.mul_kronecker_mul M₁ N₁ M₂ N₂

/-- **Gram Kronecker identity**: the Gram matrix `(M₁ ⊗ₖ M₂)ᵀ (M₁ ⊗ₖ M₂)` of a Kronecker frame is
the Kronecker product of the factor Gram matrices `M₁ᵀ M₁` and `M₂ᵀ M₂`. -/
theorem transpose_mul_kroneckerFrame {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) :
    (kroneckerFrame M₁ M₂)ᵀ * kroneckerFrame M₁ M₂ =
      kroneckerFrame (M₁ᵀ * M₁) (M₂ᵀ * M₂) := by
  rw [kroneckerFrame_transpose, ← kroneckerFrame_mul]

/-- Determinant formula `(M₁ ⊗ₖ M₂).det = M₁.det ^ card ι₂ * M₂.det ^ card ι₁`. -/
theorem det_kroneckerFrame {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) :
    (kroneckerFrame M₁ M₂).det = M₁.det ^ Fintype.card ι₂ * M₂.det ^ Fintype.card ι₁ :=
  Matrix.det_kronecker M₁ M₂

/-- Absolute determinant formula for `kroneckerFrame M₁ M₂`. -/
theorem abs_det_kroneckerFrame {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) :
    |(kroneckerFrame M₁ M₂).det| = |M₁.det| ^ Fintype.card ι₂ * |M₂.det| ^ Fintype.card ι₁ := by
  rw [det_kroneckerFrame, abs_mul, abs_pow, abs_pow]

/-- Invertibility of determinants is preserved under `kroneckerFrame`. -/
theorem isUnit_det_kroneckerFrame {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ}
    (h₁ : IsUnit M₁.det) (h₂ : IsUnit M₂.det) :
    IsUnit (kroneckerFrame M₁ M₂).det := by
  rw [det_kroneckerFrame]
  exact (h₁.pow (Fintype.card ι₂)).mul (h₂.pow (Fintype.card ι₁))

/-- Nonsingular inverse of `kroneckerFrame M₁ M₂` when both factor frames are invertible. -/
theorem kroneckerFrame_inv {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] {M₁ : Matrix ι₁ ι₁ ℝ} {M₂ : Matrix ι₂ ι₂ ℝ}
    (h₁ : IsUnit M₁.det) (h₂ : IsUnit M₂.det) :
    (kroneckerFrame M₁ M₂)⁻¹ = kroneckerFrame M₁⁻¹ M₂⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  rw [← kroneckerFrame_mul, Matrix.mul_nonsing_inv M₁ h₁, Matrix.mul_nonsing_inv M₂ h₂,
    kroneckerFrame_one]

/-- Action of `kroneckerFrame M₁ M₂` on a pure tensor vector `p ↦ u p.1 * v p.2`. -/
theorem kroneckerFrame_mulVec_pure {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ) (u : ι₁ → ℝ) (v : ι₂ → ℝ) (p : ι₁ × ι₂) :
    (kroneckerFrame M₁ M₂ *ᵥ fun q : ι₁ × ι₂ ↦ u q.1 * v q.2) p =
      (M₁ *ᵥ u) p.1 * (M₂ *ᵥ v) p.2 := by
  simp only [Matrix.mulVec, dotProduct, kroneckerFrame_apply]
  rw [Fintype.sum_prod_type]
  calc
    ∑ i, ∑ j, M₁ p.1 i * M₂ p.2 j * (u i * v j)
      = ∑ i, (M₁ p.1 i * u i) * ∑ j, M₂ p.2 j * v j := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring
    _ = (∑ i, M₁ p.1 i * u i) * ∑ j, M₂ p.2 j * v j := by
          rw [← Finset.sum_mul]

/-- The squared `ℓ²` norm of a pure tensor vector factors into the product of the squared `ℓ²`
norms of its components. -/
theorem sum_sq_pure {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂] (u : ι₁ → ℝ) (v : ι₂ → ℝ) :
    (∑ p : ι₁ × ι₂, (u p.1 * v p.2) ^ 2) = (∑ i, u i ^ 2) * (∑ j, v j ^ 2) := by
  rw [Fintype.sum_prod_type]
  calc
    ∑ i, ∑ j, (u i * v j) ^ 2 = ∑ i, u i ^ 2 * ∑ j, v j ^ 2 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    _ = (∑ i, u i ^ 2) * ∑ j, v j ^ 2 := by
      rw [← Finset.sum_mul]

/-! ### 2. Frame Subspace Covolumes and `GL(ℤ)`-Basis Invariance -/

/-- Matrix whose `i`-th row is the frame image `M *ᵥ (v i : ι → ℝ)` of an integral vector family
`v : κ → ι → ℤ`. -/
def frameBasisMatrix {ι κ : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (v : κ → ι → ℤ) :
    Matrix κ ι ℝ :=
  Matrix.of fun i ↦ M *ᵥ fun j ↦ (v i j : ℝ)

/-- Entrywise evaluation of `frameBasisMatrix M v`. -/
@[simp]
theorem frameBasisMatrix_apply {ι κ : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    (v : κ → ι → ℤ) (i : κ) (j : ι) :
    frameBasisMatrix M v i j = (M *ᵥ fun k ↦ (v i k : ℝ)) j :=
  rfl

/-- Identification of `(frameBasisMatrix M v) * (frameBasisMatrix M v)ᵀ` with the Euclidean Gram
matrix `Matrix.gram ℝ` of the embedded frame images in `EuclideanSpace ℝ ι`. -/
theorem frameBasisMatrix_mul_transpose_eq_gram {ι κ : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (v : κ → ι → ℤ) :
    frameBasisMatrix M v * (frameBasisMatrix M v)ᵀ =
      Matrix.gram ℝ (fun i ↦ WithLp.toLp 2 (M *ᵥ fun k ↦ (v i k : ℝ))) := by
  ext i₁ i₂
  simp only [Matrix.mul_apply, Matrix.transpose_apply, frameBasisMatrix_apply, Matrix.gram_apply,
    EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, star_trivial]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  exact mul_comm _ _

/-- Every Gram determinant `(frameBasisMatrix M v * (frameBasisMatrix M v)ᵀ).det` is
nonnegative. -/
theorem det_frameBasisMatrix_mul_transpose_nonneg {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℝ) (v : κ → ι → ℤ) :
    0 ≤ (frameBasisMatrix M v * (frameBasisMatrix M v)ᵀ).det := by
  rw [frameBasisMatrix_mul_transpose_eq_gram]
  exact (Matrix.posSemidef_gram ℝ _).det_nonneg

/-- Linear transformation of `frameBasisMatrix` under an integer row-combination matrix `P`. -/
theorem frameBasisMatrix_intLinear {ι κ₁ κ₂ : Type*} [Fintype ι] [Fintype κ₂]
    (M : Matrix ι ι ℝ) (P : Matrix κ₁ κ₂ ℤ) (v : κ₂ → ι → ℤ) :
    frameBasisMatrix M (fun a j ↦ ∑ c, P a c * v c j) =
      P.map (Int.castRingHom ℝ) * frameBasisMatrix M v := by
  ext a j
  simp only [frameBasisMatrix_apply, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.map_apply,
    Int.coe_castRingHom, Int.cast_sum, Int.cast_mul]
  calc
    ∑ k, M j k * ∑ c, (P a c : ℝ) * (v c k : ℝ)
      = ∑ k, ∑ c, (P a c : ℝ) * (M j k * (v c k : ℝ)) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          ring
    _ = ∑ c, ∑ k, (P a c : ℝ) * (M j k * (v c k : ℝ)) := Finset.sum_comm
    _ = ∑ c, (P a c : ℝ) * ∑ k, M j k * (v c k : ℝ) := by
          refine Finset.sum_congr rfl fun c _ ↦ ?_
          rw [← Finset.mul_sum]

/-- Evaluation of a `Finset.sum` in a submodule `N : Submodule ℤ (ι → ℤ)` at coordinate `j : ι`. -/
theorem coe_finset_sum_intSubmodule {ι α : Type*} {N : Submodule ℤ (ι → ℤ)}
    (s : Finset α) (f : α → N) (j : ι) :
    ((∑ a ∈ s, f a : N) : ι → ℤ) j = ∑ a ∈ s, (f a : ι → ℤ) j := by
  simp

/-- Two `ℤ`-bases indexed by the same finite type `κ` have identical Gram determinants under any
frame matrix `M`. -/
private theorem det_frameBasisMatrix_eq_of_same_index {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℝ) {U : Submodule ℚ (ι → ℚ)}
    (b₁ b₂ : Basis κ ℤ U.intPoints) :
    (frameBasisMatrix M (fun i ↦ (b₁ i : ι → ℤ)) *
        (frameBasisMatrix M (fun i ↦ (b₁ i : ι → ℤ)))ᵀ).det =
      (frameBasisMatrix M (fun i ↦ (b₂ i : ι → ℤ)) *
        (frameBasisMatrix M (fun i ↦ (b₂ i : ι → ℤ)))ᵀ).det := by
  let P : Matrix κ κ ℤ := (b₂.toMatrix b₁)ᵀ
  let Q : Matrix κ κ ℤ := (b₁.toMatrix b₂)ᵀ
  have hPQ : P * Q = 1 := by
    dsimp only [P, Q]
    rw [← Matrix.transpose_mul, Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  have hdet_one : P.det * Q.det = 1 := by
    rw [← Matrix.det_mul, hPQ, Matrix.det_one]
  have hP_sq : ((P.det : ℝ) ^ 2) = 1 := by
    have hu : IsUnit P.det := IsUnit.of_mul_eq_one Q.det hdet_one
    rcases Int.isUnit_iff.mp hu with h1 | hm1
    · rw [h1]
      norm_num
    · rw [hm1]
      norm_num
  have hb₁_eq : (fun i (j : ι) ↦ (b₁ i : ι → ℤ) j) =
      fun i j ↦ ∑ c, P i c * (b₂ c : ι → ℤ) j := by
    ext i j
    have hsum : b₁ i = ∑ c, b₂.repr (b₁ i) c • b₂ c := (b₂.sum_repr (b₁ i)).symm
    have hval := congrArg (fun x : U.intPoints ↦ (x : ι → ℤ) j) hsum
    rw [coe_finset_sum_intSubmodule] at hval
    simpa [P, Matrix.transpose_apply, Basis.toMatrix_apply, zsmul_eq_mul] using hval
  have hA : frameBasisMatrix M (fun i ↦ (b₁ i : ι → ℤ)) =
      P.map (Int.castRingHom ℝ) * frameBasisMatrix M (fun i ↦ (b₂ i : ι → ℤ)) := by
    rw [hb₁_eq]
    exact frameBasisMatrix_intLinear M P (fun i ↦ (b₂ i : ι → ℤ))
  have hdetP : (P.map (Int.castRingHom ℝ)).det = (P.det : ℝ) := by
    simpa using (RingHom.map_det (Int.castRingHom ℝ) P).symm
  rw [hA, Matrix.transpose_mul, ← Matrix.mul_assoc, Matrix.mul_assoc (P.map (Int.castRingHom ℝ)),
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetP]
  calc
    (P.det : ℝ) * (frameBasisMatrix M (fun i ↦ (b₂ i : ι → ℤ)) *
        (frameBasisMatrix M (fun i ↦ (b₂ i : ι → ℤ)))ᵀ).det * (P.det : ℝ)
      = ((P.det : ℝ) ^ 2) * (frameBasisMatrix M (fun i ↦ (b₂ i : ι → ℤ)) *
          (frameBasisMatrix M (fun i ↦ (b₂ i : ι → ℤ)))ᵀ).det := by ring
    _ = (frameBasisMatrix M (fun i ↦ (b₂ i : ι → ℤ)) *
          (frameBasisMatrix M (fun i ↦ (b₂ i : ι → ℤ)))ᵀ).det := by rw [hP_sq, one_mul]

/-- **Frame subspace covolume** of a rational subspace `U : Submodule ℚ (ι → ℚ)` with respect to a
frame matrix `M : Matrix ι ι ℝ`, defined as the square root of the Gram determinant of `M` applied
to the canonical `ℤ`-basis `Module.finBasis ℤ U.intPoints` of the saturated lattice `U ∩ ℤ^ι`. -/
noncomputable def frameSubspaceCovolume {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (U : Submodule ℚ (ι → ℚ)) : ℝ :=
  let b := Module.finBasis ℤ U.intPoints
  √(((Matrix.of fun i ↦ M *ᵥ fun j ↦ ((b i : ι → ℤ) j : ℝ)) *
    (Matrix.of fun i ↦ M *ᵥ fun j ↦ ((b i : ι → ℤ) j : ℝ))ᵀ).det)

/-- General `ℤ`-basis invariance of `frameSubspaceCovolume` for a basis indexed by any finite type
`κ`. -/
theorem frameSubspaceCovolume_eq_of_basis_general {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℝ) {U : Submodule ℚ (ι → ℚ)}
    (b' : Basis κ ℤ U.intPoints) :
    frameSubspaceCovolume M U =
      √(((Matrix.of fun i ↦ M *ᵥ fun j ↦ ((b' i : ι → ℤ) j : ℝ)) *
        (Matrix.of fun i ↦ M *ᵥ fun j ↦ ((b' i : ι → ℤ) j : ℝ))ᵀ).det) := by
  set b := Module.finBasis ℤ U.intPoints
  let e : κ ≃ Fin (Module.finrank ℤ U.intPoints) := b'.indexEquiv b
  have hsame := det_frameBasisMatrix_eq_of_same_index M b (b'.reindex e)
  have hreidx :
      (frameBasisMatrix M (fun i ↦ ((b'.reindex e) i : ι → ℤ)) *
          (frameBasisMatrix M (fun i ↦ ((b'.reindex e) i : ι → ℤ)))ᵀ) =
        Matrix.reindex e e
          (frameBasisMatrix M (fun i ↦ (b' i : ι → ℤ)) *
            (frameBasisMatrix M (fun i ↦ (b' i : ι → ℤ)))ᵀ) := by
    ext i₁ i₂
    simp [frameBasisMatrix, Matrix.mul_apply]
  have hdet :
      (frameBasisMatrix M (fun i ↦ (b i : ι → ℤ)) *
          (frameBasisMatrix M (fun i ↦ (b i : ι → ℤ)))ᵀ).det =
        (frameBasisMatrix M (fun i ↦ (b' i : ι → ℤ)) *
          (frameBasisMatrix M (fun i ↦ (b' i : ι → ℤ)))ᵀ).det := by
    rw [hsame, hreidx, Matrix.det_reindex_self]
  simpa [frameSubspaceCovolume, frameBasisMatrix] using congrArg Real.sqrt hdet

/-- **`ℤ`-basis invariance of `frameSubspaceCovolume`**: any `Fin n`-indexed `ℤ`-basis `b'` of
`U.intPoints` computes `frameSubspaceCovolume M U`. -/
theorem frameSubspaceCovolume_eq_of_basis {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) {U : Submodule ℚ (ι → ℚ)} {n : ℕ} (b' : Basis (Fin n) ℤ U.intPoints) :
    frameSubspaceCovolume M U =
      √(((Matrix.of fun i ↦ M *ᵥ fun j ↦ ((b' i : ι → ℤ) j : ℝ)) *
        (Matrix.of fun i ↦ M *ᵥ fun j ↦ ((b' i : ι → ℤ) j : ℝ))ᵀ).det) :=
  frameSubspaceCovolume_eq_of_basis_general M b'

/-- Expression of `frameSubspaceCovolume M U` via `Matrix.gram ℝ` in `EuclideanSpace ℝ ι` for any
finite `ℤ`-basis of `U.intPoints`. -/
theorem frameSubspaceCovolume_eq_sqrt_det_gram {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℝ) {U : Submodule ℚ (ι → ℚ)}
    (b' : Basis κ ℤ U.intPoints) :
    frameSubspaceCovolume M U =
      √((Matrix.gram ℝ fun i ↦ WithLp.toLp 2 (M *ᵥ fun j ↦ ((b' i : ι → ℤ) j : ℝ))).det) := by
  rw [frameSubspaceCovolume_eq_of_basis_general M b']
  exact congrArg (fun G : Matrix κ κ ℝ ↦ √G.det)
    (frameBasisMatrix_mul_transpose_eq_gram M fun i ↦ (b' i : ι → ℤ))

/-- `frameSubspaceCovolume M U` is always nonnegative. -/
theorem frameSubspaceCovolume_nonneg {ι : Type*} [Fintype ι]
    (M : Matrix ι ι ℝ) (U : Submodule ℚ (ι → ℚ)) :
    0 ≤ frameSubspaceCovolume M U :=
  Real.sqrt_nonneg _

/-- Squared covolume formula `frameSubspaceCovolume M U ^ 2 = det (gram ℝ ...)` on any `ℤ`-basis
`b'` of `U.intPoints`. -/
theorem frameSubspaceCovolume_sq_eq_det_gram {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℝ) {U : Submodule ℚ (ι → ℚ)}
    (b' : Basis κ ℤ U.intPoints) :
    frameSubspaceCovolume M U ^ 2 =
      (Matrix.gram ℝ fun i ↦ WithLp.toLp 2 (M *ᵥ fun j ↦ ((b' i : ι → ℤ) j : ℝ))).det := by
  rw [frameSubspaceCovolume_eq_sqrt_det_gram M b']
  exact Real.sq_sqrt (Matrix.posSemidef_gram ℝ _).det_nonneg

/-- Squared covolume formula in `A * Aᵀ` form for any `ℤ`-basis `b'` of `U.intPoints`. -/
theorem frameSubspaceCovolume_sq_eq_det_mul_transpose {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (M : Matrix ι ι ℝ) {U : Submodule ℚ (ι → ℚ)}
    (b' : Basis κ ℤ U.intPoints) :
    frameSubspaceCovolume M U ^ 2 =
      ((Matrix.of fun i ↦ M *ᵥ fun j ↦ ((b' i : ι → ℤ) j : ℝ)) *
        (Matrix.of fun i ↦ M *ᵥ fun j ↦ ((b' i : ι → ℤ) j : ℝ))ᵀ).det := by
  rw [frameSubspaceCovolume_sq_eq_det_gram M b',
    ← frameBasisMatrix_mul_transpose_eq_gram M (fun i ↦ (b' i : ι → ℤ))]
  rfl

/-- The zero rational subspace `⊥` has frame covolume `1` under any frame matrix `M`. -/
@[simp]
theorem frameSubspaceCovolume_bot {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    frameSubspaceCovolume M (⊥ : Submodule ℚ (ι → ℚ)) = 1 := by
  have hsub : Subsingleton (⊥ : Submodule ℚ (ι → ℚ)).intPoints := by
    refine Subsingleton.intro fun x y ↦ Subtype.ext ?_
    ext i
    have hx := Submodule.mem_intPoints.mp x.2
    have hy := Submodule.mem_intPoints.mp y.2
    rw [Submodule.mem_bot] at hx hy
    have hx0 : ((x : ι → ℤ) i : ℚ) = 0 := congrFun hx i
    have hy0 : ((y : ι → ℤ) i : ℚ) = 0 := congrFun hy i
    exact Int.cast_injective (hx0.trans hy0.symm)
  let b0 : Basis (Fin 0) ℤ (⊥ : Submodule ℚ (ι → ℚ)).intPoints := Basis.empty _
  rw [frameSubspaceCovolume_eq_of_basis M b0]
  simp

/-- The full rational space `⊤` has frame covolume `|M.det|`. -/
@[simp]
theorem frameSubspaceCovolume_top {ι : Type*} [Fintype ι] [DecidableEq ι]
    (M : Matrix ι ι ℝ) :
    frameSubspaceCovolume M (⊤ : Submodule ℚ (ι → ℚ)) = |M.det| := by
  have htop : (⊤ : Submodule ℚ (ι → ℚ)).intPoints = ⊤ := by
    ext z
    simp
  let bTop : Basis ι ℤ (⊤ : Submodule ℚ (ι → ℚ)).intPoints :=
    (Pi.basisFun ℤ ι).map ((LinearEquiv.ofTop _ htop).symm)
  rw [frameSubspaceCovolume_eq_of_basis_general M bTop]
  have hA : (Matrix.of fun i ↦ M *ᵥ fun j ↦ ((bTop i : ι → ℤ) j : ℝ)) = Mᵀ := by
    ext i j
    have hb : (bTop i : ι → ℤ) = (Pi.single i 1 : ι → ℤ) := by
      simp [bTop]
    rw [Matrix.of_apply, hb]
    have hcast :
        (fun k ↦ (((Pi.single i (1 : ℤ) : ι → ℤ) k : ℤ) : ℝ)) =
          (Pi.single i (1 : ℝ) : ι → ℝ) := by
      ext k
      by_cases hki : k = i
      · subst hki
        simp
      · simp [hki]
    rw [hcast, Matrix.mulVec_single_one, Matrix.transpose_apply]
    rfl
  rw [hA, Matrix.transpose_transpose, Matrix.det_mul, Matrix.det_transpose, ← sq,
    Real.sqrt_sq_eq_abs]

/-- **Strict positivity**: when `IsUnit M.det`, every rational subspace `U` has strictly positive
frame covolume `0 < frameSubspaceCovolume M U`. -/
theorem frameSubspaceCovolume_pos {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M.det) (U : Submodule ℚ (ι → ℚ)) :
    0 < frameSubspaceCovolume M U := by
  set b := Module.finBasis ℤ U.intPoints
  rw [frameSubspaceCovolume_eq_sqrt_det_gram M b, Real.sqrt_pos]
  have hli_base : LinearIndependent ℝ (fun i j ↦ ((b i : ι → ℤ) j : ℝ)) :=
    Submodule.linearIndependent_intCast_basis_intPoints b ℝ
  have hinj_M : Function.Injective M.mulVecLin := by
    intro x y hxy
    have hinv := congrArg (M⁻¹ *ᵥ ·) hxy
    simpa [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hM] using hinv
  have hli_M : LinearIndependent ℝ (fun i ↦ M *ᵥ fun j ↦ ((b i : ι → ℤ) j : ℝ)) := by
    simpa [Function.comp_def] using hli_base.map' M.mulVecLin (LinearMap.ker_eq_bot.mpr hinj_M)
  have hli_lp :
      LinearIndependent ℝ (fun i ↦ WithLp.toLp 2 (M *ᵥ fun j ↦ ((b i : ι → ℤ) j : ℝ))) := by
    simpa [Function.comp_def] using
      hli_M.map' (WithLp.linearEquiv 2 ℝ (ι → ℝ)).symm.toLinearMap (LinearEquiv.ker _)
  exact (Matrix.posDef_gram_of_linearIndependent hli_lp).det_pos

/-- At the standard Euclidean frame `M = 1`, `frameSubspaceCovolume` coincides with the lattice
covolume `ZLattice.covolume U.intLattice`. -/
theorem frameSubspaceCovolume_one_eq_covolume_intLattice {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Submodule ℚ (ι → ℚ)) :
    frameSubspaceCovolume (1 : Matrix ι ι ℝ) U = ZLattice.covolume U.intLattice := by
  set b := Module.finBasis ℤ U.intPoints
  have hsq :
      frameSubspaceCovolume (1 : Matrix ι ι ℝ) U ^ 2 = ZLattice.covolume U.intLattice ^ 2 := by
    rw [frameSubspaceCovolume_sq_eq_det_gram (1 : Matrix ι ι ℝ) b,
      ZLattice.covolume_sq_eq_det_gram U.intLattice (b.map U.intPointsEquivIntLattice)]
    congr 1
    ext i₁ i₂
    simp
  have h1 : 0 ≤ frameSubspaceCovolume (1 : Matrix ι ι ℝ) U := frameSubspaceCovolume_nonneg _ _
  have h2 : 0 ≤ ZLattice.covolume U.intLattice := (ZLattice.covolume_pos U.intLattice _).le
  have hdiff :=
    sq_nonneg (frameSubspaceCovolume (1 : Matrix ι ι ℝ) U - ZLattice.covolume U.intLattice)
  nlinarith

/-- At `M = 1`, `frameSubspaceCovolume` equals the absolute Arakelov subspace height
`U.subspaceHeight`. -/
theorem frameSubspaceCovolume_one_eq_subspaceHeight {ι : Type*} [Fintype ι] [LinearOrder ι]
    (U : Submodule ℚ (ι → ℚ)) :
    frameSubspaceCovolume (1 : Matrix ι ι ℝ) U = U.subspaceHeight := by
  rw [frameSubspaceCovolume_one_eq_covolume_intLattice, Submodule.covolume_intLattice]

/-! ### 3. Pure-Tensor Subspaces, Retractions, and Exact Multiplicativity -/

/-- The rational pure-tensor subspace `U₁ ⊗ U₂ ≤ (ι₁ × ι₂ → ℚ)` spanned by decomposable tensors
`fun (i, j) ↦ u₁ i * u₂ j` with `u₁ ∈ U₁` and `u₂ ∈ U₂`. -/
def pureTensorSubspace {ι₁ ι₂ : Type*}
    (U₁ : Submodule ℚ (ι₁ → ℚ)) (U₂ : Submodule ℚ (ι₂ → ℚ)) :
    Submodule ℚ (ι₁ × ι₂ → ℚ) :=
  Submodule.span ℚ {w | ∃ u₁ ∈ U₁, ∃ u₂ ∈ U₂, w = fun (i, j) ↦ u₁ i * u₂ j}

/-- Every decomposable tensor `fun (i, j) ↦ u₁ i * u₂ j` with `u₁ ∈ U₁` and `u₂ ∈ U₂` belongs to
`pureTensorSubspace U₁ U₂`. -/
theorem pureTensor_mem_pureTensorSubspace {ι₁ ι₂ : Type*}
    {U₁ : Submodule ℚ (ι₁ → ℚ)} {U₂ : Submodule ℚ (ι₂ → ℚ)}
    {u₁ : ι₁ → ℚ} {u₂ : ι₂ → ℚ} (hu₁ : u₁ ∈ U₁) (hu₂ : u₂ ∈ U₂) :
    (fun (i, j) ↦ u₁ i * u₂ j) ∈ pureTensorSubspace U₁ U₂ :=
  Submodule.subset_span ⟨u₁, hu₁, u₂, hu₂, rfl⟩

/-- Monotonicity of `pureTensorSubspace` in both arguments. -/
theorem pureTensorSubspace_mono {ι₁ ι₂ : Type*}
    {U₁ V₁ : Submodule ℚ (ι₁ → ℚ)} {U₂ V₂ : Submodule ℚ (ι₂ → ℚ)}
    (h₁ : U₁ ≤ V₁) (h₂ : U₂ ≤ V₂) :
    pureTensorSubspace U₁ U₂ ≤ pureTensorSubspace V₁ V₂ := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
  exact pureTensor_mem_pureTensorSubspace (h₁ hu₁) (h₂ hu₂)

/-- Left-annihilation `pureTensorSubspace ⊥ U₂ = ⊥`. -/
@[simp]
theorem pureTensorSubspace_bot_left {ι₁ ι₂ : Type*} (U₂ : Submodule ℚ (ι₂ → ℚ)) :
    pureTensorSubspace (⊥ : Submodule ℚ (ι₁ → ℚ)) U₂ = ⊥ := by
  refine le_antisymm (Submodule.span_le.2 ?_) bot_le
  rintro _ ⟨u₁, hu₁, u₂, _, rfl⟩
  rw [Submodule.mem_bot] at hu₁
  simp only [SetLike.mem_coe, Submodule.mem_bot]
  ext ⟨i, j⟩
  simp [hu₁]

/-- Right-annihilation `pureTensorSubspace U₁ ⊥ = ⊥`. -/
@[simp]
theorem pureTensorSubspace_bot_right {ι₁ ι₂ : Type*} (U₁ : Submodule ℚ (ι₁ → ℚ)) :
    pureTensorSubspace U₁ (⊥ : Submodule ℚ (ι₂ → ℚ)) = ⊥ := by
  refine le_antisymm (Submodule.span_le.2 ?_) bot_le
  rintro _ ⟨u₁, _, u₂, hu₂, rfl⟩
  rw [Submodule.mem_bot] at hu₂
  simp only [SetLike.mem_coe, Submodule.mem_bot]
  ext ⟨i, j⟩
  simp [hu₂]

/-- Full tensor product `pureTensorSubspace ⊤ ⊤ = ⊤` on finite index types. -/
@[simp]
theorem pureTensorSubspace_top_top {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂] :
    pureTensorSubspace (⊤ : Submodule ℚ (ι₁ → ℚ)) (⊤ : Submodule ℚ (ι₂ → ℚ)) = ⊤ := by
  classical
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  refine top_unique fun w _ ↦ ?_
  have hw : w = ∑ p : ι₁ × ι₂, w p •
      (fun (i, j) ↦ (Pi.single p.1 (1 : ℚ) : ι₁ → ℚ) i *
        (Pi.single p.2 (1 : ℚ) : ι₂ → ℚ) j) := by
    ext ⟨i₀, j₀⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (i₀, j₀)]
    · simp
    · intro p _ hp
      by_cases h1 : i₀ = p.1
      · have h2 : j₀ ≠ p.2 := fun h2 ↦ hp (Prod.ext h1.symm h2.symm)
        simp [h1, h2]
      · simp [h1]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ _))
  rw [hw]
  refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ (w p) ?_
  exact pureTensor_mem_pureTensorSubspace Submodule.mem_top Submodule.mem_top

/-- **Smith-normal-form integer coordinate retraction**: because `U.intPoints` is saturated in
`ℤ^ι`, any `ℤ`-basis `b : Basis κ ℤ U.intPoints` admits an integer dual matrix `R : Matrix κ ι ℤ`
satisfying `∑ i, R a i * (b a' : ι → ℤ) i = δ_{a, a'}`. -/
theorem exists_intPoints_coord_retraction {ι κ : Type*} [Fintype ι] [Finite κ] [DecidableEq κ]
    {U : Submodule ℚ (ι → ℚ)} (b : Basis κ ℤ U.intPoints) :
    ∃ R : Matrix κ ι ℤ, ∀ a a' : κ,
      (∑ i : ι, R a i * (b a' : ι → ℤ) i) = if a = a' then 1 else 0 := by
  classical
  cases nonempty_fintype κ
  obtain ⟨n, o, hno, bO, bN, coeff, hsnf⟩ :=
    Submodule.exists_smith_normal_form_of_le (Pi.basisFun ℤ ι) U.intPoints ⊤ le_top
  let bM : Basis (Fin o) ℤ (ι → ℤ) := bO.map (LinearEquiv.ofTop _ rfl)
  have hsnf' (k : Fin n) : (bN k : ι → ℤ) = coeff k • bM (Fin.castLE hno k) := by
    simpa [bM] using hsnf k
  have hcoeff_ne (k : Fin n) : coeff k ≠ 0 := by
    intro hk0
    apply bN.ne_zero k
    apply Subtype.ext
    change (bN k : ι → ℤ) = 0
    rw [hsnf' k, hk0, zero_smul]
  have hbM_mem (k : Fin n) : bM (Fin.castLE hno k) ∈ U.intPoints := by
    refine Submodule.mem_intPoints_of_smul_mem (hcoeff_ne k) ?_
    rw [← hsnf' k]
    exact (bN k).2
  have hunit (k : Fin n) :
      coeff k * bN.repr ⟨bM (Fin.castLE hno k), hbM_mem k⟩ k = 1 := by
    have helem : bN k = coeff k • (⟨bM (Fin.castLE hno k), hbM_mem k⟩ : U.intPoints) := by
      apply Subtype.ext
      exact hsnf' k
    have hrepr := congrArg (fun x : U.intPoints ↦ bN.repr x k) helem
    rw [Basis.repr_self, Finsupp.single_eq_same, map_smul, Finsupp.smul_apply,
      smul_eq_mul] at hrepr
    exact hrepr.symm
  let invc : Fin n → ℤ := fun k ↦ bN.repr ⟨bM (Fin.castLE hno k), hbM_mem k⟩ k
  let retr : (ι → ℤ) →ₗ[ℤ] U.intPoints :=
    { toFun := fun x ↦ ∑ k : Fin n, (invc k * bM.repr x (Fin.castLE hno k)) • bN k
      map_add' := fun x y ↦ by
        simp only [map_add, Finsupp.add_apply, mul_add, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [map_smul, Finsupp.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [← mul_smul]
        congr 1
        ring }
  have hretr_bN (k₀ : Fin n) : retr (bN k₀ : ι → ℤ) = bN k₀ := by
    change (∑ k : Fin n, (invc k * bM.repr (bN k₀ : ι → ℤ) (Fin.castLE hno k)) • bN k) = bN k₀
    rw [hsnf' k₀]
    rw [Finset.sum_eq_single k₀]
    · simp only [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_eq_same]
      have h1 : invc k₀ * coeff k₀ = 1 := by
        rw [mul_comm]
        exact hunit k₀
      rw [h1, one_smul]
    · intro k _ hk
      have hne : Fin.castLE hno k₀ ≠ Fin.castLE hno k := fun hEq ↦
        hk ((Fin.castLE_injective hno hEq).symm)
      simp only [map_smul, Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one,
        Finsupp.single_apply, hne, ↓reduceIte, mul_zero, zero_smul]
    · intro hmem
      exact False.elim (hmem (Finset.mem_univ k₀))
  have hretr_all (z : U.intPoints) : retr (z : ι → ℤ) = z := by
    have hsum : z = ∑ k : Fin n, bN.repr z k • bN k := (bN.sum_repr z).symm
    have hcoe : (z : ι → ℤ) = ∑ k : Fin n, bN.repr z k • (bN k : ι → ℤ) := by
      ext j
      have hj := congrArg (fun u : U.intPoints ↦ (u : ι → ℤ) j) hsum
      rw [coe_finset_sum_intSubmodule] at hj
      simpa using hj
    rw [hcoe, map_sum]
    conv_rhs => rw [hsum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, hretr_bN k]
  let coordMap : (ι → ℤ) →ₗ[ℤ] (κ → ℤ) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ κ).toLinearMap.comp (b.repr.toLinearMap.comp retr)
  refine ⟨Matrix.of fun a i ↦ coordMap (Pi.single i 1) a, fun a a' ↦ ?_⟩
  have hdecomp : (b a' : ι → ℤ) = ∑ i : ι, (b a' : ι → ℤ) i • (Pi.single i 1 : ι → ℤ) := by
    ext j
    simp [Pi.single_apply]
  have happ : coordMap (b a' : ι → ℤ) a = if a = a' then 1 else 0 := by
    simp [coordMap, hretr_all (b a'), Finsupp.single_apply, eq_comm]
  have hsum_coord :
      coordMap (b a' : ι → ℤ) a =
        ∑ i : ι, coordMap (Pi.single i 1) a * (b a' : ι → ℤ) i := by
    conv_lhs => rw [hdecomp]
    rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [map_smul, Pi.smul_apply, smul_eq_mul, mul_comm]
  rw [hsum_coord] at happ
  simpa only [Matrix.of_apply] using happ

/-- Rational `ℚ`-span of product basis vectors from `U₁.intPoints` and `U₂.intPoints` equals
`pureTensorSubspace U₁ U₂`. -/
theorem span_rat_pureTensor_basis {ι₁ ι₂ κ₁ κ₂ : Type*} [Finite ι₁] [Finite ι₂]
    [Finite κ₁] [Finite κ₂]
    {U₁ : Submodule ℚ (ι₁ → ℚ)} {U₂ : Submodule ℚ (ι₂ → ℚ)}
    (b₁ : Basis κ₁ ℤ U₁.intPoints) (b₂ : Basis κ₂ ℤ U₂.intPoints) :
    Submodule.span ℚ
        (Set.range fun p : κ₁ × κ₂ ↦ fun (i, j) ↦
          ((b₁ p.1 : ι₁ → ℤ) i : ℚ) * ((b₂ p.2 : ι₂ → ℤ) j : ℚ)) =
      pureTensorSubspace U₁ U₂ := by
  cases nonempty_fintype κ₁
  cases nonempty_fintype κ₂
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨a, c⟩, rfl⟩
    exact pureTensor_mem_pureTensorSubspace
      (Submodule.mem_intPoints.mp (b₁ a).2) (Submodule.mem_intPoints.mp (b₂ c).2)
  · rintro _ ⟨u₁, hu₁, u₂, hu₂, rfl⟩
    rw [← Submodule.span_intCast_basis_intPoints b₁,
      Submodule.mem_span_range_iff_exists_fun] at hu₁
    rw [← Submodule.span_intCast_basis_intPoints b₂,
      Submodule.mem_span_range_iff_exists_fun] at hu₂
    obtain ⟨c₁, rfl⟩ := hu₁
    obtain ⟨c₂, rfl⟩ := hu₂
    rw [SetLike.mem_coe, Submodule.mem_span_range_iff_exists_fun]
    refine ⟨fun p ↦ c₁ p.1 * c₂ p.2, ?_⟩
    ext ⟨i, j⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    rw [Fintype.sum_prod_type]
    calc
      ∑ a, ∑ c, c₁ a * c₂ c * (((b₁ a : ι₁ → ℤ) i : ℚ) * ((b₂ c : ι₂ → ℤ) j : ℚ))
        = ∑ a, (c₁ a * ((b₁ a : ι₁ → ℤ) i : ℚ)) *
            ∑ c, c₂ c * ((b₂ c : ι₂ → ℤ) j : ℚ) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun c _ ↦ ?_
            ring
      _ = (∑ a, c₁ a * ((b₁ a : ι₁ → ℤ) i : ℚ)) *
            ∑ c, c₂ c * ((b₂ c : ι₂ → ℤ) j : ℚ) := by
            rw [← Finset.sum_mul]

/-- **Saturated product `ℤ`-basis**: if `b₁` is a `ℤ`-basis of `U₁.intPoints` and `b₂` is a
`ℤ`-basis of `U₂.intPoints`, then `(a, c) ↦ b₁ a ⊗ b₂ c` is a `ℤ`-basis of the saturated lattice
`(pureTensorSubspace U₁ U₂).intPoints`. -/
noncomputable def pureTensorIntBasis {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {U₁ : Submodule ℚ (ι₁ → ℚ)} {U₂ : Submodule ℚ (ι₂ → ℚ)}
    (b₁ : Basis κ₁ ℤ U₁.intPoints) (b₂ : Basis κ₂ ℤ U₂.intPoints) :
    Basis (κ₁ × κ₂) ℤ (pureTensorSubspace U₁ U₂).intPoints := by
  let z : κ₁ × κ₂ → (pureTensorSubspace U₁ U₂).intPoints := fun p ↦
    ⟨fun (i, j) ↦ (b₁ p.1 : ι₁ → ℤ) i * (b₂ p.2 : ι₂ → ℤ) j, by
      rw [Submodule.mem_intPoints]
      have h1 := Submodule.mem_intPoints.mp (b₁ p.1).2
      have h2 := Submodule.mem_intPoints.mp (b₂ p.2).2
      have hpure := pureTensor_mem_pureTensorSubspace h1 h2
      convert hpure using 1
      ext ⟨i, j⟩
      simp⟩
  have hdual : ∃ R : Matrix (κ₁ × κ₂) (ι₁ × ι₂) ℤ, ∀ p p' : κ₁ × κ₂,
      (∑ q : ι₁ × ι₂, R p q * (z p' : ι₁ × ι₂ → ℤ) q) = if p = p' then 1 else 0 := by
    obtain ⟨R₁, hR₁⟩ := exists_intPoints_coord_retraction b₁
    obtain ⟨R₂, hR₂⟩ := exists_intPoints_coord_retraction b₂
    refine ⟨Matrix.of fun p q ↦ R₁ p.1 q.1 * R₂ p.2 q.2, fun p p' ↦ ?_⟩
    rw [Fintype.sum_prod_type]
    have hprod :
        (∑ i : ι₁, ∑ j : ι₂, (R₁ p.1 i * R₂ p.2 j) *
            ((b₁ p'.1 : ι₁ → ℤ) i * (b₂ p'.2 : ι₂ → ℤ) j)) =
          (∑ i : ι₁, R₁ p.1 i * (b₁ p'.1 : ι₁ → ℤ) i) *
            (∑ j : ι₂, R₂ p.2 j * (b₂ p'.2 : ι₂ → ℤ) j) := by
      calc
        (∑ i : ι₁, ∑ j : ι₂, (R₁ p.1 i * R₂ p.2 j) *
            ((b₁ p'.1 : ι₁ → ℤ) i * (b₂ p'.2 : ι₂ → ℤ) j))
          = ∑ i : ι₁, (R₁ p.1 i * (b₁ p'.1 : ι₁ → ℤ) i) *
              ∑ j : ι₂, R₂ p.2 j * (b₂ p'.2 : ι₂ → ℤ) j := by
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              ring
        _ = (∑ i : ι₁, R₁ p.1 i * (b₁ p'.1 : ι₁ → ℤ) i) *
              (∑ j : ι₂, R₂ p.2 j * (b₂ p'.2 : ι₂ → ℤ) j) := by
              rw [← Finset.sum_mul]
    simp only [Matrix.of_apply, z]
    rw [hprod, hR₁ p.1 p'.1, hR₂ p.2 p'.2]
    by_cases hp1 : p.1 = p'.1
    · by_cases hp2 : p.2 = p'.2
      · have hp : p = p' := Prod.ext hp1 hp2
        subst hp
        simp only [↓reduceIte, mul_one]
      · have hp : p ≠ p' := fun h ↦ hp2 (congrArg Prod.snd h)
        simp only [hp1, hp2, hp, ↓reduceIte, mul_zero]
    · have hp : p ≠ p' := fun h ↦ hp1 (congrArg Prod.fst h)
      simp only [hp1, hp, ↓reduceIte, zero_mul]
  have hli : LinearIndependent ℤ z := by
    obtain ⟨R, hR⟩ := hdual
    rw [Fintype.linearIndependent_iff]
    intro c hc p₀
    have hc_val : ∀ q : ι₁ × ι₂, (∑ p, c p * (z p : ι₁ × ι₂ → ℤ) q) = 0 := by
      intro q
      have h0 := congrArg (fun u : (pureTensorSubspace U₁ U₂).intPoints ↦ (u : ι₁ × ι₂ → ℤ) q) hc
      rw [coe_finset_sum_intSubmodule] at h0
      simpa [zsmul_eq_mul] using h0
    have hsum : (∑ q : ι₁ × ι₂, R p₀ q * ∑ p, c p * (z p : ι₁ × ι₂ → ℤ) q) = 0 := by
      simp [hc_val]
    have hswap :
        (∑ q : ι₁ × ι₂, R p₀ q * ∑ p, c p * (z p : ι₁ × ι₂ → ℤ) q) = c p₀ := by
      calc
        (∑ q : ι₁ × ι₂, R p₀ q * ∑ p, c p * (z p : ι₁ × ι₂ → ℤ) q)
          = ∑ q : ι₁ × ι₂, ∑ p, c p * (R p₀ q * (z p : ι₁ × ι₂ → ℤ) q) := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              ring
        _ = ∑ p, c p * ∑ q : ι₁ × ι₂, R p₀ q * (z p : ι₁ × ι₂ → ℤ) q := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [← Finset.mul_sum]
        _ = ∑ p, c p * (if p₀ = p then 1 else 0) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              rw [hR p₀ p]
        _ = c p₀ := by simp
    exact hswap.symm.trans hsum
  have hspan : Submodule.span ℤ (Set.range z) = ⊤ := by
    obtain ⟨R, hR⟩ := hdual
    refine top_unique fun w _ ↦ ?_
    have hwQ : (fun q ↦ ((w : ι₁ × ι₂ → ℤ) q : ℚ)) ∈
        Submodule.span ℚ (Set.range fun p : κ₁ × κ₂ ↦ fun (i, j) ↦
          ((b₁ p.1 : ι₁ → ℤ) i : ℚ) * ((b₂ p.2 : ι₂ → ℤ) j : ℚ)) := by
      rw [span_rat_pureTensor_basis b₁ b₂]
      exact Submodule.mem_intPoints.mp w.2
    rw [Submodule.mem_span_range_iff_exists_fun] at hwQ
    obtain ⟨r, hr⟩ := hwQ
    have hr_sum : ∀ q : ι₁ × ι₂,
        ((w : ι₁ × ι₂ → ℤ) q : ℚ) = ∑ p : κ₁ × κ₂, r p * ((z p : ι₁ × ι₂ → ℤ) q : ℚ) := by
      intro q
      rcases q with ⟨i, j⟩
      have hq := congrFun hr.symm (i, j)
      simpa [z, Finset.sum_apply, smul_eq_mul] using hq
    let m : κ₁ × κ₂ → ℤ := fun p₀ ↦ ∑ q : ι₁ × ι₂, R p₀ q * (w : ι₁ × ι₂ → ℤ) q
    have hr_eq_m : ∀ p₀ : κ₁ × κ₂, r p₀ = (m p₀ : ℚ) := by
      intro p₀
      calc
        r p₀ = ∑ p : κ₁ × κ₂, r p * (if p₀ = p then (1 : ℚ) else 0) := by simp
        _ = ∑ p : κ₁ × κ₂, r p *
              (∑ q : ι₁ × ι₂, (R p₀ q : ℚ) * ((z p : ι₁ × ι₂ → ℤ) q : ℚ)) := by
              refine Finset.sum_congr rfl fun p _ ↦ ?_
              congr 1
              have hRp := congrArg (Int.cast (R := ℚ)) (hR p₀ p)
              simpa using hRp.symm
        _ = ∑ q : ι₁ × ι₂, (R p₀ q : ℚ) *
              ∑ p : κ₁ × κ₂, r p * ((z p : ι₁ × ι₂ → ℤ) q : ℚ) := by
              calc
                (∑ p : κ₁ × κ₂, r p *
                    ∑ q : ι₁ × ι₂, (R p₀ q : ℚ) * ((z p : ι₁ × ι₂ → ℤ) q : ℚ))
                  = ∑ p : κ₁ × κ₂, ∑ q : ι₁ × ι₂,
                      r p * ((R p₀ q : ℚ) * ((z p : ι₁ × ι₂ → ℤ) q : ℚ)) := by
                      refine Finset.sum_congr rfl fun p _ ↦ ?_
                      rw [Finset.mul_sum]
                _ = ∑ q : ι₁ × ι₂, ∑ p : κ₁ × κ₂,
                      (R p₀ q : ℚ) * (r p * ((z p : ι₁ × ι₂ → ℤ) q : ℚ)) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun q _ ↦ ?_
                      refine Finset.sum_congr rfl fun p _ ↦ ?_
                      ring
                _ = ∑ q : ι₁ × ι₂, (R p₀ q : ℚ) *
                      ∑ p : κ₁ × κ₂, r p * ((z p : ι₁ × ι₂ → ℤ) q : ℚ) := by
                      refine Finset.sum_congr rfl fun q _ ↦ ?_
                      rw [← Finset.mul_sum]
        _ = ∑ q : ι₁ × ι₂, (R p₀ q : ℚ) * ((w : ι₁ × ι₂ → ℤ) q : ℚ) := by
              refine Finset.sum_congr rfl fun q _ ↦ ?_
              rw [← hr_sum q]
        _ = (m p₀ : ℚ) := by simp [m]
    have hw_eq : w = ∑ p : κ₁ × κ₂, m p • z p := by
      apply Subtype.ext
      ext q
      rw [coe_finset_sum_intSubmodule]
      apply Int.cast_injective (α := ℚ)
      rw [hr_sum q, Int.cast_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      simp [hr_eq_m p]
    rw [hw_eq]
    exact Submodule.sum_mem _ fun p _ ↦
      Submodule.smul_mem _ (m p) (Submodule.subset_span ⟨p, rfl⟩)
  exact Basis.mk hli hspan.ge

/-- Coordinate evaluation of `pureTensorIntBasis b₁ b₂`. -/
theorem coe_pureTensorIntBasis_apply {ι₁ ι₂ κ₁ κ₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    [Fintype κ₁] [DecidableEq κ₁] [Fintype κ₂] [DecidableEq κ₂]
    {U₁ : Submodule ℚ (ι₁ → ℚ)} {U₂ : Submodule ℚ (ι₂ → ℚ)}
    (b₁ : Basis κ₁ ℤ U₁.intPoints) (b₂ : Basis κ₂ ℤ U₂.intPoints)
    (p : κ₁ × κ₂) (q : ι₁ × ι₂) :
    ((pureTensorIntBasis b₁ b₂ p : (pureTensorSubspace U₁ U₂).intPoints) : ι₁ × ι₂ → ℤ) q =
      (b₁ p.1 : ι₁ → ℤ) q.1 * (b₂ p.2 : ι₂ → ℤ) q.2 := by
  rcases q with ⟨i, j⟩
  simp [pureTensorIntBasis]

/-- **Integral lattice saturation of `pureTensorSubspace`**: the integral points of
`pureTensorSubspace U₁ U₂` are spanned over `ℤ` by pure products of integral points of `U₁` and
`U₂`. -/
theorem span_pureTensor_intPoints {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (U₁ : Submodule ℚ (ι₁ → ℚ)) (U₂ : Submodule ℚ (ι₂ → ℚ)) :
    Submodule.span ℤ
        {z : ι₁ × ι₂ → ℤ | ∃ z₁ ∈ U₁.intPoints, ∃ z₂ ∈ U₂.intPoints,
          z = fun (i, j) ↦ z₁ i * z₂ j} =
      (pureTensorSubspace U₁ U₂).intPoints := by
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  set b₁ := Module.finBasis ℤ U₁.intPoints
  set b₂ := Module.finBasis ℤ U₂.intPoints
  let b := pureTensorIntBasis b₁ b₂
  refine le_antisymm (Submodule.span_le.2 ?_) fun z hz ↦ ?_
  · rintro _ ⟨z₁, hz₁, z₂, hz₂, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_intPoints]
    have hpure := pureTensor_mem_pureTensorSubspace
      (Submodule.mem_intPoints.mp hz₁) (Submodule.mem_intPoints.mp hz₂)
    convert hpure using 1
    ext ⟨i, j⟩
    simp
  · have hsum : (⟨z, hz⟩ : (pureTensorSubspace U₁ U₂).intPoints) =
        ∑ p, b.repr ⟨z, hz⟩ p • b p := (b.sum_repr ⟨z, hz⟩).symm
    have hz_eq : z = ∑ p, b.repr ⟨z, hz⟩ p • (b p : ι₁ × ι₂ → ℤ) := by
      ext q
      have hq := congrArg (fun u : (pureTensorSubspace U₁ U₂).intPoints ↦ (u : ι₁ × ι₂ → ℤ) q) hsum
      rw [coe_finset_sum_intSubmodule] at hq
      simpa using hq
    rw [hz_eq]
    refine Submodule.sum_mem _ fun p _ ↦ Submodule.smul_mem _ _ ?_
    refine Submodule.subset_span ⟨(b₁ p.1 : ι₁ → ℤ), (b₁ p.1).2, (b₂ p.2 : ι₂ → ℤ), (b₂ p.2).2, ?_⟩
    ext ⟨i, j⟩
    exact coe_pureTensorIntBasis_apply b₁ b₂ p (i, j)

/-- **Dimension multiplicativity**: `finrank ℚ (pureTensorSubspace U₁ U₂) =
finrank ℚ U₁ * finrank ℚ U₂`. -/
theorem finrank_pureTensorSubspace {ι₁ ι₂ : Type*} [Finite ι₁] [Finite ι₂]
    (U₁ : Submodule ℚ (ι₁ → ℚ)) (U₂ : Submodule ℚ (ι₂ → ℚ)) :
    Module.finrank ℚ (pureTensorSubspace U₁ U₂) =
      Module.finrank ℚ U₁ * Module.finrank ℚ U₂ := by
  cases nonempty_fintype ι₁
  cases nonempty_fintype ι₂
  set b₁ := Module.finBasis ℤ U₁.intPoints
  set b₂ := Module.finBasis ℤ U₂.intPoints
  let b := pureTensorIntBasis b₁ b₂
  rw [← Submodule.finrank_intPoints (pureTensorSubspace U₁ U₂),
    Module.finrank_eq_card_basis b, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Submodule.finrank_intPoints U₁, Submodule.finrank_intPoints U₂]

/-- **Exact pure-tensor covolume multiplicativity**: under a Kronecker metric frame
`kroneckerFrame M₁ M₂`, the covolume of `pureTensorSubspace U₁ U₂` factors as
`frameSubspaceCovolume M₁ U₁ ^ finrank ℚ U₂ * frameSubspaceCovolume M₂ U₂ ^ finrank ℚ U₁`. -/
theorem frameSubspaceCovolume_pureTensorSubspace {ι₁ ι₂ : Type*} [Fintype ι₁] [Fintype ι₂]
    (M₁ : Matrix ι₁ ι₁ ℝ) (M₂ : Matrix ι₂ ι₂ ℝ)
    (U₁ : Submodule ℚ (ι₁ → ℚ)) (U₂ : Submodule ℚ (ι₂ → ℚ)) :
    frameSubspaceCovolume (kroneckerFrame M₁ M₂) (pureTensorSubspace U₁ U₂) =
      frameSubspaceCovolume M₁ U₁ ^ Module.finrank ℚ U₂ *
        frameSubspaceCovolume M₂ U₂ ^ Module.finrank ℚ U₁ := by
  set b₁ := Module.finBasis ℤ U₁.intPoints
  set b₂ := Module.finBasis ℤ U₂.intPoints
  let b := pureTensorIntBasis b₁ b₂
  rw [frameSubspaceCovolume_eq_of_basis_general (kroneckerFrame M₁ M₂) b]
  let A₁ : Matrix (Fin (Module.finrank ℤ U₁.intPoints)) ι₁ ℝ :=
    Matrix.of fun a ↦ M₁ *ᵥ fun i ↦ ((b₁ a : ι₁ → ℤ) i : ℝ)
  let A₂ : Matrix (Fin (Module.finrank ℤ U₂.intPoints)) ι₂ ℝ :=
    Matrix.of fun c ↦ M₂ *ᵥ fun j ↦ ((b₂ c : ι₂ → ℤ) j : ℝ)
  have hA :
      (Matrix.of fun p ↦ kroneckerFrame M₁ M₂ *ᵥ fun q ↦
          (((b p : (pureTensorSubspace U₁ U₂).intPoints) : ι₁ × ι₂ → ℤ) q : ℝ)) =
        A₁ ⊗ₖ A₂ := by
    ext ⟨a, c⟩ ⟨i, j⟩
    simp only [Matrix.of_apply, Matrix.kronecker_apply, A₁, A₂]
    have hvec :
        (fun q : ι₁ × ι₂ ↦
            (((b (a, c) : (pureTensorSubspace U₁ U₂).intPoints) : ι₁ × ι₂ → ℤ) q : ℝ)) =
          fun q : ι₁ × ι₂ ↦ ((b₁ a : ι₁ → ℤ) q.1 : ℝ) * ((b₂ c : ι₂ → ℤ) q.2 : ℝ) := by
      ext q
      rw [coe_pureTensorIntBasis_apply]
      push_cast
      rfl
    rw [hvec]
    exact kroneckerFrame_mulVec_pure M₁ M₂
      (fun i' ↦ ((b₁ a : ι₁ → ℤ) i' : ℝ)) (fun j' ↦ ((b₂ c : ι₂ → ℤ) j' : ℝ)) (i, j)
  have hgram :
      (A₁ ⊗ₖ A₂) * (A₁ ⊗ₖ A₂)ᵀ = (A₁ * A₁ᵀ) ⊗ₖ (A₂ * A₂ᵀ) := by
    have htr : (A₁ ⊗ₖ A₂)ᵀ = A₁ᵀ ⊗ₖ A₂ᵀ := (Matrix.kroneckerMap_transpose (· * ·) A₁ A₂).symm
    rw [htr, ← Matrix.mul_kronecker_mul]
  have hd₁ : 0 ≤ (A₁ * A₁ᵀ).det :=
    det_frameBasisMatrix_mul_transpose_nonneg M₁ (fun a ↦ (b₁ a : ι₁ → ℤ))
  have hd₂ : 0 ≤ (A₂ * A₂ᵀ).det :=
    det_frameBasisMatrix_mul_transpose_nonneg M₂ (fun c ↦ (b₂ c : ι₂ → ℤ))
  have hsqrt_pow (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : √(x ^ n) = (√x) ^ n := by
    have hsq : x ^ n = ((√x) ^ n) ^ 2 := by
      rw [← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt hx]
    rw [hsq, Real.sqrt_sq (pow_nonneg (Real.sqrt_nonneg x) n)]
  have hcov₁ : √(A₁ * A₁ᵀ).det = frameSubspaceCovolume M₁ U₁ := rfl
  have hcov₂ : √(A₂ * A₂ᵀ).det = frameSubspaceCovolume M₂ U₂ := rfl
  rw [hA, hgram, Matrix.det_kronecker, Fintype.card_fin, Fintype.card_fin,
    Real.sqrt_mul (pow_nonneg hd₁ _), hsqrt_pow _ hd₁ _, hsqrt_pow _ hd₂ _, hcov₁, hcov₂,
    Submodule.finrank_intPoints U₁, Submodule.finrank_intPoints U₂]

end Arakelov.SymmetricTensorSlope

end
