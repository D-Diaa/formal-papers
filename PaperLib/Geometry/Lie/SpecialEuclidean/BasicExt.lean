module

public import PaperLib.Algebra.Lie.Normed
public import Mathlib.Algebra.Lie.Classical
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Geometry.Manifold.Instances.UnitsOfNormedAlgebra
public import Mathlib.LinearAlgebra.CrossProduct
public import TauCeti.Algebra.Lie.Orthogonal.CrossProduct
public import TauCeti.Analysis.Matrix.Normed
public import TauCeti.Geometry.Lie.Adjoint.Units.Basic
public import TauCeti.Geometry.Lie.Exponential.Matrix.SpecialOrthogonal
public import TauCeti.Geometry.Lie.Subgroup.Differential
public import TauCeti.Geometry.Lie.Subgroup.Embedded
public import TauCeti.Geometry.Lie.Subgroup.Units
public import TauCeti.Geometry.Manifold.Algebra.LieGroup
public import TauCeti.Geometry.Manifold.PullbackGroupoid
public import TauCeti.Topology.Algebra.OrthogonalGroup

import TauCeti.Geometry.Lie.Exponential.Classification
import TauCeti.Geometry.Lie.Exponential.Matrix.Compatibility
import TauCeti.Topology.Algebra.UnitaryGroup

/-!
# The Special Euclidean Group $SE(3)$ and Its Lie Algebra $\mathfrak{se}(3)$

This module develops, under standard Lean axioms, the concrete $4 \times 4$ homogeneous matrix Lie
group $SE(3) = SO(3) \ltimes \mathbb{R}^3$ as a closed embedded Lie subgroup of $GL_4(\mathbb{R})$,
together with its six-dimensional semidirect-product Lie algebra
$\mathfrak{se}(3) = \mathfrak{so}(3) \ltimes \mathbb{R}^3 \cong \mathbb{R}^3 \times \mathbb{R}^3$,
canonical Euclidean inner product, Riesz dual identifications, and canonical isomorphism with the
Lie algebra of left-invariant derivations on $SE(3)$.

## Main declarations

- **Cross product and hat map**: `SpecialEuclidean.hat3`, `SpecialEuclidean.hat3_crossProduct`,
  `SpecialEuclidean.hat3LinearEquiv`, `SpecialEuclidean.hat3LieEquiv`.
- **Homogeneous matrix group $SE(3)$**: `SpecialEuclidean.se3Matrix`, `SpecialEuclidean.se3Unit`,
  `SpecialEuclidean.SE3Subgroup`, `SpecialEuclidean.isClosed_se3Subgroup`, `SpecialEuclidean.SE3`,
  `SpecialEuclidean.SE3.toGL`, `SpecialEuclidean.SE3.rot`, `SpecialEuclidean.SE3.trans`,
  `SpecialEuclidean.SE3.mk`, `SpecialEuclidean.SE3.homeomorphProd`,
  `SpecialEuclidean.SE3.instPathConnectedSpace`, `SpecialEuclidean.SE3.instConnectedSpace`,
  `SpecialEuclidean.se3EmbeddedLieSubgroupData`, `SpecialEuclidean.eSE3`,
  `SpecialEuclidean.se3ChartedSpace`, `SpecialEuclidean.se3LieGroup`,
  `SpecialEuclidean.se3Boundaryless`.
- **Lie algebra $\mathfrak{se}(3)$ and Lie-subalgebra identification**:
  `SpecialEuclidean.se3Alg`, `SpecialEuclidean.se3Alg.instLieRing`,
  `SpecialEuclidean.se3Alg.instLieAlgebra`, `SpecialEuclidean.se3Alg.instNormedLieRing`,
  `SpecialEuclidean.se3Alg.instNormedLieAlgebra`, `SpecialEuclidean.se3Alg.toMat`,
  `SpecialEuclidean.se3Alg.toMatLieHom`, `SpecialEuclidean.se3Alg.instInnerProductSpace`,
  `SpecialEuclidean.se3Alg.euclideanLinearEquiv`, `SpecialEuclidean.se3Alg.finrank_eq_six`,
  `SpecialEuclidean.se3Alg.dualEquiv`, `SpecialEuclidean.se3Alg.strongDualEquiv`,
  `SpecialEuclidean.forall_lieExp_mem_se3Subgroup_iff`,
  `SpecialEuclidean.se3SubalgebraLieEquivSe3Alg`, `SpecialEuclidean.se3ToGLSmoothHom`,
  `SpecialEuclidean.lieEquivSe3Alg`.
-/

@[expose] public section

open Matrix Manifold NormedSpace TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SpecialEuclidean

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Hat Map and Cross-Product Lie Algebra -/

section HatMap

namespace HatMap

/-- Scoped `LieRing` structure on `Fin 3 → ℝ` given by the cross product `u ⨯₃ v`. -/
scoped instance instLieRingFin3 : LieRing (Fin 3 → ℝ) := Cross.lieRing

/-- Scoped `LieAlgebra ℝ` structure on `Fin 3 → ℝ` with the cross-product bracket. -/
scoped instance instLieAlgebraFin3 : LieAlgebra ℝ (Fin 3 → ℝ) :=
  { Cross.lieRing (R := ℝ) with
    lie_smul := fun c u v ↦ LinearMap.map_smul (crossProduct u) c v }

end HatMap

open scoped HatMap

/-- The hat map `v ↦ v̂` from `ℝ³` to $3 \times 3$ matrices, sending `v` to
`crossProductMatrix ℝ v` so that `hat3 v *ᵥ w = v ⨯₃ w`. -/
def hat3 (v : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  crossProductMatrix ℝ v

/-- Definitional unfolding of `hat3`. -/
theorem hat3_def (v : Fin 3 → ℝ) : hat3 v = crossProductMatrix ℝ v := rfl

/-- Explicit matrix entries of `hat3 v`. -/
theorem hat3_apply (v : Fin 3 → ℝ) :
    hat3 v = Matrix.of ![![0, -v 2, v 1], ![v 2, 0, -v 0], ![-v 1, v 0, 0]] :=
  crossProductMatrix_apply v

/-- `hat3 v` acts on vectors by the cross product `v ⨯₃ w`. -/
@[simp, grind =]
theorem hat3_mulVec (v w : Fin 3 → ℝ) : hat3 v *ᵥ w = v ⨯₃ w := crossProductMatrix_mulVec v w

/-- `hat3 v` is skew-symmetric. -/
@[simp, grind =]
theorem transpose_hat3 (v : Fin 3 → ℝ) : (hat3 v)ᵀ = -hat3 v := transpose_crossProductMatrix v

/-- `hat3 v` belongs to `LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
theorem hat3_mem_so (v : Fin 3 → ℝ) : hat3 v ∈ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  crossProductMatrix_mem_so v

/-- The hat map intertwines the cross product with the matrix commutator:
`[hat3 u, hat3 v] = hat3 (u ⨯₃ v)`. -/
@[simp]
theorem hat3_crossProduct (u v : Fin 3 → ℝ) :
    hat3 u * hat3 v - hat3 v * hat3 u = hat3 (u ⨯₃ v) := (crossProductMatrix_cross u v).symm

/-- `hat3` as an `ℝ`-linear equivalence onto `LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
def hat3LinearEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ := soThreeEquiv ℝ

@[simp, grind =]
theorem coe_hat3LinearEquiv (v : Fin 3 → ℝ) :
    (hat3LinearEquiv v : Matrix (Fin 3) (Fin 3) ℝ) = hat3 v := coe_soThreeEquiv v

@[simp, grind =]
theorem hat3LinearEquiv_symm_apply (A : LieAlgebra.Orthogonal.so (Fin 3) ℝ) :
    hat3LinearEquiv.symm A =
      ![(A : Matrix (Fin 3) (Fin 3) ℝ) 2 1,
        (A : Matrix (Fin 3) (Fin 3) ℝ) 0 2,
        (A : Matrix (Fin 3) (Fin 3) ℝ) 1 0] := soThreeEquiv_symm_apply A

/-- `hat3` as a Lie-algebra equivalence from `Fin 3 → ℝ` (equipped with `Cross.lieRing`) onto
`LieAlgebra.Orthogonal.so (Fin 3) ℝ`. -/
def hat3LieEquiv : (Fin 3 → ℝ) ≃ₗ⁅ℝ⁆ LieAlgebra.Orthogonal.so (Fin 3) ℝ :=
  { hat3LinearEquiv with
    map_lie' := fun {u v} ↦ by
      change hat3LinearEquiv (u ⨯₃ v) = ⁅hat3LinearEquiv u, hat3LinearEquiv v⁆
      exact (lie_soThreeEquiv u v).symm }

@[simp, grind =]
theorem coe_hat3LieEquiv (v : Fin 3 → ℝ) :
    (hat3LieEquiv v : Matrix (Fin 3) (Fin 3) ℝ) = hat3 v := coe_soThreeEquiv v

@[simp, grind =]
theorem hat3LieEquiv_toLinearEquiv :
    (hat3LieEquiv : (Fin 3 → ℝ) ≃ₗ[ℝ] LieAlgebra.Orthogonal.so (Fin 3) ℝ) = hat3LinearEquiv := rfl

end HatMap

/-! ### 2. Homogeneous Matrix Group $SE(3)$ -/

section HomogeneousMatrices

/-- Embed a rotation matrix `R : Matrix (Fin 3) (Fin 3) ℝ` and translation vector `p : Fin 3 → ℝ`
as the $4 \times 4$ homogeneous transformation matrix `[[R, p], [0, 1]]`. -/
def se3Matrix (R : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun (i j : Fin 4) ↦
    if hi : (i : ℕ) < 3 then
      if hj : (j : ℕ) < 3 then R ⟨i, hi⟩ ⟨j, hj⟩ else p ⟨i, hi⟩
    else
      if (j : ℕ) < 3 then (0 : ℝ) else 1

/-- Definitional unfolding of `se3Matrix`. -/
theorem se3Matrix_def (R : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    se3Matrix R p = Matrix.of fun (i j : Fin 4) ↦
      if hi : (i : ℕ) < 3 then
        if hj : (j : ℕ) < 3 then R ⟨i, hi⟩ ⟨j, hj⟩ else p ⟨i, hi⟩
      else
        if (j : ℕ) < 3 then (0 : ℝ) else 1 := rfl

@[simp, grind =]
theorem se3Matrix_castSucc_castSucc (R : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ)
    (i j : Fin 3) : se3Matrix R p i.castSucc j.castSucc = R i j := by
  simp [se3Matrix, i.isLt, j.isLt]

@[simp, grind =]
theorem se3Matrix_castSucc_three (R : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) (i : Fin 3) :
    se3Matrix R p i.castSucc 3 = p i := by simp [se3Matrix, i.isLt]

@[simp, grind =]
theorem se3Matrix_three_castSucc (R : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) (j : Fin 3) :
    se3Matrix R p 3 j.castSucc = 0 := by simp [se3Matrix, j.isLt]

@[simp, grind =]
theorem se3Matrix_three_three (R : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    se3Matrix R p 3 3 = 1 := by simp [se3Matrix]

@[simp]
theorem se3Matrix_submatrix (R : Matrix (Fin 3) (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    (se3Matrix R p).submatrix Fin.castSucc Fin.castSucc = R := by
  ext i j; exact se3Matrix_castSucc_castSucc R p i j

/-- The homogeneous matrix map `(R, p) ↦ se3Matrix R p` is injective. -/
theorem se3Matrix_injective :
    Function.Injective (fun x : Matrix (Fin 3) (Fin 3) ℝ × (Fin 3 → ℝ) ↦ se3Matrix x.1 x.2) := by
  rintro ⟨R₁, p₁⟩ ⟨R₂, p₂⟩ h
  ext i j
  · simpa only [se3Matrix_castSucc_castSucc] using congrFun (congrFun h i.castSucc) j.castSucc
  · simpa only [se3Matrix_castSucc_three] using congrFun (congrFun h i.castSucc) 3

@[simp]
theorem se3Matrix_one_zero : se3Matrix (1 : Matrix (Fin 3) (Fin 3) ℝ) 0 = 1 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp
  · simp [Fin.ext_iff, (j'.isLt).ne']
  · simp [Fin.ext_iff, (i'.isLt).ne]
  · simp [Matrix.one_apply, Fin.castSucc_inj]

/-- Block multiplication law for $4 \times 4$ homogeneous matrices `se3Matrix`. -/
theorem se3Matrix_mul (R₁ R₂ : Matrix (Fin 3) (Fin 3) ℝ) (p₁ p₂ : Fin 3 → ℝ) :
    se3Matrix R₁ p₁ * se3Matrix R₂ p₂ = se3Matrix (R₁ * R₂) (R₁ *ᵥ p₂ + p₁) := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc, Matrix.mulVec, dotProduct]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

/-- Unit embedding of `(R, p) ∈ SO(3) × ℝ³` into `GL (Fin 4) ℝ`. -/
def se3Unit (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    Matrix.GeneralLinearGroup (Fin 4) ℝ where
  val := se3Matrix R.1 p
  inv := se3Matrix R.1ᵀ (-(R.1ᵀ *ᵥ p))
  val_inv := by
    have hRRT : R.1 * R.1ᵀ = 1 := R.2.1.2
    rw [se3Matrix_mul, hRRT, Matrix.mulVec_neg, Matrix.mulVec_mulVec, hRRT, Matrix.one_mulVec,
      neg_add_cancel, se3Matrix_one_zero]
  inv_val := by
    have hRTR : R.1ᵀ * R.1 = 1 := R.2.1.1
    rw [se3Matrix_mul, hRTR, add_neg_cancel, se3Matrix_one_zero]

@[simp, grind =]
theorem coe_se3Unit (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    ((se3Unit R p : Matrix.GeneralLinearGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) =
      se3Matrix R.1 p := rfl

@[simp]
theorem se3Unit_one_zero : se3Unit 1 0 = 1 := by ext i j; simp [coe_se3Unit]

/-- Semidirect-product multiplication law for `se3Unit`. -/
theorem se3Unit_mul (R₁ R₂ : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p₁ p₂ : Fin 3 → ℝ) :
    se3Unit R₁ p₁ * se3Unit R₂ p₂ = se3Unit (R₁ * R₂) (R₁.1 *ᵥ p₂ + p₁) := by
  ext i j; simp [coe_se3Unit, se3Matrix_mul]

/-- Inversion formula for `se3Unit`. -/
theorem se3Unit_inv (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    (se3Unit R p)⁻¹ = se3Unit R⁻¹ (-(R.1ᵀ *ᵥ p)) := by ext i j; rfl

/-- The special Euclidean subgroup `SE3Subgroup` inside `GL (Fin 4) ℝ`, consisting of homogeneous
matrices `[[R, p], [0, 1]]` with `R ∈ SO(3)` and `p ∈ ℝ³`. -/
def SE3Subgroup : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℝ) where
  carrier := {g | ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : Fin 3 → ℝ), g = se3Unit R p}
  mul_mem' := by
    rintro _ _ ⟨R₁, p₁, rfl⟩ ⟨R₂, p₂, rfl⟩
    exact ⟨R₁ * R₂, R₁.1 *ᵥ p₂ + p₁, se3Unit_mul R₁ R₂ p₁ p₂⟩
  one_mem' := ⟨1, 0, se3Unit_one_zero.symm⟩
  inv_mem' := by rintro _ ⟨R, p, rfl⟩; exact ⟨R⁻¹, -(R.1ᵀ *ᵥ p), se3Unit_inv R p⟩

/-- Existential characterization of membership in `SE3Subgroup`. -/
theorem mem_se3Subgroup_iff_exists (g : Matrix.GeneralLinearGroup (Fin 4) ℝ) :
    g ∈ SE3Subgroup ↔
      ∃ (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : Fin 3 → ℝ), g = se3Unit R p :=
  Iff.rfl

/-- Block characterization of membership in `SE3Subgroup`. -/
theorem mem_se3Subgroup_iff_block (g : Matrix.GeneralLinearGroup (Fin 4) ℝ) :
    g ∈ SE3Subgroup ↔
      (g : Matrix (Fin 4) (Fin 4) ℝ).submatrix Fin.castSucc Fin.castSucc ∈
        Matrix.specialOrthogonalGroup (Fin 3) ℝ ∧
      (∀ j : Fin 3, (g : Matrix (Fin 4) (Fin 4) ℝ) 3 j.castSucc = 0) ∧
      (g : Matrix (Fin 4) (Fin 4) ℝ) 3 3 = 1 := by
  constructor
  · rintro ⟨R, p, rfl⟩
    exact ⟨by simp [R.2], fun j ↦ by simp, by simp⟩
  · rintro ⟨hR, hbot, hlast⟩
    refine ⟨⟨_, hR⟩, fun i ↦ (g : Matrix (Fin 4) (Fin 4) ℝ) i.castSucc 3, ?_⟩
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [hlast]
    · simp [hbot j']
    · simp
    · simp

/-- `SE3Subgroup` is closed in `GL (Fin 4) ℝ` for the entrywise matrix topology. -/
theorem isClosed_se3Subgroup :
    IsClosed (SE3Subgroup : Set (Matrix.GeneralLinearGroup (Fin 4) ℝ)) := by
  have heq : (SE3Subgroup : Set (Matrix.GeneralLinearGroup (Fin 4) ℝ)) =
      ((fun g : Matrix.GeneralLinearGroup (Fin 4) ℝ ↦
        (g : Matrix (Fin 4) (Fin 4) ℝ).submatrix Fin.castSucc Fin.castSucc) ⁻¹'
          (Matrix.specialOrthogonalGroup (Fin 3) ℝ : Set (Matrix (Fin 3) (Fin 3) ℝ))) ∩
      (⋂ j : Fin 3, (fun g : Matrix.GeneralLinearGroup (Fin 4) ℝ ↦
        (g : Matrix (Fin 4) (Fin 4) ℝ) 3 j.castSucc) ⁻¹' {0}) ∩
      ((fun g : Matrix.GeneralLinearGroup (Fin 4) ℝ ↦
        (g : Matrix (Fin 4) (Fin 4) ℝ) 3 3) ⁻¹' {1}) := by
    ext g; simp [SetLike.mem_coe, mem_se3Subgroup_iff_block, and_assoc]
  rw [heq]
  have hsub : Continuous (fun g : Matrix.GeneralLinearGroup (Fin 4) ℝ ↦
      (g : Matrix (Fin 4) (Fin 4) ℝ).submatrix Fin.castSucc Fin.castSucc) :=
    continuous_matrix fun i j ↦ Units.continuous_val.matrix_elem i.castSucc j.castSucc
  refine ((TauCeti.Matrix.isClosed_specialOrthogonalGroup (n := Fin 3) (R := ℝ)).preimage
    hsub).inter (isClosed_iInter fun j : Fin 3 ↦ isClosed_singleton.preimage
      (Units.continuous_val.matrix_elem 3 j.castSucc)) |>.inter
    (isClosed_singleton.preimage (Units.continuous_val.matrix_elem 3 3))

end HomogeneousMatrices

/-! ### 3. The Smooth Lie Group `SE3` -/

section SE3Group

/-- The three-dimensional special Euclidean group $SE(3) = SO(3) \ltimes \mathbb{R}^3$, realized as
a wrapper around the closed subgroup `SE3Subgroup` of `GL (Fin 4) ℝ` so that its topology and smooth
structure are insulated from ambient matrix operator-norm topologies. -/
structure SE3 : Type where
  ofSubgroup ::
  /-- Underlying element of the closed subgroup `SE3Subgroup` inside `GL (Fin 4) ℝ`. -/
  toSubgroup : SE3Subgroup

namespace SE3

/-- `SE3.toSubgroup` is injective. -/
theorem toSubgroup_injective : Function.Injective toSubgroup := by
  rintro ⟨_⟩ ⟨_⟩ rfl; rfl

/-- Underlying invertible $4 \times 4$ matrix in `GL (Fin 4) ℝ` of `g : SE3`. -/
def toGL (g : SE3) : Matrix.GeneralLinearGroup (Fin 4) ℝ := g.toSubgroup.1

/-- `SE3.toGL` is injective. -/
theorem toGL_injective : Function.Injective toGL :=
  Subtype.val_injective.comp toSubgroup_injective

instance instOne : One SE3 where one := ⟨1⟩

instance instMul : Mul SE3 where mul g h := ⟨g.toSubgroup * h.toSubgroup⟩

instance instInv : Inv SE3 where inv g := ⟨g.toSubgroup⁻¹⟩

instance instDiv : Div SE3 where div g h := ⟨g.toSubgroup / h.toSubgroup⟩

instance instPowNat : Pow SE3 ℕ where pow g n := ⟨g.toSubgroup ^ n⟩

instance instPowInt : Pow SE3 ℤ where pow g n := ⟨g.toSubgroup ^ n⟩

/-- Group structure on `SE3`, inherited from `SE3Subgroup`. -/
instance instGroup : Group SE3 :=
  toSubgroup_injective.group toSubgroup rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp, grind =] theorem toSubgroup_one : (1 : SE3).toSubgroup = 1 := rfl

@[simp, grind =] theorem toSubgroup_mul (g h : SE3) :
    (g * h).toSubgroup = g.toSubgroup * h.toSubgroup := rfl

@[simp, grind =] theorem toSubgroup_inv (g : SE3) : g⁻¹.toSubgroup = g.toSubgroup⁻¹ := rfl

@[simp, grind =] theorem toSubgroup_div (g h : SE3) :
    (g / h).toSubgroup = g.toSubgroup / h.toSubgroup := rfl

@[simp, grind =] theorem toGL_one : (1 : SE3).toGL = 1 := rfl

@[simp, grind =] theorem toGL_mul (g h : SE3) : (g * h).toGL = g.toGL * h.toGL := rfl

@[simp, grind =] theorem toGL_inv (g : SE3) : g⁻¹.toGL = g.toGL⁻¹ := rfl

/-- Canonical monoid isomorphism `SE3 ≃* SE3Subgroup`. -/
def toSubgroupMulEquiv : SE3 ≃* SE3Subgroup where
  toFun := toSubgroup
  invFun := ofSubgroup
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Subspace topology on `SE3`, induced from `SE3Subgroup` under the entrywise matrix topology
`Pi.topologicalSpace`. -/
instance instTopologicalSpace : TopologicalSpace SE3 :=
  TopologicalSpace.induced toSubgroup inferInstance

/-- `SE3.toSubgroup` is a topological inducing map. -/
theorem isInducing_toSubgroup : Topology.IsInducing toSubgroup := ⟨rfl⟩

/-- `SE3.toSubgroup` is a topological embedding. -/
theorem isEmbedding_toSubgroup : Topology.IsEmbedding toSubgroup :=
  ⟨isInducing_toSubgroup, toSubgroup_injective⟩

/-- `SE3` is Hausdorff. -/
instance instT2Space : T2Space SE3 := isEmbedding_toSubgroup.t2Space

/-- `SE3` is a topological group. -/
instance instIsTopologicalGroup : IsTopologicalGroup SE3 :=
  isInducing_toSubgroup.isTopologicalGroup toSubgroupMulEquiv.toMonoidHom

/-- The $3 \times 3$ rotation component `R ∈ SO(3)` of an element `g ∈ SE(3)`. -/
def rot (g : SE3) : Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  ⟨(g.toGL : Matrix (Fin 4) (Fin 4) ℝ).submatrix Fin.castSucc Fin.castSucc,
    ((mem_se3Subgroup_iff_block g.toGL).mp g.toSubgroup.2).1⟩

/-- The translation vector `p ∈ ℝ³` of an element `g ∈ SE(3)`. -/
def trans (g : SE3) : Fin 3 → ℝ := fun i ↦ (g.toGL : Matrix (Fin 4) (Fin 4) ℝ) i.castSucc 3

/-- Construct an element of `SE3` from a rotation `R ∈ SO(3)` and a translation `p ∈ ℝ³`. -/
def mk (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : Fin 3 → ℝ) : SE3 :=
  ⟨⟨se3Unit R p, R, p, rfl⟩⟩

@[simp, grind =]
theorem toGL_mk (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    (mk R p).toGL = se3Unit R p := rfl

@[simp, grind =]
theorem coe_toGL_mk (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    ((mk R p).toGL : Matrix (Fin 4) (Fin 4) ℝ) = se3Matrix R.1 p := rfl

@[simp, grind =]
theorem rot_mk (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    (mk R p).rot = R := by ext i j; simp [rot]

@[simp, grind =]
theorem trans_mk (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ) (p : Fin 3 → ℝ) :
    (mk R p).trans = p := by ext i; simp [trans]

@[simp]
theorem mk_rot_trans (g : SE3) : mk g.rot g.trans = g := by
  apply toSubgroup_injective; apply Subtype.ext; ext i j
  change ((mk g.rot g.trans).toGL : Matrix (Fin 4) (Fin 4) ℝ) i j =
    (g.toGL : Matrix (Fin 4) (Fin 4) ℝ) i j
  rw [coe_toGL_mk]
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [((mem_se3Subgroup_iff_block g.toGL).mp g.toSubgroup.2).2.2]
  · simp [((mem_se3Subgroup_iff_block g.toGL).mp g.toSubgroup.2).2.1 j']
  · simp [trans]
  · simp [rot]

/-- Extensionality for `SE3`: two elements are equal iff their rotation and translation parts
agree. -/
@[ext]
theorem ext {g h : SE3} (hrot : g.rot = h.rot) (htrans : g.trans = h.trans) : g = h := by
  rw [← mk_rot_trans g, ← mk_rot_trans h, hrot, htrans]

@[simp, grind =]
theorem one_rot : (1 : SE3).rot = 1 := by
  ext i j; simp [rot, toGL, Matrix.one_apply, Fin.castSucc_inj]

@[simp, grind =]
theorem one_trans : (1 : SE3).trans = 0 := by
  ext i; simp [trans, toGL, Fin.ext_iff, (i.isLt).ne]

@[simp, grind =]
theorem mul_rot (g h : SE3) : (g * h).rot = g.rot * h.rot := by
  have hg := mk_rot_trans g; have hh := mk_rot_trans h
  conv_lhs => rw [← hg, ← hh]
  have hmul : mk g.rot g.trans * mk h.rot h.trans =
      mk (g.rot * h.rot) (g.rot.1 *ᵥ h.trans + g.trans) :=
    toSubgroup_injective (Subtype.ext (se3Unit_mul g.rot h.rot g.trans h.trans))
  rw [hmul, rot_mk]

@[simp, grind =]
theorem mul_trans (g h : SE3) : (g * h).trans = g.rot.1 *ᵥ h.trans + g.trans := by
  have hg := mk_rot_trans g; have hh := mk_rot_trans h
  conv_lhs => rw [← hg, ← hh]
  have hmul : mk g.rot g.trans * mk h.rot h.trans =
      mk (g.rot * h.rot) (g.rot.1 *ᵥ h.trans + g.trans) :=
    toSubgroup_injective (Subtype.ext (se3Unit_mul g.rot h.rot g.trans h.trans))
  rw [hmul, trans_mk]

@[simp, grind =]
theorem inv_rot (g : SE3) : g⁻¹.rot = g.rot⁻¹ := by
  conv_lhs => rw [← mk_rot_trans g]
  have hinv : (mk g.rot g.trans)⁻¹ = mk g.rot⁻¹ (-(g.rot.1ᵀ *ᵥ g.trans)) :=
    toSubgroup_injective (Subtype.ext (se3Unit_inv g.rot g.trans))
  rw [hinv, rot_mk]

@[simp, grind =]
theorem inv_trans (g : SE3) : g⁻¹.trans = -(g.rot.1ᵀ *ᵥ g.trans) := by
  conv_lhs => rw [← mk_rot_trans g]
  have hinv : (mk g.rot g.trans)⁻¹ = mk g.rot⁻¹ (-(g.rot.1ᵀ *ᵥ g.trans)) :=
    toSubgroup_injective (Subtype.ext (se3Unit_inv g.rot g.trans))
  rw [hinv, trans_mk]

/-- Global homeomorphism `SE3 ≃ₜ SO(3) × ℝ³`. -/
def homeomorphProd : SE3 ≃ₜ Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ) where
  toFun g := (g.rot, g.trans)
  invFun p := mk p.1 p.2
  left_inv g := mk_rot_trans g
  right_inv p := Prod.ext (rot_mk p.1 p.2) (trans_mk p.1 p.2)
  continuous_toFun := by
    have hsub : Continuous (fun g : SE3 ↦ g.toSubgroup) := isInducing_toSubgroup.continuous
    refine Continuous.prodMk ?_ ?_
    · refine Continuous.subtype_mk (continuous_matrix fun i j ↦ ?_) _
      exact (Units.continuous_val.comp (continuous_subtype_val.comp hsub)).matrix_elem
        i.castSucc j.castSucc
    · refine continuous_pi fun i ↦ ?_
      exact (Units.continuous_val.comp (continuous_subtype_val.comp hsub)).matrix_elem
        i.castSucc 3
  continuous_invFun := by
    rw [isInducing_toSubgroup.continuous_iff]
    refine Continuous.subtype_mk ?_ _
    rw [Units.continuous_iff]
    refine ⟨continuous_matrix fun i j ↦ ?_, continuous_matrix fun i j ↦ ?_⟩
    · refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa using (continuous_const : Continuous fun _ : _ × _ ↦ (1 : ℝ))
      · simpa using (continuous_const : Continuous fun _ : _ × _ ↦ (0 : ℝ))
      · have hcont : Continuous (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ) ↦
            p.2 i') := (_root_.continuous_apply i').comp continuous_snd
        simpa [se3Matrix_castSucc_three] using hcont
      · simpa using (continuous_subtype_val.comp continuous_fst).matrix_elem i' j'
    · have hinv (p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
          (((se3Unit p.1 p.2)⁻¹ : Matrix.GeneralLinearGroup (Fin 4) ℝ) :
            Matrix (Fin 4) (Fin 4) ℝ) i j =
            se3Matrix p.1.1ᵀ (-(p.1.1ᵀ *ᵥ p.2)) i j := rfl
      simp only [hinv]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa using (continuous_const : Continuous fun _ : _ × _ ↦ (1 : ℝ))
      · simpa using (continuous_const : Continuous fun _ : _ × _ ↦ (0 : ℝ))
      · have hcont : Continuous (fun p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ) ↦
            -(p.1.1ᵀ *ᵥ p.2) i') :=
          ((_root_.continuous_apply i').comp
            ((Continuous.matrix_transpose
              (continuous_subtype_val.comp continuous_fst)).matrix_mulVec
              continuous_snd)).neg
        simpa [se3Matrix_castSucc_three] using hcont
      · simpa using (Continuous.matrix_transpose
          (continuous_subtype_val.comp continuous_fst)).matrix_elem i' j'

@[simp, grind =]
theorem homeomorphProd_apply (g : SE3) : homeomorphProd g = (g.rot, g.trans) := rfl

@[simp, grind =]
theorem homeomorphProd_symm_apply (p : Matrix.specialOrthogonalGroup (Fin 3) ℝ × (Fin 3 → ℝ)) :
    homeomorphProd.symm p = mk p.1 p.2 := rfl

/-- `SE3` is path-connected, being homeomorphic to `SO(3) × ℝ³`. -/
instance instPathConnectedSpace : PathConnectedSpace SE3 :=
  homeomorphProd.symm.surjective.pathConnectedSpace homeomorphProd.symm.continuous

/-- `SE3` is connected, being path-connected. -/
instance instConnectedSpace : ConnectedSpace SE3 :=
  PathConnectedSpace.connectedSpace

end SE3

end SE3Group

/-! ### 4. Closed-Subgroup Lie Structure on `SE3` -/

section SE3LieGroup

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

/-- The model vector space of `SE3`: the Lie subalgebra `lieSubalgebraOfSubgroup SE3Subgroup`
inside the Lie algebra of `GL (Fin 4) ℝ`. -/
def se3LieModel : Type :=
  (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)) SE3Subgroup).toSubmodule

/-- Normed additive commutative group structure on `se3LieModel`. -/
instance instNormedAddCommGroupSe3LieModel : NormedAddCommGroup se3LieModel :=
  inferInstanceAs (NormedAddCommGroup
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)) SE3Subgroup).toSubmodule)

/-- Real normed space structure on `se3LieModel`. -/
instance instNormedSpaceSe3LieModel : NormedSpace ℝ se3LieModel :=
  inferInstanceAs (NormedSpace ℝ
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)) SE3Subgroup).toSubmodule)

/-- `se3LieModel` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensionalSe3LieModel : FiniteDimensional ℝ se3LieModel :=
  inferInstanceAs (FiniteDimensional ℝ
    (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)) SE3Subgroup).toSubmodule)

/-- `se3LieModel` is a complete normed space. -/
instance instCompleteSpaceSe3LieModel : CompleteSpace se3LieModel :=
  FiniteDimensional.completeSpace ℝ se3LieModel

/-- Embedded-Lie-subgroup data for `SE3Subgroup` inside `GL (Fin 4) ℝ`, supplied by Cartan's
closed-subgroup theorem. -/
def se3EmbeddedLieSubgroupData :
    EmbeddedLieSubgroupData 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) SE3Subgroup se3LieModel :=
  EmbeddedLieSubgroupData.ofIsClosed (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ))
    ((Matrix.linftyOpTopologicalSpace_eq (Fin 4) (Fin 4) ℝ).symm ▸ isClosed_se3Subgroup)

/-- Local charted space instance for `SE3Subgroup`. -/
local instance closedSE3ChartedSpace : ChartedSpace se3LieModel SE3Subgroup :=
  se3EmbeddedLieSubgroupData.chartedSpace

/-- Local Lie group instance for `SE3Subgroup`. -/
local instance closedSE3LieGroup : LieGroup 𝓘(ℝ, se3LieModel) ∞ SE3Subgroup :=
  se3EmbeddedLieSubgroupData.lieGroup

/-- Continuous multiplicative equivalence between `SE3` and `SE3Subgroup` equipped with the `L∞`
operator-norm subspace topology. -/
def eSE3 : SE3 ≃ₜ* SE3Subgroup where
  toMulEquiv := SE3.toSubgroupMulEquiv
  continuous_toFun :=
    (Matrix.linftyOpTopologicalSpace_eq (Fin 4) (Fin 4) ℝ) ▸ continuous_induced_dom
  continuous_invFun := by
    rw [SE3.isInducing_toSubgroup.continuous_iff]
    exact continuous_id

/-- Smooth manifold charts on `SE3` induced by pulling back the closed-subgroup charts along
`eSE3`. -/
@[instance_reducible]
instance se3ChartedSpace : ChartedSpace se3LieModel SE3 :=
  eSE3.toHomeomorph.pullbackChartedSpace (cM := closedSE3ChartedSpace)

/-- Real Lie group structure on `SE3` induced by pulling back the closed-subgroup Lie-group
structure along `eSE3`. -/
instance se3LieGroup : LieGroup 𝓘(ℝ, se3LieModel) ∞ SE3 :=
  eSE3.lieGroup_pullbackChartedSpace (cB := closedSE3ChartedSpace)
    (lieB := closedSE3LieGroup) (I := 𝓘(ℝ, se3LieModel)) (n := ∞)

/-- `SE3` is a boundaryless smooth manifold. -/
instance se3Boundaryless : BoundarylessManifold 𝓘(ℝ, se3LieModel) SE3 :=
  ContMDiffMul.boundarylessManifold

end SE3LieGroup

/-! ### 5. The Lie Algebra $\mathfrak{se}(3)$ and Matrix Coordinates -/

section SE3Algebra

/-- The Lie algebra $\mathfrak{se}(3) = \mathfrak{so}(3) \ltimes \mathbb{R}^3$ of $SE(3)$,
represented by pairs `(rot, trans) : (Fin 3 → ℝ) × (Fin 3 → ℝ)` with Lie bracket
`⁅(w₁, v₁), (w₂, v₂)⁆ = (w₁ ⨯₃ w₂, w₁ ⨯₃ v₂ - w₂ ⨯₃ v₁)`. -/
@[ext]
structure se3Alg : Type where
  /-- Angular velocity component `w ∈ ℝ³` (corresponding to `hat3 w ∈ so(3)`). -/
  rot : Fin 3 → ℝ
  /-- Linear velocity component `v ∈ ℝ³`. -/
  trans : Fin 3 → ℝ

namespace se3Alg

/-- Zero element of `se3Alg`. -/
instance instZero : Zero se3Alg where zero := ⟨0, 0⟩

/-- Componentwise addition on `se3Alg`. -/
instance instAdd : Add se3Alg where add ξ η := ⟨ξ.rot + η.rot, ξ.trans + η.trans⟩

/-- Componentwise negation on `se3Alg`. -/
instance instNeg : Neg se3Alg where neg ξ := ⟨-ξ.rot, -ξ.trans⟩

/-- Componentwise subtraction on `se3Alg`. -/
instance instSub : Sub se3Alg where sub ξ η := ⟨ξ.rot - η.rot, ξ.trans - η.trans⟩

/-- Componentwise real scalar multiplication on `se3Alg`. -/
instance instSMul : SMul ℝ se3Alg where smul c ξ := ⟨c • ξ.rot, c • ξ.trans⟩

@[simp, grind =] theorem zero_rot : (0 : se3Alg).rot = 0 := rfl

@[simp, grind =] theorem zero_trans : (0 : se3Alg).trans = 0 := rfl

@[simp, grind =] theorem add_rot (ξ η : se3Alg) : (ξ + η).rot = ξ.rot + η.rot := rfl

@[simp, grind =] theorem add_trans (ξ η : se3Alg) : (ξ + η).trans = ξ.trans + η.trans := rfl

@[simp, grind =] theorem neg_rot (ξ : se3Alg) : (-ξ).rot = -ξ.rot := rfl

@[simp, grind =] theorem neg_trans (ξ : se3Alg) : (-ξ).trans = -ξ.trans := rfl

@[simp, grind =] theorem sub_rot (ξ η : se3Alg) : (ξ - η).rot = ξ.rot - η.rot := rfl

@[simp, grind =] theorem sub_trans (ξ η : se3Alg) : (ξ - η).trans = ξ.trans - η.trans := rfl

@[simp, grind =] theorem smul_rot (c : ℝ) (ξ : se3Alg) : (c • ξ).rot = c • ξ.rot := rfl

@[simp, grind =] theorem smul_trans (c : ℝ) (ξ : se3Alg) : (c • ξ).trans = c • ξ.trans := rfl

/-- Additive commutative group structure on `se3Alg`. -/
instance instAddCommGroup : AddCommGroup se3Alg where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]

/-- Real vector space structure on `se3Alg`. -/
instance instModule : Module ℝ se3Alg where
  one_smul a := by ext <;> simp
  mul_smul c d a := by ext <;> simp [mul_assoc]
  smul_zero c := by ext <;> simp
  smul_add c a b := by ext <;> simp [mul_add]
  add_smul c d a := by ext <;> simp [add_mul]
  zero_smul a := by ext <;> simp

/-- Semidirect-product Lie bracket on `se3Alg`. -/
instance instBracket : Bracket se3Alg se3Alg where
  bracket ξ η := ⟨ξ.rot ⨯₃ η.rot, ξ.rot ⨯₃ η.trans - η.rot ⨯₃ ξ.trans⟩

@[simp, grind =] theorem bracket_rot (ξ η : se3Alg) : ⁅ξ, η⁆.rot = ξ.rot ⨯₃ η.rot := rfl

@[simp, grind =]
theorem bracket_trans (ξ η : se3Alg) : ⁅ξ, η⁆.trans = ξ.rot ⨯₃ η.trans - η.rot ⨯₃ ξ.trans := rfl

/-- Lie ring structure on `se3Alg`. -/
instance instLieRing : LieRing se3Alg where
  add_lie ξ₁ ξ₂ η := by ext i <;> fin_cases i <;> simp [cross_apply] <;> ring
  lie_add ξ η₁ η₂ := by ext i <;> fin_cases i <;> simp [cross_apply] <;> ring
  lie_self ξ := by ext <;> simp
  leibniz_lie ξ η ζ := by ext i <;> fin_cases i <;> simp [cross_apply] <;> ring

/-- Real Lie algebra structure on `se3Alg`. -/
instance instLieAlgebra : LieAlgebra ℝ se3Alg where
  lie_smul c ξ η := by ext i <;> fin_cases i <;> simp [cross_apply] <;> ring

/-- Embed an element `ξ ∈ se3Alg` as the $4 \times 4$ matrix `[[hat3 ξ.rot, ξ.trans], [0, 0]]`. -/
def toMat (ξ : se3Alg) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun (i j : Fin 4) ↦
    if hi : (i : ℕ) < 3 then
      if hj : (j : ℕ) < 3 then hat3 ξ.rot ⟨i, hi⟩ ⟨j, hj⟩ else ξ.trans ⟨i, hi⟩
    else 0

/-- Definitional unfolding of `se3Alg.toMat`. -/
theorem toMat_def (ξ : se3Alg) :
    ξ.toMat = Matrix.of fun (i j : Fin 4) ↦
      if hi : (i : ℕ) < 3 then
        if hj : (j : ℕ) < 3 then hat3 ξ.rot ⟨i, hi⟩ ⟨j, hj⟩ else ξ.trans ⟨i, hi⟩
      else 0 := rfl

@[simp, grind =]
theorem toMat_castSucc_castSucc (ξ : se3Alg) (i j : Fin 3) :
    ξ.toMat i.castSucc j.castSucc = hat3 ξ.rot i j := by simp [toMat, i.isLt, j.isLt]

@[simp, grind =]
theorem toMat_castSucc_three (ξ : se3Alg) (i : Fin 3) :
    ξ.toMat i.castSucc 3 = ξ.trans i := by simp [toMat, i.isLt]

@[simp, grind =] theorem toMat_three (ξ : se3Alg) (j : Fin 4) : ξ.toMat 3 j = 0 := by simp [toMat]

@[simp]
theorem toMat_submatrix (ξ : se3Alg) :
    ξ.toMat.submatrix Fin.castSucc Fin.castSucc = hat3 ξ.rot := by
  ext i j; exact toMat_castSucc_castSucc ξ i j

/-- The $4 \times 4$ matrix embedding `se3Alg.toMat` is injective. -/
theorem toMat_injective : Function.Injective toMat := by
  intro ξ η h
  ext i
  · have hsub : ξ.toMat.submatrix Fin.castSucc Fin.castSucc =
        η.toMat.submatrix Fin.castSucc Fin.castSucc := by rw [h]
    simp only [toMat_submatrix] at hsub
    have hhat : hat3LinearEquiv ξ.rot = hat3LinearEquiv η.rot :=
      Subtype.ext (by simpa [coe_hat3LinearEquiv] using hsub)
    exact congrFun (hat3LinearEquiv.injective hhat) i
  · simpa only [toMat_castSucc_three] using congrFun (congrFun h i.castSucc) 3

/-- Block multiplication formula for embedded matrices `ξ.toMat * η.toMat`. -/
theorem toMat_mul (ξ η : se3Alg) :
    ξ.toMat * η.toMat =
      Matrix.of fun (i j : Fin 4) ↦
        if hi : (i : ℕ) < 3 then
          if hj : (j : ℕ) < 3 then (hat3 ξ.rot * hat3 η.rot) ⟨i, hi⟩ ⟨j, hj⟩
          else (ξ.rot ⨯₃ η.trans) ⟨i, hi⟩
        else 0 := by
  ext i j
  refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]
  · rw [Matrix.mul_apply, Fin.sum_univ_castSucc]
    simp only [Matrix.of_apply, Fin.val_castSucc, i'.isLt, dite_true, Fin.val_last,
      lt_self_iff_false, dite_false]
    have hsum : (∑ x : Fin 3, ξ.toMat i'.castSucc x.castSucc * η.toMat x.castSucc (Fin.last 3)) +
        ξ.toMat i'.castSucc (Fin.last 3) * η.toMat (Fin.last 3) (Fin.last 3) =
        ∑ k : Fin 3, hat3 ξ.rot i' k * η.trans k := by
      have hlast : η.toMat (Fin.last 3) (Fin.last 3) = 0 := η.toMat_three 3
      rw [hlast, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [toMat_castSucc_castSucc, show (Fin.last 3 : Fin 4) = 3 from rfl, toMat_castSucc_three]
    rw [hsum, ← hat3_mulVec]; rfl
  · simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

/-- `se3Alg.toMat` as a Lie-algebra homomorphism `se3Alg →ₗ⁅ℝ⁆ Matrix (Fin 4) (Fin 4) ℝ`. -/
def toMatLieHom : se3Alg →ₗ⁅ℝ⁆ Matrix (Fin 4) (Fin 4) ℝ where
  toFun := toMat
  map_add' ξ η := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      simp [hat3, map_add]
  map_smul' c ξ := by
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      simp [hat3, map_smul]
  map_lie' {ξ η} := by
    rw [Ring.lie_def]
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;>
      simp [toMat_mul, ← hat3_crossProduct]

@[simp, grind =]
theorem coe_toMatLieHom (ξ : se3Alg) : (toMatLieHom ξ : Matrix (Fin 4) (Fin 4) ℝ) = ξ.toMat := rfl

/-- Canonical Euclidean inner product core on `se3Alg`:
`⟪ξ, η⟫ = ξ.rot ⬝ᵥ η.rot + ξ.trans ⬝ᵥ η.trans`. -/
@[instance_reducible]
def innerCore : InnerProductSpace.Core ℝ se3Alg where
  inner ξ η := ξ.rot ⬝ᵥ η.rot + ξ.trans ⬝ᵥ η.trans
  conj_inner_symm ξ η := by simp [dotProduct_comm]
  re_inner_nonneg ξ := add_nonneg
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ.rot i))
    (Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ.trans i))
  add_left ξ η ζ := by simp [add_dotProduct]; ring
  smul_left ξ η c := by simp [smul_dotProduct]; ring
  definite ξ h := by
    have h1 : 0 ≤ ξ.rot ⬝ᵥ ξ.rot := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ.rot i)
    have h2 : 0 ≤ ξ.trans ⬝ᵥ ξ.trans := Finset.sum_nonneg fun i _ ↦ mul_self_nonneg (ξ.trans i)
    have hrot : ξ.rot ⬝ᵥ ξ.rot = 0 := by linarith
    have htrans : ξ.trans ⬝ᵥ ξ.trans = 0 := by linarith
    ext i
    · exact congrFun (dotProduct_self_eq_zero.mp hrot) i
    · exact congrFun (dotProduct_self_eq_zero.mp htrans) i

attribute [local instance] InnerProductSpace.Core.toNorm

/-- Euclidean normed additive group structure on `se3Alg`. -/
instance instNormedAddCommGroup : NormedAddCommGroup se3Alg :=
  innerCore.toNormedAddCommGroup

/-- Canonical real inner product space structure on `se3Alg`. -/
instance instInnerProductSpace : InnerProductSpace ℝ se3Alg :=
  let instCore := InnerProductSpace.ofCore
    { toInner := innerCore.toInner
      conj_inner_symm := innerCore.conj_inner_symm
      re_inner_nonneg := innerCore.re_inner_nonneg
      add_left := innerCore.add_left
      smul_left := innerCore.smul_left }
  { toNormedSpace :=
      { toModule := instModule
        norm_smul_le := fun r x ↦ instCore.norm_smul_le r x }
    toInner := innerCore.toInner
    norm_sq_eq_re_inner := instCore.norm_sq_eq_re_inner
    conj_inner_symm := innerCore.conj_inner_symm
    add_left := innerCore.add_left
    smul_left := innerCore.smul_left }

@[simp, grind =]
theorem inner_apply (ξ η : se3Alg) :
    @inner ℝ se3Alg _ ξ η = ξ.rot ⬝ᵥ η.rot + ξ.trans ⬝ᵥ η.trans := rfl

/-- Linear equivalence between `se3Alg` and
`EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3)`. -/
def euclideanLinearEquiv :
    se3Alg ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) where
  toFun ξ := (WithLp.toLp 2 ξ.rot, WithLp.toLp 2 ξ.trans)
  invFun p := ⟨WithLp.ofLp p.1, WithLp.ofLp p.2⟩
  left_inv ξ := by ext <;> rfl
  right_inv p := by ext <;> rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `se3Alg` is finite-dimensional over `ℝ`. -/
instance instFiniteDimensional : FiniteDimensional ℝ se3Alg :=
  euclideanLinearEquiv.symm.finiteDimensional

/-- Canonical `PaperLib.NormedLieRing` structure on `se3Alg`. -/
instance instNormedLieRing : PaperLib.NormedLieRing se3Alg :=
  { instNormedAddCommGroup, instLieRing with
    exists_norm_lie_le :=
      PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional
        (LinearMap.mk₂ ℝ (fun ξ η : se3Alg ↦ ⁅ξ, η⁆)
          add_lie smul_lie lie_add lie_smul) }

/-- Canonical `PaperLib.NormedLieAlgebra ℝ` structure on `se3Alg`. -/
instance instNormedLieAlgebra : PaperLib.NormedLieAlgebra ℝ se3Alg :=
  { instInnerProductSpace.toNormedSpace, instLieAlgebra with }

/-- `se3Alg` is a complete normed space. -/
instance instCompleteSpace : CompleteSpace se3Alg := FiniteDimensional.completeSpace ℝ se3Alg

/-- `se3Alg` is 6-dimensional over `ℝ`. -/
theorem finrank_eq_six : Module.finrank ℝ se3Alg = 6 := by
  rw [euclideanLinearEquiv.finrank_eq, Module.finrank_prod, finrank_euclideanSpace_fin]

/-- `se3Alg` is nontrivial. -/
instance instNontrivial : Nontrivial se3Alg :=
  ⟨⟨⟨![1, 0, 0], 0⟩, 0, fun h ↦ by simpa using congrFun (congrArg se3Alg.rot h) 0⟩⟩

/-- Euclidean identification of `Module.Dual ℝ se3Alg` with `se3Alg`, sending `α` to the unique
`ξ` with `α η = ⟪ξ, η⟫ = ξ.rot ⬝ᵥ η.rot + ξ.trans ⬝ᵥ η.trans`. -/
def dualEquiv : Module.Dual ℝ se3Alg ≃ₗ[ℝ] se3Alg where
  toFun α := ⟨fun i ↦ α ⟨Pi.single i 1, 0⟩, fun i ↦ α ⟨0, Pi.single i 1⟩⟩
  invFun ξ :=
    { toFun := fun η ↦ ξ.rot ⬝ᵥ η.rot + ξ.trans ⬝ᵥ η.trans
      map_add' := fun η₁ η₂ ↦ by simp [dotProduct_add]; ring
      map_smul' := fun c η ↦ by simp [dotProduct_smul]; ring }
  left_inv α := by
    ext η
    have hdecomp : η = ∑ i : Fin 3, η.rot i • ⟨Pi.single i 1, 0⟩ +
        ∑ i : Fin 3, η.trans i • ⟨0, Pi.single i 1⟩ := by
      ext j <;> fin_cases j <;>
        simp only [add_rot, add_trans, Fin.sum_univ_three, smul_rot, smul_trans, Pi.add_apply,
          Pi.smul_apply, Pi.single_apply, smul_eq_mul] <;> norm_num
    conv_rhs => rw [hdecomp]
    simp only [map_add, LinearMap.coe_mk, AddHom.coe_mk, map_smul,
      smul_eq_mul, dotProduct, Fin.sum_univ_three]
    ring
  right_inv ξ := by
    ext i <;> fin_cases i <;>
      simp only [LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Fin.sum_univ_three,
        Pi.single_apply] <;> norm_num
  map_add' α β := by ext <;> simp
  map_smul' c α := by ext <;> simp

@[simp, grind =]
theorem dualEquiv_symm_apply (ξ η : se3Alg) :
    dualEquiv.symm ξ η = ξ.rot ⬝ᵥ η.rot + ξ.trans ⬝ᵥ η.trans := rfl

/-- Evaluation of `α : Module.Dual ℝ se3Alg` as the Euclidean dot-product pairing with
`dualEquiv α`. -/
theorem apply_eq_dualEquiv_dot (α : Module.Dual ℝ se3Alg) (η : se3Alg) :
    α η = (dualEquiv α).rot ⬝ᵥ η.rot + (dualEquiv α).trans ⬝ᵥ η.trans :=
  congrArg (fun f : Module.Dual ℝ se3Alg ↦ f η) (dualEquiv.symm_apply_apply α).symm

/-- Fréchet–Riesz linear equivalence `StrongDual ℝ se3Alg ≃ₗ[ℝ] se3Alg` using the canonical
Euclidean inner product. -/
def strongDualEquiv : StrongDual ℝ se3Alg ≃ₗ[ℝ] se3Alg :=
  (InnerProductSpace.toDual ℝ se3Alg).toLinearEquiv.symm

@[simp, grind =]
theorem strongDualEquiv_symm_apply (ξ η : se3Alg) :
    (strongDualEquiv.symm ξ : se3Alg → ℝ) η = ξ.rot ⬝ᵥ η.rot + ξ.trans ⬝ᵥ η.trans := rfl

/-- Evaluation of `α : StrongDual ℝ se3Alg` as the Euclidean dot-product pairing with
`strongDualEquiv α`. -/
theorem apply_eq_strongDualEquiv_dot (α : StrongDual ℝ se3Alg) (η : se3Alg) :
    α η = (strongDualEquiv α).rot ⬝ᵥ η.rot + (strongDualEquiv α).trans ⬝ᵥ η.trans := by
  have h := congrArg (fun f : StrongDual ℝ se3Alg ↦ f η) (strongDualEquiv.symm_apply_apply α).symm
  simpa only [strongDualEquiv_symm_apply] using h

end se3Alg

end SE3Algebra

/-! ### 6. Characterization of the Lie Subalgebra of `SE3Subgroup` -/

section SubalgebraCharacterization

open scoped Matrix.Norms.Operator
attribute [local instance] Matrix.linftyOpTopologicalSpace

private def topLeftCLM : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] Matrix (Fin 3) (Fin 3) ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M.submatrix Fin.castSucc Fin.castSucc
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private def entryCLM (i j : Fin 4) : Matrix (Fin 4) (Fin 4) ℝ →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

private theorem se3_exp_bot_and_topLeft (ξ : se3Alg) (t : ℝ) :
    (NormedSpace.exp (t • ξ.toMat)).submatrix Fin.castSucc Fin.castSucc =
      NormedSpace.exp (t • hat3 ξ.rot) ∧
    (∀ j : Fin 3, NormedSpace.exp (t • ξ.toMat) 3 j.castSucc = 0) ∧
    NormedSpace.exp (t • ξ.toMat) 3 3 = 1 := by
  have hpow : ∀ n : ℕ,
      ((t • ξ.toMat) ^ n).submatrix Fin.castSucc Fin.castSucc = (t • hat3 ξ.rot) ^ n ∧
      (∀ j : Fin 3, ((t • ξ.toMat) ^ n) 3 j.castSucc = 0) ∧
      ((t • ξ.toMat) ^ n) 3 3 = if n = 0 then (1 : ℝ) else 0 := by
    intro n
    induction n with
    | zero =>
      refine ⟨by ext i j; simp [Matrix.one_apply, Fin.castSucc_inj],
        fun j ↦ by simp [Fin.ext_iff, (j.isLt).ne'], by simp⟩
    | succ n ih =>
      rcases ih with ⟨ih1, ih2, _ih3⟩
      refine ⟨?_, ?_, ?_⟩
      · ext i j
        rw [pow_succ, pow_succ, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
        have hbot_row : (t • ξ.toMat) (Fin.last 3) j.castSucc = 0 := by
          change t * ξ.toMat 3 j.castSucc = 0; simp
        rw [hbot_row, mul_zero, add_zero, Matrix.mul_apply]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have hk : ((t • ξ.toMat) ^ n) i.castSucc k.castSucc = ((t • hat3 ξ.rot) ^ n) i k := by
          simpa only [Matrix.submatrix_apply] using congrFun (congrFun ih1 i) k
        rw [hk]
        change _ * (t * ξ.toMat k.castSucc j.castSucc) = _ * (t * hat3 ξ.rot k j)
        rw [se3Alg.toMat_castSucc_castSucc]
      · intro j
        rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc]
        have hbot_row : (t • ξ.toMat) (Fin.last 3) j.castSucc = 0 := by
          change t * ξ.toMat 3 j.castSucc = 0; simp
        rw [hbot_row, mul_zero, add_zero]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk : (((t • ξ.toMat) ^ n) 3 k.castSucc : ℝ) = 0 := ih2 k
        change (((t • ξ.toMat) ^ n) 3 k.castSucc : ℝ) * (t • ξ.toMat) k.castSucc j.castSucc = 0
        rw [hk, zero_mul]
      · rw [pow_succ, Matrix.mul_apply, Fin.sum_univ_castSucc]
        have hbot_row : (t • ξ.toMat) (Fin.last 3) (Fin.last 3) = 0 := by
          change t * ξ.toMat 3 3 = 0; simp
        change (∑ k : Fin 3, ((t • ξ.toMat) ^ n) 3 k.castSucc * (t • ξ.toMat) k.castSucc 3) +
            ((t • ξ.toMat) ^ n) 3 (Fin.last 3) * (t • ξ.toMat) (Fin.last 3) (Fin.last 3) =
          if n + 1 = 0 then (1 : ℝ) else 0
        rw [hbot_row, mul_zero, add_zero, ite_eq_right_iff.mpr (fun h ↦ False.elim
          (Nat.succ_ne_zero n h))]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        have hk : (((t • ξ.toMat) ^ n) 3 k.castSucc : ℝ) = 0 := ih2 k
        rw [hk, zero_mul]
  have hseries4 : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹ • (t • ξ.toMat) ^ n))
      (NormedSpace.exp (t • ξ.toMat)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • ξ.toMat))
  have hseries3 : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹ • (t • hat3 ξ.rot) ^ n))
      (NormedSpace.exp (t • hat3 ξ.rot)) := by
    simpa [NormedSpace.expSeries_apply_eq] using
      (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • hat3 ξ.rot))
  refine ⟨?_, ?_, ?_⟩
  · have h1 := hseries4.mapL topLeftCLM
    have hfun : (fun n : ℕ ↦ topLeftCLM ((Nat.factorial n : ℝ)⁻¹ • (t • ξ.toMat) ^ n)) =
        fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹ • (t • hat3 ξ.rot) ^ n) := by
      funext n; rw [map_smul]; exact congrArg ((Nat.factorial n : ℝ)⁻¹ • ·) (hpow n).1
    rw [hfun] at h1
    exact h1.unique hseries3
  · intro j
    have h2 := hseries4.mapL (entryCLM 3 j.castSucc)
    have hfun : (fun n : ℕ ↦ entryCLM 3 j.castSucc
        ((Nat.factorial n : ℝ)⁻¹ • (t • ξ.toMat) ^ n)) = fun _ ↦ 0 := by
      funext n
      change (Nat.factorial n : ℝ)⁻¹ * ((t • ξ.toMat) ^ n) 3 j.castSucc = 0
      rw [(hpow n).2.1 j, mul_zero]
    rw [hfun] at h2
    exact h2.unique hasSum_zero
  · have h3 := hseries4.mapL (entryCLM 3 3)
    have hfun : (fun n : ℕ ↦ entryCLM 3 3
        ((Nat.factorial n : ℝ)⁻¹ • (t • ξ.toMat) ^ n)) =
        fun n : ℕ ↦ if n = 0 then (1 : ℝ) else 0 := by
      funext n
      change (Nat.factorial n : ℝ)⁻¹ * ((t • ξ.toMat) ^ n) 3 3 = _
      rw [(hpow n).2.2]
      cases n <;> simp
    rw [hfun] at h3
    exact h3.unique (hasSum_ite_eq 0 1)

/-- A $4 \times 4$ matrix `M` generates a one-parameter subgroup inside `SE3Subgroup` iff `M` lies
in the range of `se3Alg.toMat`. -/
@[simp↓]
theorem forall_lieExp_mem_se3Subgroup_iff (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (∀ t : ℝ, lieExp ((unitsLieAlgebraLieEquiv (R := Matrix (Fin 4) (Fin 4) ℝ)).symm (t • M)) ∈
        SE3Subgroup) ↔
      M ∈ LinearMap.range se3Alg.toMatLieHom.toLinearMap := by
  rw [forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff]
  constructor
  · intro h
    have hbot : ∀ j : Fin 3, M 3 j.castSucc = 0 := fun j ↦ by
      have hd := (entryCLM 3 j.castSucc).hasFDerivAt.comp_hasDerivAt 0
        (_root_.hasDerivAt_exp_smul_const M (0 : ℝ))
      have hc : (fun t : ℝ ↦ entryCLM 3 j.castSucc (NormedSpace.exp (t • M))) =
          fun _ ↦ 0 := by
        funext t
        have hm := (mem_se3Subgroup_iff_block (TauCeti.expUnit (t • M))).mp (h t)
        change NormedSpace.exp (t • M) 3 j.castSucc = 0
        simpa [TauCeti.expUnit_coe] using hm.2.1 j
      have hd0 : HasDerivAt (fun _ : ℝ ↦ (0 : ℝ)) 0 0 := hasDerivAt_const 0 0
      have hd' : HasDerivAt (fun t : ℝ ↦ entryCLM 3 j.castSucc (NormedSpace.exp (t • M)))
          (M 3 j.castSucc) 0 := by
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        simp [entryCLM, zero_smul, NormedSpace.exp_zero, one_mul]
        rfl
      rw [hc] at hd'
      exact hd'.unique hd0
    have hlast : M 3 3 = 0 := by
      have hd := (entryCLM 3 3).hasFDerivAt.comp_hasDerivAt 0
        (_root_.hasDerivAt_exp_smul_const M (0 : ℝ))
      have hc : (fun t : ℝ ↦ entryCLM 3 3 (NormedSpace.exp (t • M))) = fun _ ↦ 1 := by
        funext t
        have hm := (mem_se3Subgroup_iff_block (TauCeti.expUnit (t • M))).mp (h t)
        change NormedSpace.exp (t • M) 3 3 = 1
        simpa [TauCeti.expUnit_coe] using hm.2.2
      have hd1 : HasDerivAt (fun _ : ℝ ↦ (1 : ℝ)) 0 0 := hasDerivAt_const 0 1
      have hd' : HasDerivAt (fun t : ℝ ↦ entryCLM 3 3 (NormedSpace.exp (t • M))) (M 3 3) 0 := by
        refine (hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ rfl)).congr_deriv ?_
        simp [entryCLM, zero_smul, NormedSpace.exp_zero, one_mul]
        rfl
      rw [hc] at hd'
      exact hd'.unique hd1
    have htopLeft : ∀ t : ℝ,
        NormedSpace.exp (t • M.submatrix Fin.castSucc Fin.castSucc) ∈
          Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
      intro t
      have hpow : ∀ n : ℕ, ((t • M) ^ n).submatrix Fin.castSucc Fin.castSucc =
          (t • M.submatrix Fin.castSucc Fin.castSucc) ^ n := by
        intro n
        induction n with
        | zero => ext i j; simp [Matrix.one_apply, Fin.castSucc_inj]
        | succ n ih =>
          ext i j
          rw [pow_succ, pow_succ, Matrix.submatrix_apply, Matrix.mul_apply, Fin.sum_univ_castSucc]
          have hbot' : (t • M) (Fin.last 3) j.castSucc = 0 := by
            change t * M 3 j.castSucc = 0; rw [hbot j, mul_zero]
          simp only [hbot', mul_zero, add_zero, Matrix.mul_apply, Matrix.smul_apply]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hk : ((t • M) ^ n) i.castSucc k.castSucc =
              ((t • M.submatrix Fin.castSucc Fin.castSucc) ^ n) i k := by
            simpa only [Matrix.submatrix_apply] using congrFun (congrFun ih i) k
          rw [hk]; simp
      have hseries4 : HasSum (fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹ • (t • M) ^ n))
          (NormedSpace.exp (t • M)) := by
        simpa [NormedSpace.expSeries_apply_eq] using
          (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • M))
      have hseries3 : HasSum (fun n : ℕ ↦
          ((Nat.factorial n : ℝ)⁻¹ • (t • M.submatrix Fin.castSucc Fin.castSucc) ^ n))
          (NormedSpace.exp (t • M.submatrix Fin.castSucc Fin.castSucc)) := by
        simpa [NormedSpace.expSeries_apply_eq] using
          (NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • M.submatrix Fin.castSucc Fin.castSucc))
      have h1 := hseries4.mapL topLeftCLM
      have hfun : (fun n : ℕ ↦ topLeftCLM ((Nat.factorial n : ℝ)⁻¹ • (t • M) ^ n)) =
          fun n : ℕ ↦ ((Nat.factorial n : ℝ)⁻¹ •
            (t • M.submatrix Fin.castSucc Fin.castSucc) ^ n) := by
        funext n; rw [map_smul]; exact congrArg ((Nat.factorial n : ℝ)⁻¹ • ·) (hpow n)
      rw [hfun] at h1
      have heq : topLeftCLM (NormedSpace.exp (t • M)) =
          NormedSpace.exp (t • M.submatrix Fin.castSucc Fin.castSucc) := h1.unique hseries3
      have hm := (mem_se3Subgroup_iff_block (TauCeti.expUnit (t • M))).mp (h t)
      have hm1 : (NormedSpace.exp (t • M)).submatrix Fin.castSucc Fin.castSucc ∈
          Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
        simpa [TauCeti.expUnit_coe] using hm.1
      change (NormedSpace.exp (t • M)).submatrix Fin.castSucc Fin.castSucc =
          NormedSpace.exp (t • M.submatrix Fin.castSucc Fin.castSucc) at heq
      rwa [← heq]
    have hso := (Matrix.forall_exp_smul_mem_specialOrthogonalGroup_iff_mem_so _).mp htopLeft
    let w : Fin 3 → ℝ := hat3LinearEquiv.symm ⟨_, hso⟩
    let v : Fin 3 → ℝ := fun i ↦ M i.castSucc 3
    refine ⟨⟨w, v⟩, ?_⟩
    ext i j
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simpa [se3Alg.coe_toMatLieHom] using hlast.symm
    · simpa [se3Alg.coe_toMatLieHom] using (hbot j').symm
    · simp [se3Alg.coe_toMatLieHom, v]
    · have hhat : hat3 w = M.submatrix Fin.castSucc Fin.castSucc := by
        simpa [w] using congrArg Subtype.val
          (hat3LinearEquiv.apply_symm_apply ⟨M.submatrix Fin.castSucc Fin.castSucc, hso⟩)
      simpa [se3Alg.coe_toMatLieHom] using congrFun (congrFun hhat i') j'
  · rintro ⟨ξ, rfl⟩ t
    rw [mem_se3Subgroup_iff_block]
    have hexp := se3_exp_bot_and_topLeft ξ t
    refine ⟨?_, ?_, ?_⟩
    · simp only [TauCeti.expUnit_coe]
      change (NormedSpace.exp (t • ξ.toMat)).submatrix Fin.castSucc Fin.castSucc ∈
          Matrix.specialOrthogonalGroup (Fin 3) ℝ
      rw [hexp.1]
      exact Matrix.exp_mem_specialOrthogonalGroup_of_mem_so _
        ((LieAlgebra.Orthogonal.so (Fin 3) ℝ).smul_mem t (hat3_mem_so ξ.rot))
    · simpa [TauCeti.expUnit_coe, se3Alg.coe_toMatLieHom] using hexp.2.1
    · simpa [TauCeti.expUnit_coe, se3Alg.coe_toMatLieHom] using hexp.2.2

/-- Characterization of the Lie subalgebra of `SE3Subgroup` inside `GL (Fin 4) ℝ`. -/
@[simp↓]
theorem unitsLieAlgebraLieEquiv_symm_mem_se3Subgroup_lieSubalgebra_iff
    (M : Matrix (Fin 4) (Fin 4) ℝ) :
    (unitsLieAlgebraLieEquiv (R := Matrix (Fin 4) (Fin 4) ℝ)).symm M ∈
        lieSubalgebraOfSubgroup SE3Subgroup ↔
      M ∈ LinearMap.range se3Alg.toMatLieHom.toLinearMap := by
  have hclosed : IsClosed (SE3Subgroup : Set (Matrix (Fin 4) (Fin 4) ℝ)ˣ) :=
    (Matrix.linftyOpTopologicalSpace_eq (Fin 4) (Fin 4) ℝ).symm ▸ isClosed_se3Subgroup
  rw [unitsLieAlgebraLieEquiv_symm_mem_lieSubalgebraOfSubgroup_iff hclosed,
    ← forall_lieExp_unitsLieAlgebraLieEquiv_symm_smul_mem_iff]
  exact forall_lieExp_mem_se3Subgroup_iff M

/-- Equivalence between `lieSubalgebraOfSubgroup SE3Subgroup` and `se3Alg` as real Lie algebras. -/
def se3SubalgebraLieEquivSe3Alg :
    lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)) SE3Subgroup ≃ₗ⁅ℝ⁆ se3Alg :=
  let eGL := unitsLieAlgebraLieEquiv (R := Matrix (Fin 4) (Fin 4) ℝ)
  let eMat : se3Alg ≃ₗ⁅ℝ⁆ se3Alg.toMatLieHom.range :=
    se3Alg.toMatLieHom.equivRangeOfInjective se3Alg.toMat_injective
  let hrange : (lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ))
      SE3Subgroup).toSubmodule.map eGL.toLinearEquiv.toLinearMap =
      se3Alg.toMatLieHom.range.toSubmodule := by
    ext M
    simp only [Submodule.mem_map, LieSubalgebra.mem_toSubmodule]
    constructor
    · rintro ⟨X, hX, rfl⟩
      rw [← eGL.symm_apply_apply X, unitsLieAlgebraLieEquiv_symm_mem_se3Subgroup_lieSubalgebra_iff]
        at hX
      exact hX
    · rintro ⟨ξ, hξ⟩
      refine ⟨eGL.symm M, ?_, eGL.apply_symm_apply M⟩
      rw [unitsLieAlgebraLieEquiv_symm_mem_se3Subgroup_lieSubalgebra_iff]
      exact ⟨ξ, hξ⟩
  let eLin := LinearEquiv.ofSubmodules eGL.toLinearEquiv _ _ hrange
  let eSub : lieSubalgebraOfSubgroup (I := 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)) SE3Subgroup ≃ₗ⁅ℝ⁆
      se3Alg.toMatLieHom.range :=
    { toFun := eLin
      invFun := eLin.symm
      left_inv := eLin.left_inv
      right_inv := eLin.right_inv
      map_add' := eLin.map_add
      map_smul' := eLin.map_smul
      map_lie' := fun {X Y} ↦ Subtype.ext (eGL.map_lie X Y) }
  eSub.trans eMat.symm

end SubalgebraCharacterization

end SpecialEuclidean

end -- noncomputable section
end -- @[expose] public section

public section

open Matrix Manifold NormedSpace TauCeti TauCeti.Lie
open scoped ContDiff Manifold Matrix Matrix.Norms.Operator

noncomputable section

namespace SpecialEuclidean

section SubalgebraCharacterization

attribute [local instance] Matrix.linftyOpTopologicalSpace
attribute [local instance 100] LieRing.ofAssociativeRing

/-- Local charted space instance for `SE3Subgroup` in the subalgebra section. -/
local instance closedSE3SubalgebraChartedSpace : ChartedSpace se3LieModel SE3Subgroup :=
  se3EmbeddedLieSubgroupData.chartedSpace

/-- Local Lie group instance for `SE3Subgroup` in the subalgebra section. -/
local instance closedSE3SubalgebraLieGroup : LieGroup 𝓘(ℝ, se3LieModel) ∞ SE3Subgroup :=
  se3EmbeddedLieSubgroupData.lieGroup

private def se3Diffeomorph :
    SE3 ≃ₘ^∞⟮𝓘(ℝ, se3LieModel), 𝓘(ℝ, se3LieModel)⟯ SE3Subgroup :=
  eSE3.toHomeomorph.pullbackDiffeomorph 𝓘(ℝ, se3LieModel) ∞

private theorem se3Diffeomorph_coe : ⇑se3Diffeomorph = eSE3 :=
  eSE3.toHomeomorph.coe_pullbackDiffeomorph 𝓘(ℝ, se3LieModel) ∞

private theorem contMDiff_eSE3 :
    ContMDiff 𝓘(ℝ, se3LieModel) 𝓘(ℝ, se3LieModel) ∞ (⇑eSE3) := by
  rw [← se3Diffeomorph_coe]
  exact se3Diffeomorph.contMDiff

private theorem isLocalDiffeomorphAt_eSE3 :
    IsLocalDiffeomorphAt 𝓘(ℝ, se3LieModel) 𝓘(ℝ, se3LieModel) ∞ (⇑eSE3) 1 := by
  rw [← se3Diffeomorph_coe]
  exact se3Diffeomorph.isLocalDiffeomorph 1

private def se3ToClosedCarrier :
    ContMDiffMonoidMorphism 𝓘(ℝ, se3LieModel) 𝓘(ℝ, se3LieModel) ∞ SE3 SE3Subgroup where
  toMonoidHom := eSE3.toMulEquiv.toMonoidHom
  contMDiff_toFun := contMDiff_eSE3

private theorem coe_se3ToClosedCarrier : ⇑se3ToClosedCarrier = eSE3 := rfl

/-- Smooth group homomorphism embedding `SE3` into `GL (Fin 4) ℝ`. -/
def se3ToGLSmoothHom :
    ContMDiffMonoidMorphism 𝓘(ℝ, se3LieModel) 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) ∞
      SE3 (Matrix.GeneralLinearGroup (Fin 4) ℝ) :=
  se3EmbeddedLieSubgroupData.subtypeVal.comp se3ToClosedCarrier

@[simp, grind =]
theorem se3ToGLSmoothHom_apply (g : SE3) : se3ToGLSmoothHom g = g.toGL := by
  rw [se3ToGLSmoothHom, ContMDiffMonoidMorphism.coe_comp, Function.comp_apply,
    EmbeddedLieSubgroupData.subtypeVal_apply, coe_se3ToClosedCarrier]
  rfl

private def se3NativeToCarrierLieEquiv :
    LeftInvariantDerivation 𝓘(ℝ, se3LieModel) SE3 ≃ₗ⁅ℝ⁆
      LeftInvariantDerivation 𝓘(ℝ, se3LieModel) SE3Subgroup :=
  lieEquivOfIsLocalDiffeomorphAt se3ToClosedCarrier isLocalDiffeomorphAt_eSE3

private theorem se3NativeToCarrierLieEquiv_apply
    (X : LeftInvariantDerivation 𝓘(ℝ, se3LieModel) SE3) :
    se3NativeToCarrierLieEquiv X = lieMap se3ToClosedCarrier X := by
  unfold se3NativeToCarrierLieEquiv
  exact lieEquivOfIsLocalDiffeomorphAt_apply _ _ X

/-- Canonical Lie-algebra equivalence between the Lie algebra of left-invariant derivations on `SE3`
and `se3Alg`. -/
def lieEquivSe3Alg :
    LeftInvariantDerivation 𝓘(ℝ, se3LieModel) SE3 ≃ₗ⁅ℝ⁆ se3Alg :=
  se3NativeToCarrierLieEquiv.trans
    (se3EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup.trans se3SubalgebraLieEquivSe3Alg)

@[simp, grind =]
theorem toMat_lieEquivSe3Alg (X : LeftInvariantDerivation 𝓘(ℝ, se3LieModel) SE3) :
    (lieEquivSe3Alg X).toMat =
      unitsLieAlgebraLieEquiv (R := Matrix (Fin 4) (Fin 4) ℝ)
        (lieMap se3ToGLSmoothHom X) := by
  let Y := se3EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup
    (se3NativeToCarrierLieEquiv X)
  have h1 : (se3SubalgebraLieEquivSe3Alg Y).toMat =
      unitsLieAlgebraLieEquiv (R := Matrix (Fin 4) (Fin 4) ℝ)
        (Y : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)
          (Matrix.GeneralLinearGroup (Fin 4) ℝ)) := by
    have h := (se3Alg.toMatLieHom.equivRangeOfInjective
      se3Alg.toMat_injective).apply_symm_apply
      (⟨unitsLieAlgebraLieEquiv (R := Matrix (Fin 4) (Fin 4) ℝ)
        (Y : LeftInvariantDerivation 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ)
          (Matrix.GeneralLinearGroup (Fin 4) ℝ)),
        by
          have hY := Y.2
          rw [← (unitsLieAlgebraLieEquiv (R := Matrix (Fin 4) (Fin 4) ℝ)).symm_apply_apply Y.1,
            unitsLieAlgebraLieEquiv_symm_mem_se3Subgroup_lieSubalgebra_iff] at hY
          exact hY⟩ : se3Alg.toMatLieHom.range)
    exact congrArg Subtype.val h
  rw [lieEquivSe3Alg, LieEquiv.trans_apply, LieEquiv.trans_apply]
  change (se3SubalgebraLieEquivSe3Alg Y).toMat = _
  rw [h1]
  simp only [Y, EmbeddedLieSubgroupData.lieEquivLieSubalgebraOfSubgroup_apply,
    EmbeddedLieSubgroupData.lieMapSubtypeVal_apply, se3NativeToCarrierLieEquiv_apply,
    se3ToGLSmoothHom, lieMap_comp, LieHom.comp_apply]

/-- Pushing `lieEquivSe3Alg.symm ξ` forward to `GL (Fin 4) ℝ` yields `ξ.toMat`. -/
@[grind =]
theorem unitsLieAlgebraLieEquiv_lieMap_se3ToGLSmoothHom_lieEquivSe3Alg_symm (ξ : se3Alg) :
    unitsLieAlgebraLieEquiv (R := Matrix (Fin 4) (Fin 4) ℝ)
        (lieMap se3ToGLSmoothHom (lieEquivSe3Alg.symm ξ)) = ξ.toMat := by
  rw [← toMat_lieEquivSe3Alg, LieEquiv.apply_symm_apply]

/-- Coercing the Lie-group exponential `lieExp (t • X)` on `SE3` to `Mat_{4×4}(ℝ)` gives the
matrix exponential of `t • (lieEquivSe3Alg X).toMat`. -/
theorem SE3.coe_toGL_lieExp_smul
    (X : LeftInvariantDerivation 𝓘(ℝ, se3LieModel) SE3) (t : ℝ) :
    ((lieExp (I := 𝓘(ℝ, se3LieModel)) (t • X)).toGL : Matrix (Fin 4) (Fin 4) ℝ) =
      NormedSpace.exp (t • (lieEquivSe3Alg X).toMat) := by
  have hmap : se3ToGLSmoothHom (lieExp (I := 𝓘(ℝ, se3LieModel)) (t • X)) =
      lieExp (t • lieMap se3ToGLSmoothHom X) := by
    simpa only [map_smul] using map_lieExp se3ToGLSmoothHom (t • X)
  calc
    ((lieExp (I := 𝓘(ℝ, se3LieModel)) (t • X)).toGL : Matrix (Fin 4) (Fin 4) ℝ)
        = ((se3ToGLSmoothHom (lieExp (I := 𝓘(ℝ, se3LieModel)) (t • X)) :
            Matrix.GeneralLinearGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) := by
          rw [se3ToGLSmoothHom_apply]
    _ = ((lieExp (t • lieMap se3ToGLSmoothHom X) :
          Matrix.GeneralLinearGroup (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℝ) :=
      congrArg Units.val hmap
    _ = NormedSpace.exp (unitsLieAlgebraEquiv (t • lieMap se3ToGLSmoothHom X)) := by
      simpa only [TauCeti.expUnit_coe] using congrArg Units.val
        (lieExp_eq_expUnit (t • lieMap se3ToGLSmoothHom X))
    _ = NormedSpace.exp (t • (lieEquivSe3Alg X).toMat) := by
      rw [map_smul, ← unitsLieAlgebraLieEquiv_apply, toMat_lieEquivSe3Alg]

end SubalgebraCharacterization

end SpecialEuclidean
