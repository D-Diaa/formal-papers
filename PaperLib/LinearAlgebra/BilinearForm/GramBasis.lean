module

public import PaperLib.Algebra.MonoidAlgebra.EulerianIdempotent
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLin
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.LinearAlgebra.Matrix.Triangular

/-!
# Triangular Invertibility, Gram Matrix Basis Criteria, and Group Algebra Dot Products

This module develops three reusable linear-algebraic tools over arbitrary commutative rings:

1. **Triangular matrix invertibility (`Matrix`)**: determinant formulas for lower- and
   upper-triangular matrices over any finite linearly ordered index set, and the resulting
   invertibility criterion in terms of diagonal units.
2. **Gram matrix basis criteria (`LinearMap.BilinForm`)**: the square pair Gram matrix
   `pairGramMatrix f u v` of a bilinear form `f` on two indexed families `u, v : I → V`,
   its congruence factorization relative to a basis, the Gram basis criterion (if
   `pairGramMatrix f u v` is a unit in `Matrix I I R`, then both `u` and `v` are bases of
   `V`), and strong nondegeneracy (`IsPerfectBilin`).
3. **Group algebra dot product (`MonoidAlgebra`)**: the canonical symmetric dot product
   `groupDotBilin R G` on a finite group algebra `MonoidAlgebra R G`, its four antipode-trace
   identities via `MonoidAlgebra.invLinearEquiv`, its perfection, its left/right `G`-invariance
   and multiplication adjointness, and its orthogonal complement `groupDotOrth`.

## Main declarations

- `Matrix.det_of_eq_zero_of_lt`, `Matrix.det_of_eq_zero_of_gt`
- `Matrix.isUnit_of_lowerTriangular`, `Matrix.isUnit_of_upperTriangular`
- `LinearMap.BilinForm.pairGramMatrix`, `LinearMap.BilinForm.pairGramMatrix_eq_mul_transpose`
- `LinearMap.BilinForm.basisLeftOfIsUnitPairGramMatrix`,
  `LinearMap.BilinForm.basisRightOfIsUnitPairGramMatrix`
- `LinearMap.BilinForm.isBasis_left_of_isUnit_pairGramMatrix`,
  `LinearMap.BilinForm.isBasis_right_of_isUnit_pairGramMatrix`,
  `LinearMap.BilinForm.isUnit_pairGramMatrix_basis`
- `LinearMap.BilinForm.IsPerfectBilin`,
  `LinearMap.BilinForm.isPerfectBilin_of_isUnit_pairGramMatrix`
- `MonoidAlgebra.groupDotBilin`, `MonoidAlgebra.groupDotBilin_eq_coeff_one_inv_mul`,
  `MonoidAlgebra.groupDotBilin_isPerfectBilin`, `MonoidAlgebra.groupDotOrth`
-/

public section

/-! ### Part 1: Triangular Matrix Invertibility -/

namespace Matrix

section Triangular

variable {I : Type*} [Fintype I] [LinearOrder I] {R : Type*} [CommRing R]

/-- The determinant of an upper-triangular matrix (vanishing whenever `j < i`) over a commutative
ring equals the product of its diagonal entries. -/
theorem det_of_eq_zero_of_gt (A : Matrix I I R) (hzero : ∀ i j, j < i → A i j = 0) :
    A.det = ∏ i, A i i := by
  have hbt : A.BlockTriangular id := fun i j hij ↦ hzero i j hij
  exact hbt.det_eq_prod_diag Function.injective_id

/-- The determinant of a lower-triangular matrix (vanishing whenever `i < j`) over a commutative
ring equals the product of its diagonal entries. -/
theorem det_of_eq_zero_of_lt (A : Matrix I I R) (hzero : ∀ i j, i < j → A i j = 0) :
    A.det = ∏ i, A i i := by
  rw [← Matrix.det_transpose]
  exact det_of_eq_zero_of_gt Aᵀ (fun i j hji ↦ hzero j i hji)

/-- A lower-triangular matrix over a commutative ring whose diagonal entries are all units is
itself a unit in the matrix ring. -/
theorem isUnit_of_lowerTriangular (A : Matrix I I R) (hdiag : ∀ i, IsUnit (A i i))
    (hzero : ∀ i j, i < j → A i j = 0) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, det_of_eq_zero_of_lt A hzero, IsUnit.prod_iff]
  exact fun i _ ↦ hdiag i

/-- An upper-triangular matrix over a commutative ring whose diagonal entries are all units is
itself a unit in the matrix ring. -/
theorem isUnit_of_upperTriangular (A : Matrix I I R) (hdiag : ∀ i, IsUnit (A i i))
    (hzero : ∀ i j, j < i → A i j = 0) : IsUnit A := by
  rw [Matrix.isUnit_iff_isUnit_det, det_of_eq_zero_of_gt A hzero, IsUnit.prod_iff]
  exact fun i _ ↦ hdiag i

/-- A lower-triangular matrix over a commutative ring is a unit if and only if every diagonal
entry is a unit. -/
theorem isUnit_iff_forall_isUnit_diag_of_lowerTriangular (A : Matrix I I R)
    (hzero : ∀ i j, i < j → A i j = 0) : IsUnit A ↔ ∀ i, IsUnit (A i i) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_of_eq_zero_of_lt A hzero, IsUnit.prod_iff]
  simp

/-- An upper-triangular matrix over a commutative ring is a unit if and only if every diagonal
entry is a unit. -/
theorem isUnit_iff_forall_isUnit_diag_of_upperTriangular (A : Matrix I I R)
    (hzero : ∀ i j, j < i → A i j = 0) : IsUnit A ↔ ∀ i, IsUnit (A i i) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_of_eq_zero_of_gt A hzero, IsUnit.prod_iff]
  simp

end Triangular

end Matrix

/-! ### Part 2: Gram Matrix Basis Criterion and Perfect Pairings -/

namespace LinearMap.BilinForm

open scoped Matrix

section PairGramMatrixDefs

variable {R : Type*} [CommSemiring R] {V : Type*} [AddCommMonoid V] [Module R V] {I : Type*}

/-- The pair Gram matrix `(f (u i) (v j))_{i, j ∈ I}` of a bilinear form `f` on two `I`-indexed
families `u, v : I → V`. -/
def pairGramMatrix (f : LinearMap.BilinForm R V) (u v : I → V) : Matrix I I R :=
  Matrix.of fun i j ↦ f (u i) (v j)

/-- Definitional expansion of `pairGramMatrix`. -/
theorem pairGramMatrix_def (f : LinearMap.BilinForm R V) (u v : I → V) :
    pairGramMatrix f u v = Matrix.of fun i j ↦ f (u i) (v j) := by
  rfl

@[simp, grind =]
theorem pairGramMatrix_apply (f : LinearMap.BilinForm R V) (u v : I → V) (i j : I) :
    pairGramMatrix f u v i j = f (u i) (v j) := by
  rfl

@[simp]
theorem pairGramMatrix_transpose (f : LinearMap.BilinForm R V) (u v : I → V) :
    (pairGramMatrix f u v)ᵀ = pairGramMatrix f.flip v u := by
  ext i j
  simp [pairGramMatrix_apply]

end PairGramMatrixDefs

section PerfectPairing

variable {R : Type*} [CommSemiring R] {U V : Type*} [AddCommMonoid U] [Module R U]
  [AddCommMonoid V] [Module R V]

/-- A bilinear pairing `f : U →ₗ[R] V →ₗ[R] R` is *perfect* when both `f` and its flip `f.flip`
are bijective as `R`-linear maps into the corresponding dual modules. -/
def IsPerfectBilin (f : U →ₗ[R] V →ₗ[R] R) : Prop :=
  Function.Bijective f ∧ Function.Bijective f.flip

theorem isPerfectBilin_def (f : U →ₗ[R] V →ₗ[R] R) :
    IsPerfectBilin f = (Function.Bijective f ∧ Function.Bijective f.flip) := by
  rw [IsPerfectBilin]

@[simp]
theorem isPerfectBilin_iff (f : U →ₗ[R] V →ₗ[R] R) :
    IsPerfectBilin f ↔ Function.Bijective f ∧ Function.Bijective f.flip := Iff.rfl

/-- Perfection is preserved under flipping the arguments of a bilinear pairing. -/
theorem IsPerfectBilin.flip {f : U →ₗ[R] V →ₗ[R] R} (hf : IsPerfectBilin f) :
    IsPerfectBilin f.flip :=
  ⟨hf.2, hf.1⟩

end PerfectPairing

section PairGramMatrixBasis

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V]

/-- Given a finite basis `b` of `V` indexed by `J`, the pair Gram matrix of `f` on two
`I`-indexed families `u, v : I → V` factors as `X * G * Yᵀ`, where `X i k = b.repr (u i) k`,
`Y j l = b.repr (v j) l`, and `G = pairGramMatrix f b b`. -/
theorem pairGramMatrix_eq_mul_transpose_of_basis {I J : Type*} [Fintype J]
    (b : Module.Basis J R V) (f : LinearMap.BilinForm R V) (u v : I → V) :
    pairGramMatrix f u v =
      (Matrix.of fun i k ↦ b.repr (u i) k) * pairGramMatrix f b b *
        (Matrix.of fun j l ↦ b.repr (v j) l)ᵀ := by
  ext i j
  have hu : u i = ∑ k : J, b.repr (u i) k • b k := (b.sum_repr (u i)).symm
  have hv : v j = ∑ l : J, b.repr (v j) l • b l := (b.sum_repr (v j)).symm
  rw [pairGramMatrix_apply, hu, hv]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, pairGramMatrix_apply,
    Finset.sum_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  ring

/-- Congruence factorization of `pairGramMatrix f u v` relative to `b : Module.Basis I R V`:
`pairGramMatrix f u v = X * G * Yᵀ`, where `X i k = b.repr (u i) k`,
`Y j l = b.repr (v j) l`, and `G = pairGramMatrix f b b`. -/
theorem pairGramMatrix_eq_mul_transpose {I : Type*} [Fintype I]
    (b : Module.Basis I R V) (f : LinearMap.BilinForm R V) (u v : I → V) :
    pairGramMatrix f u v =
      (Matrix.of fun i k ↦ b.repr (u i) k) * pairGramMatrix f b b *
        (Matrix.of fun j l ↦ b.repr (v j) l)ᵀ :=
  pairGramMatrix_eq_mul_transpose_of_basis b f u v

/-- A family `u : I → V` whose change-of-basis matrix `b.toMatrix u` is a unit forms a basis of
`V` via the linear equivalence `b.toMatrix u`. -/
private noncomputable def basisOfIsUnitToMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R V) (u : I → V) (hu : IsUnit (b.toMatrix u)) :
    Module.Basis I R V := by
  classical
  let M : Matrix I I R := b.toMatrix u
  let M' : Matrix I I R := ↑(hu.unit⁻¹)
  have hMM' : M * M' = 1 := hu.unit.mul_inv
  have hM'M : M' * M = 1 := hu.unit.inv_mul
  let e : V ≃ₗ[R] V :=
    LinearEquiv.ofLinearMap (Matrix.toLin b b M) (Matrix.toLin b b M')
      (by rw [← Matrix.toLin_mul, hMM', Matrix.toLin_one])
      (by rw [← Matrix.toLin_mul, hM'M, Matrix.toLin_one])
  exact b.map e

private theorem basisOfIsUnitToMatrix_apply {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R V) (u : I → V) (hu : IsUnit (b.toMatrix u)) (i : I) :
    basisOfIsUnitToMatrix b u hu i = u i := by
  simp only [basisOfIsUnitToMatrix, Module.Basis.map_apply, LinearEquiv.coe_ofLinearMap]
  rw [Matrix.toLin_self]
  simp only [Module.Basis.toMatrix_apply]
  exact b.sum_repr (u i)

private theorem isUnit_toMatrix_left_of_isUnit_pairGramMatrix {I : Type*} [Fintype I]
    [DecidableEq I] (b : Module.Basis I R V) (f : LinearMap.BilinForm R V) (u v : I → V)
    (hunit : IsUnit (pairGramMatrix f u v)) :
    IsUnit (b.toMatrix u) := by
  have hfac := pairGramMatrix_eq_mul_transpose b f u v
  set X : Matrix I I R := Matrix.of fun i k ↦ b.repr (u i) k
  set Y : Matrix I I R := Matrix.of fun j l ↦ b.repr (v j) l
  have hdet : IsUnit (pairGramMatrix f u v).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  have hXdet : IsUnit X.det := isUnit_of_mul_isUnit_left (isUnit_of_mul_isUnit_left hdet)
  have hXT : b.toMatrix u = Xᵀ := by
    ext k i
    simp [X, Module.Basis.toMatrix_apply]
  rw [hXT, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
  exact hXdet

private theorem isUnit_pairGramMatrix_basis_self_of_isUnit_pairGramMatrix {I : Type*} [Fintype I]
    [DecidableEq I] (b : Module.Basis I R V) (f : LinearMap.BilinForm R V) (u v : I → V)
    (hunit : IsUnit (pairGramMatrix f u v)) :
    IsUnit (pairGramMatrix f b b) := by
  have hfac := pairGramMatrix_eq_mul_transpose b f u v
  have hdet : IsUnit (pairGramMatrix f u v).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [hfac, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose] at hdet
  exact (Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_left hdet))

/-- Given a basis `b : Module.Basis I R V` and families `u, v : I → V` with invertible pair Gram
matrix `pairGramMatrix f u v`, constructs the basis of `V` given by `u`. -/
noncomputable def basisLeftOfIsUnitPairGramMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R V) (f : LinearMap.BilinForm R V) (u v : I → V)
    (hunit : IsUnit (pairGramMatrix f u v)) : Module.Basis I R V :=
  basisOfIsUnitToMatrix b u (isUnit_toMatrix_left_of_isUnit_pairGramMatrix b f u v hunit)

@[simp]
theorem basisLeftOfIsUnitPairGramMatrix_apply {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R V) (f : LinearMap.BilinForm R V) (u v : I → V)
    (hunit : IsUnit (pairGramMatrix f u v)) (i : I) :
    basisLeftOfIsUnitPairGramMatrix b f u v hunit i = u i :=
  basisOfIsUnitToMatrix_apply b u _ i

/-- Given a basis `b : Module.Basis I R V` and families `u, v : I → V` with invertible pair Gram
matrix `pairGramMatrix f u v`, constructs the basis of `V` given by `v`. -/
noncomputable def basisRightOfIsUnitPairGramMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R V) (f : LinearMap.BilinForm R V) (u v : I → V)
    (hunit : IsUnit (pairGramMatrix f u v)) : Module.Basis I R V :=
  basisLeftOfIsUnitPairGramMatrix b f.flip v u (by
    rw [← pairGramMatrix_transpose, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hunit)

@[simp]
theorem basisRightOfIsUnitPairGramMatrix_apply {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R V) (f : LinearMap.BilinForm R V) (u v : I → V)
    (hunit : IsUnit (pairGramMatrix f u v)) (i : I) :
    basisRightOfIsUnitPairGramMatrix b f u v hunit i = v i :=
  basisLeftOfIsUnitPairGramMatrix_apply b f.flip v u _ i

/-- If `V` has a finite basis `b : Module.Basis I R V` and `pairGramMatrix f u v` is a unit,
then `u` is linearly independent and spans `V`. -/
theorem isBasis_left_of_isUnit_pairGramMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R V) (f : LinearMap.BilinForm R V) (u v : I → V)
    (hunit : IsUnit (pairGramMatrix f u v)) :
    LinearIndependent R u ∧ Submodule.span R (Set.range u) = ⊤ := by
  let bu := basisLeftOfIsUnitPairGramMatrix b f u v hunit
  have hcoe : (bu : I → V) = u := funext (basisLeftOfIsUnitPairGramMatrix_apply b f u v hunit)
  rw [← hcoe]
  exact ⟨bu.linearIndependent, bu.span_eq⟩

/-- If `V` has a finite basis `b : Module.Basis I R V` and `pairGramMatrix f u v` is a unit,
then `v` is linearly independent and spans `V`. -/
theorem isBasis_right_of_isUnit_pairGramMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R V) (f : LinearMap.BilinForm R V) (u v : I → V)
    (hunit : IsUnit (pairGramMatrix f u v)) :
    LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤ := by
  let bv := basisRightOfIsUnitPairGramMatrix b f u v hunit
  have hcoe : (bv : I → V) = v := funext (basisRightOfIsUnitPairGramMatrix_apply b f u v hunit)
  rw [← hcoe]
  exact ⟨bv.linearIndependent, bv.span_eq⟩

/-- Gram matrix basis criterion: if `V` has a finite basis `b : Module.Basis I R V` and
`pairGramMatrix f u v` is a unit, then both `u` and `v` are bases of `V`. -/
theorem isUnit_pairGramMatrix_basis {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R V) (f : LinearMap.BilinForm R V) (u v : I → V)
    (hunit : IsUnit (pairGramMatrix f u v)) :
    (LinearIndependent R u ∧ Submodule.span R (Set.range u) = ⊤) ∧
      (LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤) :=
  ⟨isBasis_left_of_isUnit_pairGramMatrix b f u v hunit,
    isBasis_right_of_isUnit_pairGramMatrix b f u v hunit⟩

/-- Index-flexible left Gram basis constructor: given a basis `b : Module.Basis J R V` with
`Fintype.card I = Fintype.card J` and `IsUnit (pairGramMatrix f u v)`, constructs a basis of
`V` indexed by `I` with underlying family `u`. -/
noncomputable def basisLeftOfIsUnitPairGramMatrixOfCardEq {I J : Type*} [Fintype I]
    [DecidableEq I] [Fintype J] (b : Module.Basis J R V)
    (hcard : Fintype.card I = Fintype.card J) (f : LinearMap.BilinForm R V) (u v : I → V)
    (hunit : IsUnit (pairGramMatrix f u v)) : Module.Basis I R V :=
  basisLeftOfIsUnitPairGramMatrix
    (b.reindex (Fintype.equivOfCardEq hcard).symm) f u v hunit

@[simp]
theorem basisLeftOfIsUnitPairGramMatrixOfCardEq_apply {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] (b : Module.Basis J R V) (hcard : Fintype.card I = Fintype.card J)
    (f : LinearMap.BilinForm R V) (u v : I → V) (hunit : IsUnit (pairGramMatrix f u v))
    (i : I) :
    basisLeftOfIsUnitPairGramMatrixOfCardEq b hcard f u v hunit i = u i :=
  basisLeftOfIsUnitPairGramMatrix_apply _ f u v hunit i

/-- Index-flexible right Gram basis constructor: given a basis `b : Module.Basis J R V` with
`Fintype.card I = Fintype.card J` and `IsUnit (pairGramMatrix f u v)`, constructs a basis of
`V` indexed by `I` with underlying family `v`. -/
noncomputable def basisRightOfIsUnitPairGramMatrixOfCardEq {I J : Type*} [Fintype I]
    [DecidableEq I] [Fintype J] (b : Module.Basis J R V)
    (hcard : Fintype.card I = Fintype.card J) (f : LinearMap.BilinForm R V) (u v : I → V)
    (hunit : IsUnit (pairGramMatrix f u v)) : Module.Basis I R V :=
  basisRightOfIsUnitPairGramMatrix
    (b.reindex (Fintype.equivOfCardEq hcard).symm) f u v hunit

@[simp]
theorem basisRightOfIsUnitPairGramMatrixOfCardEq_apply {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] (b : Module.Basis J R V) (hcard : Fintype.card I = Fintype.card J)
    (f : LinearMap.BilinForm R V) (u v : I → V) (hunit : IsUnit (pairGramMatrix f u v))
    (i : I) :
    basisRightOfIsUnitPairGramMatrixOfCardEq b hcard f u v hunit i = v i :=
  basisRightOfIsUnitPairGramMatrix_apply _ f u v hunit i

/-- Index-flexible Gram basis criterion: if `b : Module.Basis J R V` with
`Fintype.card I = Fintype.card J` and `IsUnit (pairGramMatrix f u v)`, then both `u` and `v`
are bases of `V`. -/
theorem isUnit_pairGramMatrix_basis_of_card_eq {I J : Type*} [Fintype I] [DecidableEq I]
    [Fintype J] (b : Module.Basis J R V) (hcard : Fintype.card I = Fintype.card J)
    (f : LinearMap.BilinForm R V) (u v : I → V) (hunit : IsUnit (pairGramMatrix f u v)) :
    (LinearIndependent R u ∧ Submodule.span R (Set.range u) = ⊤) ∧
      (LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤) :=
  isUnit_pairGramMatrix_basis (b.reindex (Fintype.equivOfCardEq hcard).symm) f u v hunit

/-- `Fin n` specialization of the Gram basis criterion for a free module of rank `n`. -/
theorem isUnit_pairGramMatrix_basis_fin {n : ℕ} (b : Module.Basis (Fin n) R V)
    (f : LinearMap.BilinForm R V) (u v : Fin n → V) (hunit : IsUnit (pairGramMatrix f u v)) :
    (LinearIndependent R u ∧ Submodule.span R (Set.range u) = ⊤) ∧
      (LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤) :=
  isUnit_pairGramMatrix_basis b f u v hunit

/-- Rank-`n` Gram basis criterion for an arbitrary finite index set `I` of cardinality `n`. -/
theorem isUnit_pairGramMatrix_basis_of_card_eq_fin {n : ℕ} {I : Type*} [Fintype I]
    [DecidableEq I] (b : Module.Basis (Fin n) R V) (hcard : Fintype.card I = n)
    (f : LinearMap.BilinForm R V) (u v : I → V) (hunit : IsUnit (pairGramMatrix f u v)) :
    (LinearIndependent R u ∧ Submodule.span R (Set.range u) = ⊤) ∧
      (LinearIndependent R v ∧ Submodule.span R (Set.range v) = ⊤) :=
  isUnit_pairGramMatrix_basis_of_card_eq b (hcard.trans (Fintype.card_fin n).symm) f u v hunit

private theorem bijective_of_isUnit_pairGramMatrix_basis {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R V) (f : LinearMap.BilinForm R V)
    (hunit : IsUnit (pairGramMatrix f b b)) : Function.Bijective f := by
  let G : Matrix I I R := pairGramMatrix f b b
  let G' : Matrix I I R := ↑(hunit.unit⁻¹)
  have hGG' : G * G' = 1 := hunit.unit.mul_inv
  have hG'G : G' * G = 1 := hunit.unit.inv_mul
  constructor
  · intro x y hxy
    have hcoeff : ∀ j, ∑ k : I, b.repr x k * G k j = ∑ k : I, b.repr y k * G k j := fun j ↦ by
      have h : f x (b j) = f y (b j) := congrArg (fun φ : V →ₗ[R] R ↦ φ (b j)) hxy
      rw [← b.sum_repr x, ← b.sum_repr y] at h
      simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul] at h
      simpa only [G, pairGramMatrix_apply] using h
    apply b.repr.injective
    ext i
    have hreconstruct : ∀ z : V,
        b.repr z i = ∑ j : I, (∑ k : I, b.repr z k * G k j) * G' j i := fun z ↦ by
      simp_rw [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      have hrow : ∀ k, ∑ j : I, b.repr z k * (G k j * G' j i) =
          b.repr z k * (G * G') k i := fun k ↦ by
        rw [Matrix.mul_apply, Finset.mul_sum]
      simp_rw [hrow, hGG', Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
    rw [hreconstruct x, hreconstruct y]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [hcoeff j]
  · intro φ
    refine ⟨∑ i : I, (∑ j : I, φ (b j) * G' j i) • b i, ?_⟩
    apply b.ext
    intro l
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    simp_rw [Finset.sum_mul, mul_assoc]
    rw [Finset.sum_comm]
    have hrow : ∀ j, ∑ i : I, φ (b j) * (G' j i * f (b i) (b l)) =
        φ (b j) * (G' * G) j l := fun j ↦ by
      rw [Matrix.mul_apply, Finset.mul_sum]
      rfl
    simp_rw [hrow, hG'G, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ite_true]

/-- A bilinear form `f` on a finitely generated free module `V` whose pair Gram matrix on some
pair of families `u, v` is a unit is perfect. -/
theorem isPerfectBilin_of_isUnit_pairGramMatrix {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R V) (f : LinearMap.BilinForm R V) (u v : I → V)
    (hunit : IsUnit (pairGramMatrix f u v)) : IsPerfectBilin f := by
  have hG : IsUnit (pairGramMatrix f b b) :=
    isUnit_pairGramMatrix_basis_self_of_isUnit_pairGramMatrix b f u v hunit
  have hGT : IsUnit (pairGramMatrix f.flip b b) := by
    rw [← pairGramMatrix_transpose, Matrix.isUnit_iff_isUnit_det, Matrix.det_transpose]
    exact (Matrix.isUnit_iff_isUnit_det _).mp hG
  exact ⟨bijective_of_isUnit_pairGramMatrix_basis b f hG,
    bijective_of_isUnit_pairGramMatrix_basis b f.flip hGT⟩

end PairGramMatrixBasis

end LinearMap.BilinForm

/-! ### Part 3: Group Algebra Dot Product and Orthogonal Complements -/

namespace MonoidAlgebra

section GroupDotBilin

variable (R : Type*) [CommSemiring R] (G : Type*) [Fintype G]

/-- The canonical dot-product bilinear form on `MonoidAlgebra R G` for a finite type `G`,
defined by `⟨a, b⟩ = ∑ g : G, a.coeff g * b.coeff g`. -/
noncomputable def groupDotBilin : LinearMap.BilinForm R (MonoidAlgebra R G) :=
  LinearMap.mk₂ R (fun a b ↦ ∑ g : G, a.coeff g * b.coeff g)
    (fun a₁ a₂ b ↦ by simp [add_mul, Finset.sum_add_distrib])
    (fun r a b ↦ by simp [mul_assoc, Finset.mul_sum])
    (fun a b₁ b₂ ↦ by simp [mul_add, Finset.sum_add_distrib])
    (fun r a b ↦ by simp [mul_left_comm, Finset.mul_sum])

@[simp, grind =]
theorem groupDotBilin_apply (a b : MonoidAlgebra R G) :
    groupDotBilin R G a b = ∑ g : G, a.coeff g * b.coeff g := by
  rfl

/-- The group algebra dot product is symmetric. -/
theorem groupDotBilin_symm (a b : MonoidAlgebra R G) :
    groupDotBilin R G a b = groupDotBilin R G b a := by
  simp only [groupDotBilin_apply, mul_comm]

@[simp]
theorem groupDotBilin_flip : LinearMap.flip (groupDotBilin R G) = groupDotBilin R G := by
  refine LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ ?_
  exact groupDotBilin_symm R G b a

/-- Evaluating `groupDotBilin R G` against a basis element `single g s` on the right extracts
the `g`-coefficient scaled by `s`. -/
theorem groupDotBilin_single_right (a : MonoidAlgebra R G) (g : G) (s : R) :
    groupDotBilin R G a (single g s) = a.coeff g * s := by
  classical
  simp only [groupDotBilin_apply, coeff_single, Finsupp.single_apply, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- Evaluating `groupDotBilin R G` against a basis element `single g r` on the left extracts
the `g`-coefficient scaled by `r`. -/
theorem groupDotBilin_single_left (g : G) (r : R) (b : MonoidAlgebra R G) :
    groupDotBilin R G (single g r) b = r * b.coeff g := by
  rw [groupDotBilin_symm, groupDotBilin_single_right, mul_comm]

/-- Dot product of two scaled group-element basis vectors in `MonoidAlgebra R G`. -/
theorem groupDotBilin_single_single [DecidableEq G] (u v : G) (r s : R) :
    groupDotBilin R G (single u r) (single v s) = if u = v then r * s else 0 := by
  rw [groupDotBilin_single_right, coeff_single, Finsupp.single_apply, ite_mul, zero_mul]

/-- Orthonormality of the canonical basis `{single g 1}` under `groupDotBilin R G`. -/
theorem groupDotBilin_single_one_single_one [DecidableEq G] (u v : G) :
    groupDotBilin R G (single u (1 : R)) (single v (1 : R)) = if u = v then (1 : R) else 0 := by
  rw [groupDotBilin_single_single, one_mul]

/-- The group algebra dot product is a perfect bilinear pairing. -/
theorem groupDotBilin_isPerfectBilin :
    LinearMap.BilinForm.IsPerfectBilin (groupDotBilin R G) := by
  have hbij : Function.Bijective (groupDotBilin R G) := by
    constructor
    · intro a b hab
      ext g
      have h := congrArg (fun φ : MonoidAlgebra R G →ₗ[R] R ↦ φ (single g (1 : R))) hab
      simpa only [groupDotBilin_single_right, mul_one] using h
    · intro φ
      refine ⟨∑ g : G, single g (φ (single g (1 : R))), ?_⟩
      ext g
      classical
      simp only [LinearMap.coe_comp, Function.comp_apply, lsingle_apply, map_sum,
        LinearMap.sum_apply, groupDotBilin_single_single, mul_one, Finset.sum_ite_eq',
        Finset.mem_univ, ite_true]
  rw [LinearMap.BilinForm.isPerfectBilin_iff, groupDotBilin_flip]
  exact ⟨hbij, hbij⟩

end GroupDotBilin

section GroupDotAntipode

variable {R : Type*} [CommSemiring R] {G : Type*} [Group G] [Fintype G]

/-- Antipode-trace identity: `⟨a, b⟩` equals the identity coefficient of `invLinearEquiv a * b`. -/
theorem groupDotBilin_eq_coeff_one_inv_mul (a b : MonoidAlgebra R G) :
    groupDotBilin R G a b = (invLinearEquiv R G a * b).coeff 1 := by
  have hsingle : ∀ (g : G) (r : R) (y : MonoidAlgebra R G),
      groupDotBilin R G (single g r) y = (invLinearEquiv R G (single g r) * y).coeff 1 := by
    intro g r y
    induction y using MonoidAlgebra.induction with
    | zero => simp
    | single_add h s z _ _ ih =>
      rw [map_add, mul_add, coeff_add, Finsupp.add_apply, ih, groupDotBilin_single_left,
        coeff_single, invLinearEquiv_single, single_mul_single, coeff_single]
      classical
      simp only [Finsupp.single_apply, mul_ite, mul_zero]
      have hiff : g⁻¹ * h = 1 ↔ h = g := by
        constructor
        · intro heq
          calc h = g * (g⁻¹ * h) := (mul_inv_cancel_left g h).symm
            _ = g * 1 := by rw [heq]
            _ = g := mul_one g
        · rintro rfl
          exact inv_mul_cancel _
      simp only [hiff, eq_comm]
  induction a using MonoidAlgebra.induction with
  | zero => simp
  | single_add g r x _ _ ih =>
    rw [map_add, LinearMap.add_apply, map_add, add_mul, coeff_add, Finsupp.add_apply, hsingle, ih]

/-- Antipode-trace identity: `⟨a, b⟩` equals the identity coefficient of `b * invLinearEquiv a`. -/
theorem groupDotBilin_eq_coeff_one_mul_inv (a b : MonoidAlgebra R G) :
    groupDotBilin R G a b = (b * invLinearEquiv R G a).coeff 1 := by
  rw [groupDotBilin_eq_coeff_one_inv_mul, coeff_one_mul_comm]

/-- Swapped antipode-trace identity: `⟨a, b⟩` equals `(invLinearEquiv b * a).coeff 1`. -/
theorem groupDotBilin_eq_coeff_one_inv_mul_swap (a b : MonoidAlgebra R G) :
    groupDotBilin R G a b = (invLinearEquiv R G b * a).coeff 1 := by
  rw [groupDotBilin_symm, groupDotBilin_eq_coeff_one_inv_mul]

/-- Swapped antipode-trace identity: `⟨a, b⟩` equals `(a * invLinearEquiv b).coeff 1`. -/
theorem groupDotBilin_eq_coeff_one_mul_inv_swap (a b : MonoidAlgebra R G) :
    groupDotBilin R G a b = (a * invLinearEquiv R G b).coeff 1 := by
  rw [groupDotBilin_symm, groupDotBilin_eq_coeff_one_mul_inv]

/-- Left multiplication by `x` is adjoint to left multiplication by `invLinearEquiv x` with
respect to `groupDotBilin`. -/
theorem groupDotBilin_mul_left (x a b : MonoidAlgebra R G) :
    groupDotBilin R G (x * a) b = groupDotBilin R G a (invLinearEquiv R G x * b) := by
  rw [groupDotBilin_eq_coeff_one_inv_mul, invLinearEquiv_mul, mul_assoc,
    ← groupDotBilin_eq_coeff_one_inv_mul]

/-- Right multiplication by `x` is adjoint to right multiplication by `invLinearEquiv x` with
respect to `groupDotBilin`. -/
theorem groupDotBilin_mul_right (a x b : MonoidAlgebra R G) :
    groupDotBilin R G (a * x) b = groupDotBilin R G a (b * invLinearEquiv R G x) := by
  rw [groupDotBilin_eq_coeff_one_mul_inv, invLinearEquiv_mul, ← mul_assoc,
    ← groupDotBilin_eq_coeff_one_mul_inv]

/-- Left `G`-invariance of the group algebra dot product. -/
theorem groupDotBilin_mul_single_left_right (g : G) (a b : MonoidAlgebra R G) :
    groupDotBilin R G (single g (1 : R) * a) (single g (1 : R) * b) = groupDotBilin R G a b := by
  rw [groupDotBilin_mul_left, invLinearEquiv_single, ← mul_assoc, single_mul_single,
    inv_mul_cancel, one_mul, ← one_def, one_mul]

/-- Right `G`-invariance of the group algebra dot product. -/
theorem groupDotBilin_mul_single_right_right (g : G) (a b : MonoidAlgebra R G) :
    groupDotBilin R G (a * single g (1 : R)) (b * single g (1 : R)) = groupDotBilin R G a b := by
  rw [groupDotBilin_mul_right, invLinearEquiv_single, mul_assoc, single_mul_single,
    mul_inv_cancel, one_mul, ← one_def, mul_one]

/-- Inversion invariance of the group algebra dot product. -/
theorem groupDotBilin_invLinearEquiv (a b : MonoidAlgebra R G) :
    groupDotBilin R G (invLinearEquiv R G a) (invLinearEquiv R G b) = groupDotBilin R G a b := by
  simp only [groupDotBilin_apply, coeff_invLinearEquiv]
  exact Equiv.sum_comp (Equiv.inv G) (fun g ↦ a.coeff g * b.coeff g)

end GroupDotAntipode

section GroupDotOrth

variable (R : Type*) [CommSemiring R] {G : Type*} [Fintype G]

/-- The orthogonal complement of a subset `S ⊆ MonoidAlgebra R G` with respect to the group
algebra dot product `groupDotBilin R G`. -/
noncomputable def groupDotOrth (S : Set (MonoidAlgebra R G)) :
    Submodule R (MonoidAlgebra R G) where
  carrier := {a | ∀ v ∈ S, groupDotBilin R G a v = 0}
  zero_mem' v _ := by simp
  add_mem' ha hb v hv := by simp [ha v hv, hb v hv]
  smul_mem' c a ha v hv := by simp [ha v hv]

/-- Definitional carrier expansion of `groupDotOrth`. -/
theorem groupDotOrth_def (S : Set (MonoidAlgebra R G)) :
    (groupDotOrth R S : Set (MonoidAlgebra R G)) =
      {a | ∀ v ∈ S, groupDotBilin R G a v = 0} := by
  rfl

@[simp, grind =]
theorem mem_groupDotOrth_iff (S : Set (MonoidAlgebra R G)) (a : MonoidAlgebra R G) :
    a ∈ groupDotOrth R S ↔ ∀ v ∈ S, groupDotBilin R G a v = 0 := Iff.rfl

/-- Taking the orthogonal complement with respect to `groupDotBilin` is order-reversing. -/
theorem groupDotOrth_anti {S T : Set (MonoidAlgebra R G)} (h : S ⊆ T) :
    groupDotOrth R T ≤ groupDotOrth R S :=
  fun _ ha v hv ↦ ha v (h hv)

/-- The orthogonal complement of a subset equals the orthogonal complement of its `R`-span. -/
theorem groupDotOrth_span (S : Set (MonoidAlgebra R G)) :
    groupDotOrth R (Submodule.span R S : Set (MonoidAlgebra R G)) = groupDotOrth R S := by
  refine le_antisymm (groupDotOrth_anti R Submodule.subset_span) fun a ha v hv ↦ ?_
  induction hv using Submodule.span_induction with
  | mem x hx => exact ha x hx
  | zero => simp
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | smul r x _ hx => rw [map_smul, hx, smul_zero]

/-- On a submodule `W`, `groupDotOrth R (W : Set _)` coincides with
`(groupDotBilin R G).orthogonal W`. -/
theorem groupDotOrth_coe_submodule (W : Submodule R (MonoidAlgebra R G)) :
    groupDotOrth R (W : Set (MonoidAlgebra R G)) = (groupDotBilin R G).orthogonal W := by
  ext a
  simp only [mem_groupDotOrth_iff, SetLike.mem_coe, LinearMap.BilinForm.mem_orthogonal_iff]
  constructor
  · intro h w hw
    rw [groupDotBilin_symm]
    exact h w hw
  · intro h w hw
    rw [groupDotBilin_symm]
    exact h w hw

end GroupDotOrth

end MonoidAlgebra

end
