module

public import PaperLib.LinearAlgebra.NoncommMatrix.Basic
public import Mathlib.LinearAlgebra.Basis.Defs

/-!
# Coordinate Module Equivalence, Homomorphism Matrices, and Active Basis Actions

This module connects finite free left modules over arbitrary noncommutative semirings (equipped
with `Module.Basis`) to the column-by-row and row-by-column matrix algebra of
`PaperLib.LinearAlgebra.NoncommMatrix.Basic`. It establishes the coordinate linear equivalence,
column-by-row and row-by-column homomorphism matrices (including semilinear maps), the additive
isomorphisms `(V →ₗ[A] W) ≃+ Matrix`, composition laws, basis transition matrices, automorphism
group isomorphisms with `Matrix.CrGL` and `Matrix.RcGL`, and active basis actions.

## Main declarations

- `Module.Basis.coordLinearEquiv`, `Module.Basis.homCrMatrix`, `Module.Basis.homRcMatrix`,
  `Module.Basis.semilinearCrMatrix`, `Module.Basis.semilinearRcMatrix`: coordinate linear
  equivalence and homomorphism / semilinear matrices with evaluation and transpose APIs.
- `Matrix.vecCrMulLinearMap`, `Matrix.vecRcMulLinearMap`, `Module.Basis.homOfCrMatrix`,
  `Module.Basis.homOfRcMatrix`, `Module.Basis.homCrMatrixAddEquiv`,
  `Module.Basis.homRcMatrixAddEquiv`, `Module.Basis.homCrMatrix_comp`,
  `Module.Basis.homRcMatrix_comp`: matrix-generated maps, additive equivalences, and composition.
- `Module.Basis.basisCrTransitionMatrix`, `Module.Basis.basisRcTransitionMatrix`,
  `Module.Basis.autOfCrGL`, `Module.Basis.autOfRcGL`, `Module.Basis.autEquivCrGLOp`,
  `Module.Basis.autEquivCrGL`, `Module.Basis.autEquivRcGLOp`, `Module.Basis.autEquivRcGL`,
  `Matrix.vecCrMulLinearEquiv`, `Matrix.vecRcMulLinearEquiv`, `Module.Basis.basisCrAction`,
  `Module.Basis.basisRcAction`: transition matrices, automorphism groups, and active basis actions.
-/

@[expose] public section

namespace Module.Basis

/-! ### Coordinate linear equivalence and homomorphism matrices -/

section CoordEquiv

variable {ι A V : Type*} [Fintype ι] [Semiring A] [AddCommMonoid V] [Module A V]

/-- Canonical coordinate `A`-linear equivalence `V ≃ₗ[A] (ι → A)` associated to a finite basis
`e : Module.Basis ι A V`. -/
noncomputable def coordLinearEquiv (e : Module.Basis ι A V) : V ≃ₗ[A] (ι → A) := e.equivFun

@[simp, grind =] theorem coordLinearEquiv_apply (e : Module.Basis ι A V) (x : V) (i : ι) :
    e.coordLinearEquiv x i = e.repr x i := rfl

@[simp, grind =] theorem coordLinearEquiv_symm_apply (e : Module.Basis ι A V) (v : ι → A) :
    e.coordLinearEquiv.symm v = Matrix.leftColVecComb v e := by
  rw [coordLinearEquiv, Module.Basis.equivFun_symm_apply, Matrix.leftColVecComb_def]

/-- Expanding `x : V` in basis `e` via `Matrix.leftColVecComb` recovers `x`. -/
theorem leftColVecComb_coordLinearEquiv (e : Module.Basis ι A V) (x : V) :
    Matrix.leftColVecComb (e.coordLinearEquiv x) e = x := by
  rw [← coordLinearEquiv_symm_apply, e.coordLinearEquiv.symm_apply_apply]

/-- Expanding `x : V` in basis `e` via `Matrix.leftRowVecComb` recovers `x`. -/
theorem leftRowVecComb_coordLinearEquiv (e : Module.Basis ι A V) (x : V) :
    Matrix.leftRowVecComb (e.coordLinearEquiv x) e = x := by
  rw [Matrix.leftRowVecComb_eq_leftColVecComb, leftColVecComb_coordLinearEquiv]

@[simp] theorem coordLinearEquiv_leftColVecComb (e : Module.Basis ι A V) (v : ι → A) :
    e.coordLinearEquiv (Matrix.leftColVecComb v e) = v := by
  rw [← coordLinearEquiv_symm_apply, e.coordLinearEquiv.apply_symm_apply]

@[simp] theorem coordLinearEquiv_leftRowVecComb (e : Module.Basis ι A V) (v : ι → A) :
    e.coordLinearEquiv (Matrix.leftRowVecComb v e) = v := by
  rw [Matrix.leftRowVecComb_eq_leftColVecComb, coordLinearEquiv_leftColVecComb]

/-- Coordinates `v` represent `x` in basis `e` if and only if `Matrix.leftColVecComb v e = x`. -/
theorem eq_coordLinearEquiv_iff (e : Module.Basis ι A V) (v : ι → A) (x : V) :
    v = e.coordLinearEquiv x ↔ Matrix.leftColVecComb v e = x := by
  rw [← coordLinearEquiv_symm_apply, LinearEquiv.symm_apply_eq, eq_comm]

/-- Left linear combination against a basis `e` is injective in the coordinates
(column convention). -/
theorem leftColVecComb_inj (e : Module.Basis ι A V) {v w : ι → A}
    (h : Matrix.leftColVecComb v e = Matrix.leftColVecComb w e) : v = w := by
  simpa only [coordLinearEquiv_leftColVecComb] using congrArg e.coordLinearEquiv h

/-- Left linear combination against a basis `e` is injective in the coordinates
(row convention). -/
theorem leftRowVecComb_inj (e : Module.Basis ι A V) {v w : ι → A}
    (h : Matrix.leftRowVecComb v e = Matrix.leftRowVecComb w e) : v = w :=
  e.leftColVecComb_inj (by simpa only [Matrix.leftRowVecComb_eq_leftColVecComb] using h)

/-- Left column-by-row matrix action on a basis `e` is injective in the matrix. -/
theorem basisCrMul_inj {ι₁ : Type*} (e : Module.Basis ι A V) {a b : Matrix ι ι₁ A}
    (h : Matrix.basisCrMul a e = Matrix.basisCrMul b e) : a = b := by
  ext j i; have hi := congrFun h i
  simp only [Matrix.basisCrMul_apply, ← Matrix.leftColVecComb_def] at hi
  exact congrFun (e.leftColVecComb_inj hi) j

/-- Left row-by-column matrix action on a basis `e` is injective in the matrix. -/
theorem basisRcMul_inj {ι₁ : Type*} (e : Module.Basis ι A V) {a b : Matrix ι₁ ι A}
    (h : Matrix.basisRcMul a e = Matrix.basisRcMul b e) : a = b := by
  apply Matrix.transpose_injective; apply e.basisCrMul_inj
  simpa only [Matrix.basisCrMul_transpose] using h

end CoordEquiv

section HomMatrix

open Matrix

variable {ι₁ ι₂ A V W : Type*} [Semiring A]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]

/-- Column-by-row matrix of `f : V →ₗ[A] W` in bases `e₁`, `e₂`:
entry `(j, i)` is `e₂.repr (f (e₁ i)) j`. -/
noncomputable def homCrMatrix (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (f : V →ₗ[A] W) : Matrix ι₂ ι₁ A := Matrix.of fun j i ↦ e₂.repr (f (e₁ i)) j

/-- Row-by-column matrix of `f : V →ₗ[A] W` in bases `e₁`, `e₂`:
entry `(i, j)` is `e₂.repr (f (e₁ i)) j`. -/
noncomputable def homRcMatrix (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (f : V →ₗ[A] W) : Matrix ι₁ ι₂ A := Matrix.of fun i j ↦ e₂.repr (f (e₁ i)) j

@[simp, grind =] theorem homCrMatrix_apply (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (f : V →ₗ[A] W) (j : ι₂) (i : ι₁) : e₁.homCrMatrix e₂ f j i = e₂.repr (f (e₁ i)) j := rfl

@[simp, grind =] theorem homRcMatrix_apply (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (f : V →ₗ[A] W) (i : ι₁) (j : ι₂) : e₁.homRcMatrix e₂ f i j = e₂.repr (f (e₁ i)) j := rfl

/-- Transposing the column-by-row homomorphism matrix yields the row-by-column matrix. -/
theorem transpose_homCrMatrix (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (f : V →ₗ[A] W) : (e₁.homCrMatrix e₂ f)ᵀ = e₁.homRcMatrix e₂ f := rfl

/-- Transposing the row-by-column homomorphism matrix yields the column-by-row matrix. -/
theorem transpose_homRcMatrix (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (f : V →ₗ[A] W) : (e₁.homRcMatrix e₂ f)ᵀ = e₁.homCrMatrix e₂ f := rfl

/-- Acting on `e₂` by `e₁.homCrMatrix e₂ f` yields the image basis family `f ∘ e₁`. -/
theorem basisCrMul_homCrMatrix [Fintype ι₂] (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (f : V →ₗ[A] W) : Matrix.basisCrMul (e₁.homCrMatrix e₂ f) e₂ = f ∘ e₁ := by
  ext i; rw [Matrix.basisCrMul_apply, Function.comp_apply]
  simpa only [homCrMatrix_apply] using e₂.sum_repr (f (e₁ i))

/-- Acting on `e₂` by `e₁.homRcMatrix e₂ f` yields the image basis family `f ∘ e₁`. -/
theorem basisRcMul_homRcMatrix [Fintype ι₂] (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (f : V →ₗ[A] W) : Matrix.basisRcMul (e₁.homRcMatrix e₂ f) e₂ = f ∘ e₁ := by
  rw [← Matrix.basisCrMul_transpose, transpose_homRcMatrix, basisCrMul_homCrMatrix]

/-- Applying `f` to `Matrix.leftColVecComb v e₁` transforms coordinates on the right by
`e₁.homCrMatrix e₂ f`. -/
theorem apply_leftColVecComb_eq_homCrMatrix [Fintype ι₁] [Fintype ι₂]
    (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W) (f : V →ₗ[A] W) (v : ι₁ → A) :
    f (Matrix.leftColVecComb v e₁) =
      Matrix.leftColVecComb (Matrix.vecCrMul v (e₁.homCrMatrix e₂ f)) e₂ := by
  rw [← Matrix.leftColVecComb_basisCrMul, basisCrMul_homCrMatrix,
    Matrix.leftColVecComb_def, Matrix.leftColVecComb_def, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ map_smul f (v i) (e₁ i)

/-- Applying `f` to `Matrix.leftRowVecComb v e₁` transforms coordinates on the right by
`e₁.homRcMatrix e₂ f`. -/
theorem apply_leftRowVecComb_eq_homRcMatrix [Fintype ι₁] [Fintype ι₂]
    (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W) (f : V →ₗ[A] W) (v : ι₁ → A) :
    f (Matrix.leftRowVecComb v e₁) =
      Matrix.leftRowVecComb (Matrix.vecRcMul v (e₁.homRcMatrix e₂ f)) e₂ := by
  rw [Matrix.leftRowVecComb_eq_leftColVecComb, Matrix.leftRowVecComb_eq_leftColVecComb,
    ← Matrix.vecCrMul_transpose, transpose_homRcMatrix]
  exact apply_leftColVecComb_eq_homCrMatrix e₁ e₂ f v

/-- Coordinate formula `e₂.coordLinearEquiv (f x) = vecCrMul (e₁.coordLinearEquiv x) M` in the
column-by-row convention. -/
theorem coordLinearEquiv_apply_eq_vecCrMul_homCrMatrix [Fintype ι₁] [Fintype ι₂]
    (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W) (f : V →ₗ[A] W) (x : V) :
    e₂.coordLinearEquiv (f x) =
      Matrix.vecCrMul (e₁.coordLinearEquiv x) (e₁.homCrMatrix e₂ f) := by
  have hx := apply_leftColVecComb_eq_homCrMatrix e₁ e₂ f (e₁.coordLinearEquiv x)
  rw [leftColVecComb_coordLinearEquiv] at hx; rw [hx, coordLinearEquiv_leftColVecComb]

/-- Coordinate formula `e₂.coordLinearEquiv (f x) = vecRcMul (e₁.coordLinearEquiv x) M` in the
row-by-column convention. -/
theorem coordLinearEquiv_apply_eq_vecRcMul_homRcMatrix [Fintype ι₁] [Fintype ι₂]
    (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W) (f : V →ₗ[A] W) (x : V) :
    e₂.coordLinearEquiv (f x) =
      Matrix.vecRcMul (e₁.coordLinearEquiv x) (e₁.homRcMatrix e₂ f) := by
  rw [← Matrix.vecCrMul_transpose, transpose_homRcMatrix]
  exact coordLinearEquiv_apply_eq_vecCrMul_homCrMatrix e₁ e₂ f x

end HomMatrix

section SemilinearMatrix

variable {ι₁ ι₂ A₁ A₂ V₁ V₂ : Type*} [Semiring A₁] [Semiring A₂]
  [AddCommMonoid V₁] [Module A₁ V₁] [AddCommMonoid V₂] [Module A₂ V₂] {σ : A₁ →+* A₂}

/-- Column-by-row matrix of a `σ`-semilinear map `f : V₁ →ₛₗ[σ] V₂` in bases `e₁`, `e₂`. -/
noncomputable def semilinearCrMatrix (e₁ : Module.Basis ι₁ A₁ V₁) (e₂ : Module.Basis ι₂ A₂ V₂)
    (f : V₁ →ₛₗ[σ] V₂) : Matrix ι₂ ι₁ A₂ := Matrix.of fun j i ↦ e₂.repr (f (e₁ i)) j

/-- Row-by-column matrix of a `σ`-semilinear map `f : V₁ →ₛₗ[σ] V₂` in bases `e₁`, `e₂`. -/
noncomputable def semilinearRcMatrix (e₁ : Module.Basis ι₁ A₁ V₁) (e₂ : Module.Basis ι₂ A₂ V₂)
    (f : V₁ →ₛₗ[σ] V₂) : Matrix ι₁ ι₂ A₂ := Matrix.of fun i j ↦ e₂.repr (f (e₁ i)) j

@[simp, grind =] theorem semilinearCrMatrix_apply (e₁ : Module.Basis ι₁ A₁ V₁)
    (e₂ : Module.Basis ι₂ A₂ V₂) (f : V₁ →ₛₗ[σ] V₂) (j : ι₂) (i : ι₁) :
    e₁.semilinearCrMatrix e₂ f j i = e₂.repr (f (e₁ i)) j := rfl

@[simp, grind =] theorem semilinearRcMatrix_apply (e₁ : Module.Basis ι₁ A₁ V₁)
    (e₂ : Module.Basis ι₂ A₂ V₂) (f : V₁ →ₛₗ[σ] V₂) (i : ι₁) (j : ι₂) :
    e₁.semilinearRcMatrix e₂ f i j = e₂.repr (f (e₁ i)) j := rfl

/-- Applying a `σ`-semilinear map `f` to `Matrix.leftColVecComb v e₁` applies `σ` to coordinates
and multiplies on the right by `e₁.semilinearCrMatrix e₂ f`. -/
theorem semilinear_apply_leftColVecComb_eq [Fintype ι₁] [Fintype ι₂]
    (e₁ : Module.Basis ι₁ A₁ V₁) (e₂ : Module.Basis ι₂ A₂ V₂) (f : V₁ →ₛₗ[σ] V₂) (v : ι₁ → A₁) :
    f (Matrix.leftColVecComb v e₁) =
      Matrix.leftColVecComb (Matrix.vecCrMul (σ ∘ v) (e₁.semilinearCrMatrix e₂ f)) e₂ := by
  rw [← Matrix.leftColVecComb_basisCrMul, Matrix.leftColVecComb_def, Matrix.leftColVecComb_def,
    map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smulₛₗ, Matrix.basisCrMul_apply, Function.comp_apply]; congr 1
  simpa only [semilinearCrMatrix_apply] using (e₂.sum_repr (f (e₁ i))).symm

/-- Applying a `σ`-semilinear map `f` to `Matrix.leftRowVecComb v e₁` applies `σ` to coordinates
and multiplies on the right by `e₁.semilinearRcMatrix e₂ f`. -/
theorem semilinear_apply_leftRowVecComb_eq [Fintype ι₁] [Fintype ι₂]
    (e₁ : Module.Basis ι₁ A₁ V₁) (e₂ : Module.Basis ι₂ A₂ V₂) (f : V₁ →ₛₗ[σ] V₂) (v : ι₁ → A₁) :
    f (Matrix.leftRowVecComb v e₁) =
      Matrix.leftRowVecComb (Matrix.vecRcMul (σ ∘ v) (e₁.semilinearRcMatrix e₂ f)) e₂ := by
  rw [Matrix.leftRowVecComb_eq_leftColVecComb, Matrix.leftRowVecComb_eq_leftColVecComb,
    ← Matrix.vecCrMul_transpose]
  exact semilinear_apply_leftColVecComb_eq e₁ e₂ f v

end SemilinearMatrix

end Module.Basis

/-! ### Matrix-generated linear maps, additive equivalences, and composition laws -/

namespace Matrix

section VecMulLinearMap

variable {ι₁ ι₂ A : Type*} [Fintype ι₁] [Semiring A]

/-- Right multiplication `v ↦ Matrix.vecCrMul v a` as an `A`-linear map. -/
def vecCrMulLinearMap (a : Matrix ι₂ ι₁ A) : (ι₁ → A) →ₗ[A] (ι₂ → A) where
  toFun v := vecCrMul v a
  map_add' v w := add_vecCrMul v w a
  map_smul' r v := smul_vecCrMul r v a

/-- Right multiplication `v ↦ Matrix.vecRcMul v a` as an `A`-linear map. -/
def vecRcMulLinearMap (a : Matrix ι₁ ι₂ A) : (ι₁ → A) →ₗ[A] (ι₂ → A) where
  toFun v := vecRcMul v a
  map_add' v w := add_vecRcMul v w a
  map_smul' r v := smul_vecRcMul r v a

@[simp] theorem vecCrMulLinearMap_apply (a : Matrix ι₂ ι₁ A) (v : ι₁ → A) :
    vecCrMulLinearMap a v = vecCrMul v a := rfl

@[simp] theorem vecRcMulLinearMap_apply (a : Matrix ι₁ ι₂ A) (v : ι₁ → A) :
    vecRcMulLinearMap a v = vecRcMul v a := rfl

/-- Two column-by-row matrices agree iff they induce the same right action on coordinates. -/
theorem vecCrMul_ext_iff {a b : Matrix ι₂ ι₁ A} :
    (∀ v : ι₁ → A, vecCrMul v a = vecCrMul v b) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  classical
  ext j i; simpa only [single_vecCrMul, one_mul] using congrFun (h (Pi.single i 1)) j

/-- Two row-by-column matrices agree iff they induce the same right action on coordinates. -/
theorem vecRcMul_ext_iff {a b : Matrix ι₁ ι₂ A} :
    (∀ v : ι₁ → A, vecRcMul v a = vecRcMul v b) ↔ a = b := by
  refine ⟨fun h ↦ ?_, fun h _ ↦ h ▸ rfl⟩
  classical
  ext i j; simpa only [single_vecRcMul, one_mul] using congrFun (h (Pi.single i 1)) j

end VecMulLinearMap

end Matrix

namespace Module.Basis

section HomOfMatrix

open Matrix

variable {ι₁ ι₂ A V W : Type*} [Fintype ι₁] [Fintype ι₂] [Semiring A]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]

/-- The `A`-linear map `V →ₗ[A] W` determined by a column-by-row matrix `a : Matrix ι₂ ι₁ A`. -/
noncomputable def homOfCrMatrix (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (a : Matrix ι₂ ι₁ A) : V →ₗ[A] W :=
  e₂.coordLinearEquiv.symm.toLinearMap.comp
    ((Matrix.vecCrMulLinearMap a).comp e₁.coordLinearEquiv.toLinearMap)

/-- The `A`-linear map `V →ₗ[A] W` determined by a row-by-column matrix `a : Matrix ι₁ ι₂ A`. -/
noncomputable def homOfRcMatrix (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (a : Matrix ι₁ ι₂ A) : V →ₗ[A] W :=
  e₂.coordLinearEquiv.symm.toLinearMap.comp
    ((Matrix.vecRcMulLinearMap a).comp e₁.coordLinearEquiv.toLinearMap)

@[simp] theorem homOfCrMatrix_apply (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (a : Matrix ι₂ ι₁ A) (x : V) :
    e₁.homOfCrMatrix e₂ a x =
      Matrix.leftColVecComb (Matrix.vecCrMul (e₁.coordLinearEquiv x) a) e₂ := by
  simp [homOfCrMatrix]

@[simp] theorem homOfRcMatrix_apply (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (a : Matrix ι₁ ι₂ A) (x : V) :
    e₁.homOfRcMatrix e₂ a x =
      Matrix.leftRowVecComb (Matrix.vecRcMul (e₁.coordLinearEquiv x) a) e₂ := by
  rw [Matrix.leftRowVecComb_eq_leftColVecComb]; simp [homOfRcMatrix]

/-- Transpose duality between `homOfCrMatrix` and `homOfRcMatrix`. -/
theorem homOfCrMatrix_transpose (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (a : Matrix ι₁ ι₂ A) : e₁.homOfCrMatrix e₂ aᵀ = e₁.homOfRcMatrix e₂ a := by
  ext x; simp [Matrix.leftRowVecComb_eq_leftColVecComb]

/-- Transpose duality between `homOfRcMatrix` and `homOfCrMatrix`. -/
theorem homOfRcMatrix_transpose (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (a : Matrix ι₂ ι₁ A) : e₁.homOfRcMatrix e₂ aᵀ = e₁.homOfCrMatrix e₂ a := by
  rw [← homOfCrMatrix_transpose, Matrix.transpose_transpose]

theorem homOfCrMatrix_basis (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (a : Matrix ι₂ ι₁ A) (i : ι₁) :
    e₁.homOfCrMatrix e₂ a (e₁ i) = Matrix.basisCrMul a e₂ i := by
  classical
  rw [homOfCrMatrix_apply, ← Matrix.leftColVecComb_basisCrMul, Matrix.leftColVecComb_def]
  refine (Finset.sum_eq_single i (fun k _ hk ↦ ?_) (by simp)).trans ?_
  · simp [coordLinearEquiv_apply, Ne.symm hk]
  · simp [coordLinearEquiv_apply]

theorem homOfRcMatrix_basis (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (a : Matrix ι₁ ι₂ A) (i : ι₁) :
    e₁.homOfRcMatrix e₂ a (e₁ i) = Matrix.basisRcMul a e₂ i := by
  rw [← homOfCrMatrix_transpose, homOfCrMatrix_basis, Matrix.basisCrMul_transpose]

@[simp] theorem homOfCrMatrix_homCrMatrix (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (f : V →ₗ[A] W) : e₁.homOfCrMatrix e₂ (e₁.homCrMatrix e₂ f) = f :=
  e₁.ext fun i ↦ by rw [homOfCrMatrix_basis, basisCrMul_homCrMatrix, Function.comp_apply]

@[simp] theorem homCrMatrix_homOfCrMatrix (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (a : Matrix ι₂ ι₁ A) : e₁.homCrMatrix e₂ (e₁.homOfCrMatrix e₂ a) = a :=
  e₂.basisCrMul_inj (funext fun i ↦ by
    rw [basisCrMul_homCrMatrix, Function.comp_apply, homOfCrMatrix_basis])

@[simp] theorem homOfRcMatrix_homRcMatrix (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (f : V →ₗ[A] W) : e₁.homOfRcMatrix e₂ (e₁.homRcMatrix e₂ f) = f := by
  rw [← homOfCrMatrix_transpose, transpose_homRcMatrix, homOfCrMatrix_homCrMatrix]

@[simp] theorem homRcMatrix_homOfRcMatrix (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (a : Matrix ι₁ ι₂ A) : e₁.homRcMatrix e₂ (e₁.homOfRcMatrix e₂ a) = a :=
  Matrix.transpose_injective (by
    rw [transpose_homRcMatrix, ← homOfCrMatrix_transpose, homCrMatrix_homOfCrMatrix])

/-- Canonical additive equivalence `(V →ₗ[A] W) ≃+ Matrix ι₂ ι₁ A` in the column-by-row
convention. -/
@[simps] noncomputable def homCrMatrixAddEquiv (e₁ : Module.Basis ι₁ A V)
    (e₂ : Module.Basis ι₂ A W) : (V →ₗ[A] W) ≃+ Matrix ι₂ ι₁ A where
  toFun := e₁.homCrMatrix e₂
  invFun := e₁.homOfCrMatrix e₂
  left_inv := homOfCrMatrix_homCrMatrix e₁ e₂
  right_inv := homCrMatrix_homOfCrMatrix e₁ e₂
  map_add' f g := by ext j i; simp

/-- Canonical additive equivalence `(V →ₗ[A] W) ≃+ Matrix ι₁ ι₂ A` in the row-by-column
convention. -/
@[simps] noncomputable def homRcMatrixAddEquiv (e₁ : Module.Basis ι₁ A V)
    (e₂ : Module.Basis ι₂ A W) : (V →ₗ[A] W) ≃+ Matrix ι₁ ι₂ A where
  toFun := e₁.homRcMatrix e₂
  invFun := e₁.homOfRcMatrix e₂
  left_inv := homOfRcMatrix_homRcMatrix e₁ e₂
  right_inv := homRcMatrix_homOfRcMatrix e₁ e₂
  map_add' f g := by ext i j; simp

end HomOfMatrix

section ExistsUniqueHom

variable {ι₁ ι₂ A V W : Type*} [Finite ι₁] [Finite ι₂] [Semiring A]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]

/-- Existence and uniqueness of an `A`-linear map with prescribed column-by-row matrix `a`. -/
theorem existsUnique_hom_of_crMatrix (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (a : Matrix ι₂ ι₁ A) : ∃! f : V →ₗ[A] W, e₁.homCrMatrix e₂ f = a := by
  have := Fintype.ofFinite ι₁; have := Fintype.ofFinite ι₂
  exact ⟨e₁.homOfCrMatrix e₂ a, homCrMatrix_homOfCrMatrix e₁ e₂ a,
    fun f hf ↦ by rw [← hf, homOfCrMatrix_homCrMatrix]⟩

/-- Existence and uniqueness of an `A`-linear map with prescribed row-by-column matrix `a`. -/
theorem existsUnique_hom_of_rcMatrix (e₁ : Module.Basis ι₁ A V) (e₂ : Module.Basis ι₂ A W)
    (a : Matrix ι₁ ι₂ A) : ∃! f : V →ₗ[A] W, e₁.homRcMatrix e₂ f = a := by
  have := Fintype.ofFinite ι₁; have := Fintype.ofFinite ι₂
  exact ⟨e₁.homOfRcMatrix e₂ a, homRcMatrix_homOfRcMatrix e₁ e₂ a,
    fun f hf ↦ by rw [← hf, homOfRcMatrix_homRcMatrix]⟩

end ExistsUniqueHom

section Composition

open Matrix

variable {A : Type*} [Semiring A]

/-- The column-by-row matrix of the identity map with respect to the same basis `e` is `1`. -/
@[simp] theorem homCrMatrix_id {ι V : Type*} [DecidableEq ι] [AddCommMonoid V] [Module A V]
    (e : Module.Basis ι A V) : e.homCrMatrix e LinearMap.id = 1 := by
  ext j i; simp [Matrix.one_apply, Finsupp.single_apply, eq_comm]

/-- The row-by-column matrix of the identity map with respect to the same basis `e` is `1`. -/
@[simp] theorem homRcMatrix_id {ι V : Type*} [DecidableEq ι] [AddCommMonoid V] [Module A V]
    (e : Module.Basis ι A V) : e.homRcMatrix e LinearMap.id = 1 := by
  rw [← transpose_homCrMatrix, homCrMatrix_id, Matrix.transpose_one]

/-- Composition law in the column-by-row convention:
`e₁.homCrMatrix e₃ (g.comp f) = (e₁.homCrMatrix e₂ f).crMul (e₂.homCrMatrix e₃ g)`. -/
theorem homCrMatrix_comp {ι₁ ι₂ ι₃ V₁ V₂ V₃ : Type*} [Fintype ι₂] [Finite ι₃]
    [AddCommMonoid V₁] [Module A V₁] [AddCommMonoid V₂] [Module A V₂]
    [AddCommMonoid V₃] [Module A V₃]
    (e₁ : Module.Basis ι₁ A V₁) (e₂ : Module.Basis ι₂ A V₂) (e₃ : Module.Basis ι₃ A V₃)
    (f : V₁ →ₗ[A] V₂) (g : V₂ →ₗ[A] V₃) :
    e₁.homCrMatrix e₃ (g.comp f) = (e₁.homCrMatrix e₂ f).crMul (e₂.homCrMatrix e₃ g) := by
  have := Fintype.ofFinite ι₃
  apply e₃.basisCrMul_inj
  rw [basisCrMul_homCrMatrix, ← Matrix.basisCrMul_basisCrMul, basisCrMul_homCrMatrix]
  ext i; rw [Function.comp_apply, LinearMap.comp_apply, Matrix.basisCrMul_apply]
  have hf := congrFun (basisCrMul_homCrMatrix e₁ e₂ f) i
  rw [Function.comp_apply, Matrix.basisCrMul_apply] at hf; rw [← hf, map_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, Function.comp_apply]

/-- Composition law in the row-by-column convention:
`e₁.homRcMatrix e₃ (g.comp f) = (e₁.homRcMatrix e₂ f).rcMul (e₂.homRcMatrix e₃ g)`. -/
theorem homRcMatrix_comp {ι₁ ι₂ ι₃ V₁ V₂ V₃ : Type*} [Fintype ι₂] [Finite ι₃]
    [AddCommMonoid V₁] [Module A V₁] [AddCommMonoid V₂] [Module A V₂]
    [AddCommMonoid V₃] [Module A V₃]
    (e₁ : Module.Basis ι₁ A V₁) (e₂ : Module.Basis ι₂ A V₂) (e₃ : Module.Basis ι₃ A V₃)
    (f : V₁ →ₗ[A] V₂) (g : V₂ →ₗ[A] V₃) :
    e₁.homRcMatrix e₃ (g.comp f) = (e₁.homRcMatrix e₂ f).rcMul (e₂.homRcMatrix e₃ g) := by
  apply Matrix.transpose_injective
  rw [transpose_homRcMatrix, Matrix.transpose_rcMul, transpose_homRcMatrix, transpose_homRcMatrix]
  exact homCrMatrix_comp e₁ e₂ e₃ f g

end Composition

/-! ### Basis transition matrices, automorphism groups, and active basis actions -/

section BasisTransition

open Matrix

variable {ι A V : Type*} [Semiring A] [AddCommMonoid V] [Module A V]

/-- Column-by-row transition matrix from basis `e'` to `e`. -/
noncomputable def basisCrTransitionMatrix (e' e : Module.Basis ι A V) : Matrix ι ι A :=
  e'.homCrMatrix e LinearMap.id

/-- Row-by-column transition matrix from basis `e'` to `e`. -/
noncomputable def basisRcTransitionMatrix (e' e : Module.Basis ι A V) : Matrix ι ι A :=
  e'.homRcMatrix e LinearMap.id

@[simp, grind =] theorem basisCrTransitionMatrix_apply (e' e : Module.Basis ι A V) (j i : ι) :
    e'.basisCrTransitionMatrix e j i = e.repr (e' i) j := rfl

@[simp, grind =] theorem basisRcTransitionMatrix_apply (e' e : Module.Basis ι A V) (i j : ι) :
    e'.basisRcTransitionMatrix e i j = e.repr (e' i) j := rfl

/-- Transposing the column-by-row transition matrix yields the row-by-column transition matrix. -/
theorem transpose_basisCrTransitionMatrix (e' e : Module.Basis ι A V) :
    (e'.basisCrTransitionMatrix e)ᵀ = e'.basisRcTransitionMatrix e := rfl

/-- Acting on `e` by `e'.basisCrTransitionMatrix e` recovers the basis family `e'`. -/
theorem basisCrMul_basisCrTransitionMatrix [Fintype ι] (e' e : Module.Basis ι A V) :
    Matrix.basisCrMul (e'.basisCrTransitionMatrix e) e = ⇑e' :=
  basisCrMul_homCrMatrix e' e LinearMap.id

/-- Acting on `e` by `e'.basisRcTransitionMatrix e` recovers the basis family `e'`. -/
theorem basisRcMul_basisRcTransitionMatrix [Fintype ι] (e' e : Module.Basis ι A V) :
    Matrix.basisRcMul (e'.basisRcTransitionMatrix e) e = ⇑e' :=
  basisRcMul_homRcMatrix e' e LinearMap.id

/-- Column-by-row product of mutual transition matrices is `1`. -/
theorem basisCrTransitionMatrix_crMul_self [Fintype ι] [DecidableEq ι]
    (e' e : Module.Basis ι A V) :
    (e'.basisCrTransitionMatrix e).crMul (e.basisCrTransitionMatrix e') = 1 := by
  rw [basisCrTransitionMatrix, basisCrTransitionMatrix, ← homCrMatrix_comp, LinearMap.comp_id,
    homCrMatrix_id]

/-- Row-by-column product of mutual transition matrices is `1`. -/
theorem basisRcTransitionMatrix_rcMul_self [Fintype ι] [DecidableEq ι]
    (e' e : Module.Basis ι A V) :
    (e'.basisRcTransitionMatrix e).rcMul (e.basisRcTransitionMatrix e') = 1 := by
  rw [basisRcTransitionMatrix, basisRcTransitionMatrix, ← homRcMatrix_comp, LinearMap.comp_id,
    homRcMatrix_id]

/-- Every column-by-row basis transition matrix is column-by-row nonsingular. -/
theorem isCrNonsingular_basisCrTransitionMatrix [Fintype ι] [DecidableEq ι]
    (e' e : Module.Basis ι A V) : (e'.basisCrTransitionMatrix e).IsCrNonsingular :=
  ⟨e.basisCrTransitionMatrix e', basisCrTransitionMatrix_crMul_self e' e,
    basisCrTransitionMatrix_crMul_self e e'⟩

/-- Every row-by-column basis transition matrix is row-by-column nonsingular. -/
theorem isRcNonsingular_basisRcTransitionMatrix [Fintype ι] [DecidableEq ι]
    (e' e : Module.Basis ι A V) : (e'.basisRcTransitionMatrix e).IsRcNonsingular :=
  ⟨e.basisRcTransitionMatrix e', basisRcTransitionMatrix_rcMul_self e' e,
    basisRcTransitionMatrix_rcMul_self e e'⟩

/-- Column-by-row inverse of `e'.basisCrTransitionMatrix e` is `e.basisCrTransitionMatrix e'`. -/
theorem basisCrTransitionMatrix_crInv_eq [Fintype ι] [DecidableEq ι]
    (e' e : Module.Basis ι A V) :
    (e'.basisCrTransitionMatrix e).crInv = e.basisCrTransitionMatrix e' :=
  (Matrix.eq_crInv_of_crMul_eq_one (basisCrTransitionMatrix_crMul_self e' e)
    (basisCrTransitionMatrix_crMul_self e e')).symm

/-- Row-by-column inverse of `e'.basisRcTransitionMatrix e` is `e.basisRcTransitionMatrix e'`. -/
theorem basisRcTransitionMatrix_rcInv_eq [Fintype ι] [DecidableEq ι]
    (e' e : Module.Basis ι A V) :
    (e'.basisRcTransitionMatrix e).rcInv = e.basisRcTransitionMatrix e' :=
  (Matrix.eq_rcInv_of_rcMul_eq_one (basisRcTransitionMatrix_rcMul_self e' e)
    (basisRcTransitionMatrix_rcMul_self e e')).symm

/-- Column-by-row transition matrix from `e.map f` to `e` equals `e.homCrMatrix e f`. -/
theorem basisCrTransitionMatrix_map_aut (e : Module.Basis ι A V) (f : V ≃ₗ[A] V) :
    (e.map f).basisCrTransitionMatrix e = e.homCrMatrix e f.toLinearMap := by ext j i; simp

/-- Row-by-column transition matrix from `e.map f` to `e` equals `e.homRcMatrix e f`. -/
theorem basisRcTransitionMatrix_map_aut (e : Module.Basis ι A V) (f : V ≃ₗ[A] V) :
    (e.map f).basisRcTransitionMatrix e = e.homRcMatrix e f.toLinearMap := by ext i j; simp

end BasisTransition

section Automorphisms

open Matrix

variable {ι A V : Type*} [Fintype ι] [DecidableEq ι] [Semiring A]
  [AddCommMonoid V] [Module A V]

/-- The column-by-row matrix of a linear automorphism is column-by-row nonsingular. -/
theorem isCrNonsingular_homCrMatrix_aut (e : Module.Basis ι A V) (f : V ≃ₗ[A] V) :
    (e.homCrMatrix e f.toLinearMap).IsCrNonsingular := by
  refine ⟨e.homCrMatrix e f.symm.toLinearMap, ?_, ?_⟩
  · rw [← homCrMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.self_trans_symm,
      LinearEquiv.refl_toLinearMap, homCrMatrix_id]
  · rw [← homCrMatrix_comp, LinearEquiv.comp_coe, LinearEquiv.symm_trans_self,
      LinearEquiv.refl_toLinearMap, homCrMatrix_id]

/-- The row-by-column matrix of a linear automorphism is row-by-column nonsingular. -/
theorem isRcNonsingular_homRcMatrix_aut (e : Module.Basis ι A V) (f : V ≃ₗ[A] V) :
    (e.homRcMatrix e f.toLinearMap).IsRcNonsingular := by
  rw [← transpose_homCrMatrix, Matrix.isRcNonsingular_transpose_iff]
  exact isCrNonsingular_homCrMatrix_aut e f

omit [Fintype ι] [DecidableEq ι] in
private lemma eq_of_homCrMatrix_eq [Finite ι] (e : Module.Basis ι A V) {f g : V ≃ₗ[A] V}
    (h : e.homCrMatrix e f.toLinearMap = e.homCrMatrix e g.toLinearMap) : f = g := by
  have := Fintype.ofFinite ι
  exact LinearEquiv.toLinearMap_injective ((e.homCrMatrixAddEquiv e).injective h)

omit [Fintype ι] [DecidableEq ι] in
private lemma eq_of_homRcMatrix_eq [Finite ι] (e : Module.Basis ι A V) {f g : V ≃ₗ[A] V}
    (h : e.homRcMatrix e f.toLinearMap = e.homRcMatrix e g.toLinearMap) : f = g := by
  have := Fintype.ofFinite ι
  exact LinearEquiv.toLinearMap_injective ((e.homRcMatrixAddEquiv e).injective h)

private lemma homOfCrMatrix_comp_eq_id (e : Module.Basis ι A V) {a b : Matrix ι ι A}
    (h : a.crMul b = 1) : (e.homOfCrMatrix e b).comp (e.homOfCrMatrix e a) = LinearMap.id :=
  (e.homCrMatrixAddEquiv e).injective (by
    change e.homCrMatrix e ((e.homOfCrMatrix e b).comp (e.homOfCrMatrix e a)) =
      e.homCrMatrix e LinearMap.id
    rw [homCrMatrix_comp e e e, homCrMatrix_homOfCrMatrix, homCrMatrix_homOfCrMatrix, h,
      homCrMatrix_id])

private lemma homOfRcMatrix_comp_eq_id (e : Module.Basis ι A V) {a b : Matrix ι ι A}
    (h : a.rcMul b = 1) : (e.homOfRcMatrix e b).comp (e.homOfRcMatrix e a) = LinearMap.id :=
  (e.homRcMatrixAddEquiv e).injective (by
    change e.homRcMatrix e ((e.homOfRcMatrix e b).comp (e.homOfRcMatrix e a)) =
      e.homRcMatrix e LinearMap.id
    rw [homRcMatrix_comp e e e, homRcMatrix_homOfRcMatrix, homRcMatrix_homOfRcMatrix, h,
      homRcMatrix_id])

/-- The linear automorphism `V ≃ₗ[A] V` associated to `g : Matrix.CrGL ι A` in basis `e`. -/
noncomputable def autOfCrGL (e : Module.Basis ι A V) (g : Matrix.CrGL ι A) : V ≃ₗ[A] V :=
  LinearEquiv.ofLinearMap (e.homOfCrMatrix e g.mat) (e.homOfCrMatrix e g⁻¹.mat)
    (by exact homOfCrMatrix_comp_eq_id e g.inv_mat_crMul)
    (by exact homOfCrMatrix_comp_eq_id e g.crMul_inv_mat)

/-- The linear automorphism `V ≃ₗ[A] V` associated to `g : Matrix.RcGL ι A` in basis `e`. -/
noncomputable def autOfRcGL (e : Module.Basis ι A V) (g : Matrix.RcGL ι A) : V ≃ₗ[A] V :=
  LinearEquiv.ofLinearMap (e.homOfRcMatrix e (g : Matrix ι ι A))
    (e.homOfRcMatrix e ((g⁻¹ : Matrix.RcGL ι A) : Matrix ι ι A))
    (by exact homOfRcMatrix_comp_eq_id e (by rw [Matrix.rcMul_eq_mul, Units.inv_mul]))
    (by exact homOfRcMatrix_comp_eq_id e (by rw [Matrix.rcMul_eq_mul, Units.mul_inv]))

@[simp] theorem toLinearMap_autOfCrGL (e : Module.Basis ι A V) (g : Matrix.CrGL ι A) :
    (e.autOfCrGL g).toLinearMap = e.homOfCrMatrix e g.mat := rfl

@[simp] theorem toLinearMap_autOfRcGL (e : Module.Basis ι A V) (g : Matrix.RcGL ι A) :
    (e.autOfRcGL g).toLinearMap = e.homOfRcMatrix e (g : Matrix ι ι A) := rfl

theorem homCrMatrix_autOfCrGL (e : Module.Basis ι A V) (g : Matrix.CrGL ι A) :
    e.homCrMatrix e (e.autOfCrGL g).toLinearMap = g.mat := homCrMatrix_homOfCrMatrix e e g.mat

theorem homRcMatrix_autOfRcGL (e : Module.Basis ι A V) (g : Matrix.RcGL ι A) :
    e.homRcMatrix e (e.autOfRcGL g).toLinearMap = (g : Matrix ι ι A) :=
  homRcMatrix_homOfRcMatrix e e (g : Matrix ι ι A)

@[simp] theorem autOfCrGL_one (e : Module.Basis ι A V) : e.autOfCrGL 1 = 1 :=
  eq_of_homCrMatrix_eq e (by simp)

/-- Anti-homomorphism law: `autOfCrGL (g₁ * g₂) = (autOfCrGL g₁).trans (autOfCrGL g₂)`. -/
theorem autOfCrGL_mul (e : Module.Basis ι A V) (g₁ g₂ : Matrix.CrGL ι A) :
    e.autOfCrGL (g₁ * g₂) = (e.autOfCrGL g₁).trans (e.autOfCrGL g₂) :=
  eq_of_homCrMatrix_eq e (by
    change e.homCrMatrix e (e.autOfCrGL (g₁ * g₂)).toLinearMap =
      e.homCrMatrix e ((e.autOfCrGL g₂).toLinearMap.comp (e.autOfCrGL g₁).toLinearMap)
    rw [homCrMatrix_comp e e e, homCrMatrix_autOfCrGL, homCrMatrix_autOfCrGL,
      homCrMatrix_autOfCrGL, Matrix.CrGL.mat_mul])

@[simp] theorem autOfRcGL_one (e : Module.Basis ι A V) : e.autOfRcGL 1 = 1 :=
  eq_of_homRcMatrix_eq e (by simp)

/-- Anti-homomorphism law: `autOfRcGL (g₁ * g₂) = (autOfRcGL g₁).trans (autOfRcGL g₂)`. -/
theorem autOfRcGL_mul (e : Module.Basis ι A V) (g₁ g₂ : Matrix.RcGL ι A) :
    e.autOfRcGL (g₁ * g₂) = (e.autOfRcGL g₁).trans (e.autOfRcGL g₂) :=
  eq_of_homRcMatrix_eq e (by
    change e.homRcMatrix e (e.autOfRcGL (g₁ * g₂)).toLinearMap =
      e.homRcMatrix e ((e.autOfRcGL g₂).toLinearMap.comp (e.autOfRcGL g₁).toLinearMap)
    rw [homRcMatrix_comp e e e, homRcMatrix_autOfRcGL, homRcMatrix_autOfRcGL,
      homRcMatrix_autOfRcGL, Matrix.rcMul_eq_mul, Units.val_mul])

/-- Canonical group isomorphism `(V ≃ₗ[A] V) ≃* (Matrix.CrGL ι A)ᵐᵒᵖ`. -/
noncomputable def autEquivCrGLOp (e : Module.Basis ι A V) :
    (V ≃ₗ[A] V) ≃* (Matrix.CrGL ι A)ᵐᵒᵖ where
  toFun f := MulOpposite.op (e.isCrNonsingular_homCrMatrix_aut f).toCrGL
  invFun g := e.autOfCrGL g.unop
  left_inv f := LinearEquiv.toLinearMap_injective (by simp)
  right_inv g := MulOpposite.unop_injective (Matrix.CrGL.ext_mat (by simp))
  map_mul' f₁ f₂ := MulOpposite.unop_injective (Matrix.CrGL.ext_mat (by
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, Matrix.CrGL.mat_mul,
      Matrix.IsCrNonsingular.mat_toCrGL]
    exact homCrMatrix_comp e e e f₂.toLinearMap f₁.toLinearMap))

/-- Canonical group isomorphism `(V ≃ₗ[A] V) ≃* Matrix.CrGL ι A` via `f ↦ homCrMatrix f.symm`. -/
noncomputable def autEquivCrGL (e : Module.Basis ι A V) : (V ≃ₗ[A] V) ≃* Matrix.CrGL ι A where
  toFun f := (e.isCrNonsingular_homCrMatrix_aut f.symm).toCrGL
  invFun g := (e.autOfCrGL g).symm
  left_inv f := by
    dsimp only
    rw [show e.autOfCrGL (e.isCrNonsingular_homCrMatrix_aut f.symm).toCrGL = f.symm from
      LinearEquiv.toLinearMap_injective (by simp), LinearEquiv.symm_symm]
  right_inv g := Matrix.CrGL.ext_mat (by simp)
  map_mul' f₁ f₂ := Matrix.CrGL.ext_mat (by
    simp only [Matrix.CrGL.mat_mul, Matrix.IsCrNonsingular.mat_toCrGL]
    exact homCrMatrix_comp e e e f₁.symm.toLinearMap f₂.symm.toLinearMap)

/-- Canonical group isomorphism `(V ≃ₗ[A] V) ≃* (Matrix.RcGL ι A)ᵐᵒᵖ`. -/
noncomputable def autEquivRcGLOp (e : Module.Basis ι A V) :
    (V ≃ₗ[A] V) ≃* (Matrix.RcGL ι A)ᵐᵒᵖ where
  toFun f := MulOpposite.op (e.isRcNonsingular_homRcMatrix_aut f).toRcGL
  invFun g := e.autOfRcGL g.unop
  left_inv f := LinearEquiv.toLinearMap_injective (by simp)
  right_inv g := MulOpposite.unop_injective (Units.ext (by simp))
  map_mul' f₁ f₂ := MulOpposite.unop_injective (Units.ext (by
    simp only [MulOpposite.unop_mul, MulOpposite.unop_op, Units.val_mul, ← Matrix.rcMul_eq_mul,
      Matrix.IsRcNonsingular.val_toRcGL]
    exact homRcMatrix_comp e e e f₂.toLinearMap f₁.toLinearMap))

/-- Canonical group isomorphism `(V ≃ₗ[A] V) ≃* Matrix.RcGL ι A` via `f ↦ homRcMatrix f.symm`. -/
noncomputable def autEquivRcGL (e : Module.Basis ι A V) : (V ≃ₗ[A] V) ≃* Matrix.RcGL ι A where
  toFun f := (e.isRcNonsingular_homRcMatrix_aut f.symm).toRcGL
  invFun g := (e.autOfRcGL g).symm
  left_inv f := by
    dsimp only
    rw [show e.autOfRcGL (e.isRcNonsingular_homRcMatrix_aut f.symm).toRcGL = f.symm from
      LinearEquiv.toLinearMap_injective (by simp), LinearEquiv.symm_symm]
  right_inv g := Units.ext (by simp)
  map_mul' f₁ f₂ := Units.ext (by
    simp only [Units.val_mul, ← Matrix.rcMul_eq_mul, Matrix.IsRcNonsingular.val_toRcGL]
    exact homRcMatrix_comp e e e f₁.symm.toLinearMap f₂.symm.toLinearMap)

end Automorphisms

end Module.Basis

namespace Matrix

section VecMulLinearEquiv

variable {ι A : Type*} [Fintype ι] [DecidableEq ι] [Semiring A]

private lemma vecCrMulLinearMap_comp_eq_id {a b : Matrix ι ι A} (h : a.crMul b = 1) :
    (vecCrMulLinearMap b).comp (vecCrMulLinearMap a) = LinearMap.id :=
  LinearMap.ext fun v ↦ by
    rw [LinearMap.comp_apply, vecCrMulLinearMap_apply, vecCrMulLinearMap_apply,
      vecCrMul_vecCrMul, h, vecCrMul_one, LinearMap.id_apply]

private lemma vecRcMulLinearMap_comp_eq_id {a b : Matrix ι ι A} (h : a.rcMul b = 1) :
    (vecRcMulLinearMap b).comp (vecRcMulLinearMap a) = LinearMap.id :=
  LinearMap.ext fun v ↦ by
    rw [LinearMap.comp_apply, vecRcMulLinearMap_apply, vecRcMulLinearMap_apply,
      vecRcMul_vecRcMul, h, vecRcMul_one, LinearMap.id_apply]

/-- Invertible right coordinate linear equivalence `v ↦ vecCrMul v g.mat` for `g : CrGL ι A`. -/
def vecCrMulLinearEquiv (g : CrGL ι A) : (ι → A) ≃ₗ[A] (ι → A) :=
  LinearEquiv.ofLinearMap (vecCrMulLinearMap g.mat) (vecCrMulLinearMap g⁻¹.mat)
    (by exact vecCrMulLinearMap_comp_eq_id g.inv_mat_crMul)
    (by exact vecCrMulLinearMap_comp_eq_id g.crMul_inv_mat)

/-- Invertible right coordinate linear equivalence `v ↦ vecRcMul v g` for `g : RcGL ι A`. -/
def vecRcMulLinearEquiv (g : RcGL ι A) : (ι → A) ≃ₗ[A] (ι → A) :=
  LinearEquiv.ofLinearMap (vecRcMulLinearMap (g : Matrix ι ι A))
    (vecRcMulLinearMap ((g⁻¹ : RcGL ι A) : Matrix ι ι A))
    (by exact vecRcMulLinearMap_comp_eq_id (by rw [rcMul_eq_mul, Units.inv_mul]))
    (by exact vecRcMulLinearMap_comp_eq_id (by rw [rcMul_eq_mul, Units.mul_inv]))

@[simp] theorem vecCrMulLinearEquiv_apply (g : CrGL ι A) (v : ι → A) :
    vecCrMulLinearEquiv g v = vecCrMul v g.mat := rfl

@[simp] theorem vecCrMulLinearEquiv_symm_apply (g : CrGL ι A) (v : ι → A) :
    (vecCrMulLinearEquiv g).symm v = vecCrMul v g⁻¹.mat := rfl

@[simp] theorem vecCrMulLinearEquiv_one : vecCrMulLinearEquiv (1 : CrGL ι A) = 1 :=
  LinearEquiv.ext fun v ↦ by rw [vecCrMulLinearEquiv_apply, CrGL.mat_one, vecCrMul_one]; rfl

theorem vecCrMulLinearEquiv_mul (g₁ g₂ : CrGL ι A) :
    vecCrMulLinearEquiv (g₁ * g₂) = (vecCrMulLinearEquiv g₁).trans (vecCrMulLinearEquiv g₂) :=
  LinearEquiv.ext fun v ↦ by rw [vecCrMulLinearEquiv_apply, CrGL.mat_mul, ← vecCrMul_vecCrMul]; rfl

theorem vecCrMulLinearEquiv_eq_self_iff (g : CrGL ι A) :
    vecCrMulLinearEquiv g = 1 ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, vecCrMulLinearEquiv_one]⟩
  apply CrGL.ext_mat; rw [CrGL.mat_one, ← vecCrMul_ext_iff]; intro v
  have hv := DFunLike.congr_fun h v
  rw [vecCrMulLinearEquiv_apply] at hv; exact hv.trans (vecCrMul_one v).symm

@[simp] theorem vecRcMulLinearEquiv_apply (g : RcGL ι A) (v : ι → A) :
    vecRcMulLinearEquiv g v = vecRcMul v (g : Matrix ι ι A) := rfl

@[simp] theorem vecRcMulLinearEquiv_symm_apply (g : RcGL ι A) (v : ι → A) :
    (vecRcMulLinearEquiv g).symm v = vecRcMul v ((g⁻¹ : RcGL ι A) : Matrix ι ι A) := rfl

@[simp] theorem vecRcMulLinearEquiv_one : vecRcMulLinearEquiv (1 : RcGL ι A) = 1 :=
  LinearEquiv.ext fun v ↦ by rw [vecRcMulLinearEquiv_apply, Units.val_one, vecRcMul_one]; rfl

theorem vecRcMulLinearEquiv_mul (g₁ g₂ : RcGL ι A) :
    vecRcMulLinearEquiv (g₁ * g₂) = (vecRcMulLinearEquiv g₁).trans (vecRcMulLinearEquiv g₂) :=
  LinearEquiv.ext fun v ↦ by
    rw [vecRcMulLinearEquiv_apply, Units.val_mul, ← rcMul_eq_mul, ← vecRcMul_vecRcMul]; rfl

theorem vecRcMulLinearEquiv_eq_self_iff (g : RcGL ι A) :
    vecRcMulLinearEquiv g = 1 ↔ g = 1 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h, vecRcMulLinearEquiv_one]⟩
  apply Units.ext; rw [Units.val_one, ← vecRcMul_ext_iff]; intro v
  have hv := DFunLike.congr_fun h v
  rw [vecRcMulLinearEquiv_apply] at hv; exact hv.trans (vecRcMul_one v).symm

end VecMulLinearEquiv

end Matrix

namespace Module.Basis

section BasisAction

variable {ι A V : Type*} [Fintype ι] [DecidableEq ι] [Semiring A]
  [AddCommMonoid V] [Module A V]

/-- Active column-by-row action of `g : Matrix.CrGL ι A` on a finite basis `e`. -/
noncomputable def basisCrAction (e : Module.Basis ι A V) (g : Matrix.CrGL ι A) :
    Module.Basis ι A V := e.map (e.autOfCrGL g)

/-- Active row-by-column action of `g : Matrix.RcGL ι A` on a finite basis `e`. -/
noncomputable def basisRcAction (e : Module.Basis ι A V) (g : Matrix.RcGL ι A) :
    Module.Basis ι A V := e.map (e.autOfRcGL g)

/-- Underlying family of `e.basisCrAction g` equals `Matrix.basisCrMul g.mat ⇑e`. -/
theorem coe_basisCrAction (e : Module.Basis ι A V) (g : Matrix.CrGL ι A) :
    ⇑(e.basisCrAction g) = Matrix.basisCrMul g.mat ⇑e := by
  ext i; rw [basisCrAction, Module.Basis.map_apply]; exact homOfCrMatrix_basis e e g.mat i

/-- Underlying family of `e.basisRcAction g` equals `Matrix.basisRcMul g ⇑e`. -/
theorem coe_basisRcAction (e : Module.Basis ι A V) (g : Matrix.RcGL ι A) :
    ⇑(e.basisRcAction g) = Matrix.basisRcMul (g : Matrix ι ι A) ⇑e := by
  ext i; rw [basisRcAction, Module.Basis.map_apply]
  exact homOfRcMatrix_basis e e (g : Matrix ι ι A) i

@[simp] theorem basisCrAction_apply (e : Module.Basis ι A V) (g : Matrix.CrGL ι A) (i : ι) :
    e.basisCrAction g i = Matrix.basisCrMul g.mat ⇑e i := congrFun (coe_basisCrAction e g) i

@[simp] theorem basisRcAction_apply (e : Module.Basis ι A V) (g : Matrix.RcGL ι A) (i : ι) :
    e.basisRcAction g i = Matrix.basisRcMul (g : Matrix ι ι A) ⇑e i :=
  congrFun (coe_basisRcAction e g) i

@[simp] theorem basisCrAction_one (e : Module.Basis ι A V) : e.basisCrAction 1 = e := by
  ext i; rw [basisCrAction_apply, Matrix.CrGL.mat_one, Matrix.one_basisCrMul]

/-- Iterated active column-by-row basis action:
`(e.basisCrAction g₁).basisCrAction g₂ = e.basisCrAction (g₂ * g₁)`. -/
theorem basisCrAction_basisCrAction (e : Module.Basis ι A V) (g₁ g₂ : Matrix.CrGL ι A) :
    (e.basisCrAction g₁).basisCrAction g₂ = e.basisCrAction (g₂ * g₁) := by
  ext i
  rw [basisCrAction_apply, coe_basisCrAction, Matrix.basisCrMul_basisCrMul,
    ← Matrix.CrGL.mat_mul, basisCrAction_apply]

@[simp] theorem basisRcAction_one (e : Module.Basis ι A V) : e.basisRcAction 1 = e := by
  ext i; rw [basisRcAction_apply, Units.val_one, Matrix.one_basisRcMul]

/-- Iterated active row-by-column basis action:
`(e.basisRcAction g₁).basisRcAction g₂ = e.basisRcAction (g₂ * g₁)`. -/
theorem basisRcAction_basisRcAction (e : Module.Basis ι A V) (g₁ g₂ : Matrix.RcGL ι A) :
    (e.basisRcAction g₁).basisRcAction g₂ = e.basisRcAction (g₂ * g₁) := by
  ext i
  rw [basisRcAction_apply, coe_basisRcAction, Matrix.basisRcMul_basisRcMul,
    Matrix.rcMul_eq_mul, ← Units.val_mul, basisRcAction_apply]

/-- Synchronous coordinate invariance under the column-by-row action. -/
@[simp] theorem coordLinearEquiv_basisCrAction_autOfCrGL (e : Module.Basis ι A V)
    (g : Matrix.CrGL ι A) (x : V) :
    (e.basisCrAction g).coordLinearEquiv (e.autOfCrGL g x) = e.coordLinearEquiv x := by
  ext i; simp [basisCrAction, coordLinearEquiv]

/-- Synchronous coordinate invariance under the row-by-column action. -/
@[simp] theorem coordLinearEquiv_basisRcAction_autOfRcGL (e : Module.Basis ι A V)
    (g : Matrix.RcGL ι A) (x : V) :
    (e.basisRcAction g).coordLinearEquiv (e.autOfRcGL g x) = e.coordLinearEquiv x := by
  ext i; simp [basisRcAction, coordLinearEquiv]

end BasisAction

end Module.Basis
