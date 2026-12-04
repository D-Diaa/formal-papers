module

public import PaperLib.LinearAlgebra.BilinearMap.BaseChange
public import TauCeti.LinearAlgebra.BilinearMap.GramCongruence

/-!
# Gram matrices, one-sided composition, base change, and determinant congruence

Extending `TauCeti.LinearAlgebra.BilinearMap.GramCongruence`, this file develops the algebra of
codomain-valued Gram matrices `LinearMap.toMatrix₂Aux` for bilinear and sesquilinear maps:

1. Transposition under `LinearMap.flip`, entrywise postcomposition under `LinearMap.compr₂`, the
   basis criterion for symmetry (`B.flip = B`), and diagonal vanishing and skew-symmetry for
   alternating maps (`LinearMap.IsAlt`).
2. One-sided precomposition laws (`LinearMap.comp` and `LinearMap.compl₂`) for `R`-bilinear maps
   valued in a possibly noncommutative `R`-algebra `S`, together with Gram matrix compatibility
   under scalar extension (`LinearMap.liftBaseChange₂`, `LinearMap.BilinMap.liftBaseChange`,
   `LinearMap.baseChange₂`, and `LinearMap.BilinMap.baseChange`) along pure-tensor families and
   base-changed bases `Module.Basis.baseChange`.
3. The general change-of-basis congruence scaling law for Gram determinants over a commutative ring
   `R` with values in a commutative `R`-algebra `S`, and the basis-invariance (across arbitrary
   finite index types) of invertibility of the Gram determinant in `S`.

## Main declarations

* `LinearMap.toMatrix₂Aux_flip`, `LinearMap.toMatrix₂Aux_compr₂`: transposition of Gram matrices
  under `LinearMap.flip` and entrywise mapping under `LinearMap.compr₂`.
* `LinearMap.flip_eq_self_iff_transpose_toMatrix₂Aux_eq`: characterization of symmetric `R`-bilinear
  maps via transposition of their Gram matrix in a basis.
* `LinearMap.IsAlt.toMatrix₂Aux_diag`, `LinearMap.IsAlt.transpose_toMatrix₂Aux`: diagonal vanishing
  and skew-symmetry of Gram matrices of alternating maps.
* `LinearMap.toMatrix₂Aux_comp`, `LinearMap.toMatrix₂Aux_compl₂`: left and right one-sided
  precomposition formulas for Gram matrices valued in a possibly noncommutative `R`-algebra `S`.
* `LinearMap.toMatrix₂Aux_liftBaseChange₂_one_tmul`,
  `LinearMap.toMatrix₂Aux_liftBaseChange₂_baseChange_basis`,
  `LinearMap.BilinMap.toMatrix₂Aux_liftBaseChange_one_tmul`,
  `LinearMap.BilinMap.toMatrix₂Aux_liftBaseChange_baseChange_basis`: invariance of Gram matrices
  under lifted scalar extension along `1 ⊗ₜ v` and `Module.Basis.baseChange`.
* `LinearMap.toMatrix₂Aux_baseChange₂_one_tmul`,
  `LinearMap.toMatrix₂Aux_baseChange₂_baseChange_basis`,
  `LinearMap.BilinMap.toMatrix₂Aux_baseChange_one_tmul`,
  `LinearMap.BilinMap.toMatrix₂Aux_baseChange_baseChange_basis`: Gram matrices of scalar-extended
  bilinear maps via entrywise `TensorProduct.mk R A P 1`.
* `LinearMap.det_toMatrix₂Aux_basis_change`, `LinearMap.isUnit_det_toMatrix₂Aux_iff`: squared
  coordinate-determinant scaling of Gram determinants under basis change and basis-invariance of
  `IsUnit` of the Gram determinant across finite bases.
* `LinearMap.exists_det_toMatrix₂Aux_basis_change_ne`,
  `LinearMap.exists_symm_and_isAlt_toMatrix₂Aux`: non-vacuity witnesses on rank-2 free modules over
  `ℚ` and `ℤ`.
-/

public section

open Matrix TensorProduct
open LinearMap (BilinMap)

namespace LinearMap

section TransposeAndCompr

section Flip

variable {R R₁ S₁ R₂ S₂ M₁ M₂ N₂ n m : Type*} [CommSemiring R] [Semiring R₁] [Semiring S₁]
  [Semiring R₂] [Semiring S₂] [AddCommMonoid M₁] [Module R₁ M₁] [AddCommMonoid M₂] [Module R₂ M₂]
  [AddCommMonoid N₂] [Module R N₂] [Module S₁ N₂] [Module S₂ N₂] [SMulCommClass S₁ R N₂]
  [SMulCommClass S₂ R N₂] [SMulCommClass S₂ S₁ N₂] {σ₁ : R₁ →+* S₁} {σ₂ : R₂ →+* S₂}

attribute [local instance] SMulCommClass.symm

/-- Flipping the arguments of a `(σ₁, σ₂)`-sesquilinear map transposes its Gram matrix along
swapped vector families. -/
@[simp]
theorem toMatrix₂Aux_flip (B : M₁ →ₛₗ[σ₁] M₂ →ₛₗ[σ₂] N₂) (v₁ : n → M₁) (v₂ : m → M₂) :
    toMatrix₂Aux R v₂ v₁ B.flip = (toMatrix₂Aux R v₁ v₂ B)ᵀ :=
  rfl

end Flip

section Compr

variable {R M₁ M₂ P P' n m : Type*} [CommSemiring R] [AddCommMonoid M₁] [Module R M₁]
  [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid P] [Module R P] [AddCommMonoid P'] [Module R P']

/-- Postcomposing an `R`-bilinear map with an `R`-linear map `h` applies `h` entrywise to its Gram
matrix. -/
@[simp]
theorem toMatrix₂Aux_compr₂ (B : M₁ →ₗ[R] M₂ →ₗ[R] P) (h : P →ₗ[R] P') (v₁ : n → M₁)
    (v₂ : m → M₂) :
    toMatrix₂Aux R v₁ v₂ (B.compr₂ h) = (toMatrix₂Aux R v₁ v₂ B).map h :=
  rfl

end Compr

section Symmetry

variable {R M P ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M] [AddCommMonoid P]
  [Module R P]

/-- Relative to an `R`-basis `b` of `M`, an `R`-bilinear map `B : M →ₗ[R] M →ₗ[R] P` is symmetric
(`B.flip = B`) if and only if its Gram matrix along `b` equals its transpose. -/
theorem flip_eq_self_iff_transpose_toMatrix₂Aux_eq (b : Module.Basis ι R M)
    (B : M →ₗ[R] M →ₗ[R] P) :
    B.flip = B ↔
      (toMatrix₂Aux R (b : ι → M) (b : ι → M) B)ᵀ = toMatrix₂Aux R (b : ι → M) (b : ι → M) B := by
  rw [← toMatrix₂Aux_flip, LinearMap.ext_iff_basis b b, ← Matrix.ext_iff]
  simp only [toMatrix₂Aux_apply]

end Symmetry

section Alternating

variable {R₀ R R₁ M n : Type*} [CommSemiring R₀] [CommSemiring R] [CommSemiring R₁]
  [AddCommMonoid M] [Module R₁ M] {σ₁ σ₂ : R₁ →+* R}

/-- Every diagonal entry of the Gram matrix of an alternating sesquilinear map along a repeated
vector family `v` is zero. -/
theorem IsAlt.toMatrix₂Aux_diag {P : Type*} [AddCommMonoid P] [Module R₀ P] [Module R P]
    [SMulCommClass R R₀ P] {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} (hB : B.IsAlt) (v : n → M) (i : n) :
    toMatrix₂Aux R₀ v v B i i = 0 :=
  hB.self_eq_zero (v i)

/-- When the codomain is an additive commutative group, the Gram matrix of an alternating
sesquilinear map along a repeated vector family `v` is skew-symmetric. -/
theorem IsAlt.transpose_toMatrix₂Aux {P : Type*} [AddCommGroup P] [Module R₀ P] [Module R P]
    [SMulCommClass R R₀ P] {B : M →ₛₗ[σ₁] M →ₛₗ[σ₂] P} (hB : B.IsAlt) (v : n → M) :
    (toMatrix₂Aux R₀ v v B)ᵀ = -toMatrix₂Aux R₀ v v B := by
  ext i j
  exact (hB.neg (v i) (v j)).symm

end Alternating

end TransposeAndCompr

section OneSidedComp

variable {R S M₁ M₂ ι₁ ι₂ : Type*} [CommSemiring R] [Semiring S] [Algebra R S]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- Precomposing the first argument of a bilinear map `B : M₁ →ₗ[R] M₂ →ₗ[R] S` into a (possibly
noncommutative) `R`-algebra `S` with `l : M₁' →ₗ[R] M₁` left-multiplies its Gram matrix along a
finite basis `b₁` of `M₁` and any family `v₂ : ι₂ → M₂` by the transposed coordinate matrix of `l`
mapped into `S`. -/
theorem toMatrix₂Aux_comp {M₁' ι₁' : Type*} [AddCommMonoid M₁'] [Module R M₁'] [Fintype ι₁]
    [Fintype ι₁'] [DecidableEq ι₁'] (B : M₁ →ₗ[R] M₂ →ₗ[R] S) (b₁ : Module.Basis ι₁ R M₁)
    (v₂ : ι₂ → M₂) (b₁' : Module.Basis ι₁' R M₁') (l : M₁' →ₗ[R] M₁) :
    toMatrix₂Aux R (b₁' : ι₁' → M₁') v₂ (B.comp l) =
      ((toMatrix b₁' b₁ l).map (algebraMap R S))ᵀ * toMatrix₂Aux R (b₁ : ι₁ → M₁) v₂ B := by
  ext i j
  simp only [toMatrix₂Aux_apply, comp_apply, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.map_apply, toMatrix_apply]
  conv_lhs => rw [← b₁.sum_repr (l (b₁' i))]
  rw [map_sum₂]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul₂, Algebra.smul_def]

/-- Precomposing the second argument of a bilinear map `B : M₁ →ₗ[R] M₂ →ₗ[R] S` into a (possibly
noncommutative) `R`-algebra `S` with `r : M₂' →ₗ[R] M₂` right-multiplies its Gram matrix along any
family `v₁ : ι₁ → M₁` and a finite basis `b₂` of `M₂` by the coordinate matrix of `r` mapped into
`S`. -/
theorem toMatrix₂Aux_compl₂ {M₂' ι₂' : Type*} [AddCommMonoid M₂'] [Module R M₂'] [Fintype ι₂]
    [Fintype ι₂'] [DecidableEq ι₂'] (B : M₁ →ₗ[R] M₂ →ₗ[R] S) (v₁ : ι₁ → M₁)
    (b₂ : Module.Basis ι₂ R M₂) (b₂' : Module.Basis ι₂' R M₂') (r : M₂' →ₗ[R] M₂) :
    toMatrix₂Aux R v₁ (b₂' : ι₂' → M₂') (B.compl₂ r) =
      toMatrix₂Aux R v₁ (b₂ : ι₂ → M₂) B * (toMatrix b₂' b₂ r).map (algebraMap R S) := by
  ext i j
  simp only [toMatrix₂Aux_apply, compl₂_apply, Matrix.mul_apply, Matrix.map_apply, toMatrix_apply]
  conv_lhs => rw [← b₂.sum_repr (r (b₂' j))]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [map_smul, Algebra.smul_def, Algebra.commutes]

end OneSidedComp

section BaseChangeGram

variable {R A M₁ M₂ : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

section LiftBaseChange

variable {N : Type*} [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Along pure-tensor families `1 ⊗ₜ v₁ i` and `1 ⊗ₜ v₂ j`, the Gram matrix of the lifted scalar
extension `C.liftBaseChange₂ A` coincides with the Gram matrix of `C`. -/
@[simp]
theorem toMatrix₂Aux_liftBaseChange₂_one_tmul {n m : Type*} (C : M₁ →ₗ[R] M₂ →ₗ[R] N)
    (v₁ : n → M₁) (v₂ : m → M₂) :
    toMatrix₂Aux A (fun i ↦ (1 : A) ⊗ₜ[R] v₁ i) (fun j ↦ (1 : A) ⊗ₜ[R] v₂ j)
        (C.liftBaseChange₂ A) =
      toMatrix₂Aux R v₁ v₂ C := by
  ext i j
  simp

/-- Along base-changed bases `b₁.baseChange A` and `b₂.baseChange A`, the Gram matrix of the lifted
scalar extension `C.liftBaseChange₂ A` coincides with the Gram matrix of `C` along `b₁` and `b₂`. -/
@[simp]
theorem toMatrix₂Aux_liftBaseChange₂_baseChange_basis {ι₁ ι₂ : Type*} (C : M₁ →ₗ[R] M₂ →ₗ[R] N)
    (b₁ : Module.Basis ι₁ R M₁) (b₂ : Module.Basis ι₂ R M₂) :
    toMatrix₂Aux A (b₁.baseChange A : ι₁ → A ⊗[R] M₁) (b₂.baseChange A : ι₂ → A ⊗[R] M₂)
        (C.liftBaseChange₂ A) =
      toMatrix₂Aux R (b₁ : ι₁ → M₁) (b₂ : ι₂ → M₂) C := by
  have hb₁ : (b₁.baseChange A : ι₁ → A ⊗[R] M₁) = fun i ↦ (1 : A) ⊗ₜ[R] b₁ i :=
    funext (b₁.baseChange_apply A)
  have hb₂ : (b₂.baseChange A : ι₂ → A ⊗[R] M₂) = fun j ↦ (1 : A) ⊗ₜ[R] b₂ j :=
    funext (b₂.baseChange_apply A)
  rw [hb₁, hb₂, toMatrix₂Aux_liftBaseChange₂_one_tmul]

/-- Along pure-tensor families `1 ⊗ₜ v₁ i` and `1 ⊗ₜ v₂ j`, the Gram matrix of the homogeneous
lifted scalar extension `BilinMap.liftBaseChange A C` coincides with the Gram matrix of `C`. -/
@[simp]
theorem BilinMap.toMatrix₂Aux_liftBaseChange_one_tmul {n m : Type*} (C : BilinMap R M₁ N)
    (v₁ : n → M₁) (v₂ : m → M₁) :
    toMatrix₂Aux A (fun i ↦ (1 : A) ⊗ₜ[R] v₁ i) (fun j ↦ (1 : A) ⊗ₜ[R] v₂ j)
        (BilinMap.liftBaseChange A C) =
      toMatrix₂Aux R v₁ v₂ C := by
  rw [BilinMap.liftBaseChange_eq_liftBaseChange₂, toMatrix₂Aux_liftBaseChange₂_one_tmul]

/-- Along base-changed bases `b₁.baseChange A` and `b₂.baseChange A`, the Gram matrix of the
homogeneous lifted scalar extension `BilinMap.liftBaseChange A C` coincides with the Gram matrix of
`C` along `b₁` and `b₂`. -/
@[simp]
theorem BilinMap.toMatrix₂Aux_liftBaseChange_baseChange_basis {ι₁ ι₂ : Type*}
    (C : BilinMap R M₁ N) (b₁ : Module.Basis ι₁ R M₁) (b₂ : Module.Basis ι₂ R M₁) :
    toMatrix₂Aux A (b₁.baseChange A : ι₁ → A ⊗[R] M₁) (b₂.baseChange A : ι₂ → A ⊗[R] M₁)
        (BilinMap.liftBaseChange A C) =
      toMatrix₂Aux R (b₁ : ι₁ → M₁) (b₂ : ι₂ → M₁) C := by
  rw [BilinMap.liftBaseChange_eq_liftBaseChange₂, toMatrix₂Aux_liftBaseChange₂_baseChange_basis]

end LiftBaseChange

section BaseChange₂

variable {P : Type*} [AddCommMonoid P] [Module R P]

/-- Along pure-tensor families `1 ⊗ₜ v₁ i` and `1 ⊗ₜ v₂ j`, the Gram matrix of the scalar extension
`D.baseChange₂ A` applies `p ↦ 1 ⊗ₜ p` entrywise to the Gram matrix of `D`. -/
@[simp]
theorem toMatrix₂Aux_baseChange₂_one_tmul {n m : Type*} (D : M₁ →ₗ[R] M₂ →ₗ[R] P)
    (v₁ : n → M₁) (v₂ : m → M₂) :
    toMatrix₂Aux A (fun i ↦ (1 : A) ⊗ₜ[R] v₁ i) (fun j ↦ (1 : A) ⊗ₜ[R] v₂ j)
        (D.baseChange₂ A) =
      (toMatrix₂Aux R v₁ v₂ D).map (TensorProduct.mk R A P 1) := by
  ext i j
  simp

/-- Along base-changed bases `b₁.baseChange A` and `b₂.baseChange A`, the Gram matrix of the scalar
extension `D.baseChange₂ A` applies `p ↦ 1 ⊗ₜ p` entrywise to the Gram matrix of `D` along `b₁` and
`b₂`. -/
@[simp]
theorem toMatrix₂Aux_baseChange₂_baseChange_basis {ι₁ ι₂ : Type*} (D : M₁ →ₗ[R] M₂ →ₗ[R] P)
    (b₁ : Module.Basis ι₁ R M₁) (b₂ : Module.Basis ι₂ R M₂) :
    toMatrix₂Aux A (b₁.baseChange A : ι₁ → A ⊗[R] M₁) (b₂.baseChange A : ι₂ → A ⊗[R] M₂)
        (D.baseChange₂ A) =
      (toMatrix₂Aux R (b₁ : ι₁ → M₁) (b₂ : ι₂ → M₂) D).map (TensorProduct.mk R A P 1) := by
  have hb₁ : (b₁.baseChange A : ι₁ → A ⊗[R] M₁) = fun i ↦ (1 : A) ⊗ₜ[R] b₁ i :=
    funext (b₁.baseChange_apply A)
  have hb₂ : (b₂.baseChange A : ι₂ → A ⊗[R] M₂) = fun j ↦ (1 : A) ⊗ₜ[R] b₂ j :=
    funext (b₂.baseChange_apply A)
  rw [hb₁, hb₂, toMatrix₂Aux_baseChange₂_one_tmul]

/-- Along pure-tensor families `1 ⊗ₜ v₁ i` and `1 ⊗ₜ v₂ j`, the Gram matrix of the homogeneous
scalar extension `BilinMap.baseChange A D` applies `p ↦ 1 ⊗ₜ p` entrywise to the Gram matrix of
`D`. -/
@[simp]
theorem BilinMap.toMatrix₂Aux_baseChange_one_tmul {n m : Type*} (D : BilinMap R M₁ P)
    (v₁ : n → M₁) (v₂ : m → M₁) :
    toMatrix₂Aux A (fun i ↦ (1 : A) ⊗ₜ[R] v₁ i) (fun j ↦ (1 : A) ⊗ₜ[R] v₂ j)
        (BilinMap.baseChange A D) =
      (toMatrix₂Aux R v₁ v₂ D).map (TensorProduct.mk R A P 1) := by
  rw [BilinMap.baseChange_eq_baseChange₂, toMatrix₂Aux_baseChange₂_one_tmul]

/-- Along base-changed bases `b₁.baseChange A` and `b₂.baseChange A`, the Gram matrix of the
homogeneous scalar extension `BilinMap.baseChange A D` applies `p ↦ 1 ⊗ₜ p` entrywise to the Gram
matrix of `D` along `b₁` and `b₂`. -/
@[simp]
theorem BilinMap.toMatrix₂Aux_baseChange_baseChange_basis {ι₁ ι₂ : Type*}
    (D : BilinMap R M₁ P) (b₁ : Module.Basis ι₁ R M₁) (b₂ : Module.Basis ι₂ R M₁) :
    toMatrix₂Aux A (b₁.baseChange A : ι₁ → A ⊗[R] M₁) (b₂.baseChange A : ι₂ → A ⊗[R] M₁)
        (BilinMap.baseChange A D) =
      (toMatrix₂Aux R (b₁ : ι₁ → M₁) (b₂ : ι₂ → M₁) D).map (TensorProduct.mk R A P 1) := by
  rw [BilinMap.baseChange_eq_baseChange₂, toMatrix₂Aux_baseChange₂_baseChange_basis]

end BaseChange₂

end BaseChangeGram

section Determinant

variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommMonoid M] [Module R M]

/-- Under a change from a finite `R`-basis `b` of `M` to an `ι`-indexed family `b'` (in particular,
another `ι`-indexed `R`-basis of `M`), the Gram determinant of an `R`-bilinear map
`B : M →ₗ[R] M →ₗ[R] S` into a commutative `R`-algebra `S` scales by the square of the coordinate
determinant `(b.toMatrix b').det` pushed along `algebraMap R S`. -/
theorem det_toMatrix₂Aux_basis_change {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : M →ₗ[R] M →ₗ[R] S) (b : Module.Basis ι R M) (b' : ι → M) :
    (toMatrix₂Aux R b' b' B).det =
      algebraMap R S ((b.toMatrix b').det) ^ 2 *
        (toMatrix₂Aux R (b : ι → M) (b : ι → M) B).det := by
  rw [← toMatrix₂Aux_mul_map_basis_toMatrix B b b b' b', Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, ← RingHom.mapMatrix_apply, ← RingHom.map_det]
  ring

/-- Whether the Gram determinant of `B : M →ₗ[R] M →ₗ[R] S` is a unit in `S` is independent of the
choice of finite `R`-basis of `M`, including across distinct finite index types. -/
theorem isUnit_det_toMatrix₂Aux_iff {ι ι' : Type*} [Fintype ι] [DecidableEq ι] [Fintype ι']
    [DecidableEq ι'] (B : M →ₗ[R] M →ₗ[R] S) (b : Module.Basis ι R M)
    (b' : Module.Basis ι' R M) :
    IsUnit (toMatrix₂Aux R (b' : ι' → M) (b' : ι' → M) B).det ↔
      IsUnit (toMatrix₂Aux R (b : ι → M) (b : ι → M) B).det := by
  by_cases hR : Nontrivial R
  · let e : ι ≃ ι' :=
      (Pi.basisFun R ι).indexEquiv
        ((Pi.basisFun R ι').map (b.equivFun.symm.trans b'.equivFun).symm)
    let c : Module.Basis ι' R M := b.reindex e
    have hcb : (toMatrix₂Aux R (c : ι' → M) (c : ι' → M) B).det =
        (toMatrix₂Aux R (b : ι → M) (b : ι → M) B).det := by
      simp [c, Module.Basis.coe_reindex]
    have hunitR : IsUnit (c.toMatrix b').det :=
      IsUnit.of_mul_eq_one (b'.toMatrix c).det <| by
        rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]
    have hunitS : IsUnit (algebraMap R S (c.toMatrix b').det ^ 2) :=
      (hunitR.map (algebraMap R S)).pow 2
    rw [← hcb, det_toMatrix₂Aux_basis_change B c b', hunitS.mul_left_iff]
  · rw [not_nontrivial_iff_subsingleton] at hR
    have : Subsingleton S := RingHom.codomain_trivial (algebraMap R S)
    exact ⟨fun _ ↦ isUnit_of_subsingleton _, fun _ ↦ isUnit_of_subsingleton _⟩

end Determinant

section Witnesses

/-- Non-vacuity witness on the rank-2 `ℚ`-module `Fin 2 → ℚ` valued in `ℚ × ℚ`: under a
non-unimodular basis scaling (and reindexing across `Fin 2` and `Bool`),
`det_toMatrix₂Aux_basis_change` scales an invertible Gram determinant by a non-identity unit
`16 ≠ 1`, while a second nonzero pairing has a nonzero non-unit Gram determinant in both bases. -/
theorem exists_det_toMatrix₂Aux_basis_change_ne :
    ∃ (b b' : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ)) (c : Module.Basis Bool ℚ (Fin 2 → ℚ))
      (B B₀ : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (ℚ × ℚ)),
      IsUnit (toMatrix₂Aux ℚ (b : Fin 2 → Fin 2 → ℚ) (b : Fin 2 → Fin 2 → ℚ) B).det ∧
      IsUnit (toMatrix₂Aux ℚ (c : Bool → Fin 2 → ℚ) (c : Bool → Fin 2 → ℚ) B).det ∧
      (toMatrix₂Aux ℚ (b' : Fin 2 → Fin 2 → ℚ) (b' : Fin 2 → Fin 2 → ℚ) B).det ≠
        (toMatrix₂Aux ℚ (b : Fin 2 → Fin 2 → ℚ) (b : Fin 2 → Fin 2 → ℚ) B).det ∧
      (toMatrix₂Aux ℚ (b : Fin 2 → Fin 2 → ℚ) (b : Fin 2 → Fin 2 → ℚ) B₀).det ≠ 0 ∧
      ¬ IsUnit (toMatrix₂Aux ℚ (b : Fin 2 → Fin 2 → ℚ) (b : Fin 2 → Fin 2 → ℚ) B₀).det ∧
      ¬ IsUnit (toMatrix₂Aux ℚ (c : Bool → Fin 2 → ℚ) (c : Bool → Fin 2 → ℚ) B₀).det := by
  let b : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := Pi.basisFun ℚ (Fin 2)
  let u : ℚˣ := Units.mk0 2 (by norm_num)
  let b' : Module.Basis (Fin 2) ℚ (Fin 2 → ℚ) := b.map (u • LinearEquiv.refl ℚ (Fin 2 → ℚ))
  let c : Module.Basis Bool ℚ (Fin 2 → ℚ) := b'.reindex finTwoEquiv
  let G : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) :=
    Matrix.diagonal fun i ↦ if i = 0 then ((1 : ℚ), (2 : ℚ)) else ((3 : ℚ), (1 : ℚ))
  let G₀ : Matrix (Fin 2) (Fin 2) (ℚ × ℚ) :=
    Matrix.diagonal fun _ ↦ ((1 : ℚ), (0 : ℚ))
  let B : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (ℚ × ℚ) := Matrix.toLinearMap₂ b b G
  let B₀ : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (ℚ × ℚ) := Matrix.toLinearMap₂ b b G₀
  have hbG : toMatrix₂Aux ℚ (b : Fin 2 → Fin 2 → ℚ) (b : Fin 2 → Fin 2 → ℚ) B = G :=
    Matrix.ext fun i j ↦ Matrix.toLinearMap₂_apply_basis b b G i j
  have hbG₀ : toMatrix₂Aux ℚ (b : Fin 2 → Fin 2 → ℚ) (b : Fin 2 → Fin 2 → ℚ) B₀ = G₀ :=
    Matrix.ext fun i j ↦ Matrix.toLinearMap₂_apply_basis b b G₀ i j
  have hdetG : G.det = ((3 : ℚ), (2 : ℚ)) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    ext <;> norm_num [G]
  have hdetG₀ : G₀.det = ((1 : ℚ), (0 : ℚ)) := by
    rw [Matrix.det_diagonal, Fin.prod_univ_two]
    ext <;> norm_num [G₀]
  have hcb : b.toMatrix b' = Matrix.diagonal fun _ ↦ (2 : ℚ) := by
    ext i j
    simp [b, b', u, Module.Basis.toMatrix_apply, Matrix.diagonal_apply, Pi.single_apply]
  have hdetcb : (b.toMatrix b').det = 4 := by
    rw [hcb, Matrix.det_diagonal, Fin.prod_univ_two]
    norm_num
  have hunitB : IsUnit (toMatrix₂Aux ℚ (b : Fin 2 → Fin 2 → ℚ) (b : Fin 2 → Fin 2 → ℚ) B).det := by
    rw [hbG, hdetG]
    exact IsUnit.of_mul_eq_one ((1 / 3 : ℚ), (1 / 2 : ℚ)) (by ext <;> norm_num)
  have hnotUnitB₀ :
      ¬ IsUnit (toMatrix₂Aux ℚ (b : Fin 2 → Fin 2 → ℚ) (b : Fin 2 → Fin 2 → ℚ) B₀).det := by
    rw [hbG₀, hdetG₀]
    rintro ⟨v, hv⟩
    have hmul : (v : ℚ × ℚ).2 * ((v⁻¹ : (ℚ × ℚ)ˣ) : ℚ × ℚ).2 = 1 := by
      rw [← Prod.snd_mul, Units.mul_inv]
      rfl
    rw [congrArg Prod.snd hv, zero_mul] at hmul
    exact zero_ne_one hmul
  refine ⟨b, b', c, B, B₀, hunitB, (isUnit_det_toMatrix₂Aux_iff B b c).mpr hunitB, ?_, ?_,
    hnotUnitB₀, mt (isUnit_det_toMatrix₂Aux_iff B₀ b c).mp hnotUnitB₀⟩
  · rw [det_toMatrix₂Aux_basis_change B b b', hbG, hdetG, hdetcb]
    intro heq
    have h1 := congrArg Prod.fst heq
    norm_num [Algebra.algebraMap_eq_smul_one] at h1
  · rw [hbG₀, hdetG₀]
    intro hzero
    have h1 := congrArg Prod.fst hzero
    norm_num at h1

/-- Non-vacuity witness on `Fin 2 → ℤ`: exhibits both a nonzero symmetric bilinear map (symmetric
Gram matrix) and a nonzero alternating bilinear map (skew-symmetric Gram matrix with zero diagonal
that is not equal to its transpose). -/
theorem exists_symm_and_isAlt_toMatrix₂Aux :
    ∃ (b : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ))
      (B₁ B₂ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ),
      B₁ ≠ 0 ∧ B₁.flip = B₁ ∧
      (toMatrix₂Aux ℤ (b : Fin 2 → Fin 2 → ℤ) (b : Fin 2 → Fin 2 → ℤ) B₁)ᵀ =
        toMatrix₂Aux ℤ (b : Fin 2 → Fin 2 → ℤ) (b : Fin 2 → Fin 2 → ℤ) B₁ ∧
      B₂.IsAlt ∧ B₂.flip ≠ B₂ ∧
      (toMatrix₂Aux ℤ (b : Fin 2 → Fin 2 → ℤ) (b : Fin 2 → Fin 2 → ℤ) B₂)ᵀ =
        -toMatrix₂Aux ℤ (b : Fin 2 → Fin 2 → ℤ) (b : Fin 2 → Fin 2 → ℤ) B₂ := by
  let b : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) := Pi.basisFun ℤ (Fin 2)
  let B₁ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ := Matrix.toLinearMap₂ b b 1
  let J : Matrix (Fin 2) (Fin 2) ℤ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0
  let B₂ : (Fin 2 → ℤ) →ₗ[ℤ] (Fin 2 → ℤ) →ₗ[ℤ] ℤ := Matrix.toLinearMap₂ b b J
  have hM₁ : toMatrix₂Aux ℤ (b : Fin 2 → Fin 2 → ℤ) (b : Fin 2 → Fin 2 → ℤ) B₁ = 1 :=
    Matrix.ext fun i j ↦ Matrix.toLinearMap₂_apply_basis b b 1 i j
  have hM₂ : toMatrix₂Aux ℤ (b : Fin 2 → Fin 2 → ℤ) (b : Fin 2 → Fin 2 → ℤ) B₂ = J :=
    Matrix.ext fun i j ↦ Matrix.toLinearMap₂_apply_basis b b J i j
  have hSymm₁ :
      (toMatrix₂Aux ℤ (b : Fin 2 → Fin 2 → ℤ) (b : Fin 2 → Fin 2 → ℤ) B₁)ᵀ =
        toMatrix₂Aux ℤ (b : Fin 2 → Fin 2 → ℤ) (b : Fin 2 → Fin 2 → ℤ) B₁ := by
    rw [hM₁, Matrix.transpose_one]
  have hAlt₂ : B₂.IsAlt := by
    intro v
    simp [b, B₂, Matrix.toLinearMap₂_apply, Fin.sum_univ_two, J, mul_comm]
  refine ⟨b, B₁, B₂, ?_, (flip_eq_self_iff_transpose_toMatrix₂Aux_eq b B₁).mpr hSymm₁, hSymm₁,
    hAlt₂, ?_, hAlt₂.transpose_toMatrix₂Aux _⟩
  · intro hzero
    have h00 := congr($hM₁ 0 0)
    simp [hzero] at h00
  · rw [Ne, flip_eq_self_iff_transpose_toMatrix₂Aux_eq b B₂, hM₂]
    intro hJT
    have h01 := congr($hJT 0 1)
    simp [J] at h01

end Witnesses

end LinearMap

end
