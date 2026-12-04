module

public import TauCeti.Algebra.Category.ModuleCat.CartanMap.ExtEuler
public import TauCeti.Algebra.Homology.EulerCharacteristic.ExtEuler.ModuleResolution
public import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.CartanMap.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.UnimodularCartanMatrix
public import TauCeti.RepresentationTheory.Quiver.Kronecker.Basic
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Projective
public import TauCeti.RepresentationTheory.Quiver.Reflection.Admissible
public import TauCeti.RepresentationTheory.Quiver.Reflection.Coxeter

import TauCeti.RepresentationTheory.GrothendieckGroup.EulerDuality
import TauCeti.RepresentationTheory.GrothendieckGroup.ExtEulerMatrix
import TauCeti.RepresentationTheory.GrothendieckGroup.Quiver.CartanMap.Matrix

/-!
# Projective Hom Forms and Homological Coxeter Transformations

Over a finite-dimensional algebra $A$ over a field $k$, this module develops the projective
$\mathrm{Hom}$-bilinear form on $K_0(\mathrm{proj}\text{-}A)$, the homological Coxeter matrix and
Coxeter automorphism on $G_0(\mathrm{mod}\text{-}A)$, Serre--Nakayama asymmetry and auto-isometry
of the homological Euler form, and the Bernstein--Gelfand--Ponomarev agreement theorem with quiver
reflection Coxeter transformations along sink-admissible vertex enumerations.

## Main declarations

- `TauCeti.projectiveHomPairing`, `TauCeti.projectiveHomMatrix`,
  `TauCeti.projectiveHomMatrix_eq_diagonal_mul_cartanMatrix`,
  `TauCeti.projectiveHomMatrix_eq_cartanMatrix`: the $\mathbb{Z}$-bilinear projective
  $\mathrm{Hom}$-form on $K_0(\mathrm{proj}\text{-}A)$, its matrix, and
  $H = \mathrm{diag}(d_i)\, C$.
- `TauCeti.glCoxeter`, `TauCeti.det_glCoxeter_int`, `TauCeti.cartanMatrixGL`,
  `TauCeti.cartanCoxeterMatrix`, `TauCeti.inverseCartanCoxeterMatrix`,
  `TauCeti.cartanCoxeterMatrix_mul_cartanMatrix`, `TauCeti.det_cartanCoxeterMatrix`,
  `TauCeti.cartanCoxeterEquiv`, `TauCeti.cartanCoxeterEquiv_cartanMap_of`: the homological Coxeter
  matrix $\Phi = -C^{\mathsf{T}} C^{-1}$, its integral inverse $-C (C^{-1})^{\mathsf{T}}$, its
  determinant $(-1)^{|I|}$, and the induced Coxeter automorphism of $G_0(\mathrm{mod}\text{-}R)$.
- `TauCeti.extEulerPairing_eq_neg_flip_cartanCoxeterEquiv`,
  `TauCeti.extEulerPairing_cartanCoxeterEquiv`,
  `TauCeti.extEulerPairing_add_flip_cartanCoxeterEquiv`,
  `TauCeti.extEulerPairing_self_cartanCoxeterEquiv`: Serre--Euler asymmetry
  $\chi(x, y) = -\chi(y, \Phi x)$, Euler auto-isometry $\chi(\Phi x, \Phi y) = \chi(x, y)$, and
  invariance of the symmetrized and quadratic Euler forms for split simple modules.
- `TauCeti.IsSinkAdmissibleEnumeration`,
  `TauCeti.one_sub_arrowMatrix_mulVec_vertexPreReflectionList`,
  `TauCeti.toMatrix_vertexPreReflectionList_eq_cartanCoxeterMatrix`,
  `TauCeti.pathAlgebraDimensionVectorK0Equiv_cartanCoxeterEquiv`,
  `TauCeti.cartanCoxeterMatrix_kronecker_A2_order_three`: sink-admissible vertex enumerations,
  the Bernstein--Gelfand--Ponomarev identity $(1 - A) c(d) = -(1 - A^{\mathsf{T}}) d$, agreement
  with `cartanCoxeterMatrix` on finite-dimensional path algebras, dimension-vector equivariance,
  and exact order $3$ on $A_2$.
-/

public section

open CategoryTheory CategoryTheory.Limits
open scoped BigOperators Matrix ModuleCat.Algebra

universe w v u

namespace TauCeti

/-! ### 1. Projective Hom Bilinear Form and Projective Hom Matrix vs Cartan Matrix -/

section ProjectiveHomPairing
variable (k : Type*) [Field k] (A : Type u) [Ring A] [Algebra k A] [Module.Finite k A]

/-- **The projective Hom bilinear form** on `K₀(proj A)`, pulling back
`TauCeti.projectiveExtEuler k A` along `TauCeti.cartanMap A` on the second variable. -/
noncomputable def projectiveHomPairing :
    LinearMap.BilinForm ℤ (ExactK0.{u} (finiteProjectiveModulesExactStructure A)) :=
  (projectiveExtEuler k A).compl₂ (cartanMap A).toIntLinearMap

/-- Definitional unfolding of `TauCeti.projectiveHomPairing`. -/
theorem projectiveHomPairing_def :
    projectiveHomPairing k A = (projectiveExtEuler k A).compl₂ (cartanMap A).toIntLinearMap := (rfl)

/-- Evaluation of `TauCeti.projectiveHomPairing` via `projectiveExtEuler` and `cartanMap`. -/
theorem projectiveHomPairing_apply
    (x y : ExactK0.{u} (finiteProjectiveModulesExactStructure A)) :
    projectiveHomPairing k A x y = projectiveExtEuler k A x (cartanMap A y) := (rfl)

/-- **On classes of finitely generated projectives, `projectiveHomPairing` reads `dim_k Hom_A`.** -/
@[simp, grind =]
theorem projectiveHomPairing_of_of (P Q : (finiteProjectiveModules A).FullSubcategory) :
    projectiveHomPairing k A (ExactK0.of P) (ExactK0.of Q) =
      Module.finrank k (P.obj →ₗ[A] Q.obj) := by
  rw [projectiveHomPairing_apply, cartanMap_of, projectiveExtEuler_of_of]

/-- `TauCeti.projectiveHomPairing` is uniquely determined by its values on projective classes. -/
theorem projectiveHomPairing_unique
    (B : LinearMap.BilinForm ℤ (ExactK0.{u} (finiteProjectiveModulesExactStructure A)))
    (hB : ∀ P Q : (finiteProjectiveModules A).FullSubcategory,
      B (ExactK0.of P) (ExactK0.of Q) = Module.finrank k (P.obj →ₗ[A] Q.obj)) :
    B = projectiveHomPairing k A :=
  LinearMap.toAddMonoidHom_injective <| ExactK0.hom_ext fun P ↦
    LinearMap.toAddMonoidHom_injective <| ExactK0.hom_ext fun Q ↦
      (hB P Q).trans (projectiveHomPairing_of_of k A P Q).symm

end ProjectiveHomPairing

section ProjectiveHomMatrixDef
variable (k : Type*) [Field k] {A : Type u} [Ring A] [Algebra k A] {I : Type v}
  (P : I → (finiteProjectiveModules A).FullSubcategory)

/-- **The projective Hom matrix** of an indexed family `P` of finitely generated projective
`A`-modules over a finite-dimensional `k`-algebra `A`, defined as the Gram matrix of
`TauCeti.projectiveHomPairing` with `(i, j)` entry `dim_k Hom_A(P i, P j)`. -/
noncomputable def projectiveHomMatrix [Module.Finite k A] : Matrix I I ℤ :=
  Matrix.of fun i j ↦
    projectiveHomPairing k A (ExactK0.of.{u, u, u + 1} (P i)) (ExactK0.of.{u, u, u + 1} (P j))

/-- Definitional unfolding of `TauCeti.projectiveHomMatrix`. -/
theorem projectiveHomMatrix_def [Module.Finite k A] :
    projectiveHomMatrix k P =
      Matrix.of fun i j ↦
        projectiveHomPairing k A (ExactK0.of.{u, u, u + 1} (P i))
          (ExactK0.of.{u, u, u + 1} (P j)) := (rfl)

/-- Entry `(i, j)` of `TauCeti.projectiveHomMatrix` equals `dim_k Hom_A(P i, P j)`. -/
@[simp, grind =]
theorem projectiveHomMatrix_apply [Module.Finite k A] (i j : I) :
    projectiveHomMatrix k P i j = (Module.finrank k ((P i).obj →ₗ[A] (P j).obj) : ℤ) :=
  projectiveHomPairing_of_of k A (P i) (P j)

end ProjectiveHomMatrixDef

section ProjectiveHomMatrixCartan
variable {k : Type*} [Field k] {A : Type u} [Ring A] [Algebra k A] [Module.Finite k A]
  [IsArtinianRing A] {I : Type v} [Fintype I]
  (P : I → (finiteProjectiveModules A).FullSubcategory)
  (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
  (hind : ∀ i, IsIndecomposableModule A (P i).obj)
  (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
  (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
  (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
  (hSexhaustive : IsExhaustiveSimpleFamily S)

/-- `TauCeti.projectiveHomMatrix` is the Gram matrix of `TauCeti.projectiveHomPairing` in the
indecomposable-projective class basis of `K₀(proj A)`. -/
theorem projectiveHomMatrix_eq_toMatrix [DecidableEq I] :
    projectiveHomMatrix k P =
      LinearMap.BilinForm.toMatrix
        (indecomposableProjectiveClassBasis P hind hPnoniso hPexhaustive)
        (projectiveHomPairing k A) := by ext i j; simp

/-- **Entrywise comparison of the projective Hom matrix and the Cartan matrix**: when `P i ⟶ S i`
are projective covers of simple `A`-modules,
`dim_k Hom_A(P i, P j) = [P j : S i] · dim_k End_A(S i)`. -/
theorem projectiveHomMatrix_apply_eq_cartanMatrix_mul_finrank
    {f : ∀ i, (P i).obj →ₗ[A] S i} (hf : ∀ i, IsProjectiveCover (f i)) (i j : I) :
    projectiveHomMatrix k P i j =
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i j *
        Module.finrank k (Module.End A (S i)) := by
  rw [projectiveHomMatrix_apply, ← projectiveHomPairing_of_of, projectiveHomPairing_apply,
    (hf i).projectiveExtEuler_of_eq_jordanHolderCoordinate_mul, cartanMap_of,
    jordanHolderCoordinate_of, cartanMatrix_apply]

/-- **Matrix factorization `H = diag(dim_k End_A(S i)) * C`** over a general base field `k`. -/
theorem projectiveHomMatrix_eq_diagonal_mul_cartanMatrix [DecidableEq I]
    {f : ∀ i, (P i).obj →ₗ[A] S i} (hf : ∀ i, IsProjectiveCover (f i)) :
    projectiveHomMatrix k P =
      Matrix.diagonal (fun i ↦ (Module.finrank k (Module.End A (S i)) : ℤ)) *
        cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive := by
  ext i j; rw [Matrix.diagonal_mul, mul_comm]
  exact projectiveHomMatrix_apply_eq_cartanMatrix_mul_finrank P S hind hPnoniso hPexhaustive
    hSnoniso hSexhaustive hf i j

/-- **For split simple modules (`dim_k End_A(S i) = 1`), `projectiveHomMatrix` equals
`cartanMatrix`.** -/
theorem projectiveHomMatrix_eq_cartanMatrix
    {f : ∀ i, (P i).obj →ₗ[A] S i} (hf : ∀ i, IsProjectiveCover (f i))
    (hend : ∀ i, Module.finrank k (Module.End A (S i)) = 1) :
    projectiveHomMatrix k P =
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive := by
  classical
  rw [projectiveHomMatrix_eq_diagonal_mul_cartanMatrix P S hind hPnoniso hPexhaustive
    hSnoniso hSexhaustive hf]; simp [hend]

end ProjectiveHomMatrixCartan

/-! ### 2. Homological Coxeter Matrix `cartanCoxeterMatrix` and Automorphism `cartanCoxeterEquiv` -/

section GeneralMatrixCoxeter
variable {I : Type v} [Fintype I] [DecidableEq I] {R : Type u} [CommRing R]

/-- **Algebraic Coxeter element** `Φ_C = -Cᵀ * C⁻¹` in `GL I R` attached to any invertible matrix
`C : Matrix.GeneralLinearGroup I R`. -/
def glCoxeter (C : Matrix.GeneralLinearGroup I R) : Matrix.GeneralLinearGroup I R :=
  ⟨-C.valᵀ * C⁻¹.val, -C.val * C⁻¹.valᵀ,
    by
      have hC := congrArg Matrix.transpose C.inv_mul
      rw [Matrix.transpose_mul, Matrix.transpose_one] at hC
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      calc C.valᵀ * C⁻¹.val * (C.val * C⁻¹.valᵀ)
          = C.valᵀ * ((C⁻¹.val * C.val) * C⁻¹.valᵀ) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [C.inv_mul, Matrix.one_mul, hC],
    by
      have hC := congrArg Matrix.transpose C.mul_inv
      rw [Matrix.transpose_mul, Matrix.transpose_one] at hC
      simp only [Matrix.neg_mul, Matrix.mul_neg, neg_neg]
      calc C.val * C⁻¹.valᵀ * (C.valᵀ * C⁻¹.val)
          = C.val * ((C⁻¹.valᵀ * C.valᵀ) * C⁻¹.val) := by simp only [Matrix.mul_assoc]
        _ = 1 := by rw [hC, Matrix.one_mul, C.mul_inv]⟩

/-- Underlying matrix of `TauCeti.glCoxeter C`: `(glCoxeter C).val = -Cᵀ * C⁻¹`. -/
@[simp, grind =]
theorem glCoxeter_val (C : Matrix.GeneralLinearGroup I R) :
    (glCoxeter C).val = -C.valᵀ * C⁻¹.val := (rfl)

/-- **Inverse algebraic Coxeter identity**: `(glCoxeter C)⁻¹.val = -C * C⁻ᵀ`. -/
@[grind =]
theorem glCoxeter_inv_val (C : Matrix.GeneralLinearGroup I R) :
    (glCoxeter C)⁻¹.val = -C.val * C⁻¹.valᵀ := (rfl)

/-- **Defining relation `(glCoxeter C) * C = -Cᵀ`** for any `C : Matrix.GeneralLinearGroup I R`. -/
@[grind =]
theorem glCoxeter_val_mul (C : Matrix.GeneralLinearGroup I R) :
    (glCoxeter C).val * C.val = -C.valᵀ := by
  rw [glCoxeter_val, Matrix.mul_assoc, C.inv_mul, Matrix.mul_one]

/-- Companion relation `(glCoxeter C)⁻¹ * Cᵀ = -C` for any `C : Matrix.GeneralLinearGroup I R`. -/
@[grind =]
theorem glCoxeter_inv_val_mul_transpose (C : Matrix.GeneralLinearGroup I R) :
    (glCoxeter C)⁻¹.val * C.valᵀ = -C.val := by
  have hC := congrArg Matrix.transpose C.mul_inv
  rw [Matrix.transpose_mul, Matrix.transpose_one] at hC
  rw [glCoxeter_inv_val, Matrix.mul_assoc, hC, Matrix.mul_one]

/-- Over a commutative ring `R`, `det(Φ_C) = (-1)^|I|` whenever `(det C)² = 1` (in particular for
every `C : Matrix.GeneralLinearGroup I ℤ`). -/
theorem det_glCoxeter_of_det_mul_self_eq_one (C : Matrix.GeneralLinearGroup I R)
    (hsq : C.val.det * C.val.det = 1) :
    (glCoxeter C).val.det = (-1 : R) ^ Fintype.card I := by
  have hdet1 : C.val.det * C⁻¹.val.det = 1 := by
    rw [← Matrix.det_mul, C.mul_inv, Matrix.det_one]
  have hCinv : C⁻¹.val.det = C.val.det := by
    calc C⁻¹.val.det = (C.val.det * C.val.det) * C⁻¹.val.det := by rw [hsq, one_mul]
      _ = C.val.det * (C.val.det * C⁻¹.val.det) := mul_assoc _ _ _
      _ = C.val.det := by rw [hdet1, mul_one]
  rw [glCoxeter_val, Matrix.det_mul, Matrix.det_neg, Matrix.det_transpose, hCinv,
    mul_assoc, hsq, mul_one]

/-- **Unconditional determinant formula `det(Φ_C) = (-1)^|I|` for every `C ∈ GL_I(ℤ)`.** -/
@[grind =]
theorem det_glCoxeter_int (C : Matrix.GeneralLinearGroup I ℤ) :
    (glCoxeter C).val.det = (-1 : ℤ) ^ Fintype.card I := by
  refine det_glCoxeter_of_det_mul_self_eq_one C ?_
  have hu : IsUnit C.val.det := .of_mul_eq_one C⁻¹.val.det
    (by rw [← Matrix.det_mul, C.mul_inv, Matrix.det_one])
  rcases Int.isUnit_iff.mp hu with hd | hd <;> rw [hd] <;> norm_num

end GeneralMatrixCoxeter

section HomologicalCoxeter
variable {R : Type u} [Ring R] [IsArtinianRing R] {I : Type v} [Fintype I] [DecidableEq I]
  (P : I → (finiteProjectiveModules R).FullSubcategory)
  (S : I → FGModuleCat.{u} R) [∀ i, IsSimpleModule R (S i)]
  (hind : ∀ i, IsIndecomposableModule R (P i).obj)
  (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[R] ↥(P j).obj))
  (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
  (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[R] S j))
  (hSexhaustive : IsExhaustiveSimpleFamily S)
  (h : ModuleCat.isFG R ≤
    (ExactStructure.abelian (ModuleCat.{u} R)).admitsFiniteResolution (finiteProjectiveModules R))

/-- **The homological Coxeter matrix** `Φ = -Cᵀ * C⁻¹` in the simple-class basis of `G₀(mod R)`
under `TauCeti`'s left-module convention `C i j = [P j : S i]`. -/
noncomputable def cartanCoxeterMatrix : Matrix I I ℤ :=
  -(cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive)ᵀ *
    inverseCartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h

/-- Definitional unfolding of `TauCeti.cartanCoxeterMatrix`. -/
theorem cartanCoxeterMatrix_def :
    cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h =
      -(cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive)ᵀ *
        inverseCartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h := (rfl)

/-- Entrywise expansion of `TauCeti.cartanCoxeterMatrix`. -/
theorem cartanCoxeterMatrix_apply (i j : I) :
    cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h i j =
      -∑ m, cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive m i *
        inverseCartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h m j := by
  simp [cartanCoxeterMatrix_def, Matrix.mul_apply]

/-- **The inverse homological Coxeter matrix** `Φ⁻¹ = -C * (C⁻¹)ᵀ` over `ℤ`. -/
noncomputable def inverseCartanCoxeterMatrix : Matrix I I ℤ :=
  -cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive *
    (inverseCartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h)ᵀ

/-- Definitional unfolding of `TauCeti.inverseCartanCoxeterMatrix`. -/
theorem inverseCartanCoxeterMatrix_def :
    inverseCartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h =
      -cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive *
        (inverseCartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h)ᵀ := (rfl)

/-- Entrywise expansion of `TauCeti.inverseCartanCoxeterMatrix`. -/
theorem inverseCartanCoxeterMatrix_apply (i j : I) :
    inverseCartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h i j =
      -∑ m, cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive i m *
        inverseCartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h j m := by
  simp [inverseCartanCoxeterMatrix_def, Matrix.mul_apply]

/-- Under finite projective resolutions, `TauCeti.cartanMatrix` bundled as an element of
`Matrix.GeneralLinearGroup I ℤ`. -/
noncomputable def cartanMatrixGL : Matrix.GeneralLinearGroup I ℤ :=
  ⟨cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive,
    inverseCartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h,
    cartanMatrix_mul_inverseCartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h,
    inverseCartanMatrix_mul_cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h⟩

/-- Underlying matrix of `TauCeti.cartanMatrixGL` is `TauCeti.cartanMatrix`. -/
@[simp, grind =]
theorem cartanMatrixGL_val :
    (cartanMatrixGL P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h).val =
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive := (rfl)

/-- Underlying inverse matrix of `TauCeti.cartanMatrixGL` is `TauCeti.inverseCartanMatrix`. -/
@[grind =]
theorem cartanMatrixGL_inv_val :
    (cartanMatrixGL P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h)⁻¹.val =
      inverseCartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h := (rfl)

/-- `TauCeti.cartanCoxeterMatrix` agrees with `TauCeti.glCoxeter` applied to `cartanMatrixGL`. -/
theorem cartanCoxeterMatrix_eq_glCoxeter :
    cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h =
      (glCoxeter (cartanMatrixGL P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h)).val :=
  (rfl)

/-- **Defining relation `Φ * C = -Cᵀ`** between the homological Coxeter matrix and the Cartan
matrix. -/
@[simp, grind =]
theorem cartanCoxeterMatrix_mul_cartanMatrix :
    cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h *
      cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive =
    -(cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive)ᵀ :=
  glCoxeter_val_mul (cartanMatrixGL P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h)

/-- Companion relation `Φ⁻¹ * Cᵀ = -C` for the inverse Coxeter matrix. -/
@[simp, grind =]
theorem inverseCartanCoxeterMatrix_mul_cartanMatrix_transpose :
    inverseCartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h *
      (cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive)ᵀ =
    -cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive :=
  glCoxeter_inv_val_mul_transpose
    (cartanMatrixGL P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h)

/-- `inverseCartanCoxeterMatrix` is a right inverse of `cartanCoxeterMatrix`. -/
@[simp, grind =]
theorem cartanCoxeterMatrix_mul_inverseCartanCoxeterMatrix :
    cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h *
      inverseCartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h = 1 :=
  (glCoxeter (cartanMatrixGL P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h)).mul_inv

/-- `inverseCartanCoxeterMatrix` is a left inverse of `cartanCoxeterMatrix`. -/
@[simp, grind =]
theorem inverseCartanCoxeterMatrix_mul_cartanCoxeterMatrix :
    inverseCartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h *
      cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h = 1 :=
  (glCoxeter (cartanMatrixGL P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h)).inv_mul

/-- Under finite projective resolutions, `TauCeti.cartanCoxeterMatrix` is invertible over `ℤ`. -/
theorem isUnit_cartanCoxeterMatrix :
    IsUnit (cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h) :=
  (glCoxeter (cartanMatrixGL P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h)).isUnit

/-- **Determinant of the homological Coxeter matrix**: `det Φ = (-1)^|I|`. -/
theorem det_cartanCoxeterMatrix :
    (cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h).det =
      (-1) ^ Fintype.card I :=
  det_glCoxeter_int (cartanMatrixGL P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h)

/-- **The homological Coxeter automorphism** of `G₀(mod R)` as a `ℤ`-linear equivalence, represented
by `TauCeti.cartanCoxeterMatrix` in `TauCeti.simpleClassBasis` with explicit inverse represented by
`TauCeti.inverseCartanCoxeterMatrix`. -/
noncomputable def cartanCoxeterEquiv :
    ExactK0.{u} (finiteModulesExactStructure R) ≃ₗ[ℤ]
      ExactK0.{u} (finiteModulesExactStructure R) :=
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  LinearEquiv.ofLinearMap
    (Matrix.toLin bS bS
      (cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h))
    (Matrix.toLin bS bS
      (inverseCartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h))
    (by rw [← Matrix.toLin_mul bS bS bS,
          cartanCoxeterMatrix_mul_inverseCartanCoxeterMatrix, Matrix.toLin_one])
    (by rw [← Matrix.toLin_mul bS bS bS,
          inverseCartanCoxeterMatrix_mul_cartanCoxeterMatrix, Matrix.toLin_one])

/-- Forward linear map of `TauCeti.cartanCoxeterEquiv` in terms of `Matrix.toLin`. -/
theorem cartanCoxeterEquiv_def :
    (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h).toLinearMap =
      Matrix.toLin (simpleClassBasis S hSnoniso hSexhaustive)
        (simpleClassBasis S hSnoniso hSexhaustive)
        (cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h) := (rfl)

/-- Inverse linear map of `TauCeti.cartanCoxeterEquiv` in terms of `Matrix.toLin`. -/
theorem cartanCoxeterEquiv_symm_def :
    (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h).symm.toLinearMap =
      Matrix.toLin (simpleClassBasis S hSnoniso hSexhaustive)
        (simpleClassBasis S hSnoniso hSexhaustive)
        (inverseCartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h) := (rfl)

/-- Matrix of `TauCeti.cartanCoxeterEquiv` in `TauCeti.simpleClassBasis`. -/
@[simp, grind =]
theorem toMatrix_cartanCoxeterEquiv :
    LinearMap.toMatrix (simpleClassBasis S hSnoniso hSexhaustive)
      (simpleClassBasis S hSnoniso hSexhaustive)
      (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h).toLinearMap =
    cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h :=
  LinearMap.toMatrix_toLin _ _ _

/-- Matrix of `TauCeti.cartanCoxeterEquiv.symm` in `TauCeti.simpleClassBasis`. -/
@[simp, grind =]
theorem toMatrix_cartanCoxeterEquiv_symm :
    LinearMap.toMatrix (simpleClassBasis S hSnoniso hSexhaustive)
      (simpleClassBasis S hSnoniso hSexhaustive)
      (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h).symm.toLinearMap =
    inverseCartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h :=
  LinearMap.toMatrix_toLin _ _ _

/-- **Coordinate action of `TauCeti.cartanCoxeterEquiv` in the simple-class basis**. -/
@[simp, grind =]
theorem simpleClassBasis_repr_cartanCoxeterEquiv
    (x : ExactK0.{u} (finiteModulesExactStructure R)) :
    ⇑((simpleClassBasis S hSnoniso hSexhaustive).repr
      (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h x)) =
    cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h *ᵥ
      ⇑((simpleClassBasis S hSnoniso hSexhaustive).repr x) := by
  have hm := LinearMap.toMatrix_mulVec_repr (simpleClassBasis S hSnoniso hSexhaustive)
    (simpleClassBasis S hSnoniso hSexhaustive)
    (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h).toLinearMap x
  rw [toMatrix_cartanCoxeterEquiv] at hm; exact hm.symm

/-- Coordinate action of `TauCeti.cartanCoxeterEquiv.symm` in the simple-class basis. -/
@[simp, grind =]
theorem simpleClassBasis_repr_cartanCoxeterEquiv_symm
    (x : ExactK0.{u} (finiteModulesExactStructure R)) :
    ⇑((simpleClassBasis S hSnoniso hSexhaustive).repr
      ((cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h).symm x)) =
    inverseCartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h *ᵥ
      ⇑((simpleClassBasis S hSnoniso hSexhaustive).repr x) := by
  have hm := LinearMap.toMatrix_mulVec_repr (simpleClassBasis S hSnoniso hSexhaustive)
    (simpleClassBasis S hSnoniso hSexhaustive)
    (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h).symm.toLinearMap x
  rw [toMatrix_cartanCoxeterEquiv_symm] at hm; exact hm.symm

/-- **Action of `TauCeti.cartanCoxeterEquiv` on the Cartan image of an indecomposable projective**:
`Φ(c([P j])) = - ∑ i, C j i • [S i]`. -/
theorem cartanCoxeterEquiv_cartanMap_of (j : I) :
    cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h
        (cartanMap R (ExactK0.of (P j))) =
      -∑ i, cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive j i •
        ExactK0.of (S i) := by
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  let C := cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
  let Φ := cartanCoxeterMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h
  apply bS.repr.injective; ext i
  have hrepr := congrFun (simpleClassBasis_repr_cartanCoxeterEquiv P S hind hPnoniso hPexhaustive
    hSnoniso hSexhaustive h (cartanMap R (ExactK0.of (P j)))) i
  have hcol : ⇑(bS.repr (cartanMap R (ExactK0.of (P j)))) = fun m ↦ C m j := by
    funext m; simp [bS, C, cartanMatrix_apply, cartanMap_of]
  have hmul : (Φ *ᵥ fun m ↦ C m j) i = -C j i := by
    rw [show (Φ *ᵥ fun m ↦ C m j) i = (Φ * C) i j by simp [Matrix.mulVec, dotProduct,
      Matrix.mul_apply], show Φ * C = -Cᵀ from cartanCoxeterMatrix_mul_cartanMatrix ..]; rfl
  have hlhs : (bS.repr (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h
      (cartanMap R (ExactK0.of (P j))))) i = -C j i := by rw [hrepr, hcol, hmul]
  have hrhs : (bS.repr (-∑ x, C j x • bS x)) i = -C j i := by
    rw [map_neg, Finsupp.neg_apply, bS.repr_sum_self]
  simpa only [bS, simpleClassBasis_apply] using hlhs.trans hrhs.symm

end HomologicalCoxeter

/-! ### 3. Serre--Nakayama Asymmetry and Auto-Isometry of the Homological Euler Form -/

section SerreEulerAsymmetry
variable {k : Type*} [Field k] {A : Type u} [Ring A] [Algebra k A] [FiniteDimensional k A]
  [IsArtinianRing A] {I : Type v} [Fintype I] [DecidableEq I]
  (P : I → (finiteProjectiveModules A).FullSubcategory)
  (S : I → FGModuleCat.{u} A) [∀ i, IsSimpleModule A (S i)]
  (hind : ∀ i, IsIndecomposableModule A (P i).obj)
  (hPnoniso : Pairwise fun i j ↦ IsEmpty (↥(P i).obj ≃ₗ[A] ↥(P j).obj))
  (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
  (hSnoniso : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[A] S j))
  (hSexhaustive : IsExhaustiveSimpleFamily S)

/-- **Serre--Euler asymmetry of the homological Euler form**: over a finite-dimensional `k`-algebra
`A` with projective covers `P i ⟶ S i`, split simple modules (`dim_k End_A(S i) = 1`), and finite
projective resolutions `h`, `χ(x, y) = -χ(y, Φ x)` for all `x, y : G₀(mod A)`. -/
theorem extEulerPairing_eq_neg_flip_cartanCoxeterEquiv
    {f : ∀ i, (P i).obj →ₗ[A] (S i).obj} (hf : ∀ i, IsProjectiveCover (f i))
    (hend : ∀ i, Module.finrank k (Module.End A (S i).obj) = 1)
    (h : ModuleCat.isFG A ≤ (ExactStructure.abelian (ModuleCat.{u} A)).admitsFiniteResolution
      (finiteProjectiveModules A))
    (x y : ExactK0.{u} (finiteModulesExactStructure A)) :
    extEulerPairing (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
        (isEulerAdmissibleOn_isFG k h)
        (finiteModulesExactK0Equiv A x) (finiteModulesExactK0Equiv A y) =
      -extEulerPairing (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
        (isEulerAdmissibleOn_isFG k h) (finiteModulesExactK0Equiv A y)
        (finiteModulesExactK0Equiv A
          (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h x)) := by
  let bS := simpleClassBasis S hSnoniso hSexhaustive
  let C := cartanMatrixGL P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h
  let e : ExactK0.{u} (finiteModulesExactStructure A) ≃ₗ[ℤ]
      ExactK0.{u} ((ExactStructure.abelian (ModuleCat.{u} A)).fullSubcategory _
        (isExtensionClosed_finiteModules A)) :=
    (finiteModulesExactK0Equiv A).toIntLinearEquiv
  let B : LinearMap.BilinForm ℤ (ExactK0.{u} (finiteModulesExactStructure A)) :=
    (extEulerBilinear (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
      (isEulerAdmissibleOn_isFG k h)).compl₁₂ e.toLinearMap e.toLinearMap
  have hB_mat : LinearMap.BilinForm.toMatrix bS B = C⁻¹.valᵀ := by
    rw [cartanMatrixGL_inv_val, ← extEulerMatrix_eq_inverseCartanMatrix_transpose P S hind hPnoniso
      hPexhaustive hSnoniso hSexhaustive hf hend h]; ext i j
    rw [LinearMap.BilinForm.toMatrix_apply, extEulerMatrix_apply, Module.Basis.map_apply,
      Module.Basis.map_apply, LinearMap.compl₁₂_apply, LinearEquiv.coe_coe, extEulerBilinear_apply]
  let Φ := cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h
  let B' := (B.compl₂ Φ.toLinearMap).flip
  suffices B = -B' by simpa [B, B', e, Φ] using LinearMap.congr_fun₂ this x y
  apply (LinearMap.BilinForm.toMatrix bS).injective; rw [map_neg, hB_mat]; ext i j
  have hC : C⁻¹.valᵀ * C.valᵀ = 1 := by
    simpa only [Matrix.transpose_mul, Matrix.transpose_one] using
      congrArg Matrix.transpose C.mul_inv
  have hprod : C⁻¹.valᵀ * (glCoxeter C).val = -C⁻¹.val := by
    rw [glCoxeter_val, Matrix.neg_mul, Matrix.mul_neg, ← Matrix.mul_assoc, hC, Matrix.one_mul]
  have hentry : ∑ m, C⁻¹.valᵀ j m * (glCoxeter C).val m i = -C⁻¹.val j i := by
    simpa only [Matrix.mul_apply, Matrix.neg_apply] using congrFun₂ hprod j i
  rw [Matrix.neg_apply, LinearMap.BilinForm.toMatrix_apply]
  change C⁻¹.valᵀ i j = -B (bS j) (Matrix.toLin bS bS (glCoxeter C).val (bS i))
  rw [Matrix.toLin_self, map_sum, Matrix.transpose_apply, ← neg_eq_iff_eq_neg.mpr hentry]
  congr 1; refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [map_smul, smul_eq_mul, ← LinearMap.BilinForm.toMatrix_apply bS B, hB_mat, mul_comm]

/-- **Auto-isometry of the homological Euler form under `TauCeti.cartanCoxeterEquiv`**:
`χ(Φ x, Φ y) = χ(x, y)` for all `x, y : G₀(mod A)`. -/
theorem extEulerPairing_cartanCoxeterEquiv
    {f : ∀ i, (P i).obj →ₗ[A] (S i).obj} (hf : ∀ i, IsProjectiveCover (f i))
    (hend : ∀ i, Module.finrank k (Module.End A (S i).obj) = 1)
    (h : ModuleCat.isFG A ≤ (ExactStructure.abelian (ModuleCat.{u} A)).admitsFiniteResolution
      (finiteProjectiveModules A))
    (x y : ExactK0.{u} (finiteModulesExactStructure A)) :
    extEulerPairing (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
        (isEulerAdmissibleOn_isFG k h)
        (finiteModulesExactK0Equiv A
          (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h x))
        (finiteModulesExactK0Equiv A
          (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h y)) =
      extEulerPairing (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
        (isEulerAdmissibleOn_isFG k h)
        (finiteModulesExactK0Equiv A x) (finiteModulesExactK0Equiv A y) := by
  rw [← neg_eq_iff_eq_neg.mpr (extEulerPairing_eq_neg_flip_cartanCoxeterEquiv P S hind hPnoniso
      hPexhaustive hSnoniso hSexhaustive hf hend h y _),
    extEulerPairing_eq_neg_flip_cartanCoxeterEquiv P S hind hPnoniso hPexhaustive
      hSnoniso hSexhaustive hf hend h x y]

/-- **Invariance of the symmetrized Euler form** `χ(x, y) + χ(y, x)` under
`TauCeti.cartanCoxeterEquiv`. -/
theorem extEulerPairing_add_flip_cartanCoxeterEquiv
    {f : ∀ i, (P i).obj →ₗ[A] (S i).obj} (hf : ∀ i, IsProjectiveCover (f i))
    (hend : ∀ i, Module.finrank k (Module.End A (S i).obj) = 1)
    (h : ModuleCat.isFG A ≤ (ExactStructure.abelian (ModuleCat.{u} A)).admitsFiniteResolution
      (finiteProjectiveModules A))
    (x y : ExactK0.{u} (finiteModulesExactStructure A)) :
    extEulerPairing (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
        (isEulerAdmissibleOn_isFG k h)
        (finiteModulesExactK0Equiv A
          (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h x))
        (finiteModulesExactK0Equiv A
          (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h y)) +
      extEulerPairing (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
        (isEulerAdmissibleOn_isFG k h)
        (finiteModulesExactK0Equiv A
          (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h y))
        (finiteModulesExactK0Equiv A
          (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h x)) =
      extEulerPairing (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
        (isEulerAdmissibleOn_isFG k h)
        (finiteModulesExactK0Equiv A x) (finiteModulesExactK0Equiv A y) +
      extEulerPairing (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
        (isEulerAdmissibleOn_isFG k h)
        (finiteModulesExactK0Equiv A y) (finiteModulesExactK0Equiv A x) := by
  rw [extEulerPairing_cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
      hf hend h x y,
    extEulerPairing_cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
      hf hend h y x]

/-- **Invariance of the quadratic Euler form** `χ(x, x)` under `TauCeti.cartanCoxeterEquiv`. -/
theorem extEulerPairing_self_cartanCoxeterEquiv
    {f : ∀ i, (P i).obj →ₗ[A] (S i).obj} (hf : ∀ i, IsProjectiveCover (f i))
    (hend : ∀ i, Module.finrank k (Module.End A (S i).obj) = 1)
    (h : ModuleCat.isFG A ≤ (ExactStructure.abelian (ModuleCat.{u} A)).admitsFiniteResolution
      (finiteProjectiveModules A))
    (x : ExactK0.{u} (finiteModulesExactStructure A)) :
    extEulerPairing (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
        (isEulerAdmissibleOn_isFG k h)
        (finiteModulesExactK0Equiv A
          (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h x))
        (finiteModulesExactK0Equiv A
          (cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive h x)) =
      extEulerPairing (isExtensionClosed_finiteModules A) (isExtensionClosed_finiteModules A)
        (isEulerAdmissibleOn_isFG k h)
        (finiteModulesExactK0Equiv A x) (finiteModulesExactK0Equiv A x) :=
  extEulerPairing_cartanCoxeterEquiv P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
    hf hend h x x

end SerreEulerAsymmetry

/-! ### 4. Agreement with BGP Sink-Admissible Quiver Reflection Coxeter Transformations -/

section SinkAdmissibleEnumeration
variable {Q : Type u} [q : _root_.Quiver.{v} Q]

/-- **A sink-admissible enumeration of the vertices of a quiver `Q`**: a duplicate-free list
containing every vertex of `Q` such that no arrow runs from `l[a]` to `l[b]` for `a ≤ b`. -/
def IsSinkAdmissibleEnumeration (l : List Q) : Prop :=
  l.Nodup ∧ (∀ i : Q, i ∈ l) ∧ ∀ a b : Fin l.length, a ≤ b → IsEmpty (l[a] ⟶ l[b])

/-- Definitional unfolding of `TauCeti.IsSinkAdmissibleEnumeration`. -/
theorem isSinkAdmissibleEnumeration_def (l : List Q) :
    IsSinkAdmissibleEnumeration l =
      (l.Nodup ∧ (∀ i : Q, i ∈ l) ∧ ∀ a b : Fin l.length, a ≤ b → IsEmpty (l[a] ⟶ l[b])) := (rfl)

/-- Logical characterization of `TauCeti.IsSinkAdmissibleEnumeration`. -/
@[simp, grind =]
theorem isSinkAdmissibleEnumeration_iff {l : List Q} :
    IsSinkAdmissibleEnumeration l ↔
      l.Nodup ∧ (∀ i : Q, i ∈ l) ∧ ∀ a b : Fin l.length, a ≤ b → IsEmpty (l[a] ⟶ l[b]) := (Iff.rfl)

/-- Every vertex of a quiver admitting a sink-admissible enumeration is loopless. -/
theorem IsSinkAdmissibleEnumeration.isEmpty_hom_self {l : List Q}
    (hl : IsSinkAdmissibleEnumeration l) (i : Q) : IsEmpty (i ⟶ i) := by
  obtain ⟨a, ha⟩ := List.mem_iff_get.mp (hl.2.1 i); exact ha ▸ hl.2.2 a a le_rfl

/-- Along a sink-admissible enumeration, no arrow runs from an earlier entry to a later entry. -/
theorem IsSinkAdmissibleEnumeration.pairwise_isEmpty_hom {l : List Q}
    (hl : IsSinkAdmissibleEnumeration l) : l.Pairwise fun x y ↦ IsEmpty (x ⟶ y) :=
  List.pairwise_iff_get.mpr fun a b hab ↦ hl.2.2 a b hab.le

/-- Every `TauCeti.IsSinkAdmissibleEnumeration` is sink-admissible in the iterated quiver-reflection
sense `TauCeti.Quiver.IsSinkAdmissible`. -/
theorem IsSinkAdmissibleEnumeration.isSinkAdmissible {l : List Q}
    (hl : IsSinkAdmissibleEnumeration l) : Quiver.IsSinkAdmissible q l :=
  Quiver.isSinkAdmissible_of_pairwise_of_forall_mem q hl.1 hl.2.1
    hl.isEmpty_hom_self hl.pairwise_isEmpty_hom

/-- **Every finite acyclic quiver admits a sink-admissible vertex enumeration.** -/
theorem exists_isSinkAdmissibleEnumeration_of_isAcyclic [Finite Q]
    (hQ : Quiver.IsAcyclic Q) : ∃ l : List Q, IsSinkAdmissibleEnumeration l := by
  let _ : Fintype Q := Fintype.ofFinite Q
  obtain ⟨l, hnd, hmem, hp⟩ := hQ.exists_pairwise_isEmpty_hom Finset.univ
  exact ⟨l, hnd, fun i ↦ (hmem i).mpr (Finset.mem_univ i), fun a b hab ↦
    hab.eq_or_lt.elim (fun h ↦ h ▸ hQ.isEmpty_hom_self l[a]) (List.pairwise_iff_get.mp hp a b)⟩

end SinkAdmissibleEnumeration

section KroneckerAdmissibleWitnesses
open Quiver.Kronecker

/-- **Positive witness on the `A₂` quiver `Quiver.Kronecker (Fin 1)`**: `[tgt, src]` is a
sink-admissible enumeration (the sink `tgt` comes first, followed by the source `src`). -/
theorem isSinkAdmissibleEnumeration_kronecker_tgt_src :
    IsSinkAdmissibleEnumeration ([tgt, src] : List (Quiver.Kronecker (Fin 1))) := by
  refine ⟨by simp [src_ne_tgt.symm], fun v ↦ by cases v <;> simp, fun a b hab ↦ ?_⟩
  fin_cases a <;> fin_cases b
  · exact isEmpty_hom_from_tgt tgt
  · exact isEmpty_hom_from_tgt src
  · exact absurd hab (by decide)
  · exact isEmpty_hom_to_src src

/-- **Negative witness on the `A₂` quiver `Quiver.Kronecker (Fin 1)`**: `[src, tgt]` is not a
sink-admissible enumeration because the unique arrow runs forward from `src` to `tgt`. -/
theorem not_isSinkAdmissibleEnumeration_kronecker_src_tgt :
    ¬ IsSinkAdmissibleEnumeration ([src, tgt] : List (Quiver.Kronecker (Fin 1))) := fun ⟨_, _, h⟩ ↦
  (h ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)).false (arrow 0)

end KroneckerAdmissibleWitnesses

section BGPMatrixTheorem
variable {Q : Type v} [Quiver.{w} Q] [Fintype Q] [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]

private lemma vertexPreReflectionList_coord_sub_sum_of_pairwise {l : List Q}
    (hnd : l.Nodup) (hloop : ∀ x ∈ l, IsEmpty (x ⟶ x))
    (hp : l.Pairwise fun x y ↦ IsEmpty (x ⟶ y)) (d : Q → ℤ) {i : Q} (hi : i ∈ l) :
    vertexPreReflectionList Q l d i -
        ∑ j ∈ l.toFinset, (Fintype.card (i ⟶ j) : ℤ) * vertexPreReflectionList Q l d j =
      -d i + ∑ j : Q, (Fintype.card (j ⟶ i) : ℤ) * d j +
        ∑ j ∈ Finset.univ \ l.toFinset, (Fintype.card (i ⟶ j) : ℤ) * d j := by
  induction l generalizing d with
  | nil => simp at hi
  | cons a t ih =>
    obtain ⟨hat, hnd⟩ := List.nodup_cons.mp hnd
    obtain ⟨hhead, hp⟩ := List.pairwise_cons.mp hp
    have hloop_a : IsEmpty (a ⟶ a) := hloop a (List.mem_cons_self ..)
    have hloop_t : ∀ x ∈ t, IsEmpty (x ⟶ x) := fun x hx ↦ hloop x (List.mem_cons_of_mem _ hx)
    simp_rw [vertexPreReflectionList_apply_cons]
    let d₁ := vertexPreReflection Q a d
    let d' := vertexPreReflectionList Q t d₁
    rw [List.toFinset_cons, Finset.sum_insert (List.mem_toFinset.not.mpr hat)]
    have hd'a : d' a = d₁ a := vertexPreReflectionList_apply_of_notMem Q hat d₁
    rcases List.mem_cons.mp hi with hia | hit
    · subst hia
      have hsum_t : ∑ j ∈ t.toFinset, (Fintype.card (i ⟶ j) : ℤ) * d' j = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          rw [Fintype.card_eq_zero_iff.mpr (hhead j (List.mem_toFinset.mp hj)),
            Nat.cast_zero, zero_mul]
      have hii : (Fintype.card (i ⟶ i) : ℤ) = 0 := by
        rw [Fintype.card_eq_zero_iff.mpr hloop_a, Nat.cast_zero]
      change d' i - ((Fintype.card (i ⟶ i) : ℤ) * d' i +
        ∑ j ∈ t.toFinset, (Fintype.card (i ⟶ j) : ℤ) * d' j) = _
      rw [hd'a, hii, zero_mul, zero_add, hsum_t, sub_zero,
        show d₁ i = -d i + ∑ v : Q, ((Fintype.card (i ⟶ v) : ℤ) +
          (Fintype.card (v ⟶ i) : ℤ)) * d v from vertexPreReflection_apply_self Q i d]
      have hsplit : ∑ v : Q, (Fintype.card (i ⟶ v) : ℤ) * d v =
          ∑ v ∈ Finset.univ \ insert i t.toFinset, (Fintype.card (i ⟶ v) : ℤ) * d v := by
        refine (Finset.sum_subset Finset.sdiff_subset fun v _ hv ↦ ?_).symm
        rw [Finset.mem_sdiff, not_and_or, not_not] at hv
        rcases hv with hvi | hvt
        · exact absurd (Finset.mem_univ v) hvi
        · rcases Finset.mem_insert.mp hvt with rfl | hvt'
          · rw [hii, zero_mul]
          · rw [Fintype.card_eq_zero_iff.mpr (hhead v (List.mem_toFinset.mp hvt')),
              Nat.cast_zero, zero_mul]
      simp only [add_mul, Finset.sum_add_distrib]; rw [hsplit]; ring
    · have hih := ih hnd hloop_t hp d₁ hit
      have hdi : d₁ i = d i := vertexPreReflection_apply_of_ne Q a d (fun h ↦ hat (h ▸ hit))
      have hai_zero : (Fintype.card (a ⟶ i) : ℤ) = 0 := by
        rw [Fintype.card_eq_zero_iff.mpr (hhead i hit), Nat.cast_zero]
      have hji : ∑ j : Q, (Fintype.card (j ⟶ i) : ℤ) * d₁ j =
          ∑ j : Q, (Fintype.card (j ⟶ i) : ℤ) * d j := Finset.sum_congr rfl fun j _ ↦ by
        by_cases hja : j = a
        · subst hja; rw [hai_zero, zero_mul, zero_mul]
        · rw [show d₁ j = d j from vertexPreReflection_apply_of_ne Q a d hja]
      have hsdiff : ∑ j ∈ Finset.univ \ t.toFinset, (Fintype.card (i ⟶ j) : ℤ) * d₁ j =
          (Fintype.card (i ⟶ a) : ℤ) * d₁ a +
            ∑ j ∈ Finset.univ \ insert a t.toFinset, (Fintype.card (i ⟶ j) : ℤ) * d j := by
        have ha_mem : a ∈ Finset.univ \ t.toFinset :=
          Finset.mem_sdiff.mpr ⟨Finset.mem_univ a, List.mem_toFinset.not.mpr hat⟩
        rw [← Finset.add_sum_erase _ _ ha_mem]; congr 1
        rw [show (Finset.univ \ t.toFinset).erase a = Finset.univ \ insert a t.toFinset by
          ext; simp]
        exact Finset.sum_congr rfl fun j hj ↦ by
          rw [show d₁ j = d j from vertexPreReflection_apply_of_ne Q a d fun h ↦ by simp [h] at hj]
      change d' i - ((Fintype.card (i ⟶ a) : ℤ) * d' a +
        ∑ j ∈ t.toFinset, (Fintype.card (i ⟶ j) : ℤ) * d' j) = _
      rw [hd'a]; linarith [hih, hdi, hji, hsdiff]

/-- **Bernstein--Gelfand--Ponomarev vector identity**: for every sink-admissible enumeration `l` of
a finite quiver `Q` and every integral dimension vector `d : Q → ℤ`,
`(1 - A) *ᵥ (vertexPreReflectionList Q l d) = -(1 - Aᵀ) *ᵥ d`, where `A i j = #(i ⟶ j)`. -/
theorem one_sub_arrowMatrix_mulVec_vertexPreReflectionList
    {l : List Q} (hl : IsSinkAdmissibleEnumeration l) (d : Q → ℤ) :
    (1 - Matrix.of fun i j : Q ↦ (Nat.card (i ⟶ j) : ℤ)) *ᵥ
      vertexPreReflectionList Q l d =
    -(1 - (Matrix.of fun i j : Q ↦ (Nat.card (i ⟶ j) : ℤ))ᵀ) *ᵥ d := by
  have htoFinset : l.toFinset = Finset.univ := by ext x; simp [hl.2.1 x]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.neg_mulVec, Matrix.sub_mulVec,
    Matrix.one_mulVec]; funext i
  have hi := vertexPreReflectionList_coord_sub_sum_of_pairwise hl.1
    (fun x _ ↦ hl.isEmpty_hom_self x) hl.pairwise_isEmpty_hom d (hl.2.1 i)
  rw [htoFinset, sdiff_self, Finset.bot_eq_empty, Finset.sum_empty, add_zero] at hi
  simp only [Pi.sub_apply, Pi.neg_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
    Matrix.transpose_apply, Nat.card_eq_fintype_card]; linarith [hi]

end BGPMatrixTheorem

section PathAlgebraCoxeter
variable (k : Type (max v w)) (Q : Type v) [Field k] [Quiver.{w} Q]
  [Fintype Q] [FiniteDimensional k (pathAlgebra k Q)]

/-- The homological Coxeter matrix of a finite-dimensional path algebra `kQ` in its vertex
projective and vertex simple bases. -/
noncomputable abbrev PathAlgebra.vertexCartanCoxeterMatrix [DecidableEq Q] : Matrix Q Q ℤ :=
  cartanCoxeterMatrix (PathAlgebra.vertexProjective k Q) (vertexSimpleModuleFG k Q)
    (PathAlgebra.isIndecomposableModule_vertexProjective k Q)
    (PathAlgebra.pairwise_isEmpty_linearEquiv_vertexProjective k Q)
    (PathAlgebra.isExhaustiveIndecomposableProjectiveFamily_vertexProjective k Q)
    (pairwise_isEmpty_linearEquiv_vertexSimpleModuleFG k Q)
    (isExhaustiveSimpleFamily_vertexSimpleModuleFG k Q)
    (PathAlgebra.finiteModules_le_admitsFiniteResolution k Q)

/-- The homological Coxeter automorphism of `G₀(mod kQ)` for a finite-dimensional path algebra
`kQ`. -/
noncomputable abbrev PathAlgebra.vertexCartanCoxeterEquiv [DecidableEq Q] :
    ExactK0 (finiteModulesExactStructure (pathAlgebra k Q)) ≃ₗ[ℤ]
      ExactK0 (finiteModulesExactStructure (pathAlgebra k Q)) :=
  cartanCoxeterEquiv (PathAlgebra.vertexProjective k Q) (vertexSimpleModuleFG k Q)
    (PathAlgebra.isIndecomposableModule_vertexProjective k Q)
    (PathAlgebra.pairwise_isEmpty_linearEquiv_vertexProjective k Q)
    (PathAlgebra.isExhaustiveIndecomposableProjectiveFamily_vertexProjective k Q)
    (pairwise_isEmpty_linearEquiv_vertexSimpleModuleFG k Q)
    (isExhaustiveSimpleFamily_vertexSimpleModuleFG k Q)
    (PathAlgebra.finiteModules_le_admitsFiniteResolution k Q)

/-- For a finite-dimensional path algebra `kQ`, the inverse Cartan matrix in the vertex projective
and vertex simple bases is `1 - Aᵀ`, where `A i j = #(i ⟶ j)`. -/
theorem inverseCartanMatrix_vertexProjective [DecidableEq Q] :
    inverseCartanMatrix (PathAlgebra.vertexProjective k Q) (vertexSimpleModuleFG k Q)
      (PathAlgebra.isIndecomposableModule_vertexProjective k Q)
      (PathAlgebra.pairwise_isEmpty_linearEquiv_vertexProjective k Q)
      (PathAlgebra.isExhaustiveIndecomposableProjectiveFamily_vertexProjective k Q)
      (pairwise_isEmpty_linearEquiv_vertexSimpleModuleFG k Q)
      (isExhaustiveSimpleFamily_vertexSimpleModuleFG k Q)
      (PathAlgebra.finiteModules_le_admitsFiniteResolution k Q) =
    1 - (Matrix.of fun i j : Q ↦ (Nat.card (i ⟶ j) : ℤ))ᵀ :=
  (left_inv_eq_right_inv
    (PathAlgebra.one_sub_transpose_mul_cartanMatrix_vertexProjective_eq_one k Q)
    (cartanMatrix_mul_inverseCartanMatrix ..)).symm

variable [∀ a b : Q, Fintype (a ⟶ b)] [DecidableEq Q]

/-- **Bernstein--Gelfand--Ponomarev Coxeter Matrix Theorem**: for every sink-admissible enumeration
`l` of a finite quiver `Q` whose path algebra `kQ` is finite-dimensional, the matrix of
`TauCeti.vertexPreReflectionList Q l` in the standard vertex basis equals
`TauCeti.cartanCoxeterMatrix` of `kQ`. -/
theorem toMatrix_vertexPreReflectionList_eq_cartanCoxeterMatrix
    {l : List Q} (hl : IsSinkAdmissibleEnumeration l) :
    LinearMap.toMatrix (Pi.basisFun ℤ Q) (Pi.basisFun ℤ Q) (vertexPreReflectionList Q l) =
      PathAlgebra.vertexCartanCoxeterMatrix k Q := by
  set A := Matrix.of fun i j : Q ↦ (Nat.card (i ⟶ j) : ℤ)
  set M := LinearMap.toMatrix (Pi.basisFun ℤ Q) (Pi.basisFun ℤ Q) (vertexPreReflectionList Q l)
  have h1A_M : (1 - A) * M = -(1 - Aᵀ) := by
    ext i j
    have hj := congrFun (one_sub_arrowMatrix_mulVec_vertexPreReflectionList hl (Pi.single j 1)) i
    rw [show vertexPreReflectionList Q l (Pi.single j 1) = fun m ↦ M m j from
      funext fun m ↦ by simp [M]] at hj
    simpa [A, Matrix.mulVec, dotProduct, Matrix.mul_apply, Pi.single_apply] using hj
  have hCT_1A := congrArg Matrix.transpose
    (PathAlgebra.one_sub_transpose_mul_cartanMatrix_vertexProjective_eq_one k Q)
  rw [Matrix.transpose_mul, Matrix.transpose_sub, Matrix.transpose_one,
    Matrix.transpose_transpose] at hCT_1A
  calc M = 1 * M := (Matrix.one_mul M).symm
    _ = _ * ((1 - A) * M) := by rw [← Matrix.mul_assoc, hCT_1A]
    _ = -_ * (1 - Aᵀ) := by rw [h1A_M, Matrix.mul_neg, Matrix.neg_mul]
    _ = PathAlgebra.vertexCartanCoxeterMatrix k Q := by
      rw [PathAlgebra.vertexCartanCoxeterMatrix, cartanCoxeterMatrix_def,
        inverseCartanMatrix_vertexProjective]

/-- **Dimension-vector equivariance of the homological Coxeter automorphism**: for every
sink-admissible enumeration `l` of `Q`, `TauCeti.pathAlgebraDimensionVectorK0Equiv k Q` intertwines
`TauCeti.cartanCoxeterEquiv` on `G₀(mod kQ)` with `TauCeti.vertexPreReflectionList Q l`. -/
theorem pathAlgebraDimensionVectorK0Equiv_cartanCoxeterEquiv
    {l : List Q} (hl : IsSinkAdmissibleEnumeration l)
    (x : ExactK0 (finiteModulesExactStructure (pathAlgebra k Q))) :
    pathAlgebraDimensionVectorK0Equiv k Q (PathAlgebra.vertexCartanCoxeterEquiv k Q x) =
      vertexPreReflectionList Q l (pathAlgebraDimensionVectorK0Equiv k Q x) := by
  let bS := simpleClassBasis (vertexSimpleModuleFG k Q)
    (pairwise_isEmpty_linearEquiv_vertexSimpleModuleFG k Q)
    (isExhaustiveSimpleFamily_vertexSimpleModuleFG k Q)
  have hrepr : ∀ y, pathAlgebraDimensionVectorK0Equiv k Q y = ⇑(bS.repr y) := fun y ↦ funext
    fun i ↦ by rw [pathAlgebraDimensionVectorK0Equiv_apply,
      ← jordanHolderCoordinate_vertexSimpleModuleFG_eq_dimVector, ← simpleClassBasis_repr_apply]
  rw [hrepr, hrepr]
  have hm1 := simpleClassBasis_repr_cartanCoxeterEquiv
    (PathAlgebra.vertexProjective k Q) (vertexSimpleModuleFG k Q)
    (PathAlgebra.isIndecomposableModule_vertexProjective k Q)
    (PathAlgebra.pairwise_isEmpty_linearEquiv_vertexProjective k Q)
    (PathAlgebra.isExhaustiveIndecomposableProjectiveFamily_vertexProjective k Q)
    (pairwise_isEmpty_linearEquiv_vertexSimpleModuleFG k Q)
    (isExhaustiveSimpleFamily_vertexSimpleModuleFG k Q)
    (PathAlgebra.finiteModules_le_admitsFiniteResolution k Q) x
  have hm2 := LinearMap.toMatrix_mulVec_repr (Pi.basisFun ℤ Q) (Pi.basisFun ℤ Q)
    (vertexPreReflectionList Q l) (⇑(bS.repr x))
  have hpi : ∀ v : Q → ℤ, ⇑((Pi.basisFun ℤ Q).repr v) = v := fun v ↦ funext fun _ ↦ by
    simp [Pi.basisFun_repr]
  rw [hpi, hpi, toMatrix_vertexPreReflectionList_eq_cartanCoxeterMatrix k Q hl] at hm2
  exact hm1.trans hm2

end PathAlgebraCoxeter

section KroneckerA2CoxeterOrder
open Quiver.Kronecker

variable (k : Type) [Field k]

/-- Explicit matrix entries of `TauCeti.cartanCoxeterMatrix` on the `A₂` quiver
`Quiver.Kronecker (Fin 1)`: in `(src, tgt)` coordinates it is `[0, -1; 1, -1]`. -/
theorem cartanCoxeterMatrix_kronecker_A2 :
    PathAlgebra.vertexCartanCoxeterMatrix k (Quiver.Kronecker (Fin 1)) =
      Matrix.of fun i j : Quiver.Kronecker (Fin 1) ↦
        match i, j with
        | .src, .src => 0
        | .src, .tgt => -1
        | .tgt, .src => 1
        | .tgt, .tgt => -1 := by
  rw [PathAlgebra.vertexCartanCoxeterMatrix, cartanCoxeterMatrix_def,
    inverseCartanMatrix_vertexProjective]; ext i j
  simp only [Matrix.mul_apply, Matrix.neg_apply, Matrix.transpose_apply, Matrix.sub_apply,
    Matrix.one_apply, Matrix.of_apply, PathAlgebra.cartanMatrix_vertexProjective_apply, sum_univ]
  cases i <;> cases j <;>
    simp [src_ne_tgt, src_ne_tgt.symm, Nat.card_eq_fintype_card, Fintype.card_unique]

/-- Explicit square `Φ ^ 2 = [-1, 1; -1, 0]` of `TauCeti.cartanCoxeterMatrix` on `A₂`. -/
theorem cartanCoxeterMatrix_kronecker_A2_sq :
    PathAlgebra.vertexCartanCoxeterMatrix k (Quiver.Kronecker (Fin 1)) ^ 2 =
      Matrix.of fun i j : Quiver.Kronecker (Fin 1) ↦
        match i, j with
        | .src, .src => -1
        | .src, .tgt => 1
        | .tgt, .src => -1
        | .tgt, .tgt => 0 := by
  rw [cartanCoxeterMatrix_kronecker_A2 k, sq]; ext i j
  simp only [Matrix.mul_apply, Matrix.of_apply, sum_univ]; cases i <;> cases j <;> simp

/-- **On the `A₂` quiver `Quiver.Kronecker (Fin 1)`, the homological Coxeter matrix `Φ` has exact
multiplicative order `3` (`Φ ^ 3 = 1` and `Φ ≠ 1`).** -/
theorem cartanCoxeterMatrix_kronecker_A2_order_three :
    PathAlgebra.vertexCartanCoxeterMatrix k (Quiver.Kronecker (Fin 1)) ^ 3 = 1 ∧
      PathAlgebra.vertexCartanCoxeterMatrix k (Quiver.Kronecker (Fin 1)) ≠ 1 := by
  rw [cartanCoxeterMatrix_kronecker_A2 k]
  refine ⟨?_, fun h1 ↦ by have h0 := congrFun₂ h1 src src; simp [Matrix.of_apply] at h0⟩
  ext i j; rw [pow_three]
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, sum_univ]
  cases i <;> cases j <;> simp [src_ne_tgt, src_ne_tgt.symm]

/-- On `G₀(mod k A₂)`, the homological Coxeter automorphism `TauCeti.cartanCoxeterEquiv` has exact
order `3` (`Φ ^ 3 = 1` and `Φ ≠ 1` in `ExactK0 ≃ₗ[ℤ] ExactK0`). -/
theorem cartanCoxeterEquiv_kronecker_A2_order_three :
    PathAlgebra.vertexCartanCoxeterEquiv k (Quiver.Kronecker (Fin 1)) ^ 3 = 1 ∧
      PathAlgebra.vertexCartanCoxeterEquiv k (Quiver.Kronecker (Fin 1)) ≠ 1 := by
  let bS := simpleClassBasis (vertexSimpleModuleFG k (Quiver.Kronecker (Fin 1)))
    (pairwise_isEmpty_linearEquiv_vertexSimpleModuleFG k (Quiver.Kronecker (Fin 1)))
    (isExhaustiveSimpleFamily_vertexSimpleModuleFG k (Quiver.Kronecker (Fin 1)))
  obtain ⟨hpow3, hne1⟩ := cartanCoxeterMatrix_kronecker_A2_order_three k
  let Φ := PathAlgebra.vertexCartanCoxeterEquiv k (Quiver.Kronecker (Fin 1))
  refine ⟨LinearEquiv.toLinearMap_injective <| (LinearMap.toMatrix bS bS).injective ?_, fun h1 ↦
    hne1 ?_⟩
  · have hmul : ∀ e₁ e₂ : ExactK0 (finiteModulesExactStructure
        (pathAlgebra k (Quiver.Kronecker (Fin 1)))) ≃ₗ[ℤ]
          ExactK0 (finiteModulesExactStructure (pathAlgebra k (Quiver.Kronecker (Fin 1)))),
        (e₁ * e₂).toLinearMap = e₁.toLinearMap.comp e₂.toLinearMap := fun _ _ ↦ rfl
    rw [pow_three, hmul, hmul, LinearMap.toMatrix_comp bS bS bS, LinearMap.toMatrix_comp bS bS bS]
    change LinearMap.toMatrix bS bS Φ.toLinearMap *
      (LinearMap.toMatrix bS bS Φ.toLinearMap * LinearMap.toMatrix bS bS Φ.toLinearMap) =
      LinearMap.toMatrix bS bS LinearMap.id
    rw [toMatrix_cartanCoxeterEquiv, ← pow_three, hpow3, LinearMap.toMatrix_id]
  · have hmat := congrArg (fun e ↦ LinearMap.toMatrix bS bS e.toLinearMap) h1
    change LinearMap.toMatrix bS bS Φ.toLinearMap = LinearMap.toMatrix bS bS LinearMap.id at hmat
    rwa [toMatrix_cartanCoxeterEquiv, LinearMap.toMatrix_id] at hmat

end KroneckerA2CoxeterOrder

end TauCeti
