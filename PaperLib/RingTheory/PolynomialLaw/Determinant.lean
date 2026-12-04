module

public import PaperLib.RingTheory.PolynomialLaw.Algebra
public import Mathlib.RingTheory.MatrixAlgebra
public import Mathlib.RingTheory.Norm.Defs
public import TauCeti.RingTheory.PolynomialLaw.Multiplicative

import Mathlib.Algebra.Ring.Ext
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Multiplicative Composition, Determinant Polynomial Laws, and Algebra Norms

This file develops the Yoneda postcomposition characterization of multiplicative polynomial laws
between associative unital `R`-algebras and constructs the canonical polynomial laws of matrix
determinants, endomorphism determinants on finite free modules, and algebra norms on finite free
algebras over a commutative ring `R`.

## Main declarations

* `PolynomialLaw.IsMultiplicative.comp_one`, `PolynomialLaw.IsMultiplicative.comp_mul`,
  `PolynomialLaw.IsMultiplicative.comp_pow`, `PolynomialLaw.IsMultiplicative.compMonoidHom`,
  `PolynomialLaw.IsMultiplicative.groundMonoidHom`: multiplicative polynomial laws act as monoid
  homomorphisms under postcomposition on `M →ₚₗ[R] A` and on ground maps `A →* B`.
* `PolynomialLaw.isMultiplicative_iff_prod_comp_mul`,
  `PolynomialLaw.isMultiplicative_iff_prod_compMonoidHom`,
  `PolynomialLaw.isMultiplicative_iff_forall_comp_mul`,
  `PolynomialLaw.isMultiplicative_iff_forall_compMonoidHom`,
  `PolynomialLaw.isMultiplicative_tfae`: Yoneda three-way characterization of
  `PolynomialLaw.IsMultiplicative` via postcomposition on `M →ₚₗ[R] A` for all `R`-modules `M`
  or on the universal test module `A × A`.
* `Matrix.detPolynomialLaw`, `Matrix.ground_detPolynomialLaw`,
  `Matrix.isHomogeneousOfDegree_detPolynomialLaw`, `Matrix.isMultiplicative_detPolynomialLaw`:
  the matrix determinant polynomial law `Matrix I I R →ₚₗ[R] R` of degree `Fintype.card I`.
* `LinearMap.detPolynomialLaw`, `LinearMap.detPolynomialLaw_eq_comp_toMatrixAlgEquiv`,
  `LinearMap.ground_detPolynomialLaw`, `LinearMap.isHomogeneousOfDegree_detPolynomialLaw`,
  `LinearMap.isMultiplicative_detPolynomialLaw`: the basis-free endomorphism determinant polynomial
  law `Module.End R M →ₚₗ[R] R` of degree `Module.finrank R M` on a finite free `R`-module `M`,
  and its basis-invariance factorization through `LinearMap.toMatrixAlgEquiv`.
* `Algebra.tensorProductEnd_baseChange_lmul`, `Algebra.normPolynomialLaw`,
  `Algebra.normPolynomialLaw_toFun`, `Algebra.ground_normPolynomialLaw`,
  `Algebra.isHomogeneousOfDegree_normPolynomialLaw`, `Algebra.isMultiplicative_normPolynomialLaw`:
  base-change compatibility of left multiplication under `LinearMap.tensorProductEnd` and the
  algebra norm polynomial law `A →ₚₗ[R] R` of degree `Module.finrank R A` on a finite free
  `R`-algebra `A`.
* `Matrix.not_isHomogeneousOfDegree_one_detPolynomialLaw_fin_two_int`,
  `Matrix.not_exists_linearMap_toPolynomialLaw_eq_detPolynomialLaw_fin_two_int`,
  `Matrix.not_exists_algHom_toPolynomialLaw_eq_detPolynomialLaw_fin_two_int`,
  `Matrix.exists_isMultiplicative_and_not_isHomogeneousOfDegree_one`: separation witness showing
  that `Matrix.detPolynomialLaw (Fin 2) ℤ` is multiplicative and homogeneous of degree `2`, hence
  not homogeneous of degree `1` and not induced by any linear or algebra homomorphism.
-/

public section

noncomputable section

universe u v

open TensorProduct

namespace PolynomialLaw

/-! ### Monoid homomorphisms and Yoneda characterization of multiplicative laws -/

section MultiplicativeComp

variable {R : Type u} [CommSemiring R]
  {A : Type*} [Semiring A] [Algebra R A]
  {B : Type*} [Semiring B] [Algebra R B]

namespace IsMultiplicative

variable {h : A →ₚₗ[R] B}

/-- A multiplicative polynomial law preserves natural-number powers after scalar extension to a
commutative `R`-algebra in any universe. -/
@[simp, grind =]
theorem toFun_pow (hh : h.IsMultiplicative) {S : Type*} [CommSemiring S] [Algebra R S]
    (x : S ⊗[R] A) (d : ℕ) : h.toFun S (x ^ d) = h.toFun S x ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero, hh.toFun_one]
  | succ d ih => rw [pow_succ, pow_succ, hh.toFun_mul, ih]

/-- The ground map of a multiplicative polynomial law preserves natural-number powers. -/
@[simp, grind =]
theorem ground_pow (hh : h.IsMultiplicative) (a : A) (d : ℕ) :
    h.ground (a ^ d) = h.ground a ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero, hh.ground_one]
  | succ d ih => rw [pow_succ, pow_succ, hh.ground_mul, ih]

section Module

variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- Postcomposing the multiplicative identity law `1 : M →ₚₗ[R] A` with a multiplicative polynomial
law `h : A →ₚₗ[R] B` yields `1 : M →ₚₗ[R] B`. -/
@[simp, grind =]
theorem comp_one (hh : h.IsMultiplicative) : h.comp (1 : M →ₚₗ[R] A) = 1 := by
  rw [one_def, comp_const, hh.ground_one, const_one_eq_one]

/-- Postcomposition with a multiplicative polynomial law `h : A →ₚₗ[R] B` preserves pointwise
products in `M →ₚₗ[R] A`. -/
@[simp, grind =]
theorem comp_mul (hh : h.IsMultiplicative) (f g : M →ₚₗ[R] A) :
    h.comp (f * g) = h.comp f * h.comp g := by
  ext S _ _ x
  rw [comp_toFun', Function.comp_apply, mul_def, Pi.mul_apply, hh.toFun'_mul, mul_def,
    Pi.mul_apply, comp_toFun', comp_toFun', Function.comp_apply, Function.comp_apply]

/-- Postcomposition with a multiplicative polynomial law `h : A →ₚₗ[R] B` preserves natural-number
powers in `M →ₚₗ[R] A`. -/
@[simp, grind =]
theorem comp_pow (hh : h.IsMultiplicative) (f : M →ₚₗ[R] A) (d : ℕ) :
    h.comp (f ^ d) = h.comp f ^ d := by
  induction d with
  | zero => rw [pow_zero, pow_zero, hh.comp_one]
  | succ d ih => rw [pow_succ, pow_succ, hh.comp_mul, ih]

end Module

/-- Postcomposition `f ↦ h.comp f` with a multiplicative polynomial law `h : A →ₚₗ[R] B`, bundled
as a multiplicative monoid homomorphism `(M →ₚₗ[R] A) →* (M →ₚₗ[R] B)`. -/
def compMonoidHom (hh : h.IsMultiplicative) (M : Type*) [AddCommMonoid M] [Module R M] :
    (M →ₚₗ[R] A) →* (M →ₚₗ[R] B) where
  toFun f := h.comp f
  map_one' := hh.comp_one
  map_mul' := hh.comp_mul

theorem compMonoidHom_def (hh : h.IsMultiplicative) (M : Type*) [AddCommMonoid M] [Module R M] :
    ⇑(hh.compMonoidHom M) = h.comp :=
  (rfl)

@[simp, grind =]
theorem compMonoidHom_apply (hh : h.IsMultiplicative) (M : Type*) [AddCommMonoid M] [Module R M]
    (f : M →ₚₗ[R] A) :
    hh.compMonoidHom M f = h.comp f :=
  (rfl)

/-- The ground map `h.ground : A → B` of a multiplicative polynomial law `h : A →ₚₗ[R] B`, bundled
as a multiplicative monoid homomorphism `A →* B`. -/
def groundMonoidHom (hh : h.IsMultiplicative) : A →* B where
  toFun := h.ground
  map_one' := hh.ground_one
  map_mul' := hh.ground_mul

theorem groundMonoidHom_def (hh : h.IsMultiplicative) :
    ⇑hh.groundMonoidHom = h.ground :=
  (rfl)

@[simp, grind =]
theorem groundMonoidHom_apply (hh : h.IsMultiplicative) (a : A) :
    hh.groundMonoidHom a = h.ground a :=
  (rfl)

end IsMultiplicative

end MultiplicativeComp

section MultiplicativeYoneda

variable {R : Type u} [CommSemiring R]
  {A : Type v} [Semiring A] [Algebra R A]
  {B : Type*} [Semiring B] [Algebra R B]

/-- A polynomial law `h : A →ₚₗ[R] B` between associative unital `R`-algebras is multiplicative if
and only if postcomposition `f ↦ h.comp f` preserves `1` and products on the universal pair module
`A × A →ₚₗ[R] A`. -/
theorem isMultiplicative_iff_prod_comp_mul {h : A →ₚₗ[R] B} :
    h.IsMultiplicative ↔
      h.comp (1 : A × A →ₚₗ[R] A) = 1 ∧
        ∀ f g : A × A →ₚₗ[R] A, h.comp (f * g) = h.comp f * h.comp g := by
  refine ⟨fun hh ↦ ⟨hh.comp_one, hh.comp_mul⟩, fun ⟨h1, hmul⟩ ↦ ?_⟩
  refine
    { toFun'_one := fun S _ _ ↦ ?_
      toFun'_mul := fun {S} _ _ x y ↦ ?_ }
  · have h0 := congrArg (fun k : A × A →ₚₗ[R] B ↦ k.toFun' S 0) h1
    simpa only [comp_toFun', Function.comp_apply, toFun'_one, Pi.one_apply] using h0
  · let p₁ : A × A →ₚₗ[R] A := (LinearMap.fst R A A).toPolynomialLaw
    let p₂ : A × A →ₚₗ[R] A := (LinearMap.snd R A A).toPolynomialLaw
    let z : S ⊗[R] (A × A) := (TensorProduct.prodRight R S S A A).symm (x, y)
    have hprod : TensorProduct.prodRight R S S A A z =
        ((LinearMap.fst R A A).baseChange S z, (LinearMap.snd R A A).baseChange S z) := by
      induction z using TensorProduct.inductionOn with
      | tmul s ab => simp
      | add u w hu hw => simp_all
    rw [LinearEquiv.apply_symm_apply] at hprod
    have hp₁ : p₁.toFun' S z = x := by
      rw [LinearMap.toPolynomialLaw_toFun']
      exact (congrArg Prod.fst hprod).symm
    have hp₂ : p₂.toFun' S z = y := by
      rw [LinearMap.toPolynomialLaw_toFun']
      exact (congrArg Prod.snd hprod).symm
    have hz := congrArg (fun k : A × A →ₚₗ[R] B ↦ k.toFun' S z) (hmul p₁ p₂)
    simpa only [comp_toFun', Function.comp_apply, mul_def, Pi.mul_apply, hp₁, hp₂] using hz

/-- A polynomial law `h : A →ₚₗ[R] B` is multiplicative if and only if postcomposition
`f ↦ h.comp f` on `A × A →ₚₗ[R] A` is realized by a monoid homomorphism
`(A × A →ₚₗ[R] A) →* (A × A →ₚₗ[R] B)`. -/
theorem isMultiplicative_iff_prod_compMonoidHom {h : A →ₚₗ[R] B} :
    h.IsMultiplicative ↔
      ∃ φ : (A × A →ₚₗ[R] A) →* (A × A →ₚₗ[R] B), ∀ f, φ f = h.comp f := by
  rw [isMultiplicative_iff_prod_comp_mul]
  refine ⟨fun ⟨h1, hmul⟩ ↦ ⟨⟨⟨fun f ↦ h.comp f, h1⟩, hmul⟩, fun _ ↦ rfl⟩, ?_⟩
  rintro ⟨φ, hφ⟩
  refine ⟨?_, fun f g ↦ ?_⟩
  · rw [← hφ 1, map_one]
  · rw [← hφ (f * g), map_mul, hφ, hφ]

/-- Yoneda characterization of multiplicative polynomial laws: `h : A →ₚₗ[R] B` is multiplicative
if and only if for every `R`-module `M`, postcomposition `f ↦ h.comp f` preserves `1` and products
on `M →ₚₗ[R] A`. -/
theorem isMultiplicative_iff_forall_comp_mul {h : A →ₚₗ[R] B} :
    h.IsMultiplicative ↔
      ∀ (M : Type v) [AddCommMonoid M] [Module R M],
        h.comp (1 : M →ₚₗ[R] A) = 1 ∧
          ∀ f g : M →ₚₗ[R] A, h.comp (f * g) = h.comp f * h.comp g :=
  ⟨fun hh _ _ _ ↦ ⟨hh.comp_one, hh.comp_mul⟩,
   fun H ↦ isMultiplicative_iff_prod_comp_mul.mpr (H (A × A))⟩

/-- Yoneda characterization of multiplicative polynomial laws: `h : A →ₚₗ[R] B` is multiplicative
if and only if for every `R`-module `M`, postcomposition `f ↦ h.comp f` is a monoid homomorphism
`(M →ₚₗ[R] A) →* (M →ₚₗ[R] B)`. -/
theorem isMultiplicative_iff_forall_compMonoidHom {h : A →ₚₗ[R] B} :
    h.IsMultiplicative ↔
      ∀ (M : Type v) [AddCommMonoid M] [Module R M],
        ∃ φ : (M →ₚₗ[R] A) →* (M →ₚₗ[R] B), ∀ f, φ f = h.comp f := by
  refine ⟨fun hh M _ _ ↦ ⟨hh.compMonoidHom M, fun _ ↦ rfl⟩, fun H ↦ ?_⟩
  exact isMultiplicative_iff_prod_compMonoidHom.mpr (H (A × A))

/-- Three-way Yoneda equivalence for a polynomial law `h : A →ₚₗ[R] B` between associative unital
`R`-algebras:
1. `h` is multiplicative;
2. for every `R`-module `M`, postcomposition with `h` preserves `1` and products on `M →ₚₗ[R] A`;
3. postcomposition with `h` preserves `1` and products on `A × A →ₚₗ[R] A`. -/
theorem isMultiplicative_tfae {h : A →ₚₗ[R] B} :
    List.TFAE
      [h.IsMultiplicative,
       ∀ (M : Type v) [AddCommMonoid M] [Module R M],
         h.comp (1 : M →ₚₗ[R] A) = 1 ∧
           ∀ f g : M →ₚₗ[R] A, h.comp (f * g) = h.comp f * h.comp g,
       h.comp (1 : A × A →ₚₗ[R] A) = 1 ∧
         ∀ f g : A × A →ₚₗ[R] A, h.comp (f * g) = h.comp f * h.comp g] := by
  tfae_have 1 → 2 := fun hh M _ _ ↦ ⟨hh.comp_one, hh.comp_mul⟩
  tfae_have 2 → 3 := fun H ↦ H (A × A)
  tfae_have 3 → 1 := isMultiplicative_iff_prod_comp_mul.mpr
  tfae_finish

end MultiplicativeYoneda

end PolynomialLaw

/-! ### Matrix determinant polynomial law -/

namespace Matrix

section DetPolynomialLaw

private theorem matrixEquivTensor_symm_rTensor {I : Type*} [Fintype I] [DecidableEq I]
    {R : Type*} [CommSemiring R] {S : Type*} [CommSemiring S] [Algebra R S]
    {S' : Type*} [CommSemiring S'] [Algebra R S'] (φ : S →ₐ[R] S')
    (z : S ⊗[R] Matrix I I R) :
    (matrixEquivTensor I R S').symm (φ.toLinearMap.rTensor (Matrix I I R) z) =
      φ.toRingHom.mapMatrix ((matrixEquivTensor I R S).symm z) := by
  induction z using TensorProduct.inductionOn with
  | tmul s X =>
    ext i j
    simp [smul_eq_mul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, ← map_add, ← map_add]

variable (I : Type*) [Fintype I] [DecidableEq I] (R : Type u) [CommRing R]

/-- The matrix determinant polynomial law `Matrix I I R →ₚₗ[R] R` over a commutative ring `R`,
sending `z : S ⊗[R] Matrix I I R` to `((matrixEquivTensor I R S).symm z).det ⊗ₜ[R] 1`. -/
def detPolynomialLaw : Matrix I I R →ₚₗ[R] R where
  toFun' S _ _ z :=
    let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
    ((matrixEquivTensor I R S).symm z).det ⊗ₜ[R] (1 : R)
  isCompat' {S} _ _ {S'} _ _ φ := by
    let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
    let _ : CommRing S' := RingHom.commSemiringToCommRing (algebraMap R S')
    ext z
    simp only [Function.comp_apply, LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply]
    rw [matrixEquivTensor_symm_rTensor φ z, ← φ.toRingHom.map_det]
    rfl

theorem detPolynomialLaw_def (S : Type u) [inst : CommRing S] [Algebra R S]
    (z : S ⊗[R] Matrix I I R) :
    (detPolynomialLaw I R).toFun' S z =
      ((matrixEquivTensor I R S).symm z).det ⊗ₜ[R] (1 : R) := by
  have hS : RingHom.commSemiringToCommRing (algebraMap R S) = inst := CommRing.ext rfl rfl
  dsimp only [detPolynomialLaw]
  congr!

/-- The component of `Matrix.detPolynomialLaw I R` at a commutative `R`-algebra `S : Type u`
computes the determinant under `(matrixEquivTensor I R S).symm`. -/
@[grind =]
theorem detPolynomialLaw_toFun' (S : Type u) [CommRing S] [Algebra R S]
    (z : S ⊗[R] Matrix I I R) :
    (detPolynomialLaw I R).toFun' S z =
      ((matrixEquivTensor I R S).symm z).det ⊗ₜ[R] (1 : R) :=
  detPolynomialLaw_def I R S z

/-- The component of `Matrix.detPolynomialLaw I R` at a commutative `R`-algebra `S` in any universe
computes the determinant under `(matrixEquivTensor I R S).symm`. -/
@[simp, grind =]
theorem detPolynomialLaw_toFun (S : Type*) [CommRing S] [Algebra R S]
    (z : S ⊗[R] Matrix I I R) :
    (detPolynomialLaw I R).toFun S z =
      ((matrixEquivTensor I R S).symm z).det ⊗ₜ[R] (1 : R) := by
  obtain ⟨n, ψ, p, rfl⟩ := PolynomialLaw.exists_lift z
  rw [← PolynomialLaw.isCompat_apply, ← PolynomialLaw.toFun'_eq_toFun, detPolynomialLaw_toFun',
    LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, matrixEquivTensor_symm_rTensor,
    ← ψ.toRingHom.map_det]
  rfl

/-- The ground map of `Matrix.detPolynomialLaw I R` is `Matrix.det`. -/
@[simp, grind =]
theorem ground_detPolynomialLaw (X : Matrix I I R) :
    (detPolynomialLaw I R).ground X = X.det := by
  rw [PolynomialLaw.ground_apply, detPolynomialLaw_toFun', matrixEquivTensor_apply_symm,
    one_smul, TensorProduct.lid_tmul, smul_eq_mul, mul_one]
  have hX : X.map (algebraMap R R) = X := by
    ext i j
    simp
  rw [hX]

/-- `Matrix.detPolynomialLaw I R` is homogeneous of degree `Fintype.card I`. -/
theorem isHomogeneousOfDegree_detPolynomialLaw :
    (detPolynomialLaw I R).IsHomogeneousOfDegree (Fintype.card I) := by
  rw [PolynomialLaw.isHomogeneousOfDegree_iff]
  intro S _ _ s z
  let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
  have hsmul : (matrixEquivTensor I R S).symm (s • z) =
      s • (matrixEquivTensor I R S).symm z := by
    induction z using TensorProduct.inductionOn with
    | tmul t X =>
      rw [TensorProduct.smul_tmul', matrixEquivTensor_apply_symm, matrixEquivTensor_apply_symm,
        smul_eq_mul, mul_smul]
    | add x y hx hy =>
      rw [smul_add, map_add, map_add, hx, hy, smul_add]
  rw [detPolynomialLaw_toFun', detPolynomialLaw_toFun', hsmul, Matrix.det_smul,
    TensorProduct.smul_tmul', smul_eq_mul]

/-- `Matrix.detPolynomialLaw I R` is multiplicative. -/
theorem isMultiplicative_detPolynomialLaw :
    (detPolynomialLaw I R).IsMultiplicative where
  toFun'_one S _ _ := by
    let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
    rw [detPolynomialLaw_toFun', map_one, Matrix.det_one, Algebra.TensorProduct.one_def]
  toFun'_mul {S} _ _ x y := by
    let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
    rw [detPolynomialLaw_toFun', detPolynomialLaw_toFun', detPolynomialLaw_toFun', map_mul,
      Matrix.det_mul, Algebra.TensorProduct.tmul_mul_tmul, mul_one]

end DetPolynomialLaw

end Matrix

/-! ### Endomorphism determinant polynomial law on finite free modules -/

namespace LinearMap

section DetPolynomialLaw

private theorem toMatrix_baseChange_tensorProductEnd {R : Type*} [CommSemiring R]
    {M : Type*} [AddCommMonoid M] [Module R M] {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R M) {S : Type*} [CommSemiring S] [Algebra R S]
    (w : S ⊗[R] Module.End R M) :
    LinearMap.toMatrix (b.baseChange S) (b.baseChange S) (LinearMap.tensorProductEnd R S M w) =
      (matrixEquivTensor I R S).symm
        ((LinearMap.toMatrixAlgEquiv b).toLinearMap.baseChange S w) := by
  induction w using TensorProduct.inductionOn with
  | tmul s u =>
    ext i j
    simp [LinearMap.toMatrix_apply, LinearMap.toMatrixAlgEquiv_apply, Algebra.smul_def, mul_comm]
  | add x y hx hy =>
    rw [map_add, map_add, map_add, map_add, hx, hy]

private theorem det_tensorProductEnd_eq_det_matrixEquivTensor {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M] {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R M) {S : Type*} [CommRing S] [Algebra R S]
    (w : S ⊗[R] Module.End R M) :
    LinearMap.det (LinearMap.tensorProductEnd R S M w) =
      ((matrixEquivTensor I R S).symm
        ((LinearMap.toMatrixAlgEquiv b).toLinearMap.baseChange S w)).det := by
  rw [← LinearMap.det_toMatrix (b.baseChange S), toMatrix_baseChange_tensorProductEnd]

variable (R : Type u) [CommRing R] (M : Type*) [AddCommGroup M] [Module R M]
  [Module.Free R M] [Module.Finite R M]

/-- The basis-free endomorphism determinant polynomial law `Module.End R M →ₚₗ[R] R` on a finite
free `R`-module `M`, sending `w : S ⊗[R] Module.End R M` to
`LinearMap.det (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] 1`. -/
def detPolynomialLaw : Module.End R M →ₚₗ[R] R where
  toFun' S _ _ w :=
    let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
    LinearMap.det (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] (1 : R)
  isCompat' {S} _ _ {S'} _ _ φ := by
    classical
    let b := Module.Free.chooseBasis R M
    let hmat := (Matrix.detPolynomialLaw (Module.Free.ChooseBasisIndex R M) R).comp
      (LinearMap.toMatrixAlgEquiv b).toLinearMap.toPolynomialLaw
    have hS (T : Type u) [CommSemiring T] [Algebra R T] (w : T ⊗[R] Module.End R M) :
        (let _ : CommRing T := RingHom.commSemiringToCommRing (algebraMap R T)
         LinearMap.det (LinearMap.tensorProductEnd R T M w) ⊗ₜ[R] (1 : R)) =
          hmat.toFun' T w := by
      let _ : CommRing T := RingHom.commSemiringToCommRing (algebraMap R T)
      dsimp only [hmat]
      rw [det_tensorProductEnd_eq_det_matrixEquivTensor b, PolynomialLaw.comp_toFun',
        Function.comp_apply, LinearMap.toPolynomialLaw_toFun', Matrix.detPolynomialLaw_toFun']
    ext w
    simp only [Function.comp_apply, hS S, hS S', PolynomialLaw.isCompat_apply']

theorem detPolynomialLaw_def (S : Type u) [inst : CommRing S] [Algebra R S]
    (w : S ⊗[R] Module.End R M) :
    (LinearMap.detPolynomialLaw R M).toFun' S w =
      LinearMap.det (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] (1 : R) := by
  have hS : RingHom.commSemiringToCommRing (algebraMap R S) = inst := CommRing.ext rfl rfl
  dsimp only [detPolynomialLaw]
  congr!

/-- The component of `LinearMap.detPolynomialLaw R M` at a commutative `R`-algebra `S : Type u`
sends `w : S ⊗[R] Module.End R M` to
`LinearMap.det (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] 1`. -/
@[grind =]
theorem detPolynomialLaw_toFun' (S : Type u) [CommRing S] [Algebra R S]
    (w : S ⊗[R] Module.End R M) :
    (LinearMap.detPolynomialLaw R M).toFun' S w =
      LinearMap.det (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] (1 : R) :=
  detPolynomialLaw_def R M S w

variable {R M} in
/-- Basis-invariance factorization: for any finite `R`-basis `b : Module.Basis I R M`,
`LinearMap.detPolynomialLaw R M` factors as `Matrix.detPolynomialLaw I R` composed with the linear
polynomial law of `LinearMap.toMatrixAlgEquiv b`. -/
theorem detPolynomialLaw_eq_comp_toMatrixAlgEquiv {I : Type*} [Fintype I] [DecidableEq I]
    (b : Module.Basis I R M) :
    LinearMap.detPolynomialLaw R M =
      (Matrix.detPolynomialLaw I R).comp
        (LinearMap.toMatrixAlgEquiv b).toLinearMap.toPolynomialLaw := by
  ext S _ _ w
  let _ : CommRing S := RingHom.commSemiringToCommRing (algebraMap R S)
  rw [detPolynomialLaw_toFun', PolynomialLaw.comp_toFun', Function.comp_apply,
    LinearMap.toPolynomialLaw_toFun', Matrix.detPolynomialLaw_toFun',
    det_tensorProductEnd_eq_det_matrixEquivTensor b]

/-- The component of `LinearMap.detPolynomialLaw R M` at a commutative `R`-algebra `S` in any
universe sends `w : S ⊗[R] Module.End R M` to
`LinearMap.det (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem detPolynomialLaw_toFun (S : Type*) [CommRing S] [Algebra R S]
    (w : S ⊗[R] Module.End R M) :
    (LinearMap.detPolynomialLaw R M).toFun S w =
      LinearMap.det (LinearMap.tensorProductEnd R S M w) ⊗ₜ[R] (1 : R) := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [detPolynomialLaw_eq_comp_toMatrixAlgEquiv b, PolynomialLaw.toFun_comp_apply,
    LinearMap.toPolynomialLaw_toFun, Matrix.detPolynomialLaw_toFun,
    ← det_tensorProductEnd_eq_det_matrixEquivTensor b]

/-- The ground map of `LinearMap.detPolynomialLaw R M` is `LinearMap.det`. -/
@[simp, grind =]
theorem ground_detPolynomialLaw (u : Module.End R M) :
    (LinearMap.detPolynomialLaw R M).ground u = LinearMap.det u := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [detPolynomialLaw_eq_comp_toMatrixAlgEquiv b, PolynomialLaw.ground_comp_apply,
    LinearMap.ground_toPolynomialLaw, Matrix.ground_detPolynomialLaw,
    AlgEquiv.toLinearMap_apply, ← LinearMap.det_toMatrix b]
  rfl

/-- `LinearMap.detPolynomialLaw R M` is multiplicative. -/
theorem isMultiplicative_detPolynomialLaw :
    (LinearMap.detPolynomialLaw R M).IsMultiplicative := by
  classical
  let b := Module.Free.chooseBasis R M
  rw [detPolynomialLaw_eq_comp_toMatrixAlgEquiv b]
  exact (Matrix.isMultiplicative_detPolynomialLaw _ R).comp
    (LinearMap.toMatrixAlgEquiv b).toAlgHom.isMultiplicative_toPolynomialLaw

/-- `LinearMap.detPolynomialLaw R M` is homogeneous of degree `Module.finrank R M`. -/
theorem isHomogeneousOfDegree_detPolynomialLaw :
    (LinearMap.detPolynomialLaw R M).IsHomogeneousOfDegree (Module.finrank R M) := by
  rcases subsingleton_or_nontrivial R with hR | hR
  · rw [PolynomialLaw.isHomogeneousOfDegree_iff]
    intro S _ _ _ _
    have : Subsingleton (S ⊗[R] R) := Module.subsingleton R (S ⊗[R] R)
    exact Subsingleton.elim _ _
  · classical
    let b := Module.Free.chooseBasis R M
    rw [detPolynomialLaw_eq_comp_toMatrixAlgEquiv b, Module.finrank_eq_card_chooseBasisIndex]
    simpa only [one_mul] using (Matrix.isHomogeneousOfDegree_detPolynomialLaw _ R).comp
      (LinearMap.toMatrixAlgEquiv b).toLinearMap.isHomogeneousOfDegree_toPolynomialLaw

end DetPolynomialLaw

end LinearMap

/-! ### Algebra norm polynomial law and higher-degree multiplicative witness -/

namespace Algebra

section NormPolynomialLaw

/-- For a commutative semiring `R`, an `R`-algebra `A`, a commutative `R`-algebra `S`, and
`z : S ⊗[R] A`, transporting the `S`-base change of left multiplication `Algebra.lmul R A` along
`LinearMap.tensorProductEnd R S A` yields left multiplication `Algebra.lmul S (S ⊗[R] A) z`. -/
theorem tensorProductEnd_baseChange_lmul {R : Type*} [CommSemiring R]
    {A : Type*} [Semiring A] [Algebra R A] {S : Type*} [CommSemiring S] [Algebra R S]
    (z : S ⊗[R] A) :
    LinearMap.tensorProductEnd R S A ((Algebra.lmul R A).toLinearMap.baseChange S z) =
      Algebra.lmul S (S ⊗[R] A) z := by
  induction z using TensorProduct.inductionOn with
  | tmul s a =>
    apply TensorProduct.AlgebraTensorModule.ext
    intro t b
    simp [TensorProduct.smul_tmul', smul_eq_mul]
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add]

variable (R : Type u) [CommRing R] (A : Type*) [Ring A] [Algebra R A]
  [Module.Free R A] [Module.Finite R A]

/-- The algebra norm polynomial law `A →ₚₗ[R] R` of an associative unital `R`-algebra `A` whose
underlying `R`-module is finite and free, defined as `LinearMap.detPolynomialLaw R A` composed with
the linear polynomial law of left multiplication `Algebra.lmul R A`. -/
def normPolynomialLaw : A →ₚₗ[R] R :=
  (LinearMap.detPolynomialLaw R A).comp (Algebra.lmul R A).toLinearMap.toPolynomialLaw

theorem normPolynomialLaw_def :
    Algebra.normPolynomialLaw R A =
      (LinearMap.detPolynomialLaw R A).comp (Algebra.lmul R A).toLinearMap.toPolynomialLaw :=
  (rfl)

/-- The component of `Algebra.normPolynomialLaw R A` at a commutative `R`-algebra `S` in any
universe sends `z : S ⊗[R] A` to `Algebra.norm S z ⊗ₜ[R] 1`. -/
@[simp, grind =]
theorem normPolynomialLaw_toFun (S : Type*) [CommRing S] [Algebra R S] (z : S ⊗[R] A) :
    (Algebra.normPolynomialLaw R A).toFun S z = Algebra.norm S z ⊗ₜ[R] (1 : R) := by
  rw [normPolynomialLaw_def, PolynomialLaw.toFun_comp_apply, LinearMap.toPolynomialLaw_toFun,
    LinearMap.detPolynomialLaw_toFun, tensorProductEnd_baseChange_lmul, ← Algebra.norm_apply]

/-- The component of `Algebra.normPolynomialLaw R A` at a commutative `R`-algebra `S : Type u`
sends `z : S ⊗[R] A` to `Algebra.norm S z ⊗ₜ[R] 1`. -/
@[grind =]
theorem normPolynomialLaw_toFun' (S : Type u) [CommRing S] [Algebra R S] (z : S ⊗[R] A) :
    (Algebra.normPolynomialLaw R A).toFun' S z = Algebra.norm S z ⊗ₜ[R] (1 : R) := by
  rw [PolynomialLaw.toFun'_eq_toFun, normPolynomialLaw_toFun]

/-- The ground map of `Algebra.normPolynomialLaw R A` coincides with `Algebra.norm R`. -/
@[simp, grind =]
theorem ground_normPolynomialLaw :
    (Algebra.normPolynomialLaw R A).ground = Algebra.norm R := by
  ext a
  rw [normPolynomialLaw_def, PolynomialLaw.ground_comp_apply, LinearMap.ground_toPolynomialLaw,
    LinearMap.ground_detPolynomialLaw, AlgHom.toLinearMap_apply, ← Algebra.norm_apply]

@[grind =]
theorem ground_normPolynomialLaw_apply (a : A) :
    (Algebra.normPolynomialLaw R A).ground a = Algebra.norm R a :=
  congrFun (ground_normPolynomialLaw R A) a

/-- `Algebra.normPolynomialLaw R A` is homogeneous of degree `Module.finrank R A`. -/
theorem isHomogeneousOfDegree_normPolynomialLaw :
    (Algebra.normPolynomialLaw R A).IsHomogeneousOfDegree (Module.finrank R A) := by
  rw [normPolynomialLaw_def]
  simpa only [one_mul] using (LinearMap.isHomogeneousOfDegree_detPolynomialLaw R A).comp
    (Algebra.lmul R A).toLinearMap.isHomogeneousOfDegree_toPolynomialLaw

/-- `Algebra.normPolynomialLaw R A` is multiplicative. -/
theorem isMultiplicative_normPolynomialLaw :
    (Algebra.normPolynomialLaw R A).IsMultiplicative :=
  (LinearMap.isMultiplicative_detPolynomialLaw R A).comp
    (Algebra.lmul R A).isMultiplicative_toPolynomialLaw

end NormPolynomialLaw

end Algebra

namespace Matrix

section SeparationWitness

/-- The `2 × 2` integer matrix determinant polynomial law is not homogeneous of degree `1`. -/
theorem not_isHomogeneousOfDegree_one_detPolynomialLaw_fin_two_int :
    ¬ (Matrix.detPolynomialLaw (Fin 2) ℤ).IsHomogeneousOfDegree 1 := by
  intro h1
  have h2 : (Matrix.detPolynomialLaw (Fin 2) ℤ).IsHomogeneousOfDegree 2 := by
    simpa using Matrix.isHomogeneousOfDegree_detPolynomialLaw (Fin 2) ℤ
  have hzero : Matrix.detPolynomialLaw (Fin 2) ℤ = 0 :=
    h2.eq_zero_of_ne h1 (by decide)
  have hone : (Matrix.detPolynomialLaw (Fin 2) ℤ).ground 1 =
      (0 : Matrix (Fin 2) (Fin 2) ℤ →ₚₗ[ℤ] ℤ).ground 1 :=
    congrArg (fun f ↦ f.ground 1) hzero
  rw [Matrix.ground_detPolynomialLaw, Matrix.det_one, PolynomialLaw.ground_zero,
    Pi.zero_apply] at hone
  exact one_ne_zero hone

/-- The `2 × 2` integer matrix determinant polynomial law is not induced by any `ℤ`-linear map
`Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ`. -/
theorem not_exists_linearMap_toPolynomialLaw_eq_detPolynomialLaw_fin_two_int :
    ¬ ∃ u : Matrix (Fin 2) (Fin 2) ℤ →ₗ[ℤ] ℤ,
      u.toPolynomialLaw = Matrix.detPolynomialLaw (Fin 2) ℤ := by
  intro h
  exact not_isHomogeneousOfDegree_one_detPolynomialLaw_fin_two_int
    (PolynomialLaw.isHomogeneousOfDegree_one_iff.mpr h)

/-- The `2 × 2` integer matrix determinant polynomial law is not induced by any `ℤ`-algebra
homomorphism `Matrix (Fin 2) (Fin 2) ℤ →ₐ[ℤ] ℤ`. -/
theorem not_exists_algHom_toPolynomialLaw_eq_detPolynomialLaw_fin_two_int :
    ¬ ∃ φ : Matrix (Fin 2) (Fin 2) ℤ →ₐ[ℤ] ℤ,
      φ.toLinearMap.toPolynomialLaw = Matrix.detPolynomialLaw (Fin 2) ℤ := by
  rintro ⟨φ, hφ⟩
  exact not_exists_linearMap_toPolynomialLaw_eq_detPolynomialLaw_fin_two_int ⟨φ.toLinearMap, hφ⟩

/-- Higher-degree multiplicative witness: there exists a polynomial law on
`Matrix (Fin 2) (Fin 2) ℤ` that is multiplicative and homogeneous of degree `2`, and not
homogeneous of degree `1`. -/
theorem exists_isMultiplicative_and_not_isHomogeneousOfDegree_one :
    ∃ f : Matrix (Fin 2) (Fin 2) ℤ →ₚₗ[ℤ] ℤ,
      f.IsMultiplicative ∧ f.IsHomogeneousOfDegree 2 ∧ ¬ f.IsHomogeneousOfDegree 1 :=
  ⟨Matrix.detPolynomialLaw (Fin 2) ℤ,
   Matrix.isMultiplicative_detPolynomialLaw (Fin 2) ℤ,
   by simpa using Matrix.isHomogeneousOfDegree_detPolynomialLaw (Fin 2) ℤ,
   not_isHomogeneousOfDegree_one_detPolynomialLaw_fin_two_int⟩

end SeparationWitness

end Matrix
