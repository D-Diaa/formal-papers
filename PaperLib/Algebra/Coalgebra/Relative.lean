module

public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.RingTheory.Coalgebra.Hom
public import Mathlib.RingTheory.HopfAlgebra.TensorProduct
public import PaperLib.Algebra.HopfAlgebra.Antipode

import TauCeti.Algebra.Coalgebra.BaseChange
import TauCeti.Algebra.HopfAlgebra.Basic
import TauCeti.Algebra.TensorProduct.BaseChange

/-!
# Relative Coalgebra Homomorphisms

This module develops `(R, A)`-relative coalgebra homomorphisms `f : H →ₗ[R] G` from an
`R`-coalgebra `H` to an `A`-coalgebra `G`, where `A` is a commutative `R`-algebra.

## Main declarations

- `Coalgebra.IsRelativeCoalgHom`, `Coalgebra.isRelativeCoalgHom_def`,
  `Coalgebra.isRelativeCoalgHom_iff`, `Coalgebra.IsRelativeCoalgHom.toCoalgHom`,
  `Coalgebra.isRelativeCoalgHom_liftBaseChangeEquiv_symm`, `Coalgebra.isRelativeCoalgHom_symm_iff`,
  `Coalgebra.relativeCoalgHomEquiv`, `Coalgebra.baseChangeTensorMap`,
  `Coalgebra.isRelativeCoalgHom_iff_apply`: definition, adjunction equivalence, and pointwise law.
- `LinearMap.isAlgHom_iff_liftBaseChange`, `AlgHom.isAlgHom_liftBaseChange_iff`,
  `LinearMap.liftBaseChange_mem_iff`, `LinearMap.liftBaseChange_graded_iff`: algebra/grading
  compatibility under `liftBaseChange`.
- `Coalgebra.baseChangeCoalgHom`, `Coalgebra.cancelBaseChangeCoalgEquiv`: base-change functoriality.
- `Coalgebra.IsRelativeCoalgHom.comp_coalgHom_left`,
  `Coalgebra.IsRelativeCoalgHom.comp_coalgHom_right`,
  `Coalgebra.IsRelativeCoalgHom.baseChange_left`, `Coalgebra.IsRelativeCoalgHom.map_tensor_left`,
  `Coalgebra.IsBaseChangeTensorModule`, `Coalgebra.IsBaseChangeTensorCoalgebra`,
  `Coalgebra.IsRelativeCoalgHom.lTensor_baseChange`, `Coalgebra.IsRelativeCoalgHom.comp_relative`:
  composition and base-change laws (with scoped instances in `Coalgebra.BaseChangeTensor`).
- `Coalgebra.IsRelativeCoalgHom.toBialgHom`, `Coalgebra.IsRelativeCoalgHom.comp_antipode`,
  `Coalgebra.IsRelativeCoalgHom.map_antipode`: antipode preservation for Hopf-algebra homs.
- `Coalgebra.polynomial_int_relativeCoalgHom_witness`,
  `Coalgebra.polynomial_int_not_isRelativeCoalgHom_witness`: `Polynomial ℤ` witnesses.
-/

@[expose] public section

open scoped TensorProduct

namespace Coalgebra

section IsRelativeCoalgHom

variable {R : Type*} (A : Type*) {H G : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid H] [Module R H] [AddCommMonoid G] [Module R G] [Module A G] [IsScalarTower R A G]

/-- Lift `(x, y) ↦ f x ⊗ₜ[A] f y` to an `R`-linear map `H ⊗[R] H →ₗ[R] G ⊗[A] G`. -/
def baseChangeTensorMap (f : H →ₗ[R] G) : H ⊗[R] H →ₗ[R] G ⊗[A] G :=
  _root_.TensorProduct.lift <| LinearMap.mk₂ R (fun x y : H ↦ f x ⊗ₜ[A] f y)
    (fun _ _ _ ↦ by rw [map_add, _root_.TensorProduct.add_tmul])
    (fun r x y ↦ by rw [map_smul, ← IsScalarTower.algebraMap_smul A r (f x),
      _root_.TensorProduct.smul_tmul', IsScalarTower.algebraMap_smul])
    (fun _ _ _ ↦ by rw [map_add, _root_.TensorProduct.tmul_add])
    (fun r x y ↦ by rw [map_smul, ← IsScalarTower.algebraMap_smul A r (f y),
      _root_.TensorProduct.tmul_smul, IsScalarTower.algebraMap_smul])

/-- Evaluation of `Coalgebra.baseChangeTensorMap` on a pure tensor. -/
@[simp, grind =] theorem baseChangeTensorMap_tmul (f : H →ₗ[R] G) (x y : H) :
    baseChangeTensorMap A f (x ⊗ₜ[R] y) = f x ⊗ₜ[A] f y := rfl

variable [CoalgebraStruct R H] [CoalgebraStruct A G]

/-- An `R`-linear map `f : H →ₗ[R] G` is `(R, A)`-relative iff `f.liftBaseChange A` preserves
the `A`-counit and `A`-comultiplication. -/
def IsRelativeCoalgHom (f : H →ₗ[R] G) : Prop :=
  counit (R := A) ∘ₗ f.liftBaseChange A = counit (R := A) ∧
    _root_.TensorProduct.map (f.liftBaseChange A) (f.liftBaseChange A) ∘ₗ comul (R := A) =
      comul (R := A) ∘ₗ f.liftBaseChange A

/-- Definitional unfolding of `Coalgebra.IsRelativeCoalgHom`. -/
theorem isRelativeCoalgHom_def (f : H →ₗ[R] G) : IsRelativeCoalgHom A f =
    (counit (R := A) ∘ₗ f.liftBaseChange A = counit (R := A) ∧
      _root_.TensorProduct.map (f.liftBaseChange A) (f.liftBaseChange A) ∘ₗ comul (R := A) =
        comul (R := A) ∘ₗ f.liftBaseChange A) := rfl

/-- Equational characterization of `Coalgebra.IsRelativeCoalgHom`. -/
@[simp, grind =] theorem isRelativeCoalgHom_iff (f : H →ₗ[R] G) : IsRelativeCoalgHom A f ↔
    counit (R := A) ∘ₗ f.liftBaseChange A = counit (R := A) ∧
      _root_.TensorProduct.map (f.liftBaseChange A) (f.liftBaseChange A) ∘ₗ comul (R := A) =
        comul (R := A) ∘ₗ f.liftBaseChange A := Iff.rfl

variable {A} in
/-- Bundle an `(R, A)`-relative map `f : H →ₗ[R] G` as `A ⊗[R] H →ₗc[A] G`. -/
def IsRelativeCoalgHom.toCoalgHom {f : H →ₗ[R] G} (hf : IsRelativeCoalgHom A f) :
    A ⊗[R] H →ₗc[A] G where __ := f.liftBaseChange A; counit_comp := hf.1; map_comp_comul := hf.2

/-- Underlying `A`-linear map of `IsRelativeCoalgHom.toCoalgHom`. -/
@[simp] theorem IsRelativeCoalgHom.toCoalgHom_toLinearMap {f : H →ₗ[R] G}
    (hf : IsRelativeCoalgHom A f) : (hf.toCoalgHom : A ⊗[R] H →ₗ[A] G) = f.liftBaseChange A := rfl

/-- Pointwise evaluation of `IsRelativeCoalgHom.toCoalgHom`. -/
@[simp, grind =] theorem IsRelativeCoalgHom.toCoalgHom_apply {f : H →ₗ[R] G}
    (hf : IsRelativeCoalgHom A f) (z : A ⊗[R] H) : hf.toCoalgHom z = f.liftBaseChange A z := rfl

/-- Restricting `g : A ⊗[R] H →ₗc[A] G` along `h ↦ 1 ⊗ₜ[R] h` yields an `(R, A)`-relative
coalgebra homomorphism. -/
theorem isRelativeCoalgHom_liftBaseChangeEquiv_symm (g : A ⊗[R] H →ₗc[A] G) :
    IsRelativeCoalgHom A ((LinearMap.liftBaseChangeEquiv A).symm g.toLinearMap) := by
  rw [isRelativeCoalgHom_iff,
    show ((LinearMap.liftBaseChangeEquiv A).symm g.toLinearMap).liftBaseChange A = g.toLinearMap
      from (LinearMap.liftBaseChangeEquiv A).apply_symm_apply g.toLinearMap]
  exact ⟨g.counit_comp, g.map_comp_comul⟩

/-- Bundling the restriction of `g : A ⊗[R] H →ₗc[A] G` back recovers `g`. -/
@[simp] theorem toCoalgHom_liftBaseChangeEquiv_symm (g : A ⊗[R] H →ₗc[A] G) :
    (isRelativeCoalgHom_liftBaseChangeEquiv_symm A g).toCoalgHom = g :=
  CoalgHom.linearMapOfClass_injective
    ((LinearMap.liftBaseChangeEquiv A).apply_symm_apply g.toLinearMap)

/-- Restricting `hf.toCoalgHom` via `(LinearMap.liftBaseChangeEquiv A).symm` recovers `f`. -/
theorem liftBaseChangeEquiv_symm_toCoalgHom {f : H →ₗ[R] G}
    (hf : IsRelativeCoalgHom A f) :
    (LinearMap.liftBaseChangeEquiv A).symm (hf.toCoalgHom : A ⊗[R] H →ₗ[A] G) = f :=
  (LinearMap.liftBaseChangeEquiv A).symm_apply_apply f

/-- Characterization of `IsRelativeCoalgHom` for the restriction of `g : A ⊗[R] H →ₗ[A] G`. -/
theorem isRelativeCoalgHom_symm_iff (g : A ⊗[R] H →ₗ[A] G) :
    IsRelativeCoalgHom A ((LinearMap.liftBaseChangeEquiv A).symm g) ↔
      counit (R := A) ∘ₗ g = counit (R := A) ∧
        _root_.TensorProduct.map g g ∘ₗ comul (R := A) = comul (R := A) ∘ₗ g := by
  rw [isRelativeCoalgHom_iff, show ((LinearMap.liftBaseChangeEquiv A).symm g).liftBaseChange A =
    g from (LinearMap.liftBaseChangeEquiv A).apply_symm_apply g]

/-- An `R`-linear map `f : H →ₗ[R] G` is `(R, A)`-relative iff it is the restriction of some
`A`-coalgebra homomorphism `g : A ⊗[R] H →ₗc[A] G`. -/
theorem isRelativeCoalgHom_iff_exists_coalgHom (f : H →ₗ[R] G) :
    IsRelativeCoalgHom A f ↔
      ∃ g : A ⊗[R] H →ₗc[A] G, (LinearMap.liftBaseChangeEquiv A).symm g.toLinearMap = f :=
  ⟨fun hf ↦ ⟨hf.toCoalgHom, liftBaseChangeEquiv_symm_toCoalgHom A hf⟩,
   fun ⟨g, hg⟩ ↦ hg ▸ isRelativeCoalgHom_liftBaseChangeEquiv_symm A g⟩

/-- Equivalence between `(R, A)`-relative coalgebra homomorphisms `H → G` and `A`-coalgebra
homomorphisms `A ⊗[R] H →ₗc[A] G`. -/
def relativeCoalgHomEquiv :
    {f : H →ₗ[R] G // IsRelativeCoalgHom A f} ≃ (A ⊗[R] H →ₗc[A] G) where
  toFun f := f.2.toCoalgHom
  invFun g := ⟨(LinearMap.liftBaseChangeEquiv A).symm g.toLinearMap,
    isRelativeCoalgHom_liftBaseChangeEquiv_symm A g⟩
  left_inv f := Subtype.ext (liftBaseChangeEquiv_symm_toCoalgHom A f.2)
  right_inv g := toCoalgHom_liftBaseChangeEquiv_symm A g

/-- Forward evaluation of `Coalgebra.relativeCoalgHomEquiv`. -/
@[simp] theorem relativeCoalgHomEquiv_apply (f : {f : H →ₗ[R] G // IsRelativeCoalgHom A f}) :
    relativeCoalgHomEquiv A f = f.2.toCoalgHom := rfl

/-- Inverse evaluation of `Coalgebra.relativeCoalgHomEquiv`. -/
@[simp] theorem relativeCoalgHomEquiv_symm_apply (g : A ⊗[R] H →ₗc[A] G) :
    ((relativeCoalgHomEquiv A).symm g : H →ₗ[R] G) =
      (LinearMap.liftBaseChangeEquiv A).symm g.toLinearMap := rfl

omit [CoalgebraStruct A G] in
private lemma map_liftBaseChange_baseChange_comul (f : H →ₗ[R] G) (a : A) (h : H) :
    _root_.TensorProduct.map (f.liftBaseChange A) (f.liftBaseChange A)
        (comul (R := A) (a ⊗ₜ[R] h)) = a • baseChangeTensorMap A f (comul (R := R) h) := by
  rw [TauCeti.Coalgebra.baseChange_comul_tmul A a h]
  induction comul (R := R) h using _root_.TensorProduct.inductionOn with
  | add _ _ hx hy => simp only [_root_.TensorProduct.tmul_add, map_add, smul_add, hx, hy]
  | tmul _ _ => simp [_root_.TensorProduct.smul_tmul']

/-- Pointwise characterization of `Coalgebra.IsRelativeCoalgHom`. -/
theorem isRelativeCoalgHom_iff_apply (f : H →ₗ[R] G) : IsRelativeCoalgHom A f ↔
    (∀ h : H, counit (R := A) (f h) = algebraMap R A (counit (R := R) h)) ∧
      (∀ h : H, baseChangeTensorMap A f (comul (R := R) h) = comul (R := A) (f h)) := by
  refine ⟨fun hf ↦ ⟨fun h ↦ by
    simpa [Algebra.algebraMap_eq_smul_one] using LinearMap.congr_fun hf.1 (1 ⊗ₜ[R] h),
    fun h ↦ by
      have hm := LinearMap.congr_fun hf.2 (1 ⊗ₜ[R] h)
      simp only [LinearMap.comp_apply, map_liftBaseChange_baseChange_comul, one_smul,
        LinearMap.liftBaseChange_one_tmul] at hm; exact hm⟩, fun ⟨hc, hm⟩ ↦ ?_⟩
  rw [isRelativeCoalgHom_iff]; refine ⟨?_, ?_⟩
  · ext h; simp only [LinearMap.coe_restrictScalars, LinearMap.coe_comp, Function.comp_apply,
      _root_.TensorProduct.AlgebraTensorModule.curry_apply, _root_.TensorProduct.curry_apply,
      LinearMap.liftBaseChange_tmul, _root_.TensorProduct.counit_tmul, CommSemiring.counit_apply,
      one_smul, hc h, Algebra.algebraMap_eq_smul_one]
  · apply _root_.TensorProduct.AlgebraTensorModule.ext; intro a h
    simp only [LinearMap.comp_apply, map_liftBaseChange_baseChange_comul,
      LinearMap.liftBaseChange_tmul, map_smul, hm h]

variable {A} in
/-- Pointwise counit equation for an `(R, A)`-relative coalgebra homomorphism. -/
theorem IsRelativeCoalgHom.counit_apply {f : H →ₗ[R] G} (hf : IsRelativeCoalgHom A f) (h : H) :
    counit (R := A) (f h) = algebraMap R A (counit (R := R) h) :=
  ((isRelativeCoalgHom_iff_apply A f).mp hf).1 h

variable {A} in
/-- Pointwise comultiplication equation for an `(R, A)`-relative coalgebra homomorphism. -/
theorem IsRelativeCoalgHom.comul_apply {f : H →ₗ[R] G} (hf : IsRelativeCoalgHom A f) (h : H) :
    baseChangeTensorMap A f (comul (R := R) h) = comul (R := A) (f h) :=
  ((isRelativeCoalgHom_iff_apply A f).mp hf).2 h

end IsRelativeCoalgHom

end Coalgebra

/-! ### Algebra and grading compatibility under `liftBaseChange` -/

section AlgAndGraded

variable {R : Type*} (A : Type*) {H G : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

section Alg

variable [Semiring H] [Algebra R H] [Semiring G] [Algebra R G] [Algebra A G]
  [IsScalarTower R A G]

/-- An `R`-linear map `f : H →ₗ[R] G` preserves `1` and `*` iff `f.liftBaseChange A` does. -/
theorem LinearMap.isAlgHom_iff_liftBaseChange (f : H →ₗ[R] G) :
    (f 1 = 1 ∧ ∀ x y : H, f (x * y) = f x * f y) ↔
      (f.liftBaseChange A 1 = 1 ∧ ∀ x y : A ⊗[R] H,
        f.liftBaseChange A (x * y) = f.liftBaseChange A x * f.liftBaseChange A y) := by
  constructor
  · rintro ⟨h1, hmul⟩
    let ψ : A ⊗[R] H →ₐ[A] G := AlgHom.liftEquiv R A H G (AlgHom.ofLinearMap f h1 hmul)
    have hψ : ψ.toLinearMap = f.liftBaseChange A := AlgHom.liftEquiv_toLinearMap _
    exact ⟨by rw [← hψ]; exact map_one ψ, fun x y ↦ by rw [← hψ]; exact map_mul ψ x y⟩
  · rintro ⟨h1, hmul⟩; refine ⟨by simpa [Algebra.TensorProduct.one_def] using h1, fun x y ↦ ?_⟩
    simpa [Algebra.TensorProduct.tmul_mul_tmul] using hmul (1 ⊗ₜ[R] x) (1 ⊗ₜ[R] y)

/-- `f : H →ₗ[R] G` underlies `H →ₐ[R] G` iff `f.liftBaseChange A` underlies `A ⊗[R] H →ₐ[A] G`. -/
theorem AlgHom.isAlgHom_liftBaseChange_iff (f : H →ₗ[R] G) :
    (∃ φ : H →ₐ[R] G, φ.toLinearMap = f) ↔
      ∃ ψ : A ⊗[R] H →ₐ[A] G, ψ.toLinearMap = f.liftBaseChange A := by
  constructor
  · rintro ⟨φ, rfl⟩; exact ⟨AlgHom.liftEquiv R A H G φ, AlgHom.liftEquiv_toLinearMap φ⟩
  · rintro ⟨ψ, hψ⟩; refine ⟨(AlgHom.liftEquiv R A H G).symm ψ, ?_⟩
    ext h; simpa using LinearMap.congr_fun hψ (1 ⊗ₜ[R] h)

end Alg

section Graded

variable [AddCommMonoid H] [Module R H] [AddCommMonoid G] [Module R G] [Module A G]
  [IsScalarTower R A G]

/-- An `R`-linear map `f : H →ₗ[R] G` maps `p ≤ H` into `q ≤ G` iff `f.liftBaseChange A` maps
`p.baseChange A` into `q`. -/
theorem LinearMap.liftBaseChange_mem_iff (f : H →ₗ[R] G) (p : Submodule R H) (q : Submodule A G) :
    (∀ h : H, h ∈ p → f h ∈ q) ↔
      ∀ z : A ⊗[R] H, z ∈ p.baseChange A → f.liftBaseChange A z ∈ q := by
  have hL : (∀ h : H, h ∈ p → f h ∈ q) ↔ p ≤ (q.comap (f.liftBaseChange A) |>.restrictScalars R
      ).comap (_root_.TensorProduct.mk R A H 1) := by simp [IsConcreteLE.le_iff]
  have hR : (∀ z : A ⊗[R] H, z ∈ p.baseChange A → f.liftBaseChange A z ∈ q) ↔
      p.baseChange A ≤ q.comap (f.liftBaseChange A) := by simp [IsConcreteLE.le_iff]
  rw [hL, hR]; exact Submodule.baseChange_le_iff_le_comap.symm

/-- `f : H →ₗ[R] G` preserves `ℬ n → 𝒢 n` iff `f.liftBaseChange A` maps `(ℬ n).baseChange A` into
`𝒢 n`. -/
theorem LinearMap.liftBaseChange_graded_iff {ι : Type*} (f : H →ₗ[R] G)
    (ℬ : ι → Submodule R H) (𝒢 : ι → Submodule A G) :
    (∀ n h, h ∈ ℬ n → f h ∈ 𝒢 n) ↔
      ∀ n z, z ∈ (ℬ n).baseChange A → f.liftBaseChange A z ∈ 𝒢 n :=
  forall_congr' fun n ↦ f.liftBaseChange_mem_iff A (ℬ n) (𝒢 n)

end Graded

end AlgAndGraded

/-! ### Composition and base-change functoriality laws -/

namespace Coalgebra

section CoalgebraBaseChangeHelpers

variable {R : Type*} (A : Type*) {F H : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid F] [Module R F] [CoalgebraStruct R F]
  [AddCommMonoid H] [Module R H] [CoalgebraStruct R H]

/-- Scalar extension of `e : F →ₗc[R] H` to `A ⊗[R] F →ₗc[A] A ⊗[R] H`. -/
def baseChangeCoalgHom (e : F →ₗc[R] H) : A ⊗[R] F →ₗc[A] A ⊗[R] H where
  __ := e.toLinearMap.baseChange A
  counit_comp := by
    ext x; simp only [LinearMap.coe_restrictScalars, LinearMap.coe_comp, Function.comp_apply,
      _root_.TensorProduct.AlgebraTensorModule.curry_apply, _root_.TensorProduct.curry_apply,
      LinearMap.baseChange_tmul, _root_.TensorProduct.counit_tmul, CommSemiring.counit_apply]
    exact congrArg (· • (1 : A)) (CoalgHomClass.counit_comp_apply e x)
  map_comp_comul := by
    apply _root_.TensorProduct.AlgebraTensorModule.ext; intro a x
    simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul,
      TauCeti.Coalgebra.baseChange_comul_tmul]
    have hmap : _root_.TensorProduct.map e.toLinearMap e.toLinearMap (comul (R := R) x) =
        comul (R := R) (e.toLinearMap x) := CoalgHomClass.map_comp_comul_apply e x
    rw [← hmap]; induction comul (R := R) x using _root_.TensorProduct.inductionOn with
    | add _ _ hp hq => simp only [_root_.TensorProduct.tmul_add, map_add, hp, hq]
    | tmul _ _ => simp

/-- Underlying `A`-linear map of `Coalgebra.baseChangeCoalgHom`. -/
@[simp] theorem baseChangeCoalgHom_toLinearMap (e : F →ₗc[R] H) :
    (baseChangeCoalgHom A e : A ⊗[R] F →ₗ[A] A ⊗[R] H) = e.toLinearMap.baseChange A := rfl

/-- Pointwise evaluation of `Coalgebra.baseChangeCoalgHom`. -/
@[simp, grind =] theorem baseChangeCoalgHom_apply (e : F →ₗc[R] H) (z : A ⊗[R] F) :
    baseChangeCoalgHom A e z = e.toLinearMap.baseChange A z := rfl

variable (B : Type*) [CommSemiring B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]

/-- Tensor cancellation `B ⊗[A] (A ⊗[R] H) ≃ₗc[B] B ⊗[R] H` as a `B`-coalgebra equivalence. -/
def cancelBaseChangeCoalgEquiv : B ⊗[A] (A ⊗[R] H) ≃ₗc[B] B ⊗[R] H where
  __ := _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B H
  counit_comp := _root_.TensorProduct.AlgebraTensorModule.ext fun _ y ↦
    _root_.TensorProduct.inductionOn y (fun _ _ ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        _root_.TensorProduct.counit_tmul, CommSemiring.counit_apply]; rw [← smul_assoc])
    fun _ _ hu hv ↦ by simp only [_root_.TensorProduct.tmul_add, map_add, hu, hv]
  map_comp_comul := _root_.TensorProduct.AlgebraTensorModule.ext fun _ y ↦
    _root_.TensorProduct.inductionOn y (fun _ h ↦ by
      simp only [LinearMap.comp_apply, LinearEquiv.coe_coe,
        _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul,
        TauCeti.Coalgebra.baseChange_comul_tmul]
      induction comul (R := R) h using _root_.TensorProduct.inductionOn with
      | add _ _ hp hq => simp only [_root_.TensorProduct.tmul_add, map_add, hp, hq]
      | tmul _ _ => simp only [_root_.TensorProduct.AlgebraTensorModule.distribBaseChange_tmul,
          _root_.TensorProduct.map_tmul, LinearEquiv.coe_coe,
          _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange_tmul, one_smul])
    fun _ _ hu hv ↦ by simp only [_root_.TensorProduct.tmul_add, map_add, hu, hv]

/-- Underlying `B`-linear equivalence of `Coalgebra.cancelBaseChangeCoalgEquiv`. -/
@[simp] theorem cancelBaseChangeCoalgEquiv_toLinearEquiv :
    (cancelBaseChangeCoalgEquiv A B (H := H)).toLinearEquiv =
      _root_.TensorProduct.AlgebraTensorModule.cancelBaseChange R A B B H := rfl

end CoalgebraBaseChangeHelpers

section CompositionAB

variable {R A F H G I : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [AddCommMonoid F] [Module R F] [CoalgebraStruct R F]
  [AddCommMonoid H] [Module R H] [CoalgebraStruct R H]
  [AddCommMonoid G] [Module R G] [Module A G] [IsScalarTower R A G] [CoalgebraStruct A G]
  [AddCommMonoid I] [Module R I] [Module A I] [IsScalarTower R A I] [CoalgebraStruct A I]

/-- Postcomposition by an `A`-coalgebra homomorphism preserves `(R, A)`-relative coalgebra
homomorphisms. -/
theorem IsRelativeCoalgHom.comp_coalgHom_left {f : H →ₗ[R] G} (hf : IsRelativeCoalgHom A f)
    (g : G →ₗc[A] I) : IsRelativeCoalgHom A ((g : G →ₗ[A] I).restrictScalars R ∘ₗ f) := by
  rw [isRelativeCoalgHom_iff, ← LinearMap.comp_liftBaseChange]
  exact ⟨(g.comp hf.toCoalgHom).counit_comp, (g.comp hf.toCoalgHom).map_comp_comul⟩

/-- Precomposition by an `R`-coalgebra homomorphism preserves `(R, A)`-relative coalgebra
homomorphisms. -/
theorem IsRelativeCoalgHom.comp_coalgHom_right {f : H →ₗ[R] G} (hf : IsRelativeCoalgHom A f)
    (e : F →ₗc[R] H) : IsRelativeCoalgHom A (f ∘ₗ (e : F →ₗ[R] H)) := by
  let ψ : A ⊗[R] F →ₗc[A] G := hf.toCoalgHom.comp (baseChangeCoalgHom A e)
  have hψ : ψ.toLinearMap = (f ∘ₗ (e : F →ₗ[R] H)).liftBaseChange A := by
    apply _root_.TensorProduct.AlgebraTensorModule.ext; intro a x; simp [ψ]
  rw [isRelativeCoalgHom_iff, ← hψ]; exact ⟨ψ.counit_comp, ψ.map_comp_comul⟩

end CompositionAB

section CompositionTower

variable {R A B H G I : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] [Algebra A B] [IsScalarTower R A B]
  [AddCommMonoid H] [Module R H] [CoalgebraStruct R H]
  [AddCommMonoid G] [Module R G] [Module A G] [IsScalarTower R A G] [CoalgebraStruct A G]

/-- Transitivity of relative coalgebra homomorphisms along a scalar tower `R → A → B`. -/
theorem IsRelativeCoalgHom.comp_relative [AddCommMonoid I] [Module R I] [Module A I] [Module B I]
    [IsScalarTower R A I] [IsScalarTower A B I] [IsScalarTower R B I] [CoalgebraStruct B I]
    {f : H →ₗ[R] G} (hf : IsRelativeCoalgHom A f) {g : G →ₗ[A] I} (hg : IsRelativeCoalgHom B g) :
    IsRelativeCoalgHom B (g.restrictScalars R ∘ₗ f) := by
  let ψ : B ⊗[R] H →ₗc[B] I := hg.toCoalgHom.comp ((baseChangeCoalgHom B hf.toCoalgHom).comp
    (cancelBaseChangeCoalgEquiv A B (H := H)).symm.toCoalgHom)
  have hψ : ψ.toLinearMap = (g.restrictScalars R ∘ₗ f).liftBaseChange B := by
    apply _root_.TensorProduct.AlgebraTensorModule.ext; intro b h; simp [ψ]
  rw [isRelativeCoalgHom_iff, ← hψ]; exact ⟨ψ.counit_comp, ψ.map_comp_comul⟩

/-- Extending scalars on the codomain along `G → B ⊗[A] G` turns an `(R, A)`-relative map into
an `(R, B)`-relative map. -/
theorem IsRelativeCoalgHom.baseChange_left {f : H →ₗ[R] G} (hf : IsRelativeCoalgHom A f) :
    have _ : SMulCommClass A R B := ⟨fun a r b ↦ by
      rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
        ← mul_assoc, ← mul_assoc, Algebra.commutes]⟩
    let _ : Module R (B ⊗[A] G) := _root_.TensorProduct.leftModule
    have _ : IsScalarTower R B (B ⊗[A] G) := ⟨fun r b x ↦ _root_.TensorProduct.inductionOn x
      (fun _ _ ↦ by simp [_root_.TensorProduct.smul_tmul', smul_assoc])
      (fun _ _ hu hv ↦ by simp [smul_add, hu, hv])⟩
    IsRelativeCoalgHom B ((_root_.TensorProduct.mk A B G 1).restrictScalars R ∘ₗ f) := by
  have _ : SMulCommClass A R B := ⟨fun a r b ↦ by
    rw [Algebra.smul_def, Algebra.smul_def, Algebra.smul_def, Algebra.smul_def,
      ← mul_assoc, ← mul_assoc, Algebra.commutes]⟩
  let _ : Module R (B ⊗[A] G) := _root_.TensorProduct.leftModule
  have _ : IsScalarTower R B (B ⊗[A] G) := ⟨fun r b x ↦ _root_.TensorProduct.inductionOn x
    (fun _ _ ↦ by simp [_root_.TensorProduct.smul_tmul', smul_assoc])
    (fun _ _ hu hv ↦ by simp [smul_add, hu, hv])⟩
  have hmk : IsRelativeCoalgHom B (_root_.TensorProduct.mk A B G 1) := by
    rw [isRelativeCoalgHom_iff, show (_root_.TensorProduct.mk A B G 1).liftBaseChange B =
        LinearMap.id from _root_.TensorProduct.AlgebraTensorModule.ext fun _ _ ↦ by
      simp [_root_.TensorProduct.smul_tmul']]
    exact ⟨(CoalgHom.id B (B ⊗[A] G)).counit_comp, (CoalgHom.id B (B ⊗[A] G)).map_comp_comul⟩
  exact hf.comp_relative hmk

end CompositionTower

section CompositionC2

variable {R A B H G : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [CommSemiring B] [Algebra R B] [AddCommMonoid H] [Module R H] [CoalgebraStruct R H]
  [AddCommMonoid G] [Module R G] [CoalgebraStruct R G]

omit [CoalgebraStruct R G] in
private lemma rTensor_smul_of_algHom (p : A →ₐ[R] B) (a : A) (x : A ⊗[R] G) :
    p.toLinearMap.rTensor G (a • x) = p a • p.toLinearMap.rTensor G x := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ hu hv => simp only [smul_add, map_add, hu, hv]
  | tmul _ _ => simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      _root_.TensorProduct.smul_tmul', smul_eq_mul, map_mul]

private def rTensorSwap (p : A →ₐ[R] B) :
    (A ⊗[R] G) ⊗[A] (A ⊗[R] G) →+ (B ⊗[R] G) ⊗[B] (B ⊗[R] G) :=
  _root_.TensorProduct.liftAddHom
    { toFun := fun x : A ⊗[R] G ↦
        { toFun := fun y : A ⊗[R] G ↦ p.toLinearMap.rTensor G x ⊗ₜ[B] p.toLinearMap.rTensor G y
          map_zero' := by simp
          map_add' := fun _ _ ↦ by rw [map_add, _root_.TensorProduct.tmul_add] }
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [_root_.TensorProduct.add_tmul] }
    (fun a x y ↦ by
      change p.toLinearMap.rTensor G (a • x) ⊗ₜ[B] p.toLinearMap.rTensor G y =
        p.toLinearMap.rTensor G x ⊗ₜ[B] p.toLinearMap.rTensor G (a • y)
      rw [rTensor_smul_of_algHom, rTensor_smul_of_algHom, _root_.TensorProduct.smul_tmul])

omit [CoalgebraStruct R H] [CoalgebraStruct R G] in
private lemma rTensorSwap_apply_baseChangeTensorMap (p : A →ₐ[R] B) (f : H →ₗ[R] A ⊗[R] G)
    (t : H ⊗[R] H) : rTensorSwap p (baseChangeTensorMap A f t) =
      baseChangeTensorMap B (p.toLinearMap.rTensor G ∘ₗ f) t :=
  _root_.TensorProduct.inductionOn t (fun _ _ ↦ rfl) fun _ _ hu hv ↦ by simp only [map_add, hu, hv]

private lemma rTensorSwap_comul (p : A →ₐ[R] B) (x : A ⊗[R] G) :
    rTensorSwap p (comul (R := A) x) = comul (R := B) (p.toLinearMap.rTensor G x) := by
  induction x using _root_.TensorProduct.inductionOn with
  | add _ _ hu hv => simp only [map_add, hu, hv]
  | tmul _ g =>
    simp only [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply,
      TauCeti.Coalgebra.baseChange_comul_tmul]
    exact _root_.TensorProduct.inductionOn (comul (R := R) g) (fun _ _ ↦ by simp [rTensorSwap])
      fun _ _ hu hv ↦ by simp only [_root_.TensorProduct.tmul_add, map_add, hu, hv]

/-- Pushing the scalar ring along `p : A →ₐ[R] B` turns an `(R, A)`-relative coalgebra
homomorphism `f : H →ₗ[R] A ⊗[R] G` into an `(R, B)`-relative coalgebra homomorphism. -/
theorem IsRelativeCoalgHom.map_tensor_left {f : H →ₗ[R] A ⊗[R] G} (hf : IsRelativeCoalgHom A f)
    (p : A →ₐ[R] B) : IsRelativeCoalgHom B (p.toLinearMap.rTensor G ∘ₗ f) := by
  rw [isRelativeCoalgHom_iff_apply]; refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.counit_rTensor,
      AlgHom.toLinearMap_apply, hf.counit_apply h]; exact p.commutes (counit (R := R) h)
  · rw [← rTensorSwap_apply_baseChangeTensorMap, hf.comul_apply h, rTensorSwap_comul,
      LinearMap.comp_apply]

end CompositionC2

section CompositionD

variable (R B A G : Type*) [CommSemiring R] [CommSemiring B] [Algebra R B]
  [CommSemiring A] [Algebra R A] [AddCommMonoid G] [Module R G] [Module A G]

/-- Compatibility predicate asserting `(b₁ ⊗ₜ[R] a) • (b₂ ⊗ₜ[R] g) = (b₁ * b₂) ⊗ₜ[R] (a • g)` on
`B ⊗[R] G` for a `(B ⊗[R] A)`-module structure. -/
class IsBaseChangeTensorModule [Module (B ⊗[R] A) (B ⊗[R] G)] : Prop where
  /-- Pure-tensor scalar action law for `B ⊗[R] A` acting on `B ⊗[R] G`. -/
  tmul_smul_tmul (b₁ b₂ : B) (a : A) (g : G) :
    (b₁ ⊗ₜ[R] a) • (b₂ ⊗ₜ[R] g) = (b₁ * b₂) ⊗ₜ[R] (a • g)

/-- Pure-tensor scalar multiplication law for a compatible `(B ⊗[R] A)`-module `B ⊗[R] G`. -/
@[simp, grind =] theorem IsBaseChangeTensorModule.smul_tmul [Module (B ⊗[R] A) (B ⊗[R] G)]
    [IsBaseChangeTensorModule R B A G] (b₁ b₂ : B) (a : A) (g : G) :
    (b₁ ⊗ₜ[R] a) • (b₂ ⊗ₜ[R] g) = (b₁ * b₂) ⊗ₜ[R] (a • g) :=
  IsBaseChangeTensorModule.tmul_smul_tmul b₁ b₂ a g

/-- `A`-balanced additive map `G ⊗[A] G →+ (B ⊗[R] G) ⊗[B ⊗[R] A] (B ⊗[R] G)`. -/
def baseChangeTensorComulAddHom [Module (B ⊗[R] A) (B ⊗[R] G)]
    [IsBaseChangeTensorModule R B A G] (b : B) :
    G ⊗[A] G →+ (B ⊗[R] G) ⊗[B ⊗[R] A] (B ⊗[R] G) :=
  _root_.TensorProduct.liftAddHom
    { toFun := fun g₁ : G ↦
        { toFun := fun g₂ : G ↦ (b ⊗ₜ[R] g₁) ⊗ₜ[B ⊗[R] A] ((1 : B) ⊗ₜ[R] g₂)
          map_zero' := by simp
          map_add' := fun _ _ ↦ by
            rw [_root_.TensorProduct.tmul_add, _root_.TensorProduct.tmul_add] }
      map_zero' := by ext; simp
      map_add' := fun _ _ ↦ by ext; simp [_root_.TensorProduct.tmul_add,
        _root_.TensorProduct.add_tmul] }
    (fun a g₁ g₂ ↦ by
      change (b ⊗ₜ[R] (a • g₁)) ⊗ₜ[B ⊗[R] A] ((1 : B) ⊗ₜ[R] g₂) =
        (b ⊗ₜ[R] g₁) ⊗ₜ[B ⊗[R] A] ((1 : B) ⊗ₜ[R] (a • g₂))
      have h1 : b ⊗ₜ[R] (a • g₁) = ((1 : B) ⊗ₜ[R] a) • (b ⊗ₜ[R] g₁) := by
        rw [IsBaseChangeTensorModule.smul_tmul, one_mul]
      have h2 : (1 : B) ⊗ₜ[R] (a • g₂) = ((1 : B) ⊗ₜ[R] a) • ((1 : B) ⊗ₜ[R] g₂) := by
        rw [IsBaseChangeTensorModule.smul_tmul, one_mul]
      rw [h1, _root_.TensorProduct.smul_tmul, h2])

/-- Evaluation of `Coalgebra.baseChangeTensorComulAddHom` on a pure tensor. -/
@[simp, grind =] theorem baseChangeTensorComulAddHom_tmul [Module (B ⊗[R] A) (B ⊗[R] G)]
    [IsBaseChangeTensorModule R B A G] (b : B) (g₁ g₂ : G) :
    baseChangeTensorComulAddHom R B A G b (g₁ ⊗ₜ[A] g₂) =
      (b ⊗ₜ[R] g₁) ⊗ₜ[B ⊗[R] A] ((1 : B) ⊗ₜ[R] g₂) := rfl

/-- Compatibility predicate asserting that the `(B ⊗[R] A)`-coalgebra structure on `B ⊗[R] G`
agrees with base change of `G`. -/
class IsBaseChangeTensorCoalgebra [CoalgebraStruct A G]
    [Module (B ⊗[R] A) (B ⊗[R] G)] [CoalgebraStruct (B ⊗[R] A) (B ⊗[R] G)] : Prop
    extends IsBaseChangeTensorModule R B A G where
  /-- Counit formula on pure tensors `b ⊗ₜ[R] g`. -/
  counit_tmul (b : B) (g : G) : counit (R := B ⊗[R] A) (b ⊗ₜ[R] g) = b ⊗ₜ[R] counit (R := A) g
  /-- Comultiplication formula on pure tensors `b ⊗ₜ[R] g`. -/
  comul_tmul (b : B) (g : G) :
    comul (R := B ⊗[R] A) (b ⊗ₜ[R] g) = baseChangeTensorComulAddHom R B A G b (comul (R := A) g)

/-- Left multiplication on `B ⊗[R] A` satisfies `IsBaseChangeTensorModule`. -/
instance instIsBaseChangeTensorModuleSelf : IsBaseChangeTensorModule R B A A where
  tmul_smul_tmul := Algebra.TensorProduct.tmul_mul_tmul

/-- Canonical `(B ⊗[R] A)`-coalgebra structure on `B ⊗[R] A` satisfies
`IsBaseChangeTensorCoalgebra`. -/
instance instIsBaseChangeTensorCoalgebraSelf : IsBaseChangeTensorCoalgebra R B A A where
  counit_tmul _ _ := rfl
  comul_tmul b a := by
    simp only [CommSemiring.comul_apply, baseChangeTensorComulAddHom_tmul]; symm
    trans ((b ⊗ₜ[R] (1 : A)) • ((1 : B) ⊗ₜ[R] (1 : A))) ⊗ₜ[B ⊗[R] A] ((1 : B) ⊗ₜ[R] a)
    · simp [smul_eq_mul]
    · rw [_root_.TensorProduct.smul_tmul, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, ← Algebra.TensorProduct.one_def]

namespace BaseChangeTensor

variable [IsScalarTower R A G]

/-- Scoped `(B ⊗[R] A)`-module structure on `B ⊗[R] G`. -/
@[instance_reducible]
scoped instance (priority := low) instModule : Module (B ⊗[R] A) (B ⊗[R] G) :=
  let s : (B ⊗[R] A) →ₗ[R] (B ⊗[R] G) →ₗ[R] (B ⊗[R] G) :=
    _root_.TensorProduct.map₂ (LinearMap.mul R B) (Algebra.lsmul R R G).toLinearMap
  { smul x z := s x z
    one_smul z := by
      change s (1 ⊗ₜ[R] 1) z = z
      induction z using _root_.TensorProduct.inductionOn with
      | add _ _ hu hv => rw [map_add, hu, hv]
      | tmul b g => change (1 * b) ⊗ₜ[R] ((1 : A) • g) = b ⊗ₜ[R] g; simp
    mul_smul x y z := by
      change s (x * y) z = s x (s y z)
      induction x using _root_.TensorProduct.inductionOn with
      | add _ _ hu hv =>
        rw [add_mul, map_add, LinearMap.add_apply, map_add, LinearMap.add_apply, hu, hv]
      | tmul b₁ a₁ => induction y using _root_.TensorProduct.inductionOn with
        | add _ _ hu hv =>
          rw [mul_add, map_add, LinearMap.add_apply, hu, hv, map_add s,
            LinearMap.add_apply, map_add]
        | tmul b₂ a₂ => induction z using _root_.TensorProduct.inductionOn with
          | add _ _ hu hv => rw [map_add, map_add, map_add, hu, hv]
          | tmul b₃ g =>
            rw [Algebra.TensorProduct.tmul_mul_tmul]
            change ((b₁ * b₂) * b₃) ⊗ₜ[R] ((a₁ * a₂) • g) =
              (b₁ * (b₂ * b₃)) ⊗ₜ[R] (a₁ • (a₂ • g)); rw [mul_assoc, mul_smul]
    smul_zero x := map_zero (s x), smul_add x := map_add (s x)
    add_smul x y z := LinearMap.congr_fun (map_add s x y) z
    zero_smul z := LinearMap.congr_fun (map_zero s) z }

/-- Scoped `IsBaseChangeTensorModule` instance for `BaseChangeTensor.instModule`. -/
scoped instance (priority := low) instIsBaseChangeTensorModule :
    IsBaseChangeTensorModule R B A G where tmul_smul_tmul _ _ _ _ := rfl

/-- Scoped `IsScalarTower B (B ⊗[R] A) (B ⊗[R] G)`. -/
scoped instance (priority := low) instIsScalarTower [Module (B ⊗[R] A) (B ⊗[R] G)]
    [IsBaseChangeTensorModule R B A G] : IsScalarTower B (B ⊗[R] A) (B ⊗[R] G) where
  smul_assoc b x z := by
    induction x using _root_.TensorProduct.inductionOn with
    | add _ _ hu hv => simp [add_smul, smul_add, hu, hv]
    | tmul _ _ => induction z using _root_.TensorProduct.inductionOn with
      | add _ _ hu hv => simp [smul_add, hu, hv]
      | tmul _ _ => simp only [IsBaseChangeTensorModule.smul_tmul,
          _root_.TensorProduct.smul_tmul', smul_eq_mul, mul_assoc]

/-- Scoped `(B ⊗[R] A)`-coalgebra structure on `B ⊗[R] G`. -/
@[instance_reducible]
noncomputable scoped instance (priority := low) instCoalgebraStruct [CoalgebraStruct A G] :
    CoalgebraStruct (B ⊗[R] A) (B ⊗[R] G) :=
  let comulAdd : B ⊗[R] G →+ (B ⊗[R] G) ⊗[B ⊗[R] A] (B ⊗[R] G) :=
    _root_.TensorProduct.liftAddHom
      { toFun := fun b : B ↦
          { toFun := fun g : G ↦ baseChangeTensorComulAddHom R B A G b (comul (R := A) g)
            map_zero' := by simp
            map_add' := fun _ _ ↦ by simp [map_add] }
        map_zero' := AddMonoidHom.ext fun g ↦ by
          change baseChangeTensorComulAddHom R B A G 0 (comul (R := A) g) = 0
          exact _root_.TensorProduct.inductionOn (comul (R := A) g) (fun _ _ ↦ by simp)
            fun _ _ hu hv ↦ by rw [map_add, hu, hv, add_zero]
        map_add' := fun b₁ b₂ ↦ AddMonoidHom.ext fun g ↦ by
          change baseChangeTensorComulAddHom R B A G (b₁ + b₂) (comul (R := A) g) =
            baseChangeTensorComulAddHom R B A G b₁ (comul (R := A) g) +
              baseChangeTensorComulAddHom R B A G b₂ (comul (R := A) g)
          exact _root_.TensorProduct.inductionOn (comul (R := A) g)
            (fun _ _ ↦ by simp [_root_.TensorProduct.add_tmul])
            fun _ _ hu hv ↦ by rw [map_add, map_add, map_add, hu, hv]; abel }
      (fun r b g ↦ by
        change baseChangeTensorComulAddHom R B A G (r • b) (comul (R := A) g) =
          baseChangeTensorComulAddHom R B A G b (comul (R := A) (r • g))
        rw [show comul (R := A) (r • g) = algebraMap R A r • comul (R := A) g by
          rw [← IsScalarTower.algebraMap_smul A r g, map_smul]]
        exact _root_.TensorProduct.inductionOn (comul (R := A) g) (fun _ _ ↦ by
          rw [_root_.TensorProduct.smul_tmul', baseChangeTensorComulAddHom_tmul,
            baseChangeTensorComulAddHom_tmul, IsScalarTower.algebraMap_smul,
            _root_.TensorProduct.smul_tmul])
          fun _ _ hu hv ↦ by rw [smul_add, map_add, map_add, hu, hv])
  let counitAdd : B ⊗[R] G →+ B ⊗[R] A := (_root_.TensorProduct.lift (LinearMap.mk₂ R
    (fun b g ↦ b ⊗ₜ[R] counit (R := A) g) (fun _ _ _ ↦ _root_.TensorProduct.add_tmul _ _ _)
    (fun _ _ _ ↦ _root_.TensorProduct.smul_tmul' _ _ _) (fun _ _ _ ↦ by
      rw [map_add, _root_.TensorProduct.tmul_add])
    (fun r b g ↦ by rw [← IsScalarTower.algebraMap_smul A r g, map_smul,
      IsScalarTower.algebraMap_smul, _root_.TensorProduct.tmul_smul]))).toAddMonoidHom
  { comul :=
      { toFun := comulAdd, map_add' := comulAdd.map_add
        map_smul' := fun x z ↦ by
          induction x using _root_.TensorProduct.inductionOn with
          | add _ _ hu hv =>
            dsimp only [RingHom.id_apply] at hu hv ⊢; rw [add_smul, map_add, hu, hv, add_smul]
          | tmul b₁ a => induction z using _root_.TensorProduct.inductionOn with
            | add _ _ hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
            | tmul b₂ g =>
              change baseChangeTensorComulAddHom R B A G (b₁ * b₂) (comul (R := A) (a • g)) =
                (b₁ ⊗ₜ[R] a) • baseChangeTensorComulAddHom R B A G b₂ (comul (R := A) g)
              rw [map_smul]; induction comul (R := A) g using _root_.TensorProduct.inductionOn with
              | add _ _ hu hv => rw [smul_add, map_add, map_add, smul_add, hu, hv]
              | tmul _ _ => rw [_root_.TensorProduct.smul_tmul', baseChangeTensorComulAddHom_tmul,
                  baseChangeTensorComulAddHom_tmul, ← IsBaseChangeTensorModule.smul_tmul,
                  _root_.TensorProduct.smul_tmul'] }
    counit :=
      { toFun := counitAdd, map_add' := counitAdd.map_add
        map_smul' := fun x z ↦ by
          induction x using _root_.TensorProduct.inductionOn with
          | add _ _ hu hv =>
            dsimp only [RingHom.id_apply] at hu hv ⊢; rw [add_smul, map_add, hu, hv, add_smul]
          | tmul b₁ a => induction z using _root_.TensorProduct.inductionOn with
            | add _ _ hu hv => rw [smul_add, map_add, hu, hv, map_add, smul_add]
            | tmul b₂ g =>
              change (b₁ * b₂) ⊗ₜ[R] counit (R := A) (a • g) =
                (b₁ ⊗ₜ[R] a) * (b₂ ⊗ₜ[R] counit (R := A) g)
              rw [map_smul, smul_eq_mul, Algebra.TensorProduct.tmul_mul_tmul] } }

/-- Scoped `IsBaseChangeTensorCoalgebra` witness for `BaseChangeTensor.instCoalgebraStruct`. -/
scoped instance (priority := low) instIsBaseChangeTensorCoalgebra [CoalgebraStruct A G] :
    IsBaseChangeTensorCoalgebra R B A G where
  tmul_smul_tmul _ _ _ _ := rfl; counit_tmul _ _ := rfl; comul_tmul _ _ := rfl
end BaseChangeTensor

variable {R B A G}

/-- External tensoring with a commutative `R`-algebra `B` sends an `(R, A)`-relative coalgebra
homomorphism `f : H →ₗ[R] G` to a `(B, B ⊗[R] A)`-relative coalgebra homomorphism. -/
theorem IsRelativeCoalgHom.lTensor_baseChange [IsScalarTower R A G]
    {H : Type*} [AddCommMonoid H] [Module R H] [CoalgebraStruct R H]
    [CoalgebraStruct A G] [Module (B ⊗[R] A) (B ⊗[R] G)]
    [IsScalarTower B (B ⊗[R] A) (B ⊗[R] G)] [CoalgebraStruct (B ⊗[R] A) (B ⊗[R] G)]
    [IsBaseChangeTensorCoalgebra R B A G] {f : H →ₗ[R] G} (hf : IsRelativeCoalgHom A f) :
    IsRelativeCoalgHom (B ⊗[R] A) (_root_.TensorProduct.AlgebraTensorModule.lTensor B B f) := by
  rw [isRelativeCoalgHom_iff_apply]; refine ⟨fun z ↦ ?_, fun z ↦ ?_⟩
  · induction z using _root_.TensorProduct.inductionOn with
    | add _ _ hu hv => simp only [map_add, hu, hv]
    | tmul _ h =>
      simp only [_root_.TensorProduct.AlgebraTensorModule.lTensor_tmul,
        IsBaseChangeTensorCoalgebra.counit_tmul, hf.counit_apply h,
        _root_.TensorProduct.counit_tmul, CommSemiring.counit_apply,
        Algebra.TensorProduct.algebraMap_apply]
      rw [Algebra.algebraMap_eq_smul_one, ← _root_.TensorProduct.smul_tmul,
        Algebra.algebraMap_self]; rfl
  · induction z using _root_.TensorProduct.inductionOn with
    | add _ _ hu hv => simp only [map_add, hu, hv]
    | tmul _ h =>
      simp only [_root_.TensorProduct.AlgebraTensorModule.lTensor_tmul,
        IsBaseChangeTensorCoalgebra.comul_tmul, TauCeti.Coalgebra.baseChange_comul_tmul,
        ← hf.comul_apply h]
      exact _root_.TensorProduct.inductionOn (comul (R := R) h) (fun _ _ ↦ by simp)
        fun _ _ hu hv ↦ by simp only [_root_.TensorProduct.tmul_add, map_add, hu, hv]

end CompositionD

end Coalgebra

/-! ### Antipode compatibility for relative coalgebra homomorphisms -/

section RelativeAntipode

variable {R A H G : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]
  [Semiring H] [HopfAlgebra R H] [Semiring G] [HopfAlgebra A G] [Algebra R G]
  [IsScalarTower R A G]

/-- Bundle an `(R, A)`-relative `R`-algebra hom `f : H →ₐ[R] G` as `A ⊗[R] H →ₐc[A] G`. -/
def Coalgebra.IsRelativeCoalgHom.toBialgHom {f : H →ₐ[R] G}
    (hf : Coalgebra.IsRelativeCoalgHom A f.toLinearMap) : A ⊗[R] H →ₐc[A] G where
  __ := hf.toCoalgHom
  map_one' := by
    rw [CoalgHom.toLinearMap_eq_ofClass]; change f.toLinearMap.liftBaseChange A 1 = 1
    simp [Algebra.TensorProduct.one_def]
  map_mul' x y := ((LinearMap.isAlgHom_iff_liftBaseChange A f.toLinearMap).mp
    ⟨map_one f, map_mul f⟩).2 x y

/-- Pointwise evaluation of `Coalgebra.IsRelativeCoalgHom.toBialgHom`. -/
@[simp, grind =] theorem Coalgebra.IsRelativeCoalgHom.toBialgHom_apply {f : H →ₐ[R] G}
    (hf : Coalgebra.IsRelativeCoalgHom A f.toLinearMap) (z : A ⊗[R] H) :
    hf.toBialgHom z = f.toLinearMap.liftBaseChange A z := rfl

/-- An `(R, A)`-relative `R`-algebra hom between Hopf algebras commutes with antipodes. -/
theorem Coalgebra.IsRelativeCoalgHom.comp_antipode {f : H →ₐ[R] G}
    (hf : Coalgebra.IsRelativeCoalgHom A f.toLinearMap) : f.toLinearMap ∘ₗ HopfAlgebra.antipode R =
      (HopfAlgebra.antipode A).restrictScalars R ∘ₗ f.toLinearMap := by
  have hanti := BialgHomClass.coe_comp_antipode hf.toBialgHom
  ext h; simpa [_root_.TensorProduct.antipode_def] using LinearMap.congr_fun hanti (1 ⊗ₜ[R] h)

/-- Pointwise antipode law for an `(R, A)`-relative `R`-algebra hom: `f (S_H h) = S_G (f h)`. -/
theorem Coalgebra.IsRelativeCoalgHom.map_antipode {f : H →ₐ[R] G}
    (hf : Coalgebra.IsRelativeCoalgHom A f.toLinearMap) (h : H) :
    f (HopfAlgebra.antipode R h) = HopfAlgebra.antipode A (f h) :=
  LinearMap.congr_fun hf.comp_antipode h

end RelativeAntipode

/-! ### Non-degenerate witnesses on `Polynomial ℤ` -/

namespace Coalgebra

/-- Positive non-degenerate witness on `ℤ[X]` with scalars extended to `ℤ[Y]` (`Polynomial ℤ`):
`X ↦ Y ⊗ₜ X` defines a genuinely relative `(ℤ, ℤ[Y])`-coalgebra homomorphism and `ℤ`-algebra
homomorphism `ℤ[X] →ₐ[ℤ] ℤ[Y] ⊗[ℤ] ℤ[X]` that commutes with the antipodes. -/
theorem polynomial_int_relativeCoalgHom_witness :
    let _ := Bialgebra.hopfAlgebraOfTakeuchiConilpotent ℤ (Polynomial ℤ)
    let f : Polynomial ℤ →ₐ[ℤ] Polynomial ℤ ⊗[ℤ] Polynomial ℤ :=
      Polynomial.aeval (Polynomial.X ⊗ₜ[ℤ] Polynomial.X)
    Nontrivial (Polynomial ℤ) ∧ Nontrivial (Polynomial ℤ ⊗[ℤ] Polynomial ℤ) ∧
      IsRelativeCoalgHom (Polynomial ℤ) f.toLinearMap ∧
      f (HopfAlgebra.antipode ℤ Polynomial.X) =
        HopfAlgebra.antipode (Polynomial ℤ) (f Polynomial.X) ∧
      f (HopfAlgebra.antipode ℤ Polynomial.X) = -(Polynomial.X ⊗ₜ[ℤ] Polynomial.X) ∧
      f Polynomial.X ≠ (1 : Polynomial ℤ) ⊗ₜ[ℤ] Polynomial.X := by
  extract_lets instH f
  let ψ := AlgHom.liftEquiv ℤ (Polynomial ℤ) (Polynomial ℤ) _ f
  have hcounit : (Bialgebra.counitAlgHom (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] Polynomial ℤ)).comp ψ =
      Bialgebra.counitAlgHom (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] Polynomial ℤ) := by
    apply Algebra.TensorProduct.ext_ring; apply Polynomial.algHom_ext; simp [ψ, f]
  have hcomul : (Algebra.TensorProduct.map ψ ψ).comp
        (Bialgebra.comulAlgHom (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] Polynomial ℤ)) =
      (Bialgebra.comulAlgHom (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] Polynomial ℤ)).comp ψ := by
    apply Algebra.TensorProduct.ext_ring; apply Polynomial.algHom_ext
    simp only [AlgHom.coe_comp, Function.comp_apply, Algebra.TensorProduct.includeRight_apply]
    change (Algebra.TensorProduct.map ψ ψ)
        (Bialgebra.comulAlgHom (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] Polynomial ℤ)
          ((1 : Polynomial ℤ) ⊗ₜ[ℤ] Polynomial.X)) =
      Bialgebra.comulAlgHom (Polynomial ℤ) (Polynomial ℤ ⊗[ℤ] Polynomial ℤ)
        (ψ ((1 : Polynomial ℤ) ⊗ₜ[ℤ] Polynomial.X))
    simp only [ψ, f, AlgHom.liftEquiv_tmul, one_smul, Polynomial.aeval_X, map_one,
      Bialgebra.comulAlgHom_apply, _root_.TensorProduct.comul_tmul, CommSemiring.comul_apply,
      Polynomial.comul_X, _root_.TensorProduct.AlgebraTensorModule.tensorTensorTensorComm_tmul,
      _root_.TensorProduct.tmul_add, map_add, Algebra.TensorProduct.map_tmul]
    let X : Polynomial ℤ := Polynomial.X; let oneP : Polynomial ℤ := 1
    change (X ⊗ₜ[ℤ] X) ⊗ₜ[Polynomial ℤ] (oneP ⊗ₜ[ℤ] oneP) +
        (oneP ⊗ₜ[ℤ] oneP) ⊗ₜ[Polynomial ℤ] (X ⊗ₜ[ℤ] X) =
      (oneP ⊗ₜ[ℤ] X) ⊗ₜ[Polynomial ℤ] (X ⊗ₜ[ℤ] oneP) +
        (oneP ⊗ₜ[ℤ] oneP) ⊗ₜ[Polynomial ℤ] (X ⊗ₜ[ℤ] X)
    have h1 : X ⊗ₜ[ℤ] oneP = X • (oneP ⊗ₜ[ℤ] oneP) := by
      rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_self]; rfl
    have h2 : X • (oneP ⊗ₜ[ℤ] X) = X ⊗ₜ[ℤ] X := by
      rw [Algebra.smul_def, Algebra.TensorProduct.algebraMap_apply,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul, Algebra.algebraMap_self]; rfl
    rw [h1, ← _root_.TensorProduct.smul_tmul, h2]
  have hrel : IsRelativeCoalgHom (Polynomial ℤ) f.toLinearMap := by
    rw [isRelativeCoalgHom_iff, ← AlgHom.liftEquiv_toLinearMap f]
    exact ⟨congrArg AlgHom.toLinearMap hcounit, congrArg AlgHom.toLinearMap hcomul⟩
  have hSX : HopfAlgebra.antipode ℤ (Polynomial.X : Polynomial ℤ) = -Polynomial.X := by
    have hmul := HopfAlgebra.mul_antipode_rTensor_comul_apply (R := ℤ) (Polynomial.X : Polynomial ℤ)
    simp only [Polynomial.comul_X, map_add, LinearMap.rTensor_tmul, LinearMap.mul'_apply,
      HopfAlgebra.antipode_one, mul_one, one_mul, Polynomial.counit_X, map_zero] at hmul
    exact eq_neg_of_add_eq_zero_left hmul
  have hne : f Polynomial.X ≠ (1 : Polynomial ℤ) ⊗ₜ[ℤ] Polynomial.X := by
    intro heq; let ev : Polynomial ℤ ⊗[ℤ] Polynomial ℤ →ₐ[ℤ] Polynomial ℤ :=
      Algebra.TensorProduct.lift (AlgHom.id ℤ _) (Polynomial.aeval (1 : Polynomial ℤ))
        fun _ _ ↦ Commute.all _ _
    have hc := congrArg (fun p : Polynomial ℤ ↦ p.coeff 1) (by simpa [ev, f] using congrArg ev heq)
    simp [Polynomial.coeff_one] at hc
  exact ⟨inferInstance, ⟨⟨1 ⊗ₜ[ℤ] 1, 0, fun h ↦ by
    simpa using congrArg (Bialgebra.counitAlgHom (Polynomial ℤ) _) h⟩⟩,
    hrel, hrel.map_antipode Polynomial.X, by rw [hSX, map_neg]; simp [f], hne⟩

/-- Negative witness on `Polynomial ℤ`: `X ↦ Y ⊗ₜ 1` fails to be `(ℤ, ℤ[Y])`-relative. -/
theorem polynomial_int_not_isRelativeCoalgHom_witness :
    let g : Polynomial ℤ →ₐ[ℤ] Polynomial ℤ ⊗[ℤ] Polynomial ℤ :=
      Polynomial.aeval (Polynomial.X ⊗ₜ[ℤ] (1 : Polynomial ℤ))
    ¬ IsRelativeCoalgHom (Polynomial ℤ) g.toLinearMap := by
  intro g hg; have hc := hg.counit_apply Polynomial.X; simp [g] at hc
end Coalgebra
