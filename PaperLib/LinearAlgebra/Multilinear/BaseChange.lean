module

public import PaperLib.Algebra.Group.SymmetricMultilinear
public import Mathlib.LinearAlgebra.PiTensorProduct.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Lift
public import Mathlib.LinearAlgebra.TensorProduct.Tower

import Mathlib.LinearAlgebra.PiTensorProduct.Generators
import TauCeti.LinearAlgebra.PiTensorProduct.Option

/-!
# Scalar Extension of Finite Indexed Tensor Products and Universal Base Change of Multilinear Maps

Given a commutative semiring `R`, a commutative `R`-algebra `A`, and a finite family of `R`-modules
`M : ι → Type*`, this module develops the canonical scalar-extension isomorphism for finite indexed
tensor products together with both universal lifted base change and tensor-codomain base change for
dependent multilinear maps:

1. **Scalar extension of finite indexed tensor products (`PiTensorProduct.equivBaseChange`)**:
   Without flatness or freeness hypotheses, the indexed `A`-tensor product `⨂[A] i, A ⊗[R] M i` is
   canonically `A`-linearly isomorphic to `A ⊗[R] (⨂[R] i, M i)`, mapping
   `⨂ₜ[A] i, (a i ⊗ₜ[R] m i)` to `(∏ i, a i) ⊗ₜ[R] (⨂ₜ[R] i, m i)` with inverse sending
   `a ⊗ₜ[R] (⨂ₜ[R] i, m i)` to `a • ⨂ₜ[A] i, (1 ⊗ₜ[R] m i)`. We establish pure-tensor
   extensionality (`PiTensorProduct.ext_tprod_baseChange`, `PiTensorProduct.ext_tprod_one_tmul`),
   uniqueness (`PiTensorProduct.equivBaseChange_unique`), factorwise naturality
   (`PiTensorProduct.equivBaseChange_map`), and index-bijection naturality
   (`PiTensorProduct.equivBaseChange_reindex`).
2. **`A`-linear universal property (`PiTensorProduct.liftOfAlgebra`) and universal lifted base
   change (`MultilinearMap.liftBaseChangeEquiv`, `MultilinearMap.liftBaseChange`)**:
   For an `A`-module codomain `N` equipped with a compatible `R`-module structure, we upgrade
   `PiTensorProduct.lift` to an `A`-linear equivalence `PiTensorProduct.liftOfAlgebra` and compose
   it with `LinearMap.liftBaseChangeEquiv` and `PiTensorProduct.equivBaseChange` to obtain the
   universal `A`-linear equivalence `MultilinearMap.liftBaseChangeEquiv` between
   `(Π i, M i) →ₘₗ[R] N` and `(Π i, A ⊗[R] M i) →ₘₗ[A] N`, characterized by unit pure-tensor
   evaluation (`MultilinearMap.ext_one_tmul`, `MultilinearMap.eq_liftBaseChange_iff`).
3. **Tensor-codomain scalar extension (`MultilinearMap.baseChange`,
   `MultilinearMap.baseChangeLinearMap`)**:
   For an arbitrary `R`-module `P`, pushing `f : (Π i, M i) →ₘₗ[R] P` forward along
   `TensorProduct.mk R A P 1` and lifting gives `f.baseChange A : (Π i, A ⊗[R] M i) →ₘₗ[A] A ⊗[R] P`
   and its `R`-linear bundling `MultilinearMap.baseChangeLinearMap`, together with domain/codomain
   functoriality, reindexing, factorization of `MultilinearMap.liftBaseChange`, and base-ring
   identity comparison along `TensorProduct.lid`.
4. **Currying compatibility, symmetry preservation, and non-vacuity witnesses**:
   Both `MultilinearMap.liftBaseChange` and `MultilinearMap.baseChange` commute with
   `MultilinearMap.curryLeft` on pure tensors (`MultilinearMap.curryLeft_liftBaseChange_tmul`,
   `MultilinearMap.curryLeft_baseChange_tmul`) and preserve `MultilinearMap.IsSymmetric` on constant
   families (`MultilinearMap.IsSymmetric.liftBaseChange`, `MultilinearMap.IsSymmetric.baseChange`).
   Non-vacuity is witnessed over `Polynomial ℤ` on `ℤ × ℤ`
   (`MultilinearMap.exists_liftBaseChange_ne_zero`, `MultilinearMap.exists_baseChange_ne_zero`).

## Main declarations

* `MultilinearMap.instIsScalarTower`: pointwise scalar tower instance on `(Π i, M i) →ₘₗ[R] N`.
* `PiTensorProduct.equivBaseChange`, `PiTensorProduct.equivBaseChange_tprod_tmul`,
  `PiTensorProduct.equivBaseChange_tprod_one_tmul`,
  `PiTensorProduct.equivBaseChange_symm_tmul_tprod`,
  `PiTensorProduct.ext_tprod_baseChange`, `PiTensorProduct.ext_tprod_one_tmul`,
  `PiTensorProduct.equivBaseChange_unique`, `PiTensorProduct.equivBaseChange_map`,
  `PiTensorProduct.equivBaseChange_reindex`: scalar-extension `A`-linear isomorphism of finite
  indexed tensor products, pure-tensor evaluation and extensionality, uniqueness, and naturality.
* `PiTensorProduct.liftOfAlgebra`, `PiTensorProduct.liftOfAlgebra_def`,
  `PiTensorProduct.liftOfAlgebra_apply`, `PiTensorProduct.liftOfAlgebra_symm_apply`,
  `PiTensorProduct.liftOfAlgebra_apply_tprod`: `A`-linear universal property of `PiTensorProduct`
  for codomains with a commuting `A`-module structure.
* `MultilinearMap.liftBaseChangeEquiv`, `MultilinearMap.liftBaseChange`,
  `MultilinearMap.liftBaseChange_tmul`, `MultilinearMap.liftBaseChange_one_tmul`,
  `MultilinearMap.ext_one_tmul`, `MultilinearMap.eq_liftBaseChange_iff`,
  `MultilinearMap.liftBaseChange_unique`, `MultilinearMap.liftBaseChange_compLinearMap`,
  `MultilinearMap.compMultilinearMap_liftBaseChange`, `MultilinearMap.domDomCongr_liftBaseChange`,
  `MultilinearMap.liftBaseChange_self`: universal lifted base-change equivalence, evaluation,
  extensionality, and functoriality.
* `MultilinearMap.baseChange`, `MultilinearMap.baseChangeLinearMap`,
  `MultilinearMap.baseChange_tmul`, `MultilinearMap.baseChange_one_tmul`,
  `MultilinearMap.eq_baseChange_iff`, `MultilinearMap.baseChange_unique`,
  `MultilinearMap.baseChange_compLinearMap`, `MultilinearMap.baseChange_compMultilinearMap`,
  `MultilinearMap.domDomCongr_baseChange`, `MultilinearMap.liftBaseChange_compMultilinearMap`,
  `MultilinearMap.lid_compMultilinearMap_baseChange_self`: tensor-codomain scalar extension,
  linearity, functoriality, factorization, and base-ring identity comparison.
* `MultilinearMap.curryLeft_liftBaseChange_tmul`,
  `MultilinearMap.curryLeft_liftBaseChange_one_tmul`, `MultilinearMap.curryLeft_baseChange_tmul`,
  `MultilinearMap.curryLeft_baseChange_one_tmul`, `MultilinearMap.IsSymmetric.liftBaseChange`,
  `MultilinearMap.IsSymmetric.baseChange`, `MultilinearMap.exists_liftBaseChange_ne_zero`,
  `MultilinearMap.exists_baseChange_ne_zero`: currying compatibility, symmetry preservation, and
  nontrivial witnesses over `Polynomial ℤ`.
-/

public section

open scoped TensorProduct

namespace MultilinearMap

/-- Pointwise scalar actions on dependent multilinear maps form a scalar tower whenever they do on
the codomain. -/
instance instIsScalarTower {R ι N S T : Type*} {M : ι → Type*} [Semiring R]
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [AddCommMonoid N] [Module R N]
    [Monoid S] [Monoid T] [SMul S T] [DistribMulAction S N] [DistribMulAction T N]
    [SMulCommClass R S N] [SMulCommClass R T N] [IsScalarTower S T N] :
    IsScalarTower S T ((Π i, M i) →ₘₗ[R] N) :=
  FunLike.isScalarTower

end MultilinearMap

namespace PiTensorProduct

section EquivBaseChange

private theorem exists_equivBaseChange (R A : Type*) [CommSemiring R] [CommSemiring A]
    [Algebra R A] (ι : Type*) [Finite ι] :
    ∀ (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)],
      ∃ e : (⨂[A] i, A ⊗[R] M i) ≃ₗ[A] A ⊗[R] (⨂[R] i, M i),
        ∀ m : ∀ i, M i,
          e.symm (1 ⊗ₜ[R] tprod R m) = tprod A fun i ↦ 1 ⊗ₜ[R] m i := by
  induction ι using Finite.induction_empty_option with
  | of_equiv σ ih =>
    intro M _ _
    obtain ⟨f, hf⟩ := ih (fun i ↦ M (σ i))
    refine ⟨(reindex A (fun i ↦ A ⊗[R] M i) σ.symm).trans
      (f.trans ((reindex R M σ.symm).symm.baseChange R A _ _)), fun m ↦ ?_⟩
    simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.baseChange_symm_tmul,
      LinearEquiv.symm_symm, reindex_tprod, Equiv.symm_symm, hf]
    exact reindex_symm_symm_tprod σ (fun i ↦ (1 : A) ⊗ₜ[R] m i)
  | h_empty =>
    intro M _ _
    refine ⟨(isEmptyEquiv PEmpty).trans
      ((TensorProduct.AlgebraTensorModule.rid R A A).symm.trans
        ((isEmptyEquiv PEmpty).symm.baseChange R A _ _)), fun m ↦ ?_⟩
    simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.baseChange_symm_tmul,
      LinearEquiv.symm_symm, isEmptyEquiv_apply_tprod,
      TensorProduct.AlgebraTensorModule.rid_tmul, one_smul, isEmptyEquiv_symm_apply]
    exact congrArg (tprod A) (Subsingleton.elim _ _)
  | @h_option α _ ih =>
    intro M _ _
    obtain ⟨f, hf⟩ := ih (fun i ↦ M (some i))
    refine ⟨(optionEquiv fun o ↦ A ⊗[R] M o).trans
      ((TensorProduct.congr f (LinearEquiv.refl A _)).trans
        ((TensorProduct.AlgebraTensorModule.distribBaseChange R A
          (⨂[R] i : α, M (some i)) (M none)).symm.trans
            ((optionEquiv M).symm.baseChange R A _ _))), fun m ↦ ?_⟩
    simp only [LinearEquiv.trans_symm, LinearEquiv.trans_apply, LinearEquiv.baseChange_symm_tmul,
      LinearEquiv.symm_symm, optionEquiv_tprod,
      TensorProduct.AlgebraTensorModule.distribBaseChange_tmul, TensorProduct.congr_symm,
      TensorProduct.congr_tmul, hf, LinearEquiv.refl_symm, LinearEquiv.refl_apply,
      optionEquiv_symm_tmul]
    exact congrArg (tprod A) (funext fun o ↦ by cases o <;> rfl)

/-- Canonical `A`-linear scalar-extension isomorphism identifying the finite indexed `A`-tensor
product `⨂[A] i, A ⊗[R] M i` with `A ⊗[R] (⨂[R] i, M i)` without flatness or freeness
assumptions. -/
noncomputable def equivBaseChange (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
    {ι : Type*} [Finite ι] (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] :
    (⨂[A] i, A ⊗[R] M i) ≃ₗ[A] A ⊗[R] (⨂[R] i, M i) :=
  (exists_equivBaseChange R A ι M).choose

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Two `A`-linear maps out of `⨂[A] i, A ⊗[R] M i` over a finite index type `ι` are equal whenever
they agree on all pure tensors of pure tensors `⨂ₜ[A] i, (a i ⊗ₜ[R] m i)`. -/
theorem ext_tprod_baseChange {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {P : Type*} [AddCommMonoid P] [Module A P]
    {φ φ' : (⨂[A] i, A ⊗[R] M i) →ₗ[A] P}
    (h : ∀ (a : ι → A) (m : ∀ i, M i),
      φ (tprod A fun i ↦ a i ⊗ₜ[R] m i) = φ' (tprod A fun i ↦ a i ⊗ₜ[R] m i)) :
    φ = φ' := by
  refine ext_of_span_eq_top (g := fun i (p : A × M i) ↦ p.1 ⊗ₜ[R] p.2) (fun i ↦ ?_)
    (fun p ↦ h (fun i ↦ (p i).1) (fun i ↦ (p i).2))
  have hset : Set.range (fun p : A × M i ↦ p.1 ⊗ₜ[R] p.2) =
      {t : A ⊗[R] M i | ∃ a m, a ⊗ₜ[R] m = t} := by
    ext t
    simp [Prod.exists]
  rw [hset]
  exact Submodule.span_eq_top_of_span_eq_top R A _ (TensorProduct.span_tmul_eq_top R A (M i))

/-- Two `A`-linear maps out of `⨂[A] i, A ⊗[R] M i` over a finite index type `ι` are equal whenever
they agree on all unit pure tensors `⨂ₜ[A] i, (1 ⊗ₜ[R] m i)`. -/
theorem ext_tprod_one_tmul {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {P : Type*} [AddCommMonoid P] [Module A P]
    {φ φ' : (⨂[A] i, A ⊗[R] M i) →ₗ[A] P}
    (h : ∀ m : ∀ i, M i,
      φ (tprod A fun i ↦ 1 ⊗ₜ[R] m i) = φ' (tprod A fun i ↦ 1 ⊗ₜ[R] m i)) :
    φ = φ' := by
  classical
  cases nonempty_fintype ι
  refine ext_tprod_baseChange fun a m ↦ ?_
  have hsmul : (fun i ↦ a i ⊗ₜ[R] m i) = fun i ↦ a i • ((1 : A) ⊗ₜ[R] m i) := by
    ext i
    simp [TensorProduct.smul_tmul']
  rw [hsmul, MultilinearMap.map_smul_univ, map_smul, map_smul, h m]

/-- The inverse of `PiTensorProduct.equivBaseChange` maps `a ⊗ₜ[R] (⨂ₜ[R] i, m i)` to
`a • ⨂ₜ[A] i, (1 ⊗ₜ[R] m i)`. -/
@[simp]
theorem equivBaseChange_symm_tmul_tprod {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (a : A) (m : ∀ i, M i) :
    (equivBaseChange R A M).symm (a ⊗ₜ[R] tprod R m) = a • tprod A fun i ↦ 1 ⊗ₜ[R] m i := by
  have h1 : (equivBaseChange R A M).symm (1 ⊗ₜ[R] tprod R m) = tprod A fun i ↦ 1 ⊗ₜ[R] m i :=
    (exists_equivBaseChange R A ι M).choose_spec m
  have ha : a ⊗ₜ[R] tprod R m = a • ((1 : A) ⊗ₜ[R] tprod R m) := by
    simp [TensorProduct.smul_tmul']
  rw [ha, map_smul, h1]

/-- On unit pure tensors `⨂ₜ[A] i, (1 ⊗ₜ[R] m i)`, `PiTensorProduct.equivBaseChange` evaluates to
`1 ⊗ₜ[R] (⨂ₜ[R] i, m i)`. -/
theorem equivBaseChange_tprod_one_tmul {ι : Type*} [Finite ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (m : ∀ i, M i) :
    equivBaseChange R A M (tprod A fun i ↦ 1 ⊗ₜ[R] m i) = 1 ⊗ₜ[R] tprod R m := by
  have h1 := equivBaseChange_symm_tmul_tprod (R := R) (A := A) (M := M) 1 m
  rw [one_smul] at h1
  rw [← h1, LinearEquiv.apply_symm_apply]

/-- On pure tensors `⨂ₜ[A] i, (a i ⊗ₜ[R] m i)` over a `Fintype` index set `ι`,
`PiTensorProduct.equivBaseChange` extracts the scalar product `∏ i, a i` into the `A`-factor. -/
@[simp]
theorem equivBaseChange_tprod_tmul {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] (a : ι → A) (m : ∀ i, M i) :
    equivBaseChange R A M (tprod A fun i ↦ a i ⊗ₜ[R] m i) =
      (∏ i, a i) ⊗ₜ[R] tprod R m := by
  have hsmul : (fun i ↦ a i ⊗ₜ[R] m i) = fun i ↦ a i • ((1 : A) ⊗ₜ[R] m i) := by
    ext i
    simp [TensorProduct.smul_tmul']
  rw [hsmul, MultilinearMap.map_smul_univ, map_smul, equivBaseChange_tprod_one_tmul,
    TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  simp only [RingHom.id_apply]

/-- Uniqueness of `PiTensorProduct.equivBaseChange`: any `A`-linear map sending every pure tensor
`⨂ₜ[A] i, (a i ⊗ₜ[R] m i)` to `(∏ i, a i) ⊗ₜ[R] (⨂ₜ[R] i, m i)` equals
`(equivBaseChange R A M).toLinearMap`. -/
theorem equivBaseChange_unique {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {φ : (⨂[A] i, A ⊗[R] M i) →ₗ[A] A ⊗[R] (⨂[R] i, M i)}
    (h : ∀ (a : ι → A) (m : ∀ i, M i),
      φ (tprod A fun i ↦ a i ⊗ₜ[R] m i) = (∏ i, a i) ⊗ₜ[R] tprod R m) :
    φ = (equivBaseChange R A M).toLinearMap :=
  ext_tprod_baseChange fun a m ↦ (h a m).trans (equivBaseChange_tprod_tmul a m).symm

/-- Factorwise naturality: `PiTensorProduct.equivBaseChange` intertwines `PiTensorProduct.map` of
base-changed `R`-linear maps with the base change of `PiTensorProduct.map`. -/
@[simp]
theorem equivBaseChange_map {ι : Type*} [Finite ι] {M M' : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]
    (φ : ∀ i, M i →ₗ[R] M' i) (z : ⨂[A] i, A ⊗[R] M i) :
    equivBaseChange R A M' (map (fun i ↦ (φ i).baseChange A) z) =
      (map φ).baseChange A (equivBaseChange R A M z) := by
  have H : (equivBaseChange R A M').toLinearMap ∘ₗ map (fun i ↦ (φ i).baseChange A) =
      (map φ).baseChange A ∘ₗ (equivBaseChange R A M).toLinearMap :=
    ext_tprod_one_tmul fun m ↦ by
      simp [equivBaseChange_tprod_one_tmul]
  exact LinearMap.congr_fun H z

/-- Reindexing naturality: `PiTensorProduct.equivBaseChange` commutes with `PiTensorProduct.reindex`
along any index equivalence `σ : ι ≃ ι'`. -/
theorem equivBaseChange_reindex {ι ι' : Type*} [Finite ι] [Finite ι'] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (σ : ι ≃ ι') (z : ⨂[A] i, A ⊗[R] M i) :
    equivBaseChange R A (fun j ↦ M (σ.symm j)) (reindex A (fun i ↦ A ⊗[R] M i) σ z) =
      (reindex R M σ).toLinearMap.baseChange A (equivBaseChange R A M z) := by
  have H : (equivBaseChange R A (fun j ↦ M (σ.symm j))).toLinearMap ∘ₗ
        (reindex A (fun i ↦ A ⊗[R] M i) σ).toLinearMap =
      (reindex R M σ).toLinearMap.baseChange A ∘ₗ (equivBaseChange R A M).toLinearMap :=
    ext_tprod_one_tmul fun m ↦ by
      simp [equivBaseChange_tprod_one_tmul]
  exact LinearMap.congr_fun H z

end EquivBaseChange

section LiftOfAlgebra

/-- Upgrade the universal property `PiTensorProduct.lift` from an `R`-linear equivalence to an
`A`-linear equivalence when the codomain `N` carries an `A`-module structure commuting with `R`. -/
def liftOfAlgebra (R A : Type*) [CommSemiring R] [Semiring A] {ι : Type*}
    (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (N : Type*) [AddCommMonoid N] [Module R N] [Module A N] [SMulCommClass R A N] :
    ((Π i, M i) →ₘₗ[R] N) ≃ₗ[A] ((⨂[R] i, M i) →ₗ[R] N) where
  __ := lift (R := R) (s := M) (E := N)
  map_smul' a f := by
    ext m
    simp

/-- Restricting scalars of `PiTensorProduct.liftOfAlgebra` from `A` to `R` along `[Algebra R A]` and
`[IsScalarTower R A N]` recovers `PiTensorProduct.lift`. -/
theorem liftOfAlgebra_def {R A ι : Type*} [CommSemiring R] [Semiring A] [Algebra R A]
    {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {N : Type*} [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] :
    (liftOfAlgebra R A M N).restrictScalars R = lift := by
  rfl

section LiftOfAlgebraAPI

variable {R A ι : Type*} [CommSemiring R] [Semiring A]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N : Type*} [AddCommMonoid N] [Module R N] [Module A N] [SMulCommClass R A N]

/-- Forward evaluation of `PiTensorProduct.liftOfAlgebra` agrees with `PiTensorProduct.lift`. -/
@[simp, grind =]
theorem liftOfAlgebra_apply (f : (Π i, M i) →ₘₗ[R] N) :
    liftOfAlgebra R A M N f = lift f := by
  rfl

/-- Inverse evaluation of `PiTensorProduct.liftOfAlgebra` agrees with
`PiTensorProduct.lift.symm`. -/
@[simp, grind =]
theorem liftOfAlgebra_symm_apply (F : (⨂[R] i, M i) →ₗ[R] N) :
    (liftOfAlgebra R A M N).symm F = lift.symm F := by
  rfl

/-- Evaluating `PiTensorProduct.liftOfAlgebra R A M N f` on a pure tensor `tprod R m` recovers
`f m`. -/
theorem liftOfAlgebra_apply_tprod (f : (Π i, M i) →ₘₗ[R] N) (m : ∀ i, M i) :
    liftOfAlgebra R A M N f (tprod R m) = f m := by
  simp

end LiftOfAlgebraAPI

end LiftOfAlgebra

end PiTensorProduct

namespace MultilinearMap

section LiftBaseChange

/-- The universal `A`-linear base-change equivalence between `R`-multilinear maps
`(Π i, M i) →ₘₗ[R] N` into an `A`-module `N` and `A`-multilinear maps
`(Π i, A ⊗[R] M i) →ₘₗ[A] N` over a finite index type `ι`, obtained by composing
`PiTensorProduct.liftOfAlgebra`, `LinearMap.liftBaseChangeEquiv`, and
`PiTensorProduct.equivBaseChange`. -/
noncomputable def liftBaseChangeEquiv (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
    {ι : Type*} [Finite ι] (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (N : Type*) [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] :
    ((Π i, M i) →ₘₗ[R] N) ≃ₗ[A] ((Π i, A ⊗[R] M i) →ₘₗ[A] N) :=
  (PiTensorProduct.liftOfAlgebra R A M N).trans <|
    (LinearMap.liftBaseChangeEquiv A).trans <|
      ((PiTensorProduct.equivBaseChange R A M).arrowCongr (LinearEquiv.refl A N)).symm.trans <|
        (PiTensorProduct.lift (R := A) (s := fun i ↦ A ⊗[R] M i) (E := N)).symm

/-- Explicit definition of `MultilinearMap.liftBaseChangeEquiv` as the composite of
`PiTensorProduct.liftOfAlgebra`, `LinearMap.liftBaseChangeEquiv`, `PiTensorProduct.equivBaseChange`,
and `PiTensorProduct.lift.symm`. -/
theorem liftBaseChangeEquiv_def (R A : Type*) [CommSemiring R] [CommSemiring A] [Algebra R A]
    {ι : Type*} [Finite ι] (M : ι → Type*) [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    (N : Type*) [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N] :
    liftBaseChangeEquiv R A M N =
      (PiTensorProduct.liftOfAlgebra R A M N).trans
        ((LinearMap.liftBaseChangeEquiv A).trans
          (((PiTensorProduct.equivBaseChange R A M).arrowCongr (LinearEquiv.refl A N)).symm.trans
            (PiTensorProduct.lift (R := A) (s := fun i ↦ A ⊗[R] M i) (E := N)).symm)) := by
  rfl

/-- Lift a dependent `R`-multilinear map `f : (Π i, M i) →ₘₗ[R] N` with values in an `A`-module `N`
over a finite index type `ι` to an `A`-multilinear map `(Π i, A ⊗[R] M i) →ₘₗ[A] N`. -/
noncomputable def liftBaseChange {R : Type*} [CommSemiring R] (A : Type*) [CommSemiring A]
    [Algebra R A] {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {N : Type*} [AddCommMonoid N] [Module R N] [Module A N]
    [IsScalarTower R A N] (f : (Π i, M i) →ₘₗ[R] N) :
    (Π i, A ⊗[R] M i) →ₘₗ[A] N :=
  liftBaseChangeEquiv R A M N f

section LiftBaseChangeMonoid

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

section FiniteIndex

variable {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N : Type*} [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- Explicit definition of `MultilinearMap.liftBaseChange` via
`MultilinearMap.liftBaseChangeEquiv`. -/
theorem liftBaseChange_def (f : (Π i, M i) →ₘₗ[R] N) :
    f.liftBaseChange A = liftBaseChangeEquiv R A M N f := by
  rfl

/-- Applying `MultilinearMap.liftBaseChangeEquiv` computes `MultilinearMap.liftBaseChange`. -/
@[simp, grind =]
theorem liftBaseChangeEquiv_apply (f : (Π i, M i) →ₘₗ[R] N) :
    liftBaseChangeEquiv R A M N f = f.liftBaseChange A := by
  rfl

/-- On unit pure tensors `i ↦ 1 ⊗ₜ[R] m i`, `f.liftBaseChange A` evaluates to `f m`. -/
@[simp]
theorem liftBaseChange_one_tmul (f : (Π i, M i) →ₘₗ[R] N) (m : ∀ i, M i) :
    f.liftBaseChange A (fun i ↦ 1 ⊗ₜ[R] m i) = f m := by
  simp [liftBaseChange, liftBaseChangeEquiv, PiTensorProduct.equivBaseChange_tprod_one_tmul]

/-- The inverse of `MultilinearMap.liftBaseChangeEquiv` evaluates `F` on tuples of unit pure
tensors `i ↦ 1 ⊗ₜ[R] m i`. -/
@[simp, grind =]
theorem liftBaseChangeEquiv_symm_apply (F : (Π i, A ⊗[R] M i) →ₘₗ[A] N) (m : ∀ i, M i) :
    (liftBaseChangeEquiv R A M N).symm F m = F (fun i ↦ 1 ⊗ₜ[R] m i) := by
  simp [liftBaseChangeEquiv]

/-- Two `A`-multilinear maps out of `Π i, A ⊗[R] M i` over a finite index type `ι` are equal if and
only if they agree on all tuples of unit pure tensors `i ↦ 1 ⊗ₜ[R] m i`. -/
theorem ext_one_tmul {F G : (Π i, A ⊗[R] M i) →ₘₗ[A] N} :
    F = G ↔ ∀ m : ∀ i, M i, F (fun i ↦ 1 ⊗ₜ[R] m i) = G (fun i ↦ 1 ⊗ₜ[R] m i) := by
  refine ⟨fun h m ↦ by rw [h], fun h ↦ ?_⟩
  apply (liftBaseChangeEquiv R A M N).symm.injective
  ext m
  simpa using h m

/-- Uniqueness of `MultilinearMap.liftBaseChange`: any `A`-multilinear map agreeing with `f` on
tuples of unit pure tensors `i ↦ 1 ⊗ₜ[R] m i` equals `f.liftBaseChange A`. -/
theorem liftBaseChange_unique {F : (Π i, A ⊗[R] M i) →ₘₗ[A] N} {f : (Π i, M i) →ₘₗ[R] N}
    (h : ∀ m : ∀ i, M i, F (fun i ↦ 1 ⊗ₜ[R] m i) = f m) :
    F = f.liftBaseChange A :=
  ext_one_tmul.mpr fun m ↦ (h m).trans (liftBaseChange_one_tmul f m).symm

/-- An `A`-multilinear map `F : (Π i, A ⊗[R] M i) →ₘₗ[A] N` equals `f.liftBaseChange A` if and only
if `F (fun i ↦ 1 ⊗ₜ[R] m i) = f m` for all `m : ∀ i, M i`. -/
theorem eq_liftBaseChange_iff {F : (Π i, A ⊗[R] M i) →ₘₗ[A] N} {f : (Π i, M i) →ₘₗ[R] N} :
    F = f.liftBaseChange A ↔ ∀ m : ∀ i, M i, F (fun i ↦ 1 ⊗ₜ[R] m i) = f m :=
  ⟨fun h m ↦ by simp [h], liftBaseChange_unique⟩

/-- Lifting the zero multilinear map along `A` yields `0`. -/
@[simp]
theorem liftBaseChange_zero : (0 : (Π i, M i) →ₘₗ[R] N).liftBaseChange A = 0 :=
  _root_.map_zero (liftBaseChangeEquiv R A M N)

/-- `MultilinearMap.liftBaseChange` commutes with addition of multilinear maps. -/
@[simp]
theorem liftBaseChange_add (f₁ f₂ : (Π i, M i) →ₘₗ[R] N) :
    (f₁ + f₂).liftBaseChange A = f₁.liftBaseChange A + f₂.liftBaseChange A :=
  map_add (liftBaseChangeEquiv R A M N) f₁ f₂

/-- `MultilinearMap.liftBaseChange` commutes with `A`-scalar multiplication. -/
@[simp]
theorem liftBaseChange_smul (a : A) (f : (Π i, M i) →ₘₗ[R] N) :
    (a • f).liftBaseChange A = a • f.liftBaseChange A :=
  map_smul (liftBaseChangeEquiv R A M N) a f

/-- Domain functoriality of `MultilinearMap.liftBaseChange` with respect to factorwise `R`-linear
maps `φ : ∀ i, M' i →ₗ[R] M i`. -/
@[simp]
theorem liftBaseChange_compLinearMap {M' : ι → Type*}
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]
    (f : (Π i, M i) →ₘₗ[R] N) (φ : ∀ i, M' i →ₗ[R] M i) :
    (f.liftBaseChange A).compLinearMap (fun i ↦ (φ i).baseChange A) =
      (f.compLinearMap φ).liftBaseChange A :=
  liftBaseChange_unique fun m ↦ by simp

/-- Codomain functoriality: postcomposing `f.liftBaseChange A` with an `A`-linear map
`h : N →ₗ[A] N'` agrees with lifting `(h.restrictScalars R).compMultilinearMap f`. -/
theorem compMultilinearMap_liftBaseChange {N' : Type*} [AddCommMonoid N'] [Module R N']
    [Module A N'] [IsScalarTower R A N'] (h : N →ₗ[A] N') (f : (Π i, M i) →ₘₗ[R] N) :
    h.compMultilinearMap (f.liftBaseChange A) =
      ((h.restrictScalars R).compMultilinearMap f).liftBaseChange A :=
  liftBaseChange_unique fun m ↦ by simp

/-- Reindexing invariance of `MultilinearMap.liftBaseChange` on constant families along an
equivalence `σ : ι ≃ ι'`. -/
theorem domDomCongr_liftBaseChange {ι' : Type*} [Finite ι'] {V : Type*}
    [AddCommMonoid V] [Module R V] (σ : ι ≃ ι') (f : (ι → V) →ₘₗ[R] N) :
    (f.liftBaseChange A).domDomCongr σ = (f.domDomCongr σ).liftBaseChange A :=
  liftBaseChange_unique fun m ↦ by simp

/-- Over the base semiring `R` itself, `f.liftBaseChange R` agrees with `f` precomposed slotwise
with the left-unit isomorphism `TensorProduct.lid R (M i) : R ⊗[R] M i ≃ₗ[R] M i`. -/
theorem liftBaseChange_self (f : (Π i, M i) →ₘₗ[R] N) :
    f.liftBaseChange R = f.compLinearMap (fun i ↦ (TensorProduct.lid R (M i)).toLinearMap) :=
  (liftBaseChange_unique fun m ↦ by simp).symm

end FiniteIndex

/-- On pure tensors `i ↦ a i ⊗ₜ[R] m i` over a `Fintype` index set `ι`, `f.liftBaseChange A`
evaluates to `(∏ i, a i) • f m`. -/
@[simp]
theorem liftBaseChange_tmul {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {N : Type*} [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : (Π i, M i) →ₘₗ[R] N) (a : ι → A) (m : ∀ i, M i) :
    f.liftBaseChange A (fun i ↦ a i ⊗ₜ[R] m i) = (∏ i, a i) • f m := by
  simp [liftBaseChange, liftBaseChangeEquiv]

end LiftBaseChangeMonoid

section LiftBaseChangeGroup

variable {R A ι : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A] [Finite ι]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {N : Type*} [AddCommGroup N] [Module R N] [Module A N] [IsScalarTower R A N]

/-- `MultilinearMap.liftBaseChange` commutes with negation of multilinear maps. -/
@[simp]
theorem liftBaseChange_neg (f : (Π i, M i) →ₘₗ[R] N) :
    (-f).liftBaseChange A = -f.liftBaseChange A :=
  map_neg (liftBaseChangeEquiv R A M N) f

/-- `MultilinearMap.liftBaseChange` commutes with subtraction of multilinear maps. -/
@[simp]
theorem liftBaseChange_sub (f₁ f₂ : (Π i, M i) →ₘₗ[R] N) :
    (f₁ - f₂).liftBaseChange A = f₁.liftBaseChange A - f₂.liftBaseChange A :=
  map_sub (liftBaseChangeEquiv R A M N) f₁ f₂

end LiftBaseChangeGroup

end LiftBaseChange

section BaseChange

/-- Scalar extension (base change) of a dependent `R`-multilinear map `f : (Π i, M i) →ₘₗ[R] P`
along a commutative `R`-algebra `A` over a finite index type `ι`, producing an `A`-multilinear map
`(Π i, A ⊗[R] M i) →ₘₗ[A] (A ⊗[R] P)`. -/
noncomputable def baseChange {R : Type*} [CommSemiring R] (A : Type*) [CommSemiring A]
    [Algebra R A] {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module R (M i)] {P : Type*} [AddCommMonoid P] [Module R P]
    (f : (Π i, M i) →ₘₗ[R] P) :
    (Π i, A ⊗[R] M i) →ₘₗ[A] (A ⊗[R] P) :=
  ((TensorProduct.mk R A P 1).compMultilinearMap f).liftBaseChange A

section BaseChangeMonoid

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

section FiniteIndex

variable {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {P : Type*} [AddCommMonoid P] [Module R P]

/-- Explicit definition of `MultilinearMap.baseChange` via `MultilinearMap.liftBaseChange` and
`TensorProduct.mk R A P 1`. -/
theorem baseChange_def (f : (Π i, M i) →ₘₗ[R] P) :
    f.baseChange A = ((TensorProduct.mk R A P 1).compMultilinearMap f).liftBaseChange A := by
  rfl

/-- On unit pure tensors `i ↦ 1 ⊗ₜ[R] m i`, `f.baseChange A` evaluates to `1 ⊗ₜ[R] f m`. -/
@[simp]
theorem baseChange_one_tmul (f : (Π i, M i) →ₘₗ[R] P) (m : ∀ i, M i) :
    f.baseChange A (fun i ↦ 1 ⊗ₜ[R] m i) = 1 ⊗ₜ[R] f m := by
  simp [baseChange]

/-- Uniqueness of `MultilinearMap.baseChange`: any `A`-multilinear map sending every tuple of unit
pure tensors `i ↦ 1 ⊗ₜ[R] m i` to `1 ⊗ₜ[R] f m` equals `f.baseChange A`. -/
theorem baseChange_unique {F : (Π i, A ⊗[R] M i) →ₘₗ[A] (A ⊗[R] P)} {f : (Π i, M i) →ₘₗ[R] P}
    (h : ∀ m : ∀ i, M i, F (fun i ↦ 1 ⊗ₜ[R] m i) = 1 ⊗ₜ[R] f m) :
    F = f.baseChange A :=
  liftBaseChange_unique h

/-- An `A`-multilinear map `F : (Π i, A ⊗[R] M i) →ₘₗ[A] (A ⊗[R] P)` equals `f.baseChange A` if and
only if `F (fun i ↦ 1 ⊗ₜ[R] m i) = 1 ⊗ₜ[R] f m` for all `m : ∀ i, M i`. -/
theorem eq_baseChange_iff {F : (Π i, A ⊗[R] M i) →ₘₗ[A] (A ⊗[R] P)} {f : (Π i, M i) →ₘₗ[R] P} :
    F = f.baseChange A ↔ ∀ m : ∀ i, M i, F (fun i ↦ 1 ⊗ₜ[R] m i) = 1 ⊗ₜ[R] f m :=
  ⟨fun h m ↦ by simp [h], baseChange_unique⟩

/-- Extending scalars of the zero multilinear map along `A` yields `0`. -/
@[simp]
theorem baseChange_zero : (0 : (Π i, M i) →ₘₗ[R] P).baseChange A = 0 := by
  simp [baseChange]

/-- `MultilinearMap.baseChange` commutes with addition of multilinear maps. -/
@[simp]
theorem baseChange_add (f₁ f₂ : (Π i, M i) →ₘₗ[R] P) :
    (f₁ + f₂).baseChange A = f₁.baseChange A + f₂.baseChange A := by
  simp [baseChange]

/-- `MultilinearMap.baseChange` commutes with `R`-scalar multiplication. -/
@[simp]
theorem baseChange_smul (r : R) (f : (Π i, M i) →ₘₗ[R] P) :
    (r • f).baseChange A = r • f.baseChange A :=
  ext_one_tmul.mpr fun m ↦ by simp [TensorProduct.tmul_smul]

variable (R A M P) in
/-- `MultilinearMap.baseChange` bundled as an `R`-linear map from `(Π i, M i) →ₘₗ[R] P` to
`(Π i, A ⊗[R] M i) →ₘₗ[A] (A ⊗[R] P)`. -/
noncomputable def baseChangeLinearMap :
    ((Π i, M i) →ₘₗ[R] P) →ₗ[R] ((Π i, A ⊗[R] M i) →ₘₗ[A] (A ⊗[R] P)) where
  toFun := baseChange A
  map_add' := baseChange_add
  map_smul' := baseChange_smul

/-- Explicit structure definition of `MultilinearMap.baseChangeLinearMap`. -/
theorem baseChangeLinearMap_def :
    baseChangeLinearMap R A M P =
      { toFun := baseChange A
        map_add' := baseChange_add
        map_smul' := baseChange_smul } := by
  rfl

/-- Evaluating `MultilinearMap.baseChangeLinearMap` applies `MultilinearMap.baseChange`. -/
@[simp, grind =]
theorem baseChangeLinearMap_apply (f : (Π i, M i) →ₘₗ[R] P) :
    baseChangeLinearMap R A M P f = f.baseChange A := by
  rfl

/-- Domain functoriality: scalar extension of multilinear maps commutes with factorwise scalar
extension of `R`-linear precomposition maps. -/
@[simp]
theorem baseChange_compLinearMap {M' : ι → Type*}
    [∀ i, AddCommMonoid (M' i)] [∀ i, Module R (M' i)]
    (f : (Π i, M i) →ₘₗ[R] P) (φ : ∀ i, M' i →ₗ[R] M i) :
    (f.baseChange A).compLinearMap (fun i ↦ (φ i).baseChange A) =
      (f.compLinearMap φ).baseChange A :=
  baseChange_unique fun m ↦ by simp

/-- Codomain functoriality: scalar extension of multilinear maps commutes with scalar extension of
`R`-linear postcomposition maps. -/
@[simp]
theorem baseChange_compMultilinearMap {P' : Type*} [AddCommMonoid P'] [Module R P']
    (g : P →ₗ[R] P') (f : (Π i, M i) →ₘₗ[R] P) :
    (g.baseChange A).compMultilinearMap (f.baseChange A) =
      (g.compMultilinearMap f).baseChange A :=
  baseChange_unique fun m ↦ by simp

/-- Reindexing invariance of `MultilinearMap.baseChange` on constant families along an equivalence
`σ : ι ≃ ι'`. -/
theorem domDomCongr_baseChange {ι' : Type*} [Finite ι'] {V : Type*}
    [AddCommMonoid V] [Module R V] (σ : ι ≃ ι') (f : (ι → V) →ₘₗ[R] P) :
    (f.baseChange A).domDomCongr σ = (f.domDomCongr σ).baseChange A :=
  baseChange_unique fun m ↦ by simp

/-- Factorization of lifted base change through `MultilinearMap.baseChange`: for any `A`-module `N`
with compatible `R`-action and any `R`-linear map `h : P →ₗ[R] N`,
`(h.compMultilinearMap f).liftBaseChange A` equals
`(h.liftBaseChange A).compMultilinearMap (f.baseChange A)`. -/
theorem liftBaseChange_compMultilinearMap {N : Type*} [AddCommMonoid N] [Module R N]
    [Module A N] [IsScalarTower R A N] (h : P →ₗ[R] N) (f : (Π i, M i) →ₘₗ[R] P) :
    (h.compMultilinearMap f).liftBaseChange A =
      (h.liftBaseChange A).compMultilinearMap (f.baseChange A) :=
  (liftBaseChange_unique fun m ↦ by simp).symm

/-- Base-ring identity comparison: `f.baseChange R` intertwines the left-unit isomorphisms
`TensorProduct.lid R (M i)` and `TensorProduct.lid R P`. -/
theorem lid_compMultilinearMap_baseChange_self (f : (Π i, M i) →ₘₗ[R] P) :
    (TensorProduct.lid R P).toLinearMap.compMultilinearMap (f.baseChange R) =
      f.compLinearMap (fun i ↦ (TensorProduct.lid R (M i)).toLinearMap) :=
  ext_one_tmul.mpr fun m ↦ by simp

end FiniteIndex

/-- On pure tensors `i ↦ a i ⊗ₜ[R] m i` over a `Fintype` index set `ι`, `f.baseChange A` evaluates
to `(∏ i, a i) ⊗ₜ[R] f m`. -/
@[simp]
theorem baseChange_tmul {ι : Type*} [Fintype ι] {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] {P : Type*} [AddCommMonoid P] [Module R P]
    (f : (Π i, M i) →ₘₗ[R] P) (a : ι → A) (m : ∀ i, M i) :
    f.baseChange A (fun i ↦ a i ⊗ₜ[R] m i) = (∏ i, a i) ⊗ₜ[R] f m := by
  simp [baseChange, TensorProduct.smul_tmul']

end BaseChangeMonoid

section BaseChangeRing

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] [Finite ι]
  {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  {P : Type*} [AddCommGroup P] [Module R P]

/-- `MultilinearMap.baseChange` commutes with negation of multilinear maps. -/
@[simp]
theorem baseChange_neg (f : (Π i, M i) →ₘₗ[R] P) :
    (-f).baseChange A = -f.baseChange A :=
  map_neg (baseChangeLinearMap R A M P) f

/-- `MultilinearMap.baseChange` commutes with subtraction of multilinear maps. -/
@[simp]
theorem baseChange_sub (f₁ f₂ : (Π i, M i) →ₘₗ[R] P) :
    (f₁ - f₂).baseChange A = f₁.baseChange A - f₂.baseChange A :=
  map_sub (baseChangeLinearMap R A M P) f₁ f₂

end BaseChangeRing

end BaseChange

section CurryAndSymmetry

variable {R A : Type*} [CommSemiring R] [CommSemiring A] [Algebra R A]

/-- Left currying `(f.liftBaseChange A).curryLeft` at a pure tensor `a₀ ⊗ₜ[R] m₀` scales the lifted
base change `(f.curryLeft m₀).liftBaseChange A` by `a₀`. -/
@[simp]
theorem curryLeft_liftBaseChange_tmul {n : ℕ} {M : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {N : Type*} [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : (Π i, M i) →ₘₗ[R] N) (a₀ : A) (m₀ : M 0) :
    (f.liftBaseChange A).curryLeft (a₀ ⊗ₜ[R] m₀) =
      a₀ • (f.curryLeft m₀).liftBaseChange A := by
  refine ext_one_tmul.mpr fun m ↦ ?_
  have hcons :
      Fin.cons (a₀ ⊗ₜ[R] m₀) (fun i : Fin n ↦ (1 : A) ⊗ₜ[R] m i) =
        fun j : Fin (n + 1) ↦
          Fin.cons (α := fun _ : Fin (n + 1) ↦ A) a₀ (fun _ : Fin n ↦ (1 : A)) j ⊗ₜ[R]
            Fin.cons m₀ m j := by
    ext j
    cases j using Fin.cases <;> rfl
  rw [curryLeft_apply, hcons, liftBaseChange_tmul, Fin.prod_univ_succ]
  simp

/-- Left currying `(f.liftBaseChange A).curryLeft` at a unit pure tensor `1 ⊗ₜ[R] m₀` equals
`(f.curryLeft m₀).liftBaseChange A`. -/
theorem curryLeft_liftBaseChange_one_tmul {n : ℕ} {M : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {N : Type*} [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
    (f : (Π i, M i) →ₘₗ[R] N) (m₀ : M 0) :
    (f.liftBaseChange A).curryLeft (1 ⊗ₜ[R] m₀) = (f.curryLeft m₀).liftBaseChange A := by
  simp

/-- Left currying `(f.baseChange A).curryLeft` at a pure tensor `a₀ ⊗ₜ[R] m₀` scales the scalar
extension `(f.curryLeft m₀).baseChange A` by `a₀`. -/
@[simp]
theorem curryLeft_baseChange_tmul {n : ℕ} {M : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {P : Type*} [AddCommMonoid P] [Module R P]
    (f : (Π i, M i) →ₘₗ[R] P) (a₀ : A) (m₀ : M 0) :
    (f.baseChange A).curryLeft (a₀ ⊗ₜ[R] m₀) = a₀ • (f.curryLeft m₀).baseChange A := by
  refine ext_one_tmul.mpr fun m ↦ ?_
  have hcons :
      Fin.cons (a₀ ⊗ₜ[R] m₀) (fun i : Fin n ↦ (1 : A) ⊗ₜ[R] m i) =
        fun j : Fin (n + 1) ↦
          Fin.cons (α := fun _ : Fin (n + 1) ↦ A) a₀ (fun _ : Fin n ↦ (1 : A)) j ⊗ₜ[R]
            Fin.cons m₀ m j := by
    ext j
    cases j using Fin.cases <;> rfl
  rw [curryLeft_apply, hcons, baseChange_tmul, Fin.prod_univ_succ]
  simp [TensorProduct.smul_tmul']

/-- Left currying `(f.baseChange A).curryLeft` at a unit pure tensor `1 ⊗ₜ[R] m₀` equals
`(f.curryLeft m₀).baseChange A`. -/
theorem curryLeft_baseChange_one_tmul {n : ℕ} {M : Fin (n + 1) → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    {P : Type*} [AddCommMonoid P] [Module R P]
    (f : (Π i, M i) →ₘₗ[R] P) (m₀ : M 0) :
    (f.baseChange A).curryLeft (1 ⊗ₜ[R] m₀) = (f.curryLeft m₀).baseChange A := by
  simp

/-- Universal lifted base change preserves symmetry of multilinear maps on constant families. -/
theorem IsSymmetric.liftBaseChange {ι V N : Type*} [Finite ι] [AddCommMonoid V] [Module R V]
    [AddCommMonoid N] [Module R N] [Module A N] [IsScalarTower R A N]
    {f : (ι → V) →ₘₗ[R] N} (hf : f.IsSymmetric) :
    (f.liftBaseChange A).IsSymmetric := by
  rw [isSymmetric_iff]
  intro σ w
  have hσ : (f.liftBaseChange A).domDomCongr σ = f.liftBaseChange A := by
    rw [domDomCongr_liftBaseChange]
    have hfσ : f.domDomCongr σ = f := ext fun v ↦ isSymmetric_iff.mp hf σ v
    rw [hfσ]
  exact DFunLike.congr_fun hσ w

/-- Tensor-codomain scalar extension preserves symmetry of multilinear maps on constant
families. -/
theorem IsSymmetric.baseChange {ι V P : Type*} [Finite ι] [AddCommMonoid V] [Module R V]
    [AddCommMonoid P] [Module R P] {f : (ι → V) →ₘₗ[R] P} (hf : f.IsSymmetric) :
    (f.baseChange A).IsSymmetric := by
  rw [baseChange_def]
  refine IsSymmetric.liftBaseChange ?_
  rw [isSymmetric_iff]
  intro σ v
  simp [isSymmetric_iff.mp hf σ v]

end CurryAndSymmetry

section Witnesses

/-- Non-vacuity witness: extending the coordinate bilinear multilinear map `(x, y) ↦ x₁ y₂` on
`ℤ × ℤ` into `Polynomial ℤ` via `MultilinearMap.liftBaseChange` yields a nonzero
`Polynomial ℤ`-multilinear map evaluating at `(X ⊗ₜ (1, 0), (X + 1) ⊗ₜ (0, 1))` to `X ^ 2 + X`. -/
theorem exists_liftBaseChange_ne_zero :
    ∃ f : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] Polynomial ℤ,
      f.liftBaseChange (Polynomial ℤ)
        ![Polynomial.X ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)),
          (Polynomial.X + 1) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))] =
        Polynomial.X ^ 2 + Polynomial.X ∧
        f.liftBaseChange (Polynomial ℤ) ≠ 0 := by
  let mAsym : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] ℤ :=
    (MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
      ![LinearMap.fst ℤ ℤ ℤ, LinearMap.snd ℤ ℤ ℤ]
  let f : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] Polynomial ℤ :=
    (Algebra.linearMap ℤ (Polynomial ℤ)).compMultilinearMap mAsym
  let a : Fin 2 → Polynomial ℤ := ![Polynomial.X, Polynomial.X + 1]
  let v : Fin 2 → ℤ × ℤ := ![((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ))]
  have hvec :
      ![Polynomial.X ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)),
        (Polynomial.X + 1) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))] =
        fun i ↦ a i ⊗ₜ[ℤ] v i := by
    ext i
    fin_cases i <;> rfl
  have hprod : (∏ i : Fin 2, a i) = Polynomial.X ^ 2 + Polynomial.X := by
    simp only [a, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hfval : f v = 1 := by
    simp [f, mAsym, v, Fin.prod_univ_two]
  have hval :
      f.liftBaseChange (Polynomial ℤ)
        ![Polynomial.X ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)),
          (Polynomial.X + 1) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))] =
        Polynomial.X ^ 2 + Polynomial.X := by
    rw [hvec, liftBaseChange_tmul, hprod, hfval, smul_eq_mul, mul_one]
  refine ⟨f, hval, fun hzero ↦ ?_⟩
  rw [hzero, zero_apply] at hval
  have heval := congrArg (Polynomial.eval 1) hval
  norm_num at heval

/-- Non-vacuity witness: extending the coordinate bilinear multilinear map `(x, y) ↦ x₁ y₂` on
`ℤ × ℤ` along `Polynomial ℤ` via `MultilinearMap.baseChange` yields a nonzero
`Polynomial ℤ`-multilinear map evaluating at `(X ⊗ₜ (1, 0), (X + 1) ⊗ₜ (0, 1))` to
`(X ^ 2 + X) ⊗ₜ 1`. -/
theorem exists_baseChange_ne_zero :
    ∃ mAsym : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] ℤ,
      mAsym.baseChange (Polynomial ℤ)
        ![Polynomial.X ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)),
          (Polynomial.X + 1) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))] =
        (Polynomial.X ^ 2 + Polynomial.X) ⊗ₜ[ℤ] (1 : ℤ) ∧
        mAsym.baseChange (Polynomial ℤ) ≠ 0 := by
  let mAsym : (Fin 2 → ℤ × ℤ) →ₘₗ[ℤ] ℤ :=
    (MultilinearMap.mkPiAlgebra ℤ (Fin 2) ℤ).compLinearMap
      ![LinearMap.fst ℤ ℤ ℤ, LinearMap.snd ℤ ℤ ℤ]
  let a : Fin 2 → Polynomial ℤ := ![Polynomial.X, Polynomial.X + 1]
  let v : Fin 2 → ℤ × ℤ := ![((1 : ℤ), (0 : ℤ)), ((0 : ℤ), (1 : ℤ))]
  have hvec :
      ![Polynomial.X ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)),
        (Polynomial.X + 1) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))] =
        fun i ↦ a i ⊗ₜ[ℤ] v i := by
    ext i
    fin_cases i <;> rfl
  have hprod : (∏ i : Fin 2, a i) = Polynomial.X ^ 2 + Polynomial.X := by
    simp only [a, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    ring
  have hm : mAsym v = 1 := by
    simp [mAsym, v, Fin.prod_univ_two]
  have hval :
      mAsym.baseChange (Polynomial ℤ)
        ![Polynomial.X ⊗ₜ[ℤ] ((1 : ℤ), (0 : ℤ)),
          (Polynomial.X + 1) ⊗ₜ[ℤ] ((0 : ℤ), (1 : ℤ))] =
        (Polynomial.X ^ 2 + Polynomial.X) ⊗ₜ[ℤ] (1 : ℤ) := by
    rw [hvec, baseChange_tmul, hprod, hm]
  refine ⟨mAsym, hval, fun hzero ↦ ?_⟩
  rw [hzero, zero_apply] at hval
  have hrid :=
    congrArg (TensorProduct.AlgebraTensorModule.rid ℤ (Polynomial ℤ) (Polynomial ℤ)) hval
  rw [_root_.map_zero, TensorProduct.AlgebraTensorModule.rid_tmul, one_smul] at hrid
  have heval := congrArg (Polynomial.eval 1) hrid
  norm_num at heval

end Witnesses

end MultilinearMap

end
