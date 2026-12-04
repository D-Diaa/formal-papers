module

public import Mathlib.LinearAlgebra.TensorProduct.Decomposition
public import TauCeti.Algebra.DirectSum.HomogeneousExtend
public import TauCeti.Algebra.DirectSum.Laurent

import Mathlib.Algebra.MonoidAlgebra.Grading
import TauCeti.Algebra.DirectSum.Internal
import TauCeti.RingTheory.GradedAlgebra.DecomposeTensor

/-!
# Universal Extension, Tensor Components, and Laurent Coactions for Direct Sums

This module packages the universal mapping properties of external direct sums and internal
direct-sum decompositions as linear equivalences over a commuting scalar semiring, computes
pure-tensor homogeneous projections in right-tensored decompositions, and upgrades the
Laurent-polynomial decomposition map of an integer-graded ring or algebra to an injective ring and
algebra homomorphism.

## Main declarations

* `DirectSum.toModuleLinearEquiv`: the `S`-linear universal Hom-equivalence
  `(∀ i, M i →ₗ[R] N) ≃ₗ[S] ((⨁ i, M i) →ₗ[R] N)` extending `DirectSum.toModule`.
* `DirectSum.homogeneousExtendLinearEquiv`: the `S`-linear universal Hom-equivalence
  `(∀ i, 𝒰 i →ₗ[R] M) ≃ₗ[S] (U →ₗ[R] M)` extending `DirectSum.homogeneousExtend`.
* `DirectSum.coe_decomposeTensor_tmul`: homogeneous component formula
  `(decompose (decomposeTensor ℳ N) (m ⊗ₜ[R] n) i : M ⊗[R] N) = (decompose ℳ m i : M) ⊗ₜ[R] n`.
* `DirectSum.coe_decompose_tensorDecomposition_tmul`: specialization of
  `DirectSum.coe_decomposeTensor_tmul` to `DirectSum.tensorDecomposition`.
* `DirectSum.decomposeLaurent_injective`: injectivity of `TauCeti.decomposeLaurent`.
* `DirectSum.decomposeLaurentRingHom`: bundled ring homomorphism `A →+* A[T;T⁻¹]` for an
  integer-graded semiring.
* `DirectSum.decomposeLaurentAlgHom`: bundled `R`-algebra homomorphism `A →ₐ[R] A[T;T⁻¹]` for an
  internally integer-graded `R`-algebra.
-/

public section

open TensorProduct
open scoped DirectSum LaurentPolynomial

namespace DirectSum

section ToModule

variable {R S ι : Type*} [Semiring R] [Semiring S] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [DecidableEq ι]
  {N : Type*} [AddCommMonoid N] [Module R N]

/-- Restricting `DirectSum.toModule R ι N φ` along the `i`-th coordinate inclusion recovers
`φ i`. -/
@[simp]
theorem toModule_comp_lof (φ : ∀ i, M i →ₗ[R] N) (i : ι) :
    (toModule R ι N φ).comp (lof R ι M i) = φ i := by
  ext x
  exact toModule_lof R i x

/-- `DirectSum.toModule` sends the zero family of linear maps to the zero linear map. -/
@[simp]
theorem toModule_zero : toModule R ι N (0 : ∀ i, M i →ₗ[R] N) = 0 := by
  ext i x
  simp

/-- `DirectSum.toModule` is additive in the family of component linear maps. -/
@[simp]
theorem toModule_add (φ ψ : ∀ i, M i →ₗ[R] N) :
    toModule R ι N (φ + ψ) = toModule R ι N φ + toModule R ι N ψ := by
  ext i x
  simp

/-- `DirectSum.toModule` commutes with scalar multiplication by a commuting semiring `S`. -/
@[simp]
theorem toModule_smul [Module S N] [SMulCommClass R S N] (s : S) (φ : ∀ i, M i →ₗ[R] N) :
    toModule R ι N (s • φ) = s • toModule R ι N φ := by
  ext i x
  simp

/-- Applying `DirectSum.toModule` to the canonical inclusions `lof R ι M` recovers the identity
linear map on `⨁ i, M i`. -/
@[simp]
theorem toModule_lof_self : toModule R ι (⨁ i, M i) (lof R ι M) = LinearMap.id := by
  ext i x
  simp

/-- Postcomposing `DirectSum.toModule` with an `R`-linear map pushes into each summand. -/
theorem comp_toModule {P : Type*} [AddCommMonoid P] [Module R P]
    (h : N →ₗ[R] P) (φ : ∀ i, M i →ₗ[R] N) :
    h.comp (toModule R ι N φ) = toModule R ι P (fun i ↦ h.comp (φ i)) := by
  ext i x
  simp

variable (R S ι N) in
/-- The `S`-linear universal Hom-equivalence identifying families of `R`-linear maps out of `M i`
with `R`-linear maps out of the external direct sum `⨁ i, M i`. -/
def toModuleLinearEquiv [Module S N] [SMulCommClass R S N] :
    (∀ i, M i →ₗ[R] N) ≃ₗ[S] ((⨁ i, M i) →ₗ[R] N) where
  toFun := toModule R ι N
  invFun ψ i := ψ.comp (lof R ι M i)
  map_add' := toModule_add
  map_smul' := toModule_smul
  left_inv φ := funext (toModule_comp_lof φ)
  right_inv ψ := by
    ext i x
    simp

/-- Definitional specification of `DirectSum.toModuleLinearEquiv`. -/
theorem toModuleLinearEquiv_def [Module S N] [SMulCommClass R S N]
    (φ : ∀ i, M i →ₗ[R] N) :
    toModuleLinearEquiv R S ι N φ = toModule R ι N φ := by
  rfl

/-- Pointwise evaluation of `DirectSum.toModuleLinearEquiv` equals `DirectSum.toModule`. -/
@[simp, grind =]
theorem toModuleLinearEquiv_apply [Module S N] [SMulCommClass R S N]
    (φ : ∀ i, M i →ₗ[R] N) (x : ⨁ i, M i) :
    toModuleLinearEquiv R S ι N φ x = toModule R ι N φ x := by
  rfl

/-- Evaluating `(DirectSum.toModuleLinearEquiv R S ι N).symm ψ` at index `i` precomposes `ψ` with
`DirectSum.lof R ι M i`. -/
@[simp, grind =]
theorem toModuleLinearEquiv_symm_apply [Module S N] [SMulCommClass R S N]
    (ψ : (⨁ i, M i) →ₗ[R] N) (i : ι) :
    (toModuleLinearEquiv R S ι N).symm ψ i = ψ.comp (lof R ι M i) := by
  rfl

end ToModule

section HomogeneousExtend

variable {R S U M N ι : Type*} [Semiring R] [Semiring S]
  [AddCommMonoid U] [Module R U] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] (𝒰 : ι → Submodule R U) [Decomposition 𝒰]

/-- Restricting `DirectSum.homogeneousExtend 𝒰 f` to the `i`-th piece recovers `f i`. -/
@[simp]
theorem homogeneousExtend_comp_subtype (f : ∀ i, 𝒰 i →ₗ[R] M) (i : ι) :
    (homogeneousExtend 𝒰 f).comp (𝒰 i).subtype = f i := by
  ext x
  exact homogeneousExtend_coe 𝒰 f x

/-- `DirectSum.homogeneousExtend` sends the zero family of linear maps to the zero linear map. -/
@[simp]
theorem homogeneousExtend_zero :
    homogeneousExtend 𝒰 (0 : ∀ i, 𝒰 i →ₗ[R] M) = 0 :=
  (homogeneousExtend_unique 𝒰 0 0 fun i ↦ by
    ext x
    simp).symm

/-- `DirectSum.homogeneousExtend` is additive in the family of piece linear maps. -/
@[simp]
theorem homogeneousExtend_add (f g : ∀ i, 𝒰 i →ₗ[R] M) :
    homogeneousExtend 𝒰 (f + g) = homogeneousExtend 𝒰 f + homogeneousExtend 𝒰 g :=
  (homogeneousExtend_unique 𝒰 (f + g) (homogeneousExtend 𝒰 f + homogeneousExtend 𝒰 g) fun i ↦ by
    ext x
    simp).symm

/-- `DirectSum.homogeneousExtend` commutes with scalar multiplication by a commuting semiring
`S`. -/
@[simp]
theorem homogeneousExtend_smul [Module S M] [SMulCommClass R S M]
    (s : S) (f : ∀ i, 𝒰 i →ₗ[R] M) :
    homogeneousExtend 𝒰 (s • f) = s • homogeneousExtend 𝒰 f :=
  (homogeneousExtend_unique 𝒰 (s • f) (s • homogeneousExtend 𝒰 f) fun i ↦ by
    ext x
    simp).symm

/-- Extending the canonical submodule inclusions recovers the identity linear map on `U`. -/
@[simp]
theorem homogeneousExtend_subtype :
    homogeneousExtend 𝒰 (fun i ↦ (𝒰 i).subtype) = LinearMap.id :=
  (homogeneousExtend_unique 𝒰 (fun i ↦ (𝒰 i).subtype) LinearMap.id fun i ↦ by
    ext x
    simp).symm

/-- Postcomposing `DirectSum.homogeneousExtend 𝒰 f` with an `R`-linear map commutes with
componentwise postcomposition. -/
theorem comp_homogeneousExtend [AddCommMonoid N] [Module R N]
    (h : M →ₗ[R] N) (f : ∀ i, 𝒰 i →ₗ[R] M) :
    h.comp (homogeneousExtend 𝒰 f) = homogeneousExtend 𝒰 (fun i ↦ h.comp (f i)) :=
  homogeneousExtend_unique 𝒰 (fun i ↦ h.comp (f i)) (h.comp (homogeneousExtend 𝒰 f)) fun i ↦ by
    rw [LinearMap.comp_assoc, homogeneousExtend_comp_subtype]

variable (S) in
/-- The `S`-linear universal Hom-equivalence identifying families of `R`-linear maps on the
homogeneous pieces `𝒰 i` of an internal direct-sum decomposition with `R`-linear maps out of `U`. -/
noncomputable def homogeneousExtendLinearEquiv
    [Module S M] [SMulCommClass R S M] :
    (∀ i, 𝒰 i →ₗ[R] M) ≃ₗ[S] (U →ₗ[R] M) where
  toFun := homogeneousExtend 𝒰
  invFun g i := g.comp (𝒰 i).subtype
  map_add' := homogeneousExtend_add 𝒰
  map_smul' := homogeneousExtend_smul 𝒰
  left_inv f := funext (homogeneousExtend_comp_subtype 𝒰 f)
  right_inv g := (homogeneousExtend_unique 𝒰 (fun i ↦ g.comp (𝒰 i).subtype) g fun _ ↦ rfl).symm

variable (S) in
/-- Definitional specification of `DirectSum.homogeneousExtendLinearEquiv`. -/
theorem homogeneousExtendLinearEquiv_def
    [Module S M] [SMulCommClass R S M] (f : ∀ i, 𝒰 i →ₗ[R] M) :
    homogeneousExtendLinearEquiv S 𝒰 f = homogeneousExtend 𝒰 f := by
  rfl

variable (S) in
/-- Pointwise evaluation of `DirectSum.homogeneousExtendLinearEquiv` equals
`DirectSum.homogeneousExtend`. -/
@[simp, grind =]
theorem homogeneousExtendLinearEquiv_apply
    [Module S M] [SMulCommClass R S M] (f : ∀ i, 𝒰 i →ₗ[R] M) (u : U) :
    homogeneousExtendLinearEquiv S 𝒰 f u = homogeneousExtend 𝒰 f u := by
  rfl

variable (S) in
/-- Evaluating `(DirectSum.homogeneousExtendLinearEquiv S 𝒰).symm g` at index `i` restricts `g`
to `(𝒰 i).subtype`. -/
@[simp, grind =]
theorem homogeneousExtendLinearEquiv_symm_apply
    [Module S M] [SMulCommClass R S M] (g : U →ₗ[R] M) (i : ι) :
    (homogeneousExtendLinearEquiv S 𝒰).symm g i = g.comp (𝒰 i).subtype := by
  rfl

end HomogeneousExtend

section TensorDecomposition

variable {R M ι : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
  [DecidableEq ι] (ℳ : ι → Submodule R M) [Decomposition ℳ]

/-- For any internal direct-sum decomposition structure on `DirectSum.decomposeTensor ℳ N`,
homogeneous projection commutes with tensoring on the right by an element of `N`. -/
@[simp]
theorem coe_decomposeTensor_tmul (N : Type*) [AddCommMonoid N] [Module R N]
    [Decomposition (decomposeTensor ℳ N)] (m : M) (n : N) (i : ι) :
    (decompose (decomposeTensor ℳ N) (m ⊗ₜ[R] n) i : M ⊗[R] N) =
      (decompose ℳ m i : M) ⊗ₜ[R] n :=
  (map_decompose_shift ℳ (decomposeTensor ℳ N)
    ((TensorProduct.mk R M N).flip n).toAddMonoidHom id Function.injective_id
    (fun _ _ hm ↦ TauCeti.DirectSum.tmul_mem_decomposeTensor hm n) i m).symm

/-- Homogeneous projection under `DirectSum.tensorDecomposition ℳ N` commutes with tensoring on the
right by an element of an `R`-module `N` whose underlying additive structure is a group. -/
theorem coe_decompose_tensorDecomposition_tmul (N : Type*) [AddCommGroup N] [Module R N]
    (m : M) (n : N) (i : ι) :
    ((@decompose _ _ _ _ _ _ _ (decomposeTensor ℳ N) (tensorDecomposition ℳ N))
      (m ⊗ₜ[R] n) i : M ⊗[R] N) = (decompose ℳ m i : M) ⊗ₜ[R] n := by
  let _ : Decomposition (decomposeTensor ℳ N) := tensorDecomposition ℳ N
  exact coe_decomposeTensor_tmul ℳ N m n i

end TensorDecomposition

section Laurent

variable {R A σ : Type*} [Semiring A] [SetLike σ A] [AddSubmonoidClass σ A]

/-- The Laurent decomposition map `TauCeti.decomposeLaurent` is injective on any integer-decomposed
semiring. -/
theorem decomposeLaurent_injective (ℳ : ℤ → σ) [Decomposition ℳ] :
    Function.Injective (TauCeti.decomposeLaurent ℳ) := by
  intro x y hxy
  apply (decompose ℳ).injective
  ext i
  have hi := congrArg (fun p : A[T;T⁻¹] ↦ p.coeff i) hxy
  simpa only [TauCeti.coeff_decomposeLaurent] using hi

/-- Summing the nonzero coefficients of `TauCeti.decomposeLaurent ℳ x` over its support recovers
`x`. -/
theorem sum_support_coeff_decomposeLaurent (ℳ : ℤ → σ) [Decomposition ℳ] (x : A) :
    ∑ i ∈ (TauCeti.decomposeLaurent ℳ x).coeff.support,
      (TauCeti.decomposeLaurent ℳ x).coeff i = x := by
  classical
  have hsupp : (TauCeti.decomposeLaurent ℳ x).coeff.support = (decompose ℳ x).support := by
    ext i
    simp [Finsupp.mem_support_iff, ZeroMemClass.coe_eq_zero]
  rw [hsupp]
  simpa only [TauCeti.coeff_decomposeLaurent] using sum_support_decompose ℳ x

/-- When `1 ∈ 𝒜 0`, the Laurent decomposition of `1` is `1`. -/
@[simp]
theorem decomposeLaurent_one (𝒜 : ℤ → σ) [SetLike.GradedOne 𝒜] [Decomposition 𝒜] :
    TauCeti.decomposeLaurent 𝒜 1 = 1 := by
  rw [TauCeti.decomposeLaurent_of_mem 𝒜 SetLike.GradedOne.one_mem,
    LaurentPolynomial.T_zero, mul_one, map_one]

/-- The Laurent coaction ring homomorphism `A →+* A[T;T⁻¹]` recording each homogeneous component of
an integer-graded semiring at its degree. -/
noncomputable def decomposeLaurentRingHom (𝒜 : ℤ → σ)
    [SetLike.GradedMonoid 𝒜] [Decomposition 𝒜] : A →+* A[T;T⁻¹] where
  toAddMonoidHom := TauCeti.decomposeLaurent 𝒜
  map_one' := decomposeLaurent_one 𝒜
  map_mul' := TauCeti.decomposeLaurent_mul 𝒜 𝒜

/-- Definitional specification of `DirectSum.decomposeLaurentRingHom` via its underlying
`AddMonoidHom`. -/
theorem decomposeLaurentRingHom_def (𝒜 : ℤ → σ)
    [SetLike.GradedMonoid 𝒜] [Decomposition 𝒜] :
    (decomposeLaurentRingHom 𝒜).toAddMonoidHom = TauCeti.decomposeLaurent 𝒜 := by
  rfl

/-- Pointwise evaluation of `DirectSum.decomposeLaurentRingHom` equals
`TauCeti.decomposeLaurent`. -/
@[simp, grind =]
theorem decomposeLaurentRingHom_apply (𝒜 : ℤ → σ)
    [SetLike.GradedMonoid 𝒜] [Decomposition 𝒜] (a : A) :
    decomposeLaurentRingHom 𝒜 a = TauCeti.decomposeLaurent 𝒜 a := by
  rfl

/-- The Laurent coaction ring homomorphism `DirectSum.decomposeLaurentRingHom` is injective. -/
theorem decomposeLaurentRingHom_injective (𝒜 : ℤ → σ)
    [SetLike.GradedMonoid 𝒜] [Decomposition 𝒜] :
    Function.Injective (decomposeLaurentRingHom 𝒜) :=
  decomposeLaurent_injective 𝒜

/-- On an internally integer-graded `R`-algebra, `TauCeti.decomposeLaurent` commutes with
`algebraMap`. -/
@[simp]
theorem decomposeLaurent_algebraMap [CommSemiring R] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (r : R) :
    TauCeti.decomposeLaurent 𝒜 (algebraMap R A r) = algebraMap R A[T;T⁻¹] r := by
  have hmem : algebraMap R A r ∈ 𝒜 0 := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (𝒜 0).smul_mem r SetLike.GradedOne.one_mem
  rw [TauCeti.decomposeLaurent_of_mem 𝒜 hmem, LaurentPolynomial.T_zero, mul_one,
    LaurentPolynomial.algebraMap_apply]

/-- The Laurent coaction `R`-algebra homomorphism `A →ₐ[R] A[T;T⁻¹]` for an internally
integer-graded `R`-algebra `A`. -/
noncomputable def decomposeLaurentAlgHom [CommSemiring R] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] : A →ₐ[R] A[T;T⁻¹] where
  toRingHom := decomposeLaurentRingHom 𝒜
  commutes' := decomposeLaurent_algebraMap 𝒜

/-- Definitional specification of `DirectSum.decomposeLaurentAlgHom` via its underlying
`RingHom`. -/
theorem decomposeLaurentAlgHom_def [CommSemiring R] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] :
    (decomposeLaurentAlgHom 𝒜).toRingHom = decomposeLaurentRingHom 𝒜 := by
  rfl

/-- Pointwise evaluation of `DirectSum.decomposeLaurentAlgHom` equals
`TauCeti.decomposeLaurent`. -/
@[simp, grind =]
theorem decomposeLaurentAlgHom_apply [CommSemiring R] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] (a : A) :
    decomposeLaurentAlgHom 𝒜 a = TauCeti.decomposeLaurent 𝒜 a := by
  rfl

/-- The Laurent coaction `R`-algebra homomorphism `DirectSum.decomposeLaurentAlgHom` is
injective. -/
theorem decomposeLaurentAlgHom_injective [CommSemiring R] [Algebra R A]
    (𝒜 : ℤ → Submodule R A) [GradedAlgebra 𝒜] :
    Function.Injective (decomposeLaurentAlgHom 𝒜) :=
  decomposeLaurent_injective 𝒜

end Laurent

section Witnesses

/-- Non-vacuity witness for `DirectSum.homogeneousExtendLinearEquiv` on the nontrivial `ℤ`-module
`ℤ × ℤ` decomposed into coordinate axes `Bool → Submodule ℤ (ℤ × ℤ)`. -/
theorem exists_nontrivial_homogeneousExtendLinearEquiv :
    ∃ (𝒰 : Bool → Submodule ℤ (ℤ × ℤ)) (h𝒰 : Decomposition 𝒰)
      (f : ∀ b, 𝒰 b →ₗ[ℤ] ℤ),
      (let := h𝒰; homogeneousExtendLinearEquiv ℤ 𝒰 f (1, 0) = 1 ∧
        homogeneousExtendLinearEquiv ℤ 𝒰 f (0, 1) = -1) := by
  let 𝒰 : Bool → Submodule ℤ (ℤ × ℤ)
    | false => LinearMap.range (LinearMap.inl ℤ ℤ ℤ)
    | true => LinearMap.range (LinearMap.inr ℤ ℤ ℤ)
  have hinl : Function.Injective (LinearMap.inl ℤ ℤ ℤ) := fun _ _ h ↦ (Prod.mk.inj h).1
  have hinr : Function.Injective (LinearMap.inr ℤ ℤ ℤ) := fun _ _ h ↦ (Prod.mk.inj h).2
  have hInt : IsInternal 𝒰 := by
    refine TauCeti.DirectSum.isInternal_of_lof
      (N := fun _ : Bool ↦ ℤ)
      (e := fun b ↦ match b with
        | false => LinearEquiv.ofInjective (LinearMap.inl ℤ ℤ ℤ) hinl
        | true => LinearEquiv.ofInjective (LinearMap.inr ℤ ℤ ℤ) hinr)
      (E := (linearEquivFunOnFintype ℤ Bool (fun _ ↦ ℤ)).trans
        { toFun := fun g ↦ (g false, g true)
          invFun := fun p b ↦ match b with | false => p.1 | true => p.2
          map_add' := fun _ _ ↦ rfl
          map_smul' := fun _ _ ↦ rfl
          left_inv := fun g ↦ by ext b; cases b <;> rfl
          right_inv := fun _ ↦ rfl })
      fun b x ↦ ?_
    cases b <;> {
      simp only [LinearEquiv.trans_apply, LinearEquiv.coe_mk, linearEquivFunOnFintype_lof]
      rw [LinearEquiv.ofInjective_apply]
      simp
    }
  let inst : Decomposition 𝒰 := hInt.chooseDecomposition
  let f : ∀ b, 𝒰 b →ₗ[ℤ] ℤ
    | false => (LinearMap.fst ℤ ℤ ℤ).comp (𝒰 false).subtype
    | true => -(LinearMap.snd ℤ ℤ ℤ).comp (𝒰 true).subtype
  refine ⟨𝒰, inst, f, ?_, ?_⟩
  · have hmem : ((1, 0) : ℤ × ℤ) ∈ 𝒰 false := ⟨1, rfl⟩
    rw [homogeneousExtendLinearEquiv_apply, homogeneousExtend_of_mem 𝒰 f (i := false) hmem]
    rfl
  · have hmem : ((0, 1) : ℤ × ℤ) ∈ 𝒰 true := ⟨1, rfl⟩
    rw [homogeneousExtendLinearEquiv_apply, homogeneousExtend_of_mem 𝒰 f (i := true) hmem]
    rfl

/-- Non-vacuity witness for `DirectSum.decomposeLaurentAlgHom` on the nontrivial `ℤ`-graded
algebra `ℤ[T;T⁻¹]` with its monomial grading, exhibiting nontrivial action in nonzero degree. -/
theorem exists_nontrivial_decomposeLaurentAlgHom :
    ∃ (𝒜 : ℤ → Submodule ℤ ℤ[T;T⁻¹]) (h𝒜 : GradedAlgebra 𝒜),
      (let := h𝒜;
        decomposeLaurentAlgHom 𝒜 (LaurentPolynomial.T 1) =
          LaurentPolynomial.C (LaurentPolynomial.T 1) * LaurentPolynomial.T 1 ∧
        decomposeLaurentAlgHom 𝒜 (LaurentPolynomial.T 1) ≠ 1) := by
  let 𝒜 : ℤ → Submodule ℤ ℤ[T;T⁻¹] := AddMonoidAlgebra.grade ℤ
  refine ⟨𝒜, inferInstance, ?_, ?_⟩
  · have hmem : (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) ∈ 𝒜 1 :=
      AddMonoidAlgebra.single_mem_grade 1 1
    rw [decomposeLaurentAlgHom_apply, TauCeti.decomposeLaurent_of_mem 𝒜 hmem]
  · intro h1
    have ht1 : (LaurentPolynomial.T 1 : ℤ[T;T⁻¹]) = 1 :=
      decomposeLaurentAlgHom_injective 𝒜 (h1.trans (map_one _).symm)
    have hc := congrArg (fun p : ℤ[T;T⁻¹] ↦ p.coeff 1) ht1
    rw [LaurentPolynomial.T_apply, ← LaurentPolynomial.T_zero, LaurentPolynomial.T_apply] at hc
    norm_num at hc

end Witnesses

end DirectSum
