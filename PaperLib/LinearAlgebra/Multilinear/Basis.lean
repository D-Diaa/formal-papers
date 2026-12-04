module

public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.Multilinear.Basis
public import Mathlib.LinearAlgebra.PiTensorProduct.Dual

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import TauCeti.LinearAlgebra.Multilinear.Basis

/-!
# Coordinate Bases, Biorthogonality, and Rank Formulas for Multilinear Maps

Given a family of `R`-modules `M : ι → Type*` equipped with bases
`b : ∀ i, Module.Basis (κ i) R (M i)` over a commutative semiring `R`, every multi-index
`p : ∀ i, κ i` determines a basis tuple `Module.Basis.multilinearTuple b p : ∀ i, M i` (`i ↦ b i
(p i)`) and—when `ι` is finite—an elementary coordinate multilinear form
`Module.Basis.multilinearElem b p : (Π i, M i) →ₘₗ[R] R` evaluating `m : ∀ i, M i` to the product
`∏ i, (b i).coord (p i) (m i)` of dual coordinate functionals.

Building on `Module.Basis.ext_multilinear` and `Basis.multilinearMap` from
`Mathlib.LinearAlgebra.Multilinear.Basis`, `Basis.piTensorProduct` and
`PiTensorProduct.dualDistrib` from `Mathlib.LinearAlgebra.PiTensorProduct.Dual`, and the pointwise
coordinate expansion `MultilinearMap.apply_eq_sum_prod_repr_smul` from
`TauCeti.LinearAlgebra.Multilinear.Basis`, this module develops:

1. **Basis tuples, elementary coordinate multilinear forms, and tensor/dual bridges**:
   `Module.Basis.multilinearTuple`, sharp `iff` basis-tuple extensionality
   `Module.Basis.ext_multilinearTuple`, pure-tensor compatibility with `Basis.piTensorProduct`,
   `Module.Basis.multilinearElem`, biorthogonality (`multilinearElem_self`, `multilinearElem_ne`,
   `multilinearElem_apply_multilinearTuple`), compatibility with `Basis.multilinearMap` via
   `smulRight`, and universal-lift identifications with `(Basis.piTensorProduct b).coord p`,
   `(Basis.piTensorProduct b).dualBasis p`, and `PiTensorProduct.dualDistrib`.
2. **`S`-linear coordinate isomorphism and canonical basis of scalar multilinear forms**:
   over finite index types `ι` and finite basis index families `κ i`, pointwise and operator
   expansions along `multilinearElem`, the explicit `S`-linear coordinate equivalence
   `Module.Basis.multilinearMapCoordEquiv : ((Π i, M i) →ₘₗ[R] N) ≃ₗ[S] ((∀ i, κ i) → N)` for any
   `(R, S)`-bimodule `N` (`[SMulCommClass R S N]`) with forward evaluation at `multilinearTuple b`
   and explicit inverse `c ↦ ∑ p, (multilinearElem b p).smulRight (c p)`, codomain functoriality,
   and the canonical `R`-basis `Module.Basis.multilinearMapScalarBasis` of `(Π i, M i) →ₘₗ[R] R`.
3. **Semiring freeness/finiteness instances, guarded `Module.finrank` product formulas, and
   concrete witnesses**: `Module.Free` and `Module.Finite` instances for `(Π i, M i) →ₘₗ[R] N` as
   an `S`-module over arbitrary commutative semirings `R`, basis-indexed and finite-free
   `Module.finrank` product formulas under `[StrongRankCondition R]`, and concrete `[Nontrivial]`
   witnesses over `ℤ` including the heterogeneous rank-`12` witness on `ℤ² × ℤ³ → ℤ²`.

## Main declarations

* `Module.Basis.multilinearTuple`, `Module.Basis.multilinearTuple_def`,
  `Module.Basis.multilinearTuple_apply`, `Module.Basis.multilinearTuple_injective`,
  `Module.Basis.multilinearTuple_inj`, `Module.Basis.ext_multilinearTuple`,
  `Module.Basis.ext_multilinearTuple_of_eq`, `Module.Basis.piTensorProduct_tprod_multilinearTuple`:
  indexed basis tuples, extensionality, and pure-tensor identification with `Basis.piTensorProduct`.
* `Module.Basis.multilinearElem`, `Module.Basis.multilinearElem_def`,
  `Module.Basis.multilinearElem_apply`, `Module.Basis.multilinearElem_apply_repr`,
  `Module.Basis.multilinearElem_self`, `Module.Basis.multilinearElem_ne`,
  `Module.Basis.multilinearElem_apply_multilinearTuple`, `Module.Basis.multilinearElem_ne_zero`,
  `Module.Basis.multilinearElem_smulRight_eq_multilinearMap`, `Module.Basis.lift_multilinearElem`,
  `Module.Basis.lift_multilinearElem_eq_dualBasis`,
  `Module.Basis.lift_multilinearElem_eq_dualDistrib`: elementary coordinate multilinear forms,
  biorthogonality, and bridges to `Basis.multilinearMap`, `Basis.piTensorProduct`, and
  `PiTensorProduct.dualDistrib`.
* `Module.Basis.multilinearMap_apply_eq_sum_multilinearElem`,
  `Module.Basis.eq_sum_multilinearElem_smulRight`, `Module.Basis.multilinearMapCoordEquiv`,
  `Module.Basis.multilinearMapCoordEquiv_def`, `Module.Basis.multilinearMapCoordEquiv_apply`,
  `Module.Basis.multilinearMapCoordEquiv_symm_apply`,
  `Module.Basis.multilinearMapCoordEquiv_symm_single`,
  `Module.Basis.multilinearMapCoordEquiv_compMultilinearMap`,
  `Module.Basis.multilinearMapCoordEquiv_symm_comp`: coordinate expansions and explicit `S`-linear
  coordinate equivalence for vector-valued multilinear maps.
* `Module.Basis.multilinearMapScalarBasis`, `Module.Basis.multilinearMapScalarBasis_def`,
  `Module.Basis.multilinearMapScalarBasis_apply`,
  `Module.Basis.multilinearMapScalarBasis_repr_apply`,
  `Module.Basis.multilinearMapScalarBasis_equivFun`,
  `Module.Basis.lift_multilinearMapScalarBasis`,
  `Module.Basis.map_lift_multilinearMapScalarBasis`: canonical `R`-basis of scalar multilinear
  forms and its universal-lift identification with `(Basis.piTensorProduct b).dualBasis`.
* `Module.Basis.finrank_multilinearMap_scalar`, `Module.Basis.finrank_multilinearMap`,
  `Module.Basis.finrank_multilinearMap_of_basis`, `MultilinearMap.instModuleFree`,
  `MultilinearMap.instModuleFinite`, `MultilinearMap.finrank_eq_prod_mul`,
  `MultilinearMap.finrank_scalar_eq_prod`, `MultilinearMap.finrank_const_eq_pow_mul`,
  `MultilinearMap.finrank_const_scalar_eq_pow`, `MultilinearMap.exists_multilinearElem_ne_zero`,
  `MultilinearMap.finrank_heterogeneous_witness_eq_twelve`: freeness/finiteness instances, guarded
  rank product formulas, and concrete `ℤ`-witnesses.
-/

@[expose] public section

open scoped TensorProduct

namespace Module.Basis

/-! ### 1. Basis Tuples, Elementary Coordinate Multilinear Forms, and Biorthogonality -/

section Tuple

variable {ι R : Type*} [Semiring R] {M κ : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Given a family of bases `b : ∀ i, Module.Basis (κ i) R (M i)` and a multi-index
`p : ∀ i, κ i`, `Module.Basis.multilinearTuple b p : ∀ i, M i` is the tuple `i ↦ b i (p i)`
selecting the `p i`-th basis vector in each coordinate `i`. -/
noncomputable def multilinearTuple (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i) :
    ∀ i, M i :=
  fun i ↦ b i (p i)

/-- Definitional characterization of `Module.Basis.multilinearTuple` as `fun i ↦ b i (p i)`. -/
theorem multilinearTuple_def (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i) :
    multilinearTuple b p = fun i ↦ b i (p i) :=
  rfl

/-- Coordinatewise evaluation of `Module.Basis.multilinearTuple`. -/
@[simp, grind =]
theorem multilinearTuple_apply (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i) (i : ι) :
    multilinearTuple b p i = b i (p i) :=
  rfl

/-- Over a nontrivial semiring `R`, the multi-index assignment `p ↦ multilinearTuple b p` is
injective. -/
theorem multilinearTuple_injective [Nontrivial R] (b : ∀ i, Module.Basis (κ i) R (M i)) :
    Function.Injective (multilinearTuple b) := by
  intro p q h
  ext i
  exact (b i).injective (congrFun h i)

/-- Over a nontrivial semiring `R`, two basis tuples `multilinearTuple b p` and
`multilinearTuple b q` are equal if and only if `p = q`. -/
@[simp]
theorem multilinearTuple_inj [Nontrivial R] (b : ∀ i, Module.Basis (κ i) R (M i))
    {p q : ∀ i, κ i} :
    multilinearTuple b p = multilinearTuple b q ↔ p = q :=
  (multilinearTuple_injective b).eq_iff

end Tuple

section FiniteTuple

variable {ι R : Type*} [CommSemiring R] [Finite ι] {M κ : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Sharp extensionality on basis tuples: over any commutative semiring `R` and finite index type
`ι`, two multilinear maps `f, g : (Π i, M i) →ₘₗ[R] N` are equal if and only if they agree on all
basis tuples `multilinearTuple b p` (`p : ∀ i, κ i`). -/
theorem ext_multilinearTuple {N : Type*} [AddCommMonoid N] [Module R N]
    (b : ∀ i, Module.Basis (κ i) R (M i)) {f g : (Π i, M i) →ₘₗ[R] N} :
    f = g ↔ ∀ p : ∀ i, κ i, f (multilinearTuple b p) = g (multilinearTuple b p) :=
  ⟨fun h p ↦ by rw [h], Module.Basis.ext_multilinear b⟩

/-- Implications-only form of `Module.Basis.ext_multilinearTuple` convenient for `apply`. -/
theorem ext_multilinearTuple_of_eq {N : Type*} [AddCommMonoid N] [Module R N]
    (b : ∀ i, Module.Basis (κ i) R (M i)) {f g : (Π i, M i) →ₘₗ[R] N}
    (h : ∀ p : ∀ i, κ i, f (multilinearTuple b p) = g (multilinearTuple b p)) :
    f = g :=
  Module.Basis.ext_multilinear b h

/-- Applying the universal pure-tensor map `PiTensorProduct.tprod R` to `multilinearTuple b p`
recovers the `p`-th basis vector of `Basis.piTensorProduct b`. -/
theorem piTensorProduct_tprod_multilinearTuple (b : ∀ i, Module.Basis (κ i) R (M i))
    (p : ∀ i, κ i) :
    PiTensorProduct.tprod R (multilinearTuple b p) = _root_.Basis.piTensorProduct b p :=
  (_root_.Basis.piTensorProduct_apply b p).symm

end FiniteTuple

section Elem

variable {ι R : Type*} [CommSemiring R] [Fintype ι] {M κ : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

/-- Given a finite family of bases `b : ∀ i, Module.Basis (κ i) R (M i)` and a multi-index
`p : ∀ i, κ i`, `Module.Basis.multilinearElem b p : (Π i, M i) →ₘₗ[R] R` is the elementary
coordinate multilinear form multiplying the `p i`-th coordinate functionals `(b i).coord (p i)`. -/
noncomputable def multilinearElem (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i) :
    (Π i, M i) →ₘₗ[R] R :=
  (MultilinearMap.mkPiAlgebra R ι R).compLinearMap (fun i ↦ (b i).coord (p i))

/-- Definitional characterization of `Module.Basis.multilinearElem` as precomposition of
`MultilinearMap.mkPiAlgebra R ι R` with `fun i ↦ (b i).coord (p i)`. -/
theorem multilinearElem_def (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i) :
    multilinearElem b p =
      (MultilinearMap.mkPiAlgebra R ι R).compLinearMap (fun i ↦ (b i).coord (p i)) :=
  rfl

/-- Evaluating `Module.Basis.multilinearElem b p` on `m : ∀ i, M i` computes the product
`∏ i, (b i).coord (p i) (m i)` of dual coordinate functionals. -/
@[simp, grind =]
theorem multilinearElem_apply (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i)
    (m : ∀ i, M i) :
    multilinearElem b p m = ∏ i, (b i).coord (p i) (m i) :=
  rfl

/-- Coordinate-representation form of `Module.Basis.multilinearElem_apply`:
`multilinearElem b p m = ∏ i, (b i).repr (m i) (p i)`. -/
theorem multilinearElem_apply_repr (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i)
    (m : ∀ i, M i) :
    multilinearElem b p m = ∏ i, (b i).repr (m i) (p i) :=
  rfl

/-- Diagonal biorthogonality: `multilinearElem b p` evaluates to `1` on its corresponding basis
tuple `multilinearTuple b p`. -/
@[simp high]
theorem multilinearElem_self (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i) :
    multilinearElem b p (multilinearTuple b p) = 1 := by
  classical
  simp

/-- Off-diagonal biorthogonality: for distinct multi-indices `p ≠ q`, `multilinearElem b p`
vanishes on the basis tuple `multilinearTuple b q`. -/
@[simp high]
theorem multilinearElem_ne (b : ∀ i, Module.Basis (κ i) R (M i)) {p q : ∀ i, κ i}
    (hpq : p ≠ q) :
    multilinearElem b p (multilinearTuple b q) = 0 := by
  classical
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hpq
  rw [multilinearElem_apply_repr]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp [Ne.symm hi]

/-- Kronecker-delta biorthogonality of `multilinearElem b p` against `multilinearTuple b q`. -/
theorem multilinearElem_apply_multilinearTuple [∀ i, DecidableEq (κ i)]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (p q : ∀ i, κ i) :
    multilinearElem b p (multilinearTuple b q) = if p = q then 1 else 0 := by
  split_ifs with hpq
  · subst hpq
    exact multilinearElem_self b p
  · exact multilinearElem_ne b hpq

/-- Over a nontrivial commutative semiring `R`, every elementary coordinate multilinear form
`multilinearElem b p` is nonzero. -/
theorem multilinearElem_ne_zero [Nontrivial R] (b : ∀ i, Module.Basis (κ i) R (M i))
    (p : ∀ i, κ i) :
    multilinearElem b p ≠ 0 := by
  intro h
  have h1 : multilinearElem b p (multilinearTuple b p) = 0 := by rw [h, zero_apply]
  rw [multilinearElem_self] at h1
  exact one_ne_zero h1

/-- Compatibility with `Basis.multilinearMap`: scaling `multilinearElem b p` on the right by a
codomain basis vector `b' k` yields the `(p, k)`-th element of `Basis.multilinearMap b b'`. -/
theorem multilinearElem_smulRight_eq_multilinearMap [∀ i, Finite (κ i)]
    {ι' N : Type*} [AddCommMonoid N] [Module R N]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (b' : Module.Basis ι' R N) (p : ∀ i, κ i) (k : ι') :
    (multilinearElem b p).smulRight (b' k) = _root_.Basis.multilinearMap b b' (p, k) := by
  ext m
  rw [MultilinearMap.smulRight_apply, multilinearElem_apply_repr,
    _root_.Basis.multilinearMap_apply_apply]

/-- Under the universal tensor-product lift `PiTensorProduct.lift`, `multilinearElem b p`
corresponds to the `p`-th coordinate functional `(Basis.piTensorProduct b).coord p` on
`⨂[R] i, M i`. -/
@[simp]
theorem lift_multilinearElem (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i) :
    PiTensorProduct.lift (multilinearElem b p) = (_root_.Basis.piTensorProduct b).coord p := by
  ext m
  simp [Module.Basis.coord_apply]

/-- When each basis index type `κ i` is finite, `PiTensorProduct.lift (multilinearElem b p)` equals
the `p`-th dual basis functional `(Basis.piTensorProduct b).dualBasis p`. -/
theorem lift_multilinearElem_eq_dualBasis [∀ i, Finite (κ i)] [DecidableEq (∀ i, κ i)]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i) :
    PiTensorProduct.lift (multilinearElem b p) = (_root_.Basis.piTensorProduct b).dualBasis p := by
  rw [lift_multilinearElem, Module.Basis.coe_dualBasis]

/-- Under `PiTensorProduct.lift`, `multilinearElem b p` coincides with `PiTensorProduct.dualDistrib`
applied to the pure tensor `⨂ₜ[R] i, (b i).coord (p i)` of coordinate functionals. -/
theorem lift_multilinearElem_eq_dualDistrib (b : ∀ i, Module.Basis (κ i) R (M i))
    (p : ∀ i, κ i) :
    PiTensorProduct.lift (multilinearElem b p) =
      PiTensorProduct.dualDistrib (⨂ₜ[R] i, (b i).coord (p i)) := by
  ext m
  simp

end Elem

/-! ### 2. Coordinate Isomorphism and Canonical Basis of Scalar Multilinear Forms -/

section CoordEquiv

variable {ι R : Type*} [CommSemiring R] [Fintype ι] {M κ : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)] [∀ i, Fintype (κ i)]

section SumExpansion

variable [DecidableEq ι] {N : Type*} [AddCommMonoid N] [Module R N]

/-- Pointwise coordinate expansion of a multilinear map `f : (Π i, M i) →ₘₗ[R] N` along finite
bases `b i` in terms of `multilinearElem` and `multilinearTuple`. -/
theorem multilinearMap_apply_eq_sum_multilinearElem (b : ∀ i, Module.Basis (κ i) R (M i))
    (f : (Π i, M i) →ₘₗ[R] N) (m : ∀ i, M i) :
    f m = ∑ p : ∀ i, κ i, multilinearElem b p m • f (multilinearTuple b p) :=
  f.apply_eq_sum_prod_repr_smul b m

/-- Bundled operator decomposition of any multilinear map `f : (Π i, M i) →ₘₗ[R] N` along finite
bases `b i`: `f = ∑ p, (multilinearElem b p).smulRight (f (multilinearTuple b p))`. -/
theorem eq_sum_multilinearElem_smulRight (b : ∀ i, Module.Basis (κ i) R (M i))
    (f : (Π i, M i) →ₘₗ[R] N) :
    f = ∑ p : ∀ i, κ i, (multilinearElem b p).smulRight (f (multilinearTuple b p)) := by
  ext m
  rw [sum_apply, multilinearMap_apply_eq_sum_multilinearElem b f m]
  rfl

end SumExpansion

/-- Given finite bases `b : ∀ i, Module.Basis (κ i) R (M i)` over a finite index type `ι` and an
`(R, S)`-bimodule `N` (`[SMulCommClass R S N]`), `Module.Basis.multilinearMapCoordEquiv S b` is the
explicit `S`-linear isomorphism `((Π i, M i) →ₘₗ[R] N) ≃ₗ[S] ((∀ i, κ i) → N)` evaluating a
multilinear map on the basis tuples `multilinearTuple b p`, with inverse reconstructing a
multilinear map via `c ↦ ∑ p, (multilinearElem b p).smulRight (c p)`. -/
noncomputable def multilinearMapCoordEquiv {N : Type*} [AddCommMonoid N] [Module R N]
    (S : Type*) [Semiring S] [Module S N] [SMulCommClass R S N]
    (b : ∀ i, Module.Basis (κ i) R (M i)) :
    ((Π i, M i) →ₘₗ[R] N) ≃ₗ[S] ((∀ i, κ i) → N) where
  toFun f p := f (multilinearTuple b p)
  invFun := by
    classical
    exact fun c ↦ ∑ p : ∀ i, κ i, (multilinearElem b p).smulRight (c p)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv f := by
    classical
    exact (eq_sum_multilinearElem_smulRight b f).symm
  right_inv c := by
    classical
    ext q
    change (∑ p : ∀ i, κ i, (multilinearElem b p).smulRight (c p)) (multilinearTuple b q) = c q
    rw [sum_apply, Finset.sum_eq_single q]
    · simp
    · intro p _ hpq
      simp [multilinearElem_ne b hpq]
    · intro hq
      exact absurd (Finset.mem_univ q) hq

/-- Underlying forward coordinate map of `Module.Basis.multilinearMapCoordEquiv`. -/
theorem multilinearMapCoordEquiv_def {N : Type*} [AddCommMonoid N] [Module R N]
    (S : Type*) [Semiring S] [Module S N] [SMulCommClass R S N]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (f : (Π i, M i) →ₘₗ[R] N) :
    multilinearMapCoordEquiv S b f = fun p ↦ f (multilinearTuple b p) :=
  rfl

/-- Evaluation of `Module.Basis.multilinearMapCoordEquiv S b f` at a multi-index `p`. -/
@[simp, grind =]
theorem multilinearMapCoordEquiv_apply {N : Type*} [AddCommMonoid N] [Module R N]
    (S : Type*) [Semiring S] [Module S N] [SMulCommClass R S N]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (f : (Π i, M i) →ₘₗ[R] N) (p : ∀ i, κ i) :
    multilinearMapCoordEquiv S b f p = f (multilinearTuple b p) :=
  rfl

/-- Explicit reconstruction formula for `(Module.Basis.multilinearMapCoordEquiv S b).symm`. -/
@[simp]
theorem multilinearMapCoordEquiv_symm_apply [DecidableEq ι]
    {N : Type*} [AddCommMonoid N] [Module R N]
    (S : Type*) [Semiring S] [Module S N] [SMulCommClass R S N]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (c : (∀ i, κ i) → N) :
    (multilinearMapCoordEquiv S b).symm c =
      ∑ p : ∀ i, κ i, (multilinearElem b p).smulRight (c p) := by
  apply (multilinearMapCoordEquiv S b).injective
  rw [LinearEquiv.apply_symm_apply]
  ext q
  rw [multilinearMapCoordEquiv_apply, sum_apply, Finset.sum_eq_single q]
  · simp
  · intro p _ hpq
    simp [multilinearElem_ne b hpq]
  · intro hq
    exact absurd (Finset.mem_univ q) hq

/-- Applying `(Module.Basis.multilinearMapCoordEquiv S b).symm` to `Pi.single p z` yields the
elementary `N`-valued multilinear map `(multilinearElem b p).smulRight z`. -/
@[simp]
theorem multilinearMapCoordEquiv_symm_single [DecidableEq (∀ i, κ i)]
    {N : Type*} [AddCommMonoid N] [Module R N]
    (S : Type*) [Semiring S] [Module S N] [SMulCommClass R S N]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i) (z : N) :
    (multilinearMapCoordEquiv S b).symm (Pi.single p z) = (multilinearElem b p).smulRight z := by
  classical
  rw [multilinearMapCoordEquiv_symm_apply, Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    ext m
    simp [Pi.single_eq_of_ne hqp]
  · intro hp
    exact absurd (Finset.mem_univ p) hp

/-- Naturality of `Module.Basis.multilinearMapCoordEquiv` with respect to postcomposition by an
`R`-linear map `g : N →ₗ[R] N'`. -/
theorem multilinearMapCoordEquiv_compMultilinearMap
    {N N' : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
    (S : Type*) [Semiring S] [Module S N] [Module S N']
    [SMulCommClass R S N] [SMulCommClass R S N']
    (b : ∀ i, Module.Basis (κ i) R (M i)) (g : N →ₗ[R] N') (f : (Π i, M i) →ₘₗ[R] N) :
    multilinearMapCoordEquiv S b (g.compMultilinearMap f) =
      g ∘ multilinearMapCoordEquiv S b f :=
  rfl

/-- Naturality of `(Module.Basis.multilinearMapCoordEquiv S b).symm` with respect to
postcomposition by an `R`-linear map `g : N →ₗ[R] N'`. -/
theorem multilinearMapCoordEquiv_symm_comp
    {N N' : Type*} [AddCommMonoid N] [Module R N] [AddCommMonoid N'] [Module R N']
    (S : Type*) [Semiring S] [Module S N] [Module S N']
    [SMulCommClass R S N] [SMulCommClass R S N']
    (b : ∀ i, Module.Basis (κ i) R (M i)) (g : N →ₗ[R] N') (c : (∀ i, κ i) → N) :
    (multilinearMapCoordEquiv S b).symm (g ∘ c) =
      g.compMultilinearMap ((multilinearMapCoordEquiv S b).symm c) := by
  apply (multilinearMapCoordEquiv S b).injective
  rw [LinearEquiv.apply_symm_apply, multilinearMapCoordEquiv_compMultilinearMap,
    LinearEquiv.apply_symm_apply]

/-- **Canonical basis of scalar multilinear forms**: for finite bases
`b : ∀ i, Module.Basis (κ i) R (M i)` over a finite index type `ι`, the family of elementary
coordinate multilinear forms `p ↦ multilinearElem b p` indexed by `∀ i, κ i` forms an `R`-basis of
`(Π i, M i) →ₘₗ[R] R`. -/
noncomputable def multilinearMapScalarBasis (b : ∀ i, Module.Basis (κ i) R (M i)) :
    Module.Basis (∀ i, κ i) R ((Π i, M i) →ₘₗ[R] R) :=
  Module.Basis.ofEquivFun (multilinearMapCoordEquiv R b)

/-- Definitional characterization of `Module.Basis.multilinearMapScalarBasis` via
`Module.Basis.ofEquivFun` and `Module.Basis.multilinearMapCoordEquiv`. -/
theorem multilinearMapScalarBasis_def (b : ∀ i, Module.Basis (κ i) R (M i)) :
    multilinearMapScalarBasis b = Module.Basis.ofEquivFun (multilinearMapCoordEquiv R b) :=
  rfl

/-- The `p`-th basis element of `Module.Basis.multilinearMapScalarBasis b` is
`Module.Basis.multilinearElem b p`. -/
@[simp]
theorem multilinearMapScalarBasis_apply (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i) :
    multilinearMapScalarBasis b p = multilinearElem b p := by
  classical
  have hcoe := congrFun (Module.Basis.coe_ofEquivFun (multilinearMapCoordEquiv R b)) p
  rw [multilinearMapScalarBasis_def, hcoe, multilinearMapCoordEquiv_symm_single]
  ext m
  simp

/-- The `p`-th coordinate of `f : (Π i, M i) →ₘₗ[R] R` with respect to
`Module.Basis.multilinearMapScalarBasis b` is `f (multilinearTuple b p)`. -/
@[simp]
theorem multilinearMapScalarBasis_repr_apply (b : ∀ i, Module.Basis (κ i) R (M i))
    (f : (Π i, M i) →ₘₗ[R] R) (p : ∀ i, κ i) :
    (multilinearMapScalarBasis b).repr f p = f (multilinearTuple b p) :=
  rfl

/-- The function-space coordinate equivalence `(multilinearMapScalarBasis b).equivFun` recovers
`multilinearMapCoordEquiv R b`. -/
@[simp]
theorem multilinearMapScalarBasis_equivFun (b : ∀ i, Module.Basis (κ i) R (M i)) :
    (multilinearMapScalarBasis b).equivFun = multilinearMapCoordEquiv R b :=
  Module.Basis.equivFun_ofEquivFun (multilinearMapCoordEquiv R b)

/-- Under `PiTensorProduct.lift`, the `p`-th vector of `Module.Basis.multilinearMapScalarBasis b`
maps to `(Basis.piTensorProduct b).coord p`. -/
theorem lift_multilinearMapScalarBasis (b : ∀ i, Module.Basis (κ i) R (M i)) (p : ∀ i, κ i) :
    PiTensorProduct.lift (multilinearMapScalarBasis b p) =
      (_root_.Basis.piTensorProduct b).coord p := by
  rw [multilinearMapScalarBasis_apply, lift_multilinearElem]

/-- Pushing `Module.Basis.multilinearMapScalarBasis b` forward along the universal `R`-linear
isomorphism `PiTensorProduct.lift` yields the dual basis `(Basis.piTensorProduct b).dualBasis` of
`Module.Dual R (⨂[R] i, M i)`. -/
theorem map_lift_multilinearMapScalarBasis [DecidableEq (∀ i, κ i)]
    (b : ∀ i, Module.Basis (κ i) R (M i)) :
    (multilinearMapScalarBasis b).map PiTensorProduct.lift =
      (_root_.Basis.piTensorProduct b).dualBasis := by
  apply DFunLike.coe_injective
  ext p : 1
  simp

/-! ### 3. Basis-Indexed Rank Product Formulas -/

/-- Over a commutative semiring `R` satisfying `StrongRankCondition`, for finite bases
`b : ∀ i, Module.Basis (κ i) R (M i)` over a finite index type `ι`, the module of scalar
multilinear forms `(Π i, M i) →ₘₗ[R] R` has `Module.finrank` equal to `∏ i, Fintype.card (κ i)`. -/
theorem finrank_multilinearMap_scalar [StrongRankCondition R]
    (b : ∀ i, Module.Basis (κ i) R (M i)) :
    Module.finrank R ((Π i, M i) →ₘₗ[R] R) = ∏ i, Fintype.card (κ i) := by
  classical
  rw [Module.finrank_eq_card_basis (multilinearMapScalarBasis b), Fintype.card_pi]

/-- Over a commutative semiring `R` satisfying `StrongRankCondition`, for finite bases
`b : ∀ i, Module.Basis (κ i) R (M i)` over a finite index type `ι` and any finite free `R`-module
`N`, `Module.finrank R ((Π i, M i) →ₘₗ[R] N)` equals
`(∏ i, Fintype.card (κ i)) * Module.finrank R N`. -/
theorem finrank_multilinearMap [StrongRankCondition R]
    (b : ∀ i, Module.Basis (κ i) R (M i)) (N : Type*)
    [AddCommMonoid N] [Module R N] [Module.Free R N] [Module.Finite R N] :
    Module.finrank R ((Π i, M i) →ₘₗ[R] N) =
      (∏ i, Fintype.card (κ i)) * Module.finrank R N := by
  classical
  rw [(multilinearMapCoordEquiv (N := N) R b).finrank_eq, Module.finrank_pi_fintype,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Fintype.card_pi]

/-- Over a commutative semiring `R` satisfying `StrongRankCondition`, for finite bases
`b : ∀ i, Module.Basis (κ i) R (M i)` on the domain factors and a finite basis
`b' : Module.Basis κ' R N` on the codomain, `Module.finrank R ((Π i, M i) →ₘₗ[R] N)` equals
`(∏ i, Fintype.card (κ i)) * Fintype.card κ'`. -/
theorem finrank_multilinearMap_of_basis [StrongRankCondition R]
    (b : ∀ i, Module.Basis (κ i) R (M i)) {κ' N : Type*} [Fintype κ']
    [AddCommMonoid N] [Module R N] (b' : Module.Basis κ' R N) :
    Module.finrank R ((Π i, M i) →ₘₗ[R] N) =
      (∏ i, Fintype.card (κ i)) * Fintype.card κ' := by
  have : Module.Free R N := Module.Free.of_basis b'
  have : Module.Finite R N := Module.Finite.of_basis b'
  rw [finrank_multilinearMap b N, Module.finrank_eq_card_basis b']

end CoordEquiv

end Module.Basis

namespace MultilinearMap

/-! ### 4. Semiring Freeness/Finiteness Instances, Finite-Free Rank Formulas, and Witnesses -/

section Instances

variable {ι R S N : Type*} [CommSemiring R] [Finite ι] {M : ι → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
  [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
  [AddCommMonoid N] [Module R N] [Semiring S] [Module S N] [SMulCommClass R S N]

/-- Over any commutative semiring `R` and finite index type `ι`, if each `M i` is a finite free
`R`-module and `N` is a free `S`-module (with commuting `R`- and `S`-actions), then
`(Π i, M i) →ₘₗ[R] N` is a free `S`-module. -/
instance instModuleFree [Module.Free S N] : Module.Free S ((Π i, M i) →ₘₗ[R] N) := by
  cases nonempty_fintype ι
  classical
  let b := fun i ↦ Module.Free.chooseBasis R (M i)
  exact Module.Free.of_equiv (Module.Basis.multilinearMapCoordEquiv S b).symm

/-- Over any commutative semiring `R` and finite index type `ι`, if each `M i` is a finite free
`R`-module and `N` is a finite `S`-module (with commuting `R`- and `S`-actions), then
`(Π i, M i) →ₘₗ[R] N` is a finite `S`-module. -/
instance instModuleFinite [Module.Finite S N] : Module.Finite S ((Π i, M i) →ₘₗ[R] N) := by
  cases nonempty_fintype ι
  classical
  let b := fun i ↦ Module.Free.chooseBasis R (M i)
  exact Module.Finite.equiv (Module.Basis.multilinearMapCoordEquiv S b).symm

end Instances

section Finrank

variable {R ι : Type*} [CommSemiring R] [StrongRankCondition R] [Fintype ι]

/-- Multiplicative rank formula for multilinear maps: over a commutative semiring `R` satisfying
`StrongRankCondition`, for a finite family `M : ι → Type*` of finite free `R`-modules and a finite
free `R`-module `N`, `Module.finrank R ((Π i, M i) →ₘₗ[R] N)` equals
`(∏ i, Module.finrank R (M i)) * Module.finrank R N`. -/
theorem finrank_eq_prod_mul {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)]
    {N : Type*} [AddCommMonoid N] [Module R N] [Module.Free R N] [Module.Finite R N] :
    Module.finrank R ((Π i, M i) →ₘₗ[R] N) =
      (∏ i, Module.finrank R (M i)) * Module.finrank R N := by
  let b := fun i ↦ Module.Free.chooseBasis R (M i)
  rw [Module.Basis.finrank_multilinearMap b N]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  exact (Module.finrank_eq_card_basis (b i)).symm

/-- Multiplicative rank formula for scalar multilinear forms: over a commutative semiring `R`
satisfying `StrongRankCondition`, for a finite family `M : ι → Type*` of finite free `R`-modules,
`Module.finrank R ((Π i, M i) →ₘₗ[R] R)` equals `∏ i, Module.finrank R (M i)`. -/
@[simp]
theorem finrank_scalar_eq_prod {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]
    [∀ i, Module.Free R (M i)] [∀ i, Module.Finite R (M i)] :
    Module.finrank R ((Π i, M i) →ₘₗ[R] R) = ∏ i, Module.finrank R (M i) := by
  rw [finrank_eq_prod_mul, Module.finrank_self, mul_one]

/-- Rank formula for multilinear maps on a constant domain family: over a commutative semiring `R`
satisfying `StrongRankCondition`, for finite free `R`-modules `M` and `N` and a finite index type
`ι`, `Module.finrank R ((ι → M) →ₘₗ[R] N)` equals
`Module.finrank R M ^ Fintype.card ι * Module.finrank R N`. -/
theorem finrank_const_eq_pow_mul {M N : Type*}
    [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M]
    [AddCommMonoid N] [Module R N] [Module.Free R N] [Module.Finite R N] :
    Module.finrank R ((ι → M) →ₘₗ[R] N) =
      Module.finrank R M ^ Fintype.card ι * Module.finrank R N := by
  rw [finrank_eq_prod_mul, Finset.prod_const, Finset.card_univ]

/-- Rank formula for scalar multilinear forms on a constant domain family: over a commutative
semiring `R` satisfying `StrongRankCondition`, for a finite free `R`-module `M` and a finite index
type `ι`, `Module.finrank R ((ι → M) →ₘₗ[R] R)` equals `Module.finrank R M ^ Fintype.card ι`. -/
theorem finrank_const_scalar_eq_pow {M : Type*}
    [AddCommMonoid M] [Module R M] [Module.Free R M] [Module.Finite R M] :
    Module.finrank R ((ι → M) →ₘₗ[R] R) = Module.finrank R M ^ Fintype.card ι := by
  rw [finrank_const_eq_pow_mul, Module.finrank_self, mul_one]

end Finrank

section Witnesses

/-- Concrete non-vacuity and non-tautology witness on `Fin 2 → (Fin 2 → ℤ)`: there exist a
multi-index `p : Fin 2 → Fin 2` and explicit integer vector pairs `v, w : Fin 2 → (Fin 2 → ℤ)` such
that the elementary coordinate bilinear form `multilinearElem (fun _ ↦ Pi.basisFun ℤ (Fin 2)) p`
evaluates to `12` on `v` (`3 * 4 = 12`), vanishes on `w`, and is nonzero in
`(Fin 2 → (Fin 2 → ℤ)) →ₘₗ[ℤ] ℤ`. -/
theorem exists_multilinearElem_ne_zero :
    ∃ (p : Fin 2 → Fin 2) (v w : Fin 2 → (Fin 2 → ℤ)),
      Module.Basis.multilinearElem (fun _ : Fin 2 ↦ Pi.basisFun ℤ (Fin 2)) p v = 12 ∧
      Module.Basis.multilinearElem (fun _ : Fin 2 ↦ Pi.basisFun ℤ (Fin 2)) p w = 0 ∧
      Module.Basis.multilinearElem (fun _ : Fin 2 ↦ Pi.basisFun ℤ (Fin 2)) p ≠ 0 := by
  let b : Fin 2 → Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) := fun _ ↦ Pi.basisFun ℤ (Fin 2)
  let p : Fin 2 → Fin 2 := ![0, 1]
  let q : Fin 2 → Fin 2 := ![1, 0]
  let v : Fin 2 → (Fin 2 → ℤ) := fun i ↦ if i = 0 then ![3, 5] else ![7, 4]
  have h12 : Module.Basis.multilinearElem b p v = 12 := by
    rw [Module.Basis.multilinearElem_apply, Fin.prod_univ_two]
    simp [b, p, v]
  have hpq : p ≠ q := by
    intro h
    have h0 := congrFun h 0
    simp [p, q] at h0
  refine ⟨p, v, Module.Basis.multilinearTuple b q, h12,
    Module.Basis.multilinearElem_ne b hpq, Module.Basis.multilinearElem_ne_zero b p⟩

/-- Concrete heterogeneous rank witness over `ℤ`: for the heterogeneous domain family
`M : Fin 2 → Type` with `M 0 = (Fin 2 → ℤ)` (rank `2`) and `M 1 = (Fin 3 → ℤ)` (rank `3`) and
codomain `N = (Fin 2 → ℤ)` (rank `2`), the module of `ℤ`-multilinear maps has `ℤ`-rank
`2 * 3 * 2 = 12`. -/
theorem finrank_heterogeneous_witness_eq_twelve :
    Module.finrank ℤ ((Π i : Fin 2, Fin (if i = 0 then 2 else 3) → ℤ) →ₘₗ[ℤ] (Fin 2 → ℤ)) =
      12 := by
  rw [finrank_eq_prod_mul, Fin.prod_univ_two]
  simp

end Witnesses

end MultilinearMap
