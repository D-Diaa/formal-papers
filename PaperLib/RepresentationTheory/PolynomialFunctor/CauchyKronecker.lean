/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RepresentationTheory.Rep.CoinvariantSplitting
public import PaperLib.RepresentationTheory.SymmetricGroup.Kronecker

/-!
# Cauchy Equivariant Hom Factorizations and General Kronecker Multiplicities

For a commutative semiring `R` and a monoid `G`, this module develops right-trivial tensor
extraction and Cauchy equivariant Hom factorizations together with general representation
Kronecker multiplicities over fields, proved under standard Lean axioms:

* Constructs the basis-free `R`-linear right-trivial tensor intertwiner map
  `Hom_G(ρ₁, ρ₂) ⊗[R] U → Hom_G(ρ₁, ρ₂ ⊗ 1_U)`, establishes its naturality in `U`, and proves
  that it is an `R`-linear isomorphism whenever `U` is a finite free `R`-module, with explicit
  coordinate decomposition in any finite basis of `U`.
* Constructs the `G`-equivariant middle-four tensor interchange
  `(ρμ ⊗ ρν) ⊗ 1_(Uμ ⊗ Uν) ≃_G (ρμ ⊗ 1_Uμ) ⊗ (ρν ⊗ 1_Uν)` and deduces both the two-factor and
  `I × J`-indexed direct-sum Cauchy equivariant Hom factorizations.
* Uses Mathlib's `Representation.TensorProduct.comm` to construct the braiding isomorphism on
  Kronecker intertwining spaces, defines the general representation Kronecker multiplicity
  `k_G(ρπ, ρμ, ρν) = dim_K Hom_G(ρπ, ρμ ⊗ ρν)` over a field `K`, and proves tensor-factor
  symmetry, equivariant invariance, the Cauchy dimension formula, trivial and linear-character
  vanishing evaluations, and the bridge to rational Specht Kronecker coefficients.

## Main definitions

* `PaperLib.Representation.trivialLinearMapIntertwiningMap`,
  `PaperLib.Representation.trivialCoordIntertwiningMap`: equivariance of `R`-linear maps between
  trivial representations and right-factor contraction along functionals `U →ₗ[R] R`.
* `PaperLib.Representation.intertwiningMapTensorTrivialMap`,
  `PaperLib.Representation.intertwiningMapTensorTrivialEquiv`: basis-free right-trivial tensor
  intertwiner map and finite-free `R`-linear extraction isomorphism.
* `PaperLib.Representation.tprodTrivialTensorTensorCommEquiv`,
  `PaperLib.Representation.intertwiningMapCauchyEquiv`,
  `PaperLib.Representation.intertwiningMapCauchyDirectSumEquiv`: middle-four equivariant
  interchange and two-factor and `I × J`-indexed direct-sum Cauchy Hom factorizations.
* `PaperLib.Representation.intertwiningMapTprodCommLinearEquiv`: `R`-linear braiding isomorphism
  on intertwining spaces induced by `Representation.TensorProduct.comm`.
* `PaperLib.Representation.kroneckerMult`: general representation Kronecker multiplicity
  `k_G(ρπ, ρμ, ρν) := Module.finrank K (ρπ.IntertwiningMap (ρμ.tprod ρν))`.
* `PaperLib.Representation.signRepRatFinTwo`: rational sign representation of `Equiv.Perm (Fin 2)`.

## Main results

* `PaperLib.Representation.intertwiningMapTensorTrivialMap_naturality`: naturality of the
  right-trivial tensor intertwiner map in the trivial factor `U`.
* `PaperLib.Representation.intertwiningMapTensorTrivialEquiv_symm_apply_basis`,
  `PaperLib.Representation.apply_eq_sum_trivialCoordIntertwiningMap_tmul`: finite-basis
  coordinate decomposition of the extraction inverse and of equivariant maps into `ρ₂ ⊗ 1_U`.
* `PaperLib.Representation.kroneckerMult_eq_intertwiningMult`,
  `PaperLib.Representation.kroneckerMult_comm`, `PaperLib.Representation.kroneckerMult_congr`:
  bridge to `Representation.intertwiningMult`, tensor-factor symmetry, and equivariant invariance.
* `PaperLib.Representation.finrank_intertwiningMap_cauchy`: Cauchy dimension formula
  `dim_K Hom_G(ρπ, (ρμ ⊗ 1_Uμ) ⊗ (ρν ⊗ 1_Uν)) = k_G(ρπ, ρμ, ρν) * dim_K Uμ * dim_K Uν`.
* `PaperLib.Representation.kroneckerMult_trivial_self`,
  `PaperLib.Representation.kroneckerMult_trivial_ofLinearCharacter_eq_zero`,
  `PaperLib.Representation.kroneckerMult_trivial_sign_perm_fin_two`,
  `PaperLib.Representation.kroneckerMult_spechtModule`: trivial evaluation, vanishing against
  nontrivial linear characters, `S_2` sign vanishing, and Specht Kronecker bridge.

## References

* J.-P. Serre, *Linear Representations of Finite Groups* (1977), Graduate Texts in Mathematics 42,
  Chapter 1, Sections 1.5 and 2.2, doi:10.1007/978-1-4684-9458-7, ISBN 978-0-387-90190-9.
* G. James and A. Kerber, *The Representation Theory of the Symmetric Group* (1981), Encyclopedia of
  Mathematics and Its Applications 16, Chapter 2, Section 2.9, ISBN 978-0-201-13515-2.
* I. G. Macdonald, *Symmetric Functions and Hall Polynomials* (1995), Oxford Mathematical
  Monographs, Chapter I, Section 7, ISBN 978-0-19-853489-1.
* [W. Fulton and J. Harris, *Representation Theory: A First Course*][fulton2004] (2004), Graduate
  Texts in Mathematics 129, Lecture 4, doi:10.1007/978-1-4612-0979-9, ISBN 978-0-387-97495-8.

## Tags

representation theory, intertwining map, Cauchy identity, Kronecker multiplicity, tensor product
-/

public section

open DirectSum
open scoped TensorProduct

namespace PaperLib.Representation

open _root_.Representation

/-! ### Right-trivial tensor intertwiner map and finite-free extraction isomorphism -/

section RightTrivial

variable {R G M₁ M₂ : Type*} [CommSemiring R] [Monoid G]
  [AddCommMonoid M₁] [Module R M₁] [AddCommMonoid M₂] [Module R M₂]

/-- Any `R`-linear map `f : U →ₗ[R] U'` is `G`-equivariant between trivial `G`-representations. -/
def trivialLinearMapIntertwiningMap {U U' : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid U'] [Module R U'] (f : U →ₗ[R] U') :
    (_root_.Representation.trivial R G U).IntertwiningMap
      (_root_.Representation.trivial R G U') where
  toLinearMap := f
  isIntertwining' g := by ext u; simp

@[simp, grind =] theorem trivialLinearMapIntertwiningMap_toLinearMap {U U' : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid U'] [Module R U'] (f : U →ₗ[R] U') :
    (trivialLinearMapIntertwiningMap (G := G) f).toLinearMap = f := by rfl

@[simp, grind =] theorem trivialLinearMapIntertwiningMap_apply {U U' : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid U'] [Module R U'] (f : U →ₗ[R] U') (u : U) :
    trivialLinearMapIntertwiningMap (G := G) f u = f u := by rfl

/-- Right-factor contraction along an `R`-linear functional `φ : U →ₗ[R] R` on a trivial
`G`-module `U` defines a `G`-intertwining map `ρ₂ ⊗ 1_U → ρ₂`. -/
noncomputable def trivialCoordIntertwiningMap {U : Type*} [AddCommMonoid U] [Module R U]
    (ρ₂ : _root_.Representation R G M₂) (φ : U →ₗ[R] R) :
    (ρ₂.tprod (_root_.Representation.trivial R G U)).IntertwiningMap ρ₂ :=
  (_root_.Representation.TensorProduct.rid R ρ₂).toIntertwiningMap.comp
    ((trivialLinearMapIntertwiningMap (G := G) φ).lTensor ρ₂)

/-- Definitional expansion of `PaperLib.Representation.trivialCoordIntertwiningMap`. -/
theorem trivialCoordIntertwiningMap_def {U : Type*} [AddCommMonoid U] [Module R U]
    (ρ₂ : _root_.Representation R G M₂) (φ : U →ₗ[R] R) :
    trivialCoordIntertwiningMap ρ₂ φ =
      (_root_.Representation.TensorProduct.rid R ρ₂).toIntertwiningMap.comp
        ((trivialLinearMapIntertwiningMap (G := G) φ).lTensor ρ₂) := by rfl

@[simp, grind =] theorem trivialCoordIntertwiningMap_toLinearMap {U : Type*}
    [AddCommMonoid U] [Module R U] (ρ₂ : _root_.Representation R G M₂) (φ : U →ₗ[R] R) :
    (trivialCoordIntertwiningMap ρ₂ φ).toLinearMap =
      (_root_.TensorProduct.rid R M₂).toLinearMap ∘ₗ φ.lTensor M₂ := by rfl

@[simp, grind =] theorem trivialCoordIntertwiningMap_tmul {U : Type*} [AddCommMonoid U]
    [Module R U] (ρ₂ : _root_.Representation R G M₂) (φ : U →ₗ[R] R) (y : M₂) (u : U) :
    trivialCoordIntertwiningMap ρ₂ φ (y ⊗ₜ[R] u) = φ u • y := by rfl

/-- The canonical basis-free `R`-linear right-trivial tensor intertwiner map
`Hom_G(ρ₁, ρ₂) ⊗[R] U → Hom_G(ρ₁, ρ₂ ⊗ 1_U)` sending `Φ ⊗ₜ u` to `m ↦ Φ m ⊗ₜ u`. -/
noncomputable def intertwiningMapTensorTrivialMap (U : Type*) [AddCommMonoid U] [Module R U]
    (ρ₁ : _root_.Representation R G M₁) (ρ₂ : _root_.Representation R G M₂) :
    (ρ₁.IntertwiningMap ρ₂) ⊗[R] U →ₗ[R]
      ρ₁.IntertwiningMap (ρ₂.tprod (_root_.Representation.trivial R G U)) :=
  _root_.TensorProduct.lift
    { toFun := fun Φ ↦
        { toFun := fun u ↦
            { toLinearMap := (_root_.TensorProduct.mk R M₂ U).flip u ∘ₗ Φ.toLinearMap
              isIntertwining' := fun g ↦ by ext m; simp [Φ.isIntertwining] }
          map_add' := fun u₁ u₂ ↦ by ext m; simp
          map_smul' := fun r u ↦ by ext m; simp }
      map_add' := fun Φ₁ Φ₂ ↦ by ext u m; simp
      map_smul' := fun r Φ ↦ by ext u m; simp }

@[simp, grind =] theorem intertwiningMapTensorTrivialMap_tmul_apply (U : Type*)
    [AddCommMonoid U] [Module R U] (ρ₁ : _root_.Representation R G M₁)
    (ρ₂ : _root_.Representation R G M₂) (Φ : ρ₁.IntertwiningMap ρ₂) (u : U) (m : M₁) :
    intertwiningMapTensorTrivialMap U ρ₁ ρ₂ (Φ ⊗ₜ[R] u) m = Φ m ⊗ₜ[R] u := by rfl

@[simp, grind =] theorem intertwiningMapTensorTrivialMap_tmul_toLinearMap (U : Type*)
    [AddCommMonoid U] [Module R U] (ρ₁ : _root_.Representation R G M₁)
    (ρ₂ : _root_.Representation R G M₂) (Φ : ρ₁.IntertwiningMap ρ₂) (u : U) :
    (intertwiningMapTensorTrivialMap U ρ₁ ρ₂ (Φ ⊗ₜ[R] u)).toLinearMap =
      (_root_.TensorProduct.mk R M₂ U).flip u ∘ₗ Φ.toLinearMap := by rfl

/-- Naturality of `PaperLib.Representation.intertwiningMapTensorTrivialMap` in `U` along
`f : U →ₗ[R] U'`. -/
theorem intertwiningMapTensorTrivialMap_naturality {U U' : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid U'] [Module R U'] (f : U →ₗ[R] U')
    (ρ₁ : _root_.Representation R G M₁) (ρ₂ : _root_.Representation R G M₂) :
    IntertwiningMap.llcomp ρ₁ (ρ₂.tprod (_root_.Representation.trivial R G U))
        (ρ₂.tprod (_root_.Representation.trivial R G U'))
        ((trivialLinearMapIntertwiningMap (G := G) f).lTensor ρ₂) ∘ₗ
      intertwiningMapTensorTrivialMap U ρ₁ ρ₂ =
    intertwiningMapTensorTrivialMap U' ρ₁ ρ₂ ∘ₗ
      f.lTensor (ρ₁.IntertwiningMap ρ₂) := by
  refine _root_.TensorProduct.ext' fun Φ u ↦ DFunLike.ext _ _ fun m ↦ ?_
  simp [← IntertwiningMap.comp_def]

/-- Pointwise naturality of `PaperLib.Representation.intertwiningMapTensorTrivialMap` in `U`. -/
theorem intertwiningMapTensorTrivialMap_lTensor_apply {U U' : Type*}
    [AddCommMonoid U] [Module R U] [AddCommMonoid U'] [Module R U'] (f : U →ₗ[R] U')
    (ρ₁ : _root_.Representation R G M₁) (ρ₂ : _root_.Representation R G M₂)
    (z : (ρ₁.IntertwiningMap ρ₂) ⊗[R] U) :
    intertwiningMapTensorTrivialMap U' ρ₁ ρ₂ (f.lTensor (ρ₁.IntertwiningMap ρ₂) z) =
      ((trivialLinearMapIntertwiningMap (G := G) f).lTensor ρ₂).comp
        (intertwiningMapTensorTrivialMap U ρ₁ ρ₂ z) :=
  (LinearMap.congr_fun (intertwiningMapTensorTrivialMap_naturality f ρ₁ ρ₂) z).symm

private noncomputable def intertwiningMapTensorTrivialInvOfBasis {B U : Type*} [Fintype B]
    [AddCommMonoid U] [Module R U] (b : Module.Basis B R U)
    (ρ₁ : _root_.Representation R G M₁) (ρ₂ : _root_.Representation R G M₂) :
    ρ₁.IntertwiningMap (ρ₂.tprod (_root_.Representation.trivial R G U)) →ₗ[R]
      (ρ₁.IntertwiningMap ρ₂) ⊗[R] U :=
  ∑ i : B, (_root_.TensorProduct.mk R (ρ₁.IntertwiningMap ρ₂) U).flip (b i) ∘ₗ
    IntertwiningMap.llcomp ρ₁ (ρ₂.tprod (_root_.Representation.trivial R G U)) ρ₂
      (trivialCoordIntertwiningMap ρ₂ (b.coord i))

private theorem sum_tmul_basis_coord {B U : Type*} [Fintype B]
    [AddCommMonoid U] [Module R U] (b : Module.Basis B R U) (z : M₂ ⊗[R] U) :
    ∑ i : B, ((_root_.TensorProduct.rid R M₂).toLinearMap ∘ₗ
      (b.coord i).lTensor M₂) z ⊗ₜ[R] b i = z := by
  induction z using _root_.TensorProduct.inductionOn with
  | tmul y u =>
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      _root_.TensorProduct.rid_tmul, Module.Basis.coord_apply, _root_.TensorProduct.smul_tmul,
      ← _root_.TensorProduct.tmul_sum, b.sum_repr]
  | add x y hx hy =>
    simp only [map_add, _root_.TensorProduct.add_tmul, Finset.sum_add_distrib, hx, hy]

private theorem intertwiningMapTensorTrivialMap_comp_invOfBasis {B U : Type*} [Fintype B]
    [AddCommMonoid U] [Module R U] (b : Module.Basis B R U)
    (ρ₁ : _root_.Representation R G M₁) (ρ₂ : _root_.Representation R G M₂) :
    intertwiningMapTensorTrivialMap U ρ₁ ρ₂ ∘ₗ
      intertwiningMapTensorTrivialInvOfBasis b ρ₁ ρ₂ = LinearMap.id := by
  refine LinearMap.ext fun F ↦ DFunLike.ext _ _ fun m ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply, intertwiningMapTensorTrivialInvOfBasis,
    LinearMap.sum_apply, map_sum, IntertwiningMap.sum_apply, LinearMap.flip_apply,
    _root_.TensorProduct.mk_apply, intertwiningMapTensorTrivialMap_tmul_apply]
  exact sum_tmul_basis_coord b (F m)

private theorem intertwiningMapTensorTrivialInvOfBasis_comp_map {B U : Type*} [Fintype B]
    [AddCommMonoid U] [Module R U] (b : Module.Basis B R U)
    (ρ₁ : _root_.Representation R G M₁) (ρ₂ : _root_.Representation R G M₂) :
    intertwiningMapTensorTrivialInvOfBasis b ρ₁ ρ₂ ∘ₗ
      intertwiningMapTensorTrivialMap U ρ₁ ρ₂ = LinearMap.id := by
  refine _root_.TensorProduct.ext' fun Φ u ↦ ?_
  have hcomp (i : B) :
      IntertwiningMap.llcomp ρ₁ (ρ₂.tprod (_root_.Representation.trivial R G U)) ρ₂
        (trivialCoordIntertwiningMap ρ₂ (b.coord i))
        (intertwiningMapTensorTrivialMap U ρ₁ ρ₂ (Φ ⊗ₜ[R] u)) = b.repr u i • Φ :=
    DFunLike.ext _ _ fun m ↦ by simp [← IntertwiningMap.comp_def]
  simp only [LinearMap.comp_apply, LinearMap.id_apply, intertwiningMapTensorTrivialInvOfBasis,
    LinearMap.sum_apply, hcomp, LinearMap.flip_apply, _root_.TensorProduct.mk_apply,
    _root_.TensorProduct.smul_tmul, ← _root_.TensorProduct.tmul_sum, b.sum_repr]

/-- **Right-trivial tensor extraction isomorphism**: for finite free `U` over `R`,
`PaperLib.Representation.intertwiningMapTensorTrivialMap` upgrades via `LinearEquiv.ofLinearMap`
to a basis-free `R`-linear isomorphism
`Hom_G(ρ₁, ρ₂) ⊗[R] U ≃ₗ[R] Hom_G(ρ₁, ρ₂ ⊗ 1_U)`. -/
noncomputable def intertwiningMapTensorTrivialEquiv (U : Type*) [AddCommMonoid U] [Module R U]
    [Module.Free R U] [Module.Finite R U]
    (ρ₁ : _root_.Representation R G M₁) (ρ₂ : _root_.Representation R G M₂) :
    (ρ₁.IntertwiningMap ρ₂) ⊗[R] U ≃ₗ[R]
      ρ₁.IntertwiningMap (ρ₂.tprod (_root_.Representation.trivial R G U)) :=
  LinearEquiv.ofLinearMap (intertwiningMapTensorTrivialMap U ρ₁ ρ₂)
    (intertwiningMapTensorTrivialInvOfBasis (Module.Free.chooseBasis R U) ρ₁ ρ₂)
    (intertwiningMapTensorTrivialMap_comp_invOfBasis (Module.Free.chooseBasis R U) ρ₁ ρ₂)
    (intertwiningMapTensorTrivialInvOfBasis_comp_map (Module.Free.chooseBasis R U) ρ₁ ρ₂)

/-- The forward linear map of `PaperLib.Representation.intertwiningMapTensorTrivialEquiv` is
definitionally `PaperLib.Representation.intertwiningMapTensorTrivialMap` (independent of any
basis choice). -/
@[simp, grind =] theorem intertwiningMapTensorTrivialEquiv_toLinearMap (U : Type*)
    [AddCommMonoid U] [Module R U] [Module.Free R U] [Module.Finite R U]
    (ρ₁ : _root_.Representation R G M₁) (ρ₂ : _root_.Representation R G M₂) :
    (intertwiningMapTensorTrivialEquiv U ρ₁ ρ₂).toLinearMap =
      intertwiningMapTensorTrivialMap U ρ₁ ρ₂ := by rfl

/-- Pointwise agreement of `PaperLib.Representation.intertwiningMapTensorTrivialEquiv` with
`PaperLib.Representation.intertwiningMapTensorTrivialMap`. -/
theorem intertwiningMapTensorTrivialEquiv_def (U : Type*) [AddCommMonoid U] [Module R U]
    [Module.Free R U] [Module.Finite R U] (ρ₁ : _root_.Representation R G M₁)
    (ρ₂ : _root_.Representation R G M₂) (z : (ρ₁.IntertwiningMap ρ₂) ⊗[R] U) :
    intertwiningMapTensorTrivialEquiv U ρ₁ ρ₂ z =
      intertwiningMapTensorTrivialMap U ρ₁ ρ₂ z := by rfl

@[simp, grind =] theorem intertwiningMapTensorTrivialEquiv_tmul_apply (U : Type*)
    [AddCommMonoid U] [Module R U] [Module.Free R U] [Module.Finite R U]
    (ρ₁ : _root_.Representation R G M₁) (ρ₂ : _root_.Representation R G M₂)
    (Φ : ρ₁.IntertwiningMap ρ₂) (u : U) (m : M₁) :
    intertwiningMapTensorTrivialEquiv U ρ₁ ρ₂ (Φ ⊗ₜ[R] u) m = Φ m ⊗ₜ[R] u := by rfl

@[simp, grind =] theorem intertwiningMapTensorTrivialEquiv_tmul_toLinearMap (U : Type*)
    [AddCommMonoid U] [Module R U] [Module.Free R U] [Module.Finite R U]
    (ρ₁ : _root_.Representation R G M₁) (ρ₂ : _root_.Representation R G M₂)
    (Φ : ρ₁.IntertwiningMap ρ₂) (u : U) :
    (intertwiningMapTensorTrivialEquiv U ρ₁ ρ₂ (Φ ⊗ₜ[R] u)).toLinearMap =
      (_root_.TensorProduct.mk R M₂ U).flip u ∘ₗ Φ.toLinearMap := by rfl

/-- Coordinate decomposition of `(intertwiningMapTensorTrivialEquiv U ρ₁ ρ₂).symm` in any
finite `R`-basis `b` of `U`. -/
theorem intertwiningMapTensorTrivialEquiv_symm_apply_basis {B U : Type*} [Fintype B]
    [AddCommMonoid U] [Module R U] [Module.Free R U] [Module.Finite R U]
    (b : Module.Basis B R U) (ρ₁ : _root_.Representation R G M₁)
    (ρ₂ : _root_.Representation R G M₂)
    (F : ρ₁.IntertwiningMap (ρ₂.tprod (_root_.Representation.trivial R G U))) :
    (intertwiningMapTensorTrivialEquiv U ρ₁ ρ₂).symm F =
      ∑ i : B, ((trivialCoordIntertwiningMap ρ₂ (b.coord i)).comp F) ⊗ₜ[R] b i := by
  apply (intertwiningMapTensorTrivialEquiv U ρ₁ ρ₂).injective
  rw [LinearEquiv.apply_symm_apply, intertwiningMapTensorTrivialEquiv_def]
  have h := LinearMap.congr_fun (intertwiningMapTensorTrivialMap_comp_invOfBasis b ρ₁ ρ₂) F
  simpa only [LinearMap.comp_apply, LinearMap.id_apply, intertwiningMapTensorTrivialInvOfBasis,
    LinearMap.sum_apply, LinearMap.flip_apply, _root_.TensorProduct.mk_apply,
    ← IntertwiningMap.comp_def] using h.symm

/-- Finite-basis expansion of `F ∈ Hom_G(ρ₁, ρ₂ ⊗ 1_U)`:
`F m = ∑ i : B, trivialCoordIntertwiningMap ρ₂ (b.coord i) (F m) ⊗ₜ[R] b i`. -/
theorem apply_eq_sum_trivialCoordIntertwiningMap_tmul {B U : Type*} [Fintype B]
    [AddCommMonoid U] [Module R U] (b : Module.Basis B R U)
    (ρ₁ : _root_.Representation R G M₁) (ρ₂ : _root_.Representation R G M₂)
    (F : ρ₁.IntertwiningMap (ρ₂.tprod (_root_.Representation.trivial R G U))) (m : M₁) :
    F m = ∑ i : B, trivialCoordIntertwiningMap ρ₂ (b.coord i) (F m) ⊗ₜ[R] b i :=
  (sum_tmul_basis_coord b (F m)).symm

end RightTrivial

/-! ### Middle-four equivariant interchange and Cauchy Hom factorizations -/

section CauchyFactorization

variable {R G Mπ Mμ Mν : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid Mπ] [Module R Mπ]
  [AddCommMonoid Mμ] [Module R Mμ] [AddCommMonoid Mν] [Module R Mν]

/-- Bundled `G`-equivariant middle-four tensor interchange
`(ρμ ⊗ ρν) ⊗ 1_(Uμ ⊗[R] Uν) ≃_G (ρμ ⊗ 1_Uμ) ⊗ (ρν ⊗ 1_Uν)`. -/
noncomputable def tprodTrivialTensorTensorCommEquiv (Uμ Uν : Type*)
    [AddCommMonoid Uμ] [Module R Uμ] [AddCommMonoid Uν] [Module R Uν]
    (ρμ : _root_.Representation R G Mμ) (ρν : _root_.Representation R G Mν) :
    ((ρμ.tprod ρν).tprod (_root_.Representation.trivial R G (Uμ ⊗[R] Uν))).Equiv
      ((ρμ.tprod (_root_.Representation.trivial R G Uμ)).tprod
        (ρν.tprod (_root_.Representation.trivial R G Uν))) :=
  _root_.Representation.Equiv.mk (_root_.TensorProduct.tensorTensorTensorComm R Mμ Mν Uμ Uν)
    fun g ↦ _root_.TensorProduct.ext' fun x y ↦ by
      induction x using _root_.TensorProduct.inductionOn with
      | tmul mμ mν =>
        induction y using _root_.TensorProduct.inductionOn with
        | tmul uμ uν => simp [tprod_apply]
        | add y₁ y₂ hy₁ hy₂ =>
          simp only [_root_.TensorProduct.tmul_add, map_add, hy₁, hy₂]
      | add x₁ x₂ hx₁ hx₂ =>
        simp only [_root_.TensorProduct.add_tmul, map_add, hx₁, hx₂]

@[simp, grind =] theorem tprodTrivialTensorTensorCommEquiv_toLinearEquiv (Uμ Uν : Type*)
    [AddCommMonoid Uμ] [Module R Uμ] [AddCommMonoid Uν] [Module R Uν]
    (ρμ : _root_.Representation R G Mμ) (ρν : _root_.Representation R G Mν) :
    (tprodTrivialTensorTensorCommEquiv Uμ Uν ρμ ρν).toLinearEquiv =
      _root_.TensorProduct.tensorTensorTensorComm R Mμ Mν Uμ Uν := by rfl

@[simp, grind =] theorem tprodTrivialTensorTensorCommEquiv_apply_tmul (Uμ Uν : Type*)
    [AddCommMonoid Uμ] [Module R Uμ] [AddCommMonoid Uν] [Module R Uν]
    (ρμ : _root_.Representation R G Mμ) (ρν : _root_.Representation R G Mν)
    (mμ : Mμ) (mν : Mν) (uμ : Uμ) (uν : Uν) :
    tprodTrivialTensorTensorCommEquiv Uμ Uν ρμ ρν
        ((mμ ⊗ₜ[R] mν) ⊗ₜ[R] (uμ ⊗ₜ[R] uν)) =
      (mμ ⊗ₜ[R] uμ) ⊗ₜ[R] (mν ⊗ₜ[R] uν) := by rfl

@[simp, grind =] theorem tprodTrivialTensorTensorCommEquiv_symm_apply_tmul (Uμ Uν : Type*)
    [AddCommMonoid Uμ] [Module R Uμ] [AddCommMonoid Uν] [Module R Uν]
    (ρμ : _root_.Representation R G Mμ) (ρν : _root_.Representation R G Mν)
    (mμ : Mμ) (mν : Mν) (uμ : Uμ) (uν : Uν) :
    (tprodTrivialTensorTensorCommEquiv Uμ Uν ρμ ρν).symm
        ((mμ ⊗ₜ[R] uμ) ⊗ₜ[R] (mν ⊗ₜ[R] uν)) =
      (mμ ⊗ₜ[R] mν) ⊗ₜ[R] (uμ ⊗ₜ[R] uν) := by rfl

/-- **Two-factor Cauchy equivariant Hom factorization**: canonical `R`-linear isomorphism
`Hom_G(ρπ, ρμ ⊗ ρν) ⊗[R] (Uμ ⊗[R] Uν) ≃ₗ[R] Hom_G(ρπ, (ρμ ⊗ 1_Uμ) ⊗ (ρν ⊗ 1_Uν))`
for finite free trivial `G`-modules `Uμ, Uν`. -/
noncomputable def intertwiningMapCauchyEquiv (Uμ Uν : Type*)
    [AddCommMonoid Uμ] [Module R Uμ] [Module.Free R Uμ] [Module.Finite R Uμ]
    [AddCommMonoid Uν] [Module R Uν] [Module.Free R Uν] [Module.Finite R Uν]
    (ρπ : _root_.Representation R G Mπ) (ρμ : _root_.Representation R G Mμ)
    (ρν : _root_.Representation R G Mν) :
    (ρπ.IntertwiningMap (ρμ.tprod ρν)) ⊗[R] (Uμ ⊗[R] Uν) ≃ₗ[R]
      ρπ.IntertwiningMap
        ((ρμ.tprod (_root_.Representation.trivial R G Uμ)).tprod
          (ρν.tprod (_root_.Representation.trivial R G Uν))) :=
  (intertwiningMapTensorTrivialEquiv (Uμ ⊗[R] Uν) ρπ (ρμ.tprod ρν)).trans
    (IntertwiningMap.congrLinearEquiv (_root_.Representation.Equiv.refl ρπ)
      (tprodTrivialTensorTensorCommEquiv Uμ Uν ρμ ρν))

/-- Compositional characterization of `PaperLib.Representation.intertwiningMapCauchyEquiv`. -/
theorem intertwiningMapCauchyEquiv_def (Uμ Uν : Type*)
    [AddCommMonoid Uμ] [Module R Uμ] [Module.Free R Uμ] [Module.Finite R Uμ]
    [AddCommMonoid Uν] [Module R Uν] [Module.Free R Uν] [Module.Finite R Uν]
    (ρπ : _root_.Representation R G Mπ) (ρμ : _root_.Representation R G Mμ)
    (ρν : _root_.Representation R G Mν) :
    intertwiningMapCauchyEquiv Uμ Uν ρπ ρμ ρν =
      (intertwiningMapTensorTrivialEquiv (Uμ ⊗[R] Uν) ρπ (ρμ.tprod ρν)).trans
        (IntertwiningMap.congrLinearEquiv (_root_.Representation.Equiv.refl ρπ)
          (tprodTrivialTensorTensorCommEquiv Uμ Uν ρμ ρν)) := by rfl

@[simp, grind =] theorem intertwiningMapCauchyEquiv_tmul_apply (Uμ Uν : Type*)
    [AddCommMonoid Uμ] [Module R Uμ] [Module.Free R Uμ] [Module.Finite R Uμ]
    [AddCommMonoid Uν] [Module R Uν] [Module.Free R Uν] [Module.Finite R Uν]
    (ρπ : _root_.Representation R G Mπ) (ρμ : _root_.Representation R G Mμ)
    (ρν : _root_.Representation R G Mν) (Φ : ρπ.IntertwiningMap (ρμ.tprod ρν))
    (uμ : Uμ) (uν : Uν) (m : Mπ) :
    intertwiningMapCauchyEquiv Uμ Uν ρπ ρμ ρν (Φ ⊗ₜ[R] (uμ ⊗ₜ[R] uν)) m =
      _root_.TensorProduct.tensorTensorTensorComm R Mμ Mν Uμ Uν
        (Φ m ⊗ₜ[R] (uμ ⊗ₜ[R] uν)) := by
  have hm : (_root_.Representation.Equiv.refl ρπ).symm m = m := rfl
  rw [intertwiningMapCauchyEquiv_def, LinearEquiv.trans_apply,
    IntertwiningMap.congrLinearEquiv_apply, hm]
  rfl

@[simp, grind =] theorem intertwiningMapCauchyEquiv_symm_apply (Uμ Uν : Type*)
    [AddCommMonoid Uμ] [Module R Uμ] [Module.Free R Uμ] [Module.Finite R Uμ]
    [AddCommMonoid Uν] [Module R Uν] [Module.Free R Uν] [Module.Finite R Uν]
    (ρπ : _root_.Representation R G Mπ) (ρμ : _root_.Representation R G Mμ)
    (ρν : _root_.Representation R G Mν)
    (F : ρπ.IntertwiningMap ((ρμ.tprod (_root_.Representation.trivial R G Uμ)).tprod
      (ρν.tprod (_root_.Representation.trivial R G Uν)))) :
    (intertwiningMapCauchyEquiv Uμ Uν ρπ ρμ ρν).symm F =
      (intertwiningMapTensorTrivialEquiv (Uμ ⊗[R] Uν) ρπ (ρμ.tprod ρν)).symm
        ((IntertwiningMap.congrLinearEquiv (_root_.Representation.Equiv.refl ρπ)
          (tprodTrivialTensorTensorCommEquiv Uμ Uν ρμ ρν)).symm F) := by rfl

end CauchyFactorization

section DirectSumCauchy

variable {R G Mπ I J : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid Mπ] [Module R Mπ]
  {Mμfam : I → Type*} (Uμfam : I → Type*) {Mνfam : J → Type*} (Uνfam : J → Type*)
  [∀ i, AddCommMonoid (Mμfam i)] [∀ i, Module R (Mμfam i)] [∀ i, AddCommMonoid (Uμfam i)]
  [∀ i, Module R (Uμfam i)] [∀ i, Module.Free R (Uμfam i)] [∀ i, Module.Finite R (Uμfam i)]
  [∀ j, AddCommMonoid (Mνfam j)] [∀ j, Module R (Mνfam j)] [∀ j, AddCommMonoid (Uνfam j)]
  [∀ j, Module R (Uνfam j)] [∀ j, Module.Free R (Uνfam j)] [∀ j, Module.Finite R (Uνfam j)]
  (ρπ : _root_.Representation R G Mπ) (ρμ : ∀ i, _root_.Representation R G (Mμfam i))
  (ρν : ∀ j, _root_.Representation R G (Mνfam j))

/-- **Direct-sum Cauchy expansion**: componentwise application of
`PaperLib.Representation.intertwiningMapCauchyEquiv` across index sets `I × J` induces a canonical
`R`-linear isomorphism on finitely supported direct sums `⨁ ij : I × J`. -/
noncomputable def intertwiningMapCauchyDirectSumEquiv :
    (⨁ ij : I × J, (ρπ.IntertwiningMap ((ρμ ij.1).tprod (ρν ij.2))) ⊗[R]
        (Uμfam ij.1 ⊗[R] Uνfam ij.2)) ≃ₗ[R]
      (⨁ ij : I × J, ρπ.IntertwiningMap
        (((ρμ ij.1).tprod (_root_.Representation.trivial R G (Uμfam ij.1))).tprod
          ((ρν ij.2).tprod (_root_.Representation.trivial R G (Uνfam ij.2))))) :=
  DirectSum.congrLinearEquiv fun ij ↦
    intertwiningMapCauchyEquiv (Uμfam ij.1) (Uνfam ij.2) ρπ (ρμ ij.1) (ρν ij.2)

/-- Compositional characterization of
`PaperLib.Representation.intertwiningMapCauchyDirectSumEquiv`. -/
theorem intertwiningMapCauchyDirectSumEquiv_def :
    intertwiningMapCauchyDirectSumEquiv Uμfam Uνfam ρπ ρμ ρν =
      DirectSum.congrLinearEquiv fun ij ↦
        intertwiningMapCauchyEquiv (Uμfam ij.1) (Uνfam ij.2) ρπ
          (ρμ ij.1) (ρν ij.2) := by rfl

@[simp, grind =] theorem intertwiningMapCauchyDirectSumEquiv_apply
    (x : ⨁ ij : I × J, (ρπ.IntertwiningMap ((ρμ ij.1).tprod (ρν ij.2))) ⊗[R]
      (Uμfam ij.1 ⊗[R] Uνfam ij.2)) (ij : I × J) :
    intertwiningMapCauchyDirectSumEquiv Uμfam Uνfam ρπ ρμ ρν x ij =
      intertwiningMapCauchyEquiv (Uμfam ij.1) (Uνfam ij.2) ρπ
        (ρμ ij.1) (ρν ij.2) (x ij) := by rfl

@[simp, grind =] theorem intertwiningMapCauchyDirectSumEquiv_symm_apply
    (y : ⨁ ij : I × J, ρπ.IntertwiningMap
      (((ρμ ij.1).tprod (_root_.Representation.trivial R G (Uμfam ij.1))).tprod
        ((ρν ij.2).tprod (_root_.Representation.trivial R G (Uνfam ij.2))))) (ij : I × J) :
    (intertwiningMapCauchyDirectSumEquiv Uμfam Uνfam ρπ ρμ ρν).symm y ij =
      (intertwiningMapCauchyEquiv (Uμfam ij.1) (Uνfam ij.2) ρπ (ρμ ij.1) (ρν ij.2)).symm
        (y ij) := by rfl

@[simp, grind =] theorem intertwiningMapCauchyDirectSumEquiv_single [DecidableEq (I × J)]
    (ij : I × J) (z : (ρπ.IntertwiningMap ((ρμ ij.1).tprod (ρν ij.2))) ⊗[R]
      (Uμfam ij.1 ⊗[R] Uνfam ij.2)) :
    intertwiningMapCauchyDirectSumEquiv Uμfam Uνfam ρπ ρμ ρν (DFinsupp.single ij z) =
      DFinsupp.single ij
        (intertwiningMapCauchyEquiv (Uμfam ij.1) (Uνfam ij.2) ρπ
          (ρμ ij.1) (ρν ij.2) z) := by
  refine DFinsupp.ext fun kl ↦ ?_
  rw [intertwiningMapCauchyDirectSumEquiv_apply]
  by_cases h : ij = kl
  · subst h; simp
  · simp [DFinsupp.single_apply, h]

end DirectSumCauchy

/-! ### Tensor-factor braiding and general representation Kronecker multiplicities -/

section TensorComm

variable {R G Mπ Mμ Mν : Type*} [CommSemiring R] [Monoid G] [AddCommMonoid Mπ] [Module R Mπ]
  [AddCommMonoid Mμ] [Module R Mμ] [AddCommMonoid Mν] [Module R Mν]

/-- Canonical `R`-linear isomorphism
`Hom_G(ρπ, ρμ ⊗ ρν) ≃ₗ[R] Hom_G(ρπ, ρν ⊗ ρμ)` induced by `Representation.TensorProduct.comm`. -/
noncomputable def intertwiningMapTprodCommLinearEquiv (ρπ : _root_.Representation R G Mπ)
    (ρμ : _root_.Representation R G Mμ) (ρν : _root_.Representation R G Mν) :
    (ρπ.IntertwiningMap (ρμ.tprod ρν)) ≃ₗ[R] (ρπ.IntertwiningMap (ρν.tprod ρμ)) :=
  IntertwiningMap.congrLinearEquiv (_root_.Representation.Equiv.refl ρπ)
    (_root_.Representation.TensorProduct.comm ρμ ρν)

/-- Compositional characterization of
`PaperLib.Representation.intertwiningMapTprodCommLinearEquiv`. -/
theorem intertwiningMapTprodCommLinearEquiv_def (ρπ : _root_.Representation R G Mπ)
    (ρμ : _root_.Representation R G Mμ) (ρν : _root_.Representation R G Mν) :
    intertwiningMapTprodCommLinearEquiv ρπ ρμ ρν =
      IntertwiningMap.congrLinearEquiv (_root_.Representation.Equiv.refl ρπ)
        (_root_.Representation.TensorProduct.comm ρμ ρν) := by rfl

@[simp, grind =] theorem intertwiningMapTprodCommLinearEquiv_apply
    (ρπ : _root_.Representation R G Mπ) (ρμ : _root_.Representation R G Mμ)
    (ρν : _root_.Representation R G Mν) (Φ : ρπ.IntertwiningMap (ρμ.tprod ρν)) (m : Mπ) :
    intertwiningMapTprodCommLinearEquiv ρπ ρμ ρν Φ m =
      _root_.TensorProduct.comm R Mμ Mν (Φ m) := by
  have hm : (_root_.Representation.Equiv.refl ρπ).symm m = m := rfl
  rw [intertwiningMapTprodCommLinearEquiv_def, IntertwiningMap.congrLinearEquiv_apply, hm]
  rfl

@[simp, grind =] theorem intertwiningMapTprodCommLinearEquiv_symm
    (ρπ : _root_.Representation R G Mπ) (ρμ : _root_.Representation R G Mμ)
    (ρν : _root_.Representation R G Mν) :
    (intertwiningMapTprodCommLinearEquiv ρπ ρμ ρν).symm =
      intertwiningMapTprodCommLinearEquiv ρπ ρν ρμ := by
  refine LinearEquiv.ext fun Φ ↦ DFunLike.ext _ _ fun m ↦ ?_
  rw [intertwiningMapTprodCommLinearEquiv_apply, intertwiningMapTprodCommLinearEquiv_def,
    IntertwiningMap.congrLinearEquiv_symm_apply, _root_.Representation.Equiv.refl_apply,
    _root_.Representation.TensorProduct.comm_symm]
  rfl

end TensorComm

section KroneckerMultiplicity

variable {K G Mπ Mμ Mν : Type*} [Field K] [Monoid G] [AddCommGroup Mπ] [Module K Mπ]
  [AddCommGroup Mμ] [Module K Mμ] [AddCommGroup Mν] [Module K Mν]

/-- For `K`-linear representations `ρπ, ρμ, ρν` of a monoid `G` over a field `K`, the
**representation Kronecker multiplicity** is
`k_G(ρπ, ρμ, ρν) := Module.finrank K (ρπ.IntertwiningMap (ρμ.tprod ρν))`,
inheriting Mathlib's totalized convention `Module.finrank K _ = 0` when infinite-dimensional. -/
noncomputable def kroneckerMult (ρπ : _root_.Representation K G Mπ)
    (ρμ : _root_.Representation K G Mμ) (ρν : _root_.Representation K G Mν) : ℕ :=
  Module.finrank K (ρπ.IntertwiningMap (ρμ.tprod ρν))

/-- Defining equation for `PaperLib.Representation.kroneckerMult` (`0` under Mathlib's totalized
`finrank` convention when `ρπ.IntertwiningMap (ρμ.tprod ρν)` is infinite-dimensional). -/
theorem kroneckerMult_def (ρπ : _root_.Representation K G Mπ)
    (ρμ : _root_.Representation K G Mμ) (ρν : _root_.Representation K G Mν) :
    kroneckerMult ρπ ρμ ρν = Module.finrank K (ρπ.IntertwiningMap (ρμ.tprod ρν)) := by rfl

/-- Bridge identifying `PaperLib.Representation.kroneckerMult` with
`Representation.intertwiningMult`. -/
theorem kroneckerMult_eq_intertwiningMult (ρπ : _root_.Representation K G Mπ)
    (ρμ : _root_.Representation K G Mμ) (ρν : _root_.Representation K G Mν) :
    kroneckerMult ρπ ρμ ρν = intertwiningMult ρπ (ρμ.tprod ρν) := by
  rw [kroneckerMult_def, intertwiningMult_def]

/-- When `Mπ, Mμ, Mν` are finite-dimensional over `K`, the Kronecker intertwining space
`Hom_G(ρπ, ρμ ⊗ ρν)` is finite-dimensional over `K`. -/
theorem finiteDimensional_intertwiningMap_tprod
    [FiniteDimensional K Mπ] [FiniteDimensional K Mμ] [FiniteDimensional K Mν]
    (ρπ : _root_.Representation K G Mπ) (ρμ : _root_.Representation K G Mμ)
    (ρν : _root_.Representation K G Mν) :
    FiniteDimensional K (ρπ.IntertwiningMap (ρμ.tprod ρν)) :=
  inferInstance

/-- **Tensor-factor symmetry of Kronecker multiplicities**:
`k_G(ρπ, ρμ, ρν) = k_G(ρπ, ρν, ρμ)`. -/
theorem kroneckerMult_comm (ρπ : _root_.Representation K G Mπ)
    (ρμ : _root_.Representation K G Mμ) (ρν : _root_.Representation K G Mν) :
    kroneckerMult ρπ ρμ ρν = kroneckerMult ρπ ρν ρμ :=
  (intertwiningMapTprodCommLinearEquiv ρπ ρμ ρν).finrank_eq

/-- **Equivariant invariance of Kronecker multiplicities** along `G`-equivariant isomorphisms
`ρπ ≃ ρπ'`, `ρμ ≃ ρμ'`, and `ρν ≃ ρν'`. -/
theorem kroneckerMult_congr {Mπ' Mμ' Mν' : Type*}
    [AddCommGroup Mπ'] [Module K Mπ'] [AddCommGroup Mμ'] [Module K Mμ'] [AddCommGroup Mν']
    [Module K Mν']
    {ρπ : _root_.Representation K G Mπ} {ρπ' : _root_.Representation K G Mπ'}
    {ρμ : _root_.Representation K G Mμ} {ρμ' : _root_.Representation K G Mμ'}
    {ρν : _root_.Representation K G Mν} {ρν' : _root_.Representation K G Mν'}
    (eπ : ρπ.Equiv ρπ') (eμ : ρμ.Equiv ρμ') (eν : ρν.Equiv ρν') :
    kroneckerMult ρπ ρμ ρν = kroneckerMult ρπ' ρμ' ρν' :=
  (IntertwiningMap.congrLinearEquiv eπ (eμ.tprod eν)).finrank_eq

/-- **Cauchy dimension formula**: over a field `K`, for finite-dimensional trivial `G`-modules
`Uμ, Uν`,
`dim_K Hom_G(ρπ, (ρμ ⊗ 1_Uμ) ⊗ (ρν ⊗ 1_Uν)) = k_G(ρπ, ρμ, ρν) * dim_K Uμ * dim_K Uν`. -/
theorem finrank_intertwiningMap_cauchy (Uμ Uν : Type*)
    [AddCommGroup Uμ] [Module K Uμ] [FiniteDimensional K Uμ]
    [AddCommGroup Uν] [Module K Uν] [FiniteDimensional K Uν]
    (ρπ : _root_.Representation K G Mπ) (ρμ : _root_.Representation K G Mμ)
    (ρν : _root_.Representation K G Mν) :
    Module.finrank K (ρπ.IntertwiningMap
        ((ρμ.tprod (_root_.Representation.trivial K G Uμ)).tprod
          (ρν.tprod (_root_.Representation.trivial K G Uν)))) =
      kroneckerMult ρπ ρμ ρν * Module.finrank K Uμ * Module.finrank K Uν := by
  rw [← (intertwiningMapCauchyEquiv Uμ Uν ρπ ρμ ρν).finrank_eq,
    Module.finrank_tensorProduct, Module.finrank_tensorProduct, ← kroneckerMult_def, mul_assoc]

end KroneckerMultiplicity

section KroneckerEvaluations

/-- **Trivial Kronecker evaluation**: `k_G(1_K, 1_K, 1_K) = 1` over any field `K` and monoid `G`. -/
@[simp, grind =] theorem kroneckerMult_trivial_self (K G : Type*) [Field K] [Monoid G] :
    kroneckerMult (_root_.Representation.trivial K G K) (_root_.Representation.trivial K G K)
      (_root_.Representation.trivial K G K) = 1 := by
  let triv := _root_.Representation.trivial K G K
  have e₁ : (triv.IntertwiningMap (triv.tprod triv)) ≃ₗ[K] (triv.IntertwiningMap triv) :=
    IntertwiningMap.congrLinearEquiv (_root_.Representation.Equiv.refl triv)
      (_root_.Representation.TensorProduct.rid K triv)
  have e₂ : (triv.IntertwiningMap triv) ≃ₗ[K] K :=
    { toFun := fun f ↦ f 1
      invFun := fun c ↦
        { toLinearMap := LinearMap.id.smulRight c
          isIntertwining' := fun g ↦ LinearMap.ext fun x ↦ by simp [triv] }
      left_inv := fun f ↦ DFunLike.ext _ _ fun x ↦ by
        change x • f 1 = f x
        rw [← map_smul f x 1, smul_eq_mul, mul_one]
      right_inv := fun c ↦ by simp
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  rw [kroneckerMult_def, (e₁.trans e₂).finrank_eq, Module.finrank_self]

/-- **Nontrivial linear-character Kronecker vanishing**: over any field `K` and monoid `G`, if a
linear character `χ : G →* Kˣ` is nontrivial (`χ ≠ 1`), then `k_G(1_K, 1_K, χ) = 0`. -/
theorem kroneckerMult_trivial_ofLinearCharacter_eq_zero {K G : Type*} [Field K] [Monoid G]
    {χ : G →* Kˣ} (hχ : χ ≠ 1) :
    kroneckerMult (_root_.Representation.trivial K G K) (_root_.Representation.trivial K G K)
      (ofLinearCharacter χ) = 0 := by
  have hg : ∃ g : G, χ g ≠ 1 := by
    by_contra hall
    push Not at hall
    exact hχ (MonoidHom.ext hall)
  rcases hg with ⟨g, hg⟩
  let triv := _root_.Representation.trivial K G K
  have hsub : Subsingleton (triv.IntertwiningMap (triv.tprod (ofLinearCharacter χ))) := by
    refine (subsingleton_iff_forall_eq 0).mpr fun f ↦ DFunLike.ext _ _ fun q ↦ ?_
    have hact : (triv.tprod (ofLinearCharacter χ)) g = (χ g : K) • LinearMap.id := by
      refine _root_.TensorProduct.ext' fun x y ↦ ?_
      simp [triv, tprod_apply, ofLinearCharacter_apply, ← smul_eq_mul,
        _root_.TensorProduct.tmul_smul]
    have hint := IntertwiningMap.isIntertwining triv (triv.tprod (ofLinearCharacter χ)) f g q
    have htriv : triv g q = q := rfl
    rw [htriv, hact, LinearMap.smul_apply, LinearMap.id_apply] at hint
    have hdiff : ((χ g : K) - 1) • f q = 0 := by
      rw [sub_smul (χ g : K) 1 (f q), one_smul, sub_eq_zero]
      exact hint.symm
    have hne : (χ g : K) - 1 ≠ 0 := by
      intro h0
      exact hg (Units.ext (sub_eq_zero.mp h0))
    exact (smul_eq_zero.mp hdiff).resolve_left hne
  rw [kroneckerMult_def]
  exact Module.finrank_zero_of_subsingleton

/-- The one-dimensional rational sign representation `ε` of `Equiv.Perm (Fin 2)` on `ℚ`, acting
via `TauCeti.signLinearCharacter`. -/
noncomputable def signRepRatFinTwo : _root_.Representation ℚ (Equiv.Perm (Fin 2)) ℚ :=
  ofLinearCharacter (TauCeti.signLinearCharacter ℚ (Fin 2))

/-- Definitional expansion of `PaperLib.Representation.signRepRatFinTwo`. -/
theorem signRepRatFinTwo_def :
    signRepRatFinTwo = ofLinearCharacter (TauCeti.signLinearCharacter ℚ (Fin 2)) := by rfl

@[simp, grind =] theorem signRepRatFinTwo_apply (σ : Equiv.Perm (Fin 2)) (q : ℚ) :
    signRepRatFinTwo σ q = ((Equiv.Perm.sign σ : ℤ) : ℚ) * q := by
  rw [signRepRatFinTwo_def, ofLinearCharacter_apply, TauCeti.coe_signLinearCharacter_apply]

/-- **Sign Kronecker vanishing**: on `G = Equiv.Perm (Fin 2)` over `ℚ`,
`k_{S_2}(1_ℚ, 1_ℚ, ε) = 0`. -/
@[simp, grind =] theorem kroneckerMult_trivial_sign_perm_fin_two :
    kroneckerMult (_root_.Representation.trivial ℚ (Equiv.Perm (Fin 2)) ℚ)
      (_root_.Representation.trivial ℚ (Equiv.Perm (Fin 2)) ℚ) signRepRatFinTwo = 0 := by
  rw [signRepRatFinTwo_def]
  refine kroneckerMult_trivial_ofLinearCharacter_eq_zero fun h ↦ ?_
  have hswap := DFunLike.congr_fun h (Equiv.swap (0 : Fin 2) 1)
  have hval : ((TauCeti.signLinearCharacter ℚ (Fin 2) (Equiv.swap (0 : Fin 2) 1) : ℚˣ) : ℚ) =
      ((1 : ℚˣ) : ℚ) := congrArg Units.val hswap
  rw [TauCeti.signLinearCharacter_swap (by decide)] at hval
  norm_num at hval

/-- **Specht Kronecker bridge**: for partitions `lam, μ, ν` of `d`, the general representation
Kronecker multiplicity of the rational Specht modules `(S^ν, S^lam, S^μ)` of `Equiv.Perm (Fin d)`
coincides with `TauCeti.spechtKroneckerCoeff lam μ ν`. -/
@[grind =] theorem kroneckerMult_spechtModule {d : ℕ} (lam μ ν : d.Partition) :
    kroneckerMult (TauCeti.spechtModule (R := ℚ) ν).ρ
      (TauCeti.spechtModule (R := ℚ) lam).ρ (TauCeti.spechtModule (R := ℚ) μ).ρ =
      TauCeti.spechtKroneckerCoeff lam μ ν := by
  rw [kroneckerMult_def, TauCeti.spechtKroneckerCoeff_def]

end KroneckerEvaluations

end PaperLib.Representation
