module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.RingTheory.Flat.Reduced

import TauCeti.AlgebraicGeometry.Modules.Pullback.BaseChange
import TauCeti.RingTheory.Flat.Extensions
import TauCeti.RingTheory.Flat.IsBaseChange
import TauCeti.RingTheory.Flat.Pi
import TauCeti.RingTheory.Flat.TwoTermComplex
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Mumford's Two-Term Complex and Flat-`H¹` Mayer–Vietoris Base Change

This module develops Mumford's universal two-term finite-projective approximation, reduced-base
flatness and fibre-rank criteria, and the two-affine Mayer–Vietoris cohomology-and-base-change
identifications over arbitrary commutative rings:

* **Mumford's universal two-term approximation and reduced Fitting/rank equivalences**: explicit
  `B`-linear kernel and cokernel base-change equivalences for short exact mapping cones, existence
  of a finite projective two-term model `π : K →ₗ[R] (Fin b → R)` commuting with `d : C₀ → C₁` on
  kernels and cokernels across **every** commutative `R`-algebra `R'`, and equivalence of flatness,
  projectivity, and locally constant fibre rank for finitely presented modules over reduced rings.
* **Flat-`H¹` degree-zero base change over arbitrary commutative rings**: base-linear Mayer–Vietoris
  identifications of `H⁰` and `H¹` before and after arbitrary pullback, bijectivity of
  `cohomologyBaseChange H M 0 : R' ⊗_R H⁰(X, M) →ₗ[R'] H⁰(Y, g^* M)` whenever `Γ(M, U ⊓ V)` and
  `H¹(X, M)` are flat `R`-modules (without requiring `H¹(X, M) = 0`), and flatness of `H⁰(X, M)`.

## Main declarations

* `Function.Exact.kerBaseChangeLinearEquiv`, `Function.Exact.cokerBaseChangeLinearEquiv`,
  `LinearMap.exists_finite_projective_universal_ker_coker_equiv`
* `Module.isLocallyConstant_finrank_fiber_of_flat`, `Module.flat_tfae_of_isReduced`,
  `Module.flat_iff_isLocallyConstant_finrank_fiber`,
  `Module.projective_iff_isLocallyConstant_finrank_fiber`
* `TauCeti.AlgebraicGeometry.mayerVietorisDifferenceBaseLinear`,
  `TauCeti.AlgebraicGeometry.sectionsQuotientBaseLinearEquivCohomologyOne`,
  `TauCeti.AlgebraicGeometry.mayerVietorisKerBaseLinearEquivCohomologyZero`,
  `TauCeti.AlgebraicGeometry.mayerVietorisKerBaseChangeEquivCohomologyZero`,
  `TauCeti.AlgebraicGeometry.nonempty_mayerVietorisCokerBaseChangeEquivCohomologyOne`
* `TauCeti.AlgebraicGeometry.bijective_cohomologyBaseChange_zero_of_flat_cohomology_one`,
  `TauCeti.AlgebraicGeometry.cohomologyBaseChangeZeroLinearEquivOfFlat`,
  `TauCeti.AlgebraicGeometry.flat_cohomology_zero_of_flat_cohomology_one`,
  `TauCeti.AlgebraicGeometry.finrank_cohomology_zero_pullback_eq_finrank_fiber_of_flat`
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open Module LinearMap
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

/-! ### 1. Mumford's two-term finite-projective approximation and reduced-base criteria -/

namespace Function.Exact

section TwoTermBaseChange

variable {R : Type*} [CommRing R] (B : Type*) [CommRing B] [Algebra R B]
  {K₀ K₁ C₀ C₁ : Type*} [AddCommGroup K₀] [Module R K₀] [AddCommGroup K₁] [Module R K₁]
  [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
  {α₀ : K₀ →ₗ[R] C₀} {δ : K₀ →ₗ[R] K₁} {d : C₀ →ₗ[R] C₁} {α₁ : K₁ →ₗ[R] C₁}

/-- When `(α₀, α₁)` is a morphism of two-term complexes from `δ : K₀ → K₁` to `d : C₀ → C₁` whose
cone `0 → K₀ → C₀ × K₁ → C₁ → 0` is short exact and `C₁` is flat over `R`, scalar extension along
any commutative `R`-algebra `B` induces a `B`-linear isomorphism
`ker (δ.baseChange B) ≃ₗ[B] ker (d.baseChange B)`. -/
def kerBaseChangeLinearEquiv [Module.Flat R C₁]
    (hinj : Function.Injective (α₀.prod δ)) (h : Function.Exact (α₀.prod δ) (d.coprod (-α₁)))
    (hsurj : Function.Surjective (d.coprod (-α₁))) :
    ker (δ.baseChange B) ≃ₗ[B] ker (d.baseChange B) :=
  let ⟨hinj', h', _⟩ := h.baseChange_prod_coprod B hinj hsurj
  LinearEquiv.ofBijective _ (Function.Exact.bijective_restrict_ker_of_prod_coprod hinj' h')

/-- Applying `kerBaseChangeLinearEquiv` to `x` coerces to `α₀.baseChange B x.1` in `B ⊗[R] C₀`. -/
@[simp]
theorem coe_kerBaseChangeLinearEquiv_apply [Module.Flat R C₁]
    (hinj : Function.Injective (α₀.prod δ)) (h : Function.Exact (α₀.prod δ) (d.coprod (-α₁)))
    (hsurj : Function.Surjective (d.coprod (-α₁))) (x : ker (δ.baseChange B)) :
    (h.kerBaseChangeLinearEquiv B hinj hsurj x : B ⊗[R] C₀) = α₀.baseChange B x.1 := by
  simp only [kerBaseChangeLinearEquiv, LinearEquiv.ofBijective_apply, LinearMap.coe_restrict_apply]

/-- Under the hypotheses of `kerBaseChangeLinearEquiv`, scalar extension along any commutative
`R`-algebra `B` induces a `B`-linear isomorphism on cokernels
`((B ⊗[R] K₁) ⧸ range (δ.baseChange B)) ≃ₗ[B] ((B ⊗[R] C₁) ⧸ range (d.baseChange B))`. -/
def cokerBaseChangeLinearEquiv [Module.Flat R C₁]
    (hinj : Function.Injective (α₀.prod δ)) (h : Function.Exact (α₀.prod δ) (d.coprod (-α₁)))
    (hsurj : Function.Surjective (d.coprod (-α₁))) :
    ((B ⊗[R] K₁) ⧸ range (δ.baseChange B)) ≃ₗ[B] ((B ⊗[R] C₁) ⧸ range (d.baseChange B)) :=
  let ⟨_, h', hsurj'⟩ := h.baseChange_prod_coprod B hinj hsurj
  LinearEquiv.ofBijective _ (Function.Exact.bijective_mapQ_range_of_prod_coprod h' hsurj')

/-- `cokerBaseChangeLinearEquiv` sends the quotient class of `y` to the quotient class of
`α₁.baseChange B y`. -/
@[simp]
theorem cokerBaseChangeLinearEquiv_mk [Module.Flat R C₁]
    (hinj : Function.Injective (α₀.prod δ)) (h : Function.Exact (α₀.prod δ) (d.coprod (-α₁)))
    (hsurj : Function.Surjective (d.coprod (-α₁))) (y : B ⊗[R] K₁) :
    h.cokerBaseChangeLinearEquiv B hinj hsurj (Submodule.Quotient.mk y) =
      Submodule.Quotient.mk (α₁.baseChange B y) := by
  simp only [cokerBaseChangeLinearEquiv, LinearEquiv.ofBijective_apply, Submodule.mapQ_apply]

end TwoTermBaseChange

end Function.Exact

namespace LinearMap

/-- **Mumford's universal two-term finite-projective approximation over a Noetherian ring.** Let
`d : C₀ → C₁` be an `R`-linear map between flat modules over a Noetherian commutative ring `R`
whose kernel and cokernel are finitely generated. Then there exist `b : ℕ`, a finitely generated
projective (and finitely presented, flat) `R`-module `K ⊆ C₀ × (Fin b → R)`, and an `R`-linear map
`π : K →ₗ[R] (Fin b → R)` such that for **every** commutative `R`-algebra `R'`, the base-changed
kernels and cokernels of `π` and `d` are `R'`-linearly isomorphic. -/
theorem exists_finite_projective_universal_ker_coker_equiv
    {R C₀ C₁ : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
    (d : C₀ →ₗ[R] C₁) [Module.Flat R C₀] [Module.Flat R C₁]
    [Module.Finite R (ker d)] [Module.Finite R (C₁ ⧸ range d)] :
    ∃ (b : ℕ) (K : Submodule R (C₀ × (Fin b → R))) (π : K →ₗ[R] Fin b → R),
      Module.Finite R K ∧ Module.FinitePresentation R K ∧
      Module.Projective R K ∧ Module.Flat R K ∧
      ∀ (R' : Type*) [CommRing R'] [Algebra R R'],
        Nonempty (ker (π.baseChange R') ≃ₗ[R'] ker (d.baseChange R')) ∧
        Nonempty (((R' ⊗[R] (Fin b → R)) ⧸ range (π.baseChange R')) ≃ₗ[R']
          ((R' ⊗[R] C₁) ⧸ range (d.baseChange R'))) := by
  obtain ⟨b, K, α₀, π, α₁, hfin, hproj, hinj, hex, hsurj⟩ := d.exists_finite_projective_prod_coprod
  have hfp : Module.FinitePresentation R K := Module.finitePresentation_of_projective R K
  have hflat : Module.Flat R K := inferInstance
  refine ⟨b, K, π, hfin, hfp, hproj, hflat, fun R' _ _ ↦
    ⟨⟨hex.kerBaseChangeLinearEquiv R' hinj hsurj⟩,
      ⟨hex.cokerBaseChangeLinearEquiv R' hinj hsurj⟩⟩⟩

end LinearMap

namespace Module

section ReducedCriterion

variable (R : Type*) [CommRing R] (Q : Type*) [AddCommGroup Q] [Module R Q]

/-- For a finitely presented flat module `Q` over any commutative ring `R`, the fibre dimension
`p ↦ dim_{κ(p)} (κ(p) ⊗_R Q)` is locally constant on `Spec R` (agreeing with `rankAtStalk Q`). -/
theorem isLocallyConstant_finrank_fiber_of_flat
    [Module.FinitePresentation R Q] [Module.Flat R Q] :
    IsLocallyConstant fun p : PrimeSpectrum R ↦
      finrank p.asIdeal.ResidueField (p.asIdeal.Fiber Q) := by
  convert isLocallyConstant_rankAtStalk (R := R) (M := Q) using 1
  funext p
  exact p.asIdeal.finrank_fiber_eq_rankAtStalk

/-- Over a reduced commutative ring `R`, for any finitely presented `R`-module `Q`, flatness,
projectivity, and local constancy of the fibre dimension `p ↦ dim_{κ(p)} (κ(p) ⊗_R Q)` on `Spec R`
are equivalent. -/
theorem flat_tfae_of_isReduced [IsReduced R] [Module.FinitePresentation R Q] :
    List.TFAE
      [Module.Flat R Q,
       Module.Projective R Q,
       IsLocallyConstant fun p : PrimeSpectrum R ↦
         finrank p.asIdeal.ResidueField (p.asIdeal.Fiber Q)] := by
  tfae_have 1 → 2 := fun _ ↦ Module.Flat.projective_of_finitePresentation
  tfae_have 2 → 1 := fun _ ↦ inferInstance
  tfae_have 1 → 3 := fun _ ↦ isLocallyConstant_finrank_fiber_of_flat R Q
  tfae_have 3 → 2 := projective_of_isLocallyConstant_finrank_fiber Q
  tfae_finish

/-- Over a reduced commutative ring `R`, a finitely presented `R`-module `Q` is flat if and only if
its fibre dimension `p ↦ dim_{κ(p)} (κ(p) ⊗_R Q)` is locally constant on `Spec R`. -/
theorem flat_iff_isLocallyConstant_finrank_fiber [IsReduced R] [Module.FinitePresentation R Q] :
    Module.Flat R Q ↔
      IsLocallyConstant fun p : PrimeSpectrum R ↦
        finrank p.asIdeal.ResidueField (p.asIdeal.Fiber Q) :=
  (flat_tfae_of_isReduced R Q).out 1 3

/-- Over a reduced commutative ring `R`, a finitely presented `R`-module `Q` is projective if and
only if its fibre dimension `p ↦ dim_{κ(p)} (κ(p) ⊗_R Q)` is locally constant on `Spec R`. -/
theorem projective_iff_isLocallyConstant_finrank_fiber
    [IsReduced R] [Module.FinitePresentation R Q] :
    Module.Projective R Q ↔
      IsLocallyConstant fun p : PrimeSpectrum R ↦
        finrank p.asIdeal.ResidueField (p.asIdeal.Fiber Q) :=
  (flat_tfae_of_isReduced R Q).out 2 3

end ReducedCriterion

end Module

/-! ### 2. Two-affine Mayer–Vietoris base-change identifications and flat-`H¹` base change -/

namespace TauCeti.AlgebraicGeometry

universe u

section HelperLinearAlgebra

private theorem isBaseChange_of_left_exact_of_flat_quotient
    {R R' : Type*} [CommRing R] [CommRing R'] [Algebra R R']
    {K₀ C₀ C₁ N₀ N₁ N₂ : Type*}
    [AddCommGroup K₀] [Module R K₀] [AddCommGroup C₀] [Module R C₀] [AddCommGroup C₁] [Module R C₁]
    [AddCommGroup N₀] [Module R N₀] [Module R' N₀] [IsScalarTower R R' N₀]
    [AddCommGroup N₁] [Module R N₁] [Module R' N₁] [IsScalarTower R R' N₁]
    [AddCommGroup N₂] [Module R N₂] [Module R' N₂] [IsScalarTower R R' N₂]
    {r : K₀ →ₗ[R] C₀} {d : C₀ →ₗ[R] C₁} {r' : N₀ →ₗ[R'] N₁} {d' : N₁ →ₗ[R'] N₂}
    {h₀ : K₀ →ₗ[R] N₀} {h₁ : C₀ →ₗ[R] N₁} {h₂ : C₁ →ₗ[R] N₂}
    [Module.Flat R C₁] [Module.Flat R (C₁ ⧸ LinearMap.range d)]
    (comm₁ : h₁.comp r = (r'.restrictScalars R).comp h₀)
    (comm₂ : h₂.comp d = (d'.restrictScalars R).comp h₁)
    (isb₁ : IsBaseChange R' h₁) (isb₂ : IsBaseChange R' h₂)
    (hex : Function.Exact r d) (hinj : Function.Injective r)
    (hex' : Function.Exact r' d') (hinj' : Function.Injective r') :
    IsBaseChange R' h₀ := by
  have : Module.Flat R (LinearMap.range d) :=
    Function.Exact.flat_left_of_injective_of_surjective
      (LinearMap.exact_subtype_mkQ (LinearMap.range d))
      (LinearMap.range d).injective_subtype (LinearMap.range d).mkQ_surjective
  have hinj_sub : Function.Injective ((LinearMap.range d).subtype.lTensor R') :=
    LinearMap.lTensor_injective_of_exact_of_flat (LinearMap.range d).mkQ
      (LinearMap.range d).mkQ_surjective (LinearMap.range d).subtype
      (LinearMap.range d).injective_subtype (LinearMap.exact_subtype_mkQ _) R'
  let h₂_sub : LinearMap.range d →ₗ[R] N₂ := h₂.comp (LinearMap.range d).subtype
  have comm₂' : h₂_sub.comp d.rangeRestrict = (d'.restrictScalars R).comp h₁ := by
    ext x
    exact LinearMap.congr_fun comm₂ x
  have hinj_h₂ : Function.Injective (h₂_sub.liftBaseChange R') := by
    have hcomp : h₂_sub.liftBaseChange R' =
        (h₂.liftBaseChange R').comp ((LinearMap.range d).subtype.baseChange R') := by
      ext z
      rfl
    rw [hcomp, LinearMap.coe_comp, LinearMap.baseChange_eq_lTensor]
    exact isb₂.liftBaseChange_injective.comp hinj_sub
  exact IsBaseChange.of_left_exact_of_surjective R' comm₁ comm₂' isb₁ hinj_h₂
    hex.rangeRestrict hinj d.surjective_rangeRestrict hex' hinj'

end HelperLinearAlgebra

section TwoAffineIdentification

/-- The `R`-linear Mayer–Vietoris difference map `(Γ(M, U) × Γ(M, V)) →ₗ[R] Γ(M, U ⊓ V)` on a
scheme `X` over `Spec R`, typed on the base-module presheaf carriers
`((sectionsBasePresheafFunctor R).obj M).obj (op W)`. -/
def mayerVietorisDifferenceBaseLinear (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (M : X.Modules) (U V : X.Opens) :
    ((((sectionsBasePresheafFunctor R).obj M).obj (op U) : Type u) ×
      (((sectionsBasePresheafFunctor R).obj M).obj (op V) : Type u)) →ₗ[R]
      (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)) : Type u) := by
  let : ∀ W : X.Opens, Algebra R Γ(X, W) := fun W ↦
    ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : ∀ W : X.Opens, Module R Γ(M, W) := fun W ↦ sectionsBaseModule R M W
  have : ∀ W : X.Opens, IsScalarTower R Γ(X, ⊤) Γ(M, W) := isScalarTower_sections R M
  exact (mayerVietorisSectionsDifferenceLinear M U V).restrictScalars R

/-- Evaluating `mayerVietorisDifferenceBaseLinear` on `(s, t)` agrees with
`mayerVietorisSectionsDifference M U V (s, t)`. -/
@[simp]
theorem mayerVietorisDifferenceBaseLinear_apply (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (M : X.Modules) (U V : X.Opens) (s : Γ(M, U)) (t : Γ(M, V)) :
    mayerVietorisDifferenceBaseLinear R M U V (s, t) =
      mayerVietorisSectionsDifference M U V (s, t) :=
  mayerVietorisSectionsDifferenceLinear_apply M U V s t

/-- On a two-open cover `X = U ∪ V` over `Spec R` with `H¹(U, M) = 0` and `H¹(V, M) = 0`, the
cokernel of `mayerVietorisDifferenceBaseLinear R M U V` is `R`-linearly isomorphic to
`H¹(X, M)`. -/
def sectionsQuotientBaseLinearEquivCohomologyOne (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (M : X.Modules) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (hU : Subsingleton (cohomologyOn M 1 U)) (hV : Subsingleton (cohomologyOn M 1 V)) :
    ((((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)) : Type u) ⧸
      LinearMap.range (mayerVietorisDifferenceBaseLinear R M U V)) ≃ₗ[R] Cohomology M 1 := by
  let : ∀ W : X.Opens, Algebra R Γ(X, W) := fun W ↦
    ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : ∀ W : X.Opens, Module R Γ(M, W) := fun W ↦ sectionsBaseModule R M W
  have : ∀ W : X.Opens, IsScalarTower R Γ(X, ⊤) Γ(M, W) := isScalarTower_sections R M
  have := isScalarTower_cohomology R X M 1
  let C₁ := (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)) : Type u)
  let b : C₁ →ₗ[R] Cohomology M 1 :=
    (mayerVietorisBoundaryLinear M U V hUV).restrictScalars R
  have hker : LinearMap.ker b = LinearMap.range (mayerVietorisDifferenceBaseLinear R M U V) := by
    ext s
    exact SetLike.ext_iff.mp (ker_mayerVietorisBoundaryLinear M U V hUV) s
  exact (Submodule.quotEquivOfEq _ _ hker.symm).trans
    (b.quotKerEquivOfSurjective (mayerVietorisBoundaryLinear_surjective M U V hUV hU hV))

/-- `sectionsQuotientBaseLinearEquivCohomologyOne` sends the quotient class of a section `s` on
`U ⊓ V` to `mayerVietorisBoundaryLinear M U V hUV s`. -/
@[simp]
theorem sectionsQuotientBaseLinearEquivCohomologyOne_mk (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (M : X.Modules) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (hU : Subsingleton (cohomologyOn M 1 U)) (hV : Subsingleton (cohomologyOn M 1 V))
    (s : (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)) : Type u)) :
    sectionsQuotientBaseLinearEquivCohomologyOne R M U V hUV hU hV (Submodule.Quotient.mk s) =
      mayerVietorisBoundaryLinear M U V hUV s := by
  rw [sectionsQuotientBaseLinearEquivCohomologyOne, LinearEquiv.trans_apply,
    Submodule.quotEquivOfEq_mk]
  exact LinearMap.quotKerEquivOfSurjective_apply_mk _ _ s

/-- On a two-open cover `X = U ∪ V` over `Spec R`, the kernel of
`mayerVietorisDifferenceBaseLinear R M U V` is `R`-linearly isomorphic to `H⁰(X, M)`. -/
def mayerVietorisKerBaseLinearEquivCohomologyZero (R : Type u) [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (M : X.Modules) (U V : X.Opens) (hUV : U ⊔ V = ⊤) :
    LinearMap.ker (mayerVietorisDifferenceBaseLinear R M U V) ≃ₗ[R] Cohomology M 0 := by
  let : ∀ W : X.Opens, Algebra R Γ(X, W) := fun W ↦
    ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : ∀ W : X.Opens, Module R Γ(M, W) := fun W ↦ sectionsBaseModule R M W
  have : ∀ W : X.Opens, IsScalarTower R Γ(X, ⊤) Γ(M, W) := isScalarTower_sections R M
  have := isScalarTower_cohomology R X M 0
  let rX : Cohomology M 0 →ₗ[R]
      (((sectionsBasePresheafFunctor R).obj M).obj (op U) : Type u) ×
        (((sectionsBasePresheafFunctor R).obj M).obj (op V) : Type u) :=
    ((mayerVietorisSectionsRestrictionLinear M U V).comp
      (cohomologyZeroLinearEquiv M).toLinearMap).restrictScalars R
  have hex : Function.Exact rX (mayerVietorisDifferenceBaseLinear R M U V) :=
    exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv M U V hUV
  have hinj : Function.Injective rX :=
    mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective M U V hUV
  exact ((LinearEquiv.ofInjective rX hinj).trans
    (LinearEquiv.ofEq _ _ hex.linearMap_ker_eq.symm)).symm

/-- Evaluating `(mayerVietorisKerBaseLinearEquivCohomologyZero R M U V hUV).symm` on a cohomology
class `x : H⁰(X, M)` restricts the corresponding global section to `(U, V)`. -/
@[simp]
theorem mayerVietorisKerBaseLinearEquivCohomologyZero_symm_apply_val (R : Type u) [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] (M : X.Modules) (U V : X.Opens) (hUV : U ⊔ V = ⊤)
    (x : Cohomology M 0) :
    ((mayerVietorisKerBaseLinearEquivCohomologyZero R M U V hUV).symm x).1 =
      mayerVietorisSectionsRestrictionLinear M U V (cohomologyZeroLinearEquiv M x) := by
  rw [mayerVietorisKerBaseLinearEquivCohomologyZero, LinearEquiv.symm_symm,
    LinearEquiv.trans_apply]
  rfl

/-- Universal base-change kernel identification on a two-affine cover: for any commutative
`R`-algebra `R'` and pullback square `Y = X ×_{Spec R} Spec R'`, the kernel of the base-changed
Mayer–Vietoris difference `(mayerVietorisDifferenceBaseLinear R M U V).baseChange R'` is
`R'`-linearly isomorphic to `H⁰(Y, g^* M)`. -/
def mayerVietorisKerBaseChangeEquivCohomologyZero {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}}
    [Y.Over (Spec (.of R'))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤) :
    LinearMap.ker ((mayerVietorisDifferenceBaseLinear R M U V).baseChange R') ≃ₗ[R']
      Cohomology ((Scheme.Modules.pullback g).obj M) 0 := by
  let : ∀ W : X.Opens, Algebra R Γ(X, W) := fun W ↦
    ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : ∀ W : X.Opens, Module R Γ(M, W) := fun W ↦ sectionsBaseModule R M W
  have : ∀ W : X.Opens, IsScalarTower R Γ(X, W) Γ(M, W) :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  have : ∀ W : X.Opens, IsScalarTower R Γ(X, ⊤) Γ(M, W) := isScalarTower_sections R M
  let N := (Scheme.Modules.pullback g).obj M
  let : ∀ W' : Y.Opens, Algebra R' Γ(Y, W') := fun W' ↦
    ((Y.baseRingToStructurePresheaf R').app (op W')).hom.toAlgebra
  let : ∀ W' : Y.Opens, Module R' Γ(N, W') := fun W' ↦ sectionsBaseModule R' N W'
  have : ∀ W' : Y.Opens, IsScalarTower R' Γ(Y, W') Γ(N, W') :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  have : ∀ W' : Y.Opens, IsScalarTower R' Γ(Y, ⊤) Γ(N, W') := isScalarTower_sections R' N
  have := isScalarTower_cohomology R' Y N 0
  let : ∀ W' : Y.Opens, Module R Γ(N, W') := fun _ ↦ Module.compHom _ (algebraMap R R')
  have : ∀ W' : Y.Opens, IsScalarTower R R' Γ(N, W') :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  have hUV' : g ⁻¹ᵁ U ⊔ g ⁻¹ᵁ V = ⊤ := by simp [← Scheme.Hom.preimage_sup, hUV]
  let C₀ := (((sectionsBasePresheafFunctor R).obj M).obj (op U) : Type u) ×
    (((sectionsBasePresheafFunctor R).obj M).obj (op V) : Type u)
  let C₁ := (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)) : Type u)
  let N₁ : Type u := Γ(N, g ⁻¹ᵁ U) × Γ(N, g ⁻¹ᵁ V)
  let N₂ : Type u := Γ(N, g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V)
  let σU := g.pullbackSectionsBaseLinear M U H.toCommSq
  let σV := g.pullbackSectionsBaseLinear M V H.toCommSq
  let σUV : C₁ →ₗ[R] N₂ := g.pullbackSectionsBaseLinear M (U ⊓ V) H.toCommSq
  have comm₂ := mayerVietorisSectionsDifferenceLinear_comm_pullbackSections (R' := R') M U V
    σU σV (g.pullbackSectionsBaseLinear M (U ⊓ V) H.toCommSq)
    (g.pullbackSectionsBaseLinear_apply M U H.toCommSq)
    (g.pullbackSectionsBaseLinear_apply M V H.toCommSq)
    (g.pullbackSectionsBaseLinear_apply M (U ⊓ V) H.toCommSq)
  let d : C₀ →ₗ[R] C₁ := mayerVietorisDifferenceBaseLinear R M U V
  let d' : N₁ →ₗ[R'] N₂ :=
    (mayerVietorisSectionsDifferenceLinear N (g ⁻¹ᵁ U) (g ⁻¹ᵁ V)).restrictScalars R'
  let isb₁ : IsBaseChange R' (σU.prodMap σV : C₀ →ₗ[R] N₁) :=
    IsBaseChange.prodMap (S := R') σU σV (g.isBaseChange_pullbackSections M U H hU)
      (g.isBaseChange_pullbackSections M V H hV)
  let isb₂ : IsBaseChange R' σUV :=
    g.isBaseChange_pullbackSections M (U ⊓ V) H hInter
  let e₀ : R' ⊗[R] C₀ ≃ₗ[R'] N₁ := isb₁.equiv
  let e₁ : R' ⊗[R] C₁ ≃ₗ[R'] N₂ := isb₂.equiv
  have hcomm : e₁.toLinearMap.comp (d.baseChange R') = d'.comp e₀.toLinearMap := by
    have he₁ : e₁.toLinearMap = σUV.liftBaseChange R' := by
      refine TensorProduct.AlgebraTensorModule.ext fun r' x ↦ ?_
      exact (isb₂.equiv_tmul r' x).trans (LinearMap.liftBaseChange_tmul R' σUV r' x).symm
    have he₀ : e₀.toLinearMap = (σU.prodMap σV : C₀ →ₗ[R] N₁).liftBaseChange R' := by
      refine TensorProduct.AlgebraTensorModule.ext fun r' x ↦ ?_
      exact (isb₁.equiv_tmul r' x).trans
        (LinearMap.liftBaseChange_tmul R' (σU.prodMap σV : C₀ →ₗ[R] N₁) r' x).symm
    rw [he₁, he₀]
    exact LinearMap.liftBaseChange_comp_baseChange R' comm₂
  have hker_eq : LinearMap.ker (d.baseChange R') = (LinearMap.ker d').comap e₀.toLinearMap := by
    ext z
    rw [LinearMap.mem_ker, Submodule.mem_comap, LinearMap.mem_ker, ← e₁.map_eq_zero_iff]
    change (e₁.toLinearMap.comp (d.baseChange R')) z = 0 ↔ (d'.comp e₀.toLinearMap) z = 0
    rw [hcomm]
  let eKer : LinearMap.ker (d.baseChange R') ≃ₗ[R'] LinearMap.ker d' :=
    (Submodule.equivMapOfInjective e₀.toLinearMap e₀.injective
      (LinearMap.ker (d.baseChange R'))).trans
      (LinearEquiv.ofEq _ _ (by
        rw [hker_eq]
        exact Submodule.map_comap_eq_of_surjective e₀.surjective (LinearMap.ker d')))
  let rY : Cohomology N 0 →ₗ[R'] N₁ :=
    ((mayerVietorisSectionsRestrictionLinear N (g ⁻¹ᵁ U) (g ⁻¹ᵁ V)).comp
      (cohomologyZeroLinearEquiv N).toLinearMap).restrictScalars R'
  have hexY : Function.Exact rY d' :=
    exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv N _ _ hUV'
  have hinjY : Function.Injective rY :=
    mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective N _ _ hUV'
  let eRange : Cohomology N 0 ≃ₗ[R'] LinearMap.ker d' :=
    (LinearEquiv.ofInjective rY hinjY).trans (LinearEquiv.ofEq _ _ hexY.linearMap_ker_eq.symm)
  exact eKer.trans eRange.symm

/-- Universal base-change cokernel identification on a two-affine cover: for any commutative
`R`-algebra `R'` and pullback square `Y = X ×_{Spec R} Spec R'`, the cokernel of
`(mayerVietorisDifferenceBaseLinear R M U V).baseChange R'` is `R'`-linearly isomorphic to
`H¹(Y, g^* M)`. -/
theorem nonempty_mayerVietorisCokerBaseChangeEquivCohomologyOne {R : Type u} [CommRing R]
    {X : Scheme.{u}} [X.Over (Spec (.of R))] {R' : Type u} [CommRing R'] [Algebra R R']
    {Y : Scheme.{u}} [Y.Over (Spec (.of R'))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤) :
    Nonempty
      (((R' ⊗[R] (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)) : Type u)) ⧸
          LinearMap.range ((mayerVietorisDifferenceBaseLinear R M U V).baseChange R')) ≃ₗ[R']
        Cohomology ((Scheme.Modules.pullback g).obj M) 1) := by
  obtain ⟨e₁⟩ := nonempty_linearEquiv_tensor_cohomology_one_pullback H M hU hV hInter hUV
  let eQ := sectionsQuotientBaseLinearEquivCohomologyOne R M U V hUV
    (Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M hU 0)
    (Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M hV 0)
  exact ⟨((mayerVietorisDifferenceBaseLinear R M U V).cokernelBaseChangeEquiv
    (S := R')).symm.trans ((eQ.baseChange R R' _ _).trans e₁)⟩

end TwoAffineIdentification

section FlatH1BaseChange

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]

/-- **Flat-`H¹` base change in degree zero over an arbitrary commutative ring.** Let `X` be a scheme
over `Spec R` covered by two affine opens `U` and `V` whose intersection `U ⊓ V` is affine, and let
`M` be a quasi-coherent `𝒪_X`-module. Suppose `Γ(M, U ⊓ V)` and `H¹(X, M)` are flat `R`-modules
(without assuming `H¹(X, M) = 0`). Then for every commutative `R`-algebra `R'` and pullback square
`Y = X ×_{Spec R} Spec R'`, the canonical map
`cohomologyBaseChange H M 0 : R' ⊗_R H⁰(X, M) →ₗ[R'] H⁰(Y, g^* M)` is bijective. -/
theorem bijective_cohomologyBaseChange_zero_of_flat_cohomology_one
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))]
    [Module.Flat R (Cohomology M 1)] :
    Function.Bijective (cohomologyBaseChange H M 0) := by
  let : ∀ W : X.Opens, Algebra R Γ(X, W) := fun W ↦
    ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : ∀ W : X.Opens, Module R Γ(M, W) := fun W ↦ sectionsBaseModule R M W
  have : ∀ W : X.Opens, IsScalarTower R Γ(X, W) Γ(M, W) :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  have : ∀ W : X.Opens, IsScalarTower R Γ(X, ⊤) Γ(M, W) := isScalarTower_sections R M
  have := isScalarTower_cohomology R X M 0
  let N := (Scheme.Modules.pullback g).obj M
  let : ∀ W' : Y.Opens, Algebra R' Γ(Y, W') := fun W' ↦
    ((Y.baseRingToStructurePresheaf R').app (op W')).hom.toAlgebra
  let : ∀ W' : Y.Opens, Module R' Γ(N, W') := fun W' ↦ sectionsBaseModule R' N W'
  have : ∀ W' : Y.Opens, IsScalarTower R' Γ(Y, W') Γ(N, W') :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  have : ∀ W' : Y.Opens, IsScalarTower R' Γ(Y, ⊤) Γ(N, W') := isScalarTower_sections R' N
  have := isScalarTower_cohomology R' Y N 0
  let : ∀ W' : Y.Opens, Module R Γ(N, W') := fun _ ↦ Module.compHom _ (algebraMap R R')
  have : ∀ W' : Y.Opens, IsScalarTower R R' Γ(N, W') :=
    fun _ ↦ .of_algebraMap_smul fun _ _ ↦ rfl
  let : Module R (Cohomology N 0) := Module.compHom _ (algebraMap R R')
  have : IsScalarTower R R' (Cohomology N 0) := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Flat R Γ(M, U ⊓ V) := ‹_›
  have hUV' : g ⁻¹ᵁ U ⊔ g ⁻¹ᵁ V = ⊤ := by simp [← Scheme.Hom.preimage_sup, hUV]
  let C₀ := (((sectionsBasePresheafFunctor R).obj M).obj (op U) : Type u) ×
    (((sectionsBasePresheafFunctor R).obj M).obj (op V) : Type u)
  let C₁ := (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)) : Type u)
  let N₁ : Type u := Γ(N, g ⁻¹ᵁ U) × Γ(N, g ⁻¹ᵁ V)
  let N₂ : Type u := Γ(N, g ⁻¹ᵁ U ⊓ g ⁻¹ᵁ V)
  let d : C₀ →ₗ[R] C₁ := mayerVietorisDifferenceBaseLinear R M U V
  have : Module.Flat R (C₁ ⧸ LinearMap.range d) :=
    Module.Flat.of_linearEquiv
      (sectionsQuotientBaseLinearEquivCohomologyOne R M U V hUV
        (Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M hU 0)
        (Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M hV 0))
  let h₁ : Cohomology M 0 →ₗ[R] Cohomology N 0 :=
    (LinearMap.liftBaseChangeEquiv R').symm (cohomologyBaseChange H M 0)
  have h₁_apply (x : Cohomology M 0) : h₁ x = g.cohomologyPullback M 0 x := by
    change cohomologyBaseChange H M 0 (1 ⊗ₜ[R] x) = g.cohomologyPullback M 0 x
    rw [cohomologyBaseChange_tmul, one_smul]
  have hlift : h₁.liftBaseChange R' = cohomologyBaseChange H M 0 :=
    (LinearMap.liftBaseChangeEquiv R').apply_symm_apply _
  let σU := g.pullbackSectionsBaseLinear M U H.toCommSq
  let σV := g.pullbackSectionsBaseLinear M V H.toCommSq
  let σUV : C₁ →ₗ[R] N₂ := g.pullbackSectionsBaseLinear M (U ⊓ V) H.toCommSq
  let rX : Cohomology M 0 →ₗ[R] C₀ :=
    ((mayerVietorisSectionsRestrictionLinear M U V).comp
      (cohomologyZeroLinearEquiv M).toLinearMap).restrictScalars R
  let rY : Cohomology N 0 →ₗ[R'] N₁ :=
    ((mayerVietorisSectionsRestrictionLinear N (g ⁻¹ᵁ U) (g ⁻¹ᵁ V)).comp
      (cohomologyZeroLinearEquiv N).toLinearMap).restrictScalars R'
  let d' : N₁ →ₗ[R'] N₂ :=
    (mayerVietorisSectionsDifferenceLinear N (g ⁻¹ᵁ U) (g ⁻¹ᵁ V)).restrictScalars R'
  have comm₁ : (σU.prodMap σV : C₀ →ₗ[R] N₁).comp rX = (rY.restrictScalars R).comp h₁ :=
    mayerVietorisSectionsRestrictionLinear_comm_cohomologyPullback (R' := R') M U V
      σU σV h₁ (g.pullbackSectionsBaseLinear_apply M U H.toCommSq)
      (g.pullbackSectionsBaseLinear_apply M V H.toCommSq) h₁_apply
  have comm₂ : σUV.comp d = (d'.restrictScalars R).comp (σU.prodMap σV : C₀ →ₗ[R] N₁) :=
    mayerVietorisSectionsDifferenceLinear_comm_pullbackSections (R' := R') M U V
      σU σV (g.pullbackSectionsBaseLinear M (U ⊓ V) H.toCommSq)
      (g.pullbackSectionsBaseLinear_apply M U H.toCommSq)
      (g.pullbackSectionsBaseLinear_apply M V H.toCommSq)
      (g.pullbackSectionsBaseLinear_apply M (U ⊓ V) H.toCommSq)
  rw [← hlift]
  exact (isBaseChange_of_left_exact_of_flat_quotient (r := rX) (d := d) (r' := rY) (d' := d')
    (h₀ := h₁) (h₁ := (σU.prodMap σV : C₀ →ₗ[R] N₁)) (h₂ := σUV) comm₁ comm₂
    (IsBaseChange.prodMap (S := R') σU σV (g.isBaseChange_pullbackSections M U H hU)
      (g.isBaseChange_pullbackSections M V H hV))
    (g.isBaseChange_pullbackSections M (U ⊓ V) H hInter)
    (exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv M U V hUV)
    (mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective M U V hUV)
    (exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv N _ _ hUV')
    (mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective N _ _
      hUV')).liftBaseChange_bijective

/-- Bundled `R'`-linear equivalence `R' ⊗_R H⁰(X, M) ≃ₗ[R'] H⁰(Y, g^* M)` when `Γ(M, U ⊓ V)` and
`H¹(X, M)` are flat `R`-modules. -/
def cohomologyBaseChangeZeroLinearEquivOfFlat
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))]
    [Module.Flat R (Cohomology M 1)] :
    R' ⊗[R] Cohomology M 0 ≃ₗ[R'] Cohomology ((Scheme.Modules.pullback g).obj M) 0 :=
  LinearEquiv.ofBijective (cohomologyBaseChange H M 0)
    (bijective_cohomologyBaseChange_zero_of_flat_cohomology_one H M hU hV hInter hUV)

/-- On a pure tensor `r' ⊗ₜ[R] x`, `cohomologyBaseChangeZeroLinearEquivOfFlat` acts as
`r' • g.cohomologyPullback M 0 x`. -/
@[simp]
theorem cohomologyBaseChangeZeroLinearEquivOfFlat_tmul
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))]
    [Module.Flat R (Cohomology M 1)] (r' : R') (x : Cohomology M 0) :
    cohomologyBaseChangeZeroLinearEquivOfFlat H M hU hV hInter hUV (r' ⊗ₜ[R] x) =
      r' • g.cohomologyPullback M 0 x := by
  simp only [cohomologyBaseChangeZeroLinearEquivOfFlat, LinearEquiv.ofBijective_apply,
    cohomologyBaseChange_tmul]

/-- **Flatness of `H⁰(X, M)` when `H¹(X, M)` is flat.** On a two-affine cover `X = U ∪ V` with
`H¹(U, M) = 0` and `H¹(V, M) = 0` (for example for any quasi-coherent `M`), if `Γ(M, U)`, `Γ(M, V)`,
`Γ(M, U ⊓ V)`, and `H¹(X, M)` are flat `R`-modules, then `H⁰(X, M)` is also a flat `R`-module. -/
theorem flat_cohomology_zero_of_flat_cohomology_one (M : X.Modules) [M.IsQuasicoherent]
    {U V : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op U))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op V))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))]
    [Module.Flat R (Cohomology M 1)] :
    Module.Flat R (Cohomology M 0) := by
  let : ∀ W : X.Opens, Algebra R Γ(X, W) := fun W ↦
    ((X.baseRingToStructurePresheaf R).app (op W)).hom.toAlgebra
  let : ∀ W : X.Opens, Module R Γ(M, W) := fun W ↦ sectionsBaseModule R M W
  have : ∀ W : X.Opens, IsScalarTower R Γ(X, ⊤) Γ(M, W) := isScalarTower_sections R M
  have := isScalarTower_cohomology R X M 0
  have : Module.Flat R Γ(M, U) :=
    ‹Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op U))›
  have : Module.Flat R Γ(M, V) :=
    ‹Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op V))›
  have : Module.Flat R Γ(M, U ⊓ V) :=
    ‹Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))›
  let d := mayerVietorisDifferenceBaseLinear R M U V
  have : Module.Flat R
      ((((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)) : Type u) ⧸
        LinearMap.range d) :=
    Module.Flat.of_linearEquiv
      (sectionsQuotientBaseLinearEquivCohomologyOne R M U V hUV
        (Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M hU 0)
        (Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M hV 0))
  have : Module.Flat R (LinearMap.range d) :=
    Function.Exact.flat_left_of_injective_of_surjective
      (LinearMap.exact_subtype_mkQ (LinearMap.range d))
      (LinearMap.range d).injective_subtype (LinearMap.range d).mkQ_surjective
  have : Module.Flat R
      ((((sectionsBasePresheafFunctor R).obj M).obj (op U) : Type u) ×
        (((sectionsBasePresheafFunctor R).obj M).obj (op V) : Type u)) :=
    inferInstance
  exact Function.Exact.flat_left_of_injective_of_surjective
    (f := (((mayerVietorisSectionsRestrictionLinear M U V).comp
      (cohomologyZeroLinearEquiv M).toLinearMap).restrictScalars R :
      Cohomology M 0 →ₗ[R]
        (((sectionsBasePresheafFunctor R).obj M).obj (op U) : Type u) ×
          (((sectionsBasePresheafFunctor R).obj M).obj (op V) : Type u)))
    (g := d.rangeRestrict)
    (exact_mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv M U V
      hUV).rangeRestrict
    (mayerVietorisSectionsRestrictionLinear_comp_cohomologyZeroLinearEquiv_injective M U V hUV)
    d.surjective_rangeRestrict

/-- When `Γ(M, U ⊓ V)` and `H¹(X, M)` are flat over `R`, the dimension of `H⁰` on any schematic
fibre `Y = X ×_R κ(p)` equals `dim_{κ(p)} (κ(p) ⊗_R H⁰(X, M))`. -/
theorem finrank_cohomology_zero_pullback_eq_finrank_fiber_of_flat (p : PrimeSpectrum R)
    {Y : Scheme.{u}} [Y.Over (Spec (.of p.asIdeal.ResidueField))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of p.asIdeal.ResidueField)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
    (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))]
    [Module.Flat R (Cohomology M 1)] :
    Module.finrank p.asIdeal.ResidueField (Cohomology ((Scheme.Modules.pullback g).obj M) 0) =
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (Cohomology M 0)) :=
  (cohomologyBaseChangeZeroLinearEquivOfFlat H M hU hV hInter hUV).finrank_eq.symm

end FlatH1BaseChange

end TauCeti.AlgebraicGeometry

end
