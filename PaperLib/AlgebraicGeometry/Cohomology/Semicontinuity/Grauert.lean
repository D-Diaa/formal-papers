module

public import Mathlib.Algebra.DualNumber
public import Mathlib.Topology.Semicontinuity.Defs
public import TauCeti.AlgebraicGeometry.Cohomology.FlatBaseChange
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveLine
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.Basic

import PaperLib.AlgebraicGeometry.Cohomology.Semicontinuity.MayerVietoris
import Mathlib.RingTheory.Ideal.Pure
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveLine.NegativeTwist
import TauCeti.AlgebraicGeometry.Cohomology.ProjectiveSpace.TwistingSheaf
import TauCeti.AlgebraicGeometry.Cohomology.Semicontinuity
import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.TwistingSheaf.LocalTriviality
import TauCeti.RingTheory.Flat.Pi
import TauCeti.RingTheory.Flat.Reduced
import TauCeti.RingTheory.Flat.TwoTermComplex

/-!
# Fibrewise Euler Characteristics, Semicontinuity of `h⁰`, and Grauert's Theorem

This module builds on `PaperLib.AlgebraicGeometry.Cohomology.Semicontinuity.MayerVietoris` to
establish fibrewise cohomology finiteness, local constancy of the fibrewise Euler characteristic
`χ_{≤ 2}`, upper semicontinuity of `h⁰`, Grauert's four-way `TFAE` theorem over reduced Noetherian
bases, non-reduced Artinian sharpness over `ℚ[ε]`, and an active `H¹ ≠ 0` witness on `ℙ¹_{ℚ[X]}`.

## Main declarations

* `TauCeti.AlgebraicGeometry.subsingleton_cohomology_pullback_of_two_le`,
  `TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_one_pullback_of_two_affine`,
  `TauCeti.AlgebraicGeometry.finiteDimensional_cohomology_zero_pullback_of_two_affine`
* `TauCeti.AlgebraicGeometry.isLocallyConstant_finrank_cohomology_zero_sub_one_fiber`,
  `TauCeti.AlgebraicGeometry.isLocallyConstant_eulerCharBelow_two_fiber`,
  `TauCeti.AlgebraicGeometry.upperSemicontinuous_finrank_cohomology_zero_fiber`,
  `TauCeti.AlgebraicGeometry.isLocallyConstant_finrank_cohomology_zero_fiber_iff_one`
* `TauCeti.AlgebraicGeometry.grauert_flat_and_projective_of_isLocallyConstant_one`,
  `TauCeti.AlgebraicGeometry.grauert_bijective_cohomologyBaseChange_zero_of_isLocallyConstant_one`,
  `TauCeti.AlgebraicGeometry.grauert_bijective_cohomologyBaseChange_zero_of_isLocallyConstant_zero`,
  `TauCeti.AlgebraicGeometry.grauert_two_affine_tfae`
* `DualNumber.subsingleton_primeSpectrum_rat`,
  `DualNumber.isLocallyConstant_finrank_fiber_quotient_eps_rat`,
  `DualNumber.not_flat_quotient_span_eps_rat`
* `TauCeti.AlgebraicGeometry.projectiveLine.nontrivial_primeSpectrum_ratPoly`,
  `TauCeti.AlgebraicGeometry.projectiveLine.grauert_witness_twistingSheaf_neg_two_ratPoly`
-/

public section

noncomputable section

open CategoryTheory Limits AlgebraicGeometry Opposite TensorProduct
open Module Polynomial
open AlgebraicGeometry.Scheme.Modules
open TauCeti.AlgebraicGeometry TauCeti.AlgebraicGeometry.Scheme.Modules

/-! ### 1. Fibrewise Euler constancy, semicontinuity of `h⁰`, and Grauert's theorem -/

namespace TauCeti.AlgebraicGeometry

universe u

section DifferenceFinitenessHelpers

private lemma flat_difference_domain_aux {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (M : X.Modules) (U V : X.Opens)
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op U))]
    [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op V))] :
    Module.Flat R
      ((((sectionsBasePresheafFunctor R).obj M).obj (op U) : Type u) ×
        (((sectionsBasePresheafFunctor R).obj M).obj (op V) : Type u)) :=
  inferInstance

private lemma finite_ker_difference_aux {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (M : X.Modules) {U V : X.Opens} (hUV : U ⊔ V = ⊤)
    [Module.Finite R (Cohomology M 0)] :
    Module.Finite R (LinearMap.ker (mayerVietorisDifferenceBaseLinear R M U V)) :=
  Module.Finite.equiv (mayerVietorisKerBaseLinearEquivCohomologyZero R M U V hUV).symm

private lemma finite_coker_difference_aux {R : Type u} [CommRing R] {X : Scheme.{u}}
    [X.Over (Spec (.of R))] (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens}
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hUV : U ⊔ V = ⊤)
    [Module.Finite R (Cohomology M 1)] :
    Module.Finite R
      ((((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)) : Type u) ⧸
        LinearMap.range (mayerVietorisDifferenceBaseLinear R M U V)) :=
  Module.Finite.equiv
    (sectionsQuotientBaseLinearEquivCohomologyOne R M U V hUV
      (Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M hU 0)
      (Scheme.Modules.subsingleton_cohomologyOn_succ_of_isAffineOpen M hV 0)).symm

end DifferenceFinitenessHelpers

section SemicontinuityAndGrauert

variable {R : Type u} [CommRing R] {X : Scheme.{u}} [X.Over (Spec (.of R))]
  (M : X.Modules) [M.IsQuasicoherent] {U V : X.Opens}
  (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hInter : IsAffineOpen (U ⊓ V)) (hUV : U ⊔ V = ⊤)

include hU hV hInter hUV in
/-- On any pullback square `Y = X ×_{Spec R} Spec R'` of a scheme `X` covered by two affine opens
`U, V` with affine intersection, all cohomology groups `H^q(Y, g^* M)` vanish for `q ≥ 2`. -/
theorem subsingleton_cohomology_pullback_of_two_le
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R'))))
    {q : ℕ} (hq : 2 ≤ q) :
    Subsingleton (Cohomology ((Scheme.Modules.pullback g).obj M) q) := by
  have : IsAffineHom g := MorphismProperty.of_isPullback H.flip inferInstance
  have hUV' : g ⁻¹ᵁ U ⊔ g ⁻¹ᵁ V = ⊤ := by
    rw [← Scheme.Hom.preimage_sup, hUV, Scheme.Hom.preimage_top]
  exact Scheme.Modules.subsingleton_cohomology_of_two_le_of_isAffineOpen
    ((Scheme.Modules.pullback g).obj M) (hU.preimage g) (hV.preimage g) (hInter.preimage g)
    hUV' q hq

include hU hV hInter hUV in
/-- On any schematic fibre `Y = X ×_R κ(p)` of a two-affine cover over `Spec R`, if `H¹(X, M)` is a
finitely generated `R`-module, then `H¹(Y, g^* M)` is finite-dimensional over `κ(p)`. -/
theorem finiteDimensional_cohomology_one_pullback_of_two_affine (p : PrimeSpectrum R)
    {Y : Scheme.{u}} [Y.Over (Spec (.of p.asIdeal.ResidueField))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of p.asIdeal.ResidueField)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
    [Module.Finite R (Cohomology M 1)] :
    FiniteDimensional p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback g).obj M) 1) := by
  obtain ⟨e⟩ := nonempty_linearEquiv_tensor_cohomology_one_pullback H M hU hV hInter hUV
  exact Module.Finite.equiv e

section NoetherianFamily

variable [IsNoetherianRing R]
  [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op U))]
  [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op V))]
  [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))]
  [Module.Finite R (Cohomology M 0)] [Module.Finite R (Cohomology M 1)]

include hU hV hInter hUV in
/-- Over a Noetherian ring `R`, when `Γ(M, U)`, `Γ(M, V)`, and `Γ(M, U ⊓ V)` are flat `R`-modules
and `H⁰(X, M)` and `H¹(X, M)` are finite `R`-modules, `H⁰(Y, g^* M)` is finite-dimensional over
`κ(p)` on every schematic fibre `Y = X ×_R κ(p)` (ensuring `eulerCharBelow` has no infinite-rank
totalized default). -/
theorem finiteDimensional_cohomology_zero_pullback_of_two_affine (p : PrimeSpectrum R)
    {Y : Scheme.{u}} [Y.Over (Spec (.of p.asIdeal.ResidueField))] {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of p.asIdeal.ResidueField)) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField)))) :
    FiniteDimensional p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback g).obj M) 0) := by
  have := flat_difference_domain_aux (R := R) M U V
  have := finite_ker_difference_aux (R := R) M hUV
  have := finite_coker_difference_aux (R := R) M hU hV hUV
  obtain ⟨b, K, π, _, _, _, _, hBC⟩ :=
    (mayerVietorisDifferenceBaseLinear R M U V).exists_finite_projective_universal_ker_coker_equiv
  obtain ⟨eKer⟩ := (hBC p.asIdeal.ResidueField).1
  have : FiniteDimensional p.asIdeal.ResidueField
      (LinearMap.ker (π.baseChange p.asIdeal.ResidueField)) := inferInstance
  exact Module.Finite.equiv
    (eKer.trans (mayerVietorisKerBaseChangeEquivCohomologyZero H M hU hV hInter hUV))

include hU hV hInter hUV in
/-- **Local constancy of the fibrewise Euler characteristic (`h⁰ - h¹` form).** Over a Noetherian
base `R` under flat chart/overlap sections and finite `H⁰(X, M)` and `H¹(X, M)`, the difference
`p ↦ dim_{κ(p)} H⁰(X_p, M_p) - dim_{κ(p)} H¹(X_p, M_p)` is locally constant on `Spec R`. -/
theorem isLocallyConstant_finrank_cohomology_zero_sub_one_fiber :
    IsLocallyConstant fun p : PrimeSpectrum R ↦
      (Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0) : ℤ) -
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1) := by
  have := flat_difference_domain_aux (R := R) M U V
  have := finite_ker_difference_aux (R := R) M hUV
  have := finite_coker_difference_aux (R := R) M hU hV hUV
  let d := mayerVietorisDifferenceBaseLinear R M U V
  have hlc := d.isLocallyConstant_finrank_ker_baseChange_sub_finrank
  have heq : (fun p : PrimeSpectrum R ↦
      (Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0) : ℤ) -
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1)) =
      fun p : PrimeSpectrum R ↦
        (Module.finrank p.asIdeal.ResidueField
          (LinearMap.ker (d.baseChange p.asIdeal.ResidueField)) : ℤ) -
        Module.finrank p.asIdeal.ResidueField
          ((p.asIdeal.ResidueField ⊗[R]
              (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)) : Type u)) ⧸
            LinearMap.range (d.baseChange p.asIdeal.ResidueField)) := by
    funext p
    have H : IsPullback
        (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
        (pullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) ↘
            Spec (.of p.asIdeal.ResidueField))
        (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) :=
      IsPullback.of_hasPullback _ _
    have h0 := (mayerVietorisKerBaseChangeEquivCohomologyZero H M hU hV hInter hUV).finrank_eq
    obtain ⟨e1⟩ := nonempty_mayerVietorisCokerBaseChangeEquivCohomologyOne H M hU hV hInter hUV
    rw [h0, e1.finrank_eq]
  rwa [heq]

include hU hV hInter hUV in
/-- **Local constancy of the fibrewise Euler characteristic `χ_{≤ 2}(X_p, M_p)`.** Under the
hypotheses of `isLocallyConstant_finrank_cohomology_zero_sub_one_fiber`, the function
`p ↦ eulerCharBelow κ(p) X_p M_p 2` is locally constant on `Spec R`. -/
theorem isLocallyConstant_eulerCharBelow_two_fiber :
    IsLocallyConstant fun p : PrimeSpectrum R ↦
      eulerCharBelow p.asIdeal.ResidueField
        (pullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
        ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 2 := by
  have hlc := isLocallyConstant_finrank_cohomology_zero_sub_one_fiber (R := R) M hU hV hInter hUV
  have heq : (fun p : PrimeSpectrum R ↦
      eulerCharBelow p.asIdeal.ResidueField
        (pullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
        ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 2) =
      fun p : PrimeSpectrum R ↦
        (Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0) : ℤ) -
        Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1) := by
    funext p
    exact eulerCharBelow_two p.asIdeal.ResidueField _
  rwa [heq]

include hU hV hInter hUV in
/-- **Upper semicontinuity of `h⁰` on the fibres.** Over a Noetherian ring `R`, when `Γ(M, U)`,
`Γ(M, V)`, and `Γ(M, U ⊓ V)` are flat `R`-modules and `H⁰(X, M)` and `H¹(X, M)` are finite
`R`-modules, `p ↦ dim_{κ(p)} H⁰(X_p, M_p)` is upper semicontinuous on `Spec R`. -/
theorem upperSemicontinuous_finrank_cohomology_zero_fiber :
    UpperSemicontinuous fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0) := by
  have := flat_difference_domain_aux (R := R) M U V
  have := finite_ker_difference_aux (R := R) M hUV
  have := finite_coker_difference_aux (R := R) M hU hV hUV
  let d := mayerVietorisDifferenceBaseLinear R M U V
  have husc := d.upperSemicontinuous_finrank_ker_baseChange
  have heq : (fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0)) =
      fun p : PrimeSpectrum R ↦
        Module.finrank p.asIdeal.ResidueField
          (LinearMap.ker (d.baseChange p.asIdeal.ResidueField)) := by
    funext p
    have H : IsPullback
        (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))
        (pullback (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) ↘
            Spec (.of p.asIdeal.ResidueField))
        (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))) :=
      IsPullback.of_hasPullback _ _
    exact (mayerVietorisKerBaseChangeEquivCohomologyZero H M hU hV hInter hUV).finrank_eq.symm
  rwa [heq]

include hU hV hInter hUV in
/-- Because `h⁰(p) - h¹(p)` is locally constant on `Spec R`, `p ↦ h⁰(p)` is locally constant on
`Spec R` if and only if `p ↦ h¹(p)` is locally constant on `Spec R`. -/
theorem isLocallyConstant_finrank_cohomology_zero_fiber_iff_one :
    IsLocallyConstant (fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0)) ↔
    IsLocallyConstant (fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1)) := by
  have hchi := isLocallyConstant_finrank_cohomology_zero_sub_one_fiber (R := R) M hU hV hInter hUV
  let h0 : PrimeSpectrum R → ℕ := fun p ↦
    Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0)
  let h1 : PrimeSpectrum R → ℕ := fun p ↦
    Module.finrank p.asIdeal.ResidueField
      (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
        (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1)
  constructor
  · intro hh0
    have h1_int : IsLocallyConstant (fun p ↦ (h1 p : ℤ)) := by
      have heq : (fun p ↦ (h1 p : ℤ)) =
          fun p ↦ (h0 p : ℤ) - ((h0 p : ℤ) - (h1 p : ℤ)) := by ext p; ring
      rw [heq]
      exact (hh0.comp ((↑) : ℕ → ℤ)).sub hchi
    exact (IsLocallyConstant.iff_exists_open h1).mpr fun x ↦ by
      obtain ⟨W, hWo, hxW, hW⟩ := (IsLocallyConstant.iff_exists_open _).mp h1_int x
      exact ⟨W, hWo, hxW, fun y hy ↦ Nat.cast_injective (hW y hy)⟩
  · intro hh1
    have h0_int : IsLocallyConstant (fun p ↦ (h0 p : ℤ)) := by
      have heq : (fun p ↦ (h0 p : ℤ)) =
          fun p ↦ ((h0 p : ℤ) - (h1 p : ℤ)) + (h1 p : ℤ) := by ext p; ring
      rw [heq]
      exact hchi.add (hh1.comp ((↑) : ℕ → ℤ))
    exact (IsLocallyConstant.iff_exists_open h0).mpr fun x ↦ by
      obtain ⟨W, hWo, hxW, hW⟩ := (IsLocallyConstant.iff_exists_open _).mp h0_int x
      exact ⟨W, hWo, hxW, fun y hy ↦ Nat.cast_injective (hW y hy)⟩

end NoetherianFamily

section GrauertReduced

variable [IsReduced R] [IsNoetherianRing R]
  [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op U))]
  [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op V))]
  [Module.Flat R (((sectionsBasePresheafFunctor R).obj M).obj (op (U ⊓ V)))]
  [Module.Finite R (Cohomology M 0)] [Module.Finite R (Cohomology M 1)]

include hU hV hInter hUV in
/-- **Grauert's theorem on a two-affine cover (projectivity and flatness of `H⁰` and `H¹`).** Over a
reduced Noetherian commutative ring `R`, if `Γ(M, U)`, `Γ(M, V)`, and `Γ(M, U ⊓ V)` are flat
`R`-modules, `H⁰(X, M)` and `H¹(X, M)` are finite `R`-modules, and `p ↦ dim_{κ(p)} H¹(X_p, M_p)` is
locally constant on `Spec R`, then both `H⁰(X, M)` and `H¹(X, M)` are flat and projective
`R`-modules. -/
theorem grauert_flat_and_projective_of_isLocallyConstant_one
    (hlc : IsLocallyConstant fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1)) :
    Module.Flat R (Cohomology M 1) ∧ Module.Projective R (Cohomology M 1) ∧
      Module.Flat R (Cohomology M 0) ∧ Module.Projective R (Cohomology M 0) := by
  have hlc_fib : IsLocallyConstant fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (Cohomology M 1)) := by
    have heq : (fun p : PrimeSpectrum R ↦
        Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (Cohomology M 1))) =
        fun p : PrimeSpectrum R ↦
          Module.finrank p.asIdeal.ResidueField
            (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
              (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1) := by
      funext p
      exact (finrank_cohomology_one_pullback_eq_finrank_fiber M hU hV hInter hUV p
        (IsPullback.of_hasPullback _ _)).symm
    rwa [heq]
  have hfp1 : Module.FinitePresentation R (Cohomology M 1) :=
    Module.finitePresentation_of_finite R (Cohomology M 1)
  have hfp0 : Module.FinitePresentation R (Cohomology M 0) :=
    Module.finitePresentation_of_finite R (Cohomology M 0)
  have hflat1 : Module.Flat R (Cohomology M 1) :=
    Module.flat_of_isLocallyConstant_finrank_fiber (Cohomology M 1) hlc_fib
  have hproj1 : Module.Projective R (Cohomology M 1) :=
    Module.Flat.projective_of_finitePresentation
  have hflat0 : Module.Flat R (Cohomology M 0) :=
    flat_cohomology_zero_of_flat_cohomology_one (R := R) M hU hV hUV
  have hproj0 : Module.Projective R (Cohomology M 0) :=
    Module.Flat.projective_of_finitePresentation
  exact ⟨hflat1, hproj1, hflat0, hproj0⟩

include hU hV hInter hUV in
/-- **Grauert's base-change theorem in degree zero (from local constancy of `h¹`).** Under the
hypotheses of `grauert_flat_and_projective_of_isLocallyConstant_one`, for every commutative
`R`-algebra `R'` and pullback square `Y = X ×_{Spec R} Spec R'`, the canonical degree-`0`
base-change map `cohomologyBaseChange H M 0 : R' ⊗_R H⁰(X, M) →ₗ[R'] H⁰(Y, g^* M)` is bijective. -/
theorem grauert_bijective_cohomologyBaseChange_zero_of_isLocallyConstant_one
    (hlc : IsLocallyConstant fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1))
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Function.Bijective (cohomologyBaseChange H M 0) := by
  obtain ⟨_, _, _, _⟩ :=
    grauert_flat_and_projective_of_isLocallyConstant_one (R := R) M hU hV hInter hUV hlc
  exact bijective_cohomologyBaseChange_zero_of_flat_cohomology_one H M hU hV hInter hUV

include hU hV hInter hUV in
/-- **Grauert's base-change theorem in degree zero (from local constancy of `h⁰`).** Over a reduced
Noetherian base `R` under the same flatness and finiteness hypotheses, if
`p ↦ dim_{κ(p)} H⁰(X_p, M_p)` is locally constant on `Spec R`, then `cohomologyBaseChange H M 0` is
bijective for every commutative `R`-algebra `R'`. -/
theorem grauert_bijective_cohomologyBaseChange_zero_of_isLocallyConstant_zero
    (hlc₀ : IsLocallyConstant fun p : PrimeSpectrum R ↦
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
          (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0))
    {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
    {g : Y ⟶ X}
    (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
      (Spec.map (CommRingCat.ofHom (algebraMap R R')))) :
    Function.Bijective (cohomologyBaseChange H M 0) :=
  grauert_bijective_cohomologyBaseChange_zero_of_isLocallyConstant_one (R := R) M hU hV hInter hUV
    ((isLocallyConstant_finrank_cohomology_zero_fiber_iff_one (R := R) M hU hV hInter hUV).mp
      hlc₀) H

include hU hV hInter hUV in
/-- **Full Grauert equivalence on a reduced Noetherian two-affine family.** Under flat chart/overlap
sections and finite `H⁰(X, M)` and `H¹(X, M)` over a reduced Noetherian commutative ring `R`, the
following four conditions are equivalent:
1. `p ↦ dim_{κ(p)} H⁰(X_p, M_p)` is locally constant on `Spec R`;
2. `p ↦ dim_{κ(p)} H¹(X_p, M_p)` is locally constant on `Spec R`;
3. `H¹(X, M)` is a flat `R`-module;
4. both `H⁰(X, M)` and `H¹(X, M)` are projective `R`-modules and `cohomologyBaseChange H M 0` is
   bijective for every commutative `R`-algebra `R'` and pullback square `H`. -/
theorem grauert_two_affine_tfae :
    List.TFAE
      [IsLocallyConstant (fun p : PrimeSpectrum R ↦
         Module.finrank p.asIdeal.ResidueField
           (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
             (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 0)),
       IsLocallyConstant (fun p : PrimeSpectrum R ↦
         Module.finrank p.asIdeal.ResidueField
           (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
             (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1)),
       Module.Flat R (Cohomology M 1),
       Module.Projective R (Cohomology M 0) ∧ Module.Projective R (Cohomology M 1) ∧
         ∀ {R' : Type u} [CommRing R'] [Algebra R R'] {Y : Scheme.{u}} [Y.Over (Spec (.of R'))]
           {g : Y ⟶ X}
           (H : IsPullback g (Y ↘ Spec (.of R')) (X ↘ Spec (.of R))
             (Spec.map (CommRingCat.ofHom (algebraMap R R')))),
           Function.Bijective (cohomologyBaseChange H M 0)] := by
  tfae_have 1 ↔ 2 :=
    isLocallyConstant_finrank_cohomology_zero_fiber_iff_one (R := R) M hU hV hInter hUV
  tfae_have 2 → 4 := fun hlc ↦ by
    obtain ⟨_, hproj1, _, hproj0⟩ :=
      grauert_flat_and_projective_of_isLocallyConstant_one (R := R) M hU hV hInter hUV hlc
    exact ⟨hproj0, hproj1, fun H ↦
      bijective_cohomologyBaseChange_zero_of_flat_cohomology_one H M hU hV hInter hUV⟩
  tfae_have 4 → 3 := by
    rintro ⟨_, hproj1, _⟩
    exact @Module.Flat.of_projective R (Cohomology M 1) _ _ _ hproj1
  tfae_have 3 → 2 := fun hflat1 ↦ by
    have hfp1 : Module.FinitePresentation R (Cohomology M 1) :=
      Module.finitePresentation_of_finite R (Cohomology M 1)
    have hlc_fib := Module.isLocallyConstant_finrank_fiber_of_flat R (Cohomology M 1)
    have heq : (fun p : PrimeSpectrum R ↦
        Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (X ↘ Spec (.of R))
            (Spec.map (CommRingCat.ofHom (algebraMap R p.asIdeal.ResidueField))))).obj M) 1)) =
        fun p : PrimeSpectrum R ↦
          Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (Cohomology M 1)) := by
      funext p
      exact finrank_cohomology_one_pullback_eq_finrank_fiber M hU hV hInter hUV p
        (IsPullback.of_hasPullback _ _)
    rwa [heq]
  tfae_finish

end GrauertReduced

end SemicontinuityAndGrauert

end TauCeti.AlgebraicGeometry

/-! ### 2. Non-reduced Artinian sharpness over `ℚ[ε]` and active `ℙ¹_{ℚ[T]}` witness -/

namespace DualNumber

open TrivSqZeroExt

/-- The prime spectrum of the Artinian dual-number ring `ℚ[ε]` is a subsingleton (with `(ε)` as its
unique prime ideal). -/
instance subsingleton_primeSpectrum_rat : Subsingleton (PrimeSpectrum (DualNumber ℚ)) := by
  refine ⟨fun p q ↦ PrimeSpectrum.ext ?_⟩
  ext z
  have hz : z = inl z.fst + inl z.snd * (eps : DualNumber ℚ) := by
    conv_lhs => rw [← TrivSqZeroExt.inl_fst_add_inr_snd_eq z]
    rw [DualNumber.inr_eq_smul_eps, ← TrivSqZeroExt.inl_mul_eq_smul]
  have heps (P : PrimeSpectrum (DualNumber ℚ)) : (eps : DualNumber ℚ) ∈ P.asIdeal :=
    P.isPrime.mem_of_pow_mem 2 (by simp)
  have hmem (P : PrimeSpectrum (DualNumber ℚ)) : z ∈ P.asIdeal ↔ z.fst = 0 := by
    refine ⟨fun hzp ↦ ?_, fun h0 ↦ ?_⟩
    · by_contra h0
      have hu : IsUnit (inl z.fst : DualNumber ℚ) := isUnit_inl_iff.mpr (IsUnit.mk0 z.fst h0)
      have hinl : (inl z.fst : DualNumber ℚ) ∈ P.asIdeal := by
        have hsub : inl z.fst = z - inl z.snd * (eps : DualNumber ℚ) := by
          linear_combination hz.symm
        rw [hsub]
        exact P.asIdeal.sub_mem hzp (P.asIdeal.mul_mem_left _ (heps P))
      exact P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ hinl hu)
    · rw [hz, h0, inl_zero, zero_add]
      exact P.asIdeal.mul_mem_left _ (heps P)
  rw [hmem p, hmem q]

/-- Because `Spec ℚ[ε]` is a singleton, the fibre-dimension function of the finitely generated
`ℚ[ε]`-module `ℚ[ε] ⧸ (ε)` is locally constant on `Spec ℚ[ε]`. -/
theorem isLocallyConstant_finrank_fiber_quotient_eps_rat :
    IsLocallyConstant fun p : PrimeSpectrum (DualNumber ℚ) ↦
      Module.finrank p.asIdeal.ResidueField
        (p.asIdeal.Fiber (DualNumber ℚ ⧸ Ideal.span {(eps : DualNumber ℚ)})) :=
  IsLocallyConstant.of_constant _ fun p q ↦ by cases Subsingleton.elim p q; rfl

/-- **Sharpness of reducedness in Grauert's criterion**: over the non-reduced Artinian Noetherian
ring `ℚ[ε]`, the cyclic finitely presented module `ℚ[ε] ⧸ (ε)` has locally constant fibre dimension
on `Spec ℚ[ε]` yet is **not** flat over `ℚ[ε]`. -/
theorem not_flat_quotient_span_eps_rat :
    ¬ Module.Flat (DualNumber ℚ) (DualNumber ℚ ⧸ Ideal.span {(eps : DualNumber ℚ)}) := by
  intro hflat
  have hpure : (Ideal.span {(eps : DualNumber ℚ)}).Pure := hflat
  have hidem := Ideal.isIdempotentElem_of_pure (Ideal.span {(eps : DualNumber ℚ)})
  change Ideal.span {(eps : DualNumber ℚ)} * Ideal.span {(eps : DualNumber ℚ)} =
    Ideal.span {(eps : DualNumber ℚ)} at hidem
  rw [Ideal.span_singleton_mul_span_singleton, eps_mul_eps,
    Ideal.span_singleton_eq_bot.mpr rfl] at hidem
  have heps : (eps : DualNumber ℚ) ∈ (⊥ : Ideal (DualNumber ℚ)) :=
    hidem ▸ Ideal.mem_span_singleton_self _
  exact DualNumber.eps_ne_zero (R := ℚ) (Ideal.mem_bot.mp heps)

end DualNumber

namespace TauCeti.AlgebraicGeometry.projectiveLine

section RatPolyWitness

local notation "R₀" => Polynomial ℚ
local notation "𝒜₀" => TauCeti.SymmetricAlgebra.homogeneousSubmodule R₀ (Fin 2 → R₀)

private lemma flat_awayι_over_ratPoly (i : Fin 2) :
    Flat (awayι R₀ i ≫ (projectiveLine R₀ ↘ Spec (.of R₀))) := by
  have hflat : Module.Flat R₀ (HomogeneousLocalization.Away 𝒜₀ (coord R₀ i)) :=
    Module.Flat.of_linearEquiv (awayEquivPolynomial R₀ i).toLinearEquiv
  rw [awayι_over, Flat.SpecMap_iff, CommRingCat.hom_ofHom, RingHom.flat_algebraMap_iff]
  exact hflat

private lemma flat_projLine_over_ratPoly : Flat (projectiveLine R₀ ↘ Spec (.of R₀)) := by
  let 𝒰 : (projectiveLine R₀).OpenCover :=
    Scheme.Cover.mkOfCovers (Fin 2) _ (awayι R₀) (exists_eq_awayι R₀)
  have (i : 𝒰.I₀) : IsAffine (𝒰.X i) := inferInstanceAs (IsAffine (Spec _))
  exact HasRingHomProperty.of_source_openCover (P := @Flat) 𝒰 fun i ↦
    (HasRingHomProperty.iff_of_isAffine (P := @Flat)).mp (flat_awayι_over_ratPoly i)

private lemma flat_twistingSheaf_sections_ratPoly (n : ℤ) (i : Fin 2)
    (W : (projectiveLine R₀).Opens) (hW : IsAffineOpen W)
    (hle : W ≤ Proj.basicOpen 𝒜₀ (coord R₀ i)) :
    Module.Flat R₀ (((sectionsBasePresheafFunctor R₀).obj (Proj.twistingSheaf 𝒜₀ n)).obj
      (op W)) := by
  let X := projectiveLine R₀
  let : Algebra R₀ Γ(X, W) := ((X.baseRingToStructurePresheaf R₀).app (op W)).hom.toAlgebra
  let : Module R₀ Γ(Proj.twistingSheaf 𝒜₀ n, W) :=
    sectionsBaseModule R₀ (Proj.twistingSheaf 𝒜₀ n) W
  have : IsScalarTower R₀ Γ(X, W) Γ(Proj.twistingSheaf 𝒜₀ n, W) :=
    .of_algebraMap_smul fun _ _ ↦ rfl
  have hFlat := flat_projLine_over_ratPoly
  have happ : (((X ↘ Spec (.of R₀)).appLE ⊤ W le_top)).hom.Flat :=
    Scheme.Hom.flat_appLE (X ↘ Spec (.of R₀)) (isAffineOpen_top _) hW le_top
  have hinv_bij := ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R₀)).inv
  have hFlatAlg : RingHom.Flat (((X.baseRingToStructurePresheaf R₀).app (op W)).hom) := by
    rw [Scheme.baseRingToStructurePresheaf_app_eq_appLE, CommRingCat.hom_comp]
    exact RingHom.Flat.comp (RingHom.Flat.of_bijective hinv_bij) happ
  have : Module.Flat R₀ Γ(X, W) := RingHom.flat_algebraMap_iff.mp hFlatAlg
  let e : Γ(X, W) ≃ₗ[R₀] Γ(Proj.twistingSheaf 𝒜₀ n, W) :=
    (Proj.twistingSheaf.chartSectionsLinearEquiv n (coord R₀ i) (coord_mem R₀ i) W
      hle).restrictScalars R₀
  exact Module.Flat.of_linearEquiv e.symm

/-- `Spec ℚ[X]` has at least two distinct prime ideals (`(0)` and `(X)`), so
`PrimeSpectrum (Polynomial ℚ)` is `Nontrivial`. -/
theorem nontrivial_primeSpectrum_ratPoly : Nontrivial (PrimeSpectrum R₀) := by
  let p0 : PrimeSpectrum R₀ := ⟨⊥, inferInstance⟩
  let pX : PrimeSpectrum R₀ :=
    ⟨Ideal.span {Polynomial.X},
      (Ideal.span_singleton_prime Polynomial.X_ne_zero).mpr Polynomial.prime_X⟩
  refine ⟨⟨p0, pX, fun h ↦ ?_⟩⟩
  have hId : (⊥ : Ideal R₀) = Ideal.span {Polynomial.X} := congrArg PrimeSpectrum.asIdeal h
  have hmem : (Polynomial.X : R₀) ∈ (⊥ : Ideal R₀) := by
    rw [hId]
    exact Ideal.mem_span_singleton_self Polynomial.X
  exact Polynomial.X_ne_zero (Ideal.mem_bot.mp hmem)

/-- **Active geometric `[Nontrivial]` witness for flat-`H¹` and Grauert base change on
`ℙ¹_{ℚ[X]}`:** over the reduced Noetherian polynomial ring `R₀ = ℚ[X]` (whose prime spectrum is
nontrivial), the twisting sheaf `𝒪(-2)` on `ℙ¹_{R₀}` has nontrivial free rank-`1` first cohomology
`H¹(ℙ¹_{R₀}, 𝒪(-2))`, constant fibrewise Euler characteristic `χ_{≤ 2} = -1`, flat sections on
`D₊(X₀)`, `D₊(X₁)`, and `D₊(X₀) ⊓ D₊(X₁)`, and projective `H⁰` and `H¹`. -/
theorem grauert_witness_twistingSheaf_neg_two_ratPoly :
    let U₀ := Proj.basicOpen 𝒜₀ (coord R₀ 0)
    let U₁ := Proj.basicOpen 𝒜₀ (coord R₀ 1)
    let M := Proj.twistingSheaf 𝒜₀ (-2)
    Nontrivial (PrimeSpectrum R₀) ∧
    Nontrivial (Cohomology M 1) ∧
    Module.Flat R₀ (((sectionsBasePresheafFunctor R₀).obj M).obj (op U₀)) ∧
    Module.Flat R₀ (((sectionsBasePresheafFunctor R₀).obj M).obj (op U₁)) ∧
    Module.Flat R₀ (((sectionsBasePresheafFunctor R₀).obj M).obj (op (U₀ ⊓ U₁))) ∧
    Module.Projective R₀ (Cohomology M 0) ∧
    Module.Projective R₀ (Cohomology M 1) ∧
    (∀ p : PrimeSpectrum R₀,
      eulerCharBelow p.asIdeal.ResidueField
        (pullback (projectiveLine R₀ ↘ Spec (.of R₀))
          (Spec.map (CommRingCat.ofHom (algebraMap R₀ p.asIdeal.ResidueField))))
        ((Scheme.Modules.pullback (pullback.fst (projectiveLine R₀ ↘ Spec (.of R₀))
          (Spec.map (CommRingCat.ofHom (algebraMap R₀ p.asIdeal.ResidueField))))).obj M) 2 =
        -1) := by
  dsimp only
  let U₀ := Proj.basicOpen 𝒜₀ (coord R₀ 0)
  let U₁ := Proj.basicOpen 𝒜₀ (coord R₀ 1)
  let M := Proj.twistingSheaf 𝒜₀ (-2)
  have hU₀ : IsAffineOpen U₀ := isAffineOpen_basicOpen_coord R₀ 0
  have hU₁ : IsAffineOpen U₁ := isAffineOpen_basicOpen_coord R₀ 1
  have hInter : IsAffineOpen (U₀ ⊓ U₁) := hU₀.inf hU₁
  have hUV : U₀ ⊔ U₁ = ⊤ := basicOpen_coord_sup_eq_top R₀
  have hfU₀ : Module.Flat R₀ (((sectionsBasePresheafFunctor R₀).obj M).obj (op U₀)) :=
    flat_twistingSheaf_sections_ratPoly (-2) 0 U₀ hU₀ le_rfl
  have hfU₁ : Module.Flat R₀ (((sectionsBasePresheafFunctor R₀).obj M).obj (op U₁)) :=
    flat_twistingSheaf_sections_ratPoly (-2) 1 U₁ hU₁ le_rfl
  have hfInter : Module.Flat R₀ (((sectionsBasePresheafFunctor R₀).obj M).obj (op (U₀ ⊓ U₁))) :=
    flat_twistingSheaf_sections_ratPoly (-2) 0 (U₀ ⊓ U₁) hInter inf_le_left
  have hfree1 : Module.Free R₀ (Cohomology M 1) := free_cohomology_one_twistingSheaf R₀ le_rfl
  have hrk1 : (Module.finrank R₀ (Cohomology M 1) : ℤ) = 1 := by
    simpa using finrank_cohomology_one_twistingSheaf R₀ (n := -2) le_rfl
  have hnontriv1 : Nontrivial (Cohomology M 1) := by
    by_contra h
    rw [not_nontrivial_iff_subsingleton] at h
    have h0 : Module.finrank R₀ (Cohomology M 1) = 0 := Module.finrank_zero_of_subsingleton
    omega
  have hsub0 : Subsingleton (Cohomology M 0) :=
    TauCeti.SymmetricAlgebra.subsingleton_cohomology_zero_twistingSheaf_of_neg (by omega)
      (Pi.basisFun R₀ (Fin 2))
  have hfin0 : Module.Finite R₀ (Cohomology M 0) := inferInstance
  have hfin1 : Module.Finite R₀ (Cohomology M 1) :=
    Module.Finite.equiv (cohomologyOneTwistingSheafLinearEquiv R₀ 0).symm
  have hfp1 : Module.FinitePresentation R₀ (Cohomology M 1) :=
    Module.finitePresentation_of_finite R₀ (Cohomology M 1)
  have hflat1 : Module.Flat R₀ (Cohomology M 1) := inferInstance
  have hlc1 : IsLocallyConstant fun p : PrimeSpectrum R₀ ↦
      Module.finrank p.asIdeal.ResidueField
        (Cohomology ((Scheme.Modules.pullback (pullback.fst (projectiveLine R₀ ↘ Spec (.of R₀))
          (Spec.map (CommRingCat.ofHom (algebraMap R₀ p.asIdeal.ResidueField))))).obj M) 1) := by
    have hlc_fib := Module.isLocallyConstant_finrank_fiber_of_flat R₀ (Cohomology M 1)
    have heq : (fun p : PrimeSpectrum R₀ ↦
        Module.finrank p.asIdeal.ResidueField
          (Cohomology ((Scheme.Modules.pullback (pullback.fst (projectiveLine R₀ ↘ Spec (.of R₀))
            (Spec.map (CommRingCat.ofHom (algebraMap R₀ p.asIdeal.ResidueField))))).obj M) 1)) =
        fun p : PrimeSpectrum R₀ ↦
          Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (Cohomology M 1)) := by
      funext p
      exact finrank_cohomology_one_pullback_eq_finrank_fiber M hU₀ hU₁ hInter hUV p
        (IsPullback.of_hasPullback _ _)
    rwa [heq]
  obtain ⟨_, hproj1, _, hproj0⟩ :=
    grauert_flat_and_projective_of_isLocallyConstant_one (R := R₀) M hU₀ hU₁ hInter hUV hlc1
  refine ⟨nontrivial_primeSpectrum_ratPoly, hnontriv1, hfU₀, hfU₁, hfInter, hproj0, hproj1,
    fun p ↦ ?_⟩
  have H : IsPullback
      (pullback.fst (projectiveLine R₀ ↘ Spec (.of R₀))
        (Spec.map (CommRingCat.ofHom (algebraMap R₀ p.asIdeal.ResidueField))))
      (pullback (projectiveLine R₀ ↘ Spec (.of R₀))
        (Spec.map (CommRingCat.ofHom (algebraMap R₀ p.asIdeal.ResidueField))) ↘
          Spec (.of p.asIdeal.ResidueField))
      (projectiveLine R₀ ↘ Spec (.of R₀))
      (Spec.map (CommRingCat.ofHom (algebraMap R₀ p.asIdeal.ResidueField))) :=
    IsPullback.of_hasPullback _ _
  rw [eulerCharBelow_two,
    finrank_cohomology_zero_pullback_eq_finrank_fiber_of_flat p H M hU₀ hU₁ hInter hUV,
    finrank_cohomology_one_pullback_eq_finrank_fiber M hU₀ hU₁ hInter hUV p H]
  have hf0 : Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (Cohomology M 0)) = 0 :=
    Module.finrank_zero_of_subsingleton
  have hf1 : Module.finrank p.asIdeal.ResidueField (p.asIdeal.Fiber (Cohomology M 1)) = 1 := by
    change Module.finrank p.asIdeal.ResidueField (p.asIdeal.ResidueField ⊗[R₀] Cohomology M 1) = 1
    rw [Module.finrank_baseChange]
    omega
  rw [hf0, hf1]
  norm_num

end RatPolyWitness

end TauCeti.AlgebraicGeometry.projectiveLine

end
