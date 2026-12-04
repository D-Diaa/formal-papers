/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.AlgebraicGeometry.Divisor.MovingFixed
public import PaperLib.AlgebraicGeometry.Real.CoherentInvolution
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Nullstellensatz
public import TauCeti.AlgebraicGeometry.Modules.Tensor.Product

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import TauCeti.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import TauCeti.AlgebraicGeometry.Modules.Pullback.Basic
import TauCeti.LinearAlgebra.Complex.RealForm

/-!
# Real Structures on Schemes, Semilinear Descent, Weil Divisors, and Real Affine Varieties

Let `specConj : Spec (.of ℂ) ⟶ Spec (.of ℂ)` denote the involutive affine scheme morphism induced
by complex conjugation `starRingEnd ℂ`. A *real structure* on a `ℂ`-scheme `(X, π_X)` is an
involutive morphism `σ : X ⟶ X` (`σ ≫ σ = 𝟙 X`) satisfying `σ ≫ π_X = π_X ≫ specConj`. On a
commutative `ℂ`-algebra `A`, an *antilinear involution* `τ : A →+* A` upgrades to a self-inverse
ring automorphism intertwining `algebraMap ℂ A` with `starRingEnd ℂ` and induces a scheme real
structure `Spec.map (CommRingCat.ofHom τ)` on `Spec (.of A)`.

For any scheme `X` and `σ : X ⟶ X` with `σ ≫ σ = 𝟙 X`, `Scheme.Modules.pushforward σ` with
`pushforwardComp σ σ ≪≫ pushforwardCongr hσ ≪≫ pushforwardId X` is a coherent involutive
endofunctor, `pullbackPushforwardAdjunction σ` upgrades to an adjoint equivalence (`pushforward σ ≅
pullback σ`), and `SheafOfModules.unitToPushforwardObjUnit` defines a canonical locally free real
`𝒪_X`-module on `𝟙_ X.Modules`. For `(A, τ)` and an `A`-module `M` with a `τ`-semilinear real
structure `σ_M : M →+ M`, the fixed-point locus `M^{σ_M}` yields unique decomposition
`m = Re(m) + i • Im(m)`, an explicit `ℂ`-linear isomorphism `ℂ ⊗[ℝ] M^{σ_M} ≃ₗ[ℂ] M`, induced real
structures on `M ⊗[A] N` and `M →ₗ[A] A`, and preservation of `G`-invariant subgroups under
`σ_M (g • m) = g⁻¹ • σ_M m`. Finally, involutive scheme morphisms preserve specialization coheight
and induce involutive automorphisms on `CodimensionOnePoint X`, `AlgebraicCycle.weilDivisors X ℤ`,
and `SchemeWeilDivisor X`, while ideals in `MvPolynomial σ ℝ` with `HasRealVariety` obey the real
Nullstellensatz.

All definitions and results are proved unconditionally under standard Lean axioms.

## Main definitions

- `PaperLib.RingHom.IsAntilinearInvolution`, `PaperLib.RingHom.IsAntilinearInvolution.toRingEquiv`,
  `PaperLib.AlgebraicGeometry.specConj`, `PaperLib.AlgebraicGeometry.IsSchemeRealStructure`:
  antilinear involutions, scheme real structures, and the base conjugation morphism.
- `PaperLib.AlgebraicGeometry.Scheme.Modules.pushforwardCoherentInvolution`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.pushforwardIsoPullbackOfCompEqId`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.pullbackPushforwardEquivalenceOfCompEqId`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.unitRealObject`: coherent pushforward involution,
  pullback--pushforward adjoint equivalence, and canonical real structure sheaf.
- `PaperLib.AddMonoidHom.IsSemilinearRealStructure`, `PaperLib.AddMonoidHom.realAddSubgroup`,
  `PaperLib.AddMonoidHom.realSubmodule`, `PaperLib.AddMonoidHom.semilinearRealPart`,
  `PaperLib.AddMonoidHom.semilinearImagPart`,
  `PaperLib.AddMonoidHom.complexificationRealSubmoduleEquiv`,
  `PaperLib.AddMonoidHom.tensorRealStructure`, `PaperLib.AddMonoidHom.dualRealStructure`,
  `PaperLib.AddMonoidHom.invariantAddSubgroup`: semilinear real modules, `ℂ`-ification, tensor
  and dual real structures, and `G`-invariant subgroups.
- `PaperLib.AlgebraicGeometry.codimensionOnePerm`,
  `PaperLib.AlgebraicGeometry.algebraicCyclePullback`,
  `PaperLib.AlgebraicGeometry.weilDivisorsPullback`,
  `PaperLib.AlgebraicGeometry.schemeWeilDivisorEquiv`, `PaperLib.MvPolynomial.HasRealVariety`:
  real Weil divisors and ideals with real varieties.

## Main results

- `PaperLib.AlgebraicGeometry.isSchemeRealStructure_specMap`,
  `PaperLib.AlgebraicGeometry.specConj_comp_specConj`,
  `PaperLib.AlgebraicGeometry.specConj_ne_id`,
  `PaperLib.AlgebraicGeometry.isSchemeRealStructure_affineLine_conj`: affine real-structure
  bridge and nontriviality on `Spec (.of ℂ)` and `𝔸¹_ℂ`.
- `PaperLib.AlgebraicGeometry.Scheme.Modules.isEquivalence_pushforward_of_comp_eq_id`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.isEquivalence_pullback_of_comp_eq_id`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.isRealStructure_unitToPushforwardObjUnit`,
  `PaperLib.AlgebraicGeometry.Scheme.Modules.isLocallyFree_unitRealObject`: sheaf equivalence
  and local freeness of the canonical real unit sheaf.
- `PaperLib.AddMonoidHom.existsUnique_mem_realSubmodule_add_I_smul_eq`,
  `PaperLib.AddMonoidHom.isBaseChange_realSubmodule_subtype`,
  `PaperLib.AddMonoidHom.isSemilinearRealStructure_tensorRealStructure`,
  `PaperLib.AddMonoidHom.isSemilinearRealStructure_dualRealStructure`,
  `PaperLib.AddMonoidHom.map_mem_invariantAddSubgroup_of_dihedral`: unique real/imaginary
  decomposition, complexification base change, tensor/dual real structures, and dihedral
  `G`-invariance.
- `PaperLib.AlgebraicGeometry.coheight_base_of_comp_eq_id`,
  `PaperLib.AlgebraicGeometry.toAlgebraicCycle_schemeWeilDivisorEquiv`,
  `PaperLib.AlgebraicGeometry.smul_codimensionOnePerm_eq_self_iff_isBalanced`,
  `PaperLib.MvPolynomial.HasRealVariety.vanishingIdeal_zeroLocus_eq_radical`: involutive Weil
  divisors and the real Nullstellensatz for ideals with real varieties.

## References

* [R. Hartshorne, *Algebraic Geometry*][har77] (1977), Graduate Texts in Mathematics 52,
  Springer-Verlag, New York-Heidelberg, Ch. II, Sections 2–6, ISBN 0-387-90244-9, MR463157.
* A. W. Knapp, *Lie Groups Beyond an Introduction*, 2nd ed. (2002), Progress in Mathematics 140,
  Birkhäuser, Boston, Section I.3, MR1920389.
* [D. Eisenbud, *Commutative algebra*][Eisenbud1995] (1995), Graduate Texts in Mathematics 150,
  Springer, New York, NY, Ch. 1 & Ch. 4, doi:10.1007/978-1-4612-5350-1, ISBN 978-0-387-94268-1.

## Tags

real structure, antilinear involution, semilinear descent, complexification, Weil divisor, real
Nullstellensatz
-/

public section

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory
open scoped TensorProduct

namespace PaperLib

namespace RingHom

section AntilinearInvolution

variable {A : Type*} [CommRing A] [Algebra ℂ A]

/-- A ring endomorphism `τ : A →+* A` on a commutative `ℂ`-algebra `A` is an *antilinear
involution* when `τ (τ a) = a` and `τ (c • a) = starRingEnd ℂ c • τ a` for all `c : ℂ`, `a : A`. -/
@[expose] def IsAntilinearInvolution (τ : A →+* A) : Prop :=
  Function.Involutive τ ∧ ∀ (c : ℂ) (a : A), τ (c • a) = starRingEnd ℂ c • τ a

/-- Definitional unfolding of `PaperLib.RingHom.IsAntilinearInvolution`. -/
lemma isAntilinearInvolution_def (τ : A →+* A) :
    IsAntilinearInvolution τ =
      (Function.Involutive τ ∧ ∀ (c : ℂ) (a : A), τ (c • a) = starRingEnd ℂ c • τ a) := rfl

/-- Characterization of `PaperLib.RingHom.IsAntilinearInvolution`. -/
@[grind =] theorem isAntilinearInvolution_iff {τ : A →+* A} :
    IsAntilinearInvolution τ ↔
      Function.Involutive τ ∧ ∀ (c : ℂ) (a : A), τ (c • a) = starRingEnd ℂ c • τ a := Iff.rfl

/-- An antilinear involution is involutive on `A`. -/
theorem IsAntilinearInvolution.involutive {τ : A →+* A} (hτ : IsAntilinearInvolution τ) :
    Function.Involutive τ := hτ.1

/-- Evaluation of `τ (τ a) = a` for an antilinear involution `τ`. -/
theorem IsAntilinearInvolution.apply_apply {τ : A →+* A} (hτ : IsAntilinearInvolution τ) (a : A) :
    τ (τ a) = a := hτ.1 a

/-- An antilinear involution conjugates `ℂ`-scalar multiplication. -/
theorem IsAntilinearInvolution.map_smul {τ : A →+* A} (hτ : IsAntilinearInvolution τ) (c : ℂ)
    (a : A) : τ (c • a) = starRingEnd ℂ c • τ a := hτ.2 c a

/-- Every antilinear involution `τ` on `A` intertwines `algebraMap ℂ A` with `starRingEnd ℂ`. -/
theorem IsAntilinearInvolution.map_algebraMap {τ : A →+* A} (hτ : IsAntilinearInvolution τ)
    (c : ℂ) : τ (algebraMap ℂ A c) = algebraMap ℂ A (starRingEnd ℂ c) := by
  rw [Algebra.algebraMap_eq_smul_one, hτ.map_smul, map_one, ← Algebra.algebraMap_eq_smul_one]

/-- Every antilinear involution `τ` on `A` upgrades to a self-inverse `RingEquiv` `A ≃+* A`. -/
def IsAntilinearInvolution.toRingEquiv {τ : A →+* A} (hτ : IsAntilinearInvolution τ) : A ≃+* A :=
  { τ with invFun := τ, left_inv := hτ.involutive, right_inv := hτ.involutive }

/-- The underlying ring homomorphism of `IsAntilinearInvolution.toRingEquiv` is `τ`. -/
lemma IsAntilinearInvolution.toRingEquiv_def {τ : A →+* A} (hτ : IsAntilinearInvolution τ) :
    (hτ.toRingEquiv : A →+* A) = τ := by rfl

/-- Applying `IsAntilinearInvolution.toRingEquiv` evaluates `τ`. -/
@[simp, grind =] theorem IsAntilinearInvolution.toRingEquiv_apply {τ : A →+* A}
    (hτ : IsAntilinearInvolution τ) (a : A) : hτ.toRingEquiv a = τ a := by rfl

/-- Applying the inverse of `IsAntilinearInvolution.toRingEquiv` evaluates `τ`. -/
@[grind =] theorem IsAntilinearInvolution.toRingEquiv_symm_apply {τ : A →+* A}
    (hτ : IsAntilinearInvolution τ) (a : A) : hτ.toRingEquiv.symm a = τ a := by rfl

/-- `IsAntilinearInvolution.toRingEquiv` is its own inverse. -/
@[simp] theorem IsAntilinearInvolution.toRingEquiv_symm {τ : A →+* A}
    (hτ : IsAntilinearInvolution τ) : hτ.toRingEquiv.symm = hτ.toRingEquiv := by rfl

end AntilinearInvolution

/-- Complex conjugation `starRingEnd ℂ` is an antilinear involution on `ℂ`. -/
theorem isAntilinearInvolution_starRingEnd : IsAntilinearInvolution (starRingEnd ℂ) :=
  ⟨starRingEnd_self_apply, fun c a ↦ by simp [smul_eq_mul]⟩

/-- Coefficientwise complex conjugation `Polynomial.mapRingHom (starRingEnd ℂ)` is an antilinear
involution on `Polynomial ℂ`. -/
theorem isAntilinearInvolution_polynomialMap_starRingEnd :
    IsAntilinearInvolution (Polynomial.mapRingHom (starRingEnd ℂ)) :=
  ⟨fun p ↦ by ext n; simp, fun c p ↦ by ext n; simp⟩

/-- `RingHom.id (Polynomial ℂ)` is involutive but is **not** an antilinear involution. -/
theorem involutive_id_and_not_isAntilinearInvolution_polynomial :
    Function.Involutive (_root_.RingHom.id (Polynomial ℂ)) ∧
      ¬ IsAntilinearInvolution (_root_.RingHom.id (Polynomial ℂ)) := by
  refine ⟨fun _ ↦ rfl, fun h ↦ ?_⟩
  have hI := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) (h.map_smul Complex.I 1)
  simp only [_root_.RingHom.id_apply, AddMonoidAlgebra.coeff_smul_apply,
    AddMonoidAlgebra.coeff_one_zero, smul_eq_mul, mul_one, Complex.conj_I] at hI
  exact Complex.I_ne_zero (by linear_combination hI / 2)

end RingHom

namespace AlgebraicGeometry

section ComplexScheme

/-- The involutive morphism `Spec (.of ℂ) ⟶ Spec (.of ℂ)` induced by `starRingEnd ℂ`. -/
noncomputable def specConj : Spec (.of ℂ) ⟶ Spec (.of ℂ) :=
  Spec.map (CommRingCat.ofHom (starRingEnd ℂ))

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.specConj`. -/
lemma specConj_def : specConj = Spec.map (CommRingCat.ofHom (starRingEnd ℂ)) := by rfl

/-- Given a scheme `X` with structure morphism `π_X : X ⟶ Spec (.of ℂ)`, a morphism `σ : X ⟶ X` is
a *real structure* on `(X, π_X)` if `σ ≫ σ = 𝟙 X` and `σ ≫ π_X = π_X ≫ specConj`. -/
@[expose] def IsSchemeRealStructure {X : Scheme} (π_X : X ⟶ Spec (.of ℂ)) (σ : X ⟶ X) : Prop :=
  σ ≫ σ = 𝟙 X ∧ σ ≫ π_X = π_X ≫ specConj

/-- Definitional unfolding of `PaperLib.AlgebraicGeometry.IsSchemeRealStructure`. -/
lemma isSchemeRealStructure_def {X : Scheme} (π_X : X ⟶ Spec (.of ℂ)) (σ : X ⟶ X) :
    IsSchemeRealStructure π_X σ = (σ ≫ σ = 𝟙 X ∧ σ ≫ π_X = π_X ≫ specConj) := rfl

/-- Characterization of `PaperLib.AlgebraicGeometry.IsSchemeRealStructure`. -/
@[grind =] theorem isSchemeRealStructure_iff {X : Scheme} {π_X : X ⟶ Spec (.of ℂ)}
    {σ : X ⟶ X} : IsSchemeRealStructure π_X σ ↔ σ ≫ σ = 𝟙 X ∧ σ ≫ π_X = π_X ≫ specConj := Iff.rfl

/-- Every scheme real structure `σ : X ⟶ X` upgrades to a self-inverse isomorphism `X ≅ X`. -/
@[expose, simps] def IsSchemeRealStructure.toIso {X : Scheme} {π_X : X ⟶ Spec (.of ℂ)}
    {σ : X ⟶ X} (hσ : IsSchemeRealStructure π_X σ) : X ≅ X := ⟨σ, σ, hσ.1, hσ.1⟩

/-- The base conjugation morphism `specConj` is involutive: `specConj ≫ specConj = 𝟙 _`. -/
@[reassoc (attr := simp)] theorem specConj_comp_specConj :
    specConj ≫ specConj = 𝟙 (Spec (.of ℂ)) := by
  rw [specConj_def, ← Spec.map_comp]
  have h : CommRingCat.ofHom (starRingEnd ℂ) ≫ CommRingCat.ofHom (starRingEnd ℂ) =
      𝟙 (CommRingCat.of ℂ) := by ext z; exact starRingEnd_self_apply z
  rw [h, Spec.map_id]

/-- The base conjugation morphism `specConj` is not the identity on `Spec (.of ℂ)`. -/
theorem specConj_ne_id : specConj ≠ 𝟙 (Spec (.of ℂ)) := by
  intro h; rw [specConj_def, ← Spec.map_id] at h
  have hI : starRingEnd ℂ Complex.I = Complex.I :=
    CommRingCat.Hom.ext_iff.mp (Spec.map_injective h) |>
      fun hfun ↦ congrFun (congrArg DFunLike.coe hfun) Complex.I
  rw [Complex.conj_I] at hI
  exact Complex.I_ne_zero (by linear_combination -hI / 2)

/-- `specConj` is a scheme real structure on `(Spec (.of ℂ), 𝟙 _)`. -/
theorem isSchemeRealStructure_specConj : IsSchemeRealStructure (𝟙 (Spec (.of ℂ))) specConj := by
  rw [isSchemeRealStructure_iff]; simp

/-- `𝟙 (Spec (.of ℂ))` is involutive yet is **not** a scheme real structure over `𝟙 _`. -/
theorem not_isSchemeRealStructure_id :
    ¬ IsSchemeRealStructure (𝟙 (Spec (.of ℂ))) (𝟙 (Spec (.of ℂ))) := by
  rw [isSchemeRealStructure_iff, Category.id_comp, Category.id_comp]
  exact fun h ↦ specConj_ne_id h.2.symm

/-- **Affine real-structure bridge.** Every antilinear involution `τ` on a commutative `ℂ`-algebra
`A` induces a scheme real structure `Spec.map (CommRingCat.ofHom τ)` on `Spec (.of A)`. -/
theorem isSchemeRealStructure_specMap {A : Type} [CommRing A] [Algebra ℂ A] {τ : A →+* A}
    (hτ : RingHom.IsAntilinearInvolution τ) :
    IsSchemeRealStructure (Spec.map (CommRingCat.ofHom (algebraMap ℂ A)))
      (Spec.map (CommRingCat.ofHom τ)) := by
  rw [isSchemeRealStructure_iff, specConj_def, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp]
  refine ⟨?_, by congr 1; ext c; exact hτ.map_algebraMap c⟩
  have hsq : CommRingCat.ofHom τ ≫ CommRingCat.ofHom τ = 𝟙 (CommRingCat.of A) := by
    ext a; exact hτ.apply_apply a
  rw [hsq, Spec.map_id]

/-- Coefficientwise complex conjugation on `Polynomial ℂ` induces a scheme real structure on
`𝔸¹_ℂ = Spec (.of (Polynomial ℂ))`. -/
theorem isSchemeRealStructure_affineLine_conj :
    IsSchemeRealStructure (Spec.map (CommRingCat.ofHom (algebraMap ℂ (Polynomial ℂ))))
      (Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (starRingEnd ℂ)))) :=
  isSchemeRealStructure_specMap RingHom.isAntilinearInvolution_polynomialMap_starRingEnd

/-- Coefficientwise conjugation induces a non-identity scheme morphism on `𝔸¹_ℂ`. -/
theorem specMap_polynomialMap_starRingEnd_ne_id :
    Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (starRingEnd ℂ))) ≠
      𝟙 (Spec (.of (Polynomial ℂ))) := by
  intro h; rw [← Spec.map_id] at h
  have hI : Polynomial.mapRingHom (starRingEnd ℂ) (Polynomial.C Complex.I) =
      Polynomial.C Complex.I :=
    CommRingCat.Hom.ext_iff.mp (Spec.map_injective h) |>
      fun hfun ↦ congrFun (congrArg DFunLike.coe hfun) (Polynomial.C Complex.I)
  have hcoeff := congrArg (fun p : Polynomial ℂ ↦ p.coeff 0) hI
  simp only [Polynomial.coe_mapRingHom, Polynomial.coeff_map, Polynomial.coeff_C_zero,
    Complex.conj_I] at hcoeff
  exact Complex.I_ne_zero (by linear_combination -hcoeff / 2)

end ComplexScheme

namespace Scheme.Modules

open _root_.AlgebraicGeometry.Scheme.Modules

section RealSheafOfModules
universe u

variable {X : Scheme.{u}}

/-- Direct image `Scheme.Modules.pushforward σ : X.Modules ⥤ X.Modules` along `σ ≫ σ = 𝟙 X`,
equipped with `pushforwardComp σ σ ≪≫ pushforwardCongr hσ ≪≫ pushforwardId X`, is a coherent
involutive endofunctor. -/
@[expose] noncomputable def pushforwardCoherentInvolution (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    CoherentInvolution X.Modules where
  functor := pushforward σ
  iso := pushforwardComp σ σ ≪≫ pushforwardCongr hσ ≪≫ pushforwardId X
  map_iso_hom_app M := by
    ext U
    simp only [Iso.trans_hom, NatTrans.comp_app, Hom.comp_app, pushforward_map_app,
      pushforwardComp_hom_app_app, pushforwardCongr_hom_app_app, pushforwardId_hom_app_app,
      pushforward_obj_presheaf_map]
    congr 2

/-- Definitional unfolding of the functor and coherence isomorphism of
`pushforwardCoherentInvolution`. -/
lemma pushforwardCoherentInvolution_def (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (pushforwardCoherentInvolution σ hσ).functor = pushforward σ ∧
      (pushforwardCoherentInvolution σ hσ).iso =
        pushforwardComp σ σ ≪≫ pushforwardCongr hσ ≪≫ pushforwardId X := by exact ⟨rfl, rfl⟩

/-- The underlying endofunctor of `pushforwardCoherentInvolution σ hσ` is `pushforward σ`. -/
@[simp, grind =] theorem pushforwardCoherentInvolution_functor (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (pushforwardCoherentInvolution σ hσ).functor = pushforward σ := by rfl

/-- The coherence isomorphism of `pushforwardCoherentInvolution σ hσ`. -/
@[simp, grind =] theorem pushforwardCoherentInvolution_iso (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (pushforwardCoherentInvolution σ hσ).iso =
      pushforwardComp σ σ ≪≫ pushforwardCongr hσ ≪≫ pushforwardId X := by rfl

/-- Direct image `pushforward σ` along `σ ≫ σ = 𝟙 X` is an equivalence of categories. -/
theorem isEquivalence_pushforward_of_comp_eq_id (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (pushforward σ).IsEquivalence :=
  (pushforwardCoherentInvolution σ hσ).equivalence.isEquivalence_functor

/-- Canonical natural isomorphism `pushforward σ ≅ pullback σ` for `σ ≫ σ = 𝟙 X`. -/
noncomputable def pushforwardIsoPullbackOfCompEqId (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    pushforward σ ≅ _root_.AlgebraicGeometry.Scheme.Modules.pullback σ :=
  (pushforwardCoherentInvolution σ hσ).adjunction.leftAdjointUniq
    (pullbackPushforwardAdjunction σ)

/-- Definitional unfolding of `pushforwardIsoPullbackOfCompEqId`. -/
lemma pushforwardIsoPullbackOfCompEqId_def (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    pushforwardIsoPullbackOfCompEqId σ hσ =
      (pushforwardCoherentInvolution σ hσ).adjunction.leftAdjointUniq
        (pullbackPushforwardAdjunction σ) := by rfl

/-- Inverse image `pullback σ` along `σ ≫ σ = 𝟙 X` is an equivalence of categories. -/
theorem isEquivalence_pullback_of_comp_eq_id (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (_root_.AlgebraicGeometry.Scheme.Modules.pullback σ).IsEquivalence :=
  have : (pushforward σ).IsEquivalence := isEquivalence_pushforward_of_comp_eq_id σ hσ
  Functor.isEquivalence_of_iso (pushforwardIsoPullbackOfCompEqId σ hσ)

/-- For `σ ≫ σ = 𝟙 X`, the unit of `pullbackPushforwardAdjunction σ` is an isomorphism. -/
theorem isIso_pullbackPushforwardAdjunction_unit_of_comp_eq_id (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    IsIso (pullbackPushforwardAdjunction σ).unit :=
  Adjunction.isIso_unit_of_iso (pullbackPushforwardAdjunction σ)
    (Functor.isoWhiskerRight (pushforwardIsoPullbackOfCompEqId σ hσ).symm (pushforward σ) ≪≫
      (pushforwardCoherentInvolution σ hσ).iso)

/-- For `σ ≫ σ = 𝟙 X`, the counit of `pullbackPushforwardAdjunction σ` is an isomorphism. -/
theorem isIso_pullbackPushforwardAdjunction_counit_of_comp_eq_id (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    IsIso (pullbackPushforwardAdjunction σ).counit :=
  Adjunction.isIso_counit_of_iso (pullbackPushforwardAdjunction σ)
    (Functor.isoWhiskerLeft (pushforward σ) (pushforwardIsoPullbackOfCompEqId σ hσ).symm ≪≫
      (pushforwardCoherentInvolution σ hσ).iso)

/-- **Adjoint equivalence upgrade of `pullbackPushforwardAdjunction σ`** for `σ ≫ σ = 𝟙 X`. -/
noncomputable def pullbackPushforwardEquivalenceOfCompEqId (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    X.Modules ≌ X.Modules :=
  have : IsIso (pullbackPushforwardAdjunction σ).unit :=
    isIso_pullbackPushforwardAdjunction_unit_of_comp_eq_id σ hσ
  have : IsIso (pullbackPushforwardAdjunction σ).counit :=
    isIso_pullbackPushforwardAdjunction_counit_of_comp_eq_id σ hσ
  (pullbackPushforwardAdjunction σ).toEquivalence

/-- The forward functor of `pullbackPushforwardEquivalenceOfCompEqId σ hσ` is `pullback σ`. -/
@[simp, grind =] theorem pullbackPushforwardEquivalenceOfCompEqId_functor (σ : X ⟶ X)
    (hσ : σ ≫ σ = 𝟙 X) :
    (pullbackPushforwardEquivalenceOfCompEqId σ hσ).functor =
      _root_.AlgebraicGeometry.Scheme.Modules.pullback σ := by rfl

/-- The inverse functor of `pullbackPushforwardEquivalenceOfCompEqId σ hσ` is `pushforward σ`. -/
@[simp, grind =] theorem pullbackPushforwardEquivalenceOfCompEqId_inverse (σ : X ⟶ X)
    (hσ : σ ≫ σ = 𝟙 X) :
    (pullbackPushforwardEquivalenceOfCompEqId σ hσ).inverse = pushforward σ := by rfl

private lemma pushforward_ε_congr {Y : Scheme.{u}} {f g : X ⟶ Y} (h : f = g) :
    Functor.LaxMonoidal.ε (pushforward f) ≫ (pushforwardCongr h).hom.app (𝟙_ X.Modules) =
      Functor.LaxMonoidal.ε (pushforward g) := by
  subst h
  have hrefl : pushforwardCongr (rfl : f = f) = Iso.refl _ := by ext M U : 4; simp
  rw [hrefl, Iso.refl_hom, NatTrans.id_app, Category.comp_id]

private lemma pushforward_ε_id (X : Scheme.{u}) :
    Functor.LaxMonoidal.ε (pushforward (𝟙 X)) ≫ (pushforwardId X).hom.app (𝟙_ X.Modules) =
      𝟙 (𝟙_ X.Modules) := by rw [pushforward_ε]; apply SheafOfModules.hom_ext; ext U; rfl

private lemma pushforward_ε_comp {Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) :
    Functor.LaxMonoidal.ε (pushforward g) ≫
      (pushforward g).map (Functor.LaxMonoidal.ε (pushforward f)) ≫
      (pushforwardComp f g).hom.app (𝟙_ X.Modules) =
      Functor.LaxMonoidal.ε (pushforward (f ≫ g)) := by
  rw [pushforward_ε, pushforward_ε, pushforward_ε]; exact unitToPushforwardObjUnit_comp f g

/-- The ring-sheaf comorphism `SheafOfModules.unitToPushforwardObjUnit σ.toRingCatSheafHom` is a
real structure on `𝟙_ X.Modules` relative to `pushforwardCoherentInvolution σ hσ`. -/
theorem isRealStructure_unitToPushforwardObjUnit (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (pushforwardCoherentInvolution σ hσ).IsRealStructure (X := 𝟙_ X.Modules)
      (SheafOfModules.unitToPushforwardObjUnit σ.toRingCatSheafHom :
        𝟙_ X.Modules ⟶ (pushforward σ).obj (𝟙_ X.Modules)) := by
  rw [← pushforward_ε σ]
  change Functor.LaxMonoidal.ε (pushforward σ) ≫
    (pushforward σ).map (Functor.LaxMonoidal.ε (pushforward σ)) ≫
      ((pushforwardComp σ σ ≪≫ pushforwardCongr hσ ≪≫ pushforwardId X).hom.app (𝟙_ X.Modules)) =
    𝟙 (𝟙_ X.Modules)
  simp only [Iso.trans_hom, NatTrans.comp_app]
  rw [reassoc_of% (pushforward_ε_comp σ σ), reassoc_of% (pushforward_ε_congr hσ), pushforward_ε_id]

/-- Canonical real `𝒪_X`-module object on `𝟙_ X.Modules` induced by
`SheafOfModules.unitToPushforwardObjUnit σ.toRingCatSheafHom` for `σ ≫ σ = 𝟙 X`. -/
@[expose] noncomputable def unitRealObject (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (pushforwardCoherentInvolution σ hσ).RealObject :=
  CoherentInvolution.RealObject.ofIsRealStructure (X := 𝟙_ X.Modules)
    (SheafOfModules.unitToPushforwardObjUnit σ.toRingCatSheafHom :
      𝟙_ X.Modules ⟶ (pushforward σ).obj (𝟙_ X.Modules))
    (isRealStructure_unitToPushforwardObjUnit σ hσ)

/-- The underlying `𝒪_X`-module of `unitRealObject σ hσ` is the monoidal unit `𝟙_ X.Modules`. -/
@[simp, grind =] theorem unitRealObject_obj (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (unitRealObject σ hσ).obj = 𝟙_ X.Modules := by rfl

/-- The real-structure morphism of `unitRealObject σ hσ` is
`SheafOfModules.unitToPushforwardObjUnit σ.toRingCatSheafHom`. -/
@[simp, grind =] theorem unitRealObject_iso_hom (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (unitRealObject σ hσ).iso.hom =
      (SheafOfModules.unitToPushforwardObjUnit σ.toRingCatSheafHom :
        𝟙_ X.Modules ⟶ (pushforward σ).obj (𝟙_ X.Modules)) := by rfl

/-- The underlying `𝒪_X`-module of `unitRealObject σ hσ` is locally free. -/
theorem isLocallyFree_unitRealObject (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (unitRealObject σ hσ).obj.IsLocallyFree := by
  rw [unitRealObject_obj]
  exact (SheafOfModules.isLocallyFree X.ringCatSheaf).prop_of_iso
    (TauCeti.SheafOfModules.freePUnitIsoUnit X.ringCatSheaf) inferInstance

end RealSheafOfModules

end Scheme.Modules

end AlgebraicGeometry

namespace AddMonoidHom

section SemilinearDefs

variable {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]

/-- Given `τ : A →+* A` and an `A`-module `M`, an additive map `σ_M : M →+ M` is a *`τ`-semilinear
real structure* when `σ_M (a • m) = τ a • σ_M m` and `σ_M (σ_M m) = m` for all `a : A`, `m : M`. -/
@[expose] def IsSemilinearRealStructure (τ : A →+* A) (σ_M : M →+ M) : Prop :=
  (∀ (a : A) (m : M), σ_M (a • m) = τ a • σ_M m) ∧ Function.Involutive σ_M

/-- Definitional unfolding of `PaperLib.AddMonoidHom.IsSemilinearRealStructure`. -/
lemma isSemilinearRealStructure_def (τ : A →+* A) (σ_M : M →+ M) :
    IsSemilinearRealStructure τ σ_M =
      ((∀ (a : A) (m : M), σ_M (a • m) = τ a • σ_M m) ∧ Function.Involutive σ_M) := rfl

/-- Characterization of `PaperLib.AddMonoidHom.IsSemilinearRealStructure`. -/
@[grind =] theorem isSemilinearRealStructure_iff {τ : A →+* A} {σ_M : M →+ M} :
    IsSemilinearRealStructure τ σ_M ↔
      (∀ (a : A) (m : M), σ_M (a • m) = τ a • σ_M m) ∧ Function.Involutive σ_M := Iff.rfl

/-- Semilinearity rule `σ_M (a • m) = τ a • σ_M m` extracted from `IsSemilinearRealStructure`. -/
theorem IsSemilinearRealStructure.map_smul {τ : A →+* A} {σ_M : M →+ M}
    (hσ : IsSemilinearRealStructure τ σ_M) (a : A) (m : M) : σ_M (a • m) = τ a • σ_M m := hσ.1 a m

/-- Involutivity extracted from `IsSemilinearRealStructure`. -/
theorem IsSemilinearRealStructure.involutive {τ : A →+* A} {σ_M : M →+ M}
    (hσ : IsSemilinearRealStructure τ σ_M) : Function.Involutive σ_M := hσ.2

/-- Double-application identity `σ_M (σ_M m) = m` for a `τ`-semilinear real structure. -/
theorem IsSemilinearRealStructure.apply_apply {τ : A →+* A} {σ_M : M →+ M}
    (hσ : IsSemilinearRealStructure τ σ_M) (m : M) : σ_M (σ_M m) = m := hσ.2 m

/-- Upgrade a `τ`-semilinear real structure `σ_M : M →+ M` to `M →ₛₗ[τ] M`. -/
def IsSemilinearRealStructure.toSemilinearMap {τ : A →+* A} {σ_M : M →+ M}
    (hσ : IsSemilinearRealStructure τ σ_M) : M →ₛₗ[τ] M :=
  { toAddHom := σ_M.toAddHom, map_smul' := hσ.map_smul }

/-- Evaluating `IsSemilinearRealStructure.toSemilinearMap` applies `σ_M`. -/
@[simp, grind =] theorem IsSemilinearRealStructure.toSemilinearMap_apply {τ : A →+* A}
    {σ_M : M →+ M} (hσ : IsSemilinearRealStructure τ σ_M) (m : M) :
    hσ.toSemilinearMap m = σ_M m := by rfl

end SemilinearDefs

section RealLocus

/-- The *real locus* `{m ∈ M | σ_M m = m}` of `σ_M : M →+ M`, as an additive subgroup of `M`. -/
@[expose] def realAddSubgroup {M : Type*} [AddCommGroup M] (σ_M : M →+ M) : AddSubgroup M where
  carrier := {m : M | σ_M m = m}
  zero_mem' := map_zero σ_M
  add_mem' {x y} (hx : σ_M x = x) (hy : σ_M y = y) := by rw [Set.mem_ofPred_eq, map_add, hx, hy]
  neg_mem' {x} (hx : σ_M x = x) := by rw [Set.mem_ofPred_eq, map_neg, hx]

/-- Definitional unfolding of `PaperLib.AddMonoidHom.realAddSubgroup`. -/
lemma realAddSubgroup_def {M : Type*} [AddCommGroup M] (σ_M : M →+ M) :
    (realAddSubgroup σ_M : Set M) = {m : M | σ_M m = m} := rfl

/-- An element `m : M` lies in `PaperLib.AddMonoidHom.realAddSubgroup σ_M` if and only if
`σ_M m = m`. -/
@[simp, grind =] theorem mem_realAddSubgroup_iff {M : Type*} [AddCommGroup M] {σ_M : M →+ M}
    {m : M} : m ∈ realAddSubgroup σ_M ↔ σ_M m = m := Iff.rfl

section RealSubmodule

variable {A M : Type*} [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module A M]
  [Module ℝ M] [IsScalarTower ℝ A M]

/-- Under `[Module ℝ M] [IsScalarTower ℝ A M]`, a `τ`-semilinear map over an antilinear map `τ`
commutes with `ℝ`-scalar multiplication. -/
theorem IsSemilinearRealStructure.map_real_smul {τ : A →+* A} {σ_M : M →+ M}
    (hτ : ∀ (c : ℂ) (a : A), τ (c • a) = starRingEnd ℂ c • τ a)
    (hσ : ∀ (a : A) (m : M), σ_M (a • m) = τ a • σ_M m) (r : ℝ) (m : M) :
    σ_M (r • m) = r • σ_M m := by
  have hr : ∀ x : M, r • x = ((r : ℂ) • (1 : A)) • x := fun x ↦ by
    rw [Complex.coe_smul, smul_one_smul]
  rw [hr m, hσ, hτ, Complex.conj_ofReal, map_one, ← hr (σ_M m)]

/-- The *real locus* `{m ∈ M | σ_M m = m}` as an `ℝ`-submodule of `M` when
`[Module ℝ M] [IsScalarTower ℝ A M]`. -/
@[expose] def realSubmodule {τ : A →+* A} {σ_M : M →+ M} (hτ : RingHom.IsAntilinearInvolution τ)
    (hσ : IsSemilinearRealStructure τ σ_M) : Submodule ℝ M where
  carrier := {m : M | σ_M m = m}
  zero_mem' := map_zero σ_M
  add_mem' {x y} (hx : σ_M x = x) (hy : σ_M y = y) := by rw [Set.mem_ofPred_eq, map_add, hx, hy]
  smul_mem' r x (hx : σ_M x = x) := by
    rw [Set.mem_ofPred_eq, IsSemilinearRealStructure.map_real_smul hτ.map_smul hσ.map_smul, hx]

/-- Definitional unfolding of `PaperLib.AddMonoidHom.realSubmodule`. -/
lemma realSubmodule_def {τ : A →+* A} {σ_M : M →+ M} (hτ : RingHom.IsAntilinearInvolution τ)
    (hσ : IsSemilinearRealStructure τ σ_M) :
    (realSubmodule hτ hσ : Set M) = {m : M | σ_M m = m} := rfl

/-- An element `m : M` lies in `PaperLib.AddMonoidHom.realSubmodule hτ hσ` if and only if
`σ_M m = m`. -/
@[simp, grind =] theorem mem_realSubmodule_iff {τ : A →+* A} {σ_M : M →+ M}
    {hτ : RingHom.IsAntilinearInvolution τ} {hσ : IsSemilinearRealStructure τ σ_M} {m : M} :
    m ∈ realSubmodule hτ hσ ↔ σ_M m = m := Iff.rfl

end RealSubmodule

end RealLocus

section Projections

/-- The real-part projection `Re(m) = (2 : ℝ)⁻¹ • (m + σ_M m)` associated to `σ_M : M →+ M`. -/
noncomputable def semilinearRealPart {M : Type*} [AddCommGroup M] [Module ℝ M] (σ_M : M →+ M)
    (m : M) : M := (2 : ℝ)⁻¹ • (m + σ_M m)

/-- Definitional unfolding of `PaperLib.AddMonoidHom.semilinearRealPart`. -/
lemma semilinearRealPart_def {M : Type*} [AddCommGroup M] [Module ℝ M] (σ_M : M →+ M) (m : M) :
    semilinearRealPart σ_M m = (2 : ℝ)⁻¹ • (m + σ_M m) := by rfl

/-- The imaginary-part projection `Im(m) = -(Complex.I / 2) • (m - σ_M m)` associated to `σ_M`. -/
noncomputable def semilinearImagPart {M : Type*} [AddCommGroup M] [Module ℂ M] (σ_M : M →+ M)
    (m : M) : M := -(Complex.I / 2) • (m - σ_M m)

/-- Definitional unfolding of `PaperLib.AddMonoidHom.semilinearImagPart`. -/
lemma semilinearImagPart_def {M : Type*} [AddCommGroup M] [Module ℂ M] (σ_M : M →+ M) (m : M) :
    semilinearImagPart σ_M m = -(Complex.I / 2) • (m - σ_M m) := by rfl

/-- Decomposition `m = Re(m) + i • Im(m)` of every element `m : M`. -/
theorem semilinearRealPart_add_I_smul_semilinearImagPart {M : Type*} [AddCommGroup M] [Module ℝ M]
    [Module ℂ M] [IsScalarTower ℝ ℂ M] (σ_M : M →+ M) (m : M) :
    semilinearRealPart σ_M m + Complex.I • semilinearImagPart σ_M m = m := by
  rw [semilinearRealPart_def, semilinearImagPart_def, ← algebraMap_smul ℂ (2 : ℝ)⁻¹,
    Complex.coe_algebraMap, Complex.ofReal_inv, Complex.ofReal_ofNat, smul_smul]
  have hI : Complex.I * -(Complex.I / 2) = (2 : ℂ)⁻¹ := by
    calc Complex.I * -(Complex.I / 2) = -(Complex.I * Complex.I) / 2 := by ring
      _ = (2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]; ring
  rw [hI]; linear_combination (norm := module)

/-- For every `m : M`, `semilinearRealPart σ_M m` lies in `realSubmodule hτ hσ`. -/
theorem semilinearRealPart_mem_realSubmodule {A M : Type*} [CommRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module A M] [Module ℝ M] [IsScalarTower ℝ A M] {τ : A →+* A} {σ_M : M →+ M}
    (hτ : RingHom.IsAntilinearInvolution τ) (hσ : IsSemilinearRealStructure τ σ_M) (m : M) :
    semilinearRealPart σ_M m ∈ realSubmodule hτ hσ := by
  rw [mem_realSubmodule_iff, semilinearRealPart_def,
    IsSemilinearRealStructure.map_real_smul hτ.map_smul hσ.map_smul, map_add, hσ.apply_apply,
    add_comm]

/-- Under `[IsScalarTower ℂ A M]`, a `τ`-semilinear map over an antilinear map `τ` conjugates
`ℂ`-scalar multiplication. -/
theorem IsSemilinearRealStructure.map_complex_smul {A M : Type*} [CommRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module A M] [Module ℂ M] [IsScalarTower ℂ A M] {τ : A →+* A} {σ_M : M →+ M}
    (hτ : ∀ (c : ℂ) (a : A), τ (c • a) = starRingEnd ℂ c • τ a)
    (hσ : ∀ (a : A) (m : M), σ_M (a • m) = τ a • σ_M m) (c : ℂ) (m : M) :
    σ_M (c • m) = starRingEnd ℂ c • σ_M m := by
  have hc : ∀ (z : ℂ) (x : M), z • x = (z • (1 : A)) • x := fun z x ↦ (smul_one_smul A z x).symm
  rw [hc c m, hσ, hτ, map_one, ← hc (starRingEnd ℂ c) (σ_M m)]

/-- For every `m : M`, `semilinearImagPart σ_M m` lies in `realSubmodule hτ hσ`. -/
theorem semilinearImagPart_mem_realSubmodule {A M : Type*} [CommRing A] [Algebra ℂ A]
    [AddCommGroup M] [Module A M] [Module ℝ M] [Module ℂ M] [IsScalarTower ℂ A M]
    [IsScalarTower ℝ A M] {τ : A →+* A} {σ_M : M →+ M}
    (hτ : RingHom.IsAntilinearInvolution τ) (hσ : IsSemilinearRealStructure τ σ_M) (m : M) :
    semilinearImagPart σ_M m ∈ realSubmodule hτ hσ := by
  rw [mem_realSubmodule_iff, semilinearImagPart_def,
    IsSemilinearRealStructure.map_complex_smul hτ.map_smul hσ.map_smul, map_sub, hσ.apply_apply]
  have hconj : starRingEnd ℂ (-(Complex.I / 2)) = Complex.I / 2 := by
    rw [map_neg, map_div₀, Complex.conj_I, map_ofNat, neg_div, neg_neg]
  rw [hconj, neg_smul, ← smul_neg, neg_sub]

end Projections

section ComplexificationDescent

variable {A M : Type*} [CommRing A] [Algebra ℂ A] [AddCommGroup M] [Module A M]
  [Module ℝ M] [Module ℂ M] [IsScalarTower ℝ ℂ M] [IsScalarTower ℂ A M] [IsScalarTower ℝ A M]

/-- If `x, y ∈ realSubmodule hτ hσ` satisfy `x + Complex.I • y = m`, then `x = Re(m)` and
`y = Im(m)`. -/
theorem eq_semilinearRealPart_and_semilinearImagPart {τ : A →+* A} {σ_M : M →+ M}
    (hτ : RingHom.IsAntilinearInvolution τ) (hσ : IsSemilinearRealStructure τ σ_M) {x y m : M}
    (hx : x ∈ realSubmodule hτ hσ) (hy : y ∈ realSubmodule hτ hσ)
    (hxy : x + Complex.I • y = m) :
    x = semilinearRealPart σ_M m ∧ y = semilinearImagPart σ_M m := by
  rw [mem_realSubmodule_iff] at hx hy
  have hσm : σ_M m = x - Complex.I • y := by
    rw [← hxy, map_add, hx, IsSemilinearRealStructure.map_complex_smul hτ.map_smul hσ.map_smul,
      Complex.conj_I, hy, neg_smul, sub_eq_add_neg]
  refine ⟨?_, ?_⟩
  · rw [semilinearRealPart_def, hσm, ← hxy, ← algebraMap_smul ℂ (2 : ℝ)⁻¹,
      Complex.coe_algebraMap, Complex.ofReal_inv, Complex.ofReal_ofNat]
    linear_combination (norm := module)
  · rw [semilinearImagPart_def, hσm, ← hxy]
    have hsub : x + Complex.I • y - (x - Complex.I • y) = (2 * Complex.I) • y := by
      linear_combination (norm := module)
    have hcoeff : -(Complex.I / 2) * (2 * Complex.I) = (1 : ℂ) := by
      calc -(Complex.I / 2) * (2 * Complex.I) = -(Complex.I * Complex.I) := by ring
        _ = 1 := by rw [Complex.I_mul_I, neg_neg]
    rw [hsub, smul_smul, hcoeff, one_smul]

/-- **Unique decomposition into real elements.** Every `m : M` decomposes uniquely as
`x + Complex.I • y` with `x, y ∈ realSubmodule hτ hσ`. -/
theorem existsUnique_mem_realSubmodule_add_I_smul_eq {τ : A →+* A} {σ_M : M →+ M}
    (hτ : RingHom.IsAntilinearInvolution τ) (hσ : IsSemilinearRealStructure τ σ_M) (m : M) :
    ∃! p : realSubmodule hτ hσ × realSubmodule hτ hσ,
      (p.1 : M) + Complex.I • (p.2 : M) = m := by
  refine ⟨(⟨semilinearRealPart σ_M m, semilinearRealPart_mem_realSubmodule hτ hσ m⟩,
      ⟨semilinearImagPart σ_M m, semilinearImagPart_mem_realSubmodule hτ hσ m⟩),
    semilinearRealPart_add_I_smul_semilinearImagPart σ_M m, fun p hp ↦ ?_⟩
  obtain ⟨hx, hy⟩ := eq_semilinearRealPart_and_semilinearImagPart hτ hσ p.1.2 p.2.2 hp
  exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)

/-- **Explicit `ℂ`-linear complexification isomorphism `ℂ ⊗[ℝ] M^{σ_M} ≃ₗ[ℂ] M`.** Sends `c ⊗ₜ x`
to `c • (x : M)` with explicit inverse `m ↦ 1 ⊗ₜ Re(m) + i ⊗ₜ Im(m)`. -/
noncomputable def complexificationRealSubmoduleEquiv {τ : A →+* A} {σ_M : M →+ M}
    (hτ : RingHom.IsAntilinearInvolution τ) (hσ : IsSemilinearRealStructure τ σ_M) :
    (ℂ ⊗[ℝ] realSubmodule hτ hσ) ≃ₗ[ℂ] M where
  toLinearMap := (realSubmodule hτ hσ).subtype.liftBaseChange ℂ
  invFun m :=
    1 ⊗ₜ[ℝ] ⟨semilinearRealPart σ_M m, semilinearRealPart_mem_realSubmodule hτ hσ m⟩ +
      Complex.I ⊗ₜ[ℝ] ⟨semilinearImagPart σ_M m, semilinearImagPart_mem_realSubmodule hτ hσ m⟩
  left_inv u := by
    obtain ⟨x, y, rfl⟩ := TauCeti.exists_one_tmul_add_I_tmul u
    dsimp only [LinearMap.toFun_eq_coe]
    set m : M := ((realSubmodule hτ hσ).subtype.liftBaseChange ℂ) (1 ⊗ₜ[ℝ] x + Complex.I ⊗ₜ[ℝ] y)
    have hm : (x : M) + Complex.I • (y : M) = m := by simp [m]
    obtain ⟨hx, hy⟩ := eq_semilinearRealPart_and_semilinearImagPart hτ hσ x.2 y.2 hm
    rw [show (⟨semilinearRealPart σ_M m, semilinearRealPart_mem_realSubmodule hτ hσ m⟩ :
        realSubmodule hτ hσ) = x from Subtype.ext hx.symm,
      show (⟨semilinearImagPart σ_M m, semilinearImagPart_mem_realSubmodule hτ hσ m⟩ :
        realSubmodule hτ hσ) = y from Subtype.ext hy.symm]
  right_inv m := by simp [semilinearRealPart_add_I_smul_semilinearImagPart]

/-- The underlying `ℂ`-linear map of `complexificationRealSubmoduleEquiv hτ hσ`. -/
lemma complexificationRealSubmoduleEquiv_def {τ : A →+* A} {σ_M : M →+ M}
    (hτ : RingHom.IsAntilinearInvolution τ) (hσ : IsSemilinearRealStructure τ σ_M) :
    (complexificationRealSubmoduleEquiv hτ hσ).toLinearMap =
      (realSubmodule hτ hσ).subtype.liftBaseChange ℂ := by rfl

/-- Applying `complexificationRealSubmoduleEquiv hτ hσ` to a pure tensor `c ⊗ₜ x` yields
`c • (x : M)`. -/
@[simp, grind =] theorem complexificationRealSubmoduleEquiv_apply {τ : A →+* A} {σ_M : M →+ M}
    (hτ : RingHom.IsAntilinearInvolution τ) (hσ : IsSemilinearRealStructure τ σ_M) (c : ℂ)
    (x : realSubmodule hτ hσ) :
    complexificationRealSubmoduleEquiv hτ hσ (c ⊗ₜ[ℝ] x) = c • (x : M) := by rfl

/-- Applying the inverse of `complexificationRealSubmoduleEquiv hτ hσ` to `m` splits `m` into its
real and imaginary parts. -/
@[simp, grind =] theorem complexificationRealSubmoduleEquiv_symm_apply {τ : A →+* A}
    {σ_M : M →+ M} (hτ : RingHom.IsAntilinearInvolution τ) (hσ : IsSemilinearRealStructure τ σ_M)
    (m : M) : (complexificationRealSubmoduleEquiv hτ hσ).symm m =
      1 ⊗ₜ[ℝ] ⟨semilinearRealPart σ_M m, semilinearRealPart_mem_realSubmodule hτ hσ m⟩ +
        Complex.I ⊗ₜ[ℝ]
          ⟨semilinearImagPart σ_M m, semilinearImagPart_mem_realSubmodule hτ hσ m⟩ := by rfl

/-- Base-change bridge: `(realSubmodule hτ hσ).subtype` witnesses `ℂ ⊗[ℝ] M^{σ_M} ≃ M` as an
`IsBaseChange ℂ` real form in the sense of `TauCeti.LinearAlgebra.Complex.RealForm`. -/
theorem isBaseChange_realSubmodule_subtype {τ : A →+* A} {σ_M : M →+ M}
    (hτ : RingHom.IsAntilinearInvolution τ) (hσ : IsSemilinearRealStructure τ σ_M) :
    IsBaseChange ℂ (realSubmodule hτ hσ).subtype :=
  (realSubmodule hτ hσ).subtype.isBaseChange_complex_of_conj
    (K := { toFun := σ_M
            map_add' := σ_M.map_add
            map_smul' := IsSemilinearRealStructure.map_complex_smul hτ.map_smul hσ.map_smul })
    hσ.involutive Subtype.coe_injective (fun x ↦ x.2) fun m hm ↦ ⟨⟨m, hm⟩, rfl⟩

end ComplexificationDescent

section TensorAndDual

variable {A M N : Type*} [CommRing A] [AddCommGroup M] [AddCommGroup N] [Module A M] [Module A N]
  {τ : A →+* A} {σ_M : M →+ M} {σ_N : N →+ N}

/-- Canonical induced additive involution on `M ⊗[A] N` sending `m ⊗ₜ n ↦ σ_M m ⊗ₜ σ_N n`. -/
def tensorRealStructure (hσM : IsSemilinearRealStructure τ σ_M)
    (hσN : IsSemilinearRealStructure τ σ_N) : (M ⊗[A] N) →+ (M ⊗[A] N) :=
  (TensorProduct.map hσM.toSemilinearMap hσN.toSemilinearMap).toAddMonoidHom

/-- Definitional unfolding of `PaperLib.AddMonoidHom.tensorRealStructure`. -/
lemma tensorRealStructure_def (hσM : IsSemilinearRealStructure τ σ_M)
    (hσN : IsSemilinearRealStructure τ σ_N) :
    tensorRealStructure hσM hσN =
      (TensorProduct.map hσM.toSemilinearMap hσN.toSemilinearMap).toAddMonoidHom := by rfl

/-- Action of `PaperLib.AddMonoidHom.tensorRealStructure` on a pure tensor `m ⊗ₜ[A] n`. -/
@[simp, grind =] theorem tensorRealStructure_tmul (hσM : IsSemilinearRealStructure τ σ_M)
    (hσN : IsSemilinearRealStructure τ σ_N) (m : M) (n : N) :
    tensorRealStructure hσM hσN (m ⊗ₜ[A] n) = σ_M m ⊗ₜ[A] σ_N n := by rfl

/-- `tensorRealStructure hσM hσN` is a `τ`-semilinear real structure on `M ⊗[A] N`. -/
theorem isSemilinearRealStructure_tensorRealStructure (hσM : IsSemilinearRealStructure τ σ_M)
    (hσN : IsSemilinearRealStructure τ σ_N) :
    IsSemilinearRealStructure τ (tensorRealStructure hσM hσN) := by
  refine ⟨fun a u ↦ (TensorProduct.map hσM.toSemilinearMap hσN.toSemilinearMap).map_smulₛₗ a u,
    fun u ↦ ?_⟩
  induction u using TensorProduct.inductionOn with
  | tmul m n => simp [hσM.apply_apply, hσN.apply_apply]
  | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- Canonical induced additive involution on `M →ₗ[A] A` sending `φ` to `m ↦ τ (φ (σ_M m))`. -/
def dualRealStructure (hτ : Function.Involutive τ) (hσM : IsSemilinearRealStructure τ σ_M) :
    (M →ₗ[A] A) →+ (M →ₗ[A] A) where
  toFun φ :=
    { toFun := fun m ↦ τ (φ (σ_M m))
      map_add' := fun x y ↦ by rw [map_add, map_add, map_add]
      map_smul' := fun a x ↦ by
        simp only [hσM.map_smul, LinearMap.map_smul, smul_eq_mul, map_mul, hτ a,
          RingHom.id_apply] }
  map_zero' := by ext m; simp
  map_add' φ ψ := by ext m; simp

/-- Evaluating `PaperLib.AddMonoidHom.dualRealStructure hτ hσM φ` at `m : M`. -/
@[simp, grind =] theorem dualRealStructure_apply (hτ : Function.Involutive τ)
    (hσM : IsSemilinearRealStructure τ σ_M) (φ : M →ₗ[A] A) (m : M) :
    dualRealStructure hτ hσM φ m = τ (φ (σ_M m)) := by rfl

/-- `dualRealStructure hτ hσM` is a `τ`-semilinear real structure on `M →ₗ[A] A`. -/
theorem isSemilinearRealStructure_dualRealStructure (hτ : Function.Involutive τ)
    (hσM : IsSemilinearRealStructure τ σ_M) :
    IsSemilinearRealStructure τ (dualRealStructure hτ hσM) :=
  ⟨fun a φ ↦ by ext m; simp, fun φ ↦ by ext m; simp [hτ _, hσM.apply_apply]⟩

end TensorAndDual

section DihedralAndWitnesses

/-- The `G`-invariant additive subgroup `{m : M | ∀ g : G, g • m = m}`. -/
@[expose] def invariantAddSubgroup (G M : Type*) [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] : AddSubgroup M where
  carrier := {m : M | ∀ g : G, g • m = m}
  zero_mem' g := smul_zero g
  add_mem' {x y} (hx : ∀ g : G, g • x = x) (hy : ∀ g : G, g • y = y) g := by
    rw [smul_add, hx g, hy g]
  neg_mem' {x} (hx : ∀ g : G, g • x = x) g := by rw [smul_neg, hx g]

/-- Definitional unfolding of `PaperLib.AddMonoidHom.invariantAddSubgroup`. -/
lemma invariantAddSubgroup_def (G M : Type*) [Monoid G] [AddCommGroup M] [DistribMulAction G M] :
    (invariantAddSubgroup G M : Set M) = {m : M | ∀ g : G, g • m = m} := rfl

/-- An element `m : M` lies in `PaperLib.AddMonoidHom.invariantAddSubgroup G M` if and only if
every `g : G` fixes `m`. -/
@[grind =] theorem mem_invariantAddSubgroup_iff {G M : Type*} [Monoid G] [AddCommGroup M]
    [DistribMulAction G M] {m : M} : m ∈ invariantAddSubgroup G M ↔ ∀ g : G, g • m = m := Iff.rfl

/-- **Dihedral invariance of the `G`-fixed subgroup.** Under `σ_M (g • m) = g⁻¹ • σ_M m`, `σ_M`
preserves `invariantAddSubgroup G M`. -/
theorem map_mem_invariantAddSubgroup_of_dihedral {G M : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] (σ_M : M →+ M) (hdih : ∀ (g : G) (m : M), σ_M (g • m) = g⁻¹ • σ_M m)
    {m : M} (hm : m ∈ invariantAddSubgroup G M) : σ_M m ∈ invariantAddSubgroup G M := fun g ↦ by
  calc g • σ_M m = (g⁻¹)⁻¹ • σ_M m := by rw [inv_inv]
    _ = σ_M (g⁻¹ • m) := (hdih g⁻¹ m).symm
    _ = σ_M m := by rw [hm g⁻¹]

/-- Restricted additive endomorphism on `invariantAddSubgroup G M` under dihedral compatibility. -/
def restrictInvariantAddSubgroup {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]
    (σ_M : M →+ M) (hdih : ∀ (g : G) (m : M), σ_M (g • m) = g⁻¹ • σ_M m) :
    invariantAddSubgroup G M →+ invariantAddSubgroup G M where
  toFun x := ⟨σ_M x.1, map_mem_invariantAddSubgroup_of_dihedral σ_M hdih x.2⟩
  map_zero' := Subtype.ext (map_zero σ_M)
  map_add' x y := Subtype.ext (map_add σ_M x.1 y.1)

/-- Coercing `PaperLib.AddMonoidHom.restrictInvariantAddSubgroup σ_M hdih x` to `M` applies
`σ_M`. -/
@[simp, grind =] theorem coe_restrictInvariantAddSubgroup_apply {G M : Type*} [Group G]
    [AddCommGroup M] [DistribMulAction G M] (σ_M : M →+ M)
    (hdih : ∀ (g : G) (m : M), σ_M (g • m) = g⁻¹ • σ_M m) (x : invariantAddSubgroup G M) :
    (restrictInvariantAddSubgroup σ_M hdih x : M) = σ_M x.1 := by rfl

/-- Complex conjugation on `ℂ` defines a non-identity `starRingEnd ℂ`-semilinear real structure. -/
theorem exists_isSemilinearRealStructure_ne_id_complex :
    ∃ σ_M : ℂ →+ ℂ,
      IsSemilinearRealStructure (starRingEnd ℂ) σ_M ∧ σ_M ≠ _root_.AddMonoidHom.id ℂ := by
  refine ⟨(starRingEnd ℂ).toAddMonoidHom,
    ⟨fun a m ↦ by simp [smul_eq_mul], starRingEnd_self_apply⟩, fun h ↦ ?_⟩
  have hI : starRingEnd ℂ Complex.I = Complex.I := DFunLike.congr_fun h Complex.I
  rw [Complex.conj_I] at hI
  exact Complex.I_ne_zero (by linear_combination -hI / 2)

/-- On `ℂ × ℂ`, the quaternionic map `(u, v) ↦ (-conj v, conj u)` is `starRingEnd ℂ`-semilinear and
bijective yet is **not** a semilinear real structure since its square is `-id`. -/
theorem exists_semilinear_bijective_not_isSemilinearRealStructure :
    ∃ σ_M : (ℂ × ℂ) →+ (ℂ × ℂ),
      (∀ (c : ℂ) (p : ℂ × ℂ), σ_M (c • p) = starRingEnd ℂ c • σ_M p) ∧
        Function.Bijective σ_M ∧ ¬ IsSemilinearRealStructure (starRingEnd ℂ) σ_M := by
  let q : (ℂ × ℂ) →+ (ℂ × ℂ) :=
    { toFun := fun p ↦ (-starRingEnd ℂ p.2, starRingEnd ℂ p.1)
      map_zero' := by simp
      map_add' := fun p₁ p₂ ↦ by ext <;> simp [add_comm] }
  refine ⟨q, fun c p ↦ by ext <;> simp [q, mul_neg], ?_, ?_⟩
  · refine ⟨fun p₁ p₂ h ↦ ?_,
      fun p ↦ ⟨(starRingEnd ℂ p.2, -starRingEnd ℂ p.1), by ext <;> simp [q]⟩⟩
    ext
    · exact (starRingEnd ℂ).injective (congrArg Prod.snd h)
    · exact (starRingEnd ℂ).injective (neg_inj.mp (congrArg Prod.fst h))
  · rw [isSemilinearRealStructure_iff]; rintro ⟨-, hinv⟩
    have h1 : (-1 : ℂ) = 1 := by simpa [q] using congrArg Prod.fst (hinv (1, 0))
    norm_num at h1

end DihedralAndWitnesses

end AddMonoidHom

namespace AlgebraicGeometry

open TauCeti.AlgebraicGeometry
open scoped TauCeti.AlgebraicGeometry.WeilDivisor

section RealWeilDivisors

universe u

variable {X : Scheme.{u}}

/-- On the underlying topological space, an involutive scheme morphism `σ` (`σ ≫ σ = 𝟙 X`) satisfies
`σ.base (σ.base x) = x`. -/
theorem base_apply_apply_of_comp_eq_id {σ : X ⟶ X} (hσ : σ ≫ σ = 𝟙 X) (x : X) :
    σ.base (σ.base x) = x := by rw [← _root_.AlgebraicGeometry.Scheme.Hom.comp_apply, hσ]; rfl

/-- Every involutive scheme morphism `σ : X ⟶ X` (`σ ≫ σ = 𝟙 X`) preserves specialization
`Order.coheight` at every point `x : X`. -/
theorem coheight_base_of_comp_eq_id {σ : X ⟶ X} (hσ : σ ≫ σ = 𝟙 X) (x : X) :
    Order.coheight (σ.base x) = Order.coheight x :=
  have : CategoryTheory.IsIso σ := ⟨⟨σ, hσ, hσ⟩⟩
  coheight_eq_of_isOpenImmersion σ

/-- The involutive permutation of `CodimensionOnePoint X` induced by `σ ≫ σ = 𝟙 X`. -/
def codimensionOnePerm (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) : Equiv.Perm (CodimensionOnePoint X) where
  toFun P := ⟨σ.base P.1, (coheight_base_of_comp_eq_id hσ P.1).trans P.2⟩
  invFun P := ⟨σ.base P.1, (coheight_base_of_comp_eq_id hσ P.1).trans P.2⟩
  left_inv P := Subtype.ext (base_apply_apply_of_comp_eq_id hσ P.1)
  right_inv P := Subtype.ext (base_apply_apply_of_comp_eq_id hσ P.1)

/-- Coercing `codimensionOnePerm σ hσ P` to `X` gives `σ.base P.1`. -/
@[simp, grind =] theorem coe_codimensionOnePerm_apply (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (P : CodimensionOnePoint X) : (codimensionOnePerm σ hσ P : X) = σ.base P.1 := by rfl

/-- `codimensionOnePerm σ hσ` is its own equivalence inverse. -/
@[simp] theorem codimensionOnePerm_symm (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (codimensionOnePerm σ hσ).symm = codimensionOnePerm σ hσ := by rfl

/-- `codimensionOnePerm σ hσ` is its own group inverse in `Equiv.Perm (CodimensionOnePoint X)`. -/
@[simp] theorem codimensionOnePerm_inv (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    (codimensionOnePerm σ hσ)⁻¹ = codimensionOnePerm σ hσ := by rfl

/-- `codimensionOnePerm σ hσ` is involutive on `CodimensionOnePoint X`. -/
theorem codimensionOnePerm_involutive (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    Function.Involutive (codimensionOnePerm σ hσ) := fun P ↦
  Subtype.ext (base_apply_apply_of_comp_eq_id hσ P.1)

/-- Applying `codimensionOnePerm σ hσ` twice fixes every codimension-one point `P`. -/
@[simp, grind =] theorem codimensionOnePerm_apply_apply (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (P : CodimensionOnePoint X) :
    codimensionOnePerm σ hσ (codimensionOnePerm σ hσ P) = P := codimensionOnePerm_involutive σ hσ P

/-- Pullback of an algebraic cycle along an involutive scheme morphism `σ : X ⟶ X`. -/
noncomputable def algebraicCyclePullback (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : AlgebraicCycle X ℤ) : AlgebraicCycle X ℤ where
  toFun x := D (σ.base x)
  supportWithinDomain' := Set.subset_univ _
  supportLocallyFiniteWithinDomain' z _ := by
    obtain ⟨t, ht, hfin⟩ := D.supportLocallyFiniteWithinDomain' (σ.base z) (Set.mem_univ _)
    have hinj := Function.Involutive.injective (base_apply_apply_of_comp_eq_id hσ)
    exact ⟨σ.base ⁻¹' t, σ.continuous.continuousAt.preimage_mem_nhds ht,
      (hfin.preimage hinj.injOn).subset fun x hx ↦ ⟨hx.1, hx.2⟩⟩

/-- Evaluating `algebraicCyclePullback σ hσ D` at `x : X` returns `D (σ.base x)`. -/
@[simp, grind =] theorem algebraicCyclePullback_apply (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : AlgebraicCycle X ℤ) (x : X) : algebraicCyclePullback σ hσ D x = D (σ.base x) := by rfl

/-- `algebraicCyclePullback σ hσ` preserves codimension-one Weil divisors (`IsWeilDivisor`). -/
theorem isWeilDivisor_algebraicCyclePullback (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    {D : AlgebraicCycle X ℤ} (hD : D.IsWeilDivisor) :
    (algebraicCyclePullback σ hσ D).IsWeilDivisor := fun x hx ↦ by
  simpa [coheight_base_of_comp_eq_id hσ] using (hD hx : Order.coheight (σ.base x) = 1)

/-- **Involutive pullback automorphism `σ^* : Z¹(X) ≃+ Z¹(X)`** on `AlgebraicCycle.weilDivisors X ℤ`
sending `D` to `x ↦ D (σ.base x)`. -/
noncomputable def weilDivisorsPullback (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    AlgebraicCycle.weilDivisors X ℤ ≃+ AlgebraicCycle.weilDivisors X ℤ where
  toFun D := ⟨algebraicCyclePullback σ hσ D.1, isWeilDivisor_algebraicCyclePullback σ hσ D.2⟩
  invFun D := ⟨algebraicCyclePullback σ hσ D.1, isWeilDivisor_algebraicCyclePullback σ hσ D.2⟩
  left_inv D := Subtype.ext <| Function.locallyFinsuppWithin.ext fun x ↦
    congrArg D.1 (base_apply_apply_of_comp_eq_id hσ x)
  right_inv D := Subtype.ext <| Function.locallyFinsuppWithin.ext fun x ↦
    congrArg D.1 (base_apply_apply_of_comp_eq_id hσ x)
  map_add' _ _ := Subtype.ext <| Function.locallyFinsuppWithin.ext fun _ ↦ rfl

/-- Evaluating the underlying cycle of `weilDivisorsPullback σ hσ D` at `x : X`. -/
@[simp, grind =] theorem coe_weilDivisorsPullback_apply (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : AlgebraicCycle.weilDivisors X ℤ) (x : X) :
    (weilDivisorsPullback σ hσ D : AlgebraicCycle X ℤ) x =
      (D : AlgebraicCycle X ℤ) (σ.base x) := by rfl

/-- Evaluating the underlying cycle of `(weilDivisorsPullback σ hσ).symm D` at `x : X`. -/
@[simp, grind =] theorem coe_weilDivisorsPullback_symm_apply (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : AlgebraicCycle.weilDivisors X ℤ) (x : X) :
    ((weilDivisorsPullback σ hσ).symm D : AlgebraicCycle X ℤ) x =
      (D : AlgebraicCycle X ℤ) (σ.base x) := by rfl

/-- `weilDivisorsPullback σ hσ` is involutive on `AlgebraicCycle.weilDivisors X ℤ`. -/
theorem weilDivisorsPullback_involutive (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    Function.Involutive (weilDivisorsPullback σ hσ) := (weilDivisorsPullback σ hσ).left_inv

/-- Applying `weilDivisorsPullback σ hσ` twice fixes every Weil divisor `D`. -/
@[simp, grind =] theorem weilDivisorsPullback_apply_apply (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : AlgebraicCycle.weilDivisors X ℤ) :
    weilDivisorsPullback σ hσ (weilDivisorsPullback σ hσ D) = D :=
  weilDivisorsPullback_involutive σ hσ D

/-- `weilDivisorsPullback σ hσ` preserves and reflects effective Weil divisors in `Z¹(X)`. -/
theorem weilDivisorsPullback_nonneg_iff (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : AlgebraicCycle.weilDivisors X ℤ) :
    0 ≤ (weilDivisorsPullback σ hσ D : AlgebraicCycle X ℤ) ↔
      0 ≤ (D : AlgebraicCycle X ℤ) := by
  rw [Function.locallyFinsuppWithin.le_def, Function.locallyFinsuppWithin.le_def]
  exact ⟨fun h x ↦ by simpa [base_apply_apply_of_comp_eq_id hσ] using h (σ.base x),
    fun h x ↦ h (σ.base x)⟩

/-- **Involutive group automorphism on `SchemeWeilDivisor X`** induced by `σ ≫ σ = 𝟙 X`, sending
`D` to `codimensionOnePerm σ hσ • D`. -/
noncomputable def schemeWeilDivisorEquiv (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    SchemeWeilDivisor X ≃+ SchemeWeilDivisor X :=
  DistribMulAction.toAddEquiv (SchemeWeilDivisor X) (codimensionOnePerm σ hσ)

/-- Applying `schemeWeilDivisorEquiv σ hσ` to `D` acts by `codimensionOnePerm σ hσ`. -/
@[simp, grind =] theorem schemeWeilDivisorEquiv_apply (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : SchemeWeilDivisor X) :
    schemeWeilDivisorEquiv σ hσ D = codimensionOnePerm σ hσ • D := by rfl

/-- Applying `(schemeWeilDivisorEquiv σ hσ).symm` to `D` acts by `codimensionOnePerm σ hσ`. -/
@[simp, grind =] theorem schemeWeilDivisorEquiv_symm_apply (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : SchemeWeilDivisor X) :
    (schemeWeilDivisorEquiv σ hσ).symm D = codimensionOnePerm σ hσ • D := by
  change (codimensionOnePerm σ hσ)⁻¹ • D = codimensionOnePerm σ hσ • D; rw [codimensionOnePerm_inv]

/-- Evaluating `schemeWeilDivisorEquiv σ hσ D` at `P` reads `D (codimensionOnePerm σ hσ P)`. -/
@[grind =] theorem coeff_schemeWeilDivisorEquiv (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : SchemeWeilDivisor X) (P : CodimensionOnePoint X) :
    WeilDivisor.coeff (schemeWeilDivisorEquiv σ hσ D) P =
      WeilDivisor.coeff D (codimensionOnePerm σ hσ P) := by
  rw [schemeWeilDivisorEquiv_apply, WeilDivisor.coeff_smul, codimensionOnePerm_inv]; rfl

/-- `schemeWeilDivisorEquiv σ hσ` is involutive on `SchemeWeilDivisor X`. -/
theorem schemeWeilDivisorEquiv_involutive (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X) :
    Function.Involutive (schemeWeilDivisorEquiv σ hσ) := fun D ↦ by ext P; simp

/-- `schemeWeilDivisorEquiv σ hσ` preserves and reflects effective Weil divisors (`0 ≤ D`). -/
theorem schemeWeilDivisorEquiv_nonneg_iff (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : SchemeWeilDivisor X) : 0 ≤ schemeWeilDivisorEquiv σ hσ D ↔ 0 ≤ D :=
  WeilDivisor.smul_nonneg_iff (codimensionOnePerm σ hσ)

/-- Compatibility between `schemeWeilDivisorEquiv` and `weilDivisorsPullback` along
`SchemeWeilDivisor.toAlgebraicCycle`. -/
theorem toAlgebraicCycle_schemeWeilDivisorEquiv (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : SchemeWeilDivisor X) :
    SchemeWeilDivisor.toAlgebraicCycle (schemeWeilDivisorEquiv σ hσ D) =
      (weilDivisorsPullback σ hσ
        ⟨SchemeWeilDivisor.toAlgebraicCycle D,
          SchemeWeilDivisor.isWeilDivisor_toAlgebraicCycle D⟩ : AlgebraicCycle X ℤ) := by
  ext x; rw [coe_weilDivisorsPullback_apply]
  by_cases hx : Order.coheight x = 1
  · let P : CodimensionOnePoint X := ⟨x, hx⟩
    change SchemeWeilDivisor.toAlgebraicCycle (schemeWeilDivisorEquiv σ hσ D) P =
      SchemeWeilDivisor.toAlgebraicCycle D (codimensionOnePerm σ hσ P)
    rw [SchemeWeilDivisor.toAlgebraicCycle_apply, SchemeWeilDivisor.toAlgebraicCycle_apply]
    exact coeff_schemeWeilDivisorEquiv σ hσ D P
  · have hx' : Order.coheight (σ.base x) ≠ 1 := by rwa [coheight_base_of_comp_eq_id hσ]
    rw [SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ x hx,
      SchemeWeilDivisor.toAlgebraicCycle_apply_of_coheight_ne_one _ (σ.base x) hx']

/-- **Characterization of `σ`-invariant finitely supported Weil divisors.**
`codimensionOnePerm σ hσ • D = D ↔ ∀ P, D (codimensionOnePerm σ hσ P) = D P`. -/
theorem smul_codimensionOnePerm_eq_self_iff (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : SchemeWeilDivisor X) :
    codimensionOnePerm σ hσ • D = D ↔
      ∀ P : CodimensionOnePoint X, D (codimensionOnePerm σ hσ P) = D P :=
  (WeilDivisor.isBalanced_iff_smul_eq (codimensionOnePerm σ hσ) D).symm.trans
    WeilDivisor.isBalanced_iff

/-- Equivalence between `codimensionOnePerm σ hσ • D = D` and `WeilDivisor.IsBalanced`. -/
theorem smul_codimensionOnePerm_eq_self_iff_isBalanced (σ : X ⟶ X) (hσ : σ ≫ σ = 𝟙 X)
    (D : SchemeWeilDivisor X) :
    codimensionOnePerm σ hσ • D = D ↔
      WeilDivisor.IsBalanced (codimensionOnePerm σ hσ) D :=
  (WeilDivisor.isBalanced_iff_smul_eq (codimensionOnePerm σ hσ) D).symm

end RealWeilDivisors

end AlgebraicGeometry

namespace MvPolynomial

open _root_.MvPolynomial

section HasRealVariety

/-- An ideal `I : Ideal (MvPolynomial σ ℝ)` has a *real variety over `L`* when every common zero
`z : σ → L` of `I` has all coordinates in `Set.range (algebraMap ℝ L)`. -/
@[expose] def HasRealVariety (L : Type*) [CommRing L] [Algebra ℝ L] {σ : Type*}
    (I : Ideal (MvPolynomial σ ℝ)) : Prop :=
  ∀ z : σ → L, (∀ p ∈ I, aeval z p = 0) →
    ∀ i : σ, z i ∈ Set.range (algebraMap ℝ L)

/-- Definitional unfolding of `PaperLib.MvPolynomial.HasRealVariety`. -/
lemma hasRealVariety_def (L : Type*) [CommRing L] [Algebra ℝ L] {σ : Type*}
    (I : Ideal (MvPolynomial σ ℝ)) :
    HasRealVariety L I =
      (∀ z : σ → L, (∀ p ∈ I, aeval z p = 0) →
        ∀ i : σ, z i ∈ Set.range (algebraMap ℝ L)) := rfl

/-- Over a field extension `L / ℝ`, `HasRealVariety L I` means every point
`z ∈ MvPolynomial.zeroLocus L I` has coordinates in `Set.range (algebraMap ℝ L)`. -/
@[grind =] theorem hasRealVariety_iff {L : Type*} [Field L] [Algebra ℝ L] {σ : Type*}
    {I : Ideal (MvPolynomial σ ℝ)} :
    HasRealVariety L I ↔
      ∀ z ∈ zeroLocus L I, ∀ i : σ, z i ∈ Set.range (algebraMap ℝ L) := Iff.rfl

section FieldExtension

variable {L : Type*} [Field L] [Algebra ℝ L] {σ : Type*} {I : Ideal (MvPolynomial σ ℝ)}

/-- Whenever `HasRealVariety L I` holds over a field extension `L / ℝ`, `MvPolynomial.zeroLocus L I`
equals the coordinatewise image of `MvPolynomial.zeroLocus ℝ I` under `algebraMap ℝ L`. -/
theorem HasRealVariety.zeroLocus_eq_image (hI : HasRealVariety L I) :
    zeroLocus L I =
      (fun (x : σ → ℝ) (i : σ) ↦ algebraMap ℝ L (x i)) '' zeroLocus ℝ I := by
  ext z; constructor
  · intro hz
    choose x hx using hasRealVariety_iff.mp hI z hz
    refine ⟨x, fun p hp ↦ (algebraMap ℝ L).injective ?_, funext hx⟩
    rw [map_zero, ← aeval_algebraMap_apply L x p]
    exact (congrArg (fun y ↦ aeval y p) (funext hx)).trans (hz p hp)
  · rintro ⟨x, hx, rfl⟩ p hp
    exact (aeval_algebraMap_apply L x p).trans (by rw [hx p hp, map_zero])

/-- Whenever `HasRealVariety L I` holds over a field extension `L / ℝ`, the real vanishing ideals
of `zeroLocus ℝ I` and `zeroLocus L I` coincide. -/
theorem HasRealVariety.vanishingIdeal_zeroLocus_real_eq (hI : HasRealVariety L I) :
    vanishingIdeal ℝ (zeroLocus ℝ I) =
      vanishingIdeal ℝ (zeroLocus L I) := by
  rw [hI.zeroLocus_eq_image]; ext p
  simp only [mem_vanishingIdeal_iff, Set.mem_image, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂]
  have hcomp : ∀ x : σ → ℝ,
      aeval (fun i ↦ algebraMap ℝ L (x i)) p =
        algebraMap ℝ L (aeval x p) :=
    fun x ↦ aeval_algebraMap_apply L x p
  exact ⟨fun hp x hx ↦ by rw [hcomp x, hp x hx, map_zero],
    fun hp x hx ↦ (algebraMap ℝ L).injective
      ((hcomp x).symm.trans ((hp x hx).trans (map_zero (algebraMap ℝ L)).symm))⟩

/-- **Real Nullstellensatz for ideals with real varieties.** If `L / ℝ` is algebraically closed,
`σ` is finite, and `HasRealVariety L I` holds, then
`MvPolynomial.vanishingIdeal ℝ (MvPolynomial.zeroLocus ℝ I) = I.radical`. -/
theorem HasRealVariety.vanishingIdeal_zeroLocus_eq_radical (hI : HasRealVariety L I)
    [IsAlgClosed L] [Finite σ] :
    vanishingIdeal ℝ (zeroLocus ℝ I) = I.radical :=
  hI.vanishingIdeal_zeroLocus_real_eq.trans
    (_root_.MvPolynomial.vanishingIdeal_zeroLocus_eq_radical I)

/-- When `L / ℝ` is algebraically closed, `σ` is finite, `HasRealVariety L I` holds, and `I` is
radical, `MvPolynomial.vanishingIdeal ℝ (MvPolynomial.zeroLocus ℝ I) = I`. -/
theorem HasRealVariety.vanishingIdeal_zeroLocus_eq_self (hI : HasRealVariety L I)
    [IsAlgClosed L] [Finite σ] (hrad : I.IsRadical) :
    vanishingIdeal ℝ (zeroLocus ℝ I) = I :=
  hI.vanishingIdeal_zeroLocus_eq_radical.trans hrad.radical

end FieldExtension

/-- Over any integral domain `ℝ`-algebra `L`, every ideal containing `X i ^ 2 - X i` for all `i : σ`
satisfies `HasRealVariety L I`. -/
theorem hasRealVariety_of_X_sq_sub_X_mem (L : Type*) [CommRing L] [IsDomain L] [Algebra ℝ L]
    {σ : Type*} {I : Ideal (MvPolynomial σ ℝ)}
    (hmem : ∀ i : σ, X i ^ 2 - X i ∈ I) :
    HasRealVariety L I := by
  intro z hz i
  have hzi := hz (X i ^ 2 - X i) (hmem i)
  simp only [map_sub, map_pow, aeval_X] at hzi
  rcases mul_eq_zero.mp (show z i * (z i - 1) = 0 by linear_combination hzi) with h0 | h1
  · exact ⟨0, by simp [h0]⟩
  · exact ⟨1, by rw [map_one, sub_eq_zero.mp h1]⟩

/-- `Ideal.span (Set.range MvPolynomial.X)` in `MvPolynomial σ ℝ` satisfies `HasRealVariety ℂ`. -/
theorem hasRealVariety_span_range_X_complex {σ : Type*} :
    HasRealVariety ℂ (Ideal.span (Set.range (X : σ → MvPolynomial σ ℝ))) := by
  rw [hasRealVariety_iff]; intro z hz i; rw [zeroLocus_span] at hz
  exact ⟨0, by simpa using (hz (X i) ⟨i, rfl⟩).symm⟩

/-- When `σ` is nonempty, `Ideal.span (Set.range fun i : σ ↦ MvPolynomial.X i ^ 2 + 1)` does **not**
satisfy `HasRealVariety ℂ`. -/
theorem not_hasRealVariety_span_range_X_sq_add_one_complex {σ : Type*} [Nonempty σ] :
    ¬ HasRealVariety ℂ
      (Ideal.span (Set.range fun i : σ ↦ (X i : MvPolynomial σ ℝ) ^ 2 + 1)) := by
  rw [hasRealVariety_iff]; intro h; obtain ⟨i₀⟩ := ‹Nonempty σ›
  have hz : (fun _ : σ ↦ Complex.I) ∈
      zeroLocus ℂ
        (Ideal.span (Set.range fun i : σ ↦ (X i : MvPolynomial σ ℝ) ^ 2 + 1)) := by
    rw [zeroLocus_span]; rintro p ⟨i, rfl⟩; simp
  obtain ⟨r, hr⟩ := h (fun _ ↦ Complex.I) hz i₀
  have him := congrArg Complex.im hr; simp at him

end HasRealVariety

end MvPolynomial

end PaperLib
