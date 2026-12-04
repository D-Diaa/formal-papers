/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.AuslanderReiten.Sequence
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.Algebra.Module.AuslanderReiten.DualPresentation
public import TauCeti.Algebra.Module.Injective.Envelope.Basic
public import TauCeti.Algebra.Module.Nakayama.Hom
public import TauCeti.Examples.CategoryTheory.Exact.AlmostSplit
public import TauCeti.RingTheory.MatlisDuality.Basic

import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Module.FinitePresentation
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.LocalRing.RingHom.Basic
import Mathlib.RingTheory.Noetherian.Basic
import TauCeti.Algebra.Category.ModuleCat.Algebra
import TauCeti.Algebra.Category.ModuleCat.MatlisDuality.Basic
import TauCeti.Algebra.Category.ModuleCat.MatlisDuality.FiniteLength
import TauCeti.Algebra.Module.AuslanderReiten.DoubleTranspose.Recovery
import TauCeti.Algebra.Module.AuslanderReiten.FinitePresentation
import TauCeti.Algebra.Module.AuslanderReiten.Inverse
import TauCeti.Algebra.Module.AuslanderReiten.ProjectiveSummand
import TauCeti.Algebra.Module.Dual.Indecomposable
import TauCeti.Algebra.Module.Dual.ProjectiveInjective
import TauCeti.Algebra.Module.Injective.DivisionRing
import TauCeti.CategoryTheory.AlmostSplit.Equivalence
import TauCeti.CategoryTheory.AlmostSplit.Irreducible
import TauCeti.CategoryTheory.AlmostSplit.Minimal
import TauCeti.CategoryTheory.AlmostSplit.Uniqueness
import TauCeti.LinearAlgebra.Dual.End
import TauCeti.LinearAlgebra.Dual.Opposite
import TauCeti.RingTheory.Artinian.FiniteLength
import TauCeti.RingTheory.MatlisDuality.ArtinAlgebra
import TauCeti.RingTheory.MatlisDuality.FiniteLength
import TauCeti.RingTheory.MatlisDuality.Semilocal

/-!
# Artin Algebras, Matlis Duality, Nakayama Functor, Auslander Transpose, and Almost Split Sequences

This module develops the foundational representation theory of Artin algebras under standard Lean
axioms, unifying five core pillars of Auslander–Reiten theory on canonical `Mathlib`, `TauCeti`,
and `PaperLib` carriers:

1. **Artin `R`-algebras and Matlis/standard contravariant duality (`ArtinAlgebraDuality`)**:
   An Artin `R`-algebra `A` (a ring finitely generated as a module over a commutative Artinian
   ring `R`) equipped with an injective envelope `ι : R ⧸ J(R) →ₗ[R] E` admits a contravariant
   Matlis duality `D = Hom_R(-, E)` exchanging finitely generated left and right `A`-modules.
   We provide canonical constructors for every finite-dimensional algebra over a field `k`
   (`ArtinAlgebraDuality.ofField`) and for the non-field local Artinian ring `ZMod 4`
   (`artinAlgebraDualityZModFour`), and prove double-dual reflexivity, Hom-space duality,
   endomorphism-ring anti-isomorphism, projective/injective duality, and preservation of
   indecomposability.
2. **Nakayama functor (`nakayamaFunctor_projToInj_equiv`)**:
   For an Artin `R`-algebra `A` with Matlis duality `D`, we construct the covariant Nakayama
   functor `ν(P) = D(Hom_A(P, A))` and its quasi-inverse `ν⁻¹(I) = Hom_{Aᵐᵒᵖ}(D(I), A)`, prove
   functoriality, full faithfulness on finitely generated projectives, unit/counit isomorphisms
   `ν⁻¹(ν(P)) ≃ₗ[A] P` and `ν(ν⁻¹(I)) ≃ₗ[A] I`, preservation of indecomposability, and the
   Nakayama Hom adjunction `D Hom_A(P, N) ≃ₗ Hom_A(N, ν(P))` over fields and Artin rings.
3. **Auslander transpose and Auslander–Reiten translate (`auslanderTranspose_nonproj_duality`)**:
   From a minimal projective presentation `P₁ → P₀ → M → 0`, we establish the vanishing,
   uniqueness up to isomorphism, indecomposability, non-injectivity, double-transpose recovery
   `Tr(Tr M) ≃ M`, and bijective correspondence on isomorphism classes between indecomposable
   non-projective and indecomposable non-injective finitely generated modules induced by
   `τ = D ∘ Tr`.
4. **Almost split short exact sequences (`AlmostSplitShortExact`,
   `almostSplit_uniqueness_upToIso`)**:
   We define `AlmostSplitShortExact` for short complexes in a preadditive category, establish
   non-splitness, indecomposability and local endomorphism rings of both end terms, irreducibility
   of both structural morphisms, local-endomorphism-ring one-sided criteria, duality and
   equivalence transport, two-sided sharp uniqueness up to short-exact isomorphism determined by
   either end term (`almostSplit_uniqueness_upToIso`), and existence over Artin algebras and
   finite-dimensional algebras.
5. **Concrete non-vacuity witnesses**:
   We exhibit concrete witnesses of `ArtinAlgebraDuality` on `DualNumber k` and `ZMod 4`, of
   `AlmostSplitShortExact` on `0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0` and `0 → k → k[ε]/(ε²) → k → 0`,
   and of `τ` on the simple non-projective module `k` over `DualNumber k`.

## References

* M. Auslander, I. Reiten, S. O. Smalø, *Representation Theory of Artin Algebras*,
  Cambridge Studies in Advanced Mathematics 36, Cambridge University Press (1995),
  Chapters II–V.
* I. Assem, D. Simson, A. Skowroński, *Elements of the Representation Theory of Associative
  Algebras*, Vol. 1, London Mathematical Society Student Texts 65 (2006), Chapters III–IV.
-/

public section

noncomputable section

namespace RepresentationTheory.ArtinBurnsideKolchin

open CategoryTheory CategoryTheory.Limits MulOpposite TauCeti TauCeti.MatlisDual
open scoped ModuleCat.Algebra

universe u v w t

/-! ### Section 1: Artin `R`-Algebras and Matlis Contravariant Duality -/

section ArtinDuality

/-- An Artin `R`-algebra `A` equipped with a Matlis duality cogenerator `E`, witnessed by an
injective envelope `envelopeMap : R ⧸ Ring.jacobson R →ₗ[R] E`. For a finite-dimensional algebra
over a field `k`, taking `R = E = k` recovers the standard vector-space duality `Hom_k(-, k)`. -/
structure ArtinAlgebraDuality (R : Type u) [CommRing R] [IsArtinianRing R]
    (A : Type v) [Ring A] [Algebra R A] [Module.Finite R A]
    (E : Type w) [AddCommGroup E] [Module R E] [Small.{w} R] where
  /-- The inclusion of the semisimple quotient `R ⧸ J(R)` into its injective envelope `E`. -/
  envelopeMap : R ⧸ Ring.jacobson R →ₗ[R] E
  /-- `envelopeMap` exhibits `E` as an injective envelope of `R ⧸ J(R)`. -/
  isInjectiveEnvelope : IsInjectiveEnvelope envelopeMap

namespace ArtinAlgebraDuality

/-- Every Artin `R`-algebra admits a Matlis duality cogenerator `E` in the same universe as `R`. -/
theorem exists_duality (R : Type u) [CommRing R] [IsArtinianRing R]
    (A : Type v) [Ring A] [Algebra R A] [Module.Finite R A] :
    ∃ (E : Type u) (_ : AddCommGroup E) (_ : Module R E),
      Nonempty (ArtinAlgebraDuality R A E) := by
  obtain ⟨E, _, _, ι, hι, -⟩ := exists_isInjectiveEnvelope_quotient_jacobson R
  exact ⟨E, inferInstance, inferInstance, ⟨⟨ι, hι⟩⟩⟩

/-- Every finite-dimensional algebra `A` over a field `k` carries the canonical standard duality
with `R = E = k`. -/
def ofField (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A] [Module.Finite k A] :
    ArtinAlgebraDuality k A k where
  envelopeMap :=
    have hbot : Ring.jacobson k = ⊥ := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.maximalIdeal_eq_bot]
    (Submodule.quotEquivOfEqBot (Ring.jacobson k) hbot).toLinearMap
  isInjectiveEnvelope := by
    have hbot : Ring.jacobson k = ⊥ := by
      rw [IsLocalRing.ringJacobson_eq_maximalIdeal, IsLocalRing.maximalIdeal_eq_bot]
    refine ⟨inferInstance, (Submodule.quotEquivOfEqBot _ hbot).injective, ?_⟩
    rw [LinearMap.range_eq_top.mpr (Submodule.quotEquivOfEqBot _ hbot).surjective]
    exact isEssential_top

/-- Evaluation of the canonical field duality envelope map on a quotient class. -/
@[simp]
theorem ofField_envelopeMap_mk (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A]
    [Module.Finite k A] (x : k) :
    (ofField k A).envelopeMap (Ideal.Quotient.mk (Ring.jacobson k) x) = x := by
  dsimp [ofField]
  exact Submodule.quotEquivOfEqBot_apply_mk (Ring.jacobson k) _ x

variable {R : Type u} [CommRing R] [IsArtinianRing R]
  {A : Type v} [Ring A] [Algebra R A] [Module.Finite R A]
  {E : Type w} [AddCommGroup E] [Module R E] [Small.{w} R]

/-- Extensionality for `ArtinAlgebraDuality`: two duality structures with the same injective
envelope map coincide. -/
@[ext]
theorem ext {D₁ D₂ : ArtinAlgebraDuality R A E} (h : D₁.envelopeMap = D₂.envelopeMap) :
    D₁ = D₂ := by
  cases D₁; cases D₂; cases h; rfl

/-- The Matlis duality cogenerator `E` is an injective `R`-module. -/
theorem moduleInjective_cogenerator (D : ArtinAlgebraDuality R A E) : Module.Injective R E :=
  D.isInjectiveEnvelope.moduleInjective

/-- The Matlis duality cogenerator `E` has finite length over `R`. -/
theorem isFiniteLength_cogenerator (D : ArtinAlgebraDuality R A E) : IsFiniteLength R E :=
  D.isInjectiveEnvelope.isFiniteLength_quotient_jacobson

/-- An Artin `R`-algebra `A` is left Artinian. -/
theorem isArtinianRing_algebra (_D : ArtinAlgebraDuality R A E) : IsArtinianRing A :=
  IsArtinianRing.of_finite R A

/-- The opposite ring `Aᵐᵒᵖ` of an Artin `R`-algebra `A` is left Artinian. -/
theorem isArtinianRing_algebra_op (_D : ArtinAlgebraDuality R A E) : IsArtinianRing Aᵐᵒᵖ :=
  IsArtinianRing.of_finite R Aᵐᵒᵖ

/-- Matlis duality preserves finite generation from left `A`-modules to right `A`-modules. -/
theorem finite_dual (D : ArtinAlgebraDuality R A E) (M : Type t)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M] :
    Module.Finite Aᵐᵒᵖ (MatlisDual R E M) :=
  D.isInjectiveEnvelope.finite_op_matlisDual (A := A) (N := M)

/-- Matlis duality preserves finite generation from right `A`-modules to left `A`-modules. -/
theorem finite_dual_op (D : ArtinAlgebraDuality R A E) (N : Type t)
    [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N] :
    Module.Finite A (MatlisDual R E N) :=
  D.isInjectiveEnvelope.finite_matlisDual_of_finite_op (A := A) (N := N)

/-- Double-dual reflexivity `M ≃ₗ[A] D(D M)` for any finitely generated left `A`-module `M`. -/
def evalEquiv (D : ArtinAlgebraDuality R A E) (M : Type t)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M] :
    M ≃ₗ[A] MatlisDual R E (MatlisDual R E M) :=
  have : Module.Injective R E := D.moduleInjective_cogenerator
  MatlisDual.evalEquiv (A := A) D.isInjectiveEnvelope.length_quotient_linearMap_eq_one
    (isFiniteLength_of_finite_trans R A M)

/-- Double-dual evaluation on a left `A`-module acts by evaluating a dual functional at `x`. -/
@[simp]
theorem evalEquiv_apply (D : ArtinAlgebraDuality R A E) (M : Type t)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M]
    (x : M) (φ : MatlisDual R E M) :
    equivLinearMap R E _ (D.evalEquiv M x) φ = equivLinearMap R E M φ x := by
  have : Module.Injective R E := D.moduleInjective_cogenerator
  exact MatlisDual.evalEquiv_apply (A := A) D.isInjectiveEnvelope.length_quotient_linearMap_eq_one
    (isFiniteLength_of_finite_trans R A M) x φ

/-- Double-dual reflexivity `N ≃ₗ[Aᵐᵒᵖ] D(D N)` for any finitely generated right `A`-module `N`. -/
def evalEquivOp (D : ArtinAlgebraDuality R A E) (N : Type t)
    [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N] :
    N ≃ₗ[Aᵐᵒᵖ] MatlisDual R E (MatlisDual R E N) :=
  have : Module.Injective R E := D.moduleInjective_cogenerator
  MatlisDual.evalEquivOp (A := A) D.isInjectiveEnvelope.length_quotient_linearMap_eq_one
    (isFiniteLength_of_finite_trans R Aᵐᵒᵖ N)

/-- Double-dual evaluation on a right `A`-module acts by evaluating a dual functional at `x`. -/
@[simp]
theorem evalEquivOp_apply (D : ArtinAlgebraDuality R A E) (N : Type t)
    [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N] (x : N) (φ : MatlisDual R E N) :
    equivLinearMap R E _ (D.evalEquivOp N x) φ = equivLinearMap R E N φ x := by
  have : Module.Injective R E := D.moduleInjective_cogenerator
  exact MatlisDual.evalEquivOp_apply (A := A) D.isInjectiveEnvelope.length_quotient_linearMap_eq_one
    (isFiniteLength_of_finite_trans R Aᵐᵒᵖ N) x φ

/-- Naturality of double-dual reflexivity for left `A`-module homomorphisms. -/
theorem evalEquiv_naturality (D : ArtinAlgebraDuality R A E) {M M' : Type*}
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M]
    [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M'] [Module.Finite A M']
    (g : M →ₗ[A] M') (x : M) :
    MatlisDual.mapOp (MatlisDual.map (R := R) (E := E) g) (D.evalEquiv M x) =
      D.evalEquiv M' (g x) := by
  ext φ
  simp [MatlisDual.mapOp_apply, MatlisDual.map_apply]

/-- Naturality of double-dual reflexivity for right `A`-module homomorphisms. -/
theorem evalEquivOp_naturality (D : ArtinAlgebraDuality R A E) {N N' : Type*}
    [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N]
    [AddCommGroup N'] [Module R N'] [Module Aᵐᵒᵖ N'] [IsScalarTower R Aᵐᵒᵖ N']
    [Module.Finite Aᵐᵒᵖ N']
    (g : N →ₗ[Aᵐᵒᵖ] N') (x : N) :
    MatlisDual.map (MatlisDual.mapOp (R := R) (E := E) g) (D.evalEquivOp N x) =
      D.evalEquivOp N' (g x) := by
  ext φ
  simp [MatlisDual.map_apply, MatlisDual.mapOp_apply]

/-- Contravariant Hom-space duality `(M →ₗ[A] M') ≃ₗ[R] (D M' →ₗ[Aᵐᵒᵖ] D M)` for finitely
generated left `A`-modules. -/
def dualHomEquiv (D : ArtinAlgebraDuality R A E) (M M' : Type*)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M]
    [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M'] [Module.Finite A M'] :
    (M →ₗ[A] M') ≃ₗ[R] (MatlisDual R E M' →ₗ[Aᵐᵒᵖ] MatlisDual R E M) where
  toFun g := MatlisDual.map (R := R) (E := E) g
  invFun h :=
    (D.evalEquiv M').symm.toLinearMap ∘ₗ
      (MatlisDual.mapOp (R := R) (E := E) h ∘ₗ (D.evalEquiv M).toLinearMap)
  map_add' g₁ g₂ := by ext φ x; simp [MatlisDual.map_apply]
  map_smul' r g := by
    ext φ x
    simp only [MatlisDual.map_apply, LinearMap.smul_apply, RingHom.id_apply]
    simp [map_smul]
  left_inv g := by
    ext x
    apply (D.evalEquiv M').injective
    simp [D.evalEquiv_naturality]
  right_inv h := by
    ext φ x
    have hx := D.evalEquiv_apply M'
      ((D.evalEquiv M').symm (MatlisDual.mapOp (R := R) (E := E) h (D.evalEquiv M x))) φ
    simpa [MatlisDual.map_apply, MatlisDual.mapOp_apply] using hx.symm

/-- `dualHomEquiv` acts by contravariant Matlis dualization `MatlisDual.map`. -/
@[simp]
theorem dualHomEquiv_apply (D : ArtinAlgebraDuality R A E) {M M' : Type*}
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M]
    [AddCommGroup M'] [Module R M'] [Module A M'] [IsScalarTower R A M'] [Module.Finite A M']
    (g : M →ₗ[A] M') :
    D.dualHomEquiv M M' g = MatlisDual.map (R := R) (E := E) g := by
  simp [dualHomEquiv]

/-- Contravariant Hom-space duality `(N →ₗ[Aᵐᵒᵖ] N') ≃ₗ[R] (D N' →ₗ[A] D N)` for finitely
generated right `A`-modules. -/
def dualHomEquivOp (D : ArtinAlgebraDuality R A E) (N N' : Type*)
    [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N]
    [AddCommGroup N'] [Module R N'] [Module Aᵐᵒᵖ N'] [IsScalarTower R Aᵐᵒᵖ N']
    [Module.Finite Aᵐᵒᵖ N'] :
    (N →ₗ[Aᵐᵒᵖ] N') ≃ₗ[R] (MatlisDual R E N' →ₗ[A] MatlisDual R E N) where
  toFun g := MatlisDual.mapOp (R := R) (E := E) g
  invFun h :=
    (D.evalEquivOp N').symm.toLinearMap ∘ₗ
      (MatlisDual.map (R := R) (E := E) h ∘ₗ (D.evalEquivOp N).toLinearMap)
  map_add' g₁ g₂ := by ext φ x; simp [MatlisDual.mapOp_apply]
  map_smul' r g := by
    ext φ x
    simp only [MatlisDual.mapOp_apply, LinearMap.smul_apply, RingHom.id_apply]
    simp [map_smul]
  left_inv g := by
    ext x
    apply (D.evalEquivOp N').injective
    simp [D.evalEquivOp_naturality]
  right_inv h := by
    ext φ x
    have hx := D.evalEquivOp_apply N'
      ((D.evalEquivOp N').symm (MatlisDual.map (R := R) (E := E) h (D.evalEquivOp N x))) φ
    simpa [MatlisDual.mapOp_apply, MatlisDual.map_apply] using hx.symm

/-- `dualHomEquivOp` acts by contravariant Matlis dualization `MatlisDual.mapOp`. -/
@[simp]
theorem dualHomEquivOp_apply (D : ArtinAlgebraDuality R A E) {N N' : Type*}
    [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N]
    [AddCommGroup N'] [Module R N'] [Module Aᵐᵒᵖ N'] [IsScalarTower R Aᵐᵒᵖ N']
    [Module.Finite Aᵐᵒᵖ N'] (g : N →ₗ[Aᵐᵒᵖ] N') :
    D.dualHomEquivOp N N' g = MatlisDual.mapOp (R := R) (E := E) g := by
  simp [dualHomEquivOp]

/-- Matlis duality induces a ring anti-isomorphism `(End_A(M))ᵐᵒᵖ ≃+* End_{Aᵐᵒᵖ}(D M)` for any
finitely generated left `A`-module `M`. -/
def endRingEquiv (D : ArtinAlgebraDuality R A E) (M : Type*)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M] :
    (Module.End A M)ᵐᵒᵖ ≃+* Module.End Aᵐᵒᵖ (MatlisDual R E M) :=
  RingEquiv.ofBijective
    ({ toFun := fun f ↦ MatlisDual.map (R := R) (E := E) f.unop
       map_one' := MatlisDual.map_id
       map_mul' := fun f g ↦ MatlisDual.map_comp g.unop f.unop
       map_zero' := by ext φ x; simp [MatlisDual.map_apply]
       map_add' := fun f g ↦ by ext φ x; simp [MatlisDual.map_apply] } :
      (Module.End A M)ᵐᵒᵖ →+* Module.End Aᵐᵒᵖ (MatlisDual R E M))
    ⟨fun f g h ↦ unop_injective ((D.dualHomEquiv M M).injective h),
     fun h ↦ ⟨op ((D.dualHomEquiv M M).symm h), (D.dualHomEquiv M M).apply_symm_apply h⟩⟩

/-- Matlis duality induces a ring anti-isomorphism `(End_{Aᵐᵒᵖ}(N))ᵐᵒᵖ ≃+* End_A(D N)` for any
finitely generated right `A`-module `N`. -/
def endRingEquivOp (D : ArtinAlgebraDuality R A E) (N : Type*)
    [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N] :
    (Module.End Aᵐᵒᵖ N)ᵐᵒᵖ ≃+* Module.End A (MatlisDual R E N) :=
  RingEquiv.ofBijective
    ({ toFun := fun f ↦ MatlisDual.mapOp (R := R) (E := E) f.unop
       map_one' := MatlisDual.mapOp_id
       map_mul' := fun f g ↦ MatlisDual.mapOp_comp g.unop f.unop
       map_zero' := by ext φ x; simp [MatlisDual.mapOp_apply]
       map_add' := fun f g ↦ by ext φ x; simp [MatlisDual.mapOp_apply] } :
      (Module.End Aᵐᵒᵖ N)ᵐᵒᵖ →+* Module.End A (MatlisDual R E N))
    ⟨fun f g h ↦ unop_injective ((D.dualHomEquivOp N N).injective h),
     fun h ↦ ⟨op ((D.dualHomEquivOp N N).symm h), (D.dualHomEquivOp N N).apply_symm_apply h⟩⟩

/-- A finitely generated left `A`-module is projective iff its Matlis dual is injective. -/
theorem injective_dual_iff_projective (D : ArtinAlgebraDuality R A E) (M : Type t)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M] :
    Module.Injective Aᵐᵒᵖ (MatlisDual R E M) ↔ Module.Projective A M :=
  D.isInjectiveEnvelope.moduleInjective_op_matlisDual_iff_projective (A := A) (N := M)

/-- A finitely generated right `A`-module is projective iff its Matlis dual is injective. -/
theorem injective_dual_op_iff_projective (D : ArtinAlgebraDuality R A E) (N : Type t)
    [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N] :
    Module.Injective A (MatlisDual R E N) ↔ Module.Projective Aᵐᵒᵖ N :=
  D.isInjectiveEnvelope.moduleInjective_matlisDual_iff_projective_op (A := A) (N := N)

/-- A finitely generated left `A`-module is injective iff its Matlis dual is projective. -/
theorem projective_dual_iff_injective (D : ArtinAlgebraDuality R A E) (M : Type t) [Small.{t} A]
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M] :
    Module.Projective Aᵐᵒᵖ (MatlisDual R E M) ↔ Module.Injective A M :=
  D.isInjectiveEnvelope.moduleProjective_op_matlisDual_iff_injective (A := A) (N := M)

/-- A finitely generated right `A`-module is injective iff its Matlis dual is projective. -/
theorem projective_dual_op_iff_injective (D : ArtinAlgebraDuality R A E) (N : Type t) [Small.{t} A]
    [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N] :
    Module.Projective A (MatlisDual R E N) ↔ Module.Injective Aᵐᵒᵖ N :=
  D.isInjectiveEnvelope.moduleProjective_matlisDual_iff_injective_op (A := A) (N := N)

private theorem nontrivial_end_iff (S M : Type*) [Ring S] [AddCommGroup M] [Module S M] :
    Nontrivial M ↔ Nontrivial (Module.End S M) := by
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨x, hx⟩ := exists_ne (0 : M)
    exact ⟨⟨1, 0, fun h10 ↦ hx (by simpa using LinearMap.congr_fun h10 x)⟩⟩
  · by_contra hsub
    rw [not_nontrivial_iff_subsingleton] at hsub
    obtain ⟨f, g, hfg⟩ := h
    exact hfg (Subsingleton.elim f g)

private theorem isIndecomposableModule_iff_of_endRingEquiv {S₁ S₂ : Type*} [Ring S₁] [Ring S₂]
    {M₁ M₂ : Type*} [AddCommGroup M₁] [Module S₁ M₁] [AddCommGroup M₂] [Module S₂ M₂]
    (e : (Module.End S₁ M₁)ᵐᵒᵖ ≃+* Module.End S₂ M₂) :
    IsIndecomposableModule S₂ M₂ ↔ IsIndecomposableModule S₁ M₁ := by
  rw [isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem,
    isIndecomposableModule_iff_nontrivial_and_forall_isIdempotentElem]
  have hnt : Nontrivial M₂ ↔ Nontrivial M₁ := by
    rw [nontrivial_end_iff S₂ M₂, nontrivial_end_iff S₁ M₁]
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · obtain ⟨a, b, hab⟩ := e.symm.injective.nontrivial
      exact ⟨⟨a.unop, b.unop, fun h ↦ hab (unop_injective h)⟩⟩
    · have : Nontrivial (Module.End S₁ M₁)ᵐᵒᵖ := MulOpposite.op_injective.nontrivial
      exact e.injective.nontrivial
  refine ⟨fun ⟨h2, hid⟩ ↦ ⟨hnt.mp h2, fun f hf ↦ ?_⟩, fun ⟨h1, hid⟩ ↦ ⟨hnt.mpr h1, fun g hg ↦ ?_⟩⟩
  · have hfe : IsIdempotentElem (e (op f)) := by
      change e (op f) * e (op f) = e (op f)
      rw [← map_mul, ← op_mul, hf.eq]
    rcases hid (e (op f)) hfe with h0 | h1
    · left; exact op_injective (e.injective (by simpa using h0))
    · right; exact op_injective (e.injective (by simpa using h1))
  · have hge : IsIdempotentElem (e.symm g).unop := by
      change (e.symm g).unop * (e.symm g).unop = (e.symm g).unop
      have hmul : e.symm g * e.symm g = e.symm g := by rw [← map_mul, hg.eq]
      simpa [MulOpposite.unop_mul] using congrArg unop hmul
    rcases hid (e.symm g).unop hge with h0 | h1
    · left
      have : e.symm g = 0 := unop_injective (by simpa using h0)
      simpa [this] using (e.apply_symm_apply g).symm
    · right
      have : e.symm g = 1 := unop_injective (by simpa using h1)
      simpa [this] using (e.apply_symm_apply g).symm

/-- Matlis duality preserves indecomposability of finitely generated left `A`-modules. -/
theorem isIndecomposableModule_dual_iff (D : ArtinAlgebraDuality R A E) (M : Type*)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M] :
    IsIndecomposableModule Aᵐᵒᵖ (MatlisDual R E M) ↔ IsIndecomposableModule A M :=
  isIndecomposableModule_iff_of_endRingEquiv (D.endRingEquiv M)

/-- Matlis duality preserves indecomposability of finitely generated right `A`-modules. -/
theorem isIndecomposableModule_dual_op_iff (D : ArtinAlgebraDuality R A E) (N : Type*)
    [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N] :
    IsIndecomposableModule A (MatlisDual R E N) ↔ IsIndecomposableModule Aᵐᵒᵖ N :=
  isIndecomposableModule_iff_of_endRingEquiv (D.endRingEquivOp N)

/-- A finitely generated left `A`-module is zero iff its Matlis dual is zero. -/
theorem subsingleton_dual_iff (D : ArtinAlgebraDuality R A E) (M : Type*)
    [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower R A M] [Module.Finite A M] :
    Subsingleton (MatlisDual R E M) ↔ Subsingleton M := by
  constructor
  · intro h
    have : Subsingleton (MatlisDual R E (MatlisDual R E M)) := by
      refine ⟨fun φ ψ ↦ ?_⟩
      ext f
      rw [Subsingleton.elim f 0, map_zero, map_zero]
    exact (D.evalEquiv M).toEquiv.subsingleton
  · intro h
    refine ⟨fun φ ψ ↦ ?_⟩
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]

/-- A finitely generated right `A`-module is zero iff its Matlis dual is zero. -/
theorem subsingleton_dual_op_iff (D : ArtinAlgebraDuality R A E) (N : Type*)
    [AddCommGroup N] [Module R N] [Module Aᵐᵒᵖ N] [IsScalarTower R Aᵐᵒᵖ N]
    [Module.Finite Aᵐᵒᵖ N] :
    Subsingleton (MatlisDual R E N) ↔ Subsingleton N := by
  constructor
  · intro h
    have : Subsingleton (MatlisDual R E (MatlisDual R E N)) := by
      refine ⟨fun φ ψ ↦ ?_⟩
      ext f
      rw [Subsingleton.elim f 0, map_zero, map_zero]
    exact (D.evalEquivOp N).toEquiv.subsingleton
  · intro h
    refine ⟨fun φ ψ ↦ ?_⟩
    ext x
    rw [Subsingleton.elim x 0, map_zero, map_zero]

end ArtinAlgebraDuality

end ArtinDuality

/-! ### Section 2: The Nakayama Functor `ν = D ∘ Hom_A(-, A)` -/

section NakayamaFunctor

namespace ArtinAlgebraDuality

variable {R : Type u} [CommRing R] [IsArtinianRing R]
  {A : Type v} [Ring A] [Algebra R A] [Module.Finite R A]
  {E : Type w} [AddCommGroup E] [Module R E] [Small.{w} R]

/-- The covariant Matlis Nakayama morphism `ν(f) : D_R(Hom_A(P, A)) →ₗ[A] D_R(Hom_A(Q, A))`
induced by a morphism `f : P →ₗ[A] Q` of left `A`-modules. -/
def nakayamaMap (_D : ArtinAlgebraDuality R A E) {P Q : Type*}
    [AddCommMonoid P] [Module A P] [AddCommMonoid Q] [Module A Q]
    (f : P →ₗ[A] Q) :
    MatlisDual R E (Module.Dual A P) →ₗ[A] MatlisDual R E (Module.Dual A Q) :=
  MatlisDual.mapOp (R := R) (E := E) (f.lcomp Aᵐᵒᵖ A)

/-- Evaluation of `nakayamaMap` on a Nakayama functional `φ` and an algebra dual element `ψ`. -/
@[simp]
theorem nakayamaMap_apply (D : ArtinAlgebraDuality R A E) {P Q : Type*}
    [AddCommMonoid P] [Module A P] [AddCommMonoid Q] [Module A Q]
    (f : P →ₗ[A] Q) (φ : MatlisDual R E (Module.Dual A P)) (ψ : Module.Dual A Q) :
    equivLinearMap R E (Module.Dual A Q) (D.nakayamaMap f φ) ψ =
      equivLinearMap R E (Module.Dual A P) φ (ψ.comp f) :=
  MatlisDual.mapOp_apply (f.lcomp Aᵐᵒᵖ A) φ ψ

/-- `nakayamaMap` preserves identity morphisms. -/
@[simp]
theorem nakayamaMap_id (D : ArtinAlgebraDuality R A E) (P : Type*)
    [AddCommMonoid P] [Module A P] :
    D.nakayamaMap (LinearMap.id : P →ₗ[A] P) = LinearMap.id := by
  ext φ ψ; simp

/-- `nakayamaMap` preserves composition covariantly. -/
@[simp]
theorem nakayamaMap_comp (D : ArtinAlgebraDuality R A E) {P Q N : Type*}
    [AddCommMonoid P] [Module A P] [AddCommMonoid Q] [Module A Q] [AddCommMonoid N] [Module A N]
    (g : Q →ₗ[A] N) (f : P →ₗ[A] Q) :
    D.nakayamaMap (g.comp f) = (D.nakayamaMap g).comp (D.nakayamaMap f) := by
  ext φ ψ; simp [LinearMap.comp_assoc]

/-- `nakayamaMap` preserves the zero morphism. -/
@[simp]
theorem nakayamaMap_zero (D : ArtinAlgebraDuality R A E) {P Q : Type*}
    [AddCommMonoid P] [Module A P] [AddCommMonoid Q] [Module A Q] :
    D.nakayamaMap (0 : P →ₗ[A] Q) = 0 := by
  ext φ ψ; simp

/-- `nakayamaMap` is additive on morphisms. -/
@[simp]
theorem nakayamaMap_add (D : ArtinAlgebraDuality R A E) {P Q : Type*}
    [AddCommMonoid P] [Module A P] [AddCommMonoid Q] [Module A Q] (f g : P →ₗ[A] Q) :
    D.nakayamaMap (f + g) = D.nakayamaMap f + D.nakayamaMap g := by
  ext φ ψ; simp [LinearMap.comp_add]

/-- The inverse Nakayama morphism `ν⁻¹(g) : Hom_{Aᵐᵒᵖ}(D I, A) →ₗ[A] Hom_{Aᵐᵒᵖ}(D J, A)`
induced by `g : I →ₗ[A] J`. -/
def nakayamaInvMap (_D : ArtinAlgebraDuality R A E) {I J : Type*}
    [AddCommGroup I] [Module R I] [Module A I] [IsScalarTower R A I]
    [AddCommGroup J] [Module R J] [Module A J] [IsScalarTower R A J]
    (g : I →ₗ[A] J) :
    (MatlisDual R E I →ₗ[Aᵐᵒᵖ] A) →ₗ[A] (MatlisDual R E J →ₗ[Aᵐᵒᵖ] A) :=
  (MatlisDual.map (R := R) (E := E) g).lcomp A A

/-- Evaluation of `nakayamaInvMap`. -/
@[simp]
theorem nakayamaInvMap_apply (D : ArtinAlgebraDuality R A E) {I J : Type*}
    [AddCommGroup I] [Module R I] [Module A I] [IsScalarTower R A I]
    [AddCommGroup J] [Module R J] [Module A J] [IsScalarTower R A J]
    (g : I →ₗ[A] J) (F : MatlisDual R E I →ₗ[Aᵐᵒᵖ] A) (φ : MatlisDual R E J) :
    D.nakayamaInvMap g F φ = F (MatlisDual.map (R := R) (E := E) g φ) := by
  simp [nakayamaInvMap]

/-- `nakayamaInvMap` preserves identity morphisms. -/
@[simp]
theorem nakayamaInvMap_id (D : ArtinAlgebraDuality R A E) (I : Type*)
    [AddCommGroup I] [Module R I] [Module A I] [IsScalarTower R A I] :
    D.nakayamaInvMap (LinearMap.id : I →ₗ[A] I) = LinearMap.id := by
  ext F φ; simp

/-- `nakayamaInvMap` preserves composition covariantly. -/
@[simp]
theorem nakayamaInvMap_comp (D : ArtinAlgebraDuality R A E) {I J K : Type*}
    [AddCommGroup I] [Module R I] [Module A I] [IsScalarTower R A I]
    [AddCommGroup J] [Module R J] [Module A J] [IsScalarTower R A J]
    [AddCommGroup K] [Module R K] [Module A K] [IsScalarTower R A K]
    (h : J →ₗ[A] K) (g : I →ₗ[A] J) :
    D.nakayamaInvMap (h.comp g) = (D.nakayamaInvMap h).comp (D.nakayamaInvMap g) := by
  ext F φ; simp

/-- The Nakayama module `ν(P)` of a finitely generated projective left `A`-module is finitely
generated. -/
theorem finite_nakayama (D : ArtinAlgebraDuality R A E) (P : Type*)
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P] :
    Module.Finite A (MatlisDual R E (Module.Dual A P)) :=
  D.finite_dual_op (Module.Dual A P)

/-- The Nakayama module `ν(P)` of a finitely generated projective left `A`-module is injective. -/
theorem injective_nakayama (D : ArtinAlgebraDuality R A E) (P : Type t)
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P] :
    Module.Injective A (MatlisDual R E (Module.Dual A P)) := by
  have := D.moduleInjective_cogenerator
  infer_instance

/-- The inverse Nakayama module `ν⁻¹(I)` of a finitely generated injective left `A`-module is
finitely generated. -/
theorem finite_nakayamaInv (D : ArtinAlgebraDuality R A E) (I : Type t) [Small.{t} A]
    [AddCommGroup I] [Module R I] [Module A I] [IsScalarTower R A I]
    [Module.Finite A I] [Module.Injective A I] :
    Module.Finite A (MatlisDual R E I →ₗ[Aᵐᵒᵖ] A) := by
  have := D.finite_dual I
  have := (D.projective_dual_iff_injective I).mpr inferInstance
  infer_instance

/-- The inverse Nakayama module `ν⁻¹(I)` of a finitely generated injective left `A`-module is
projective. -/
theorem projective_nakayamaInv (D : ArtinAlgebraDuality R A E) (I : Type t) [Small.{t} A]
    [AddCommGroup I] [Module R I] [Module A I] [IsScalarTower R A I]
    [Module.Finite A I] [Module.Injective A I] :
    Module.Projective A (MatlisDual R E I →ₗ[Aᵐᵒᵖ] A) := by
  have := D.finite_dual I
  have := (D.projective_dual_iff_injective I).mpr inferInstance
  infer_instance

/-- The unit isomorphism `P ≃ₗ[A] ν⁻¹(ν(P))` for every finitely generated projective left
`A`-module `P`. -/
def nakayamaInvNakayamaEquiv (D : ArtinAlgebraDuality R A E) (P : Type*)
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P] :
    P ≃ₗ[A] (MatlisDual R E (MatlisDual R E (Module.Dual A P)) →ₗ[Aᵐᵒᵖ] A) :=
  (opDualEvalEquiv A P).trans
    { toFun := fun F ↦ F ∘ₗ (D.evalEquivOp (Module.Dual A P)).symm.toLinearMap
      invFun := fun G ↦ G ∘ₗ (D.evalEquivOp (Module.Dual A P)).toLinearMap
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun _ _ ↦ by ext; simp
      left_inv := fun F ↦ by ext ψ; simp
      right_inv := fun G ↦ by ext Φ; simp }

/-- Evaluation of `nakayamaInvNakayamaEquiv` on `x : P` and `Φ : D(ν(P))`. -/
@[simp]
theorem nakayamaInvNakayamaEquiv_apply (D : ArtinAlgebraDuality R A E) (P : Type*)
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    (x : P) (Φ : MatlisDual R E (MatlisDual R E (Module.Dual A P))) :
    D.nakayamaInvNakayamaEquiv P x Φ = (D.evalEquivOp (Module.Dual A P)).symm Φ x := by
  simp [nakayamaInvNakayamaEquiv]

/-- The counit isomorphism `I ≃ₗ[A] ν(ν⁻¹(I))` for every finitely generated injective left
`A`-module `I`. -/
def nakayamaNakayamaInvEquiv (D : ArtinAlgebraDuality R A E) (I : Type t) [Small.{t} A]
    [AddCommGroup I] [Module R I] [Module A I] [IsScalarTower R A I]
    [Module.Finite A I] [Module.Injective A I] :
    I ≃ₗ[A] MatlisDual R E (Module.Dual A (MatlisDual R E I →ₗ[Aᵐᵒᵖ] A)) :=
  have := D.finite_dual I
  have := (D.projective_dual_iff_injective I).mpr inferInstance
  (D.evalEquiv I).trans
    (MatlisDual.congrOp (R := R) (A := A) (E := E) (unopDualEvalEquiv A (MatlisDual R E I)).symm)

/-- Evaluation of `nakayamaNakayamaInvEquiv` on `x : I` and `ψ : Hom_A(ν⁻¹(I), A)`. -/
@[simp]
theorem nakayamaNakayamaInvEquiv_apply (D : ArtinAlgebraDuality R A E) (I : Type t) [Small.{t} A]
    [AddCommGroup I] [Module R I] [Module A I] [IsScalarTower R A I]
    [Module.Finite A I] [Module.Injective A I]
    (x : I) (ψ : Module.Dual A (MatlisDual R E I →ₗ[Aᵐᵒᵖ] A)) :
    equivLinearMap R E _ (D.nakayamaNakayamaInvEquiv I x) ψ =
      have := D.finite_dual I
      have := (D.projective_dual_iff_injective I).mpr inferInstance
      equivLinearMap R E I ((unopDualEvalEquiv A (MatlisDual R E I)).symm ψ) x := by
  have := D.finite_dual I
  have := (D.projective_dual_iff_injective I).mpr inferInstance
  simp [nakayamaNakayamaInvEquiv, MatlisDual.congrOp_apply]

/-- Full faithfulness of the Matlis Nakayama functor on finitely generated projective modules:
`f ↦ ν(f)` induces an `R`-linear isomorphism `Hom_A(P, Q) ≃ₗ[R] Hom_A(ν(P), ν(Q))`. -/
def nakayamaHomIso (D : ArtinAlgebraDuality R A E) (P Q : Type*)
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup Q] [Module A Q] [Module.Finite A Q] [Module.Projective A Q]
    [Module R Q] [IsScalarTower R A Q] :
    (P →ₗ[A] Q) ≃ₗ[R]
      (MatlisDual R E (Module.Dual A P) →ₗ[A] MatlisDual R E (Module.Dual A Q)) :=
  (LinearEquiv.ofBijective
    { toFun := fun f : P →ₗ[A] Q ↦ f.lcomp Aᵐᵒᵖ A
      map_add' := fun f g ↦ by ext ψ x; simp
      map_smul' := fun r f ↦ by
        ext ψ x
        simp only [LinearMap.lcomp_apply, LinearMap.smul_apply, RingHom.id_apply,
          ← algebraMap_smul A r, map_smul, smul_eq_mul] }
    (opDual_lcomp_bijective (Q := P) A Q)).trans
    (D.dualHomEquivOp (Module.Dual A Q) (Module.Dual A P))

/-- `nakayamaHomIso` acts by `D.nakayamaMap`. -/
@[simp]
theorem nakayamaHomIso_apply (D : ArtinAlgebraDuality R A E) {P Q : Type*}
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup Q] [Module A Q] [Module.Finite A Q] [Module.Projective A Q]
    [Module R Q] [IsScalarTower R A Q]
    (f : P →ₗ[A] Q) :
    D.nakayamaHomIso P Q f = D.nakayamaMap f := by
  simp [nakayamaHomIso, nakayamaMap]

/-- Bijectivity of `D.nakayamaMap` on finitely generated projective modules (without requiring an
explicit `R`-module structure on `P` and `Q`). -/
theorem nakayamaMap_bijective (D : ArtinAlgebraDuality R A E) (P Q : Type*)
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup Q] [Module A Q] [Module.Finite A Q] [Module.Projective A Q] :
    Function.Bijective (D.nakayamaMap (P := P) (Q := Q)) := by
  exact (D.dualHomEquivOp (Module.Dual A Q) (Module.Dual A P)).bijective.comp
    (opDual_lcomp_bijective (Q := P) A Q)

/-- `ν` induces a ring isomorphism `End_A(P) ≃+* End_A(ν(P))` for every finitely generated
projective left `A`-module `P`. -/
def nakayamaEndRingEquiv (D : ArtinAlgebraDuality R A E) (P : Type*)
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P] :
    Module.End A P ≃+* Module.End A (MatlisDual R E (Module.Dual A P)) :=
  RingEquiv.ofBijective
    ({ toFun := D.nakayamaMap
       map_one' := D.nakayamaMap_id P
       map_mul' := fun f g ↦ D.nakayamaMap_comp f g
       map_zero' := D.nakayamaMap_zero
       map_add' := fun f g ↦ D.nakayamaMap_add f g } :
      Module.End A P →+* Module.End A (MatlisDual R E (Module.Dual A P)))
    (D.nakayamaMap_bijective P P)

/-- The Nakayama functor preserves and reflects indecomposability on finitely generated projective
modules. -/
theorem isIndecomposableModule_nakayama_iff (D : ArtinAlgebraDuality R A E) (P : Type*)
    [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P] :
    IsIndecomposableModule A (MatlisDual R E (Module.Dual A P)) ↔ IsIndecomposableModule A P := by
  have h1 : IsIndecomposableModule A (MatlisDual R E (Module.Dual A P)) ↔
      IsIndecomposableModule Aᵐᵒᵖ (Module.Dual A P) :=
    D.isIndecomposableModule_dual_op_iff (Module.Dual A P)
  rw [h1]
  have eEnd : (Module.End A P)ᵐᵒᵖ ≃+* Module.End Aᵐᵒᵖ (Module.Dual A P) :=
    RingEquiv.ofBijective
      ({ toFun := fun f ↦ f.unop.lcomp Aᵐᵒᵖ A
         map_one' := by ext ψ x; rfl
         map_mul' := fun f g ↦ by ext ψ x; rfl
         map_zero' := by ext ψ x; simp
         map_add' := fun f g ↦ by ext ψ x; simp } :
        (Module.End A P)ᵐᵒᵖ →+* Module.End Aᵐᵒᵖ (Module.Dual A P))
      ⟨fun f g h ↦ unop_injective ((opDual_lcomp_bijective (Q := P) A P).1 h),
       fun h ↦ by
        obtain ⟨f, hf⟩ := (opDual_lcomp_bijective (Q := P) A P).2 h
        exact ⟨op f, hf⟩⟩
  exact isIndecomposableModule_iff_of_endRingEquiv eEnd

/-- The inverse Nakayama functor preserves and reflects indecomposability on finitely generated
injective modules. -/
theorem isIndecomposableModule_nakayamaInv_iff (D : ArtinAlgebraDuality R A E) (I : Type t)
    [Small.{t} A] [AddCommGroup I] [Module R I] [Module A I] [IsScalarTower R A I]
    [Module.Finite A I] [Module.Injective A I] :
    IsIndecomposableModule A (MatlisDual R E I →ₗ[Aᵐᵒᵖ] A) ↔ IsIndecomposableModule A I := by
  have := D.finite_nakayamaInv I
  have := D.projective_nakayamaInv I
  rw [← D.isIndecomposableModule_nakayama_iff (MatlisDual R E I →ₗ[Aᵐᵒᵖ] A)]
  exact ⟨fun h ↦ h.of_linearEquiv (D.nakayamaNakayamaInvEquiv I).symm,
    fun h ↦ h.of_linearEquiv (D.nakayamaNakayamaInvEquiv I)⟩

end ArtinAlgebraDuality

/-- **Nakayama equivalence between finitely generated projective and injective modules.**
For an Artin `R`-algebra `A` with Matlis duality `D`, the Nakayama functor
`ν(P) = D_R(Hom_A(P, A))` and its quasi-inverse `ν⁻¹(I) = Hom_{Aᵐᵒᵖ}(D_R(I), A)` induce an exact
equivalence between finitely generated projective left `A`-modules and finitely generated
injective left `A`-modules:
1. `ν` maps finitely generated projectives to finitely generated injectives, preserves
   indecomposability, and satisfies `ν⁻¹(ν(P)) ≃ₗ[A] P`;
2. `ν` is fully faithful on finitely generated projectives (`f ↦ ν(f)` is bijective);
3. `ν⁻¹` maps finitely generated injectives to finitely generated projectives, preserves
   indecomposability, and satisfies `ν(ν⁻¹(I)) ≃ₗ[A] I`. -/
theorem nakayamaFunctor_projToInj_equiv
    {R : Type u} [CommRing R] [IsArtinianRing R]
    {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A]
    {E : Type u} [AddCommGroup E] [Module R E]
    (D : ArtinAlgebraDuality R A E) :
    (∀ (P : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P],
      Module.Finite A (MatlisDual R E (Module.Dual A P)) ∧
      Module.Injective A (MatlisDual R E (Module.Dual A P)) ∧
      (IsIndecomposableModule A (MatlisDual R E (Module.Dual A P)) ↔
        IsIndecomposableModule A P) ∧
      Nonempty ((MatlisDual R E (MatlisDual R E (Module.Dual A P)) →ₗ[Aᵐᵒᵖ] A) ≃ₗ[A] P)) ∧
    (∀ (P Q : Type u) [AddCommGroup P] [Module A P] [Module.Finite A P] [Module.Projective A P]
      [AddCommGroup Q] [Module A Q] [Module.Finite A Q] [Module.Projective A Q],
      Function.Bijective (D.nakayamaMap (P := P) (Q := Q))) ∧
    (∀ (I : Type u) [AddCommGroup I] [Module R I] [Module A I] [IsScalarTower R A I]
      [Module.Finite A I] [Module.Injective A I],
      Module.Finite A (MatlisDual R E I →ₗ[Aᵐᵒᵖ] A) ∧
      Module.Projective A (MatlisDual R E I →ₗ[Aᵐᵒᵖ] A) ∧
      (IsIndecomposableModule A (MatlisDual R E I →ₗ[Aᵐᵒᵖ] A) ↔
        IsIndecomposableModule A I) ∧
      Nonempty (MatlisDual R E (Module.Dual A (MatlisDual R E I →ₗ[Aᵐᵒᵖ] A)) ≃ₗ[A] I)) := by
  refine ⟨fun P _ _ _ _ ↦ ?_, fun P Q _ _ _ _ _ _ _ _ ↦ D.nakayamaMap_bijective P Q,
    fun I _ _ _ _ _ _ ↦ ?_⟩
  · exact ⟨D.finite_nakayama P, D.injective_nakayama P,
      D.isIndecomposableModule_nakayama_iff P, ⟨(D.nakayamaInvNakayamaEquiv P).symm⟩⟩
  · exact ⟨D.finite_nakayamaInv I, D.projective_nakayamaInv I,
      D.isIndecomposableModule_nakayamaInv_iff I, ⟨(D.nakayamaNakayamaInvEquiv I).symm⟩⟩

/-- **Nakayama Hom adjunction over a field**: for a finitely generated projective module `P` and
any module `N` over a `k`-algebra `A`, `D Hom_A(P, N) ≃ₗ[k] Hom_A(N, ν(P))` naturally in both
`P` and `N`. -/
theorem nakayamaModule_homAdjunction (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A]
    (P N : Type*) [AddCommMonoid P] [Module A P] [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N] :
    ∃ e : Module.Dual k (P →ₗ[A] N) ≃ₗ[k] (N →ₗ[A] NakayamaModule k A P),
      (∀ (Q : Type*) [AddCommMonoid Q] [Module A Q] [Module.Finite A Q] [Module.Projective A Q]
        (f : P →ₗ[A] Q) (χ : Module.Dual k (P →ₗ[A] N)),
        nakayamaHomEquiv k A Q N ((f.lcomp k N).dualMap χ) = f.nakayamaMap.comp (e χ)) ∧
      (∀ (N' : Type*) [AddCommGroup N'] [Module A N'] [Module k N'] [IsScalarTower k A N']
        (g : N' →ₗ[A] N) (χ : Module.Dual k (P →ₗ[A] N)),
        nakayamaHomEquiv k A P N' ((g.compRight k).dualMap χ) = (e χ).comp g) :=
  ⟨nakayamaHomEquiv k A P N,
   fun _ _ _ _ _ f χ ↦ nakayamaHomEquiv_dualMap_lcomp k A f χ,
   fun _ _ _ _ _ g χ ↦ nakayamaHomEquiv_dualMap_compRight k A g χ⟩

/-- **Full faithfulness of `LinearMap.nakayamaMap` over finite-dimensional `k`-algebras**:
`f ↦ f.nakayamaMap` is a `k`-linear isomorphism
`Hom_A(P, Q) ≃ₗ[k] Hom_A(NakayamaModule k A P, NakayamaModule k A Q)` on finitely generated
projective modules. -/
def nakayamaModuleHomIso (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A]
    [FiniteDimensional k A] (P Q : Type*)
    [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup Q] [Module A Q] [Module k Q] [IsScalarTower k A Q]
    [Module.Finite A Q] [Module.Projective A Q] :
    (P →ₗ[A] Q) ≃ₗ[k] (NakayamaModule k A P →ₗ[A] NakayamaModule k A Q) := by
  let D := ArtinAlgebraDuality.ofField k A
  let eP : NakayamaModule k A P ≃ₗ[A] MatlisDual k k (Module.Dual A P) :=
    { toFun := fun φ ↦
        (equivLinearMap k k (Module.Dual A P)).symm (NakayamaModule.equivDual k A P φ)
      invFun := fun φ ↦
        (NakayamaModule.equivDual k A P).symm (equivLinearMap k k (Module.Dual A P) φ)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun a φ ↦ by
        ext ψ
        simp [MatlisDual.smul_apply, NakayamaModule.smul_apply]
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp }
  let eQ : NakayamaModule k A Q ≃ₗ[A] MatlisDual k k (Module.Dual A Q) :=
    { toFun := fun φ ↦
        (equivLinearMap k k (Module.Dual A Q)).symm (NakayamaModule.equivDual k A Q φ)
      invFun := fun φ ↦
        (NakayamaModule.equivDual k A Q).symm (equivLinearMap k k (Module.Dual A Q) φ)
      map_add' := fun _ _ ↦ by ext; simp
      map_smul' := fun a φ ↦ by
        ext ψ
        simp [MatlisDual.smul_apply, NakayamaModule.smul_apply]
      left_inv := fun _ ↦ by ext; simp
      right_inv := fun _ ↦ by ext; simp }
  let F : (P →ₗ[A] Q) →ₗ[k] (NakayamaModule k A P →ₗ[A] NakayamaModule k A Q) :=
    { toFun := fun f : P →ₗ[A] Q ↦ f.nakayamaMap (k := k)
      map_add' := fun f g ↦ LinearMap.nakayamaMap_add f g
      map_smul' := fun c f ↦ by
        ext φ ψ
        simp only [LinearMap.nakayamaMap_apply, LinearMap.smul_apply, RingHom.id_apply, map_smul]
        have hc : (ψ.comp (c • f)) = c • (ψ.comp f) := by
          ext x
          simp only [LinearMap.comp_apply, LinearMap.smul_apply, ← algebraMap_smul A c,
            map_smul, smul_eq_mul]
        rw [hc, map_smul] }
  have hbij : Function.Bijective F := by
    refine ⟨fun f g h ↦ ?_, fun g ↦ ?_⟩
    · apply (D.nakayamaHomIso P Q).injective
      ext φ ψ
      have h' := congrArg (fun u ↦ NakayamaModule.equivDual k A Q (u (eP.symm φ)) ψ) h
      simpa [F, eP, D.nakayamaHomIso_apply] using h'
    · obtain ⟨f, hf⟩ := (D.nakayamaHomIso P Q).surjective
        (eQ.toLinearMap ∘ₗ g ∘ₗ eP.symm.toLinearMap)
      refine ⟨f, ?_⟩
      ext φ ψ
      have h' := congrArg (fun u ↦ equivLinearMap k k (Module.Dual A Q) (u (eP φ)) ψ) hf
      simpa [F, eP, eQ, D.nakayamaHomIso_apply] using h'
  exact LinearEquiv.ofBijective F hbij

/-- `nakayamaModuleHomIso` acts by `LinearMap.nakayamaMap`. -/
@[simp]
theorem nakayamaModuleHomIso_apply (k : Type u) [Field k] (A : Type v) [Ring A] [Algebra k A]
    [FiniteDimensional k A] {P Q : Type*}
    [AddCommGroup P] [Module A P]
    [Module.Finite A P] [Module.Projective A P]
    [AddCommGroup Q] [Module A Q] [Module k Q] [IsScalarTower k A Q]
    [Module.Finite A Q] [Module.Projective A Q] (f : P →ₗ[A] Q) :
    nakayamaModuleHomIso k A P Q f = f.nakayamaMap (k := k) := by
  dsimp [nakayamaModuleHomIso]
  rfl

end NakayamaFunctor

/-! ### Section 3: Auslander Transpose `Tr` and Auslander–Reiten Translate `τ = D Tr` -/

section AuslanderTranspose

section ArtinTranslate

variable {R : Type u} [CommRing R] [IsArtinianRing R]
  {A : Type u} [Ring A] [Algebra R A] [Module.Finite R A]
  {E : Type u} [AddCommGroup E] [Module R E]

/-- For a minimal projective presentation `p₁ : P₁ →ₗ[A] P₀`, `p₀ : P₀ →ₗ[A] M` with `P₁` finitely
generated, the Auslander transpose vanishes iff `M` is projective. -/
theorem subsingleton_auslanderTranspose_iff_projective {P₁ P₀ M : Type*}
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁]
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup M] [Module A M]
    {p₁ : P₁ →ₗ[A] P₀} {p₀ : P₀ →ₗ[A] M} (hP : IsMinimalProjectivePresentation p₁ p₀) :
    Subsingleton (AuslanderReitenTranspose p₁) ↔ Module.Projective A M :=
  hP.subsingleton_auslanderReitenTranspose_iff_projective

/-- The Auslander transpose of a module is well-defined up to `Aᵐᵒᵖ`-linear isomorphism,
independent of the choice of minimal projective presentation. -/
theorem auslanderTranspose_unique_upToIso {P₁ P₀ Q₁ Q₀ M : Type*}
    [AddCommGroup P₁] [Module A P₁] [AddCommGroup P₀] [Module A P₀]
    [AddCommGroup Q₁] [Module A Q₁] [AddCommGroup Q₀] [Module A Q₀]
    [AddCommGroup M] [Module A M]
    {p₁ : P₁ →ₗ[A] P₀} {p₀ : P₀ →ₗ[A] M} {q₁ : Q₁ →ₗ[A] Q₀} {q₀ : Q₀ →ₗ[A] M}
    (hP : IsMinimalProjectivePresentation p₁ p₀) (hQ : IsMinimalProjectivePresentation q₁ q₀) :
    Nonempty (AuslanderReitenTranspose p₁ ≃ₗ[Aᵐᵒᵖ] AuslanderReitenTranspose q₁) :=
  hP.nonempty_linearEquiv_auslanderReitenTranspose hQ

/-- Over an Artin `R`-algebra with Matlis duality `D`, the Matlis Auslander–Reiten translate
`τ_R M = D_R(Tr M)` vanishes iff `M` is projective. -/
theorem ArtinAlgebraDuality.subsingleton_matlisARTranslate_iff_projective
    (D : ArtinAlgebraDuality R A E) {P₁ P₀ M : Type u}
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup M] [Module A M]
    {p₁ : P₁ →ₗ[A] P₀} {p₀ : P₀ →ₗ[A] M} (hP : IsMinimalProjectivePresentation p₁ p₀) :
    Subsingleton (MatlisDual R E (AuslanderReitenTranspose p₁)) ↔ Module.Projective A M := by
  have : Module.Finite Aᵐᵒᵖ (AuslanderReitenTranspose p₁) := inferInstance
  exact (D.subsingleton_dual_op_iff (AuslanderReitenTranspose p₁)).trans
    hP.subsingleton_auslanderReitenTranspose_iff_projective

/-- Over an Artin `R`-algebra with Matlis duality `D`, the Matlis Auslander–Reiten translate
`τ_R M = D_R(Tr M)` is injective iff `M` is projective. -/
theorem ArtinAlgebraDuality.injective_matlisARTranslate_iff_projective
    (D : ArtinAlgebraDuality R A E) {P₁ P₀ M : Type u}
    [AddCommGroup P₁] [Module A P₁] [Module.Finite A P₁] [Module.Projective A P₁]
    [AddCommGroup P₀] [Module A P₀] [AddCommGroup M] [Module A M]
    {p₁ : P₁ →ₗ[A] P₀} {p₀ : P₀ →ₗ[A] M} (hP : IsMinimalProjectivePresentation p₁ p₀) :
    Module.Injective A (MatlisDual R E (AuslanderReitenTranspose p₁)) ↔ Module.Projective A M := by
  have : Module.Finite Aᵐᵒᵖ (AuslanderReitenTranspose p₁) := inferInstance
  have : Module.Projective A P₀ := hP.isProjectiveCover.projective
  exact (D.injective_dual_op_iff_projective (AuslanderReitenTranspose p₁)).trans
    (hP.isSuperfluous_ker.projective_auslanderReitenTranspose_iff_subsingleton.trans
      hP.subsingleton_auslanderReitenTranspose_iff_projective)

/-- Over an Artin `R`-algebra with Matlis duality `D`, for a finitely generated indecomposable
module `M` with minimal projective presentation `P`, the Matlis Auslander–Reiten translate
`τ_R M = D_R(Tr M)` is indecomposable iff `M` is not projective. -/
theorem ArtinAlgebraDuality.isIndecomposable_matlisARTranslate_iff
    (D : ArtinAlgebraDuality R A E) {M : ModuleCat.{u} A} [Module.Finite A M]
    (P : FiniteProjectivePresentation M) (hP : IsMinimalProjectivePresentation P.p P.π)
    (hiM : IsIndecomposableModule A M) :
    IsIndecomposableModule A (MatlisDual R E (AuslanderReitenTranspose P.p)) ↔
      ¬ Module.Projective A M := by
  have : IsArtinianRing A := D.isArtinianRing_algebra
  have : Module.Finite Aᵐᵒᵖ (AuslanderReitenTranspose P.p) := inferInstance
  exact (D.isIndecomposableModule_dual_op_iff (AuslanderReitenTranspose P.p)).trans
    (P.isIndecomposableModule_auslanderReitenTranspose_iff hP (isFiniteLength_of_finite A M) hiM)

end ArtinTranslate

/-- **Auslander transpose and Auslander–Reiten translate duality on non-projective modules.**
For a finite-dimensional algebra `A` over a field `k`, the Auslander transpose `Tr` and the
Auslander–Reiten translate `τ = D ∘ Tr` satisfy:
1. `τ M = 0` iff `M` is projective;
2. for indecomposable finitely generated `M`, `τ M` is indecomposable iff `M` is not projective,
   and `τ M` is injective iff `M` is projective;
3. on indecomposable non-projective finitely generated modules, `τ` is injective on isomorphism
   classes (`τ M ≅ τ N ↔ M ≅ N`);
4. every indecomposable non-injective finitely generated module `N` is isomorphic to `τ M` for
   some indecomposable non-projective finitely generated module `M`;
5. for every indecomposable non-projective finitely generated module `M` with minimal projective
   presentations `P` of `M` and `Q` of `Tr M`, double transpose recovers `M` (`Tr(Tr M) ≃ₗ[A] M`).
-/
theorem auslanderTranspose_nonproj_duality
    (k : Type u) [Field k] {A : Type v} [Ring A] [Algebra k A] [FiniteDimensional k A] :
    (∀ (M : ModuleCat.{max u v w} A) [Module.Finite A M],
      IsZero (ModuleCat.arTranslate k M) ↔ Projective M) ∧
    (∀ (M : ModuleCat.{max u v w} A) [Module.Finite A M],
      Indecomposable M →
        (Indecomposable (ModuleCat.arTranslate k M) ↔ ¬ Projective M) ∧
        (Injective (ModuleCat.arTranslate k M) ↔ Projective M)) ∧
    (∀ (M N : ModuleCat.{max u v w} A) [Module.Finite A M] [Module.Finite A N],
      Indecomposable M → Indecomposable N → ¬ Projective M →
        (Nonempty (ModuleCat.arTranslate k M ≅ ModuleCat.arTranslate k N) ↔
          Nonempty (M ≅ N))) ∧
    (∀ (N : ModuleCat.{max u v w} A) [Module.Finite A N],
      Indecomposable N → ¬ Injective N →
        ∃ (M : ModuleCat.{max u v w} A) (_ : Module.Finite A M),
          Indecomposable M ∧ ¬ Projective M ∧ Nonempty (ModuleCat.arTranslate k M ≅ N)) ∧
    (∀ (M : ModuleCat.{max u v w} A) [Module.Finite A M]
      (P : FiniteProjectivePresentation M),
      IsMinimalProjectivePresentation P.p P.π →
      Indecomposable M → ¬ Projective M →
      ∀ (Q : FiniteProjectivePresentation (ModuleCat.of Aᵐᵒᵖ (AuslanderReitenTranspose P.p))),
      IsMinimalProjectivePresentation Q.p Q.π →
      Nonempty (Q.rightTranspose ≃ₗ[A] M)) := by
  have : IsArtinianRing A := IsArtinianRing.of_finite k A
  have : IsArtinianRing Aᵐᵒᵖ := IsArtinianRing.of_finite k Aᵐᵒᵖ
  refine ⟨fun M _ ↦ ModuleCat.isZero_arTranslate_iff k M,
    fun M _ hiM ↦ ⟨ModuleCat.indecomposable_arTranslate_iff k M hiM,
      ModuleCat.injective_arTranslate_iff k M⟩,
    fun M N _ _ hiM hiN hpM ↦ ModuleCat.nonempty_iso_arTranslate_iff k hiM hiN hpM,
    fun N _ hiN hinj ↦ ModuleCat.exists_nonempty_iso_arTranslate k N hiN hinj,
    fun M _ P hP hiM hpM Q hQ ↦ ?_⟩
  exact FiniteProjectivePresentation.nonempty_linearEquiv_rightTranspose_transpose.{v, max u w}
    P hP Q hQ
    ((indecomposable_iff_isIndecomposableModule M).mp hiM)
    (fun h ↦ hpM ((IsProjective.iff_projective (R := A) M).mp h))

end AuslanderTranspose

/-! ### Section 4: Almost Split (Auslander–Reiten) Short Exact Sequences -/

section AlmostSplitSequences

/-- An **almost split (Auslander–Reiten) short exact sequence** `0 → X₁ → X₂ → X₃ → 0` in a
category `C` with zero morphisms is a short exact sequence whose first morphism `S.f` is left
almost split and whose second morphism `S.g` is right almost split (canonical alias of
`CategoryTheory.ShortComplex.IsAlmostSplit`). -/
abbrev AlmostSplitShortExact {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (S : ShortComplex C) : Prop :=
  S.IsAlmostSplit

/-- Definitional unfolding of `AlmostSplitShortExact` into its three conjuncts. -/
theorem almostSplitShortExact_def {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    (S : ShortComplex C) :
    AlmostSplitShortExact S ↔
      S.ShortExact ∧ IsLeftAlmostSplit S.f ∧ IsRightAlmostSplit S.g :=
  ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩, fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

namespace AlmostSplitShortExact

section Preadditive

variable {C : Type u} [Category.{v} C] [Preadditive C] {S S' : ShortComplex C}

/-- An almost split short exact sequence does not split on the left (`S.f` is not a split mono). -/
theorem not_isSplitMono_f (hS : AlmostSplitShortExact S) : ¬ IsSplitMono S.f :=
  hS.isLeftAlmostSplit_f.not_isSplitMono

/-- An almost split short exact sequence does not split on the right (`S.g` is not a split epi). -/
theorem not_isSplitEpi_g (hS : AlmostSplitShortExact S) : ¬ IsSplitEpi S.g :=
  hS.isRightAlmostSplit_g.not_isSplitEpi

/-- The first morphism of an almost split short exact sequence is nonzero. -/
theorem ne_zero_f (hS : AlmostSplitShortExact S) : S.f ≠ 0 :=
  ShortComplex.IsAlmostSplit.ne_zero_f hS

/-- The second morphism of an almost split short exact sequence is nonzero. -/
theorem ne_zero_g (hS : AlmostSplitShortExact S) : S.g ≠ 0 :=
  ShortComplex.IsAlmostSplit.ne_zero_g hS

/-- The left end term of an almost split short exact sequence is nonzero. -/
theorem not_isZero_X₁ (hS : AlmostSplitShortExact S) : ¬ IsZero S.X₁ :=
  ShortComplex.IsAlmostSplit.not_isZero_X₁ hS

/-- The middle term of an almost split short exact sequence is nonzero. -/
theorem not_isZero_X₂ (hS : AlmostSplitShortExact S) : ¬ IsZero S.X₂ :=
  ShortComplex.IsAlmostSplit.not_isZero_X₂ hS

/-- The right end term of an almost split short exact sequence is nonzero. -/
theorem not_isZero_X₃ (hS : AlmostSplitShortExact S) : ¬ IsZero S.X₃ :=
  ShortComplex.IsAlmostSplit.not_isZero_X₃ hS

/-- The left end term `S.X₁` of an almost split short exact sequence is indecomposable. -/
theorem indecomposable_X₁ [HasBinaryBiproducts C] (hS : AlmostSplitShortExact S) :
    Indecomposable S.X₁ :=
  hS.isLeftAlmostSplit_f.indecomposable

/-- The right end term `S.X₃` of an almost split short exact sequence is indecomposable. -/
theorem indecomposable_X₃ [HasBinaryBiproducts C] (hS : AlmostSplitShortExact S) :
    Indecomposable S.X₃ :=
  hS.isRightAlmostSplit_g.indecomposable

/-- The endomorphism ring of the left end term `S.X₁` is local. -/
theorem isLocalRing_end_X₁ (hS : AlmostSplitShortExact S) : IsLocalRing (End S.X₁) :=
  hS.isLeftAlmostSplit_f.isLocalRing_end

/-- The endomorphism ring of the right end term `S.X₃` is local. -/
theorem isLocalRing_end_X₃ (hS : AlmostSplitShortExact S) : IsLocalRing (End S.X₃) :=
  hS.isRightAlmostSplit_g.isLocalRing_end

/-- The left end term `S.X₁` of an almost split short exact sequence is not injective. -/
theorem not_injective_X₁ (hS : AlmostSplitShortExact S) : ¬ Injective S.X₁ :=
  ShortComplex.IsAlmostSplit.not_injective_X₁ hS

/-- The right end term `S.X₃` of an almost split short exact sequence is not projective. -/
theorem not_projective_X₃ (hS : AlmostSplitShortExact S) : ¬ Projective S.X₃ :=
  ShortComplex.IsAlmostSplit.not_projective_X₃ hS

/-- Both structural morphisms of an almost split short exact sequence in a balanced preadditive
category are irreducible. -/
theorem isIrreducibleMorphism_f_and_g [Balanced C] (hS : AlmostSplitShortExact S) :
    IsIrreducibleMorphism S.f ∧ IsIrreducibleMorphism S.g := by
  have := hS.shortExact.mono_f
  have := hS.shortExact.epi_g
  have := AlmostSplitShortExact.isLocalRing_end_X₁ hS
  have := AlmostSplitShortExact.isLocalRing_end_X₃ hS
  refine ⟨hS.isLeftAlmostSplit_f.isIrreducibleMorphism_of_minimal
      hS.isLeftAlmostSplit_f.not_isSplitEpi
      (fun u hu ↦ hS.isIso_of_f_comp_eq u hu),
    hS.isRightAlmostSplit_g.isIrreducibleMorphism_of_minimal
      hS.isRightAlmostSplit_g.not_isSplitMono
      (fun u hu ↦ hS.isIso_of_comp_g_eq u hu)⟩

/-- Opposite duality: `S.op` is an almost split short exact sequence iff `S` is. -/
theorem op_iff : AlmostSplitShortExact S.op ↔ AlmostSplitShortExact S :=
  ShortComplex.isAlmostSplit_op_iff

/-- Transport along an isomorphism of short complexes. -/
theorem iff_of_iso (e : S ≅ S') : AlmostSplitShortExact S ↔ AlmostSplitShortExact S' :=
  ShortComplex.isAlmostSplit_iff_of_iso e

/-- Transport under an additive equivalence of categories. -/
theorem map_iff [S.HasHomology] {D : Type*} [Category* D] [Preadditive D] (F : C ⥤ D)
    [F.Additive] [F.IsEquivalence] :
    AlmostSplitShortExact (S.map F) ↔ AlmostSplitShortExact S :=
  ShortComplex.isAlmostSplit_map_iff S F

/-- Uniqueness determined by the right end term: any isomorphism `e₃ : S.X₃ ≅ S'.X₃` lifts to an
isomorphism `f : S ≅ S'` of short exact sequences with `f.hom.τ₃ = e₃.hom`. -/
theorem exists_iso_τ₃_eq [Balanced C] (hS : AlmostSplitShortExact S)
    (hS' : AlmostSplitShortExact S') (e₃ : S.X₃ ≅ S'.X₃) :
    ∃ f : S ≅ S', f.hom.τ₃ = e₃.hom :=
  ShortComplex.IsAlmostSplit.exists_iso_τ₃_eq hS hS' e₃

/-- Uniqueness determined by the left end term: any isomorphism `e₁ : S.X₁ ≅ S'.X₁` lifts to an
isomorphism `f : S ≅ S'` of short exact sequences with `f.hom.τ₁ = e₁.hom`. -/
theorem exists_iso_τ₁_eq [Balanced C] (hS : AlmostSplitShortExact S)
    (hS' : AlmostSplitShortExact S') (e₁ : S.X₁ ≅ S'.X₁) :
    ∃ f : S ≅ S', f.hom.τ₁ = e₁.hom := by
  have hSop : S.op.IsAlmostSplit := hS.op
  have hS'op : S'.op.IsAlmostSplit := hS'.op
  obtain ⟨g, hg⟩ := hS'op.exists_iso_τ₃_eq hSop e₁.op
  let h := ((ShortComplex.unopFunctor C).mapIso g).unop
  refine ⟨ShortComplex.isoMk
    ⟨h.hom.τ₁, h.inv.τ₁, congrArg ShortComplex.Hom.τ₁ h.hom_inv_id,
      congrArg ShortComplex.Hom.τ₁ h.inv_hom_id⟩
    ⟨h.hom.τ₂, h.inv.τ₂, congrArg ShortComplex.Hom.τ₂ h.hom_inv_id,
      congrArg ShortComplex.Hom.τ₂ h.inv_hom_id⟩
    ⟨h.hom.τ₃, h.inv.τ₃, congrArg ShortComplex.Hom.τ₃ h.hom_inv_id,
      congrArg ShortComplex.Hom.τ₃ h.inv_hom_id⟩
    h.hom.comm₁₂ h.hom.comm₂₃,
    (congrArg Quiver.Hom.unop hg).trans (Quiver.Hom.unop_op e₁.hom)⟩

/-- Two almost split short exact sequences with isomorphic right end terms are isomorphic. -/
theorem nonempty_iso_of_iso_X₃ [Balanced C] (hS : AlmostSplitShortExact S)
    (hS' : AlmostSplitShortExact S') (e₃ : S.X₃ ≅ S'.X₃) : Nonempty (S ≅ S') :=
  (AlmostSplitShortExact.exists_iso_τ₃_eq hS hS' e₃).elim fun f _ ↦ ⟨f⟩

/-- Two almost split short exact sequences with isomorphic left end terms are isomorphic. -/
theorem nonempty_iso_of_iso_X₁ [Balanced C] (hS : AlmostSplitShortExact S)
    (hS' : AlmostSplitShortExact S') (e₁ : S.X₁ ≅ S'.X₁) : Nonempty (S ≅ S') :=
  (AlmostSplitShortExact.exists_iso_τ₁_eq hS hS' e₁).elim fun f _ ↦ ⟨f⟩

end Preadditive

section Abelian

variable {C : Type u} [Category.{v} C] [Abelian C] {S : ShortComplex C}

/-- Local endomorphism ring criterion on the left: a short exact sequence with `End(S.X₁)` local
is almost split iff `S.g` is right almost split. -/
theorem iff_isRightAlmostSplit (hS : S.ShortExact) [IsLocalRing (End S.X₁)] :
    AlmostSplitShortExact S ↔ IsRightAlmostSplit S.g :=
  hS.isAlmostSplit_iff_isRightAlmostSplit

/-- Local endomorphism ring criterion on the right: a short exact sequence with `End(S.X₃)` local
is almost split iff `S.f` is left almost split. -/
theorem iff_isLeftAlmostSplit (hS : S.ShortExact) [IsLocalRing (End S.X₃)] :
    AlmostSplitShortExact S ↔ IsLeftAlmostSplit S.f :=
  hS.isAlmostSplit_iff_isLeftAlmostSplit

end Abelian

end AlmostSplitShortExact

/-- **Two-sided sharp uniqueness of almost split short exact sequences up to isomorphism.**
In a balanced preadditive category `C`, two almost split short exact sequences `S` and `S'` are
uniquely determined up to isomorphism by either end term:
1. any isomorphism `e₃ : S.X₃ ≅ S'.X₃` extends to an isomorphism `f : S ≅ S'` with
   `f.hom.τ₃ = e₃.hom`;
2. any isomorphism `e₁ : S.X₁ ≅ S'.X₁` extends to an isomorphism `f : S ≅ S'` with
   `f.hom.τ₁ = e₁.hom`.
In particular, isomorphic right ends force isomorphic left ends and middle terms, and vice versa.
-/
theorem almostSplit_uniqueness_upToIso {C : Type u} [Category.{v} C] [Preadditive C] [Balanced C]
    {S S' : ShortComplex C} (hS : AlmostSplitShortExact S) (hS' : AlmostSplitShortExact S') :
    (∀ e₃ : S.X₃ ≅ S'.X₃, ∃ f : S ≅ S', f.hom.τ₃ = e₃.hom) ∧
    (∀ e₁ : S.X₁ ≅ S'.X₁, ∃ f : S ≅ S', f.hom.τ₁ = e₁.hom) :=
  ⟨AlmostSplitShortExact.exists_iso_τ₃_eq hS hS',
   AlmostSplitShortExact.exists_iso_τ₁_eq hS hS'⟩

/-- **Existence and characterization of almost split short exact sequences over finite-dimensional
`k`-algebras**:
1. every indecomposable non-projective finitely generated module `M` ends an almost split short
   exact sequence starting at `τ M = ModuleCat.arTranslate k M`;
2. `M` is the right end term of an almost split short exact sequence iff `M` is indecomposable
   and non-projective;
3. `N` is the left end term of an almost split short exact sequence iff `N` is indecomposable
   and non-injective. -/
theorem exists_almostSplitShortExact_finiteDim_iff
    (k : Type u) [Field k] {A : Type v} [Ring A] [Algebra k A] [FiniteDimensional k A] :
    (∀ (M : ModuleCat.{max u v w} A) [Module.Finite A M],
      Indecomposable M → ¬ Projective M →
      ∃ (E : ModuleCat.{max u v w} A) (i : ModuleCat.arTranslate k M ⟶ E) (p : E ⟶ M)
        (h : i ≫ p = 0), Module.Finite A E ∧ AlmostSplitShortExact (ShortComplex.mk i p h)) ∧
    (∀ (M : ModuleCat.{max u v w} A) [Module.Finite A M],
      (∃ S : ShortComplex (ModuleCat.{max u v w} A), S.X₃ = M ∧ AlmostSplitShortExact S) ↔
        Indecomposable M ∧ ¬ Projective M) ∧
    (∀ (N : ModuleCat.{max u v w} A) [Module.Finite A N],
      (∃ S : ShortComplex (ModuleCat.{max u v w} A), S.X₁ = N ∧ AlmostSplitShortExact S) ↔
        Indecomposable N ∧ ¬ Injective N) :=
  ⟨fun M _ hiM hpM ↦ ModuleCat.exists_isAlmostSplit_arTranslate k M hiM hpM,
   fun M _ ↦ ModuleCat.exists_isAlmostSplit_X₃_eq_iff k M,
   fun N _ ↦ ModuleCat.exists_isAlmostSplit_X₁_eq_iff k N⟩

end AlmostSplitSequences

/-! ### Section 5: Concrete Non-Vacuity Witnesses -/

section ConcreteWitnesses

/-- Concrete Artin algebra duality witness over a non-semisimple finite-dimensional algebra:
the dual numbers `DualNumber k` over any field `k`. -/
def artinAlgebraDualityDualNumber (k : Type u) [Field k] :
    ArtinAlgebraDuality k (DualNumber k) k :=
  ArtinAlgebraDuality.ofField k (DualNumber k)

section ZModFour

local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

local instance instIsLocalRingZModFour : IsLocalRing (ZMod 4) :=
  inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))

private theorem zmodFour_baer : Module.Baer (ZMod 4) (ZMod 4) := by
  intro I g
  by_cases h1 : (1 : ZMod 4) ∈ I
  · refine ⟨LinearMap.toSpanSingleton (ZMod 4) (ZMod 4) (g ⟨1, h1⟩), fun x hx ↦ ?_⟩
    have hx' : (⟨x, hx⟩ : I) = x • (⟨1, h1⟩ : I) := by ext; simp
    rw [hx', map_smul, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  · by_cases h2 : (2 : ZMod 4) ∈ I
    · have hg2 : (2 : ZMod 4) * g ⟨2, h2⟩ = 0 := by
        have hzero : (2 : ZMod 4) • (⟨2, h2⟩ : I) = 0 :=
          Subtype.ext (by change (2 : ZMod 4) * 2 = 0; decide)
        have h := congrArg g hzero
        rwa [map_smul, smul_eq_mul, map_zero] at h
      have hmul : ∀ y : ZMod 4, 2 * y = 0 → ∃ c : ZMod 4, c * 2 = y := by decide
      obtain ⟨c, hc⟩ := hmul (g ⟨2, h2⟩) hg2
      refine ⟨LinearMap.toSpanSingleton (ZMod 4) (ZMod 4) c, fun x hx ↦ ?_⟩
      have hu : ∀ x : ZMod 4, x ≠ 0 → x ≠ 2 → IsUnit x := by decide
      have hcases : x = 0 ∨ x = 2 := by
        by_contra hne
        push Not at hne
        exact h1 (I.eq_top_of_isUnit_mem hx (hu x hne.1 hne.2) ▸ Submodule.mem_top)
      rcases hcases with rfl | rfl
      · have h0 : (⟨0, hx⟩ : I) = 0 := rfl
        simp [h0]
      · simpa [LinearMap.toSpanSingleton_apply, smul_eq_mul, mul_comm] using hc
    · refine ⟨0, fun x hx ↦ ?_⟩
      have h123 : ∀ x : ZMod 4, x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 := by decide
      have hx0 : x = 0 := by
        by_contra hx0
        rcases h123 x hx0 with rfl | rfl | rfl
        · exact h1 hx
        · exact h2 hx
        · have hu : IsUnit (3 : ZMod 4) := by decide
          exact h1 (I.eq_top_of_isUnit_mem hx hu ▸ Submodule.mem_top)
      subst hx0
      have h0 : (⟨0, hx⟩ : I) = 0 := rfl
      simp [h0]

/-- Concrete Artin algebra duality witness over a non-field local Artinian ring: `ZMod 4` is a
self-injective Artin `ZMod 4`-algebra whose Matlis cogenerator is `ZMod 4` itself. -/
def artinAlgebraDualityZModFour : ArtinAlgebraDuality (ZMod 4) (ZMod 4) (ZMod 4) := by
  have hjac : Ring.jacobson (ZMod 4) = IsLocalRing.maximalIdeal (ZMod 4) :=
    IsLocalRing.ringJacobson_eq_maximalIdeal (ZMod 4)
  have hinj : Module.Injective (ZMod 4) (ZMod 4) := zmodFour_baer.injective
  let e : (ZMod 4 ⧸ Ring.jacobson (ZMod 4)) ≃ₗ[ZMod 4]
      (ZMod 4 ⧸ IsLocalRing.maximalIdeal (ZMod 4)) :=
    Submodule.quotEquivOfEq _ _ hjac
  have hm4 : IsLocalRing.maximalIdeal (ZMod 4) = Ideal.span {(2 : ZMod 4)} :=
    ZMod.maximalIdeal_prime_pow_eq_span 2 2
  let ι : (ZMod 4 ⧸ Ring.jacobson (ZMod 4)) →ₗ[ZMod 4] ZMod 4 :=
    (residueMul hm4 (by decide)).comp e.toLinearMap
  refine ⟨ι, hinj, ?_, ?_⟩
  · intro x y hxy
    apply e.injective
    have hsub : residueMul hm4 (by decide) (e x - e y) = 0 := by
      rw [map_sub, sub_eq_zero]; exact hxy
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (e x - e y)
    rw [← ha, residueMul_mk] at hsub
    have hdiv : ∀ a : ZMod 4, a * 2 = 0 → ∃ c : ZMod 4, a = 2 * c := by decide
    have hmem : a ∈ IsLocalRing.maximalIdeal (ZMod 4) := by
      rw [hm4, Ideal.mem_span_singleton, dvd_def]
      exact hdiv a hsub
    have hzero : e x - e y = 0 := by
      rw [← ha]
      exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    exact sub_eq_zero.mp hzero
  · rw [isEssential_iff]
    intro K hK
    by_contra hbot
    apply hbot
    ext x
    simp only [Submodule.mem_bot]
    refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ K.zero_mem⟩
    have h2not : (2 : ZMod 4) ∉ K := by
      intro h2K
      have h2r : (2 : ZMod 4) ∈ LinearMap.range ι := by
        refine ⟨e.symm 1, ?_⟩
        simp [ι]
      have h2inter : (2 : ZMod 4) ∈ LinearMap.range ι ⊓ K := ⟨h2r, h2K⟩
      rw [hK, Submodule.mem_bot] at h2inter
      exact (by decide : (2 : ZMod 4) ≠ 0) h2inter
    have h123 : ∀ x : ZMod 4, x ≠ 0 → x = 1 ∨ x = 2 ∨ x = 3 := by decide
    by_contra hx0
    rcases h123 x hx0 with rfl | rfl | rfl
    · exact h2not (by simpa using K.smul_mem 2 hx)
    · exact h2not hx
    · exact h2not (by
        simpa only [smul_eq_mul, show (2 : ZMod 4) * 3 = 2 by decide] using K.smul_mem 2 hx)

/-- Concrete almost split short exact sequence witness over `ZMod 4`:
`0 → ℤ/2ℤ → ℤ/4ℤ → ℤ/2ℤ → 0` is an almost split short exact sequence in `FGModuleCat (ZMod 4)`. -/
theorem almostSplitShortExact_zmodFour :
    AlmostSplitShortExact
      (residueSequence (ZMod.maximalIdeal_prime_pow_eq_span 2 2)
        (by rw [← sq]; exact ZMod.natCast_pow_eq_zero_of_le 2 le_rfl)) :=
  isAlmostSplit_zmod 2

end ZModFour

/-- Concrete almost split short exact sequence witness over `DualNumber k`:
`0 → k → k[ε]/(ε²) → k → 0` is an almost split short exact sequence in
`FGModuleCat (DualNumber k)` for every field `k`. -/
theorem almostSplitShortExact_dualNumber (k : Type u) [Field k] :
    AlmostSplitShortExact
      (residueSequence (R := DualNumber k) DualNumber.maximalIdeal_eq_span_singleton_eps
        DualNumber.eps_mul_eps) :=
  isAlmostSplit_dualNumber k

/-- Concrete Auslander–Reiten translate witness over `DualNumber k`: the simple residue module
`M = DualNumber k ⧸ (ε)` is finitely generated, indecomposable, non-projective, and its
Auslander–Reiten translate `τ M` is nonzero and indecomposable. -/
theorem arTranslate_dualNumber_residue_witness (k : Type u) [Field k] :
    let M : ModuleCat.{u} (DualNumber k) :=
      ModuleCat.of (DualNumber k) (DualNumber k ⧸ IsLocalRing.maximalIdeal (DualNumber k))
    Module.Finite (DualNumber k) M ∧
    Indecomposable M ∧
    ¬ Projective M ∧
    ¬ IsZero (ModuleCat.arTranslate k M) ∧
    Indecomposable (ModuleCat.arTranslate k M) := by
  intro M
  have hfin : Module.Finite (DualNumber k) M := inferInstance
  have hsimp : IsSimpleModule (DualNumber k) M :=
    isSimpleModule_iff_isCoatom.mpr (IsLocalRing.maximalIdeal.isMaximal (DualNumber k)).out
  have hiM : Indecomposable M :=
    (indecomposable_iff_isIndecomposableModule M).mpr hsimp.isIndecomposableModule
  have hS := almostSplitShortExact_dualNumber k
  have hpM : ¬ Projective M := by
    intro hproj
    have hprojMod : Module.Projective (DualNumber k) M :=
      (IsProjective.iff_projective (R := DualNumber k) M).mpr hproj
    obtain ⟨s, hs⟩ := Module.projective_lifting_property
      (Submodule.mkQ (IsLocalRing.maximalIdeal (DualNumber k))) LinearMap.id
      (Submodule.mkQ_surjective _)
    have hsplit : IsSplitEpi (residueSequence (R := DualNumber k)
        DualNumber.maximalIdeal_eq_span_singleton_eps DualNumber.eps_mul_eps).g :=
      IsSplitEpi.mk' ⟨FGModuleCat.ofHom s, FGModuleCat.hom_ext hs⟩
    exact hS.isRightAlmostSplit_g.not_isSplitEpi hsplit
  exact ⟨hfin, hiM, hpM,
    fun hz ↦ hpM ((ModuleCat.isZero_arTranslate_iff k M).mp hz),
    (ModuleCat.indecomposable_arTranslate_iff k M hiM).mpr hpM⟩

end ConcreteWitnesses

end RepresentationTheory.ArtinBurnsideKolchin
